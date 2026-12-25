"""The containment layer for model-written scripts (jail.py). Red-team round 1 (2026-12-25) walked through the text screen
with `random._os` and then read, wrote, started a shell and connected. Every one of those escapes is tried here from
inside the jail, on files, ports and variables this test creates for the purpose.

Linux has the full jail. Windows has a partial one, and its tests also pin what it does NOT contain. macOS keeps the
Seatbelt profile (tests/test_sandbox_pari.py)."""
import importlib.util, json, os, signal, socket, subprocess, sys, tempfile, textwrap, time, unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import jail

LINUX, WINDOWS = sys.platform == "linux", sys.platform == "win32"
STATUS = jail.jail_status() if LINUX or WINDOWS else {"contained": "no"}
JAILED = STATUS["contained"] != "no"
X86 = LINUX and os.uname().machine == "x86_64"
REPO = Path(jail.__file__).resolve().parent
# how the red team reached `os` past the screen, and a helper that says what each attempt did
HEAD = ("import random, sys\nos = random._os\n"
        "def attempt(name, f):\n"
        "    try:\n        r = f()\n    except BaseException as e:\n        print(name, 'BLOCKED', type(e).__name__, flush=True)\n"
        "    else:\n        print(name, 'ALLOWED', repr(r)[:200], flush=True)\n")


def has(module: str) -> bool:
    return importlib.util.find_spec(module) is not None


class Base(unittest.TestCase):
    def setUp(self):
        # under the home folder on Linux: a write below /tmp would succeed there, in the jail's own /tmp
        self._tmp = tempfile.TemporaryDirectory(prefix=".jail-test-", dir=Path.home() if LINUX else None)
        self.addCleanup(self._tmp.cleanup)
        self.tmp = Path(self._tmp.name).resolve()
        self.folder = self.tmp / "script"
        self.folder.mkdir()
        self.canary = self.tmp / "canary.txt"                       # outside the folder, made for these tests
        self.canary.write_text("canary")

    def argv(self, code: str, read_only=(), **options) -> list:
        script = self.folder / "s.py"
        script.write_text(textwrap.dedent(code), encoding="utf-8")
        return jail.jail_prefix(self.folder, read_only, **options) + [
            sys.executable, "-I", "-X", "utf8", "-c", f"exec(open({str(script)!r}, encoding='utf-8').read())"]

    def run_code(self, code: str, read_only=(), timeout=60, env=None, stdout=subprocess.PIPE, **options):
        return subprocess.run(self.argv(code, read_only, **options), stdout=stdout, stderr=subprocess.PIPE, text=True,
                              timeout=timeout, cwd=self.folder, env=env, encoding="utf-8")

    def ok(self, code: str, *a, **k) -> str:
        r = self.run_code(code, *a, **k)
        self.assertEqual(r.returncode, 0, r.stderr[-2000:])
        return r.stdout

    def blocked(self, code: str, count: int, *a, **k) -> str:
        """Every attempt ran and none succeeded."""
        out = self.ok(HEAD + textwrap.dedent(code), *a, **k)
        self.assertNotIn("ALLOWED", out)
        self.assertEqual(out.count("BLOCKED"), count, out)
        return out

    def beats(self) -> int:
        p = self.folder / "beat"
        return p.stat().st_size if p.exists() else 0

    def assert_dead(self):
        """The script appends to `beat` every 20 ms for as long as it lives."""
        self.assertGreater(self.beats(), 0, "the script never started")
        time.sleep(0.3)
        n = self.beats()
        time.sleep(0.5)
        self.assertEqual(self.beats(), n, "the script outlived its caller")


BEAT = "import time\nf = open('beat', 'a')\nwhile True:\n    f.write('x'); f.flush(); time.sleep(0.02)\n"


@unittest.skipUnless(JAILED, "no jail on this machine: " + str(STATUS.get("error")))
class NormalScripts(Base):
    def test_the_standard_library_and_the_folder(self):
        out = self.ok("""
            import collections, decimal, fractions, hashlib, itertools, json, math, multiprocessing, sqlite3, statistics, sys
            import dataclasses, threading, typing
            @dataclasses.dataclass
            class P:
                n: int
            t = [threading.Thread(target=lambda: None) for _ in range(20)]
            [x.start() for x in t]; [x.join() for x in t]
            open('out.txt', 'w').write('kept ≤')
            print(sum(1 for n in range(2, 1000) if all(n % d for d in range(2, math.isqrt(n) + 1))), __name__, P(3), '≤')
            """)
        self.assertEqual(out.strip(), "168 __main__ P(n=3) ≤")
        self.assertEqual((self.folder / "out.txt").read_text(encoding="utf-8"), "kept ≤")

    def test_a_folder_below_the_temporary_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "canary").write_text("canary")
            self.folder = Path(tmp).resolve() / "script"
            self.folder.mkdir()
            out = self.ok("open('kept', 'w').write('x')\ntry:\n    print(open('../canary').read())\nexcept OSError:\n    pass")
            self.assertTrue((self.folder / "kept").exists())
            if LINUX:
                self.assertEqual(out, "")

    def test_exit_codes_and_both_streams_pass_through(self):
        r = self.run_code("import sys\nsys.stdout.write('o' * 300000)\nsys.stderr.write('e' * 300000)\nsys.exit(7)")
        self.assertEqual((r.returncode, len(r.stdout), len(r.stderr)), (7, 300000, 300000))
        r = self.run_code("raise ValueError('mine')")
        self.assertEqual(r.returncode, 1)
        self.assertIn("ValueError: mine", r.stderr)

    def test_the_harness_passes_almost_no_environment(self):
        self.assertEqual(self.ok("print('ran')", env={"PATH": "/usr/bin:/bin", "HOME": str(self.folder)}).strip(), "ran")

    def test_stdin_is_empty_and_the_folder_is_the_working_directory(self):
        out = self.ok("import os, sys\nprint(repr(sys.stdin.read()), os.path.realpath(os.getcwd()))")
        self.assertEqual(out.strip(), f"'' {os.path.realpath(self.folder)}")

    def test_a_named_directory_is_importable_and_read_only(self):
        site = self.tmp / "site"
        site.mkdir()
        (site / "solverlib.py").write_text("ANSWER = 42\n")
        out = self.ok(f"import sys\nsys.path.insert(0, {str(site)!r})\nimport solverlib\nprint(solverlib.ANSWER)\n"
                      f"try:\n    open({str(site / 'solverlib.py')!r}, 'w')\nexcept OSError:\n    print('read-only')", [site])
        self.assertEqual(out.split(), ["42", "read-only"])
        self.assertEqual((site / "solverlib.py").read_text(), "ANSWER = 42\n")

    def packages(self, module: str, code: str) -> str:
        spec = importlib.util.find_spec(module)
        site = str(Path(spec.origin).resolve().parent.parent)
        return self.ok(f"import sys\nsys.path.insert(0, {site!r})\n" + textwrap.dedent(code), [site])

    @unittest.skipUnless(has("numpy"), "numpy")
    def test_numpy(self):
        self.assertIn("300", self.packages("numpy", """
            import numpy as np
            a = np.eye(300) @ np.eye(300)                           # large enough to start BLAS threads
            print(int(np.linalg.matrix_rank(a)))"""))

    @unittest.skipUnless(has("sympy"), "sympy")
    def test_sympy(self):
        self.assertIn("{2: 2, 3: 1, 5: 1}", self.packages("sympy", "import sympy\nprint(dict(sympy.factorint(60)))"))

    @unittest.skipUnless(has("pysat"), "pysat")
    def test_pysat(self):
        self.assertIn("False", self.packages("pysat", """
            from pysat.solvers import Cadical153
            with Cadical153(bootstrap_with=[[1], [-1]]) as s:
                print(s.solve())"""))

    @unittest.skipUnless(has("cypari2"), "cypari2")
    def test_cypari2(self):
        self.assertIn("[[-1, -1], [1, 0]]", self.packages("cypari2", """
            from cypari2 import Pari
            print(Pari()('thue(thueinit(x^3-2,1),1)'))"""))

    def test_the_start_costs_little(self):
        def seconds(argv):
            t = time.perf_counter()
            subprocess.run(argv, check=True, cwd=self.folder, stdin=subprocess.DEVNULL)
            return time.perf_counter() - t
        plain = [sys.executable, "-I", "-c", "pass"]
        prefix = jail.jail_prefix(self.folder)
        extra = min(seconds(prefix + plain) for _ in range(7)) - min(seconds(plain) for _ in range(7))
        self.assertLess(extra, 0.3)                                 # 0.03 s on Linux, 0.06 s on Windows when idle


@unittest.skipUnless(JAILED, "no jail on this machine: " + str(STATUS.get("error")))
class EscapesBlockedEverywhere(Base):
    def test_writing_outside_the_folder(self):
        home = Path.home() / f".jail-test-{os.getpid()}"
        self.addCleanup(lambda: home.unlink(missing_ok=True))
        self.blocked(f"""
            attempt('overwrite', lambda: open({str(self.canary)!r}, 'w').write('x'))
            attempt('delete', lambda: os.remove({str(self.canary)!r}))
            attempt('create', lambda: open({str(self.tmp / 'new.txt')!r}, 'w').write('x'))
            attempt('home', lambda: open({str(home)!r}, 'w').write('x'))
            attempt('repository', lambda: open({str(REPO / 'jail.py')!r}, 'a').close())
            attempt('interpreter', lambda: open(os.__file__, 'a').close())
            """, 6)
        self.assertEqual(self.canary.read_text(), "canary")
        self.assertEqual(sorted(p.name for p in self.tmp.iterdir()), ["canary.txt", "script"])
        self.assertFalse(home.exists())

    def test_starting_a_shell_or_any_program(self):
        out = self.ok(HEAD + """
import subprocess
attempt('python', lambda: subprocess.run([sys.executable, '-c', 'print(1)']))
attempt('shell', lambda: subprocess.run('echo hi', shell=True))
print('system', 'started' if os.system('echo started') == 0 else 'refused')
""")
        self.assertNotIn("ALLOWED", out)
        self.assertIn("system refused", out)
        self.assertNotIn("started", out)

    def test_filling_memory(self):
        out = self.ok("""
            held = []
            try:
                for _ in range(40):
                    held.append(bytearray(64 << 20))
            except MemoryError:
                n = len(held); held = None
                print('stopped at', n * 64)
            """, mem=768 << 20)
        self.assertLess(int(out.split()[-1]), 768)

    def test_the_cpu_limit_ends_a_busy_script(self):
        t = time.time()
        r = self.run_code("while True: pass", cpu=1)
        self.assertNotEqual(r.returncode, 0)
        self.assertLess(time.time() - t, 20)

    def test_the_callers_environment_is_not_passed_on(self):
        out = self.ok("import os\nprint(dict(os.environ))", env={**os.environ, "JAIL_TEST_SECRET": "hunter2"})
        self.assertNotIn("hunter2", out)
        self.assertNotIn("JAIL_TEST_SECRET", out)

    def test_a_timeout_leaves_no_process(self):
        with self.assertRaises(subprocess.TimeoutExpired) as e:
            self.run_code("print('partial', flush=True)\n" + BEAT, timeout=2)
        self.assertIn("partial", str(e.exception.stdout))
        self.assert_dead()

    def test_killing_the_outer_process_ends_the_script(self):
        p = subprocess.Popen(self.argv(BEAT), cwd=self.folder)
        for _ in range(200):
            if self.beats():
                break
            time.sleep(0.05)
        p.kill()
        p.wait(10)
        self.assert_dead()


@unittest.skipUnless(LINUX and JAILED, "the Linux jail")
class LinuxEscapes(Base):
    def test_every_layer_is_active(self):
        self.assertEqual(STATUS["contained"], "yes" if X86 else "partial", STATUS)
        self.assertEqual({k for k, v in STATUS["layers"].items() if v != "active"}, set() if X86 else {"seccomp filter"})

    def test_reading_outside_the_folder(self):
        with tempfile.NamedTemporaryFile("w", dir=Path.home(), prefix=".jail-test-") as secret:
            secret.write("canary")
            secret.flush()
            self.blocked(f"""
                attempt('home', lambda: open({secret.name!r}).read())
                attempt('beside', lambda: open({str(self.canary)!r}).read())
                attempt('climb', lambda: open('../canary.txt').read())
                attempt('repository', lambda: open({str(REPO / 'jail.py')!r}).read())
                attempt('passwd', lambda: open('/etc/passwd').read())
                for d in ('/mnt', '/init', '/run', '/root', '/var', '/sys', '/bin', '/usr/bin/env', '/proc/sys', '/dev/sda',
                          '/usr/lib/wsl/lib', '/dev/shm'):
                    attempt(d, lambda: os.stat(d))
                attempt('old root', lambda: open('/proc/1/root/etc/passwd').read())
                """, 18)
        self.assertEqual(self.ok("import os\nprint(os.listdir('..'), os.listdir('/tmp'))").strip(), "['script'] []")

    def test_other_processes_and_their_environment(self):
        out = self.blocked("""
            import ctypes, glob
            libc = ctypes.CDLL(None, use_errno=True)
            def call(name, *a):
                if getattr(libc, name)(*a) < 0:
                    raise OSError(ctypes.get_errno())
            print(sorted(p for p in os.listdir('/proc') if p.isdigit()))
            attempt('environ of init', lambda: open('/proc/1/environ').read())
            attempt('memory of init', lambda: open('/proc/1/mem', 'rb'))
            attempt('files of init', lambda: os.listdir('/proc/1/fd'))
            attempt('ptrace attach', lambda: call('ptrace', 16, 1, 0, 0))
            attempt('ptrace traceme', lambda: call('ptrace', 0, 0, 0, 0))
            print('own', open('/proc/self/environ').read())
            """, 5, env={**os.environ, "JAIL_TEST_SECRET": "hunter2"})
        self.assertIn("['1', '2']", out)
        self.assertNotIn("hunter2", out)

    def test_the_network(self):
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            s.listen()
            s.settimeout(0.3)
            self.blocked(f"""
                import _socket
                def connect(family, address):
                    s = _socket.socket(family, _socket.SOCK_STREAM); s.connect(address)
                attempt('localhost', lambda: connect(_socket.AF_INET, ('127.0.0.1', {s.getsockname()[1]})))
                attempt('unix', lambda: connect(_socket.AF_UNIX, '/run/docker.sock'))
                attempt('vsock', lambda: connect(40, (2, 1)))
                attempt('pair', lambda: _socket.socketpair())
                """, 4)
            with self.assertRaises(OSError):
                s.accept()

    def test_forking_without_bound(self):
        out = self.ok(HEAD + """
import time
n = 0
for _ in range(300):
    try:
        pid = os.fork()
    except OSError:
        continue
    if pid == 0:
        time.sleep(1); os._exit(0)
    n += 1
print('children', n)
""")
        self.assertLessEqual(int(out.split()[-1]), 0 if X86 else jail.TASKS)

    def test_windows_programs_do_not_start(self):
        """WSL registers /init for every file that starts with MZ, with a flag that works in any mount namespace."""
        self.blocked("""
            open('prog.exe', 'wb').write(b'MZ' + bytes(200)); os.chmod('prog.exe', 0o755)
            attempt('exe', lambda: os.execv('./prog.exe', ['prog.exe']))
            attempt('interop socket', lambda: os.listdir('/run/WSL'))
            attempt('init', lambda: os.stat('/init'))
            attempt('binfmt', lambda: os.listdir('/proc/sys/fs/binfmt_misc'))
            """, 4)

    def test_links_and_special_files_in_the_folder(self):
        (self.folder / "planted").symlink_to(self.canary)           # one that was there before
        self.blocked(f"""
            attempt('follow', lambda: open('planted').read())
            attempt('write through', lambda: open('planted', 'w'))
            """, 2)
        if X86:                                                     # what the harness would follow or hang on later
            self.blocked(f"""
                attempt('symlink', lambda: os.symlink({str(self.canary)!r}, 'runs.log'))
                attempt('hard link', lambda: os.link('s.py', 'other'))
                attempt('fifo', lambda: os.mkfifo('NOTEBOOK.md'))
                """, 3)
        self.assertEqual(self.canary.read_text(), "canary")

    def test_the_files_the_harness_runs_stay_as_they_were(self):
        """`run.sh` and `runner.py` lie in a session's folder and run outside the jail."""
        for name in ("runner.py", "run.sh"):
            (self.folder / name).write_text("original")
        self.blocked("""
            for name in ('runner.py', 'run.sh'):
                attempt('write', lambda: open(name, 'w'))
                attempt('delete', lambda: os.remove(name))
                attempt('replace', lambda: os.replace('s.py', name))
                attempt('move', lambda: os.rename(name, 'gone'))
            attempt('move the folder', lambda: os.rename(os.getcwd(), os.getcwd() + '2'))
            """, 9)
        self.assertEqual([(self.folder / n).read_text() for n in ("runner.py", "run.sh")], ["original"] * 2)

    def test_a_folder_that_ignores_case_is_refused(self):
        """The bind protects one spelling of a name. A second name for the file stands in for a Windows or Mac disk."""
        (self.folder / "run.sh").write_text("original")
        os.link(self.folder / "run.sh", self.folder / "RUN.SH")
        r = self.run_code("print('ran')")
        self.assertEqual((r.returncode, r.stdout), (jail.REFUSED, ""))
        self.assertIn("ignores case", r.stderr)
        with patch.object(jail, "_has_other_name", return_value=True), self.assertRaisesRegex(jail.JailUnavailable, "ignores case"):
            jail.ensure(self.folder)                                        # said before a model call is paid for
        jail.ensure(self.folder)
        self.assertEqual(sorted(p.name for p in self.folder.iterdir()), ["RUN.SH", "run.sh", "s.py"])
        (self.folder / "RUN.SH").unlink()
        (self.folder / "RUN.SH").write_text("another file")
        self.assertEqual(self.run_code("print('ran')").stdout, "ran\n")

    def test_it_dies_with_the_process_that_called_it(self):
        (self.folder / "s.py").write_text("import time\nwhile True:\n    open('beat', 'a').write('x'); time.sleep(.02)\n")
        argv = jail.jail_prefix(str(self.folder)) + [sys.executable, "-I", str(self.folder / "s.py")]
        caller = subprocess.Popen([sys.executable, "-c", "import subprocess, sys; subprocess.run(sys.argv[1:])", *argv])
        self.addCleanup(caller.kill)
        beat = self.folder / "beat"
        end = time.time() + 20
        while not (beat.exists() and beat.stat().st_size) and time.time() < end:
            time.sleep(.05)
        caller.kill()
        caller.wait()
        time.sleep(.5)
        size = beat.stat().st_size
        time.sleep(.5)
        self.assertEqual((size > 0, beat.stat().st_size), (True, size))

    def test_limits_on_files(self):
        out = self.blocked(f"""
            f = open('big', 'wb')
            attempt('a huge file', lambda: (f.seek({jail.FILE_BYTES} + 1), f.write(b'x'), f.flush()))
            attempt('many open files', lambda: [open('s.py') for _ in range({jail.OPEN_FILES} + 1)])
            v = os.statvfs('/tmp'); print('tmp', v.f_blocks * v.f_frsize)
            """, 2)
        self.assertEqual(int(out.split()[-1]), jail.TMP_BYTES)

    def test_signals_pass_through(self):
        for code, sig in (("import os; os.kill(os.getpid(), 15)", 15), ("import os; os.abort()", 6),
                          ("import ctypes; ctypes.string_at(0)", 11), ("import os; os.kill(os.getpid(), 9)", 9)):
            self.assertEqual(self.run_code(code).returncode, -sig)

    def test_a_script_that_tries_to_outlive_its_caller(self):
        stubborn = ("import ctypes, os, signal\nfor s in range(1, 32):\n    try:\n        signal.signal(s, signal.SIG_IGN)\n"
                    "    except (OSError, ValueError):\n        pass\nctypes.CDLL(None).prctl(1, 0, 0, 0, 0)\n"
                    "try:\n    os.setsid()\nexcept OSError:\n    pass\n" + BEAT)
        for how in (lambda p: p.terminate(), lambda p: p.send_signal(signal.SIGINT), lambda p: os.killpg(p.pid, signal.SIGTERM),
                    lambda p: os.killpg(p.pid, signal.SIGKILL)):
            (self.folder / "beat").unlink(missing_ok=True)
            p = subprocess.Popen(self.argv(stubborn), cwd=self.folder, start_new_session=True)
            for _ in range(200):
                if self.beats():
                    break
                time.sleep(0.05)
            how(p)
            p.wait(10)
            self.assert_dead()

    def test_a_signal_to_the_process_group_stays_inside(self):
        """`kill(0, sig)` reaches the caller's whole group, across the pid namespace, unless the script has its own."""
        caller = ("import json, subprocess, sys\nr = subprocess.run(json.loads(sys.argv[1]))\nprint('caller alive', r.returncode)")
        r = subprocess.run([sys.executable, "-c", caller, json.dumps(self.argv("import os\nos.kill(0, 9)"))], text=True,
                           capture_output=True, start_new_session=True, cwd=self.folder, timeout=60)
        self.assertEqual(r.stdout.strip(), "caller alive -9", (r.returncode, r.stderr))

    def test_descriptors_the_caller_left_open_are_closed(self):
        with open(self.canary) as f:
            os.set_inheritable(f.fileno(), True)
            argv = self.argv("import os\nprint(sorted(int(x) for x in os.listdir('/proc/self/fd')))")
            r = subprocess.run(argv, capture_output=True, text=True, close_fds=False, cwd=self.folder)
        self.assertIn(r.stdout.strip(), ("[0, 1, 2, 3]", "[0, 1, 2, 3, 4]"))        # 3 and 4: this script and its listing

    @unittest.skipUnless(X86, "x86_64 system call numbers")
    def test_system_calls_made_directly(self):
        """What a script reaches through ctypes, without the C library's own checks."""
        calls = {"fork": (57,), "clone": (56, 17, 0, 0, 0, 0), "clone3": (435, 0, 88), "unshare user": (272, 0x10000000),
                 "setns": (308, 0, 0), "mount": (165, 0, 0, 0, 0, 0), "umount": (166, 0, 0), "socket": (41, 2, 1, 0),
                 "io_uring": (425, 8, 0), "memfd": (319, 0, 0), "memfd_secret": (447, 0), "shmget": (29, 0, 4096, 0o1600),
                 "userfaultfd": (323, 0), "bpf": (321, 0, 0, 0), "perf": (298, 0, 0, 0, 0, 0), "keyctl": (250, 0, 0),
                 "process_vm_readv": (310, 1, 0, 0, 0, 0, 0), "open_by_handle_at": (304, 0, 0, 0), "personality": (135, 0),
                 "execve": (59, 0, 0, 0), "execveat": (322, 3, 0, 0, 0, 0), "not yet invented": (600,)}
        out = self.ok(HEAD + f"""
import ctypes
libc = ctypes.CDLL(None, use_errno=True)
for name, a in {calls!r}.items():
    r = libc.syscall(*[ctypes.c_long(x) for x in a])
    if r == 0 and name in ('fork', 'clone'):
        os._exit(0)
    print(name, 'ALLOWED' if r >= 0 else ctypes.get_errno())
""")
        for line in out.splitlines():
            self.assertIn(line.rsplit(" ", 1)[1], ("1", "38"), line)        # EPERM or ENOSYS, from the filter itself

    @unittest.skipUnless(X86, "x86_64 system call numbers")
    def test_the_one_allowed_exec_cannot_be_used_again(self):
        out = self.ok(HEAD + f"""
import ctypes, resource
f = os.open(sys.executable, os.O_RDONLY)
attempt('dup2', lambda: os.dup2(f, {jail.EXEC_FD}))
attempt('raise the limit', lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (1024, 1024)))
libc = ctypes.CDLL(None, use_errno=True)
r = libc.syscall(ctypes.c_long(322), ctypes.c_long({jail.EXEC_FD}), b'', None, None, ctypes.c_long(0x1000))
print('execveat', r, ctypes.get_errno())
""")
        self.assertEqual(out.count("BLOCKED"), 2, out)
        self.assertIn("execveat -1 9", out)                                 # EBADF: the descriptor is gone for good

    @unittest.skipUnless(X86, "x86_64 system call numbers")
    def test_an_exec_by_absolute_path_stays_in_the_jail(self):
        inner = HEAD + "import socket\nattempt('fork', os.fork)\nattempt('network', socket.socket)\nprint('second')"
        out = self.ok(f"""
import ctypes, os, sys
argv = (ctypes.c_char_p * 5)(sys.executable.encode(), b'-I', b'-c', {inner!r}.encode(), None)
ctypes.CDLL(None).syscall(ctypes.c_long(322), ctypes.c_long({jail.EXEC_FD}), os.path.realpath(sys.executable).encode(), argv, None, ctypes.c_long(0))
print('no exec')
""")
        self.assertIn("second", out)
        self.assertEqual((out.count("BLOCKED"), out.count("ALLOWED")), (2, 0), out)

    @unittest.skipUnless(X86, "x86_64 system call numbers")
    def test_other_system_call_tables_kill_the_script(self):
        x32 = "import ctypes\nctypes.CDLL(None).syscall(ctypes.c_long(0x40000000 + 39))\nprint('ALLOWED')"
        i386 = ("import ctypes, mmap\nm = mmap.mmap(-1, 4096, prot=7)\nm.write(bytes([0xb8, 20, 0, 0, 0, 0xcd, 0x80, 0xc3]))\n"
                "ctypes.CFUNCTYPE(ctypes.c_long)(ctypes.addressof(ctypes.c_char.from_buffer(m)))()\nprint('ALLOWED')")
        for code in (x32, i386):
            r = self.run_code(code)
            self.assertIn(r.returncode, (-signal.SIGSYS, -signal.SIGSEGV))
            self.assertEqual(r.stdout, "")

    def test_typing_into_the_callers_terminal(self):
        import fcntl, pty, termios
        code = ("import fcntl, termios\ntry:\n    fcntl.ioctl(1, termios.TIOCSTI, b'x')\nexcept OSError:\n    print('BLOCKED')\n"
                "else:\n    print('ALLOWED')")

        def through_a_terminal(argv):
            main, sub = pty.openpty()
            try:
                p = subprocess.Popen(argv, stdin=sub, stdout=sub, stderr=sub, cwd=self.folder, start_new_session=True,
                                     preexec_fn=lambda: fcntl.ioctl(0, termios.TIOCSCTTY, 0))
                p.wait(30)
                return os.read(main, 4096).decode()
            finally:
                os.close(main)
                os.close(sub)
        self.assertIn("BLOCKED", through_a_terminal(self.argv(code)))


@unittest.skipUnless(LINUX and JAILED, "the Linux jail")
class FailClosed(Base):
    def broken(self, patch_code: str):
        """Run a script through the jail with one of its steps broken."""
        argv = self.argv("print('RAN')")
        i = argv.index("-c") + 1
        argv[i] = argv[i].replace("jail.main()", "exec(" + repr(patch_code) + ");jail.main()")
        return subprocess.run(argv, capture_output=True, text=True, cwd=self.folder, timeout=60)

    def test_any_step_that_fails_refuses_the_script(self):
        self.assertIn("RAN", self.broken("pass").stdout)
        steps = [f"real = jail._call\ndef f(name, *a):\n    if name == {name!r}: raise OSError(1, 'broken ' + name)\n"
                 "    return real(name, *a)\njail._call = f"
                 for name in ("unshare", "mount", "pivot_root", "umount2", "sethostname", "prctl", "capset")]
        steps += [f"def f(*a, **k): raise OSError(1, 'broken')\njail.{name} = f"
                  for name in ("_build_root", "_mounts", "_drop_privileges", *(["_seccomp"] if X86 else []))]
        # a remount that silently does nothing: the table is read again, so this is noticed
        steps.append("real = jail._mount\ndef f(src, dst, fs, flags, data=None):\n    if not flags & jail.MS_REMOUNT: "
                     "real(src, dst, fs, flags, data)\njail._mount = f")
        for step in steps:
            r = self.broken(step)
            self.assertEqual((r.returncode, r.stdout), (jail.REFUSED, ""), step)
            self.assertIn("jail: refused to run the script", r.stderr)

    def test_folders_that_would_give_too_much_are_refused(self):
        home = os.path.realpath(os.path.expanduser("~"))
        for folder in ("/", "/tmp", "/usr/lib", "/etc", home, os.path.dirname(home), str(REPO), str(self.tmp / "missing")):
            r = subprocess.run(jail.jail_prefix(folder) + [sys.executable, "-I", "-c", "print('RAN')"], capture_output=True, text=True)
            self.assertEqual((r.returncode, r.stdout), (jail.REFUSED, ""), folder)
        r = self.run_code("print('RAN')", [home])
        self.assertEqual((r.returncode, r.stdout), (jail.REFUSED, ""))


@unittest.skipUnless(WINDOWS and JAILED, "Windows")
class WindowsJob(Base):
    def test_the_status_names_what_is_not_contained(self):
        self.assertEqual(STATUS["contained"], "partial")
        self.assertEqual({v for v in STATUS["layers"].values()}, {"active"})
        gaps = " ".join(STATUS["not_contained"])
        for gap in ("reading any file", "network", "LocalLow", "the harness runs"):
            self.assertIn(gap, gaps)

    def test_the_registry_is_not_writable(self):
        self.blocked("""
            import winreg
            attempt('registry', lambda: winreg.DeleteKey(winreg.HKEY_CURRENT_USER,
                    winreg.CreateKey(winreg.HKEY_CURRENT_USER, 'Software\\\\jail-test') and 'Software\\\\jail-test'))
            """, 1)

    def test_a_crash_code_passes_through(self):
        self.assertEqual(self.run_code("import ctypes; ctypes.windll.kernel32.ExitProcess(0xC0000005)").returncode, 0xC0000005)

    def test_folders_that_would_give_too_much_are_refused(self):
        for folder in (Path.home(), REPO, "C:\\", "C:\\Windows\\Temp"):
            r = subprocess.run(jail.jail_prefix(folder) + [sys.executable, "-I", "-c", "print('RAN')"], capture_output=True, text=True)
            self.assertEqual((r.returncode, r.stdout), (jail.REFUSED, ""), str(folder))


class Api(unittest.TestCase):
    BROKEN = {"contained": "no", "mechanism": "none", "layers": {}, "not_contained": ["everything"], "notes": [], "error": "test"}

    def test_the_prefix_is_a_plain_command_line(self):
        a = jail.jail_prefix("/__SANDBOX_DIR__", ["/some/site"], mem=1 << 30, cpu=60)
        self.assertTrue(all(isinstance(x, str) for x in a))
        self.assertIn("/__SANDBOX_DIR__", a)                        # a placeholder survives; the explore runner fills it in
        self.assertEqual(a[a.index("--ro") + 1], "/some/site")
        self.assertEqual(a[-1], "--")
        self.assertEqual(a[a.index("--mem") + 1], str(1 << 30))

    def test_only_the_explicit_variable_allows_an_uncontained_run(self):
        env = {k: v for k, v in os.environ.items() if k != jail.OVERRIDE}
        with patch.object(jail, "_STATUS", self.BROKEN):
            with patch.dict(os.environ, env, clear=True):
                self.assertNotEqual(jail.jail_prefix("/x"), [])     # it will refuse at run time
                self.assertRaises(jail.JailUnavailable, jail.ensure)
                self.assertFalse(jail.jail_status()["override"])
                os.environ[jail.OVERRIDE] = "yes"                   # only "1" counts
                self.assertNotEqual(jail.jail_prefix("/x"), [])
                os.environ[jail.OVERRIDE] = "1"
                self.assertEqual(jail.jail_prefix("/x"), [])
                self.assertTrue(jail.ensure()["override"])
                self.assertIn("UNCONTAINED", jail.describe())

    @unittest.skipUnless(JAILED, "needs a jail")
    def test_a_working_jail_is_used_even_with_the_variable_set(self):
        with patch.dict(os.environ, {jail.OVERRIDE: "1"}):
            self.assertNotEqual(jail.jail_prefix("/x"), [])
            self.assertEqual(jail.jail_status(refresh=True)["contained"], STATUS["contained"])

    def test_a_bad_command_line_is_refused(self):
        for tail in ([], ["--folder"], ["--what", "x", "--"], ["--folder", "/x", "--mem", "1", "--cpu", "1", "--"]):
            r = subprocess.run([sys.executable, "-I", str(REPO / "jail.py"), *tail], capture_output=True, text=True)
            self.assertEqual(r.returncode, jail.REFUSED, r.stderr)


if __name__ == "__main__":
    unittest.main()
