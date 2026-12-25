#!/usr/bin/env python3
"""Containment for model-written scripts, enforced by the kernel. Standard library only, no root, nothing to install.

    prefix = jail.jail_prefix(folder, read_only=[site_dir])        # an argv prefix, like `sandbox-exec -p ...`
    subprocess.run(prefix + [sys.executable, "-I", "-c", code], ...)
    jail.jail_status()      # which layers are active here, measured by running a probe inside the jail
    jail.ensure()           # the same, but raises JailUnavailable when scripts would be refused

The static text screen reads a script's source, so it cannot see a name built at run time (`random._os` walks through
it). This file is what stops such a script. Linux needs unprivileged user namespaces (WSL2 has them).

LINUX. Three processes: the caller's child (outside), a small init (pid 1 inside) and the script (pid 2).
  namespaces  user, mount, pid, net, ipc, uts. No network but a loopback that is down, and no other process in sight.
  root        a fresh read-only tmpfs. Read-only binds: /usr/lib*, /usr/local/lib, /lib*, the interpreter, a few files
              of /etc, and the directories named by the caller. No /bin/sh, no home, no /mnt, no /init, no /run.
  folder      the script's folder, at its own path: the only writable place that survives. /tmp is a small tmpfs. Both
              are noexec. The files in PROTECTED stay read-only, because the harness runs them outside the jail.
  /proc       fresh, read-only, processes only (no /proc/sys, so no binfmt_misc).
  privileges  no_new_privs, every capability dropped, no nested user namespace.
  limits      address space, CPU time, file size, open files, tasks; no core dumps.
  seccomp     x86_64 only; elsewhere skipped, and `jail_status` says so. Refuses fork, exec, sockets, ptrace, mounts,
              symlinks, memory that RLIMIT_AS does not count (memfd, SysV shm), and terminal input injection.
  lifetime    init dies with the outer process, and everything inside dies with init. The script cannot undo that. It has
              its own session: a process group reaches across a pid namespace, so `kill(0, 9)` would end the harness.
  environment rebuilt from a short list. stdin is /dev/null.

WINDOWS. PARTIAL. A Job Object (dies with the caller, one process, memory, CPU) and a low-integrity token without
privileges: no child process, and no write except to the script's folder and what Windows marks low already (AppData\\LocalLow
and other scripts' folders). NOT contained: reading any file the user can read, the network, and PROTECTED, because
whoever may write to a folder may replace a file in it. Run the harness inside WSL for full containment.

macOS. `harness.sandbox_prefix` keeps its Seatbelt profile. This file only refuses when sandbox-exec is missing.

FAIL CLOSED. If a layer the platform should have cannot be set up, the script does not run: exit 125, with one line on
stderr that starts with `jail: refused`. Only ERDOS_ALLOW_UNCONTAINED=1 changes that. It allows a run without
containment where the jail does not work; `jail_status` then reports `contained: no`. A working jail is still used."""
import os, sys

REFUSED = 125
OVERRIDE = "ERDOS_ALLOW_UNCONTAINED"
GIB = 1 << 30
CPU_SECONDS = 48 * 3600                     # a backstop: every caller has its own wall-clock timeout
FILE_BYTES = 1 * GIB
TMP_BYTES = 256 << 20
TASKS = 256                                 # threads: numpy's BLAS starts one per core
OPEN_FILES = 200
EXEC_FD = 250                               # above OPEN_FILES on purpose, see _seccomp_filter
ANY_CASE = ("ignores case in file names, so a script could rewrite a protected file under another spelling. Use a disk that "
            "tells upper from lower case (in WSL: a folder under your home, not under /mnt)")
PROTECTED = ("runner.py", "run.sh", "check.sh")          # files in a session's folder that run OUTSIDE the jail
PASS_ENV = ("LANG", "LC_ALL", "LC_CTYPE", "TZ", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS")


class JailUnavailable(RuntimeError):
    pass


def refuse(why: str):
    sys.stderr.write(f"jail: refused to run the script: {why}\n")
    sys.stderr.flush()
    os._exit(REFUSED)


# ------------------------------------------------------------------------------------------------ the API

def default_memory() -> int:
    """Half of this machine's memory, between 2 and 8 GiB. ERDOS_JAIL_MEM_GB overrides it."""
    try:
        return int(float(os.environ["ERDOS_JAIL_MEM_GB"]) * GIB)
    except (KeyError, ValueError):
        pass
    try:
        total = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
    except (AttributeError, ValueError, OSError):
        total = 8 * GIB
    return max(2 * GIB, min(8 * GIB, total // 2))


def jail_prefix(folder, read_only=(), *, mem: int | None = None, cpu: int | None = None,
                protect=PROTECTED) -> list[str]:
    """The argv prefix that runs a command jailed in `folder`. `read_only` names extra directories the script may read
    (the site directory of pysat or cypari2). Building the prefix never fails; an unusable jail refuses at run time.
    `folder` goes into the command line untouched, so a placeholder can be replaced later."""
    if os.environ.get(OVERRIDE) == "1" and jail_status()["contained"] == "no":
        return []
    extra = [str(p) for p in read_only if p]
    # an interpreter outside /usr (pyenv, conda, a virtual environment) has to be visible too
    for p in (sys.base_prefix, sys.base_exec_prefix, sys.prefix, sys.exec_prefix):
        if p not in extra and p not in ("/usr", "/usr/local"):
            extra.append(p)
    # `-c` and an import, not the file itself: the compiled module is cached, which saves about 15 ms a run
    boot = f"import sys;sys.path.append({os.path.dirname(os.path.abspath(__file__))!r});import jail;jail.main()"
    argv = [os.path.realpath(sys.executable), "-I", "-S", "-c", boot, "--folder", str(folder)]
    for p in extra:
        argv += ["--ro", p]
    for name in protect:
        argv += ["--protect", name]
    return argv + ["--mem", str(int(mem or default_memory())), "--cpu", str(int(cpu or CPU_SECONDS)), "--"]


_STATUS: dict | None = None

# runs inside the jail and reports what it can see
_PROBE = r"""
import json, os, sys
s = dict(l.split(":\t", 1) for l in open("/proc/self/status").read().splitlines() if ":\t" in l)
import resource as r
print(json.dumps({"ns": {n: os.readlink("/proc/self/ns/" + n) for n in ("user", "mnt", "pid", "net", "ipc", "uts")},
    "nnp": s.get("NoNewPrivs", "?"), "seccomp": s.get("Seccomp", "?"),
    "caps": [s[k] for k in ("CapInh", "CapPrm", "CapEff", "CapBnd", "CapAmb")],
    "limits": {k: r.getrlimit(getattr(r, "RLIMIT_" + k))[1] for k in ("AS", "CPU", "FSIZE", "NOFILE", "NPROC", "CORE")},
    "outside": [p for p in sys.argv[1:] if os.path.exists(p)]}))
"""
_PROBE_WINDOWS = r"""
import ctypes, json, os, struct, subprocess, sys
from ctypes import wintypes as w
k, a = ctypes.WinDLL("kernel32"), ctypes.WinDLL("advapi32")
k.GetCurrentProcess.restype = w.HANDLE
job, n, token = ctypes.create_string_buffer(144), w.DWORD(), w.HANDLE()
k.QueryInformationJobObject(None, 9, job, 144, None)
a.OpenProcessToken(w.HANDLE(k.GetCurrentProcess()), 8, ctypes.byref(token))
privileges = ctypes.create_string_buffer(4096)
a.GetTokenInformation(token, 3, privileges, 4096, ctypes.byref(n))
def works(f):
    try:
        f()
        return True
    except OSError:
        return False
print(json.dumps({"flags": struct.unpack_from("I", job, 16)[0], "privileges": struct.unpack_from("I", privileges)[0],
    "write": works(lambda: open(sys.argv[1], "a").close()), "inside": works(lambda: open("x", "w").close()),
    "child": works(lambda: subprocess.Popen([sys.executable, "-c", ""]).wait())}))
"""


def jail_status(refresh: bool = False) -> dict:
    """What contains a script on this machine, measured once by running a probe in the jail:
    `contained` ("yes", "partial" or "no"), `layers` (name -> "active" or why not), `not_contained`, `notes`, `error`,
    and `override`, true when ERDOS_ALLOW_UNCONTAINED=1 lets scripts run although `contained` is "no"."""
    global _STATUS
    if _STATUS is None or refresh:
        try:
            _STATUS = _measure()
        except Exception as e:                                          # noqa: BLE001 - a broken probe is "no"
            _STATUS = {"contained": "no", "mechanism": "none", "layers": {}, "not_contained": ["everything"],
                       "notes": [], "error": f"{type(e).__name__}: {e}"}
    return {**_STATUS, "platform": f"{sys.platform}-{_machine()}",
            "override": _STATUS["contained"] == "no" and os.environ.get(OVERRIDE) == "1"}


def ensure(folder=None) -> dict:
    """`jail_status()`, or JailUnavailable when every script would be refused, for `folder` in particular: the directory
    the sessions' folders will lie in. Call it before paying for a model call."""
    s = jail_status()
    if s["contained"] == "no" and not s["override"]:
        raise JailUnavailable(f"model-written scripts cannot be contained here: {s['error']}. "
                              f"Set {OVERRIDE}=1 to run them without containment.")
    if folder and sys.platform == "linux" and s["contained"] != "no":
        import tempfile
        with tempfile.TemporaryDirectory(prefix=".jail-probe-", dir=folder) as tmp:
            open(os.path.join(tmp, "run.sh"), "w").close()
            if _has_other_name(os.path.join(tmp, "run.sh")):
                raise JailUnavailable(f"{folder} {ANY_CASE}")
    return s


def describe(s: dict | None = None) -> str:
    """One line for logs."""
    s = s or jail_status()
    if s["contained"] == "no":
        return ("UNCONTAINED model-written scripts (" + OVERRIDE + "=1)" if s["override"] else
                "scripts are refused") + f": {s['error']}"
    off = [f"{k} {v}" for k, v in s["layers"].items() if v != "active"]
    return (f"{s['mechanism']}, contained: {s['contained']}; active: "
            + ", ".join(k for k, v in s["layers"].items() if v == "active")
            + ("; " + "; ".join(off) if off else "")
            + ("; NOT contained: " + ", ".join(s["not_contained"]) if s["not_contained"] else ""))


def _machine() -> str:
    return os.uname().machine if hasattr(os, "uname") else os.environ.get("PROCESSOR_ARCHITECTURE", "?")


def _measure() -> dict:
    import json, subprocess, tempfile
    base = {"contained": "no", "mechanism": "none", "layers": {}, "not_contained": ["everything"], "notes": [], "error": ""}
    if sys.platform == "darwin":
        if not os.path.exists("/usr/bin/sandbox-exec"):
            return {**base, "error": "/usr/bin/sandbox-exec is missing"}
        return {**base, "contained": "yes", "mechanism": "macos-seatbelt (harness.sandbox_prefix)",
                "layers": {"seatbelt": "active"}, "not_contained": ["memory", "CPU time", "disk space"]}
    if sys.platform not in ("linux", "win32"):
        return {**base, "error": f"no containment for {sys.platform}"}
    override = os.environ.pop(OVERRIDE, None)                   # the probe must test the jail, not the way around it
    try:
        with tempfile.TemporaryDirectory(prefix="jail-probe-") as tmp:
            folder, canary = os.path.join(tmp, "folder"), os.path.join(tmp, "canary")
            os.mkdir(folder)
            open(canary, "w").close()
            r = subprocess.run(jail_prefix(folder) + [sys.executable, "-I", "-c",
                                                      _PROBE if sys.platform == "linux" else _PROBE_WINDOWS,
                                                      canary, os.path.abspath(__file__)], capture_output=True, text=True,
                               timeout=60, cwd=folder, stdin=subprocess.DEVNULL)
    finally:
        if override is not None:
            os.environ[OVERRIDE] = override
    if r.returncode != 0:
        return {**base, "error": (r.stderr.strip().splitlines() or [f"the probe exited {r.returncode}"])[-1]}
    d = json.loads(r.stdout)
    if sys.platform == "win32":
        layers = {"kill on close": d["flags"] & 0x2000, "one process": d["flags"] & 0x8 and not d["child"],
                  "memory limit": d["flags"] & 0x300 == 0x300, "CPU limit": d["flags"] & 0x2,
                  "no privileges": d["privileges"] <= 1, "low integrity": d["inside"] and not d["write"]}
        level, mechanism, seccomp = "partial", "windows-job-object", True
        gaps = ["reading any file the user can read", "the network", "the size of files",
                r"writes to AppData\LocalLow and to other scripts' folders", "files in its folder that the harness runs"]
        notes = ["run the harness inside WSL for full containment"]
    else:
        level, mechanism, seccomp = "yes", "linux-namespaces", _machine() == "x86_64"
        layers = {f"{n} namespace": d["ns"][n] != os.readlink(f"/proc/self/ns/{n}") for n in d["ns"]}
        layers["private root"] = not d["outside"]
        layers["no_new_privs"] = d["nnp"] == "1"
        layers["no capabilities"] = all(int(c, 16) == 0 for c in d["caps"])
        layers["resource limits"] = all(v != -1 for v in d["limits"].values())
        if seccomp:
            layers["seccomp filter"] = d["seccomp"] == "2"
        gaps, notes = ["disk space (many files)", "the volume of output", "misleading files left in the folder"], []
    bad = [k for k, on in layers.items() if not on]
    out = {k: "active" if on else "MISSING" for k, on in layers.items()}
    if not seccomp:
        out["seccomp filter"] = f"skipped on {_machine()}"
        level = "partial"
        gaps += ["fork, up to the task limit", "exec of what /usr/lib holds", "symlinks left in the folder",
                 "vsock, from a virtual machine to its host"]
    return {**base, "contained": "no" if bad else level, "mechanism": mechanism, "layers": out,
            "not_contained": ["everything"] if bad else gaps, "notes": notes,
            "error": "missing inside the jail: " + ", ".join(bad) if bad else ""}


# ------------------------------------------------------------------------------------------------ command line

def main():
    argv = sys.argv[1:]
    if argv == ["--status"]:
        import json
        print(json.dumps(jail_status(), indent=2))
        return
    folder, ro, protect, mem, cpu = None, [], [], 0, 0
    try:
        while argv[0] != "--":
            key, value = argv[0], argv[1]
            argv = argv[2:]
            if key == "--folder":
                folder = value
            elif key == "--ro":
                ro.append(value)
            elif key == "--protect":
                protect.append(value)
            elif key == "--mem":
                mem = int(value)
            elif key == "--cpu":
                cpu = int(value)
            else:
                refuse(f"unknown option {key}")
        cmd = argv[1:]
        if not (folder and cmd and mem > 0 and cpu > 0):
            raise ValueError
    except (IndexError, ValueError):
        refuse("bad jail command line")
    try:
        if sys.platform == "linux":
            _linux(folder, ro, protect, mem, cpu, cmd)
        elif sys.platform == "win32":
            _windows(folder, mem, cpu, cmd)
        else:
            refuse(f"no containment for {sys.platform}" + (" without sandbox-exec" if sys.platform == "darwin" else ""))
    except BaseException as e:                                          # noqa: BLE001 - fail closed, whatever it was
        refuse(f"{type(e).__name__}: {e}")
    os._exit(REFUSED)


def _parts(path: str) -> list[str]:
    return [p for p in path.split("/") if p]


def _inside(path: str, parent: str) -> bool:
    path, parent = os.path.normcase(path), os.path.normcase(parent)
    return path == parent or path.startswith(parent.rstrip(os.sep) + os.sep)


def _check_dir(path: str, home: str, what: str):
    """A directory handed to a script must not hold the home folder or this repository."""
    if not os.path.isdir(path):
        refuse(f"{what} {path} is not a directory")
    for holds in (home, os.path.dirname(os.path.realpath(__file__))):
        if _inside(holds, path):
            refuse(f"{what} {path} contains {holds}")


# ------------------------------------------------------------------------------------------------ Linux

MS_RDONLY, MS_NOSUID, MS_NODEV, MS_NOEXEC, MS_REMOUNT, MS_BIND, MS_REC, MS_PRIVATE = \
    1, 2, 4, 8, 32, 4096, 16384, 1 << 18
SYSTEM = ("/usr/lib", "/usr/lib32", "/usr/lib64", "/usr/libx32", "/usr/local/lib", "/usr/share/zoneinfo", "/usr/share/pari",
          "/lib", "/lib32", "/lib64", "/libx32", "/etc/ld.so.cache", "/etc/alternatives", "/etc/localtime")
HIDDEN = ("/usr/lib/wsl", "/usr/lib/modules")                    # mounts WSL puts below /usr/lib
DEVICES = ("/dev/null", "/dev/zero", "/dev/full", "/dev/random", "/dev/urandom")
NOT_A_FOLDER = ("/", "/bin", "/boot", "/dev", "/etc", "/home", "/init", "/lib", "/lib32", "/lib64", "/mnt", "/opt", "/proc",
                "/root", "/run", "/sbin", "/srv", "/sys", "/usr", "/var", "/tmp", "/var/tmp")
_libc = None


def _call(name: str, *args) -> int:
    """A libc function; an error raises OSError with the call's name."""
    import ctypes
    r = getattr(_libc, name)(*[ctypes.c_long(a) if isinstance(a, int) else a for a in args])
    if r < 0:
        e = ctypes.get_errno()
        raise OSError(e, f"{name}{tuple(a for a in args if isinstance(a, (int, bytes)))}: {os.strerror(e)}")
    return r


def _mount(src, dst, fs, flags, data=None):
    _call("mount", *[a if a is None or isinstance(a, int) else os.fsencode(a) for a in (src, dst, fs, flags, data)])


def _resolve(path: str) -> tuple[str, list[tuple[str, str]]]:
    """The real path, and every symlink met on the way, so the jail can hold the same names."""
    links, done, todo = [], "/", _parts(os.path.abspath(path))
    while todo:
        part = todo.pop(0)
        if part in (".", ".."):
            done = os.path.dirname(done) if part == ".." else done
            continue
        here = os.path.join(done, part)
        if os.path.islink(here):
            target = os.readlink(here)
            links.append((here, target))
            if len(links) > 40:
                refuse(f"too many symlinks in {path}")
            todo = _parts(target) + todo
            done = "/" if target.startswith("/") else done
        else:
            done = here
    return done, links


def _has_other_name(path: str) -> bool:
    """Whether the same file answers to its name in the other case, as on a Windows or Mac disk. The read-only bind covers
    one spelling: `RUNNER.PY` reached the file beside it, and the harness then ran what the script wrote (2026-12-25)."""
    folder, name = os.path.split(path)
    try:
        return name.swapcase() != name and os.path.samestat(os.lstat(path), os.lstat(os.path.join(folder, name.swapcase())))
    except FileNotFoundError:
        return False


def _linux(folder, ro, protect, mem, cpu, cmd):
    global _libc
    import ctypes, pwd, resource, signal
    _libc = ctypes.CDLL(None, use_errno=True)
    if os.getuid() == 0:                    # root inside would still own root's files and escape the task limit
        refuse("this is the root account; run the harness as an ordinary user")
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    for fd in os.listdir("/proc/self/fd"):                          # whatever the caller left open
        if int(fd) > 2:
            try:
                os.close(int(fd))
            except OSError:                                         # the listing's own
                pass
    if hard != resource.RLIM_INFINITY and hard <= EXEC_FD:
        refuse(f"the hard limit on open files is {hard}; the jail needs more than {EXEC_FD}")
    if soft != resource.RLIM_INFINITY and soft <= EXEC_FD:
        resource.setrlimit(resource.RLIMIT_NOFILE, (EXEC_FD + 1, hard))
    try:
        home = os.path.realpath(pwd.getpwuid(os.getuid()).pw_dir)       # not $HOME: callers set it to the folder
    except KeyError:
        home = "/root"

    # -- what the script will see: real path -> "ro", "rw" or "dev"
    seen, links = {}, []

    def add(path, mode):
        real, met = _resolve(path)
        links.extend(met)
        seen[real] = mode
        return real

    for p in SYSTEM:
        if os.path.exists(p):
            add(p, "ro")
    for p in DEVICES:
        add(p, "dev")
    if not os.path.isabs(cmd[0]):
        refuse(f"the interpreter {cmd[0]!r} is not an absolute path")
    add(cmd[0], "ro")
    for p in ro:
        real = add(p, "ro")
        _check_dir(real, home, "read-only directory")
    folder = os.path.abspath(folder)
    real, _ = _resolve(folder)
    if real in NOT_A_FOLDER or any(_inside(real, d) for d in ("/usr", "/etc", "/proc", "/sys", "/dev", "/boot")):
        refuse(f"{real} cannot be a script's folder")
    _check_dir(real, home, "script folder")
    folder = add(folder, "rw")
    for name in protect:
        p = os.path.join(folder, name)
        if os.path.isfile(p) and not os.path.islink(p):
            if _has_other_name(p):
                refuse(f"{folder} {ANY_CASE}")
            seen[p] = "ro"
    here = os.path.realpath(os.getcwd())
    cwd = here if _inside(here, folder) else folder
    env = {"PATH": "/usr/bin:/bin", "HOME": folder, "TMPDIR": "/tmp", "LANG": "C.UTF-8",
           **{k: os.environ[k] for k in PASS_ENV if k in os.environ}}

    # -- the namespaces. This process stays outside the pid namespace; its only child is the init inside it
    uid, gid = os.getuid(), os.getgid()
    tasks = TASKS + _user_tasks(uid)
    try:
        # NEWUSER | NEWNS | NEWPID | NEWNET | NEWIPC | NEWUTS
        _call("unshare", 0x10000000 | 0x00020000 | 0x20000000 | 0x40000000 | 0x08000000 | 0x04000000)
        for name, text in (("setgroups", "deny"), ("uid_map", f"{uid} {uid} 1"), ("gid_map", f"{gid} {gid} 1")):
            with open(f"/proc/self/{name}", "w") as f:
                f.write(text)
        _mount(None, "/", None, MS_REC | MS_PRIVATE)
    except OSError as e:
        refuse(f"cannot create namespaces ({e}). {_why_no_namespaces()}")
    try:                                                    # no user namespace inside this one, on any architecture
        with open("/proc/sys/user/max_user_namespaces", "w") as f:
            f.write("0")
    except OSError as e:
        refuse(f"cannot forbid nested user namespaces: {e}")
    for s in (signal.SIGINT, signal.SIGPIPE, signal.SIGXFSZ):       # Python changes these, and children inherit it
        signal.signal(s, signal.SIG_DFL)
    r, w = os.pipe()
    caller = os.getppid()
    pid = os.fork()
    if pid == 0:
        try:
            os.close(r)
            _init(seen, links, folder, cwd, env, mem, cpu, tasks, cmd, w)
        except BaseException as e:                                      # noqa: BLE001 - fail closed
            refuse(f"{type(e).__name__}: {e}")
        os._exit(REFUSED)
    os.close(w)
    _call("prctl", 1, 9, 0, 0, 0)                                   # and this process dies with the one that called it
    if os.getppid() != caller:                                      # which was gone before that line
        os.kill(os.getpid(), signal.SIGKILL)
    _, st = os.waitpid(pid, 0)
    status = os.read(r, 16)                                         # the script's own wait status, sent by init
    if status:
        st = int(status)
    if os.WIFSIGNALED(st):                                          # die the same way, so returncode is -N as usual
        sig = os.WTERMSIG(st)
        if sig not in (signal.SIGKILL, signal.SIGSTOP):
            signal.signal(sig, signal.SIG_DFL)
        os.kill(os.getpid(), sig)
        os._exit(128 + sig)
    os._exit(os.WEXITSTATUS(st))


def _why_no_namespaces() -> str:
    def read(p):
        try:
            with open(p) as f:
                return f.read().strip()
        except OSError:
            return ""
    if read("/proc/sys/kernel/apparmor_restrict_unprivileged_userns") == "1":
        return ("AppArmor restricts them here (Ubuntu 23.10 and later): the administrator can add a profile that allows "
                "`userns` for this interpreter, or set kernel.apparmor_restrict_unprivileged_userns=0")
    if read("/proc/sys/kernel/unprivileged_userns_clone") == "0":
        return "kernel.unprivileged_userns_clone is 0"
    if read("/proc/sys/user/max_user_namespaces") == "0":
        return "user.max_user_namespaces is 0 (are we inside a jail already?)"
    return "Unprivileged user namespaces are not available (a container's own filter often blocks them)"


def _user_tasks(uid: int) -> int:
    """Before Linux 5.14 the task limit counts every task of the user, not only those in this namespace."""
    if tuple(int(x) for x in os.uname().release.split("-")[0].split(".")[:2] if x.isdigit()) >= (5, 14):
        return 0
    n = 0
    for d in os.listdir("/proc"):
        if d.isdigit():
            try:
                if os.stat(f"/proc/{d}").st_uid == uid:
                    n += len(os.listdir(f"/proc/{d}/task"))
            except OSError:
                pass
    return n


def _init(seen, links, folder, cwd, env, mem, cpu, tasks, cmd, w):
    """Process 1 of the jail: build the root, start the script, pass on how it ended."""
    import select
    _call("prctl", 1, 9, 0, 0, 0)                                   # PR_SET_PDEATHSIG: SIGKILL when the outer one dies
    p = select.poll()
    p.register(w, 0)
    if p.poll(0):                                                   # it died before that line: nobody reads the pipe
        os._exit(REFUSED)
    _build_root(seen, links, folder)
    _call("sethostname", b"jail", 4)
    _call("prctl", 4, 0, 0, 0, 0)                                   # not dumpable: the script cannot read this memory
    pid = os.fork()
    if pid == 0:
        try:
            _become_script(cwd, env, mem, cpu, tasks, cmd)
        except BaseException as e:                                      # noqa: BLE001 - fail closed
            refuse(f"{type(e).__name__}: {e}")
        os._exit(REFUSED)
    _drop_privileges()
    null = os.open("/dev/null", os.O_RDWR)
    for fd in (0, 1, 2):                                            # the caller waits for the last copy of its pipes
        os.dup2(null, fd)
    while True:
        done, st = os.wait()
        if done == pid:
            os.write(w, str(st).encode())
            os._exit(0)                                             # the kernel now kills whatever is left inside


def _build_root(seen, links, folder):
    dirs = [p for p, mode in seen.items() if mode != "dev" and os.path.isdir(p)]
    # Opened first: a source below /tmp disappears under the new root, which is mounted there
    fds = {p: os.open(p, os.O_PATH | os.O_CLOEXEC) for p in seen}
    top = "/tmp"
    _mount("jail", top, "tmpfs", MS_NOSUID | MS_NODEV, "size=1m,nr_inodes=4k,mode=755")
    for d in ("/tmp", "/proc", "/dev"):
        os.mkdir(top + d)
    _mount("tmp", top + "/tmp", "tmpfs", MS_NOSUID | MS_NODEV | MS_NOEXEC, f"size={TMP_BYTES},nr_inodes=16k,mode=1777")
    for p in sorted(seen):                                          # parents first
        dst = top + p
        if p in dirs:
            os.makedirs(dst, exist_ok=True)
        elif not os.path.exists(dst):
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            os.close(os.open(dst, os.O_CREAT | os.O_WRONLY, 0o600))
        _mount(f"/proc/self/fd/{fds[p]}", dst, None, MS_BIND | MS_REC)
        os.close(fds[p])
    for link, target in dict(links).items():
        if not any(_inside(link, d) for d in dirs) and not os.path.lexists(top + link):
            os.makedirs(os.path.dirname(top + link), exist_ok=True)
            os.symlink(target, top + link)
    for name, target in (("fd", ""), ("stdin", "/0"), ("stdout", "/1"), ("stderr", "/2")):
        os.symlink("/proc/self/fd" + target, f"{top}/dev/{name}")
    for p in HIDDEN:
        if os.path.isdir(top + p):
            _mount("hidden", top + p, "tmpfs", MS_RDONLY | MS_NOSUID | MS_NODEV | MS_NOEXEC, "size=4k,mode=755")
    flags = MS_RDONLY | MS_NOSUID | MS_NODEV | MS_NOEXEC
    try:
        _mount("proc", top + "/proc", "proc", flags, "subset=pid")
    except OSError:                                                 # before Linux 5.8
        _mount("proc", top + "/proc", "proc", flags)
    os.chdir(top)
    _call("pivot_root", b".", b".")
    _call("umount2", b".", 2)                                       # MNT_DETACH: the old root is gone
    os.chdir("/")

    # -- seal every mount, the ones inside a bound directory too, then read the table again and trust only that
    writable = {folder, "/tmp"}
    for point, options in _mounts():
        want = MS_NOSUID | (0 if point.startswith("/dev/") else MS_NODEV)
        want |= MS_NOEXEC if point in writable or "noexec" in options else 0
        want |= 0 if point in writable else MS_RDONLY
        _mount(None, point, None, MS_REMOUNT | MS_BIND | want)
    table = _mounts()
    for point, options in table:
        if "nosuid" not in options or ("ro" not in options and point not in writable):
            refuse(f"{point} is still writable inside the jail")
    if [p for p, _ in table].count(folder) != 1 or not writable <= {p for p, _ in table}:
        refuse(f"the folder {folder} is not mounted as expected")


def _mounts() -> list[tuple[str, list[str]]]:
    """(mount point, options) of every mount the script can reach. Those below a HIDDEN directory are covered."""
    import re
    with open("/proc/self/mountinfo") as f:
        rows = [line.split(" ") for line in f]
    table = [(re.sub(r"\\([0-7]{3})", lambda m: chr(int(m[1], 8)), r[4]), r[5].split(",")) for r in rows]
    return [(p, o) for p, o in table if not any(p != h and _inside(p, h) for h in HIDDEN)]


def _drop_privileges():
    import ctypes, struct
    for cap in range(64):
        if _libc.prctl(24, ctypes.c_ulong(cap), 0, 0, 0) != 0:      # PR_CAPBSET_DROP, until the last one
            break
    _call("prctl", 28, 0xEF, 0, 0, 0)                               # securebits: user 0 is nothing special, locked
    _call("capset", struct.pack("II", 0x20080522, 0), struct.pack("6I", *[0] * 6))
    _call("prctl", 38, 1, 0, 0, 0)                                  # no_new_privs


def _become_script(cwd, env, mem, cpu, tasks, cmd):
    """Process 2: give everything up, then exec the interpreter."""
    import ctypes, resource as r
    os.chdir(cwd)
    os.setsid()                                                     # no signal to the caller's group, no terminal
    os.dup2(os.open("/dev/null", os.O_RDONLY), 0)
    exe = os.open(cmd[0], os.O_RDONLY)
    os.dup2(exe, EXEC_FD, inheritable=False)
    os.closerange(3, EXEC_FD)
    for what, value in ((r.RLIMIT_AS, mem), (r.RLIMIT_FSIZE, FILE_BYTES), (r.RLIMIT_NOFILE, OPEN_FILES), (r.RLIMIT_CORE, 0),
                        (r.RLIMIT_NPROC, tasks), (r.RLIMIT_MSGQUEUE, 0)):
        hard = r.getrlimit(what)[1]
        value = value if hard == r.RLIM_INFINITY else min(value, hard)
        r.setrlimit(what, (value, value))
    r.setrlimit(r.RLIMIT_CPU, (cpu, cpu + 5))                       # SIGXCPU, then SIGKILL
    _drop_privileges()
    argv = (ctypes.c_char_p * (len(cmd) + 1))(*[os.fsencode(a) for a in cmd], None)
    envp = (ctypes.c_char_p * (len(env) + 1))(*[os.fsencode(f"{k}={v}") for k, v in env.items()], None)
    if os.uname().machine == "x86_64":
        _seccomp()
        _call("syscall", 322, EXEC_FD, b"", argv, envp, 0x1000)     # execveat(EXEC_FD, "", ..., AT_EMPTY_PATH)
    else:
        os.execve(cmd[0], cmd, env)


# x86_64 system calls that are refused with EPERM
_DENY = {
    "processes": (57, 58, 59, 434, 438),                            # fork vfork execve pidfd_open pidfd_getfd
    "network": (*range(41, 56), 288, 299, 307),                     # socket ... getsockopt, accept4 recvmmsg sendmmsg
    # links and special files would lead the harness, which reads this folder later, out of it or into a pipe
    "links and nodes": (86, 88, 133, 259, 265, 266),                # link symlink mknod mknodat linkat symlinkat
    # memory that RLIMIT_AS does not count: SysV shm sem msg, POSIX queues, memfd_create memfd_secret
    "hidden memory": (*range(29, 32), *range(64, 72), 220, *range(240, 246), 319, 447),
    "other processes": (101, 310, 311, 312, 440, 448),              # ptrace process_vm_readv/writev kcmp madvise mrelease
    "mounts and namespaces": (155, 161, 165, 166, 272, 308, *range(428, 434), 442),
    # and what no computation needs, to leave less kernel to attack: uselib personality modify_ldt _sysctl syslog adjtimex
    # acct settimeofday swap reboot names iopl ioperm modules quotactl aio lookup_dcookie remap_file_pages clock_settime
    # kexec keys splice tee vmsplice perf fanotify file handles clock_adjtime bpf userfaultfd io_uring
    "kernel": (134, 135, 154, 156, 103, 159, 163, 164, *range(167, 181), 206, 207, 208, 209, 210, 212, 216, 227, 246, 248,
               249, 250, 275, 276, 278, 298, 300, 301, 303, 304, 305, 313, 320, 321, 323, 333, 425, 426, 427, 443),
}


def _seccomp_filter() -> list[tuple[int, int, int, int]]:
    """The filter as (code, jump if true, jump if false, constant). Everything not named is allowed, up to the newest call
    this list was checked against (449); later ones answer ENOSYS, as an older kernel would.

    exec is refused, yet this process has to exec the interpreter once. The filter lets execveat through for one descriptor
    number, EXEC_FD, which closes on that exec. RLIMIT_NOFILE is below that number, so the script can never open it again.
    A script can still exec by absolute path, for which the kernel ignores the descriptor: a file of SYSTEM, since its own
    folder is noexec. It gains nothing: the filter, the namespaces and the limits outlive an exec."""
    LD, JEQ, JGE, JSET, RET = 0x20, 0x15, 0x35, 0x45, 0x06
    ALLOW, EPERM, ENOSYS, KILL = 0x7FFF0000, 0x00050001, 0x00050026, 0x80000000
    NR, ARCH, ARG0, ARG1 = 0, 4, 16, 24                             # offsets; the low half of an argument
    p = [(LD, 0, 0, ARCH), (JEQ, 1, 0, 0xC000003E), (RET, 0, 0, KILL),          # 32-bit calls have other numbers
         (LD, 0, 0, NR), (JGE, 0, 1, 0x40000000), (RET, 0, 0, KILL),            # and so has x32
         (JGE, 0, 1, 450), (RET, 0, 0, ENOSYS),
         (JEQ, 0, 1, 435), (RET, 0, 0, ENOSYS),                                 # clone3: glibc falls back to clone
         (JEQ, 0, 4, 56), (LD, 0, 0, ARG0), (JSET, 0, 1, 0x10000), (RET, 0, 0, ALLOW), (RET, 0, 0, EPERM),   # threads only
         (JEQ, 0, 4, 322), (LD, 0, 0, ARG0), (JEQ, 0, 1, EXEC_FD), (RET, 0, 0, ALLOW), (RET, 0, 0, EPERM),
         (JEQ, 0, 6, 16), (LD, 0, 0, ARG1),                                     # ioctl: no typing into the terminal
         (JEQ, 2, 0, 0x5412), (JEQ, 1, 0, 0x541C), (RET, 0, 0, ALLOW), (RET, 0, 0, EPERM), (RET, 0, 0, EPERM)]
    for n in sorted({n for group in _DENY.values() for n in group}):
        p += [(JEQ, 0, 1, n), (RET, 0, 0, EPERM)]
    return p + [(RET, 0, 0, ALLOW)]


def _seccomp():
    import ctypes, struct
    p = _seccomp_filter()
    code = ctypes.create_string_buffer(b"".join(struct.pack("HBBI", *i) for i in p))

    class Prog(ctypes.Structure):
        _fields_ = [("len", ctypes.c_ushort), ("filter", ctypes.c_void_p)]
    prog = Prog(len(p), ctypes.cast(code, ctypes.c_void_p))
    # SECCOMP_FILTER_FLAG_SPEC_ALLOW: before Linux 5.16 a filter otherwise turns off speculative store bypass for the
    # script, which slows every computation. Nothing in this jail needs hiding from the script by that.
    if _libc.syscall(ctypes.c_long(317), ctypes.c_long(1), ctypes.c_long(4), ctypes.byref(prog)) != 0:
        _call("prctl", 22, 2, ctypes.byref(prog), 0, 0)


# ------------------------------------------------------------------------------------------------ Windows

def _windows(folder, mem, cpu, cmd):
    """Start the script with a low-integrity token inside a Job Object that this process alone holds."""
    import ctypes, subprocess
    from ctypes import wintypes as w
    k32, adv = ctypes.WinDLL("kernel32", use_last_error=True), ctypes.WinDLL("advapi32", use_last_error=True)
    P, SIZE = ctypes.c_void_p, ctypes.c_size_t
    k32.GetCurrentProcess.restype = k32.GetStdHandle.restype = k32.CreateJobObjectW.restype = k32.CreateFileW.restype = w.HANDLE
    k32.LocalFree.argtypes = k32.CloseHandle.argtypes = [P]

    def ok(result, what):
        if not result:
            raise ctypes.WinError(ctypes.get_last_error(), what)

    # from the system, not the environment: callers pass almost none, and set HOME to the folder
    mine, buffer, size = w.HANDLE(), ctypes.create_unicode_buffer(1024), w.DWORD(1024)
    ok(adv.OpenProcessToken(w.HANDLE(k32.GetCurrentProcess()), 0x0002 | 0x0008 | 0x0001 | 0x0080, ctypes.byref(mine)), "token")
    ok(ctypes.WinDLL("userenv", use_last_error=True).GetUserProfileDirectoryW(mine, buffer, ctypes.byref(size)), "home folder")
    home = os.path.realpath(buffer.value)
    ok(k32.GetSystemWindowsDirectoryW(buffer, 1024), "Windows folder")
    windir = os.path.realpath(buffer.value)
    folder = os.path.realpath(folder)
    _check_dir(folder, home, "script folder")
    if _inside(folder, windir) or _inside(windir, folder):
        refuse(f"{folder} cannot be a script's folder")
    if not os.path.isabs(cmd[0]):
        refuse(f"the interpreter {cmd[0]!r} is not an absolute path")

    # -- the job: dies with its last handle, which is ours; one process; memory and CPU time; no user-interface access
    class Basic(ctypes.Structure):
        _fields_ = [("process_time", ctypes.c_int64), ("job_time", ctypes.c_int64), ("flags", w.DWORD), ("min_ws", SIZE),
                    ("max_ws", SIZE), ("processes", w.DWORD), ("affinity", SIZE), ("priority", w.DWORD), ("sched", w.DWORD)]

    class Extended(ctypes.Structure):
        _fields_ = [("basic", Basic), ("io", ctypes.c_uint64 * 6), ("process_memory", SIZE), ("job_memory", SIZE),
                    ("peak_process", SIZE), ("peak_job", SIZE)]
    job = k32.CreateJobObjectW(None, None)
    ok(job, "CreateJobObject")
    x = Extended()
    # KILL_ON_JOB_CLOSE | JOB_MEMORY | PROCESS_MEMORY | DIE_ON_UNHANDLED_EXCEPTION | ACTIVE_PROCESS | PROCESS_TIME
    x.basic.flags = 0x2000 | 0x200 | 0x100 | 0x400 | 0x8 | 0x2
    x.basic.processes, x.basic.process_time = 1, cpu * 10_000_000
    x.process_memory = x.job_memory = mem
    ok(k32.SetInformationJobObject(w.HANDLE(job), 9, ctypes.byref(x), ctypes.sizeof(x)), "job limits")
    ui = w.DWORD(0xFF)
    ok(k32.SetInformationJobObject(w.HANDLE(job), 4, ctypes.byref(ui), 4), "job user-interface limits")

    # -- the token: no privileges, low integrity. A low process cannot write to anything not labelled low
    class Label(ctypes.Structure):
        _fields_ = [("sid", P), ("attributes", w.DWORD)]
    token, sid = w.HANDLE(), P()
    ok(adv.CreateRestrictedToken(mine, 1, 0, None, 0, None, 0, None, ctypes.byref(token)), "restricted token")
    ok(adv.ConvertStringSidToSidW("S-1-16-4096", ctypes.byref(sid)), "integrity SID")
    label = Label(sid, 0x20)
    ok(adv.SetTokenInformation(token, 25, ctypes.byref(label), ctypes.sizeof(label) + adv.GetLengthSid(sid)), "low integrity")

    # -- the script's folder gets the low label, which its files inherit. PROTECTED is not enforced here: whoever may write
    #    to a folder may delete any file in it and put another in its place
    sd, sacl, present, default = P(), P(), w.BOOL(), w.BOOL()
    ok(adv.ConvertStringSecurityDescriptorToSecurityDescriptorW("S:(ML;OICI;NW;;;LW)", 1, ctypes.byref(sd), None), "label")
    ok(adv.GetSecurityDescriptorSacl(sd, ctypes.byref(present), ctypes.byref(sacl), ctypes.byref(default)), "label")
    e = adv.SetNamedSecurityInfoW(ctypes.c_wchar_p(folder), 1, 0x10, None, None, None, sacl)
    if e:
        raise ctypes.WinError(e, f"cannot label {folder}")

    # -- the process: only its three standard handles are inherited, and it is born inside the job
    class Startup(ctypes.Structure):
        _fields_ = [("cb", w.DWORD), ("r1", w.LPWSTR), ("desktop", w.LPWSTR), ("title", w.LPWSTR), ("x", w.DWORD * 8),
                    ("show", w.WORD), ("r2", w.WORD), ("r3", P), ("stdin", w.HANDLE), ("stdout", w.HANDLE),
                    ("stderr", w.HANDLE), ("attributes", P)]

    class Security(ctypes.Structure):
        _fields_ = [("length", w.DWORD), ("descriptor", P), ("inherit", w.BOOL)]
    si, inherit = Startup(), Security(ctypes.sizeof(Security), None, True)
    si.cb, si.x[7] = ctypes.sizeof(si), 0x100                                   # STARTF_USESTDHANDLES
    si.stdin = k32.CreateFileW("NUL", w.DWORD(0x80000000), 3, ctypes.byref(inherit), 3, 0, None)
    si.stdout, si.stderr = (k32.GetStdHandle(w.DWORD(n & 0xFFFFFFFF)) for n in (-11, -12))
    handles = [h for h in dict.fromkeys((si.stdin, si.stdout, si.stderr)) if h]
    for h in handles:
        ok(k32.SetHandleInformation(w.HANDLE(h), 1, 1), "standard handle")
    lists = [(0x20002, (w.HANDLE * len(handles))(*handles)), (0x2000D, (w.HANDLE * 1)(job)), (0x2000E, w.DWORD(1))]
    size = SIZE()
    k32.InitializeProcThreadAttributeList(None, len(lists), 0, ctypes.byref(size))
    attributes = ctypes.create_string_buffer(size.value)
    ok(k32.InitializeProcThreadAttributeList(attributes, len(lists), 0, ctypes.byref(size)), "process attributes")
    for key, value in lists:                                        # HANDLE_LIST, JOB_LIST, CHILD_PROCESS_POLICY
        ok(k32.UpdateProcThreadAttribute(attributes, 0, SIZE(key), ctypes.byref(value), SIZE(ctypes.sizeof(value)), None, None),
           f"process attribute {key:#x}")
    si.attributes = ctypes.cast(attributes, P)
    env = {"SystemRoot": windir, "windir": windir, "SystemDrive": windir[:2], "PATH": windir + r"\System32", "HOME": folder,
           "USERPROFILE": folder, "TEMP": folder, "TMP": folder,
           **{k: os.environ[k] for k in (*PASS_ENV, "NUMBER_OF_PROCESSORS", "PROCESSOR_ARCHITECTURE") if k in os.environ}}
    block = ctypes.create_unicode_buffer("".join(f"{k}={v}\0" for k, v in sorted(env.items(), key=lambda e: e[0].upper())))
    here = os.path.realpath(os.getcwd())
    line = ctypes.create_unicode_buffer(subprocess.list2cmdline(cmd))
    info = (w.HANDLE * 3)()                                         # PROCESS_INFORMATION: process, thread, two ids
    # EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT | DETACHED_PROCESS (a console would be a second process)
    ok(adv.CreateProcessAsUserW(token, cmd[0], line, None, None, True, 0x80000 | 0x400 | 0x8, block,
                                here if _inside(here, folder) else folder, ctypes.byref(si), info), "start the script")
    process = w.HANDLE(info[0])
    k32.SetConsoleCtrlHandler(None, False)
    while k32.WaitForSingleObject(process, 500) == 0x102:           # in steps, so Ctrl-C still reaches Python
        pass
    code = w.DWORD()
    ok(k32.GetExitCodeProcess(process, ctypes.byref(code)), "exit code")
    k32.ExitProcess(code)


if __name__ == "__main__":
    main()
