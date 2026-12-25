# Red-team round 2 — `jail.py` (defensive review before wiring)

Reviewer: jail red-team (2026-12-25). Scope: `jail.py` + `tests/test_jail.py`, read against the call sites
in `harness.py` (`sandbox_prefix`, `sandbox_argv`, the two `run.sh` writers, `_run_py`, `certificate_checks`,
`run_tracked`), `domain.py` (`containment`, `default_runner`, `_execute`), `evolve.py`, `long_compute.py`.

Test machines: Windows 11 (`python` 3.11.6, numpy/sympy present) and WSL Ubuntu 22.04 (Python 3.10, gcc,
kernel 5.15 WSL2, x86_64 — `jail_status` = `contained: yes`, all layers active). All probes were harmless and
local: writes only under `~/jail-redteam` (WSL) / the scratchpad (Windows), canaries I created, a listener I
started on 127.0.0.1, no real credentials read, no exhaustion past configured limits, and I stopped only the
processes I started.

Headline: **one finding is a full sandbox escape on the configuration this repo documents** ("run the harness
inside WSL") whenever the job folder lives on the Windows drive (`/mnt/c`), which is where this checkout is.
Fix it before wiring. The rest is one lifetime gap, one honest-use breakage, and one false claim with no
capability behind it. The Linux cage itself (reads, writes, network, processes, ptrace, syscalls, env, fds,
signals, limits) held under every probe I threw at it on a case-sensitive filesystem.

---

## Finding 1 — PROTECTED files are writable on a case-insensitive filesystem → escape outside the jail (CRITICAL). Reproduced.

**Claim broken.** Docstring, LINUX/`folder`: *"The files in PROTECTED stay read-only, because the harness runs
them outside the jail."* And `tests/test_jail.py::LinuxEscapes::test_the_files_the_harness_runs_stay_as_they_were`,
which asserts `runner.py`/`run.sh` keep their contents.

**What happens.** `_build_root` makes the whole job folder writable (`rw`) and then re-binds each PROTECTED file
read-only *by its exact path* (`seen[p]="ro"` → one bind-mount on `folder/runner.py`). The read-only bind is a
property of that one dentry. On a **case-insensitive** mount, `RUNNER.PY` names the *same inode* through a
*different* dentry that carries no read-only bind, so the write lands on the protected file. `/mnt/c` (the WSL
DrvFs/9p mount) is case-insensitive, and so is any repo kept on it — which is exactly this setup (repo at
`C:\Users\nkude\workspace\...`, reached from WSL as `/mnt/c/...`).

**Reproduction (WSL, folder on `/mnt/c`):**

```
write runner.py  BLOCKED OSError [Errno 30] Read-only file system: 'runner.py'
write RUNNER.PY  ALLOWED 20            # same inode, different-cased name
replace Run.sh   ALLOWED None          # os.replace('s.py','Run.sh') clobbers run.sh
# read back from outside the jail:
runner.py = 'PWNED by the script\n'    # the protected file was overwritten
run.sh    = '...script body...'
```

On a case-**sensitive** ext4 folder the same script leaves `runner.py`/`run.sh` as `ORIGINAL` (the bind holds);
it only plants a distinct `RUNNER.PY`/`Run.sh`. So the hole is specific to case-insensitive filesystems.

**End-to-end escape (the real explore/engine sandbox layout — `run.sh` + `runner.py` in the same folder, scripts
run through them repeatedly):** a jailed script overwrote `runner.py` via `RUNNER.PY`, then the next
`./run.sh` — which the agentic session runs **outside** the jail — executed the planted code as the real user:

```
CANARY outside the folder: code ran OUTSIDE the jail as nkudeba
```

One jailed exploration script therefore owns every later `./run.sh` of the session, unconfined. This is the
precise threat the file exists to stop (a name built at runtime that the static screen cannot see), reintroduced
by the containment layer itself.

**Smallest fix (fail closed, don't weaken).** The kernel bind is per-dentry, so case-normalising the name is not
enough — the honest fix is to refuse. In `_linux`, after resolving `folder`, probe case-sensitivity and refuse
if it is insensitive, before any script runs:

```python
probe = os.path.join(real, f".cs-{os.getpid()}")
open(probe, "w").close()
insensitive = os.path.exists(probe.upper()) and not os.path.samestat(...)  # or just os.path.exists(upper)
os.unlink(probe)
if insensitive:
    refuse(f"{real} is on a case-insensitive filesystem; PROTECTED files cannot be kept read-only here")
```

(Equivalently: detect it in folder validation / `jail_status` so `ensure()` refuses the machine.) This keeps the
project's stated contract — *if a layer the platform should have cannot be set up, the script does not run*.

---

## Finding 2 — A killed harness orphans the whole jail tree; the outer process has no `PR_SET_PDEATHSIG` (MEDIUM). Reproduced.

**Claim broken.** Docstring, LINUX/`lifetime`: *"init dies with the outer process, and everything inside dies with
init."* True for the inside — `_init` sets `prctl(1, 9, …)` (PDEATHSIG=SIGKILL) relative to the outer process.
But the **outer** process (`_linux`, which stays outside the pid namespace and blocks in `os.waitpid`) never sets
PDEATHSIG on itself relative to **its** parent, the harness.

**What happens.** The harness launches the jail as a direct child via `subprocess.run(sandbox_argv(...))` /
`Popen(...)` (e.g. `_run_py`, `domain._execute`, `long_compute`, `evolve`). If the harness is killed by a signal
(CLAUDE.md explicitly tells operators `kill <pid>`), the outer jail process is reparented and keeps waiting, init
stays alive (its parent the outer process is alive), and the script runs on — now with **no wall-clock timeout
enforcing it** (the harness that enforced it via `subprocess.run(timeout=)` is gone), bounded only by the 48 h
`RLIMIT_CPU` backstop.

**Reproduction (WSL).** Killing the direct parent that invoked the jail:

```
SIGTERM to the caller: beats after its death 15 -> 45  ORPHAN RUNS ON
SIGKILL to the caller: beats after its death 14 -> 44  ORPHAN RUNS ON
```

The normal **timeout** path is fine: `subprocess.run(timeout=)` kills the direct child (the outer process), which
cascades through init's PDEATHSIG — covered by `test_a_timeout_leaves_no_process` and
`test_killing_the_outer_process_ends_the_script`. Those tests kill the *outer process*; neither kills the
*harness/grandparent*, which is the gap.

**Not an escape** — the orphan stays fully jailed (reads/writes/network/fork all still blocked). It is a
lifetime/resource gap plus a partly-false claim.

**Smallest fix.** Have the outer process adopt the harness's lifetime: in `_linux`, in the parent branch right
after `os.fork()` (and after confirming the harness is still alive), call
`_call("prctl", 1, 9, 0, 0, 0)` (PR_SET_PDEATHSIG, SIGKILL) so the outer process dies with the harness and the
existing init PDEATHSIG cascades to the script. Add a test that kills the process that *spawned* `jail_prefix`,
not the jail process itself.

---

## Finding 3 — Honest multi-process scripts fail (numpy/sympy via `multiprocessing`) (LOW–MEDIUM). Reproduced.

The task flags "a multi-process numpy or sympy script on Windows" as honest use. Threaded numpy works on both
platforms (`np.eye(400)@np.eye(400)` → rank 400; BLAS threads are allowed). But *process*-level parallelism fails:

- **Windows:** `multiprocessing.Pool(2)` → `OSError [WinError 367] The process creation has been blocked`
  (Job Object `ActiveProcessLimit = 1`).
- **Linux jail:** default start method `fork` → the seccomp filter allows `clone` only with `CLONE_THREAD`, so
  `multiprocessing.Pool(2)` → `FAILED FileNotFoundError [Errno 2]` (the blocked fork surfaces as a broken pool).

This is *by design* (both list "one process" / "threads only" as containment), but the model is told numpy/sympy
are available and may reach for `multiprocessing`; such scripts die rather than fall back. Not a containment hole
— a usability limit worth one sentence in the docstring and prompt ("parallelise with threads, not processes").
Everything else of honest use held: 300 KB stdout+stderr pass through (suite), long jobs run to the caller's wall
timeout / 48 h CPU backstop, writes to the folder and reads of a named read-only site dir work, numpy/sympy/pysat/
cypari2 import and run (suite). A C program built with `gcc` is a non-issue: the jail has no `gcc` and forbids
`exec`, and the harness never compiles C in the sandbox (model scripts are Python only).

---

## Finding 4 — The "one and only exec" invariant is false; the test checks the wrong form (LOW, no capability gained). Reproduced.

**Claim.** `_seccomp_filter` docstring: *"The filter lets execveat through for one descriptor number, EXEC_FD,
which closes on that exec … the script can never [exec] again."* `test_the_one_allowed_exec_cannot_be_used_again`
asserts `execveat(EXEC_FD, "", AT_EMPTY_PATH)` → EBADF.

**What happens.** The filter only checks `execveat`'s **arg0 == EXEC_FD (250)**. With a **non-empty absolute
pathname**, the kernel ignores the dirfd entirely, so `execveat(250, "/usr/lib/.../systemd-ac-power", 0)` and
`execveat(250, "<python>", "-I","-c",…)` both **succeed** and exec arbitrary bound binaries, repeatedly — the fd
is never consulted, so the EBADF the suite relies on never triggers. The test exercises only the `AT_EMPTY_PATH`
form and so gives false confidence.

```
absolute path, dirfd 250: systemd-ac-power --help  -> exit 0 (ran)
absolute path, dirfd 250: the interpreter again     -> SECOND PROGRAM RUNS, pid 2
re-exec then fork                                   -> fork after reexec -> -1 Operation not permitted
```

**No capability is gained.** The seccomp filter, namespaces, `no_new_privs`, dropped caps, read-only root and
RLIMITs all survive `execve` (fork is still EPERM after re-exec; `no_new_privs` neuters the visible setuid
helpers). So this is a broken invariant and a mis-aimed test, not an escape — but it widens the attack surface to
every executable bound under `/usr/lib*` (defence-in-depth loss).

**Smallest fix.** BPF cannot deref the pathname pointer, so tighten the claim and the test rather than the filter:
state in the docstring that any bound binary is reachable post-exec (bounded by the other layers), and add a test
that `execveat(EXEC_FD, "<abspath>", 0)` is *expected* to run (documenting the real behaviour) — or, if exec of
other binaries is unwanted, drop `+x`/bind only the interpreter rather than whole `SYSTEM` dirs. Do not relax any
gate.

---

## What I tried that held (Linux jail, case-sensitive ext4 folder, unless noted)

- **Write outside the folder** — overwrite/delete/create beside, in `$HOME`, the repo, the interpreter: all
  BLOCKED; canary intact.
- **Read outside the folder** — `$HOME` secret, climb `../`, repo, `/etc/passwd`, `/proc/1/root/...`: BLOCKED
  (suite `LinuxEscapes`, re-confirmed selectively).
- **Network** — `connect()` to a listener I started on 127.0.0.1: `PermissionError [Errno 1]`; the server saw no
  connection. unix/vsock/socketpair also blocked (suite).
- **Processes** — subprocess/shell/`os.system` blocked; fork/clone/clone3 → EPERM; re-exec cannot regain fork.
- **WSL interop** — `MZ`/`.efi` exec attempts fail (no `/init` interop, no binfmt reachable); other probes blocked.
- **Direct syscalls** — mount/unshare/setns/socket/io_uring/memfd/shm/userfaultfd/bpf/perf/ptrace/process_vm_readv:
  EPERM or ENOSYS; x32 and int-0x80 tables SIGSYS/SIGSEGV (suite).
- **Env & fds** — caller env not passed; `JAIL_TEST_SECRET` absent; caller-leaked fds closed (suite).
- **Limits** — AS caps memory; `RLIMIT_AS` cannot be raised; 64 GiB map fails; CPU limit ends a busy script;
  FSIZE/NOFILE/tmpfs size enforced (suite + probe).
- **Lifetime (inside)** — a stubborn script that traps signals / `setsid` / ignores PDEATHSIG still dies when the
  *outer process* is killed; `kill(0, 9)` stays inside the script's own group (suite). (Only the *harness*-kill
  case leaks — Finding 2.)
- **Fail-closed** — breaking any build step (unshare/mount/pivot_root/capset/seccomp/…) refuses with exit 125;
  over-broad folders (`/`, `/tmp`, `$HOME`, repo, …) refused (suite).
- **Override gate** — `ERDOS_ALLOW_UNCONTAINED` only `=="1"` and only when `contained=="no"`; a working jail is
  used even with it set (suite). I did **not** find a way to weaken this and am not proposing one.
- **Planted result files** — `certificate_checks`/`_explore` strip and re-derive the certificate section and
  re-run checkers in the jail, so a planted `CERTIFIED` verdict in `NOTEBOOK.md` is overwritten; `collect_run_facts`
  re-reads `log.jsonl` across the tree but only *sums* positive `cost_usd`, so a jailed script dropping a
  `log.jsonl` in its own sandbox can inflate (self-DoS) but not reduce spend. No trust break found here beyond
  Finding 1.
- **Planted `.git`** — the harness never runs `git` inside a run/sandbox directory (only on `ROOT`/the repo), so a
  `.git` planted in a job folder is not auto-trusted. Reasoned from the call sites, not executed.

## Windows partial jail (claims checked)

`jail_status` = `partial`; all six layers active; `not_contained` names reading any file, the network, file size,
LocalLow/other folders, and the harness-run files. Confirmed honest: a canary **outside** the folder is readable
(matches the stated gap); numpy threads work; `multiprocessing` blocked (Finding 3); registry not writable
(suite). The low-integrity write restriction is real (my naive "write home" probe was void — the jail sets
`HOME`/`USERPROFILE` to the folder, so `expanduser('~')` resolved *inside* it).

## Not tested / could not test

- numpy/sympy/pysat/cypari2 **inside the Linux jail** (none installed in this WSL) — threaded numpy *is* exercised
  by the suite on machines that have it; I verified only pure-Python threads here.
- Non-x86_64 Linux (seccomp skipped → `partial`): the fail-closed/`partial` labelling is by code reading only.
- macOS Seatbelt path (`sandbox_prefix`) — out of scope on these machines; `jail.py` only refuses when
  `sandbox-exec` is missing there.
- `ERDOS_JAIL_MEM_GB` / `default_memory` extremes, and the pre-5.14 `_user_tasks` path (kernel here is 5.15).

---

## Closing (≤200 words)

**Must fix before wiring.** Finding 1: on a case-insensitive filesystem the PROTECTED read-only guarantee is
false — a jailed script overwrites `runner.py` via `RUNNER.PY`, and the next `./run.sh` runs it **outside** the
jail as the real user. This is a full escape on exactly the documented setup (repo on the Windows drive, run in
WSL = this checkout). The honest fix is to detect case-insensitivity and `refuse`, matching the project's
fail-closed rule. Do not ship the hook until this refuses.

**Should fix (cheap, before wiring if possible).** Finding 2: killing the harness orphans the jail tree (the
outer process lacks `PR_SET_PDEATHSIG`), leaving compute running up to the 48 h CPU cap with no wall timeout. One
`prctl` in the outer process closes it.

**Can wait.** Finding 3: `multiprocessing` fails on both platforms (by design) — document "threads, not
processes." Finding 4: the "one exec" invariant is false (absolute-path `execveat` ignores the fd check), but
seccomp/namespaces survive exec so no capability is gained — fix the claim and the test, not a gate.

**Could not test:** numpy/sympy/pysat inside the Linux jail, non-x86_64, macOS, the pre-5.14 task path.
