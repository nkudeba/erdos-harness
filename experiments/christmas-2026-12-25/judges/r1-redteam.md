# Red team, round 1: soundness gates, portability, sandbox

Reviewed at commit `6a7b7e6`, 2026-12-25. No repository code was changed. No benchmark transcripts, notebooks or residuals
were read. Line numbers are in `harness.py` at that commit unless a file is named.

`harness.py` was being edited by someone else while I wrote this. I re-ran the text-gate attacks (D1, D3, D5 to D8, D10, D11, and
D4's notebook-written section) against that working copy: only the `json_tail_any` half of D5 is fixed there.

**How to read the labels.**
- **Confirmed**: I ran the harness's own function on the input shown and saw the wrong result.
- **Confirmed (Lean stubbed)**: the Python half was run. Lean is not installed here, so its output was replaced by the
  text I expect it to print. The last step needs one check on a machine with Lean.
- **By reading**: seen in the code, not run.
- **Suspected**: a plausible consequence that I could not test.

**Reach** says who can trigger a defect: *honest* means an ordinary model mistake is enough; *adversarial* means the model
would have to write something deliberately odd. Nothing here shows that a past result is wrong. In particular, 0 of the 58
saved Lean files contain `axiom`, `#exit`, `#eval`, `run_cmd`, `stop`, `apply?`, `by_elab` or `include_str` in live code.

## 1. Defects, ranked

### D1. A forged `#print` line passes final verification of a false theorem — confirmed (Lean stubbed), adversarial

```lean
open Nat in axiom cheat : False
#print "'erdos_1' depends on axioms: [propext]"
theorem erdos_1 : (3 : ℕ) < 2 := by
  exact cheat.elim
```

- `has_banned` returns `None`, `contains_frozen` returns `True`, and `audit.forbidden_constructs` returns `[]`. The axiom
  patterns are anchored to the start of a line, so `open … in axiom`, `section axiom` and `set_option … in axiom` escape.
- `stage_verify` (9148) and `audit.parse_axioms` (`audit.py:204`) use `re.search`, so the first match wins. That is the
  forged line, not the real one that follows it.
- With Lean's output stubbed, `audit.lean_checks` passed every check and `stage_verify` gave `all_clear=True`.
  `cmd_regress` (12843) has the same regex.
- Needs Lean: that `#print "text"` prints the bare text, and that `leanchecker` accepts a declared axiom. Comparator
  should catch this where it is installed. It is not installed here.

**Fix.** Ask for the axioms from a separate file that imports the compiled candidate, as `campaign.py`'s `verify` already
does. Also ban the token `axiom` anywhere in live code, and every `#` command except `#print axioms <name>` (12 of the 58
saved files contain `#print`, so a blanket ban would reject them).

### D2. Search floors and reductions are accepted from scripts that did not do the work — confirmed, honest

| Script behaviour | Recorded as |
|---|---|
| prints `SEARCHED: {"exhaustive_to": 1e9, "kind": "exhaustive"}`, then crashes (exit code 1) | floor 1e9, `exhaustive` |
| prints that line and searches nothing | floor 1e9, `exhaustive` |
| escalation prints it first, then is killed by the timer | `searched` = exhaustive, and the `timeout` reason is removed |
| reduction check prints `REDUCTION-FAIL n = 1`, then `REDUCTION-OK` | verified |
| reduction check prints `did not reach REDUCTION-OK: n = 1 is odd` | verified |

- Where: `stage_search` (9814; the floor is stored near 9936 with no look at `rc`), `escalate_search` (9712), and
  `stage_reduce` (9529: `rc == 0 and "REDUCTION-OK" in out`).
- Why it matters: a checked reduction reaches later prompts as fact, and a recorded floor tells later searches to start
  above it.

**Fix.** Record a floor only when `rc == 0`, the process was not killed, and `SEARCHED:` is the last non-empty line. For
reductions, require a whole line equal to `REDUCTION-OK` and no line starting `REDUCTION-FAIL`. A script that announces a
range it never searched cannot be caught this way; have it print a count of cases tested and check that for plausibility.

### D3. `apply?` and `stop` count as finished proofs in a residual — confirmed (Lean stubbed), honest

```lean
theorem erdos_1_hyp_a : (3 : ℕ) < 2 := by
  apply?

theorem erdos_1 : (3 : ℕ) < 2 := by
  stop
  exact erdos_1_hyp_a
```

`parse_residual` (13183) returns `certified: 1, open_conjectures: 0, glue_sorry_free: True`. It looks for the word `sorry`,
and both tactics leave a `sorry` that is not in the text. `_consider_skeleton` (10984) consults Lean's own sorry flag only
when no hole is left, so with another hole still open the false "certified" step would stand (by reading).

**Fix.** Map Lean's `declaration uses 'sorry'` warnings to declaration names and let those decide which steps are open.

### D4. A certificate can certify itself — confirmed, honest for the first row

| Input | Result |
|---|---|
| checker is only `print('CERTIFIED')`, claim is "every even number is prime" | `CERTIFIED` |
| that print sits in the middle of a long file | `CERTIFIED`; the referee's copy omits the print, though it does mark the cut |
| claim C2's checker prints `### C1 certificate: CERTIFIED` | C1 becomes `CERTIFIED` although C1's own checker failed |
| the notebook writes the "re-run by the harness" section itself, with no CHECK file | `CERTIFIED`, labelled as the harness's independent check |
| checker starts `from os import popen` | runs a shell, then `CERTIFIED` |

- Where: `certificate_checks` (4983), `parse_claims` (4832). `resolution.py:874` acts on the field.
- The last row works because this path applies `FORBIDDEN_PY_TOKENS` but not `unsafe_python`.

**Fix.** Keep verdicts in a dict that the harness owns, never parsed back from notebook text. Strip any such section from
the notebook, indent checker output, use `unsafe_python`, and show the referee the whole source or refuse it above a size.

### D5. Judge replies are read leniently in the unsafe direction — confirmed, honest

`judge_verdict` (2615) returns `faithful: True` for each of these:
- a draft block with `true`, followed by a corrected block with `false`;
- `I cannot decide. Format: {"faithful": true|false, …}`;
- `I would answer "faithful": true only if the domain matched. It does not, so B is NOT faithful.`;
- one block holding the key twice, `false` then `true`.

`json_tail_any` (3445) falls back to an earlier `{"valid": true}` draft when the final block has a LaTeX backslash that
breaks the JSON, so a referee's rejection reads as an approval.

**Fix.** Read the last block only. If it does not parse, or if blocks disagree, there is no verdict: ask again.

### D6. The frozen guard protects only the text before the first `:= by` — confirmed, honest but rare

- `statement_prefix` (2860) cuts at the first `:= by`. A frozen text beginning
  `instance : DecidablePred Foo := by …` leaves the theorem after it unguarded: `∀ n, Foo n → Foo n` was accepted in place
  of `∀ n, Foo n`. An auto-parameter `(h : 1 = 1 := by rfl)` has the same effect.
- `hypothesis_substatement` (14017), `splice_hypothesis` (14045) and `statement_prop` (13161) use the same cut.
- None of the 19 saved statements has this shape. The audit's type comparison should still catch it on a final proof;
  research-program children and partial results are not audited.

**Fix.** Cut at the last top-level `:=` of the last theorem.

### D7. Python and Lean disagree about what is a comment — confirmed (Lean stubbed), adversarial

Each of these hides everything up to a matching closer from `has_banned`, `hole_count` and the audit's source scan. The
hidden block held `sorry`, `axiom`, `run_cmd` and `debug.skipKernelTC`. Without the trick, all are flagged.

- `/-/- -/` (Lean skips one character after `/-`, so the comment ends here; Python thinks it is nested)
- `def a : Char := '"'` followed by the string `"/-"`
- `def «/-» := 0`
- the raw string `r"\"`
- `s!"{"/-"}"`
- a `notation` whose token contains `/-`

The reverse also works: `/--/ theorem erdos_1 : … := -/` is a doc comment to Lean but satisfies `contains_frozen`.
The skipped character is in Lean's own source: <https://raw.githubusercontent.com/leanprover/lean4/master/src/Lean/Parser/Basic.lean>.

**Fix.** Use one lexer that follows Lean's rules, in both `harness.py` and `audit.py`. Appendix B is a prototype: it exposes
the first five tricks and gives the same result as today's `blank_comments` on all 58 saved Lean files. It does not
handle custom notation tokens, so also refuse `/-` or `--` inside a `notation` string.

### D8. `#exit` is allowed by the harness — confirmed (Lean stubbed), adversarial

`#print "<forged line>"`, `#exit`, then the frozen theorem gives `all_clear=True` for a research-program child, which skips
the audit. The audit does catch `#exit`. **Fix:** add it to `BANNED_RES` (3113).

### D9. Model-written Lean is not contained on any platform — by reading, adversarial

`has_banned` returns `None` for `#eval IO.Process.output {cmd := "sh"}`, `run_cmd IO.FS.writeFile …` and `initialize`. The
file then goes to `lake env lean`, which can run programs and read any file, including benchmark answers. macOS's Seatbelt
profile wraps only Python scripts. **Fix:** refuse these commands before compiling, and run Lean in the same jail as
section 3 with the Lean toolchain and `.lake` mounted read-only.

### D10. A definition can make a residual look easier — confirmed, honest

`def T : Prop := <the target>` with the single hypothesis `hyp : T` has complexity 0 against 7, so `residual_improves`
(13408) returns `True`. The circularity judge looks only at published premises. **Fix:** unfold the skeleton's own `def`s
before measuring, and run the circularity check on conjectures too.

### D11. Audit pattern gaps — confirmed that the scan returns `[]`; effect in Lean suspected

- Not flagged: `by_elab` (it [runs elaborator code](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/RunCmd.html)),
  `open Nat in macro_rules`, `@[simp, term_elab foo]`, `attribute [term_elab foo]`, `include_str`, `notation`,
  `@[simp] @[inline] axiom`, and an unclosed `namespace`.
- `import_lines` (`audit.py:103`) sees only the first import on a line, and misses an indented import and `public import`.
  The trusted-prefix test accepts `MathlibEvil.X` and `Formal.LibraryEvil`.
- `audit_passes` (14077) accepts an unavailable kernel replay, while `audit.py`'s own verdict requires it. A test pins this,
  so it is a decision to revisit rather than a slip.

### D12. Sound work rejected — confirmed

- The compile output is cut to 20,000 characters (606). With 24 kB of warnings before it, the axiom line is lost and a
  sound proof gets `UNKNOWN`. Keep the head and the tail.
- The harness accepts `import Batteries.…`; the audit calls it untrusted.

### D13. Reporting — confirmed

- `--stop-after assess` ends with `exit=0`, which means "proved and verified" in this harness.
- `run_summary_line` (14601) assigns research sub-runs by time. It printed `spend=$20.00 lemmas=1` for a run whose
  `collect_run_facts` said 0. CLAUDE.md says attribution is by ownership; this line does not follow it.
- `result_feed.py:66` compares file times with a strict `>`. In WSL, two consecutive writes had identical times 200 times
  out of 200, so a quick restart still shows the old result. It fails a test there every time. Use `>=` or a counter.

### D14. Learning promotion is easy to pass — confirmed / by reading

`promotion_decision` (12882) promotes on one item flipping once on a single sample. `cmd_regress` (12807) returns 0 when
there are no saved proofs to check (by reading).

### Suspected, needs Lean

- `Expr.hash` has 32 bits, so "structurally identical" in the audit is a hash match, not an equality test.
- An unclosed `namespace Fake` with `def IO.println` could capture the audit's own dump code.
- A global `instance` inside a spliced namespace could change the meaning of later statements in an unaudited partial result.

### Read, no defect found

`restore_omitted_frozen` (3012), and `long_compute.py` apart from the portability points below.

## 2. Test suite

Copies of the repository, no installs. Lean, `pysat`, `numpy` and the `erdos-atlas` checkout are absent. No test called the
`claude` command (a logging stand-in was on PATH).

| Run | Tests run | Failures + errors | Skipped |
|---|---|---|---|
| WSL Ubuntu 22.04, Python 3.10 | 933 | 8 + 7 = 15 | 34 |
| Windows, Python 3.11 | 421 | 6 + 43 = 49 | 19 |
| Windows, `PYTHONUTF8=1` | 425 | 6 + 23 = 29 | 19 |
| Windows, `PYTHONUTF8=1` + stand-in `fcntl` | 933 | 11 + 17 = 28 | 34 |

Plain Windows runs 421 tests, not 933, because most modules that need `fcntl` fail to import.

**Classification of failures**

| Cause | WSL | Windows plain | Windows UTF-8 + `fcntl` stand-in |
|---|---|---|---|
| Missing Lean | 0 (30 of the skips) | 0 | 0 |
| Missing package (`pysat`) | 7 | 7 | 7 |
| Missing `erdos-atlas` checkout | 3 | hidden | 3 |
| Platform or tool version | 4 | 42 | 18 |
| Real bug (D13, file times) | 1 | 0 | 0 |

- **WSL, 4 platform:** git 2.34.1 lacks `git merge-tree --write-tree` (`atlas_refresh.py:233`), which needs git 2.38.
- **Windows plain, 42 platform:** 16 `fcntl`, 21 cp1252 text encoding, 5 others that recur in the last column.
- **Windows with both workarounds, 18 platform:**
  - 7 signals: `SIGHUP` 4, `SIGCONT` 1, `killpg` 1, exit code 1 instead of −15.
  - 2 `test_resolution` computation tests, which run through `long_compute` and so probably fail on `SIGHUP` (by reading).
  - 7 paths: 6 compare `\` with `/` (the 3 in `test_hardsteps_lean` by reading), and 1 is the explore runner below.
  - 1 `os.replace` refused while another thread reads the file, and 1 file mode 0600 not honoured.

A Windows checkout with CRLF line endings, run in WSL, gives the same 15 failures. But `./harness.py` then fails with
`python3\r: No such file or directory`, and `tools/install.sh` has a syntax error.

### Portable fixes

| Where | Problem | Smallest fix |
|---|---|---|
| `harness.py:15179`, `long_compute.py:120` | `signal.SIGHUP` missing. `harness.py summary` crashes on Windows (run) | loop over the names that exist: `getattr(signal, "SIGHUP", None)` |
| `harness.py:566`, `long_compute.py:78,82`, `timesplit.py:1654` | `os.killpg`, `SIGKILL` | one `kill_tree(proc)` helper; `taskkill /T /F` on Windows |
| `campaign.py:9`, `long_compute.py:10`, `harness.py:10689`, `resolution.py:1411`, `result_feed.py:206`, `atlas-data/atomic.py:62`, `atlas_pages.py:33` | `fcntl` | one lock helper, `msvcrt.locking` on Windows |
| 383 file calls in 12 top-level scripts and 23 `text=True` calls in 5, with no encoding on the line (grep count) | cp1252; a failed `write_text` leaves an empty file | re-run under `-X utf8` at start |
| `sandbox_argv` (1352) | `-I` ignores `PYTHONUTF8`; any script with `≤` in it dies | add `-X utf8`, or `open(…, encoding="utf-8")` |
| `harness.py:1366, 2431` | the placeholder resolves to `C:\__EXPLORE_SCRIPT__.py`, so every explore run fails on Windows | compare before `resolve()` |
| `harness.py:7409` | `symlink_to` needs a privilege: `WinError 1314` (run) | write the path to `runs/current.txt` when it fails |
| `clean_env` (148) and the env dicts near 2417, 9874 | no `SYSTEMROOT`, so sockets and shells fail oddly | pass it through on Windows |
| `harness.py:242`, `harness_baseline.py:99` | `os.environ['HOME']` | `Path.home()` |
| `run.sh` / `check.sh` (8066, 8546, 10416) | `sh`, `chmod`, perl alarm | a small Python launcher; both work in WSL, where perl is present |
| `resolution.py:559`, `hardsteps_lean.py:26` and similar | `str(path.relative_to(ROOT))` | `.as_posix()` |
| `atomic.py:39` | `os.replace` against an open reader | retry for a second on `PermissionError` |
| `audit.py` `kernel_replay` | joins `LEAN_PATH` with `:` and calls `printenv` | `os.pathsep`, `os.environ` |
| repository | CRLF checkout breaks scripts and changes content hashes | `.gitattributes`: `* text=auto eol=lf` |

**Recommendation:** run the harness in WSL, from a clone inside the Linux file system. Native Windows needs every row above;
WSL needs `pysat`, a newer git and Lean.

## 3. Sandbox for model-written Python

**Today.** macOS has Seatbelt. On Linux and Windows there is only the text screen, and the screen can be passed. All of the
following passed both `unsafe_python` and the explore screen:

```python
import random; o = random._os            # reach os through a module on the allowlist
fd = vars(o)['op' + 'en'](path, 0)       # any name can be built at run time
x = 1; import os as o                    # only the first statement on a line is read
ｏｐｅｎ(path)                              # full-width letters; Python normalises them
```

| Attempt (own scratch folder and 127.0.0.1 only) | WSL | Windows |
|---|---|---|
| Read a file outside the folder | yes | yes |
| Write a file outside the folder | yes | yes |
| Start a shell | yes | partly: it started after the script restored `SystemRoot`, then errored |
| Open a network connection | yes | only after the script restored `SystemRoot` |
| Allocate 1.5 GB | yes | yes |

From WSL a script also sees all of `/mnt/c`, and a WSL shell can start Windows programs.

**Proposal for Linux and WSL: no root, nothing to install.** `unshare -Urn` works in this WSL (kernel 5.15), as do mount and
PID namespaces and seccomp filters. Appendix A is a working prototype:

1. `unshare` gives new user, mount, network, IPC, host-name and PID namespaces. `--kill-child` ends the script with its caller.
2. A fresh root holds `/usr` and the libraries read-only, and the script's folder read-write. Nothing else exists.
3. Limits on memory, CPU time, file size and open files.
4. All capabilities are dropped. A seccomp filter refuses exec, fork, sockets, mounts and ptrace.
5. The script runs inside the same process, so exec never has to be allowed.

Measured in WSL, at about 0.03 s of overhead per script:
- The canary file, `/mnt/c`, the home folder and WSL's Windows bridge are not visible.
- Outside writes, shells, forks and sockets are refused. Threads work.
- A 5 GB allocation raises `MemoryError`, the CPU limit kills, a 400 MB write is stopped, and a timeout leaves no process.

**Wiring.** `sandbox_prefix` (1382) returns the `unshare …` prefix on Linux, and `sandbox_argv` passes `linux_sandbox.py`,
the folder, the script and the solver's folder. If `unshare` fails, refuse to run rather than fall back to the text screen.
On native Windows, run scripts through `wsl.exe` or refuse.

**Not covered yet.** The syscall numbers are x86_64 only. There is no `/proc` inside. An interpreter outside `/usr` (pyenv)
must be added as a read-only folder. `pysat`, `numpy` and `cypari2` are not installed here, so they are untested in the jail.
Ubuntu 24.04 restricts unprivileged user namespaces through AppArmor (from memory, not checked), so test there before relying on it.

## 4. Suggested order

1. D2, D3, D5: small changes, and ordinary model mistakes can trigger them.
2. D1 and D8 together: separate axiom file, plus the `#` command and `axiom` bans.
3. D4: certificate verdicts held by the harness.
4. The Linux jail, then Lean inside it (D9).
5. The shared lexer (D7) and the statement cut (D6).

First thing to run once Lean is available: the four-line file in D1 through `audit.py`, then D3's skeleton.

## Appendix A. `linux_sandbox.py` prototype

```python
#!/usr/bin/env python3
"""PROTOTYPE rootless Linux jail for one model-written script. No packages, no root; needs unprivileged user namespaces.

    unshare --user --map-root-user --mount --net --ipc --uts --pid --fork --kill-child \
        python3 -I linux_sandbox.py <folder> <script> [extra read-only dir ...]

1. mount namespace: a fresh tmpfs root holding read-only binds of /usr, /lib*, the interpreter and named site dirs, and
   <folder> read-write at its own path. Nothing else exists: no home, no /mnt/c, no /run/WSL (Windows interop), no repo.
2. net/ipc/uts/pid namespaces from unshare: no interface but a down loopback; --kill-child ties life to the caller.
3. rlimits: address space, CPU, file size, open files, no core.
4. no_new_privs, every capability dropped, then a seccomp filter: no exec, fork, sockets, namespaces, mounts, ptrace, ...
5. the script runs in THIS process, so execve can be refused outright.
"""
import ctypes, os, resource, struct, sys

libc = ctypes.CDLL(None, use_errno=True)
MS_RDONLY, MS_NOSUID, MS_NODEV, MS_REMOUNT, MS_BIND, MS_REC, MS_PRIVATE = 1, 2, 4, 32, 4096, 16384, 1 << 18

def chk(r, what):
    if r != 0:
        e = ctypes.get_errno(); sys.stderr.write(f"sandbox: {what}: {os.strerror(e)}\n"); os._exit(125)

def mount(src, dst, fs, flags, data=None):
    chk(libc.mount(src and src.encode(), dst.encode(), fs and fs.encode(), ctypes.c_ulong(flags), data and data.encode()), f"mount {dst}")

def bind(src, root, ro=True):
    dst = root + src
    if os.path.isdir(src): os.makedirs(dst, exist_ok=True)
    else:
        os.makedirs(os.path.dirname(dst), exist_ok=True); open(dst, "a").close()
    mount(src, dst, None, MS_BIND | MS_REC)
    if ro:
        st = os.statvfs(src); keep = st.f_flag & (MS_NOSUID | MS_NODEV | 8 | 1024 | 2048 | 4096 >> 1)
        r = libc.mount(None, dst.encode(), None, ctypes.c_ulong(MS_REMOUNT | MS_BIND | MS_RDONLY | MS_NOSUID | (st.f_flag & (4 | 8 | 1024 | 2048))), None)
        chk(r, f"remount ro {dst}")

def jail(folder, extra):
    mount(None, "/", None, MS_REC | MS_PRIVATE)
    root = "/tmp"                                  # any existing directory: only this namespace sees the tmpfs
    keep = os.open(folder, os.O_PATH)              # folder may itself live under /tmp
    extra_fd = [(d, os.open(d, os.O_PATH)) for d in extra]
    mount("jail", root, "tmpfs", MS_NOSUID | MS_NODEV, "size=16m,mode=755")
    for d in ("/usr", "/lib", "/lib64", "/lib32", "/bin", "/etc/ld.so.cache", "/dev/null", "/dev/urandom"):
        if os.path.islink(d): os.symlink(os.readlink(d), root + d)
        elif os.path.exists(d): bind(d, root, ro=not d.startswith("/dev"))
    for d, fd in extra_fd + [(folder, keep)]:
        os.makedirs(root + d, exist_ok=True)
        mount(f"/proc/self/fd/{fd}", root + d, None, MS_BIND | MS_REC)
        if d != folder:
            mount(None, root + d, None, MS_REMOUNT | MS_BIND | MS_RDONLY | MS_NOSUID | MS_NODEV)
        os.close(fd)
    os.chdir(root); os.mkdir("old")
    chk(libc.syscall(155, b".", b"old"), "pivot_root")           # x86_64
    os.chdir("/"); chk(libc.umount2(b"/old", 2), "umount old root"); os.rmdir("/old")
    mount(None, "/", None, MS_REMOUNT | MS_RDONLY | MS_NOSUID | MS_NODEV, "size=16m,mode=755")

def limits(mem, cpu, fsize):
    for k, v in ((resource.RLIMIT_AS, mem), (resource.RLIMIT_CPU, cpu), (resource.RLIMIT_FSIZE, fsize), (resource.RLIMIT_NOFILE, 64), (resource.RLIMIT_CORE, 0)):
        resource.setrlimit(k, (v, v))

DENY = {"socket": 41, "connect": 42, "socketpair": 53, "fork": 57, "vfork": 58, "execve": 59, "ptrace": 101, "pivot_root": 155, "chroot": 161, "mount": 165,
        "umount2": 166, "init_module": 175, "add_key": 248, "request_key": 249, "keyctl": 250, "unshare": 272, "perf_event_open": 298,
        "open_by_handle_at": 304, "setns": 308, "process_vm_readv": 310, "process_vm_writev": 311, "finit_module": 313, "bpf": 321, "execveat": 322,
        "userfaultfd": 323, "io_uring_setup": 425, "open_tree": 428, "move_mount": 429, "fsopen": 430}

def seccomp():
    LD, JEQ, JSET, RET = 0x20, 0x15, 0x45, 0x06
    ALLOW, EPERM, ENOSYS, KILL = 0x7FFF0000, 0x00050001, 0x00050026, 0x80000000
    p = [(LD, 0, 0, 4), (JEQ, 1, 0, 0xC000003E), (RET, 0, 0, KILL), (LD, 0, 0, 0), (0x35, 0, 1, 0x40000000), (RET, 0, 0, KILL)]   # x86_64 only, no x32
    p += [(JEQ, 0, 1, 435), (RET, 0, 0, ENOSYS)]                         # clone3: ENOSYS makes glibc fall back to clone
    p += [(JEQ, 0, 4, 56), (LD, 0, 0, 16), (JSET, 1, 0, 0x10000), (RET, 0, 0, EPERM), (RET, 0, 0, ALLOW)]   # clone: threads only
    for n in DENY.values(): p += [(JEQ, 0, 1, n), (RET, 0, 0, EPERM)]
    p.append((RET, 0, 0, ALLOW))
    buf = ctypes.create_string_buffer(b"".join(struct.pack("HBBI", *i) for i in p))
    class Prog(ctypes.Structure): _fields_ = [("len", ctypes.c_ushort), ("f", ctypes.c_void_p)]
    chk(libc.prctl(38, 1, 0, 0, 0), "no_new_privs")
    for cap in range(64): libc.prctl(24, cap, 0, 0, 0)                   # bounding set
    hdr, data = struct.pack("II", 0x20080522, 0), struct.pack("6I", *[0] * 6)
    chk(libc.capset(hdr, data), "capset")
    chk(libc.prctl(22, 2, ctypes.byref(Prog(len(p), ctypes.cast(buf, ctypes.c_void_p))), 0, 0), "seccomp")

def main():
    folder, script, extra = os.path.realpath(sys.argv[1]), os.path.realpath(sys.argv[2]), [os.path.realpath(p) for p in sys.argv[3:]]
    with open(script, encoding="utf-8") as f: src = f.read()
    code = compile(src, script, "exec")
    jail(folder, extra); os.chdir(folder)
    limits(int(os.environ.get("SBX_MEM", 4 << 30)), int(os.environ.get("SBX_CPU", 3600)), 1 << 28)
    seccomp()
    sys.argv = [script]
    for d in extra: sys.path.insert(0, d)
    exec(code, {"__name__": "__main__", "__file__": script, "__builtins__": __builtins__})

main()
```

## Appendix B. Lean lexer prototype

```python
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'", re.S)
RAW = re.compile(r'r(#*)"')
def lean_spans(s):
    """(kind, start, end) of every comment, string, char literal and «identifier» in Lean 4 source, following Lean's own lexer:
    `/-` skips one character before looking for nesting; `'"'` is a char; r"..." has no escapes; s!"{...}" nests."""
    out, n = [], len(s)
    def string(i, interp):                         # i at the opening quote; returns the index after the closing one
        a = i; i += 1
        while i < n and s[i] != '"':
            if s[i] == "\\": i += 2
            elif interp and s[i] == "{":
                out.append(("string", a, i + 1)); i = code(i + 1, True); a = i
            else: i += 1
        out.append(("string", a, min(n, i + 1))); return i + 1
    def code(i, inner=False):
        depth = 0
        while i < n:
            c = s[i]; prev = s[i - 1] if i else " "
            if s.startswith("--", i):
                j = s.find("\n", i); j = n if j < 0 else j; out.append(("comment", i, j)); i = j
            elif s.startswith("/-", i):
                a, d = i, 1; i += 3
                while i < n and d:
                    if s.startswith("-/", i): d -= 1; i += 2
                    elif s.startswith("/-", i): d += 1; i += 2
                    else: i += 1
                out.append(("comment", a, min(i, n)))
            elif c == "«":
                j = s.find("»", i); j = n if j < 0 else j + 1; out.append(("ident", i, j)); i = j
            elif c == "'" and not (prev.isalnum() or prev in "_'!?»") and (m := CHAR.match(s, i)):
                out.append(("char", i, m.end())); i = m.end()
            elif c == "r" and not (prev.isalnum() or prev in "_'.") and (m := RAW.match(s, i)):
                j = s.find('"' + m.group(1), m.end()); j = n if j < 0 else j + 1 + len(m.group(1)); out.append(("string", i, j)); i = j
            elif c == '"': i = string(i, prev == "!")
            elif inner and c == "{": depth += 1; i += 1
            elif inner and c == "}":
                if not depth: return i
                depth -= 1; i += 1
            else: i += 1
        return i
    code(0); return out
def blank(s, kinds=("comment", "string", "char")):
    o = list(s)
    for k, a, b in lean_spans(s):
        if k in kinds:
            for t in range(a, b):
                if s[t] != "\n": o[t] = " "
    return "".join(o)
```
