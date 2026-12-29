"""Push every commit as soon as it is made.

    python gitpush.py --install     # put the hooks into this clone (once per clone; loop.py and resolution.py do it too)
    python gitpush.py               # push the current branch now
    python gitpush.py --check       # list local branches with commits origin does not have; exit 1 if there are any

Why (operator, 2026-12-29): 109 commits sat on one machine for four days, because the loop's rules said never to push.

- The post-commit and post-merge hooks call this file, so a commit made by hand, by an agent or by the harness is pushed.
  The publisher (`atlas_refresh.py`) sets ERDOS_NO_AUTOPUSH, because it pushes and reconciles `main` itself.
  `loop.py commit` builds its commit without `git commit`, which runs no hook, so it calls `push` itself.
- Each branch goes to the branch of the same name on origin. Nothing is ever forced. A push that fails never undoes the
  commit: it says why, `--check` keeps listing it, and the next commit's push takes it along.
- The repository is PUBLIC. The commits about to go out are scanned first, and a key, a token or a file from PRIVATE stops
  the push. Take it out of the unpushed commits; do not work around the scan.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
HOOKS = ("post-commit", "post-merge")
MARK = "# erdos-harness: push every commit"
HOOK = f"""#!/bin/sh
{MARK} (gitpush.py writes this file)
[ -n "$ERDOS_NO_AUTOPUSH" ] && exit 0
top=$(git rev-parse --show-toplevel) || exit 0
[ -f "$top/gitpush.py" ] || exec git push -q origin HEAD
for py in python3 python; do
  "$py" -c "" >/dev/null 2>&1 && exec "$py" "$top/gitpush.py" --hook
done
echo "gitpush: no python found, commit NOT pushed" >&2
"""
SECRET = re.compile(r"sk-ant-[A-Za-z0-9]{3}|gh[pousr]_[A-Za-z0-9]{20}|github_pat_[A-Za-z0-9]{10}|AKIA[0-9A-Z]{16}|"
                    r"-----BEGIN [A-Z ]*PRIVATE KEY|xox[bp]-[0-9]{5}")
PRIVATE = re.compile(r"(^|/)(\.result-feed/|\.env$|\.credentials\.json$|pages-passphrase$|settings\.local\.json$)")
TIMEOUT = 300


def _git(repo: Path, *args: str, timeout: int = 60) -> subprocess.CompletedProcess:
    # a hook inherits GIT_DIR and GIT_INDEX_FILE from the commit that ran it; -C must decide instead
    env = {k: v for k, v in os.environ.items() if k not in ("GIT_DIR", "GIT_INDEX_FILE", "GIT_WORK_TREE")}
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, encoding="utf-8", errors="replace",
                          timeout=timeout, env={**env, "GIT_TERMINAL_PROMPT": "0"})


def current_branch(repo: Path) -> str:
    return _git(repo, "symbolic-ref", "-q", "--short", "HEAD").stdout.strip()


def blocked(repo: Path, branch: str) -> str | None:
    """Why the commits origin lacks must not go out, or None. It names the file, never the text that matched."""
    new = [f"refs/heads/{branch}", "--not", "--remotes=origin"]
    names = _git(repo, "log", "--format=", "--name-only", "--diff-filter=AM", *new)
    patch = _git(repo, "log", "--format=", "-p", "-U0", "--no-color", "--no-ext-diff", *new, timeout=TIMEOUT)
    if names.returncode or patch.returncode:
        return "the outgoing commits could not be scanned"
    if (hit := next((n for n in names.stdout.splitlines() if PRIVATE.search(n)), None)):
        return f"{hit} is a private file"
    path = "?"
    for line in patch.stdout.splitlines():
        if line.startswith("+++ "):
            path = line[4:].removeprefix("b/")
        elif line.startswith("+") and SECRET.search(line):
            return f"{path} holds what looks like a key or token"
    return None


def push(repo: Path = ROOT, branch: str | None = None) -> dict:
    """Push one branch. Returns {"pushed": True, "branch": b} or {"pushed": False, "branch": b, "why": reason}."""
    branch = branch or current_branch(repo)
    if not branch:
        return {"pushed": False, "branch": "", "why": "detached HEAD"}
    no = lambda why: {"pushed": False, "branch": branch, "why": why}
    try:
        if "origin" not in _git(repo, "remote").stdout.split():
            return no("no remote named origin")
        if (why := blocked(repo, branch)):
            return no(why)
        ref = f"refs/heads/{branch}"
        r = _git(repo, "push", "--porcelain", "origin", f"{ref}:{ref}", timeout=TIMEOUT)
    except (OSError, subprocess.TimeoutExpired) as e:
        return no(type(e).__name__)
    if r.returncode == 0:
        return {"pushed": True, "branch": branch}
    refused = [line.split("\t")[-1] for line in r.stdout.splitlines() if line.startswith("!\t")]
    return no(refused[0] if refused else ((r.stderr or r.stdout).strip().splitlines() or ["git push failed"])[-1][:200])


def unpushed(repo: Path = ROOT) -> dict[str, int]:
    """Local branches with commits that no branch on origin has, by origin as last fetched."""
    out = {}
    for b in _git(repo, "for-each-ref", "--format=%(refname)", "refs/heads").stdout.split():
        n = int(_git(repo, "rev-list", "--count", b, "--not", "--remotes=origin").stdout or 0)
        if n:
            out[b.removeprefix("refs/heads/")] = n
    return out


def install(repo: Path = ROOT) -> list[str]:
    """Write the hooks. A hook somebody else wrote is left alone and named in the answer."""
    where = _git(repo, "rev-parse", "--git-path", "hooks")
    if where.returncode:
        return ["not a git repository"]
    folder, problems = Path(repo, where.stdout.strip()), []
    folder.mkdir(parents=True, exist_ok=True)
    for name in HOOKS:
        f = folder / name
        old = f.read_text(encoding="utf-8", errors="replace") if f.exists() else None
        if old is not None and MARK not in old:
            problems.append(f"{f} exists and is not ours: add a call to gitpush.py --hook to it")
        elif old != HOOK:
            f.write_text(HOOK, encoding="utf-8", newline="\n")
            f.chmod(0o755)
    return problems


def report(result: dict) -> str:
    return (f"gitpush: {result['branch']} pushed" if result["pushed"]
            else f"gitpush: {result['branch'] or 'HEAD'} NOT pushed: {result['why']}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--install", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--hook", action="store_true", help="called by the hooks: always exits 0")
    args = ap.parse_args()
    if args.install:
        problems = install()
        print("\n".join(problems) or "hooks installed: every commit in this clone is pushed")
        return 1 if problems else 0
    if args.check:
        left = unpushed()
        print("\n".join(f"{b}: {n} commit(s) not on origin" for b, n in left.items()) or "everything is on origin")
        return 1 if left else 0
    result = push()
    print(report(result), file=sys.stderr)
    return 0 if args.hook or result["pushed"] else 1


if __name__ == "__main__":
    sys.exit(main())
