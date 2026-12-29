"""Every commit is pushed, nothing is forced, and a key never leaves (gitpush.py)."""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "benchmarks" / "timesplit"))
import gitpush as G
import loop as L

KEY = "sk-" + "ant-" + "api03abcdef"          # never written out whole: this file goes through the scan too


class Pushing(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(self.tmp.cleanup)
        base = Path(self.tmp.name)
        self.repo, self.origin = base / "repo", base / "origin.git"
        self.repo.mkdir()
        env = patch.dict(os.environ, {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
                                      "GIT_COMMITTER_EMAIL": "t@t", "GIT_CONFIG_GLOBAL": os.devnull})
        env.start()
        self.addCleanup(env.stop)
        subprocess.run(["git", "init", "-q", "--bare", str(self.origin)], check=True)
        self.git("init", "-q", "-b", "main")
        self.git("remote", "add", "origin", str(self.origin))
        shutil.copy(ROOT / "gitpush.py", self.repo / "gitpush.py")
        self.commit("base")
        self.git("push", "-q", "origin", "main")

    def git(self, *a, check=True):
        return subprocess.run(["git", *a], cwd=self.repo, capture_output=True, text=True, check=check).stdout.strip()

    def commit(self, message, name="a.txt", text=None):
        (self.repo / name).parent.mkdir(parents=True, exist_ok=True)
        (self.repo / name).write_text(text or message)
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)

    def on_origin(self, branch="main"):
        return subprocess.run(["git", "rev-parse", "-q", "--verify", f"refs/heads/{branch}"], cwd=self.origin,
                              capture_output=True, text=True).stdout.strip()

    def test_the_hook_pushes_an_ordinary_commit_on_any_branch(self):
        self.assertEqual(G.install(self.repo), [])
        self.commit("one")
        self.assertEqual(self.on_origin(), self.git("rev-parse", "HEAD"))
        self.git("checkout", "-q", "-b", "idea")
        self.commit("two")
        self.assertEqual(self.on_origin("idea"), self.git("rev-parse", "HEAD"))
        self.assertEqual(G.unpushed(self.repo), {})

    def test_a_loop_commit_is_pushed_though_it_runs_no_hook(self):
        (self.repo / "a.txt").write_text("v2")
        with patch.object(L, "ROOT", self.repo):
            sha = L.commit_to_branch("iteration", paths=["a.txt"])
        self.assertEqual(self.on_origin(L.BRANCH), sha)

    def test_a_failed_push_keeps_the_commit_and_the_next_one_takes_it_along(self):
        G.install(self.repo)
        self.git("remote", "set-url", "origin", str(self.origin) + ".gone")
        self.commit("offline")
        self.assertEqual(G.unpushed(self.repo), {"main": 1})
        self.git("remote", "set-url", "origin", str(self.origin))
        self.commit("online again")
        self.assertEqual(self.on_origin(), self.git("rev-parse", "HEAD"))

    def test_a_rewritten_commit_is_refused_and_never_forced(self):
        before = self.on_origin()
        self.git("commit", "-q", "--amend", "-m", "rewritten")
        r = G.push(self.repo)
        self.assertFalse(r["pushed"])
        self.assertIn("rejected", r["why"])
        self.assertEqual(self.on_origin(), before)

    def test_a_key_or_a_private_file_stops_the_push(self):
        before = self.on_origin()
        self.commit("a key", "notes.txt", f"token = {KEY}\n")
        (self.repo / "notes.txt").write_text("clean\n")
        self.git("commit", "-q", "-am", "taken out again, but still in the history")
        r = G.push(self.repo)
        self.assertIn("notes.txt", r["why"])
        self.assertNotIn(KEY, G.report(r))
        self.git("reset", "-q", "--hard", before)
        self.commit("feed", ".result-feed/pages-passphrase", "x")
        self.assertIn("private file", G.push(self.repo)["why"])
        self.assertEqual(self.on_origin(), before)

    def test_somebody_elses_hook_is_left_alone(self):
        hook = self.repo / ".git" / "hooks" / "post-commit"
        hook.parent.mkdir(exist_ok=True)
        hook.write_text("#!/bin/sh\nexit 0\n")
        self.assertEqual(len(G.install(self.repo)), 1)
        self.assertEqual(hook.read_text(), "#!/bin/sh\nexit 0\n")

    def test_no_remote_and_no_branch_are_reasons_not_errors(self):
        self.git("remote", "remove", "origin")
        self.assertEqual(G.push(self.repo)["why"], "no remote named origin")
        self.git("checkout", "-q", "--detach")
        self.assertEqual(G.push(self.repo)["why"], "detached HEAD")


if __name__ == "__main__":
    unittest.main()
