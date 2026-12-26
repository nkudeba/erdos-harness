# Hooks for domain.py

Twenty small patches: nineteen in `harness.py`, one in `result_feed.py`. Each OLD block occurs exactly once in the file as it stood on
2026-12-25 at 20:15 (commit 61c212d) and is anchored on its text, so line numbers do not matter. Replace OLD by NEW. They work as a set: 2 before the
rest, 6 with 7, 7 with 14. Hooks 14 to 20 and the changes in 2, 3, 5, 7 and 11 answer the red team's report (`judges/r3-domain.md`).

Tested on 2026-12-25 in WSL, on complete copies of the working tree: `tests.test_domain` (124 tests) passes without and with the hooks, and every other
test file gives the same counts either way (test_atlas_pages, test_atlas_refresh, test_evolve and test_laws fail in both), except one test of
test_result_feed that depends on file times: it passed 5 of 60 times without the hooks and 3 of 60 with them. With the
hooks applied, the tests drive whole foreign runs with a stand-in for the engine stage, the real session caller with a stand-in for the model, and
`reverify` with a stand-in for Lean; the red team's scripts were run on the same copy, one of them with real Lean. No run with a real model.

## 1. Import (`harness.py`)

OLD
```python
import argparse
import ast
from solution_review
```
NEW
```python
import argparse
import ast
import domain
from solution_review
```

## 2. Load through the specification (`harness.py`)

An old `erdos_<n>.json` comes back unchanged (tested on all of them), so prompts and the resume check do not move. Any other file must follow the schema, or the run stops with the reason. `synthetic` covers the two writers of made-up ids that are not marked in the file: masked deductive problems (`--benchmark`) and any run that is taken up again (`reverify` and `brief` do that without `--benchmark`): its problem was accepted when it began, and the resume check compares the two.

OLD
```python
        self.problem = json.loads(resolve_problem_path(args.problem).read_text())
```
NEW
```python
        self.problem = domain.load_problem(resolve_problem_path(args.problem), 
                                           synthetic=bool(getattr(args, "benchmark", False) or args.resume))
```

## 3. No prompt calls a foreign problem an Erdős problem (`harness.py`)

Templates print `erdosproblems.com #<id>` and `Erdos #<id>`. `relabel` puts the slug in their place and touches nothing else: `mask_prompt` would also rewrite a statement about Erdős spaces. With `--masked` the operator asks for that, so it still runs.

OLD
```python
        return mask_prompt(prompt) if getattr(getattr(self, "args", None), "masked", False) else prompt
```
NEW
```python
        problem = getattr(self, "problem", None) or {}               # some tests build a bare Harness
        prompt = domain.relabel(prompt, problem) if domain.is_foreign(problem) else prompt
        return mask_prompt(prompt) if getattr(getattr(self, "args", None), "masked", False) else prompt
```

## 4. The literature call must not be sent to erdosproblems.com/<internal number> (`harness.py`)

OLD
```python
                                    + WEB_LITERATURE_ADDENDUM.format(pid=self.problem["id"]))
```
NEW
```python
                                    + ("" if domain.is_foreign(self.problem) else WEB_LITERATURE_ADDENDUM.format(pid=self.problem["id"])))
```

## 5. The session's public files (`harness.py`)

Training data, inputs, baseline, and the frozen checker, CNF or simulator, as files next to TASK.md. `public_files` leaves out the held-out file.

OLD
```python
            for rel, body in (files or {}).items():          # e.g. prior/<label>.md for the deep dive; never outside sb
```
NEW
```python
            for rel, body in {**getattr(self, "domain_files", {}), **(files or {})}.items():   # e.g. prior/<label>.md for the deep dive; never outside sb
```

## 6. Route a problem whose verifier is not Lean (`harness.py`)

Before any Lean stage, `--stop-after` and `--open` included. A foreign problem with verifier `lean` goes on as before.

OLD
```python
                self.stage_informal_context()
                if getattr(self.args, "stop_after", None) == "explore":
```
NEW
```python
                self.stage_informal_context()
                if domain.is_foreign(self.problem) and self.problem["verifier"] != "lean":
                    return self.run_domain()
                if getattr(self.args, "stop_after", None) == "explore":
```

## 7. The new method (`harness.py`)

It stands before `run`. `sealed` comes from what hook 14 wrote down when each session ran, so on Windows (`contained: partial`) held-out data is refused, no look is spent, and taking the run up again elsewhere does not change that. The log gets session, kind, status and seconds; texts and hashes stay in the run folder.

OLD
```python
    def run(self):
        pid = self.problem["id"]
```
NEW
```python
    def run_domain(self):
        """A problem whose verifier is not Lean (domain.py). The engine works on the frozen contract, then the harness itself checks
        the file `artifact` of each session. Never returns 0: that code means proved in Lean."""
        spec = domain.load_spec(resolve_problem_path(self.args.problem))
        if spec.sha != self.problem["spec_sha"]:
            raise RuntimeError("the problem specification changed since this run started")
        self.state["statement"] = domain.contract(spec)
        self.domain_files = {k: body.decode("utf-8", "replace") for k, body in domain.public_files(spec).items()}
        self.args.discover, self.args.discover_mode = "on", "engine"
        self.save()
        try:
            self.stage_discover()
        except Harness.BudgetExhausted as e:              # what the sessions left behind is still checked
            self.log.event("run", "stopped_on_budget", detail=str(e))
        engine = self.run_dir / "engine"
        verdicts = domain.verify_run(spec, engine / "sessions", sealed=domain.contained(engine))
        for v in verdicts:
            self.log.event("domain", "verdict", **{k: v[k] for k in ("session", "kind", "status", "seconds")})
        code = domain.exit_code(spec, verdicts[0]) if verdicts else 2
        self.state["domain"], self.state["outcome"] = verdicts, verdicts[0]["status"] if verdicts else "no_artifact"
        self.save()
        (self.run_dir / "report.md").write_text("\n\n".join(f"{domain.report_line(spec, v)}\n\n{v['session']}: {v['detail']}" for v in verdicts)
                                                or f"{spec.slug}: no session left a file named `artifact`.\n", encoding="utf-8")
        self.log.event("run", "end", outcome=self.state["outcome"], spent_usd=round(self.spent_usd(), 2))
        (self.run_dir / "DONE").write_text(json.dumps({"outcome": self.state["outcome"], "exit": code}))
        return code

    def run(self):
        pid = self.problem["id"]
```

## 8. knowledge/solved is for catalogue problems known to be settled (`harness.py`)

Today a missing `open` key counts as solved. All sixteen old files without the key have a status line that says PROVED, DISPROVED or solved, and that line is now what is read.

OLD
```python
            elif verdict["all_clear"] and not getattr(self, "direction", None) and not self.problem.get("open"):
```
NEW
```python
            elif verdict["all_clear"] and not getattr(self, "direction", None) and domain.saves_as_solved(self.problem):
```

## 9. The atlas shows catalogue problems only (`harness.py`)

OLD
```python
        briefs = ROOT / "atlas-data" / "briefs"
        briefs.mkdir(parents=True, exist_ok=True)
```
NEW
```python
        if domain.is_foreign(self.problem):
            self.state["brief"] = {"dir": str(out)}
            self.save()
            return True
        briefs = ROOT / "atlas-data" / "briefs"
        briefs.mkdir(parents=True, exist_ok=True)
```

## 10. RUN-SUMMARY (`harness.py`)

Adds `slug=`, `field=` and `claim_status=` for a foreign problem; every other line stays as it is. `verified=` still means Lean and nothing else.

OLD
```python
    return RUN_SUMMARY_PREFIX + " " + " ".join(fields)
```
NEW
```python
    return RUN_SUMMARY_PREFIX + " " + " ".join(domain.summary_fields(st, fields))
```

## 11. Exit 0 is not for a theorem about a model of nature (`harness.py`)

The code of the process, for every kind of run. Hooks 15 to 19 do the same where a DONE file is written, because `summary`, `predict.py` and the watchers read that. `run` itself still returns 0, since `--open` and the research loop decide by that code whether a part is proved and its proof is saved.

OLD
```python
        rc = h.run()
```
NEW
```python
        rc = domain.cap_exit(h.problem, h.run())
```

## 12. The feed never guesses a problem number from a folder name (`result_feed.py`)

This is how a knot called `7_4` became Erdős #7.

OLD
```python
    if not str(pid).isdigit():
        m=re.search(r'erdos(\d+)',str(run.relative_to(root/'runs')));pid=m.group(1) if m else None
```
NEW
```python
    if problem.get('slug'):return None
    if pid is None:
        m=re.search(r'erdos(\d+)',str(run.relative_to(root/'runs')));pid=m.group(1) if m else None
```

## 13. The brief (`harness.py`)

Its writer is told `solved: true` after any clear Lean check, which is wrong for a theorem about a model of nature, and it never sees the verdict of a verifier other than Lean.

OLD
```python
        solved = bool(f["verified"]) and f["outcome"] == "proved"
        floors = f["search_floors"]
        facts = {
```
NEW
```python
        solved = bool(f["verified"]) and f["outcome"] == "proved" and self.problem.get("field") != "science"
        floors = f["search_floors"]
        facts = {
            **domain.brief_facts(self.state),
```

## 14. Write down the containment of every session (`harness.py`)

One line for each session and each further leg, when it starts, in `engine/containment.jsonl`, outside the folder the session may write to. `domain.contained` reads it.

OLD
```python
            self.log.event("llm", "request", purpose=purpose, chars=len(prompt), effort=effort, budget=budget, label=label,
                           **({"continuation": True} if keep_notebook else {}))
```
NEW
```python
            with lock, (self.run_dir / "engine" / "containment.jsonl").open("a", encoding="utf-8") as f:
                held = jail.jail_status()["contained"] if sandbox_prefix(str(sb)) else "no"
                f.write(json.dumps({"session": label, "contained": held}) + "\n")
            self.log.event("llm", "request", purpose=purpose, chars=len(prompt), effort=effort, budget=budget, label=label,
                           **({"continuation": True} if keep_notebook else {}))
```

## 15. DONE of an `--open` run (`harness.py`)

OLD
```python
        rc = 0 if proved_any else 3 if partial_any else 2
```
NEW
```python
        rc = domain.cap_exit(self.problem, 0 if proved_any else 3 if partial_any else 2)
```

## 16. DONE of the research loop (`harness.py`)

OLD
```python
        (self.run_dir / "DONE").write_text(json.dumps({"proved": proved, "outcome": outcome, "exit": rc,
```
NEW
```python
        (self.run_dir / "DONE").write_text(json.dumps({"proved": proved, "outcome": outcome, "exit": domain.cap_exit(self.problem, rc),
```

## 17. DONE of a direction in `reverify` (`harness.py`)

OLD
```python
        (cdir / "DONE").write_text(json.dumps({"proved": True, "outcome": outcome, "exit": rc,
```
NEW
```python
        (cdir / "DONE").write_text(json.dumps({"proved": True, "outcome": outcome, "exit": domain.cap_exit(h.problem, rc),
```

## 18. DONE of an `--open` run in `reverify` (`harness.py`)

OLD
```python
        rc = 0 if 0 in results.values() else 3 if 3 in results.values() else 2
```
NEW
```python
        rc = domain.cap_exit(h.problem, 0 if 0 in results.values() else 3 if 3 in results.values() else 2)
```

## 19. The code of `reverify` for one direction (`harness.py`)

OLD
```python
        rc = 0 if verified.get("run") is True else 2
    emit_run_summary(run_dir, rc)
```
NEW
```python
        rc = domain.cap_exit(h.problem, 0 if verified.get("run") is True else 2)
    emit_run_summary(run_dir, rc)
```

## 20. The log of a foreign problem holds no text and no hash (`harness.py`)

Existing events carry free text: `literature_settled` logs a title and a reason, a failed session or a Lean check its error, others names or statements. For a foreign problem `run_log` lets a fixed list of keys through, and of those only numbers and short codes, in the file and on the screen. What the harness also keeps in state.json and the session folders is unchanged; a text that only went to the log, such as the error of one Lean check, is lost for such a run. A catalogue problem logs as before.

OLD
```python
        self.log = RunLog(self.run_dir)
```
NEW
```python
        self.log = domain.run_log(RunLog(self.run_dir), self.problem)
```

## To know before real held-out data is used

- **`sealed` covers the scripts of a session, not everything.** The CLI's own Read tool is confined by `scoped_read_rules`, not by the kernel. Keep
  held-out files of real problems outside the repository but INSIDE your home folder (on macOS the jail denies reads only there); a spec may
  point to them with a path relative to its own folder.
- **The ledger of looks** is `~/.erdos-harness/held-out-looks`, one for each user account. Windows and WSL are two accounts, and another machine is a third.
- **Personal data.** Hook 20 keeps texts and hashes out of the logs, but the run folder's name and the names of partial Lean results hold the internal
  number, which is computed from the slug, and RUN-SUMMARY prints the slug itself. A namespace or id must therefore never identify a person.

## Left alone on purpose

- The literature search needs no hook any more: `evidence.py` reads `field` and `literature.openalex_fields` from the problem as `domain.py` writes it.
  Nothing reads `literature.sites` yet.
- **System prompts still name the catalogue** and do not pass through `_outbound` (r1-generality.md, G5): `WEB_SYSTEM_PROMPT` calls itself a stage "for Erdős
  problems" and allows only erdosproblems.com, arXiv and MathOverflow; `NOVELTY_WEB_SYSTEM_PROMPT` lists erdosproblems.com among its sources and asks for
  mathematics only. That misleads rather than misfiles, and it is wrong for science. `ENGINE_SYSTEM_PROMPT` names no catalogue but says "research mathematician".
- `known_search_floor` and `search_futility` read bounds out of prose. For a foreign problem they find the text of `known_best`; use its fields instead
  if a foreign Lean problem ever reaches the search stage.
- The prompts of `_web_caller` and of the fallback reviews do not pass through `_outbound` either, so hook 3 does not reach them.
