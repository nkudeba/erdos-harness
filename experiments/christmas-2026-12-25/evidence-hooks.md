# Hooking `evidence.py` into the harness

`evidence.py` is written and tested, and nothing calls it yet. These are the changes that make `harness.py` and
`resolution.py` use it, in the order of section 6 of `judges/r1-evidence.md`. `library.py` needs none.

- Each change is an exact "Old" text that occurs once in the file, and its "New" text. If an old text is no longer found,
  the file has moved on: read the function and make the same change by hand.
- Hooks 1 to 4 belong together, because hook 1 changes what the others receive. Hooks 5, 6 and 7 each stand alone.
- Checked on 2026-12-25 on a scratch copy of the tree with every hook applied: `test_engine` (with the two tests of section
  4), `test_records`, `test_claim_status` and `test_resolution` pass on Linux, with the test changes named here.
- Benchmark and masked runs keep getting no search at all. No hook changes that.
- What may be logged: `report["line"]`, `report["errors"]`, `report["sources"]`. They hold counts and causes. Never log
  queries, titles, authors or a reply's text.

**What each kind of claim needs** (`evidence.REQUIRED`; a source in brackets is a choice of one):

| Kind | Sources that must answer |
|---|---|
| `theorem` | arXiv, zbMATH, (the problem's page) |
| `physics`: a theorem in mathematical physics | the same, plus **GitHub registries and Zenodo** |
| `record`: a best known value, bound or construction by computer | the same, plus **GitHub registries and Zenodo** |
| `value`: an integer value | `theorem`, plus OEIS asked by value with the linked b-files. A record that is an integer is both `value` and `record` |
| `listed` | `theorem`, plus (the claims page) and the list's database |
| `formal` | `theorem`, plus Mathlib, formal-conjectures, Zulip |
| `logic` | arXiv, zbMATH, DataCite |
| `science` | (Europe PMC or arXiv), (PDB, UniProt, ChEMBL or PubChem) |

Elsewhere GitHub registries and Zenodo are leads: worth a `sweep` when there is time. Their hits then turn `not-found` into
`ok` ("someone must read these") and are named in `Coverage.leads`; their failure blocks nothing and is named in
`Coverage.aside`. Everything in them is self-published, whatever label a registry gives it.

`evidence.kinds_for(problem, record=...)` picks the kinds from the problem file: `physics` when a tag contains the word or
`literature.openalex_fields` has 31, `record` for the campaign's record and explicit objectives. **Tag a problem in
mathematical physics as such**, or the registries are not required for it.

**Refusals.** After a 403, a 429 or a bot check the host is left alone, by every process, until the time it stated (a minute,
then doubling, when it stated none). Hooks must not add retries, another User-Agent or another route.

---

## 1. The literature gate records a failure and never saves it as done (item 1)

### 1a. `harness.py`: one search object, and one place that says whether the search finished

Old:

```python
class LiteratureSearch:
    """The engine's literature search: OpenAlex when called, plus `.web`, a web-enabled caller or None."""
    def __init__(self, search, web=None):
        self.search, self.web = search, web

    def __call__(self, query):
        return self.search(query)
```

New:

```python
class LiteratureSearch:
    """The engine's literature search. `look(queries) -> (works, report)` asks several sources and says whether they answered
    (`evidence.look`); a plain `search(query) -> works` is one source. `.web` is a web-enabled caller or None."""
    def __init__(self, search=None, web=None, look=None):
        self.search, self.web, self.look = search, web, look

    def __call__(self, query):
        return self.search(query)


def literature_look(search, queries: list[str]) -> tuple[list[dict], dict]:
    """(works, report). `report["complete"]` is True only when everything that had to answer did. Without it, finding nothing
    means nothing."""
    if getattr(search, "look", None):
        return search.look(queries)
    works, errors = {}, []
    for q in queries:
        try:
            for w in search(q) or []:
                works.setdefault(str(w.get("title") or "").strip().lower(), w)
        except Exception as e:                    # noqa: BLE001 - network: a query nobody answered
            errors.append(type(e).__name__)
    works.pop("", None)
    return list(works.values()), {"complete": bool(queries) and not errors, "errors": errors,
                                  "line": f"{len(queries) - len(errors)} of {len(queries)} queries answered"}
```

### 1b. `harness.py`, `engine_literature`

The list grows from 24 works to 60 with shorter abstracts, because three sources share it: #32's paper was second in arXiv's
list, and 24 places can go to first hits alone.

Old:

```python
    works, seen = [], set()
    for q in queries:
        try:
            hits = search(q) or []
        except Exception:                                # noqa: BLE001 - one failed search costs one query, not the gate
            continue
        for w in hits:
            key = re.sub(r"\W+", " ", str(w.get("title") or "")).strip().lower()
            if key and key not in seen:
                seen.add(key)
                works.append({"title": str(w.get("title") or "")[:300], "year": str(w.get("year") or ""),
                              "abstract": " ".join(str(w.get("abstract") or "").split())[:900], "query": q})
    text = "\n".join(f"- {w['title']} ({w['year']})" + (f"\n  {w['abstract']}" if w["abstract"] else "")
                     for w in works[:24])
    verdict = {"settled": False, "why": "no works found"}
```

New:

```python
    found, report = literature_look(search, queries)
    works = [{"title": str(w.get("title") or "")[:300], "year": str(w.get("year") or ""), "source": w.get("source") or "",
              "abstract": " ".join(str(w.get("abstract") or "").split())[:600]} for w in found[:60]]
    text = "\n".join(f"- {w['title']} ({', '.join(x for x in (w['year'], w['source']) if x)})"
                     + (f"\n  {w['abstract']}" if w["abstract"] else "") for w in works)
    verdict = {"settled": False, "why": "no works found" if report["complete"] else "not established: the search did not finish"}
```

Old:

```python
            statement=statement, lean=lean, works=clip_middle(text, 14000)), "medium", 0.8)
```

New:

```python
            statement=statement, lean=lean, works=clip_middle(text, 45000)), "medium", 0.8)
```

Old:

```python
    return {"queries": queries, "works": works[:24], "text": clip_middle(text, 9000), "verdict": verdict,
            "cost": round(cost, 4)}
```

New:

```python
    return {"queries": queries, "works": works, "text": clip_middle(text, 9000), "verdict": verdict, "cost": round(cost, 4),
            "complete": report["complete"] and "settled" in verdict and verdict["why"] != "the verdict gave no JSON",
            "sources": report["line"]}
```

### 1c. `harness.py`, `engine_run`: only a finished gate is saved as done, and later prompts are told

A checkpoint written before this change has no `complete`. Its gate counts as finished only if it found works, so an old
"no works found" is asked again.

Old:

```python
    if s.literature_scan and lit_search is not None and not isinstance(ck.get("literature"), dict):
        ck["literature"] = engine_literature(call, s, statement, lean, lit_search, spend)
        keep()
    lit = ck.get("literature") if isinstance(ck.get("literature"), dict) else None
```

New:

```python
    lit = ck.get("literature") if isinstance(ck.get("literature"), dict) else None
    if s.literature_scan and lit_search is not None and not (lit and lit.get("complete", bool(lit.get("works")))):
        # A gate that did not finish is recorded, and the next resume asks again. It was once saved as done, so a search
        # that had only failed read "no works found" for good.
        lit = engine_literature(call, s, statement, lean, lit_search, spend)
        for k in ("literature", "literature_failed"):
            ck.pop(k, None)
        ck["literature" if lit["complete"] or literature_settled(lit, s.literature_stop) else "literature_failed"] = lit
        keep()
```

Old:

```python
        parts.append("LITERATURE SEARCH (OpenAlex, titles and abstracts found today; unverified; check whether any of it "
                     "already settles or advances the problem):\n" + lit["text"])
```

New:

```python
        parts.append("LITERATURE SEARCH (titles and abstracts found by search; unverified; check whether any of it already "
                     "settles or advances the problem):\n" + lit["text"])
    if lit and not lit.get("complete", True):
        parts.append(f"THE LITERATURE SEARCH DID NOT FINISH ({lit['sources']}). That it shows no paper on something says "
                     "nothing about whether one exists: call nothing new on that ground.")
```

---

## 2. `unchecked` stops counting as `validated-new` (item 3)

A claim whose check did not finish becomes `validated-unchecked`. Its proof still counts, so it can carry other claims. It is
not a new result: every place that counts results tests for `validated-new` and so leaves it out (traction, the Lean queue,
`validated`, the build yield). The next resume repeats the check.

### 2a. `harness.py`, `engine_literature_check`

"New" now needs a finished search, and for a claim worth significance 2 or more a web check that searched something. Nothing
found by a finished search is "new" without a judge call.

Old:

```python
    seen, papers = set(), []
    for q in queries:
        try:
            hits = search(q) or []
        except Exception as e:                    # noqa: BLE001 - network: the check is skipped, not passed
            rec.setdefault("search_errors", []).append(f"{q}: {repr(e)[:160]}")
            continue
        for w in hits[:6]:
            key = (w.get("title") or "").strip().lower()
            if key and key not in seen:
                seen.add(key)
                papers.append(w)
    rec["papers"] = [{"title": w.get("title"), "year": w.get("year")} for w in papers][:24]
```

New:

```python
    papers, report = literature_look(search, queries)
    papers = papers[:40]
    rec["sources"] = report["line"]
    if report["errors"]:
        rec["search_errors"] = report["errors"]
    rec["papers"] = [{"title": w.get("title"), "year": w.get("year")} for w in papers]
```

Old:

```python
        body = "\n\n".join(f"[{i}] {w.get('title')} ({w.get('year')})\n{clip_middle(w.get('abstract') or '(no abstract)', 1500)}"
                           for i, w in enumerate(papers[:24], 1))
```

New:

```python
        body = "\n\n".join(f"[{i}] {w.get('title')} ({w.get('year')})\n{clip_middle(w.get('abstract') or '(no abstract)', 1200)}"
                           for i, w in enumerate(papers, 1))
```

Old:

```python
    rec.setdefault("verdict", "unchecked")
    # The web (2026-10-20,
```

New:

```python
    rec.setdefault("verdict", "unchecked" if papers else "new")
    # The web (2026-10-20,
```

Old:

```python
        if searched and w.get("verdict") in ("known", "routine"):
            rec.update({"verdict": w["verdict"], "cite": w.get("cite"), "source": "web"})
    return rec
```

New:

```python
        if searched and w.get("verdict") in ("known", "routine"):
            rec.update({"verdict": w["verdict"], "cite": w.get("cite"), "source": "web"})
    if rec["verdict"] == "new" and not (report["complete"] and (rec.get("web") or {}).get("verdict") != "unchecked"):
        rec["verdict"] = "unchecked"              # a paper nobody could look for is not a paper that does not exist
    return rec
```

### 2b. `harness.py`, `literature_demote`, and the repeat

Old:

```python
    if (lit or {}).get("verdict") in ("known", "routine"):
        v["status"] = f"valid-{lit['verdict']}"
        if "own_status" in v:
            v["own_status"] = v["status"]
```

New:

```python
    verdict, was = (lit or {}).get("verdict"), v.get("own_status") or v.get("status")
    if verdict in ("known", "routine") or (verdict == "unchecked" and was == "validated-new"):
        v["status"] = "validated-unchecked" if verdict == "unchecked" else f"valid-{verdict}"
        if "own_status" in v:
            v["own_status"] = v["status"]


def literature_recheck(call, s: "EngineSettings", statement: str, claims: list[dict], search, spend) -> int:
    """Search again for every claim whose literature check did not finish. Its judges' verdicts stand."""
    n = 0
    for c in claims:
        v = c.get("validation") or {}
        if (v.get("own_status") or v.get("status")) != "validated-unchecked" or not spend.room(s.novelty_budget + 0.3):
            continue
        v["literature"] = engine_literature_check(call, search, s, statement, c)
        spend.add(v["literature"].get("cost"))
        v["status"] = v["own_status"] = "validated-new"
        literature_demote(v, v["literature"])
        n += 1
    if n:
        engine_resolve(claims)
    return n
```

### 2c. `harness.py`, `_valid_status`

Old:

```python
    return st == "validated-new" or str(st or "").startswith("valid-")
```

New:

```python
    return st in ("validated-new", "validated-unchecked") or str(st or "").startswith("valid-")
```

### 2d. `harness.py`, `engine_run`: repeat unfinished checks on a resume

Old:

```python
    rounds = list(ck.get("rounds") or [])
    ledger = [c for r in rounds for x in r.get("sessions") or [] for c in x.get("claims") or []]
```

New:

```python
    if search is not None:
        old = list({id(c): c for c in _ck_claims(ck)}.values())
        if literature_recheck(call, s, statement, old, search, spend):
            keep()
    rounds = list(ck.get("rounds") or [])
    ledger = [c for r in rounds for x in r.get("sessions") or [] for c in x.get("claims") or []]
```

### 2e. `harness.py`, `engine_run`: a check skipped for want of budget is not a passed check

Old:

```python
    validated = [c for c in ledger if (c.get("validation") or {}).get("status") == "validated-new"]
    ans, conf = f.get("answer"), f.get("confidence")
```

New:

```python
    if search is not None:
        for c in ledger:
            if "literature" not in (c.get("validation") or {}):
                literature_demote(c.get("validation") or {}, {"verdict": "unchecked"})
        engine_resolve(ledger)
    validated = [c for c in ledger if (c.get("validation") or {}).get("status") == "validated-new"]
    ans, conf = f.get("answer"), f.get("confidence")
```

### 2f. `harness.py`, the program's `literature_check` (rungs are not in `_ck_claims`)

Old:

```python
        if (search is None or v.get("status") != "validated-new" or "literature" in v
                or not spend.room(s.novelty_budget + 0.3)):
            return
        lit = engine_literature_check(call, search, s, statement, thm)
```

New:

```python
        again = (v.get("own_status") or v.get("status")) == "validated-unchecked"
        if (search is None or not (again or (v.get("status") == "validated-new" and "literature" not in v))
                or not spend.room(s.novelty_budget + 0.3)):
            return
        if again:
            v["status"] = v["own_status"] = "validated-new"
        lit = engine_literature_check(call, search, s, statement, thm)
```

### 2g. `harness.py`: show it (`engine_report`, `_blackboard_engine`)

Old:

```python
    order = {"validated-new": 0, "valid-restatement": 1, "valid-unrated": 2, "valid-routine": 3, "valid-known": 4,
```

New:

```python
    order = {"validated-new": 0, "validated-unchecked": 0.5,
             "valid-restatement": 1, "valid-unrated": 2, "valid-routine": 3, "valid-known": 4,
```

Old:

```python
            elif st == "broken":
                why = (v.get("referee") or {}).get("first_error") or (v.get("adversary") or {}).get("how") or ""
                lines.append(f"- broken claim:
```

New:

```python
            elif st == "validated-unchecked":
                lines.append(f"- refereed informally; whether it is new was NOT checked, a search failed: {c['statement'][:400]}")
            elif st == "broken":
                why = (v.get("referee") or {}).get("first_error") or (v.get("adversary") or {}).get("how") or ""
                lines.append(f"- broken claim:
```

---

## 3. arXiv and zbMATH beside OpenAlex (item 4)

`evidence.look(queries, problem, record=...)` asks every source the problem needs, reads its own page, and reports. Queries for
arXiv, zbMATH, GitHub and Zenodo are cut into pieces of at most three words, because those four join words with AND.

**Time.** arXiv is asked once every 5 seconds and GitHub once every 6.5, one request at a time for the whole machine. A check
of four queries takes about a minute on arXiv and longer with the registries. Answers are kept for 7 days, "nothing found" for
one day.

### 3a. `harness.py`, `_engine_search`

Old:

```python
        import library as L

        def search(query):
            hits = L.search(query, datetime.now(timezone.utc).date() + timedelta(days=1), per_page=8)
            return [{"title": w.get("title"), "year": (w.get("publication_date") or "")[:4], "abstract": L.abstract_of(w)}
                    for w in hits]
        # --engine-web-check on:
```

New:

```python
        # --engine-web-check on:
```

Old:

```python
        return LiteratureSearch(search, self._web_caller() if on else None)
```

New:

```python
        return LiteratureSearch(web=self._web_caller() if on else None, look=self._evidence_look)

    def _evidence_look(self, queries):
        """Every query to arXiv, zbMATH and OpenAlex, and for a computed record or mathematical physics to the open registries
        too (evidence.py). Never on a benchmark or masked run. The log gets counts and causes, never a query or a name."""
        import evidence as E
        works, report = E.look(queries, self.problem,
                               record=getattr(self.args, "engine_objective", "") in ("record", "explicit"))
        self.log.event("engine", "literature_sources", complete=report["complete"], answered=report["line"],
                       sources=report["sources"])
        return works, report
```

### 3b. `harness.py`, `_literature_search`

Old:

```python
        import library as L

        def search(query):
            hits = L.search(query, datetime.now(timezone.utc).date() + timedelta(days=1), per_page=8,
                            extra_filter="primary_topic.field.id:26")
            return [{"title": w.get("title"), "year": (w.get("publication_date") or "")[:4], "abstract": L.abstract_of(w)}
                    for w in hits]
        return search
```

New:

```python
        return LiteratureSearch(look=self._evidence_look)
```

`library.search` stays for the dated library (`library.py build`), which needs OpenAlex's date filter and raises on failure.
When that library is next worked on, `ask("arxiv", ..., cutoff=...)` is the safer search: it drops a paper whose title was
rewritten after the cutoff.

---

## 4. Tests to change and to add

`tests/test_engine.py` and `tests/test_claim_status.py` pass unchanged with hooks 1 to 3. Add to `tests/test_engine.py`, in
class `Literature`:

```python
    def test_a_failed_gate_is_asked_again_and_the_map_is_told(self):
        def call_script(purpose, prompt, n):
            if purpose == "engine-literature-queries":
                return "QUERY: Owings sumset question\nQUERY: monochromatic sumset\n"
            return FRONTIER if purpose == "engine-frontier" else judge(purpose)
        call, ck, asked = FakeCall(call_script, cost=0.05), {}, []

        def broken(q):
            asked.append(q)
            raise OSError("network down")
        s = H.EngineSettings(sessions=0, literature_scan=True)
        H.engine_run(call, FakeSession(lambda l, p: ""), "PROBLEM", LEAN, s, checkpoint=ck, lit_search=broken)
        self.assertNotIn("literature", ck)
        self.assertIn("did not finish", ck["literature_failed"]["verdict"]["why"])
        self.assertIn("THE LITERATURE SEARCH DID NOT FINISH", call.prompts("engine-frontier")[0])
        H.engine_run(call, FakeSession(lambda l, p: ""), "PROBLEM", LEAN, s, checkpoint=ck,
                     lit_search=lambda q: asked.append(q) or [])
        self.assertEqual((len(asked), ck["literature"]["verdict"]["why"]), (4, "no works found"))
        self.assertNotIn("literature_failed", ck)

    def test_an_unchecked_claim_is_not_new_until_a_resume_checks_it(self):
        sess = FakeSession(lambda label, prompt: notebook(("PROVED", "QUANT", "liminf >= 0.54")))
        paper = [{"title": "Richter", "year": "1976", "abstract": "0.352"}]
        state = {"down": True}

        def search(q):
            if state["down"] and "arithmetic" in q:      # one query of three fails, the others find a paper
                raise OSError("network down")
            return paper
        s, ck = H.EngineSettings(sessions=1, rounds=1, total_budget=50), {}
        res = H.engine_run(self._call("new"), sess, "PROBLEM", LEAN, s, search=search, checkpoint=ck)
        self.assertEqual(res["ledger"][0]["validation"]["status"], "validated-unchecked")
        self.assertEqual(res["validated"], [])
        self.assertTrue(H._valid_status("validated-unchecked"))
        state["down"] = False
        res = H.engine_run(self._call("new"), sess, "PROBLEM", LEAN, s, search=search, checkpoint=json.loads(json.dumps(ck)))
        self.assertEqual([c["validation"]["status"] for c in res["validated"]], ["validated-new"])
```

---

## 5. A site that did not answer blocks a paid stage (item 2)

`fetch_forum.py` now keeps the old record when a page cannot be read, and exits 1. `resolution.py` must look at that, and
must tell "no claims" from "not known".

### 5a. `resolution.py`, `site_claims`

Old:

```python
def site_claims(n) -> int:
    """How many proof claims (partial or full) erdosproblems.com's claims page lists, from the cached forum fetch; 0
    when nothing is cached.
```

New:

```python
def site_claims(n) -> int | None:
    """How many proof claims (partial or full) erdosproblems.com's claims page lists, from the cached forum fetch; None
    when that is not known, because the page was never read.
```

Old:

```python
        d = json.loads((ROOT / "atlas-data" / "forum" / f"{int(n)}.json").read_text())
    except (OSError, ValueError):
        return 0
    m = CLAIMS_RE.search(d.get("claims") or "")
    return int(m.group(1)) if m else 0
```

New:

```python
        text = json.loads((ROOT / "atlas-data" / "forum" / f"{int(n)}.json").read_text(encoding="utf-8")).get("claims") or ""
    except (OSError, ValueError):
        return None
    m = CLAIMS_RE.search(text)
    return int(m.group(1)) if m else 0 if re.search(r"No proof claims (?:have been submitted|yet)", text) else None
```

### 5b. `resolution.py`, `refresh_forum`

Old:

```python
def refresh_forum(n: int) -> None:
    """The problem's page, thread and proof claims, fetched fresh: a claim posted after the screen must stop the spend."""
    subprocess.run([sys.executable, str(ROOT / "atlas-data" / "fetch_forum.py"), "--refresh", "--problems", str(n)],
                   cwd=ROOT, capture_output=True, timeout=300)
```

New:

```python
def refresh_forum(n: int) -> bool:
    """The problem's page, thread and proof claims, fetched fresh: a claim posted after the screen must stop the spend.
    False when the site did not answer; the old record is then still there, and says nothing about today."""
    try:
        return subprocess.run([sys.executable, str(ROOT / "atlas-data" / "fetch_forum.py"), "--refresh", "--problems", str(n)],
                              cwd=ROOT, capture_output=True, timeout=300).returncode == 0
    except subprocess.TimeoutExpired:
        return False


def site_silent(n: int, p: dict, action: str) -> bool:
    """The site did not say whether #n is claimed, so nothing is spent on it now: wait 15 minutes and come back to the same
    stage. After two hours of silence it counts as an error, so one broken page cannot hold up the campaign for good."""
    waits = int(p.get("site_waits") or 0) + 1
    p.update({"next": action, "site_waits": waits % 8})
    if waits >= 8:
        p["errors"] = int(p.get("errors") or 0) + 1
    save_problem(n, p)
    log(f"#{n}: {action} held: erdosproblems.com did not answer, so its proof claims are not known")
    time.sleep(900)
    return True
```

### 5c. `resolution.py`, `step`: both paid branches

The first branch refreshes only a problem that is already prepared, because `prep` has just refreshed a new one. It now asks
again in both cases, so that one test covers both. That costs two requests more for a new problem.

Old:

```python
        else:
            refresh_forum(n)                             # a scout of a problem screened days ago
        p.setdefault("lane", QUEUE_LANE.get(int(n), "settle"))
        p.setdefault("kind", LANE_KIND.get(p["lane"], "settle"))
        k = site_claims(n)                               # the forum was just refreshed
```

New:

```python
        p.setdefault("lane", QUEUE_LANE.get(int(n), "settle"))
        p.setdefault("kind", LANE_KIND.get(p["lane"], "settle"))
        k = site_claims(n) if refresh_forum(n) else None
        if k is None:
            return site_silent(n, p, action)
        p.pop("site_waits", None)
```

Old:

```python
        refresh_forum(n)
        k = site_claims(n)
        if k:                                            # a claim posted after the scout, or a scout run before the rule
```

New:

```python
        k = site_claims(n) if refresh_forum(n) else None
        if k is None:
            return site_silent(n, p, action)
        p.pop("site_waits", None)
        if k:                                            # a claim posted after the scout, or a scout run before the rule
```

The other callers (`queue`, `rescreen`, `persist`, `build`) spend nothing themselves, and `None` passes their tests as 0 did.

**Tests:** in `tests/test_resolution.py`, `Base` must stub `("refresh_forum", lambda n: True)` instead of `None`, and the
claims-count test must expect `[3, 1, 0, None]`: problem 12 has no record, which is not the same as no claims.

---

## 6. OEIS answers that expire, carry their real date and read linked b-files (item 5)

The cache in `tmp/oeis-search/` never expired and was printed with today's date. Delete that folder after this change.

### 6a. `harness.py`, `oeis_search`: the whole function

Replace the function's body, and the line `OEIS_CACHE = ...` above it, by this. Old text to find:

```python
OEIS_CACHE = Path(__file__).resolve().parent / "tmp" / "oeis-search"
```

New:

```python
OEIS_LINK_RE = re.compile(r"\bA\d{6}\b")
```

Old:

```python
def oeis_search(value: int, timeout: float = 20.0) -> list[dict] | None:
    """The OEIS entries that list `value` (the public search, cached under tmp/): each with its A-number, name, keywords,
    number of data terms, the value's index a(i) in the data (None when it appears elsewhere in the entry) and whether it
    is the last listed term. None when the lookup failed, so a failure never reads as "not in OEIS"."""
    f = OEIS_CACHE / f"{value}.json"
    if f.is_file():
        try:
            return json.loads(f.read_text())
        except ValueError:
            pass
    try:
        req = urllib.request.Request(f"https://oeis.org/search?q={value}&fmt=json", headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=timeout) as r:
            d = json.loads(r.read().decode() or "null")
    except Exception:                                    # noqa: BLE001 - network: unchecked, never "not found"
        return None
    out = []
    for e in (d if isinstance(d, list) else ((d or {}).get("results") or []))[:6]:
        terms = [t.strip() for t in str(e.get("data") or "").split(",") if t.strip()]
        off = int((str(e.get("offset") or "0").split(",")[0] or "0").strip() or 0)
        i = terms.index(str(value)) if str(value) in terms else None
        out.append({"a": f"A{int(e.get('number') or 0):06d}", "name": str(e.get("name") or "")[:200],
                    "keywords": str(e.get("keyword") or ""), "terms": len(terms), "index": None if i is None else i + off,
                    "last": i is not None and i == len(terms) - 1})
    OEIS_CACHE.mkdir(parents=True, exist_ok=True)
    f.write_text(json.dumps(out))
    return out


def oeis_notes(text: str, limit: int = 8) -> str:
```

New:

```python
def oeis_search(value: int, linked=None):
    """OEIS on `value`, as an `evidence.Answer`. `linked`: the problem's sequences, whose b-files are read too, because
    A061092 holds a value there that no entry shows."""
    import evidence as E
    return E.ask("oeis", E.Query(str(value), linked=linked))


def oeis_notes(text: str, limit: int = 8, linked=None) -> str:
```

Old:

```python
        hits = oeis_search(int(v))
        if hits is None:
            lines.append(f"- {v}: the OEIS lookup failed, so this value is unchecked.")
        elif not hits:
            lines.append(f"- {v}: in no OEIS entry (searched {datetime.now(timezone.utc).date()}).")
        else:
            parts = []
            for h in hits[:3]:
                where = (f"its term a({h['index']}), {'the LAST listed term' if h['last'] else 'not its last term'}"
                         if h["index"] is not None else "mentioned in the entry, not in its data")
                more = "; the entry is marked 'more' (more terms wanted)" if "more" in h["keywords"].split(",") else ""
                parts.append(f"{h['a']} ({h['name'][:120]}): {where}{more}")
            lines.append(f"- {v} is KNOWN to OEIS: " + " | ".join(parts))
```

New:

```python
        a = oeis_search(int(v), linked)
        if a.status in ("failed", "refused"):
            lines.append(f"- {v}: the OEIS lookup failed, so this value is unchecked ({a.error}).")
        elif a.status == "empty":
            read = f"the b-files of {', '.join(linked)} read too" if linked else "no b-file was read"
            lines.append(f"- {v}: in no OEIS entry (searched {a.searched_on}, {read}).")
        else:
            lines.append(f"- {v} is KNOWN to OEIS: " + " | ".join(
                f"{r.id} ({r.title[:120]}): {r.text.split(' Keywords:')[0]}" for r in a.records[:3])
                + f" (searched {a.searched_on})")
```

### 6b. `harness.py`, `computations_text`: the linked sequences come from the problem's own page

`DIGEST.md` in the problem's library holds the page, the thread and the claims, and the page names its sequences.

Old:

```python
    notes = oeis_notes("\n".join(results)) if (oeis and results) else ""
```

New:

```python
    digest = library / "DIGEST.md"
    seqs = OEIS_LINK_RE.findall(digest.read_text(encoding="utf-8", errors="replace")) if digest.is_file() else []
    notes = oeis_notes("\n".join(results), linked=tuple(dict.fromkeys(seqs))[:6]) if (oeis and results) else ""
```

**Tests:** in `tests/test_records.py`, class `Oeis`, the stub returns an `evidence.Answer`, and one expected text changes from
`the LAST listed term; the entry is marked 'more'` to `the LAST listed. 21 terms listed`. The stub becomes:

```python
        import evidence as E

        def fake(value, linked=None):
            self.asked.append(value)
            if value == 1234567:
                return E.manual("oeis", str(value), "failed", error="HTTP 500")
            recs = [E._record("oeis", h["a"], h["name"], "", text=f"{value} is its term a({h['index']}), "
                              f"{'the LAST' if h['last'] else 'not the last'} listed. {h['terms']} terms listed from a(0).")
                    for h in HITS.get(value, [])]
            return E.manual("oeis", str(value), "ok" if recs else "empty", records=recs)
```

---

## 7. The new state names, and what is still missing (item 6 and after)

The problems database now also says `falsifiable (Lean)` and `decidable (Lean)`. Problems with those states drop out of the
record, explicit and fresh lanes. The same line stands in `atlas-data/records/survey.py`.

### 7a. `resolution.py`, `OPENISH`

Old:

```python
OPENISH = ("open", "open (Lean)", "falsifiable", "decidable", "verifiable")
```

New:

```python
OPENISH = ("open", "falsifiable", "decidable", "verifiable")
OPENISH += tuple(f"{s} (Lean)" for s in OPENISH)
```

### 7b. Before a result is reported or a Lean run is paid for

This is step 2 and step 5 of the protocol, and no code does it yet. A small call for `resolution.py`, before `lean-claim`:

```python
import evidence as E
since = date(2026, 6, 1)                                 # the model's knowledge cutoff
works, report = E.look(["<two or three core words>", "<the problem's name>"], problem, since=since,
                       record=kind in ("record", "explicit"))
listed = E.coverage([E.ask("erdos-claims", n), E.manual("list-database", str(n), "ok", text=state)], "listed")
```

Read every title in `works`, not the first ten. The recent windows for #1199 and #32 held 77 and 85 titles.

### 7c. Lookups with no adapter

Mathlib, formal-conjectures, Zulip, the problems database, PDB, UniProt, ChEMBL and PubChem have none. `formal`, `listed` and
`science` stay `unchecked` until the caller hands those answers in with `evidence.manual(source, query, status, ...)`. That is
deliberate: nobody has looked.
