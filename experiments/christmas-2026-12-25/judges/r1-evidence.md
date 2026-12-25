# Round 1 judge: evidence

Lens: where the harness looks for prior results, data, counterexamples and methods, and where it should look.
Written 2026-12-25, about 08:30 UTC. No code was changed.

- Line numbers are at commit `6a7b7e6`, because `harness.py` was being edited while I read it. I re-ran the failure
  tests at `35d310d`, and the same defects are there.
- **[V]** = I ran it or read it in the code or the response. **[I]** = my inference.
- I read no transcript, notebook or residual of a time-split dev or test item.
- `runs/` is not on this machine, so I could not count how often a past lookup failed.

## 1. Main findings

1. **A failed search reads as "no works found". [V]** With every search raising an error, the literature gate returns
   exactly what it returns when every search is empty: `{"settled": false, "why": "no works found"}`. The error is
   dropped, and the result is saved in the checkpoint, so a resume never retries it.
2. **This is happening on this machine now. [V]** I called the harness's own `library.search` 7 times. 6 calls failed
   with HTTP 429 after four attempts each. OpenAlex is the only source behind the gate and the claim check.
3. **A failed forum refresh deletes the known claims. [V]** `fetch_forum.py --refresh` overwrites the cached record with
   empty text when the site does not answer. `site_claims` then returns 0, and the campaign spends on a claimed problem.
4. **An unchecked claim is still counted as new. [V]** If the search fails, the check says `unchecked`, but the claim
   keeps the status `validated-new`, the only status that counts as a new result.
5. **OEIS answers can be stale or wrong. [V]** Cached answers never expire but are printed with today's date. Terms that
   appear only in a b-file are reported as "in no OEIS entry".
6. **No single source covers the recorded failures. [V]** arXiv or zbMATH finds #1199, #32 and #1207's papers. Of the
   sources I tried, only the site's claims page has #769 and only OEIS has #695.
7. **There is no evidence source for logic or science at all. [V]** Several good ones answered a plain GET today.

## 2. Sources used now

### 2.1 General sources

| Source | Where | Query | On failure | On empty | Rate limit |
|---|---|---|---|---|---|
| OpenAlex, literature gate | `harness.py:5426` via `_literature_search` 8129, `library.search` 114 | up to 5 model-written queries, 8 works each, mathematics only | **error swallowed (5440), reads "no works found" (5449)** | same text | 4 tries, sleeps 3, 6, 9 s |
| OpenAlex, claim check | `engine_literature_check` 4368 via `_engine_search` 8112 | up to 4 queries, 6 works used from each | recorded in `search_errors`; verdict `unchecked` if nothing was found, **but `new` if any one query worked** | `unchecked` | same |
| Web search by a model | `LIT_WEB_PROMPT` 4419, `_web_caller` 8143 | at most 6 searches and 6 fetches; significance 2 or more only | `web.verdict = unchecked`, **outer verdict stays `new`** | the model decides | budget $1.50 |
| OpenAlex, dated library | `library.py:184` | 8 queries, 15 works each | raises: the build stops | an empty library | 1 s between queries |
| arXiv and open PDFs | `library.py:129` | version 1 PDF only | falls back to the abstract | same | 3 s after a PDF that yields no text |
| OEIS by value | `harness.py:4906`, notes 4935 | integers of 7 to 40 digits | "lookup failed, unchecked" (correct) | "in no OEIS entry" | none; cache never expires |
| OEIS by id | `atlas-data/records/survey.py:55` | sequences linked from open problems | **sequence silently left out** | left out | 1 s; cache never expires |
| Loogle | `harness.py:651` | Lean names or patterns | **returns `[]`, same as no hits** | `[]` | none |
| Mathlib grep | `harness.py:662` | regex over local source | **returns `[]`** | `[]` | local |
| Model memory | `stage_literature` 8285 | one prompt, no tools | falls back to the problem's own notes | none | none |

### 2.2 Erdős-specific sources

| Source | Where | On failure |
|---|---|---|
| Forum thread and claims page | `atlas-data/fetch_forum.py:26-46` | returns `None`, **stored as empty text over the old record** (line 90) |
| Claim count | `resolution.py:232` | **0** for a missing, unreadable or empty record |
| Refresh before a paid stage | `resolution.py:362` | exit code and output ignored |
| Problem page (scout) | `harness.py:12915` | raises; that problem is skipped |
| Problems database, formal-conjectures head | `resolution.py:331` | logged, retried at the next refresh |
| Records survey, methods library | `survey.py`, `methods/build.py:60` | read the caches only; `resolution.py:353` ignores failures |
| openai/math index | `results_library.py:143` | a static file from 2026-10-07; missing file reads as no families |

`WEB_LITERATURE_ADDENDUM` (1572), `WEB_SYSTEM_PROMPT` (377) and `LIT_WEB_PROMPT` also name erdosproblems.com.
`harness_entries` accepts only problem numbers 1 to 1217 (`results_library.py:66`). So a non-Erdős problem gets OpenAlex,
OEIS by value, Loogle and the web call, and nothing else.

`atlas-data/methods/literature.py` says the campaign writes `LITERATURE.md`. **Nothing calls it. [V]**

### 2.3 The failure tests

I called the real functions with simulated searches. Script output, shortened:

| Case | Result |
|---|---|
| Gate, every search raises | `works: []`, `why: "no works found"` |
| Gate, every search empty | identical |
| Gate, first of two raises | a normal verdict; no trace of the failed query |
| Claim check, every search raises | `unchecked`, errors listed |
| Claim check, one of two raises | `new`, error listed |
| Claim check works, web call fails | `new`, `web.verdict: unchecked` |
| `literature_demote` on an `unchecked` verdict (`35d310d`) | status stays `validated-new` |
| Forum refresh of #769 with the site down | claims go from 2 to 0 |

The docstring at 4368 says a failed search leaves a claim "unchecked, never new". That holds for the check's own verdict
and not for the claim's status. The check is also skipped, with no record, when the budget is short (`spend.room`, e.g.
5069).

### 2.4 Stale or misread data

- **The OEIS cache. [V]** I planted a cache file dated 2025-06-15 holding no hits. The note read "in no OEIS entry
  (searched 2026-12-25)".
- **B-files are never read. [V]** A061092, the sequence the survey links to #695, lists a(30) =
  236095669213173029858482887082853 in its b-file. The harness reports that value as "in no OEIS entry".
- **The survey's OEIS entries are never refetched. [V]** The loop runs `survey.py` without `--refresh`, although CLAUDE.md
  says the survey is refreshed daily.
- **#695's open record has moved. [V]** CLAUDE.md says A082449's next term after 64750853277599 is open.
  - The entry now lists a(21) = 866284735109723 and a(22) = 2957807053316399, added 18 October 2026 under the operator's
    name. The first equals the campaign's P(22).
  - A056637 lists the first value too, credited to someone else on 7 December.
- **The problems database has moved since the last refresh (21 October). [V]**
  - 13 problems went from open to proved, disproved or solved: #14, #81, #96, #97, #108, #131, #143, #196, #212, #293,
    #304, #857, #985.
  - 6 more are now marked independent, not provable or not disprovable.
  - Four open ones carry states missing from the harness's list (`OPENISH`, `survey.py:31`, `resolution.py:303`):
    "falsifiable (Lean)" or "decidable (Lean)". They drop out of the record, explicit and fresh lanes.
- **The forum cache is old. [V]** 588 of 650 records are from 11 September.
- **Windows text encoding. [V]** Under this machine's default encoding, 548 of the 650 forum files fail to decode. The
  error is a `ValueError`, which `site_claims` turns into 0, so 132 claimed problems would read as unclaimed. It cannot
  bite today, because `resolution.py` needs `fcntl` and runs only under WSL or macOS. Reads should still name UTF-8.

## 3. The recorded novelty failures

"Would catch it" is judged from live queries today. I knew the answers when I wrote most of the queries, so these are
upper bounds on recall.

| Problem | What was already known | Why it was missed | What catches it |
|---|---|---|---|
| **#769** | two proof claims on the site, 24 July and 5 August 2026 | the digest dropped the claims page | **only the claims page** (live today: 2 claims). Nothing relevant on arXiv, zbMATH or Crossref |
| **#1199** ($83.34) | arXiv:2607.17333, 19 July 2026 | no stage searched the literature; the site lagged | arXiv, zbMATH, OpenAlex. **The site still shows it open with no claim** |
| **#32** (build held) | arXiv:2610.14127, 9 October 2026 | the gate found it, but the judges who rated the line did not see it | arXiv (rank 3), zbMATH (rank 8). The site shows no claim |
| **#695** | OEIS A082449 and A056637 listed the value | no lookup; the survey linked a different sequence | **only OEIS**, by value |
| **#1207** | Lee, Pohoata and Zhu, arXiv:2607.05374 | reached the engine only through a forum comment | arXiv (rank 5). Not in the zbMATH or Crossref hits I looked at |
| **#655** | a forum note of January 2026; Altman 1963 | not missed outright: the prescreen notes called it a gap in the statement, and it went to Lean anyway | the forum; zbMATH has Altman, with the title masked for licence reasons |
| **#1179** (train hard step) | Erdős and Hall 1976, cited on the problem's page | hard-step runs skip the literature check and get no library | the problem's own page. None of my searches surfaced the 1976 paper |
| **#120** (run stopped, about $5) | openai/math family 084, released the day before | no source sees a release that new | the release's own index: 372 families in our copy, 381 now |
| **#7** | a search floor about 3,300 times stronger on the forum | the forum was not read first | the forum |
| **#691** (check could not finish) | possibly Hall and Tenenbaum 1992 | the web prompt allowed only three domains; its JSON was unread | zbMATH: all five hits were on the topic, 1990 to 1996 |

Sources for the history: REPORT.md 3.2, 3.10, 3.11, 3.13, 3.14; STATEMENT-FINDINGS.md; CLAUDE.md; commit `53a810b`.

### 3.1 How well one query does

For #1199 I ran 11 queries on the three sources that hold the paper. **5 of the 11 found it.**

| Source | Found it | Missed it |
|---|---|---|
| arXiv | `Owings` + `sumset` (rank 2); sumset or B+B, with monochromatic or colouring, since June (rank 1 of 9) | four terms joined by AND; `sumset` alone since June (77 papers, not in the top 10) |
| zbMATH | "sumset monochromatic" (rank 8); "Owings sumset" (rank 1) | two long queries (no hits at all); "Owings" alone |
| OpenAlex | "Owings sumset question monochromatic" (rank 1) | statement words without the name (not in the top 8) |

What follows:
- Query wording matters as much as the source. One query per source is not a check.
- **zbMATH joins words with AND.** All seven queries built by the harness's own `query_for` returned nothing.
- **A window of papers after the model's knowledge cutoff helps, but only with good terms.** It put #1199's paper first of
  9. With one or two broad words it returned 77 papers for #1199 and 85 for #32, with neither paper in the top 10.
- **Crossref found none of the recent papers.** It does not hold arXiv preprints [I, from 15 queries]. Its use is
  journal metadata, such as filling in Altman's masked title by DOI.

### 3.2 A paper can change after it is found

arXiv:2610.14127 is now version 3 (1 November) with a new title, a revised proof and new results. It states that it
answers the O(log X) question of Erdős Problem 32. The harness holds #32's build on version 1 of that paper. The record should name
the version and be checked again before the build is dropped or resumed.

## 4. What I tested live

Plain GET, a generic User-Agent, no keys, small queries, pauses between calls.

### 4.1 Usable now

| Source | Sample | Result | Time | Use |
|---|---|---|---|---|
| **arXiv API** | `export.arxiv.org/api/query` with field terms and a `submittedDate` range | 16 of 16 calls worked | 0.5-10.5 s | **Primary for recent work.** The note in `library.py` that it blocks "this machine" no longer holds here |
| **zbMATH Open** | `api.zbmath.org/v1/document/_search` | 25 of 26 calls answered (one 502), counting "none found" replies | 2.9-13.9 s | **Primary for older work; also indexes arXiv** |
| **OEIS** | by value, by keyword, b-files | all worked | 0.9-1.2 s | **Primary for integers** |
| **Site claims pages** | `/forum/thread/N/proof-claims` | 6 of 6, without a browser User-Agent | 0.3-1.2 s | the only source for #769 |
| **Problems database** | raw GitHub YAML | worked | 1.1 s | status changes; git history gives dates |
| **openai/math index** | raw `CONTENTS.md` | worked | 1.3 s | 381 families |
| **MathOverflow, Math.SE** | StackExchange API | worked; 300 calls a day | 0.5-0.8 s | leads. Two of four queries returned nothing |
| **Lean Zulip, live** | anonymous read of public channels | worked; newest hit 24 December | 1.4 s | formalization claims. The static archive stops at 28 February 2026 |
| **GitHub** | repository search, commit history | worked; 10 searches a minute, 60 other calls an hour | 1.2-1.6 s | formal-conjectures changes. **Code search needs a login** |
| **LMFDB** | `/api/ec_curvedata/?conductor=i11` | worked | 0.8 s | curves, number fields, modular forms |
| **DataCite** | title search | worked, slow | 11 s | datasets, SAT certificates |
| **Zenodo** | record search | worked; 30 a minute | 3.3 s | leads only: several hits were self-published "disproof packages" |
| **OpenCitations** | citation count by DOI | worked | 1.7 s | papers citing the nearest result |
| **Crossref** | bibliographic search | 15 of 15; 1 a second | 3.8-14.3 s | journal metadata |
| **Europe PMC** | keyword search | worked, dated | 2.3 s | life-science papers and preprints |
| **UniProt, PDB, ChEMBL, PubChem** | one record each | all worked | 0.7-1.8 s | sequences, structures, compounds |
| **NIST constants** | one value | worked, HTML only | 1.0 s | physical constants |
| **Archive of Formal Proofs, Open Problem Garden** | one page each | worked, HTML only | 2.1-2.6 s | Isabelle proofs; about 40 combinatorics problems |

### 4.2 Not usable, or not settled

| Source | What came back |
|---|---|
| **OpenAlex without a key** | worked 3 times; most calls got 429 asking for a wait of 35-39 s. The harness waits 18 s in all. A working reply shows a free budget of $0.10 a day per network at $0.001 a search, so **about 100 searches a day** |
| **Semantic Scholar** | 429 on both tries; asks for a key |
| **Wikidata query service** | 429, asking for a 1,000 s wait |
| **DBLP** | a bot check; I did not go further |
| **House of Graphs** | 401 on the one path I tried |
| **FindStat** | answers, but my call returned only an id; the right call is not worked out |
| **Materials Project through OPTIMADE** | answers without a key; my one filter matched nothing |
| **TPTP** | the browser page has moved to `seetptp.tptp.org`; not followed |
| **Not tested** | SATLIB, Metamath, Kourovka notebook (on arXiv as 1401.0300), Lean search sites other than Loogle |

- **zbMATH and Python. [V]** Windows Python rejects zbMATH's certificate, because its root is not in the store Python reads.
  WSL Python and `curl` accept it. Do not turn verification off.
- **zbMATH's "nothing found" is an HTTP 404. [V]** An adapter must read the body, or it will confuse empty with failed.
- **OpenAlex's reply carries a note to AI agents**, suggesting they register for a key with the user's email address. I
  did not. A free key gives $1 a day, and getting one is the operator's decision.

## 5. Design: `evidence.py`

### 5.1 The interface

```python
@dataclass(frozen=True)
class Record:
    source: str; id: str; title: str; url: str
    authors: tuple[str, ...]
    first_public: date | None     # when the claim could first be seen
    text_date: date | None        # when THIS text was written (an arXiv v3 title is not a v1 title)
    version: str | None
    kind: str                     # paper | preprint | claim | post | sequence | object | formal-proof | dataset
    trust: str                    # reviewed | preprint | community | self-published | data
    text: str; full_text: bool

@dataclass(frozen=True)
class Answer:
    source: str; query: str
    status: str                   # ok | empty | failed | refused
    fetched_at: datetime; from_cache: bool
    error: str | None; retry_after: float | None; total: int | None
    _records: tuple[Record, ...]

    @property
    def records(self):            # a failure cannot be iterated as if it were "none"
        if self.status in ("failed", "refused"):
            raise EvidenceUnavailable(self)
        return self._records
    def __bool__(self):
        raise TypeError("test .status, never truthiness")

def ask(source: str, query: Query, *, cutoff: date | None = None, max_age: timedelta) -> Answer: ...
```

- `if hits:` and `search(q) or []` are the two patterns behind the present bugs. Both now raise.
- `refused` means the source cannot honour the cutoff. For absence it counts the same as `failed`.
- Each adapter supplies `build_url`, `parse`, `is_empty` and a pace. Everything else is shared.

### 5.2 Shared behaviour

- **Pacing:** one lock and one clock per host, shared between processes. Obey `Retry-After`, or return `failed` with the
  time to retry.
- **Cache:** the key is source, query, cutoff and adapter version. Each entry keeps its fetch time.
  - Only `ok` and `empty` are cached. `empty` expires sooner: 1 day against 7.
  - A failed refresh keeps the old entry and marks it stale. It never overwrites.
  - Any printed "searched on" date comes from the entry.
- **Control query:** once a session, each source is asked for something it must have, such as a fixed known paper or
  64750853277599 on OEIS. If that misses, every `empty` from the source becomes `failed`. This catches a source that
  answers but no longer searches.
- **Files** are always read and written as UTF-8.

### 5.3 Cutoff for blind benchmarks

| Source | Can it honour a cutoff? |
|---|---|
| arXiv | Yes, with care. **The API returns the latest title and abstract under the first posting date**: 2610.14127 shows 9 October with a title written on 1 November. Accept a record only if `updated` is before the cutoff; otherwise read version 1 or drop it |
| GitHub-hosted databases, mathlib | Yes, by commit date |
| StackExchange | By creation date and last edit date |
| zbMATH, Crossref | By year only: refuse the cutoff year |
| OEIS, claims pages, OpenAlex abstracts | No: `refused` |

`library.py` fetches version 1 texts, but its candidate list and its abstract-only entries use OpenAlex's abstract (lines
225-227 and 244-245). That abstract may be from a later version. **[I: I did not find a leaked example.]**

**The model has changed too.** `timesplit.py` lists a knowledge cutoff only for `claude-opus-5-5` (1 July 2026). Work now runs
on Opus 5.6, so the time-split items need a new recognition probe before any blind result counts. **[V for the table, I for
the consequence.]**

Benchmark runs should keep the lookups off, as they are now, until a test shows that no record carries text dated after
the cutoff.

### 5.4 Novelty protocol

**The search never returns "new".** It returns one of:

| Verdict | Meaning |
|---|---|
| `known` | a named source states the result or a stronger one; version and quoted statement recorded |
| `routine` | it follows in a few lines from a named result |
| `not-found` | every required source answered, and none has it; the coverage is listed |
| `unchecked` | a required source failed or was refused |

A claim keeps `validated-new` only with `not-found`. Otherwise it becomes `validated-unchecked`, which counts for nothing
until the check is repeated.

**Required sources, by kind of claim:**

| Claim | Required |
|---|---|
| any theorem | arXiv, zbMATH, and the problem's own page and bibliography |
| an integer value or record | the above, plus OEIS data and the b-files of the linked sequences |
| a problem from a tracked list | the above, plus that list's claims page and database |
| a formal proof | the above, plus Mathlib, formal-conjectures, Zulip |
| logic, SAT or ATP | arXiv, zbMATH, DataCite; TPTP once an adapter works |
| science | Europe PMC or arXiv, plus the matching database (PDB, UniProt, ChEMBL, PubChem) |

**Steps:**
1. **Queries.** At least four per source, of different kinds: the problem's names; two or three core words; synonyms and
   spellings; authors of the nearest known results. Never more than three words joined by AND.
2. **Recent window.** Repeat the broad queries on arXiv from the model's knowledge cutoff to today, and screen every title
   returned, not the top 10 (77 and 85 titles in the two cases above).
3. **Nearest results.** Take the closest few papers. Read their full text, their references and what cites them.
4. **Judge** with the texts, one source at a time. The judge must quote the matching statement.
5. **Expiry.** `not-found` lasts 7 days. Repeat it before any paid stage, any Lean run, and any report of a new result.
6. **People.** Only a person may call a result new.

**Against the record:** by my live queries, this catches #769 (claims page), #1199 and #32 (arXiv and zbMATH), #695
(OEIS) and #1207 (arXiv). #655, #1179 and #7 are caught by the problem's own page. #120 needs the openai/math index
refreshed daily. This is a replay with hindsight, not a measured recall.

**How to measure it:** take 20 solved problems from the train split or outside the benchmark. Have a model that sees only
the statement write the queries. Count how often the known paper is retrieved, per source and together.

## 6. What to fix, in order

| # | Change | Size |
|---|---|---|
| 1 | Literature gate: record failures, never save a failed gate as done, tell later prompts the search failed | small |
| 2 | `fetch_forum.py`: never overwrite on failure. `site_claims`: return unknown, and block a paid stage on it | small |
| 3 | `unchecked` stops counting as `validated-new` | small |
| 4 | Add arXiv and zbMATH beside OpenAlex; obey `Retry-After` | medium |
| 5 | OEIS: expire the cache, print the real search date, read linked b-files | small |
| 6 | Refresh the problems database and claims before choosing any target; accept the new state names | small |
| 7 | Move all lookups to `evidence.py`; add the science and logic adapters as problems need them | medium |
| 8 | Update CLAUDE.md on #695, and #32's hold to version 3 of the paper | small |

**Tests to pin:** each row of 2.3, the planted OEIS cache file, the A061092 b-file value, a zbMATH 404 read as empty and a
502 read as failed, and saved responses that must return #1199, #32, #695, #769 and #1207.

## 7. Not established

- How often past gates failed silently. The run logs are on another machine; search them for gates with no works.
- Whether OpenAlex's limit is lasting or a busy hour. I saw it over about 15 minutes.
- Whether any result now marked `validated-new` is known. #873 and #691 hold the significance-2 claims and are the first
  to re-check. Their claims pages showed nothing today.
- Real recall of the protocol, for the reason given in 5.4.
