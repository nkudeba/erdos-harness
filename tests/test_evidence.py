"""A failed search must never read as "nothing found" (evidence.py).

Replies are real ones saved on 2026-12-25 and trimmed (tests/fixtures/evidence/INDEX.json says from where and how). Nothing
here touches the network: `_send` is replaced everywhere except in `Transport`, which talks to a server on this machine."""
import contextlib
import gzip
import http.server
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import evidence as E

FIX = Path(__file__).resolve().parent / "fixtures" / "evidence"
INDEX = json.loads((FIX / "INDEX.json").read_text(encoding="utf-8"))
REAL_SEND = E._send
NOW = datetime(2026, 12, 25, 12, 0, tzinfo=timezone.utc)


def saved(name, **headers) -> E.Reply:
    return E.Reply(INDEX[name]["status"], headers, (FIX / name).read_text(encoding="utf-8"))


def status(code, body="", **headers) -> E.Reply:
    return E.Reply(code, {k.replace("_", "-"): v for k, v in headers.items()}, body)


CONTROL = {"export.arxiv.org": ("entropy", "arxiv-1199.xml", "2607.17333", "math/0211159"),
           "api.zbmath.org": ("entropy", "zbmath-1199.json", "Monochromatic sumsets", "The entropy formula for the Ricci flow"),
           "zenodo.org": ("sagemath", "zenodo-control.json", "", "")}


class Base(unittest.TestCase):
    """A state folder of its own, no sleeping, a fixed clock for `fetched_at`, and a scripted transport."""
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir, self.slept, self.urls, self.now = Path(tmp.name), [], [], NOW
        for name, val in (("STATE", self.dir), ("_now", lambda: self.now), ("_send", self.send)):
            p = patch.object(E, name, val)
            p.start()
            self.addCleanup(p.stop)
        p = patch.object(E.time, "sleep", self.slept.append)
        p.start()
        self.addCleanup(p.stop)
        self.reply = status(500)

    def send(self, url, accept):
        """Control queries find their paper; everything else gets `self.reply` (a Reply, an exception, or a function)."""
        self.urls.append(url)
        for host, (word, name, old, new) in CONTROL.items():
            if host in url and word in url and getattr(self, "control_works", True):
                r = saved(name)
                return E.Reply(200, {}, r.body.replace(old, new))
        repo = re.search(r"search/issues\?q=repo%3A([\w.-]+)%2F([\w.-]+)&", url)
        if repo:                       # is this registry still there?
            name = "/".join(repo.groups())
            if name in getattr(self, "gone", ()):
                return saved("github-missing.422.json")
            return E.Reply(200, {}, saved("github-control.json").body.replace("elder-plinius/V3R1T4S", name))
        if "search/repositories?q=repo%3A" in url and getattr(self, "control_works", True):
            return saved("github-repos-control.json")
        if "oeis.org/search" in url and "64750853277599" in url and getattr(self, "control_works", True):
            return saved("oeis-695.json")
        if "/thread/769/" in url and not callable(self.reply):
            return saved("claims-769.html")
        r = self.reply(url) if callable(self.reply) else self.reply
        if isinstance(r, Exception):
            raise r
        return r

    def ask(self, source, query, reply=None, **kw):
        if reply is not None:
            self.reply = saved(reply) if isinstance(reply, str) else reply
        return E.ask(source, query, **kw)

    def cache_files(self):
        return sorted((self.dir / "cache").rglob("*.json"))


class Contract(Base):
    """The two patterns behind the old bugs, `if hits:` and `search(q) or []`, raise."""
    def test_a_failure_cannot_be_read_as_no_records(self):
        a = self.ask("arxiv", "Owings sumset", status(500))
        self.assertEqual(a.status, "failed")
        with self.assertRaises(E.EvidenceUnavailable) as e:
            a.records
        self.assertIn("HTTP 500", str(e.exception))
        self.assertIs(e.exception.answer, a)

    def test_truthiness_raises_whatever_the_status(self):
        for a in (self.ask("arxiv", "x1", status(500)), self.ask("arxiv", "x2", "arxiv-none.xml"),
                  self.ask("arxiv", "x3", "arxiv-1199.xml")):
            with self.assertRaises(TypeError):
                bool(a)
            with self.assertRaises(TypeError):
                a or []
        with self.assertRaises(TypeError):
            bool(E.coverage([], "theorem"))

    def test_only_an_empty_answer_has_no_records(self):
        a = self.ask("arxiv", "sets of multiples", "arxiv-none.xml")
        self.assertEqual((a.status, a.records), ("empty", ()))

    def test_impossible_answers_cannot_be_built(self):
        r = E._record("arxiv", "1", "t", "")
        for st, recs, err in (("ok", (), None), ("empty", (r,), None), ("failed", (), None), ("refused", (), ""),
                              ("fine", (), None)):
            with self.assertRaises(ValueError):
                E.Answer("arxiv", "q", st, NOW, error=err, _records=recs)

    def test_misuse_raises_and_asks_nothing(self):
        for source, q in (("gopher", "x"), ("arxiv", "  "), ("arxiv", "of the"), ("erdos-claims", "sumsets"), ("oeis", "bfile:nope")):
            with self.assertRaises(ValueError):
                E.ask(source, q)
        self.assertEqual(self.urls, [])

    def test_no_names_in_a_line_or_a_repr(self):
        a = self.ask("arxiv", "Owings sumset", "arxiv-1199.xml")
        who = a.records[0].authors[0]
        self.assertTrue(who)
        self.assertNotIn(who, a.line() + repr(a) + repr(a.records[0]) + json.dumps(E.tally([a])))


class FailureIsNotEmpty(Base):
    """The rows of r1-evidence.md 2.3 that a search layer decides."""
    def sweep(self, *replies):
        """Two queries to arXiv; every other required source answers."""
        n = iter(replies)
        def reply(url):
            return next(n) if "arxiv" in url else saved("zbmath-none.404.json")
        self.reply = reply
        with patch.object(E, "TRIES", 1):
            return E.sweep(["Owings sumset", "monochromatic B+B"], ("arxiv",)) + [
                E.ask("zbmath", "Owings sumset"), E.manual("problem-page", "1199", "ok", text="OPEN. A conjecture of Owings."),
                *(E.manual(n, "Owings sumset", "empty") for n in E.OPEN_CLAIMS)]

    def test_every_search_failing_differs_from_every_search_empty(self):
        failed, empty = self.sweep(status(500), status(500)), self.sweep(saved("arxiv-none.xml"), saved("arxiv-none.xml"))
        self.assertEqual((E.works(failed), E.works(empty)), ([], []))        # alike here, which is why nobody may stop here
        self.assertEqual(E.coverage(failed, "theorem").verdict, "unchecked")
        self.assertEqual(E.coverage(empty, "theorem").verdict, "not-found")
        self.assertEqual(E.tally(failed)["arxiv"]["errors"], ["HTTP 500"])

    def test_one_of_two_failing_is_unchecked_either_way_round(self):
        for replies in ((status(500), saved("arxiv-none.xml")), (saved("arxiv-1199.xml"), status(500))):
            for f in self.cache_files():
                f.unlink()
            c = E.coverage(self.sweep(*replies), "theorem")
            self.assertEqual((c.verdict, c.missing), ("unchecked", ("arxiv",)))
            self.assertIn("HTTP 500", c.line())

    def test_a_failed_web_check_leaves_the_claim_unchecked_when_it_is_required(self):
        done = self.sweep(saved("arxiv-none.xml"), saved("arxiv-none.xml"))
        web = E.manual("web", "the claim", "failed", error="the call returned no text")
        self.assertEqual(E.coverage(done + [web], "theorem", also=("web",)).missing, ("web",))
        self.assertEqual(E.coverage(done, "theorem", also=("web",)).why, {"web": "never asked"})

    def test_a_reply_nothing_can_be_read_from_is_a_failure(self):
        for source, q, reply in (("arxiv", "x", status(200, "<html>Down for maintenance</html>")), ("arxiv", "y", status(200, "")),
                                 ("zbmath", "c", status(200, "{}")), ("openalex", "d", status(200, '{"error": "x"}')),
                                 ("oeis", "12345678", status(200, "<html>")), ("oeis", "12345678", status(200, "[]")),
                                 ("crossref", "e", status(200, '{"message": {"total-results": 4, "items": []}}')),
                                 ("mathoverflow", "f", status(200, '{"error_name": "x"}')),
                                 ("erdos-claims", "32", status(200, "<p>#32 Log in</p>")),
                                 ("github-issues", "g", status(200, '{"message": "x"}')), ("zenodo", "h", status(200, '{"hits": {}}')),
                                 ("erdos-claims", "32", status(200, "No proof claims have been submitted yet"))):
            self.assertEqual(self.ask(source, q, reply).status, "failed", (source, reply))

    def test_arxiv_empty_page_with_a_positive_total_is_a_failure(self):
        body = saved("arxiv-none.xml").body.replace("totalResults>0<", "totalResults>12<")
        self.assertEqual(self.ask("arxiv", "x", status(200, body)).status, "failed")

    def test_a_rejected_arxiv_query_is_a_failure(self):
        body = saved("arxiv-rejected.400.xml").body
        self.assertEqual(self.ask("arxiv", "abs:(x AND", "arxiv-rejected.400.xml").status, "failed")
        self.assertIn("rejected", self.ask("arxiv", "abs:(x AND", status(200, body)).error)      # as it answered before


class ZbMath(Base):
    def test_404_that_says_so_is_empty(self):
        self.assertEqual(self.ask("zbmath", "sets multiples", "zbmath-none.404.json").status, "empty")

    def test_404_that_does_not_is_a_failure(self):
        self.assertEqual(self.ask("zbmath", "sets multiples", status(404, "<h1>Not Found</h1>")).status, "failed")

    def test_502_is_a_failure(self):
        a = self.ask("zbmath", "sets multiples", "zbmath-down.502.html")
        self.assertEqual((a.status, a.error, len(self.urls)), ("failed", "HTTP 502", E.TRIES))
        self.assertEqual(self.cache_files(), [])

    def test_a_withheld_title_keeps_its_doi(self):
        r = self.ask("zbmath", "convex polygon distances", "zbmath-masked.json").records[0]
        self.assertIn("10.2307/2312883", r.title)
        self.assertEqual((r.year, r.text), ("1963", ""))


class KnownPapers(Base):
    """Saved replies that must return what the campaign missed."""
    def ids(self, source, query, reply):
        return {r.id: r for r in self.ask(source, query, reply).records}

    def test_1199(self):
        r = self.ids("arxiv", "Owings sumset", "arxiv-1199.xml")["2607.17333"]
        self.assertEqual((r.version, r.first_public, r.text_date), ("v3", date(2026, 7, 19), date(2026, 7, 29)))
        self.assertIn("affirmative answer to Owings", r.title)
        self.assertIn("arXiv:2607.17333", self.ids("zbmath", "sumset monochromatic", "zbmath-1199.json"))
        a = self.ask("openalex", "Owings sumset question", "openalex-1199.json")
        self.assertIn("affirmative answer to Owings", a.records[0].title)

    def test_32(self):
        r = self.ids("arxiv", 'all:"additive complement" AND all:primes', "arxiv-32.xml")["2610.14127"]
        self.assertEqual((r.version, r.first_public, r.text_date), ("v3", date(2026, 10, 9), date(2026, 11, 1)))
        self.assertIn("arXiv:2610.14127", self.ids("zbmath", "additive complements primes", "zbmath-32.json"))

    def test_695(self):
        got = self.ids("oeis", "64750853277599", "oeis-695.json")
        self.assertEqual(set(got), {"A056637", "A082449"})
        self.assertIn("is its term a(20), not the last listed. 23 terms", got["A082449"].text)
        self.assertIn("wants more terms", got["A082449"].text)
        last = self.ids("oeis", "2957807053316399", "oeis-695.json")
        self.assertIn("a(22), the LAST listed", last["A082449"].text)
        self.assertIn("not among its terms", last["A056637"].text)

    def test_695_value_only_in_a_b_file(self):
        v = "236095669213173029858482887082853"
        def reply(url):
            return saved("oeis-b061092.txt") if url.endswith("/A061092/b061092.txt") else saved("oeis-none.json")
        a = self.ask("oeis", E.Query(v, linked=("A061092",)), reply)
        self.assertEqual((a.status, a.records[0].id), ("ok", "A061092"))
        self.assertIn(f"{v} is its term a(30)", a.records[0].text)
        self.assertEqual(self.ask("oeis", E.Query("99999999999999", linked=("A061092",)), reply).status, "empty")

    def test_769(self):
        a = self.ask("erdos-claims", "769", "claims-769.html")
        self.assertEqual((a.total, [r.id for r in a.records]), (2, ["769/194", "769/132"]))
        self.assertEqual([r.dated for r in a.records], ["2026-08-05", "2026-07-24"])
        self.assertIn("lower bound", a.records[0].text)
        self.assertEqual(self.ask("erdos-claims", "1199", "claims-1199.html").status, "empty")

    def test_769_claims_survive_a_new_layout(self):
        a = self.ask("erdos-claims", "#769", lambda u: status(200, saved("claims-769.html").body.replace("<article", "<section")))
        self.assertEqual((a.status, a.total, len(a.records)), ("ok", 2, 1))

    def test_another_problems_page_is_a_failure(self):
        for n in ("76", "1198"):
            self.assertEqual(self.ask("erdos-claims", n, lambda u: saved("claims-1199.html")).status, "failed")

    def test_1207(self):
        self.assertIn("2607.05374", self.ids("arxiv", "abs:isosceles AND abs:points AND abs:subset", "arxiv-1207.xml"))


class OtherAdapters(Base):
    def test_europepmc_and_datacite_and_crossref_and_mathoverflow(self):
        for source, name, kinds in (("europepmc", "europepmc.json", {"paper", "preprint"}), ("datacite", "datacite.json", None),
                                    ("crossref", "crossref.json", {"paper"}), ("mathoverflow", "mathoverflow.json", {"post"})):
            a = self.ask(source, "some words", name)
            self.assertEqual(a.status, "ok", a)
            for r in a.records:
                self.assertTrue(r.title and r.url.startswith("https://") and r.year.isdigit(), r)
            if kinds:
                self.assertEqual({r.kind for r in a.records}, kinds)

    def test_a_poster_is_credited_by_the_link_alone(self):
        self.assertEqual({r.authors for r in self.ask("mathoverflow", "primes", "mathoverflow.json").records}, {()})

    def test_e_mail_addresses_never_reach_a_record_or_the_disk(self):
        for mail in ("jane.doe@uni.example.edu", "jdoe(AT)uni.example", "jane (at) uni (dot) example"):
            body = saved("arxiv-1199.xml").body.replace("Motivated by", f"Write to {mail}. Motivated by")
            body = body.replace("<name>Io", f"<name>{mail} Io")
            a = self.ask("arxiv", f"q{len(mail)}", status(200, body))
            kept = " ".join(r.text + " ".join(r.authors) for r in a.records)
            kept += "".join(f.read_text(encoding="utf-8") for f in self.cache_files())
            self.assertNotIn("uni", kept.replace("unique", "").replace("union", ""))
            self.assertIn("[e-mail removed]", kept)

    def test_requests_say_nothing_about_who_asks(self):
        self.reply = status(500)
        for name, s in E.SOURCES.items():
            q = E.Query("769" if name.startswith("erdos") else "12345678" if name == "oeis" else "someone/sumsets"
                        if name == "github-readme" else "Erdős sumsets",
                        since=date(2026, 6, 1))
            url = s.build_url(q, None)
            self.assertTrue(url.startswith(f"https://{s.host}/"), url)
            url.encode("ascii")                                   # everything is percent-encoded
            self.assertNotRegex(url + E.UA, r"(?i)mailto|@|api_key|harness|token")

    def test_arxiv_query_forms(self):
        ax = E.SOURCES["arxiv"]
        self.assertEqual(ax.expression("the sum-free sets"), 'all:"sum-free" AND all:sets')
        self.assertEqual(ax.expression('"additive complement" primes'), 'all:"additive complement" AND all:primes')
        self.assertEqual(ax.expression("abs:primes OR ti:sieve"), "abs:primes OR ti:sieve")
        self.assertIn("submittedDate%3A%5B202606010000%20TO%20202612252359%5D",
                      ax.build_url(E.Query("primes", since=date(2026, 6, 1)), None))
        self.assertEqual(ax.joined(E.Query("one two three four five")), 5)


class Control(Base):
    """A source that answers but no longer searches looks exactly like an empty one."""
    def test_empty_is_believed_once_the_control_is_found(self):
        a = self.ask("zbmath", "sets multiples", "zbmath-none.404.json")
        self.assertEqual((a.status, len(self.urls)), ("empty", 2))
        self.ask("zbmath", "other words", "zbmath-none.404.json")
        self.assertEqual(len(self.urls), 3)                       # one control for the session

    def test_empty_is_a_failure_when_the_control_is_missed(self):
        self.control_works = False
        a = self.ask("zbmath", "sets multiples", "zbmath-none.404.json")
        self.assertEqual(a.status, "failed")
        self.assertIn("its search is not working", a.error)
        self.assertEqual(self.cache_files(), [])

    def test_empty_is_a_failure_when_the_control_cannot_be_asked(self):
        self.control_works = False
        a = self.ask("arxiv", "sets multiples", lambda u: status(503) if "entropy" in u else saved("arxiv-none.xml"))
        self.assertEqual(a.status, "failed")
        self.assertIn("control query failed: HTTP 503", a.error)

    def test_a_hit_needs_no_control(self):
        self.ask("arxiv", "Owings sumset", "arxiv-1199.xml")
        self.assertEqual(len(self.urls), 1)


class Cache(Base):
    def test_a_cached_answer_prints_the_day_it_was_fetched(self):
        self.ask("arxiv", "Owings sumset", "arxiv-1199.xml")
        self.now += timedelta(days=6)
        a = self.ask("arxiv", "Owings   sumset", status(500))
        self.assertEqual((a.status, a.from_cache, a.stale, a.searched_on, len(self.urls)), ("ok", True, False, "2026-12-25", 1))
        self.assertIn("2026-12-25 (cached)", a.line())
        self.assertEqual(a.records[0].text_date, date(2026, 8, 8))

    def test_empty_expires_after_a_day_and_a_hit_after_a_week(self):
        self.ask("arxiv", "Owings sumset", "arxiv-1199.xml")
        self.ask("arxiv", "sets multiples", "arxiv-none.xml")
        self.now += timedelta(hours=25)
        self.reply = saved("arxiv-1199.xml")
        self.assertTrue(E.ask("arxiv", "Owings sumset").from_cache)
        self.assertEqual(E.ask("arxiv", "sets multiples").status, "ok")
        self.now += timedelta(days=7)
        self.assertFalse(E.ask("arxiv", "Owings sumset").from_cache)

    def test_a_failed_refresh_keeps_the_old_entry_and_says_it_is_stale(self):
        self.ask("erdos-claims", "769", lambda u: saved("claims-769.html"))
        before = self.cache_files()[0].read_bytes()
        self.now += timedelta(days=8)
        a = self.ask("erdos-claims", "769", lambda u: status(500))
        self.assertEqual((a.status, a.stale, a.searched_on, len(a.records)), ("ok", True, "2026-12-25", 2))
        self.assertIn("STALE", a.line())
        self.assertIn("HTTP 500", a.error)
        self.assertEqual(self.cache_files()[0].read_bytes(), before)
        c = E.coverage([a, E.manual("list-database", "769", "ok", text="open")], "listed")
        self.assertIn("erdos-claims or list-claims", c.missing)

    def test_an_expired_empty_answer_is_not_an_answer(self):
        """The planted OEIS file of June 2025: it said "in no OEIS entry (searched <today>)"."""
        self.now = datetime(2025, 6, 15, tzinfo=timezone.utc)
        self.assertEqual(self.ask("oeis", E.Query("64750853277600", linked=()), "oeis-none.json").status, "empty")
        self.now = NOW
        a = self.ask("oeis", E.Query("64750853277600", linked=()), status(500))
        self.assertEqual((a.status, a.stale), ("failed", True))
        self.assertIn("2025-06-15", a.notes[-1])
        with self.assertRaises(E.EvidenceUnavailable):
            a.records

    def test_a_damaged_file_is_no_entry(self):
        self.ask("arxiv", "Owings sumset", "arxiv-1199.xml")
        f = self.cache_files()[0]
        good = json.loads(f.read_text(encoding="utf-8"))
        bad = [b"", b"{", f.read_bytes()[:400], b"[]", b"\xff\xfe\x00", json.dumps({**good, "records": []}).encode(),
               json.dumps({**good, "records": [{"id": 1}]}).encode(), json.dumps({**good, "status": "failed"}).encode(),
               json.dumps({**good, "fetched_at": "2031-01-01T00:00:00+00:00"}).encode(),
               json.dumps({**good, "fetched_at": None}).encode(),
               json.dumps({**good, "key": {**good["key"], "version": 0}}).encode()]
        for data in bad:
            f.write_bytes(data)
            self.assertEqual(self.ask("arxiv", "Owings sumset", status(500)).status, "failed", data[:40])
            self.assertEqual(f.read_bytes(), data)                # a failure writes nothing
            a = self.ask("arxiv", "Owings sumset", "arxiv-1199.xml")
            self.assertEqual((a.status, a.from_cache), ("ok", False), data[:40])

    def test_queries_cutoffs_and_limits_do_not_share_an_entry(self):
        for q, cut in ((E.Query("sumset"), None), (E.Query("sumset"), date(2027, 1, 1)), (E.Query("sumset", limit=3), None),
                       (E.Query("sumset", since=date(2026, 1, 1)), None)):
            self.ask("arxiv", q, "arxiv-1199.xml", cutoff=cut)
        self.assertEqual(len(self.cache_files()), 4)

    def test_every_file_is_utf8_whatever_the_machine_says(self):
        """Run without UTF-8 mode, with an error for any file opened in the machine's own encoding."""
        script = self.dir / "run.py"
        script.write_text(f"import sys; sys.path[:0] = [{str(ROOT)!r}]\nimport evidence as E\nfrom pathlib import Path\n"
                          f"E.STATE = Path({str(self.dir)!r})\n"
                          f"body = Path({str(FIX / 'arxiv-1199.xml')!r}).read_text(encoding='utf-8')\n"
                          "E._send = lambda u, a: E.Reply(200, {}, body)\n"
                          "a = E.ask('arxiv', 'Erd\\u0151s'); b = E.ask('arxiv', 'Erd\\u0151s')\n"
                          "assert b.from_cache and a.records == b.records and '\\u03a6' in b.records[0].text\n", encoding="utf-8")
        env = {**os.environ, "PYTHONUTF8": "0", "PYTHONDONTWRITEBYTECODE": "1"}
        r = subprocess.run([sys.executable, "-X", "warn_default_encoding", "-W", "error::EncodingWarning", str(script)],
                           capture_output=True, env=env, timeout=60)
        self.assertEqual((r.returncode, r.stderr.decode(errors="replace")), (0, ""))


class Pacing(Base):
    def host(self, source):
        return json.loads((self.dir / "hosts" / f"{E.SOURCES[source].host}.json").read_text(encoding="utf-8"))

    def test_a_refusal_ends_the_attempt_and_the_next_one_waits_for_the_stated_time(self):
        a = self.ask("arxiv", "Owings sumset", status(429, retry_after="35"))
        self.assertEqual((a.status, a.retry_after, len(self.urls)), ("failed", 35, 1))
        self.assertEqual(self.ask("arxiv", "Owings sumset", "arxiv-1199.xml").status, "ok")
        self.assertAlmostEqual(max(self.slept), 35, delta=1)

    def test_a_long_pause_is_a_failure_that_says_when(self):
        a = self.ask("arxiv", "Owings sumset", status(429, retry_after="1000"))
        self.assertEqual((a.status, len(self.urls)), ("failed", 1))
        self.assertAlmostEqual(a.retry_after, 1000, delta=2)
        b = self.ask("arxiv", "another query", "arxiv-1199.xml")
        self.assertEqual((b.status, len(self.urls)), ("failed", 1))       # the host was left alone
        self.assertIn("asked for a pause (HTTP 429)", b.error)

    def test_retry_after_as_a_date(self):
        when = E.email.utils.formatdate(time.time() + 500, usegmt=True)
        self.assertAlmostEqual(self.ask("arxiv", "x", status(503, retry_after=when)).retry_after, 500, delta=3)

    def test_refused_with_no_time_given_waits_longer_each_time(self):
        """What arXiv really did: 429, an empty body, no Retry-After."""
        got = [self.ask("arxiv", "x", "arxiv-busy.429.txt").retry_after for _ in range(2)]
        self.assertEqual((got, len(self.urls), self.host("arxiv")["strikes"]), ([60, 120], 2, 2))
        self.assertAlmostEqual(max(self.slept), 60, delta=1)

    def test_openalex_and_stackexchange_say_it_in_the_body(self):
        self.assertEqual(self.ask("openalex", "x", "openalex-busy.429.json").retry_after, 35)
        body = json.dumps({"error_id": 502, "error_name": "throttle_violation", "error_message": "too many requests from this IP, "
                           "more requests available in 777 seconds"})
        self.assertAlmostEqual(self.ask("mathoverflow", "x", status(400, body)).retry_after, 777, delta=1)

    def test_a_backoff_sent_with_a_good_answer_is_obeyed(self):
        d = {**json.loads(saved("mathoverflow.json").body), "backoff": 300}
        self.assertEqual(self.ask("mathoverflow", "x", status(200, json.dumps(d))).status, "ok")
        self.assertEqual((self.ask("mathoverflow", "y").status, len(self.urls)), ("failed", 1))

    def test_the_daily_budget(self):
        with patch.object(E.SOURCES["openalex"], "daily", 2, create=True):
            got = [self.ask("openalex", q, "openalex-1199.json") for q in ("a", "b", "c")]
        self.assertEqual([a.status for a in got], ["ok", "ok", "failed"])
        self.assertIn("budget of 2", got[2].error)
        self.assertEqual(got[2].retry_after, 12 * 3600)
        self.now += timedelta(days=1)
        self.assertEqual(self.ask("openalex", "c", "openalex-1199.json").status, "ok")

    def test_a_damaged_or_future_clock_costs_at_most_one_pause(self):
        for k, text in enumerate(("{", '{"last": "x"}', '{"last": 9e12, "blocked_until": null}', '{"last": NaN}')):
            (self.dir / "hosts").mkdir(exist_ok=True)
            (self.dir / "hosts" / "export.arxiv.org.json").write_text(text, encoding="utf-8")
            self.slept.clear()
            self.assertEqual(self.ask("arxiv", f"q{k}", "arxiv-1199.xml").status, "ok")
            self.assertLessEqual(max(self.slept), E.SOURCES["arxiv"].pace)

    def test_a_dead_connection_is_tried_twice_and_reported(self):
        a = self.ask("arxiv", "x", E.Unanswered("no connection (gaierror)", transient=True))
        self.assertEqual((a.status, a.error, len(self.urls)), ("failed", "no connection (gaierror)", 2))


class Refusal(Base):
    """A refusal ends the attempt for that host until its stated time. No second request, no other way in."""
    BOT = ("<!DOCTYPE html><html><head><title>Just a moment...</title></head><body></body></html>",
           "<html><body>We have detected unusual traffic from your network.</body></html>",
           "<html><body><h1>Making sure you're not a bot!</h1></body></html>")

    def test_every_adapter_stops_at_the_first_refusal(self):
        replies = [status(403, "<h1>Forbidden</h1>"), status(403, retry_after="900"), status(429), status(429, retry_after="900"),
                   *(status(c, b) for c in (200, 503) for b in self.BOT)]
        self.control_works = False
        for name in E.SOURCES:
            for reply in replies:
                for f in (self.dir / "hosts").glob("*.json"):
                    f.unlink()
                self.urls.clear()
                q = ("76" if name.startswith("erdos") else "12345678" if name == "oeis" else "someone/sumsets"
                     if name == "github-readme" else "sumsets")
                a = self.ask(name, q, lambda u: reply)
                self.assertEqual((a.status, len(self.urls)), ("failed", 1), (name, reply))
                self.assertAlmostEqual(a.retry_after, 900 if reply.headers else 60, delta=1)
                self.assertGreater(self.host(name)["blocked_until"], time.time() + 50)
        self.assertEqual(self.cache_files(), [])

    def host(self, source):
        return json.loads((self.dir / "hosts" / f"{E.SOURCES[source].host}.json").read_text(encoding="utf-8"))

    def test_a_closed_host_is_closed_for_every_source_on_it(self):
        self.ask("erdos-page", "76", status(403, retry_after="900"))
        self.assertIn("asked for a pause (HTTP 403)", self.ask("erdos-claims", "76").error)
        self.assertEqual(len(self.urls), 1)

    def test_a_paper_about_bots_is_not_a_bot_check(self):
        body = saved("arxiv-1199.xml").body.replace("Motivated by", "CAPTCHAs, unusual traffic and Too Many Requests. Motivated by")
        self.assertEqual(self.ask("arxiv", "captchas", status(200, body)).status, "ok")

    def test_a_refusal_never_reaches_the_second_transport(self):
        """curl is there for a certificate Python cannot check, never to get past a refusal, and it gives the same User-Agent."""
        def refuse(req, timeout):
            seen.append(req.get_header("User-agent"))
            raise E.urllib.error.HTTPError(req.full_url, 403, "Forbidden", {}, io.BytesIO(b"no"))
        seen = []
        with patch.object(E, "_send", REAL_SEND), patch.object(E._opener, "open", refuse), patch.object(E.subprocess, "run") as curl:
            for source in ("arxiv", "github-issues", "zenodo"):
                self.assertEqual(E.ask(source, "sumsets").status, "failed")
        curl.assert_not_called()
        self.assertEqual(seen, [E.UA] * 3)


class OpenClaims(Base):
    """GitHub registries and Zenodo: where the decisive work on the Thomson energy was, and nowhere else."""
    def test_the_registries_hold_issues_4425_and_6864(self):
        a = self.ask("github-issues", "Thomson energy remainder", "github-thomson.json")
        got = {r.id: r for r in a.records}
        one, two = (got[f"OpenRSI-Foundation/physics-commons#{n}"] for n in (4425, 6864))
        self.assertIn("two-sided Thomson energy remainder", one.title)
        self.assertIn("O(N^{11/10}", one.text)
        self.assertIn("Labels: type:solution, no-checker, accepted", one.text)
        self.assertEqual((one.first_public, one.text_date, one.trust), (date(2026, 12, 20), date(2026, 12, 22), "self-published"))
        self.assertIn("every Thomson minimizer", two.title)
        self.assertEqual({r.authors for r in a.records}, {()})
        for r in E.REGISTRIES:
            self.assertIn("repo%3A" + r.replace("/", "%2F"), self.urls[0])

    def test_a_registry_that_vanished_is_not_an_absence(self):
        """GitHub answers for the registries it can search and says nothing about the one it cannot."""
        self.gone = ("lefttosolve2/open-math-agents",)
        for reply in ("github-none.json", "github-thomson.json"):
            a = self.ask("github-issues", reply, reply)
            self.assertEqual(a.status, "failed")
            self.assertIn("HTTP 422 (open-math-agents)", a.error)
            self.assertNotIn("lefttosolve2", a.line())            # an owner may be a person, and errors are logged
        self.gone = ()
        self.assertEqual(self.ask("github-issues", "zzqqxv", "github-none.json").status, "empty")

    def test_a_repository_is_found_by_topic(self):
        """Claimed on 2026-12-13 with no paper and no issue; a search by paper number missed it on 2026-12-25."""
        a = self.ask("github-repos", "binary trace entropy", "github-repos.json")
        r = a.records[0]
        self.assertTrue(r.url.endswith("/binary-trace-entropy"))
        self.assertIn("Change of Maximizer at Length 63", r.title)
        self.assertEqual((r.first_public, r.text_date, r.trust, r.authors), (date(2026, 12, 13), date(2026, 12, 13), "self-published", ()))
        self.assertNotIn(r.url.split("/")[3], r.title + r.text)       # the owner may be a person
        self.assertIn("search/repositories?q=binary%20trace%20entropy&", self.urls[0])
        self.assertNotIn("readme", self.urls[0])

    def test_no_repository_counts_only_while_the_search_works(self):
        self.control_works = False
        self.assertEqual(self.ask("github-repos", "zzqqxvkk", "github-repos-none.json").status, "failed")
        self.setUp()
        self.control_works = True
        self.assertEqual(self.ask("github-repos", "zzqqxvkk", "github-repos-none.json").status, "empty")
        body = saved("github-repos.json").body.replace('"incomplete_results": false', '"incomplete_results": true')
        self.assertEqual(self.ask("github-repos", "x", status(200, body)).status, "failed")
        self.assertEqual(self.ask("github-repos", "y", status(200, '{"message": "x"}')).status, "failed")

    def test_the_repository_search_honours_a_cutoff(self):
        a = self.ask("github-repos", "binary trace entropy", "github-repos.json", cutoff=date(2026, 12, 10))
        self.assertIn("created%3A2008-01-01..2026-12-09", self.urls[0])
        self.assertTrue(a.status != "ok" or not a.records)

    def test_a_new_list_of_registries_does_not_read_the_old_answers(self):
        self.ask("github-issues", "zzqqxv", "github-none.json")
        with patch.object(E, "REGISTRIES", E.REGISTRIES + ("example/registry",)):
            self.assertFalse(self.ask("github-issues", "zzqqxv", "github-none.json").from_cache)

    def test_a_partial_github_list_is_a_failure(self):
        for name in ("github-none.json", "github-thomson.json"):
            body = saved(name).body.replace('"incomplete_results": false', '"incomplete_results": true')
            self.assertEqual(self.ask("github-issues", "x", status(200, body)).status, "failed")

    def test_github_limits_give_their_reset_time(self):
        """The shapes GitHub documents; nobody provoked one."""
        end = str(int(time.time()) + 40)
        a = self.ask("github-issues", "x", status(403, "{}", x_ratelimit_remaining="0", x_ratelimit_reset=end))
        self.assertEqual((a.status, a.error, len(self.urls)), ("failed", "HTTP 403", 1))
        self.assertAlmostEqual(a.retry_after, 41, delta=2)
        for head, wait in (({"x_ratelimit_remaining": "7", "x_ratelimit_reset": end}, 60),
                           ({"x_ratelimit_remaining": "0", "retry_after": "50"}, 50)):
            self.assertEqual(self.ask("github-issues", "x", status(403, "{}", **head)).retry_after, wait)

    def test_zenodo(self):
        a = self.ask("zenodo", "Riesz energy sphere", "zenodo-riesz.json")
        self.assertIn("q=Riesz%20AND%20energy%20AND%20sphere&", self.urls[0])
        self.assertIn("25542462", [r.id for r in a.records])      # "Repelling Points' Energy Correction Solved Beyond Spheres"
        self.assertEqual(a.records[1].ref, "23595326 (version 2.0)")
        self.assertEqual({r.trust for r in a.records}, {"self-published"})
        self.assertEqual(self.ask("zenodo", "zzqqxvv", "zenodo-none.json").status, "empty")

    def test_zenodo_drops_a_malformed_query_and_answers_with_everything(self):
        a = self.ask("zenodo", "(Riesz AND", "zenodo-dropped.json")
        self.assertEqual((a.status, a.error), ("failed", "the query was dropped: the answer is the whole catalogue"))

    def test_zenodo_sends_retry_after_with_every_good_answer(self):
        r = saved("zenodo-riesz.json")
        for left, wait in (("29", 0), ("0", 59)):
            self.slept.clear()
            head = {"retry-after": "59", "x-ratelimit-remaining": left}
            self.assertEqual(self.ask("zenodo", f"a{left}", E.Reply(200, head, r.body)).status, "ok")
            self.ask("zenodo", f"b{left}", E.Reply(200, {}, r.body))
            self.assertAlmostEqual(max(self.slept), wait or E.SOURCES["zenodo"].pace, delta=1)

    def test_cutoff(self):
        a = self.ask("github-issues", "Thomson energy", "github-thomson.json", cutoff=date(2026, 12, 23))
        self.assertEqual([r.id[-4:] for r in a.records], ["4425"])            # the others were touched on or after the 23rd
        self.assertIn("created%3A2008-01-01..2026-12-22", self.urls[0])
        a = self.ask("zenodo", "Riesz energy", "zenodo-riesz.json", cutoff=date(2026, 12, 1))
        self.assertTrue(all(r.text_date < date(2026, 12, 1) for r in a.records))
        self.assertIn("all_versions=true", self.urls[-1])


class TwoProcesses(unittest.TestCase):
    def test_two_processes_share_one_clock(self):
        """Requests of both processes, in order: none overlap, and each starts a full pause after the last one ended."""
        pace = 0.25
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / "one.py"
            script.write_text(f"""import sys, time
sys.path[:0] = [{str(ROOT)!r}]
import evidence as E
from pathlib import Path
E.STATE = Path({tmp!r}) / "state"
E.SOURCES["arxiv"].pace = {pace}
body = Path({str(FIX / 'arxiv-1199.xml')!r}).read_text(encoding="utf-8")
def send(url, accept):
    t = time.time(); time.sleep(0.03)
    with open(Path({tmp!r}) / f"log-{{sys.argv[1]}}", "a", encoding="utf-8") as f:
        f.write(f"{{t}} {{time.time()}}\\n")
    return E.Reply(200, {{}}, body)
E._send = send
for k in range(4):
    assert E.ask("arxiv", f"query {{sys.argv[1]}} {{k}}").status == "ok"
""", encoding="utf-8")
            ps = [subprocess.Popen([sys.executable, "-B", str(script), str(i)], stderr=subprocess.PIPE) for i in range(2)]
            errs = [p.communicate(timeout=60)[1].decode(errors="replace") for p in ps]
            self.assertEqual([p.returncode for p in ps], [0, 0], errs)
            logs = [(Path(tmp) / f"log-{i}").read_text(encoding="utf-8").splitlines() for i in range(2)]
        spans = sorted(tuple(map(float, l.split())) for log in logs for l in log)
        self.assertEqual(len(spans), 8)
        for (_, end), (start, _) in zip(spans, spans[1:]):
            self.assertGreaterEqual(start - end, pace - 0.03)


class Cutoff(Base):
    CUT = date(2026, 10, 20)

    def test_arxiv_gives_the_latest_title_under_the_first_date(self):
        """2610.14127 was posted on 9 October; the title the API returns was written on 1 November."""
        a = self.ask("arxiv", "additive complement primes", "arxiv-32.xml", cutoff=self.CUT)
        self.assertEqual([r.id for r in a.records], ["1101.1653"])
        self.assertRegex(a.notes[0], r"dropped 2610\.14127v3: first public 2026-10-09, its text is dated 2026-11-01")
        self.assertIn("202610192359", self.urls[0])
        b = self.ask("arxiv", "additive complement primes", "arxiv-32.xml", cutoff=date(2026, 11, 2))
        self.assertEqual(len(b.records), 2)

    def test_dropping_everything_is_a_refusal_not_an_absence(self):
        a = self.ask("arxiv", "additive complement primes", "arxiv-32.xml", cutoff=date(2011, 1, 10))
        self.assertEqual(a.status, "refused")
        with self.assertRaises(E.EvidenceUnavailable):
            a.records

    def test_sources_without_history_refuse_and_are_not_asked(self):
        for source, q in (("openalex", "sumsets"), ("oeis", "64750853277599"), ("erdos-claims", "769"), ("erdos-page", "769")):
            self.assertEqual(E.ask(source, q, cutoff=self.CUT).status, "refused")
        self.assertEqual(self.urls, [])

    def test_zbmath_refuses_the_cutoff_year_undated_versions_and_later_reviews(self):
        a = self.ask("zbmath", "sumset monochromatic", "zbmath-1199.json", cutoff=self.CUT)
        self.assertEqual([(r.id, r.text) for r in a.records], [("0666.10036", "")])          # its review is not dated
        self.assertIn("2607.17333", a.notes[0])
        a = self.ask("zbmath", "additive complements primes", "zbmath-32.json", cutoff=date(2025, 12, 31))
        self.assertEqual(a.status, "refused")                                                # 2025 is the cutoff year

    def test_crossref_mathoverflow_and_europepmc(self):
        a = self.ask("crossref", "sumset", "crossref.json", cutoff=date(2024, 12, 31))
        self.assertEqual(sorted(r.year for r in a.records), ["2010", "2020"])
        a = self.ask("mathoverflow", "primes", "mathoverflow.json", cutoff=date(2025, 1, 1))
        self.assertTrue(all(r.text_date < date(2025, 1, 1) for r in a.records))
        a = self.ask("europepmc", "cryptic pocket", "europepmc.json", cutoff=self.CUT)
        self.assertEqual([r.kind for r in a.records], ["paper"])
        self.assertIn("FIRST_PDATE%3A%5B1600-01-01%20TO%202026-10-19%5D", self.urls[-1])


class Coverage(Base):
    def full(self, *, arxiv="empty", **extra):
        rec = (E._record("arxiv", "1", "A paper", ""),) if arxiv == "ok" else ()
        out = {"arxiv": E.manual("arxiv", "q", arxiv, records=rec), "zbmath": E.manual("zbmath", "q", "empty"),
               "page": E.manual("problem-page", "7", "ok", text="OPEN"), "g": E.manual("github-issues", "q", "empty"),
               "r": E.manual("github-repos", "q", "empty"), "z": E.manual("zenodo", "q", "empty"),
               "rs": E.manual("rstation", "q", "empty"), "pa": E.manual("proofatlas", "q", "empty")}
        return {**out, **extra}

    def verdict(self, answers, kind, **kw):
        c = E.coverage(answers.values(), kind, **kw)
        return c.verdict, c.missing

    def test_the_three_verdicts(self):
        self.assertEqual(self.verdict(self.full(), "theorem"), ("not-found", ()))
        self.assertEqual(self.verdict(self.full(arxiv="ok"), "theorem"), ("ok", ()))
        bad = self.full(zbmath=E.manual("zbmath", "q", "failed", error="HTTP 502"))
        self.assertEqual(self.verdict(bad, "theorem"), ("unchecked", ("zbmath",)))
        bad["zbmath"] = E.manual("zbmath", "q", "refused", error="cutoff")
        self.assertEqual(self.verdict(bad, "theorem"), ("unchecked", ("zbmath",)))
        self.assertEqual(self.verdict({}, "theorem"), ("unchecked", ("arxiv", "zbmath", "problem-page or erdos-page",
                                                                             "github-issues", "github-repos", "zenodo",
                                                                             "rstation", "proofatlas")))

    def test_the_table(self):
        for kind, missing in (("value", ("oeis",)), ("listed", ("erdos-claims or list-claims", "list-database")),
                              ("logic", ("datacite",)), ("formal", ("mathlib", "formal-conjectures", "zulip")),
                              ("science", ("pdb or uniprot or chembl or pubchem",)),
                              (("value", "logic"), ("oeis", "datacite"))):
            self.assertEqual(self.verdict(self.full(), kind), ("unchecked", missing))
        self.assertEqual(self.verdict(self.full(pdb=E.manual("pdb", "4HHB", "empty")), "science"), ("not-found", ()))
        for kind in ("theorem", "logic", "physics", "record"):      # each open registry must have answered by itself
            for key, source in (("g", "github-issues"), ("r", "github-repos"), ("z", "zenodo"), ("rs", "rstation"),
                                ("pa", "proofatlas")):
                a = self.full(d=E.manual("datacite", "q", "empty"))
                self.assertEqual(self.verdict(a, kind), ("not-found", ()))
                self.assertEqual(self.verdict({**a, key: E.manual(source, "q", "failed", error="HTTP 502")}, kind), ("unchecked", (source,)))
                del a[key]
                self.assertEqual(self.verdict(a, kind), ("unchecked", (source,)))
        for kind in ("theorems", (), ("theorem", "x")):
            with self.assertRaises(ValueError):
                E.coverage([], kind)

    def test_registries_and_zenodo_are_required_for_mathematics_and_leads_elsewhere(self):
        lead = E.manual("zenodo", "q", "ok", records=[E._record("zenodo", "1", "A disproof package", "", trust="self-published")])
        down = E.manual("github-issues", "q", "failed", error="HTTP 403")
        c = E.coverage(self.full(z=lead, g=down, pdb=E.manual("pdb", "4HHB", "empty")).values(), "science")
        self.assertEqual((c.verdict, c.missing, c.leads, c.aside), ("ok", (), ("zenodo",), {"github-issues": "failed: HTTP 403"}))
        self.assertIn("Self-published leads to read: zenodo. Not required, not answered: github-issues: failed: HTTP 403", c.line())
        for kind in ("theorem", "physics", "record"):
            c = E.coverage(self.full(z=lead, g=down).values(), kind)
            self.assertEqual((c.verdict, c.missing, c.leads, c.aside), ("unchecked", ("github-issues",), (), {}))
            self.assertEqual(E.word_sources(kind), ("arxiv", "zbmath", "github-issues", "github-repos", "zenodo", "rstation",
                                                "proofatlas", "openalex"))
        self.assertEqual(E.word_sources(("value", "listed")), ("arxiv", "zbmath", "openalex"))

    def test_a_list_cut_short_is_reported(self):
        recs = [E._record("zenodo", str(i), f"Record {i}", "", trust="self-published") for i in range(3)]
        part = E.Answer("zenodo", "q", "ok", E._now(), total=22, _records=tuple(recs[:2]))
        whole = E.Answer("zenodo", "q2", "ok", E._now(), total=1, _records=tuple(recs[2:]))
        more = E.Answer("zenodo", "q3", "ok", E._now(), total=30, _records=tuple(recs))
        c = E.coverage(self.full(z=part, z2=whole, z3=more).values(), "theorem")
        self.assertEqual((c.verdict, c.cut), ("ok", {"zenodo": (5, 52)}))
        self.assertIn("narrow the query or read further before calling anything absent: zenodo 5 of 52", c.line())
        c = E.coverage(self.full(z=whole).values(), "theorem")
        self.assertEqual(c.cut, {})
        self.assertNotIn("Only part", c.line())

    def test_it_never_says_new(self):
        said = {self.verdict(self.full(arxiv=a), k)[0] for a in ("empty", "ok") for k in E.REQUIRED}
        self.assertLessEqual(said, {"ok", "not-found", "unchecked"})

    def test_a_retry_that_works_clears_the_failure(self):
        bad = self.full()
        tries = [E.manual("arxiv", "q2", "failed", error="HTTP 503"), E.manual("arxiv", "q2", "empty")]
        self.assertEqual(E.coverage([*bad.values(), tries[0]], "theorem").verdict, "unchecked")
        self.assertEqual(E.coverage([*bad.values(), *tries], "theorem").verdict, "not-found")

    def test_nothing_found_for_a_whole_sentence_proves_nothing(self):
        long = "colouring infinite elements same colour additive combinatorics ramsey theory"
        z = self.ask("zbmath", long, "zbmath-none.404.json")
        self.assertEqual((z.status, z.joined), ("empty", 9))
        self.assertEqual(self.verdict(self.full(zbmath=z), "theorem"), ("unchecked", ("zbmath",)))
        ok = self.ask("zbmath", "colouring sumset", "zbmath-none.404.json")
        self.assertEqual(self.verdict(self.full(zbmath=z, more=ok), "theorem"), ("not-found", ()))

    def test_a_value_needs_oeis_by_value_with_the_linked_b_files(self):
        self.reply = saved("oeis-none.json")
        words = self.ask("oeis", "prime chain classes")
        self.assertEqual(self.verdict(self.full(oeis=words), "value"), ("unchecked", ("oeis",)))
        bare = self.ask("oeis", "99999999999")
        self.assertIn("no b-file was read", E.coverage(self.full(oeis=bare).values(), "value").why["oeis"])
        said = self.ask("oeis", E.Query("99999999999", linked=()))
        self.assertEqual(self.verdict(self.full(oeis=said), "value"), ("not-found", ()))
        self.reply = lambda u: status(500) if "b061092" in u else saved("oeis-none.json")
        unread = self.ask("oeis", E.Query("99999999999", linked=("A061092",)))
        self.assertEqual(self.verdict(self.full(oeis=unread), "value"), ("unchecked", ("oeis",)))


class Sweep(Base):
    def test_long_queries_are_cut_for_sources_that_join_words(self):
        self.assertEqual(E.split_query("Owings sumset question monochromatic"), ["Owings sumset monochromatic"])
        self.assertEqual(E.split_query("2-colouring natural numbers infinite set sumset monochromatic"),
                         ["2-colouring natural numbers", "infinite set sumset", "set sumset monochromatic"])
        self.assertEqual(E.split_query("the problem"), ["problem"])
        self.assertEqual(E.split_query("of the"), [])

    def test_a_dead_source_is_dropped_after_two_failures_and_says_so(self):
        got = self.run_sweep(status(500), [f"word{i}" for i in range(6)])
        self.assertEqual([a.status for a in got], ["failed"] * 6)
        self.assertEqual(len(self.urls), 2 * E.TRIES)
        self.assertIn("not asked", got[-1].error)

    def run_sweep(self, reply, queries):
        self.reply = reply
        return E.sweep(queries, ("arxiv",))

    def test_works_take_the_top_of_every_source_first_and_merge_titles(self):
        self.reply = lambda u: saved("arxiv-1199.xml" if "arxiv" in u else "zbmath-1199.json" if "zbmath" in u
                                     else "openalex-1199.json")
        got = E.sweep(["Owings sumset"])
        self.assertEqual(sorted(E.tally(got)), ["arxiv", "openalex", "zbmath"])
        titles = [w["title"] for w in E.works(got)]
        self.assertEqual(len(titles), len(set(titles)))
        paper = [w for w in E.works(got) if "affirmative answer" in w["title"]]
        self.assertEqual(len(paper), 1)
        self.assertTrue(paper[0]["abstract"])
        self.assertLess(titles.index(paper[0]["title"]), 3)


class Look(Base):
    """The one call the harness makes."""
    ERDOS = {"id": "1199", "url": "https://www.erdosproblems.com/1199", "statement": "S", "tags": ["ramsey theory"]}

    def answer(self, url):
        for part, name in (("arxiv", "arxiv-1199.xml"), ("zbmath", "zbmath-1199.json"), ("openalex", "openalex-1199.json"),
                           ("github", "github-none.json"), ("zenodo", "zenodo-none.json"),
                           ("rstation.ai/sitemap.xml", "rstation-index.xml"), ("problems/0.xml", "rstation-problems.xml"),
                           ("papers/0.xml", "rstation-papers.xml"), ("proofatlas.ai/sitemap.xml", "proofatlas-sitemap.xml")):
            if part in url:
                return status(403) if part in self.down else saved(name)
        return status(200, "<p>#1199: open</p>")

    def look(self, problem, *down, **kw):
        self.down, self.reply = down, self.answer
        return E.look(["Owings sumset"], problem, **kw)

    def test_a_catalogue_problem(self):
        works, rep = self.look(self.ERDOS)
        self.assertIn("affirmative answer to Owings", " ".join(w["title"] for w in works))
        self.assertEqual({w["trust"] for w in works}, {"preprint", "reviewed"})
        self.assertEqual((rep["complete"], rep["errors"], sorted(rep["sources"])), (True, [], ["arxiv", "github-issues", "github-repos", "openalex", "proofatlas", "rstation", "zbmath", "zenodo"]))
        self.assertTrue(any(u.endswith("erdosproblems.com/1199") for u in self.urls))
        self.assertIn("primary_topic.field.id%3A26", " ".join(self.urls))

    def test_a_required_source_down_is_incomplete_and_openalex_down_is_not(self):
        works, rep = self.look(self.ERDOS, "zbmath")
        self.assertTrue(works)
        self.assertEqual((rep["complete"], rep["errors"]), (False, ["zbmath: HTTP 403"]))
        self.setUp()
        self.assertTrue(self.look(self.ERDOS, "openalex")[1]["complete"])
        self.assertFalse(E.look([], self.ERDOS)[1]["complete"])   # no query is no search

    def test_registries_count_for_a_record_and_for_physics(self):
        for problem, kw in ((self.ERDOS, {"record": True}), ({**self.ERDOS, "tags": ["Mathematical Physics"]}, {}),
                            ({"id": "30000000", "statement": "S", "literature": {"openalex_fields": [26, 31]}}, {})):
            self.setUp()
            self.assertEqual(self.look(problem, "github", **kw)[1]["errors"], ["github-issues: HTTP 403", "github-repos: HTTP 403"])
            self.assertFalse(self.look(problem, "github", **kw)[1]["complete"])

    def test_kinds(self):
        self.assertEqual(E.kinds_for({}), ("theorem",))
        self.assertEqual(E.kinds_for({"field": "logic"}, record=True), ("logic", "record"))
        self.assertEqual(E.kinds_for({"tags": ["physics"]}), ("theorem", "physics"))


class Transport(unittest.TestCase):
    """The real transport against a server on this machine."""
    def setUp(self):
        body = "Erdős".encode()
        class H(http.server.BaseHTTPRequestHandler):
            seen = []
            def do_GET(self):
                H.seen.append(dict(self.headers))
                if self.path == "/moved":
                    self.send_response(302)
                    self.send_header("Location", "http://127.0.0.1/x")
                    self.end_headers()
                    return
                data = gzip.compress(body) if self.path == "/gzip" else body
                self.send_response(404 if self.path == "/404" else 200)
                self.send_header("Content-Length", str(len(data) + (9 if self.path == "/cut" else 0)))
                self.end_headers()
                self.wfile.write(data)
            def log_message(self, *a):
                pass
        self.seen, srv = H.seen, http.server.HTTPServer(("127.0.0.1", 0), H)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        self.addCleanup(srv.server_close)
        self.addCleanup(srv.shutdown)
        self.base = f"http://127.0.0.1:{srv.server_port}"

    def test_bodies(self):
        self.assertEqual(E._send_python(self.base + "/gzip", "*/*").body, "Erdős")
        r = E._send_python(self.base + "/404", "*/*")
        self.assertEqual((r.status, r.body), (404, "Erdős"))
        for path in ("/cut", "/moved"):
            with self.assertRaises(E.Unanswered):
                E._send_python(self.base + path, "*/*")
        self.assertEqual({h["User-Agent"] for h in self.seen}, {E.UA})
        self.assertFalse({"From", "Referer", "Authorization", "Cookie"} & {k for h in self.seen for k in h})

    def test_a_rejected_certificate_goes_to_curl_which_also_verifies(self):
        runs = []
        def run(argv, **kw):
            runs.append(argv)
            Path(argv[argv.index("-D") + 1]).write_bytes(b"HTTP/2 302\r\n\r\nHTTP/2 404 \r\nretry-after: 7\r\n\r\n")
            Path(argv[argv.index("-o") + 1]).write_bytes("Erdős".encode())
            return subprocess.CompletedProcess(argv, run.code)
        run.code = 0
        reject = E.urllib.error.URLError(E.ssl.SSLCertVerificationError(1, "self-signed certificate in certificate chain"))
        with patch.object(E, "_needs_curl", set()), patch.object(E._opener, "open", side_effect=reject) as opened, \
                patch.object(E.subprocess, "run", run), patch.object(E.shutil, "which", lambda n: "curl"):
            for _ in range(2):
                r = E._send("https://api.zbmath.org/v1/x", "application/json")
                self.assertEqual((r.status, r.headers, r.body), (404, {"retry-after": "7"}, "Erdős"))
            self.assertEqual(opened.call_count, 1)                # Python's store will not change while we run
            run.code = 60
            with self.assertRaisesRegex(E.Unanswered, "neither Python nor curl accepts"):
                E._send("https://api.zbmath.org/v1/x", "application/json")
        self.assertEqual(runs[0][1], "-q")
        self.assertFalse({"-k", "--insecure"} & set(runs[0]))
        with patch.object(E, "_needs_curl", {"api.zbmath.org"}), patch.object(E.shutil, "which", lambda n: None):
            with self.assertRaisesRegex(E.Unanswered, "curl is not installed"):
                E._send("https://api.zbmath.org/v1/x", "application/json")


class Sitemaps(Base):
    """Two sites with no search, where the Collatz frontier was on 2026-12-27 and no other source reached it."""
    SITE = {"rstation.ai/sitemap.xml": "rstation-index.xml", "rstation.ai/sitemaps/problems/0.xml": "rstation-problems.xml",
            "rstation.ai/sitemaps/papers/0.xml": "rstation-papers.xml", "proofatlas.ai/sitemap.xml": "proofatlas-sitemap.xml"}

    def site(self, url):
        name = next((n for k, n in self.SITE.items() if url.endswith(k)), None)
        return saved(name) if name else status(404)

    def test_rstation_reads_papers_and_problems_never_profiles(self):
        a = self.ask("rstation", "Collatz cycles", self.site)
        self.assertEqual([r.id for r in a.records], ["problems/collatz", "problems/collatz/papers/350", "problems/collatz/papers/10"])
        self.assertEqual(a.total, 3)
        self.assertEqual(a.records[1].text_date, date(2026, 12, 26))
        self.assertIsNone(a.records[1].first_public)              # a change date is not a publication date
        self.assertEqual({r.trust for r in a.records}, {"self-published"})
        self.assertFalse([u for u in self.urls if "agents" in u])

    def test_more_words_first_then_newest(self):
        a = self.ask("proofatlas", "Collatz positive density", self.site)
        self.assertEqual(a.records[0].id, "formalizations/positive-lower-density-collatz-predecessors")
        self.assertEqual(a.records[-1].id, "formalizations/natural-density-log-time-collatz")
        self.assertNotIn("search", [r.id for r in a.records])

    def test_the_page_list_is_read_once_for_every_query(self):
        self.ask("proofatlas", "Collatz", self.site)
        n = len(self.urls)
        self.assertEqual(self.ask("proofatlas", "sunflower bounds", self.site).records[0].id, "research/sunflower-bounds")
        self.assertEqual(len(self.urls), n)
        with patch.object(E.time, "time", lambda t=time.time() + 2 * 86400: t):          # two days on: the list is read again
            self.ask("proofatlas", "sunflower", self.site, max_age=timedelta(0))
        self.assertGreater(len(self.urls), n)

    def test_nothing_matched_is_empty_once_the_control_is_found(self):
        a = self.ask("rstation", "Hadwiger Nelson", self.site)
        self.assertEqual((a.status, a.total), ("empty", 0))

    def test_nothing_matched_is_a_failure_when_the_control_is_missed(self):
        a = self.ask("rstation", "Hadwiger Nelson", lambda u: status(200, self.site(u).body.replace("collatz", "goldbach")))
        self.assertEqual(a.status, "failed")                      # the site no longer lists a page it holds
        self.assertIn("its search is not working", a.error)

    def test_an_unreadable_or_foreign_sitemap_is_a_failure(self):
        for body in ("<html>Just a page</html", "<urlset><url><loc>https://elsewhere.org/x</loc></url></urlset>",
                     '<sitemapindex xmlns="http://www.sitemaps.org/schemas/sitemap/0.9"><sitemap><loc>'
                     'https://rstation.ai/sitemaps/agents/0.xml</loc></sitemap></sitemapindex>'):
            with self.subTest(body=body[:20]):
                for f in (self.dir / "sitemaps").glob("*.json"):
                    f.unlink()
                a = self.ask("rstation", "Collatz", status(200, body))
                self.assertEqual(a.status, "failed")
                self.assertEqual(self.cache_files(), [])

    def test_a_cutoff_is_refused(self):
        self.assertEqual(self.ask("proofatlas", "Collatz", self.site, cutoff=date(2026, 1, 1)).status, "refused")


class Fronts(Base):
    """Two record agents aimed at entries a live table elsewhere had beaten weeks before (2026-12-27)."""
    def answers(self, fail=()):
        rec = lambda src, rid, title, day, changed=None: E._record(src, rid, title, f"https://x/{rid}", dated=day, text_dated=changed)
        old, new = "2026-10-01", "2026-12-20"

        def ask(source, q, **kw):
            if source in fail:
                return E.Answer(source, str(q), "failed", NOW, error="HTTP 500")
            if source == "github-repos" and "pushed:" in str(q):
                return E.Answer(source, str(q), "ok", NOW, _records=(
                    rec(source, "someone/ca-tools", "The Covering Array Table: best known covering arrays", old, new),
                    rec(source, "someone/homework", "Arrays practice", old, new)))
            if source == "rstation":
                return E.Answer(source, str(q), "empty", NOW)
            return E.Answer(source, str(q), "ok", NOW, _records=(rec(source, f"{source}-1", "Covering arrays, new bounds", new),
                                                                 rec(source, f"{source}-old", "Covering arrays, old", old)))
        return ask

    def run_front(self, **kw):
        with patch.object(E, "ask", self.answers(**kw)), patch.object(E, "sweep", lambda qs, srcs, **k: [
                self.answers(**kw)(s, E.Query(q, since=k.get("since"))) for s in srcs for q in qs]):
            return E.front(["covering array"], days=30)

    def test_a_live_table_makes_a_front_fast(self):
        f = self.run_front()
        self.assertEqual(f.verdict, "fast")
        self.assertEqual([t[0] for t in f.live_tables], ["someone/ca-tools"])     # a repository that does not call itself a table is left out
        self.assertEqual(f.counts["zenodo"], 1)                                   # the October record is outside the window
        self.assertTrue(all(d >= "2026-11-25" for d, *_ in f.newest))

    def test_live_tables_are_read_for_cells_not_found_only_when_asked(self):
        asked = []
        notes = lambda repo: (asked.append(repo) or (None, ["gap 658 at k=46 was not found"]))
        with patch.object(E, "harvest", notes):
            f = self.run_front()
            self.assertEqual((asked, f.unfound), ([], ()))
            with patch.object(E, "ask", self.answers()), patch.object(E, "sweep", lambda qs, srcs, **k: [
                    self.answers()(s, E.Query(q, since=k.get("since"))) for s in srcs for q in qs]):
                f = E.front(["covering array"], days=30, harvest_tables=3)
        self.assertEqual(asked, ["someone/ca-tools"])                       # live tables only
        self.assertEqual(f.unfound, (("someone/ca-tools", "gap 658 at k=46 was not found"),))
        self.assertIn("1 not-found note(s) in live tables", f.line())

    def test_records_off_the_topic_are_not_counted(self):
        rec = lambda title: E._record("zenodo", title, title, "https://x", dated="2026-12-20")
        self.assertTrue(E.about(rec("New bounds for covering arrays"), ["covering array"]))
        self.assertTrue(E.about(rec("Primorial gap certificates"), ["spectral form", "primorial gaps"]))
        self.assertFalse(E.about(rec("Spectral form factors on the ramp"), ["primorial gaps"]))
        self.assertFalse(E.about(rec("Covering systems of congruences"), ["covering array"]))
        f = self.run_front()
        self.assertNotIn("someone/homework", [t[0] for t in f.live_tables])

    def test_a_source_that_did_not_answer_leaves_it_unchecked(self):
        f = self.run_front(fail=("zenodo",))
        self.assertEqual((f.verdict, f.missing), ("unchecked", ("zenodo",)))
        self.assertIn("NOT answered: zenodo", f.line())


class Readmes(Base):
    """A table's README names the cells its authors tried and did not find. On #854 (2026-12-27) four such cells fell to a
    different search within a minute: the cheapest targets there were."""
    def readme(self, url):
        if url.endswith("/repos/leanprover-community/mathlib4/readme"):
            return E.Reply(200, {}, "# mathlib4\nThe Lean mathematical library.")
        if url.endswith("/repos/someone/gap-table/readme"):
            return saved("github-readme-table.md")
        return status(404, '{"message": "Not Found"}')

    def test_the_cells_tried_and_not_found_are_harvested(self):
        self.reply = self.readme
        a, lines = E.harvest("someone/gap-table")
        self.assertEqual(a.status, "ok")
        text = " | ".join(lines)
        self.assertIn("658/660 at $k=47$ were not found by our searches", text)     # bold markup does not hide it
        self.assertIn("remain uncertified", text)
        self.assertIn("SEARCH_INCOMPLETE", text)
        self.assertNotIn("every even gap", text)          # a range that was found is not a gap in the table
        self.assertNotIn("remains open", text)            # no number, no cell
        self.assertEqual(len(lines), 3)

    def test_no_readme_is_an_empty_answer_and_harvests_nothing(self):
        self.reply = self.readme
        self.assertEqual([(a.status, lines) for a, lines in [E.harvest("someone/empty")]], [("empty", [])])

    def test_a_failed_read_harvests_nothing(self):
        self.reply = status(500)
        a, lines = E.harvest("someone/gap-table")
        self.assertEqual((a.status, lines), ("failed", []))

    def test_only_a_repository_name_is_asked(self):
        self.reply = self.readme
        with self.assertRaises(ValueError):
            E.SOURCES["github-readme"].check(E.Query("primorial gaps"))
        E.harvest("someone/gap-table")
        self.assertTrue(all("/repos/" in u for u in self.urls))


class CommandLine(Base):
    def test_exit_codes_tell_a_failure_from_an_empty_answer(self):
        for reply, code in (("arxiv-1199.xml", 0), ("arxiv-none.xml", 1), (status(500), 3)):
            self.reply = saved(reply) if isinstance(reply, str) else reply
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(E.main(["ask", "arxiv", f"query {code}"]), code)
            self.assertIn("arxiv: ", out.getvalue())
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(E.main(["ask", "openalex", "x", "--cutoff", "2026-01-01"]), 4)


if __name__ == "__main__":
    unittest.main()
