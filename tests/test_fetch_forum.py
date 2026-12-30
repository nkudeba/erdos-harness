"""A failed forum refresh must never erase a known proof claim (atlas-data/fetch_forum.py).

`fetch_forum.py --refresh` used to write empty text over the record when the site did not answer: #769 went from two claims to
none, and `resolution.site_claims` would have let the campaign spend on it."""
import contextlib
import importlib.util
import io
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("fetch_forum", ROOT / "atlas-data" / "fetch_forum.py")
F = importlib.util.module_from_spec(spec)
spec.loader.exec_module(F)

FIX = Path(__file__).resolve().parent / "fixtures" / "evidence"
CLAIMS = (FIX / "claims-769.html").read_text(encoding="utf-8")
THREAD = "<p>#769: [Er74b]</p><p>A comment by Erdős.</p>"


class Refresh(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.file = self.dir / "769.json"
        for name, val in (("CACHE", self.dir), ("fetch", lambda url, timeout=30: self.pages["claims" if "claims" in url else "thread"])):
            p = patch.object(F, name, val)
            p.start()
            self.addCleanup(p.stop)

    def run_main(self, thread, claims, *flags):
        self.pages = {"thread": thread, "claims": claims}
        self.err = io.StringIO()
        with patch.object(sys, "argv", ["fetch_forum.py", "--pause", "0", "--problems", "769", *flags]), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(self.err):
            return F.main()

    def record(self):
        return json.loads(self.file.read_text(encoding="utf-8"))

    def claims(self):
        return int(re.search(r"There (?:are|is) (\d+) proof claims?", self.record()["claims"]).group(1))

    def seed(self):
        self.assertEqual(self.run_main(THREAD, CLAIMS), 0)
        d = {**self.record(), "fetched": "2026-09-11T15:39:02Z"}
        self.file.write_text(json.dumps(d, ensure_ascii=False), encoding="utf-8")

    def test_a_good_fetch_writes_the_record_as_before(self):
        self.assertEqual(self.run_main(THREAD, CLAIMS), 0)
        self.assertEqual(list(self.record()), ["problem", "fetched", "thread", "claims", "thread_available", "claims_available", "links", "palomar"])
        self.assertEqual(self.claims(), 2)
        self.assertIn("Erdős", self.file.read_bytes().decode("utf-8"))
        self.assertEqual([f.name for f in self.dir.iterdir()], ["769.json"])

    def test_the_site_down_changes_nothing_and_says_so(self):
        self.seed()
        before = self.file.read_bytes()
        self.assertEqual(self.run_main(None, None, "--refresh"), 1)
        self.assertEqual(self.file.read_bytes(), before)
        self.assertIn("kept the thread and claims of 2026-09-11", self.err.getvalue())

    def test_one_page_down_keeps_its_old_text_and_date(self):
        self.seed()
        self.assertEqual(self.run_main(THREAD + "<p>newer</p>", None, "--refresh"), 1)
        d = self.record()
        self.assertEqual((self.claims(), d["fetched"], d["claims_fetched"]), (2, "2026-09-11T15:39:02Z", "2026-09-11T15:39:02Z"))
        self.assertIn("newer", d["thread"])
        self.assertGreater(d["thread_fetched"], "2026-12")
        self.run_main(THREAD, None, "--refresh")                          # a second failure does not make them look younger
        self.assertEqual(self.record()["claims_fetched"], "2026-09-11T15:39:02Z")
        self.assertEqual(self.run_main(THREAD, CLAIMS, "--refresh"), 0)
        self.assertNotIn("claims_fetched", self.record())

    def test_a_page_that_is_not_this_problems_is_not_read(self):
        self.seed()
        before = self.file.read_bytes()
        for page in ("<h1>Down for maintenance</h1>", CLAIMS.replace("#769", "#7690"), "<p>#769 Please log in</p>"):
            self.assertEqual(self.run_main(None, page, "--refresh"), 1)
            self.assertEqual(self.file.read_bytes(), before)

    def test_a_first_fetch_that_fails_writes_nothing(self):
        self.assertEqual(self.run_main(None, None), 1)
        self.assertFalse(self.file.exists())

    def test_a_record_missing_a_page_is_fetched_again_without_refresh(self):
        self.assertEqual(self.run_main(THREAD, None), 1)
        self.assertFalse(self.record()["claims_available"])
        self.assertEqual(self.run_main(THREAD, CLAIMS), 0)
        self.assertEqual(self.claims(), 2)

    def test_real_records_count_as_complete(self):
        for f in sorted((ROOT / "atlas-data" / "forum").glob("*.json"))[:40]:
            d = json.loads(f.read_text(encoding="utf-8"))
            self.assertTrue(F.CLAIMS_PAGE.search(d["claims"]) and re.search(rf"#{f.stem}(?!\d)", d["thread"]), f.name)


PAL_ID = "PALOMAR-2026-12-09-000058"
PAL_JSON = json.dumps({"id": PAL_ID, "version": 1, "title": "Proof of Erdős Problem 911", "status": "registered",
                       "verification": {"verified_at": "2026-12-08T21:28:28Z", "kernels": [{"name": "con-ron"}, {"name": "nanoda"}]},
                       "trust": {"level": "high"}, "formalization": {"theorem_names": ["Erdos911.erdos_911"]},
                       "abstract": "Formal Lean 4 proof."})
PAL_CLAIMS = CLAIMS.replace("</body>", f'<a href="https://palomar-registry.org/entry?id={PAL_ID}&amp;version=1">This project</a></body>')


class ClaimLinks(unittest.TestCase):
    """2026-12-30: the site words a kernel-checked Lean proof as "This project claims ...". Keep the links and read the record."""

    def test_links_leave_out_the_site_the_database_and_the_formalisation(self):
        links = F.claim_links(CLAIMS)
        self.assertIn("https://oeis.org/A014544", links)
        self.assertFalse([l for l in links if "erdosproblems.com" in l or "teorth/erdosproblems" in l or "formal-conjectures" in l])

    def test_palomar_refs_read_id_and_version(self):
        self.assertEqual(F.palomar_refs([f"https://palomar-registry.org/entry?id={PAL_ID}&version=2",
                                         f"https://data.palomar-registry.org/entries/{PAL_ID}-v3.json",
                                         f"https://palomar-registry.org/entry?id={PAL_ID}", "https://oeis.org/A1"]),
                         [(PAL_ID, 2), (PAL_ID, 3), (PAL_ID, 1)])

    def test_summary_keeps_what_the_ranker_needs_and_refuses_another_entry(self):
        s = F.palomar_summary(PAL_ID, 1, PAL_JSON)
        self.assertTrue(s["read"])
        self.assertEqual((s["status"], s["kernels"], s["theorems"]), ("registered", ["con-ron", "nanoda"], ["Erdos911.erdos_911"]))
        self.assertFalse(F.palomar_summary("PALOMAR-2026-01-01-000001", 1, PAL_JSON)["read"])
        self.assertFalse(F.palomar_summary(PAL_ID, 1, None)["read"])
        self.assertFalse(F.palomar_summary(PAL_ID, 1, "<html>")["read"])


class PalomarCapture(Refresh):
    def setUp(self):
        super().setUp()
        p = patch.object(F, "fetch", lambda url, timeout=30: self.pages["palomar" if "palomar" in url else "claims" if "claims" in url else "thread"])
        p.start()
        self.addCleanup(p.stop)

    def run_main(self, thread, claims, *flags, palomar=PAL_JSON):
        self.pages = {"thread": thread, "claims": claims, "palomar": palomar}
        self.err = io.StringIO()
        with patch.object(sys, "argv", ["fetch_forum.py", "--pause", "0", "--problems", "769", *flags]), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(self.err):
            return F.main()

    def test_a_palomar_link_is_read_from_the_registry(self):
        self.assertEqual(self.run_main(THREAD, PAL_CLAIMS), 0)
        (e,) = self.record()["palomar"]
        self.assertEqual((e["id"], e["read"], e["kernels"]), (PAL_ID, True, ["con-ron", "nanoda"]))

    def test_a_registry_outage_keeps_the_record_read_before(self):
        self.assertEqual(self.run_main(THREAD, PAL_CLAIMS), 0)
        self.assertEqual(self.run_main(THREAD, PAL_CLAIMS, "--refresh", palomar=None), 0)
        self.assertTrue(self.record()["palomar"][0]["read"])

    def test_a_claims_page_down_keeps_links_and_records(self):
        self.assertEqual(self.run_main(THREAD, PAL_CLAIMS), 0)
        self.assertEqual(self.run_main(THREAD, None, "--refresh"), 1)
        self.assertEqual(self.record()["palomar"][0]["id"], PAL_ID)
        self.assertTrue(self.record()["links"])


if __name__ == "__main__":
    unittest.main()
