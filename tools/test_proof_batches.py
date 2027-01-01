import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import proof_batches as pb


MODULE = "UsLaw.Faults.Usc.Example.F0"
SOURCE = """namespace UsLaw.Faults.Usc.Example.F0
noncomputable def f_a : Fault := { id := "a", kind := .punctuation }
noncomputable def f_b : Fault := { id := "b", kind := .punctuation }
theorem ok0 : [f_a, f_b].all Fault.ok = true := by decide +kernel
theorem proved : [f_a].all (fun f => f.evidence.proves) = true := by decide +kernel
end UsLaw.Faults.Usc.Example.F0
"""
ROWS = [{"id": "a", "source": "structure", "proved_in_lean": True},
        {"id": "b", "source": "reading", "proved_in_lean": False},
        {"id": "c", "source": "official compiler", "proved_in_lean": False}]


class CoverageTest(unittest.TestCase):
    def link(self, source=SOURCE, rows=ROWS):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Usc/Example/F0.lean"
            path.parent.mkdir(parents=True)
            path.write_text(source)
            return pb.match_rows(rows, pb.source_links(Path(tmp)))

    def test_proved_rows_only(self):
        self.assertEqual(self.link(), {
            "a": {"module": MODULE, "ok": MODULE + ".ok0", "proved": MODULE + ".proved"}
        })

    def test_missing_duplicate_and_mislabeled_batches(self):
        for source in (SOURCE.replace("ok0", "other"), SOURCE.replace("proved", "other"),
                       SOURCE.replace("[f_a]", "[f_b]"), SOURCE.replace("[f_a]", "[f_a, f_b]"),
                       SOURCE.replace("f_a, f_b", "f_a, f_a, f_b"),
                       SOURCE.replace('id := "a"', 'id := "d"')):
            with self.subTest(source=source), self.assertRaises(ValueError):
                self.link(source)
        with self.assertRaises(ValueError):
            self.link(rows=[dict(ROWS[0], source="reading"), *ROWS[1:]])

    def test_exact_reports(self):
        good = "'M.ok' depends on axioms: [propext,\n Quot.sound]\n'M.proved' does not depend on any axioms\n"
        names = {"M.ok", "M.proved"}
        pb.check_report(good, names)
        for log in ["", good + good, good.replace("M.ok", "M.other"), good + "error: failed",
                    good.replace("Quot.sound", "sorryAx"), good.split("'M.proved'")[0]]:
            with self.assertRaises(ValueError):
                pb.check_report(log, names)

    @patch("proof_batches.subprocess.run")
    @patch("proof_batches.audit_module")
    @patch("proof_batches.revision", return_value="changed")
    def test_revision_changes(self, revision, audit_module, run):
        with self.assertRaisesRegex(ValueError, "revision changed"):
            pb.audit(self.link(), "old")

    @unittest.skipUnless(shutil.which("lake"), "requires the repo Lean toolchain")
    def test_lean_rejects_unexpected_axioms(self):
        # A valid imported theorem exercises the success path. Inject a dependent
        # theorem into the scratch probe only, leaving the checkout untouched.
        pb.audit_module("Init", {"Nat.add_comm"})
        real_run = subprocess.run

        def introduce_axiom(args, **kwargs):
            probe = Path(args[-1])
            probe.write_text(probe.read_text().replace(
                "open Lean", "open Lean\naxiom extra : True\ntheorem testExtra : True := extra"))
            return real_run(args, **kwargs)

        with patch("proof_batches.subprocess.run", side_effect=introduce_axiom):
            with self.assertRaisesRegex(ValueError, "unexpected axiom extra"):
                pb.audit_module("Init", {"testExtra"})


if __name__ == "__main__":
    unittest.main()
