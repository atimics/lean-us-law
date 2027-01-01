"""Connect federal proved rows to their kernel-checked fault batches.

Run from the repository root. --structure-only checks source coverage without
running Lean. The exporter always runs the complete Lean audit in process.
"""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess
import tempfile

FAULT = re.compile(r'^noncomputable def f_([0-9a-f]+) : Fault := \{ id := "([0-9a-f]+)",', re.M)
BATCH = re.compile(
    r"^theorem (ok\d+|proved) : \[(f_[0-9a-f]+(?:, f_[0-9a-f]+)*)\]"
    r"\.all (Fault\.ok|\(fun f => f\.evidence\.proves\)) = true := ", re.M)
REPORT = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def source_links(directory=Path("UsLaw/Faults")):
    """Index the generator's narrow source format. Reject incomplete joins."""
    links = {}
    for path in sorted(directory.rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        module = "UsLaw.Faults." + ".".join(path.relative_to(directory).with_suffix("").parts)
        if not re.fullmatch(r"[A-Za-z0-9.]+", module) or f"namespace {module}" not in text.splitlines():
            raise ValueError(f"{path}: mismatched module")
        local = {}
        for key, literal in FAULT.findall(text):
            if key != literal or key in local or key in links:
                raise ValueError(f"{path}: invalid or repeated fault id {key}")
            local[key] = {"module": module, "ok": None, "proved": None}
        seen = set()
        for theorem, names, predicate in BATCH.findall(text):
            role = "proved" if theorem == "proved" else "ok"
            if theorem in seen or (role == "ok") != (predicate == "Fault.ok"):
                raise ValueError(f"{path}: invalid or repeated batch {theorem}")
            seen.add(theorem)
            for name in names.split(", "):
                key = name[2:]
                if key not in local or local[key][role]:
                    raise ValueError(f"{path}: missing or repeated fault {name} in {theorem}")
                local[key][role] = f"{module}.{theorem}"
        for key, link in local.items():
            if not link["ok"]:
                raise ValueError(f"{path}: missing ok batch for {key}")
        links.update(local)
    return links


def match_rows(rows, links):
    proved, seen = {}, set()
    for row in rows:
        key = row["id"]
        if key in seen:
            raise ValueError(f"duplicate data row {key}")
        seen.add(key)
        link = links.get(key)
        if row["proved_in_lean"]:
            if row["source"].startswith(("reading", "definitions compared")):
                raise ValueError(f"{key}: reading cannot be labelled proved")
            if not link or not link["ok"] or not link["proved"]:
                raise ValueError(f"{key}: incomplete proof coverage")
            proved[key] = link
        elif link and link["proved"]:
            raise ValueError(f"{key}: batch marks an unproved row as proved")
    if set(links) - seen:
        raise ValueError("Lean fault missing from federal data")
    if not proved:
        raise ValueError("empty proved set")
    return proved


def check_report(report, expected):
    names = Counter()
    for name, axioms in REPORT.findall(report):
        names[name] += 1
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name}: unexpected axioms {sorted(extra)}")
    if not expected or names != Counter(expected) or re.search(r"\berror:", report):
        raise ValueError(f"incorrect axiom reports: missing {Counter(expected) - names}, "
                         f"extra {names - Counter(expected)}\n{report[-800:]}")


def audit_module(module, expected):
    # Check inside Lean as well as checking every printed report in Python.
    script = [f"import {module}", "import Lean", "open Lean"]
    for name in sorted(expected):
        script += ["run_cmd do", f"  let deps ← collectAxioms ``{name}",
                   "  for dep in deps do",
                   "    unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do",
                   f'      throwError "{name} depends on unexpected axiom {{dep}}"']
    script += [f"#print axioms {name}" for name in sorted(expected)]
    with tempfile.TemporaryDirectory() as temp:
        probe = Path(temp) / "Check.lean"
        probe.write_text("\n".join(script) + "\n", encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(probe)], text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise ValueError(f"{module}: Lean rejected audit\n{result.stdout[-3000:]}")
        check_report(result.stdout, expected)


def revision():
    files = ["UsLaw", "data/faults.jsonl", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
             "tools/proof_batches.py", "tools/export_results.py", "tools/gen_faults.py"]
    if subprocess.check_output(["git", "status", "--porcelain", "--", *files]):
        raise ValueError("Commit generated proof inputs before checking their revision")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()


def audit(proved, commit):
    modules = defaultdict(set)
    for link in proved.values():
        modules[link["module"]].update((link["ok"], link["proved"]))
    if not modules:
        raise ValueError("no proved rows in selection")
    subprocess.run(["lake", "build", *sorted(modules)], check=True)
    for module, expected in sorted(modules.items()):
        audit_module(module, expected)
    if revision() != commit:
        raise ValueError("proof revision changed during audit")
    print(f"{commit}: proved rows checked = {len(proved)}, modules = {len(modules)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--title", type=int, help="Pilot one US Code title")
    parser.add_argument("--structure-only", action="store_true")
    args = parser.parse_args()
    commit = None if args.structure_only else revision()
    with open("data/faults.jsonl", encoding="utf-8") as stream:
        rows = [json.loads(line) for line in stream]
    proved = match_rows(rows, source_links())
    print(f"Linked {len(proved)} proved rows in {len(rows)} federal rows")
    if args.title:
        prefix = f"/us/usc/t{args.title}/"
        # A file can mix titles. Check the complete module for each selected row.
        selected = {proved[r["id"]]["module"] for r in rows
                    if r["proved_in_lean"] and r["provision"].startswith(prefix)}
        proved = {key: link for key, link in proved.items() if link["module"] in selected}
    if commit:
        audit(proved, commit)


if __name__ == "__main__":
    main()
