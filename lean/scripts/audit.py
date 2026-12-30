#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check every mapped declaration against Lean's permitted axioms."""

import argparse
import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$", re.M)


def claims():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", strict=True))
    names = [row["lean_declaration"] for row in rows]
    if not names or len(names) != len(set(names)):
        raise ValueError("Expected a nonempty list of distinct declarations")
    if any(not re.fullmatch(r"PrimePeriod(?:\.[A-Za-z][A-Za-z0-9_']*)+", name) for name in names):
        raise ValueError("Invalid name in the claim map")
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    compared = {row["lean_declaration"] for row in rows if row["comparator"] == "yes"}
    if compared != set(config["theorem_names"]) or set(config["permitted_axioms"]) != ALLOWED:
        raise ValueError("The claim map and comparison settings disagree")
    return names, compared


def scan(compared):
    for path in ROOT.rglob("*.lean"):
        if ".lake" in path.relative_to(ROOT).parts:
            continue
        text = path.read_text(encoding="utf-8")
        if path == ROOT / "RegistryChallenge.lean":
            text, count = re.subn(r"^  sorry$", "", text, flags=re.M)
            if count != len(compared):
                raise ValueError("Unexpected number of open comparison statements")
        match = BANNED.search(text)
        if match:
            raise ValueError(f"Disallowed source construct in {path.name}: {match.group()}")


def parse(output, names):
    results = {}
    for name, raw in REPORT.findall(output):
        dependencies = {word.strip() for word in raw.split(",") if word.strip()}
        if dependencies - ALLOWED or name in results:
            raise ValueError(f"Unexpected report for {name}: {raw}")
        results[name] = sorted(dependencies)
    if set(results) != set(names):
        raise ValueError(f"Expected reports for {names}, received {output}")
    return results


def run(names):
    query = "import RegistrySolution\n" + "".join(f"#print axioms {name}\n" for name in names)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=query,
                            cwd=ROOT, encoding="utf-8", capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return parse(result.stdout, names)


def render(results, compared):
    lines = ["# Kernel axiom audit", "", "| Lean declaration | Dependencies | Compared |",
             "| --- | --- | --- |"]
    for name, deps in results.items():
        status = "yes" if name in compared else "no"
        lines.append(f"| `{name}` | {', '.join(deps) or 'None'} | {status} |")
    return "\n".join(lines) + "\n"


def test():
    assert parse("'test' depends on axioms: [propext, Quot.sound]", ["test"]) == {
        "test": ["Quot.sound", "propext"]}
    for bad in ("", "'test' depends on axioms: [sorryAx]", "'other' depends on axioms: [propext]"):
        try:
            parse(bad, ["test"])
        except ValueError:
            continue
        raise AssertionError("Invalid report accepted")
    print("Audit parser tests passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for mode in ("test", "scan", "write"):
        modes.add_argument("--" + mode, action="store_true")
    options = parser.parse_args()
    if options.test:
        return test()
    names, compared = claims()
    scan(compared)
    if not options.scan:
        report = render(run(names), compared)
        target = ROOT / "AUDIT.md"
        if options.write:
            target.write_text(report, encoding="utf-8")
        elif report != target.read_text(encoding="utf-8"):
            raise ValueError("The new reports differ from AUDIT.md")
    print(f"PASS. {len(names)} declarations, {len(compared)} comparison targets.")


if __name__ == "__main__":
    main()
