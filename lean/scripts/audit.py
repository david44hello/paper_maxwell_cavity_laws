#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the statement list against Lean and report its kernel dependencies."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|extern|csimp|native_decide|implemented_by|"
                 r"debug\.skipKernelTC|Lean\.trustCompiler|Lean\.ofReduceBool)\b|decide\s+\+native\b")
AXIOMS = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", re.M)


def check_list():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", strict=True))
    claims = [row["lean_declaration"] for row in rows if row["lean_declaration"]]
    config = json.loads((ROOT / "comparator.json").read_text())
    probe = re.findall(r"^#print axioms (\S+)$", (ROOT / "PrintAxioms.lean").read_text(), re.M)
    if not claims or sorted(claims) != sorted(config["theorem_names"]) or len(set(claims)) != len(claims):
        raise ValueError("The claim map must cover each compared theorem exactly once.")
    if sorted(probe) != sorted(claims) or set(config["permitted_axioms"]) != ALLOWED:
        raise ValueError("The dependency probe or the list of permitted axioms has changed.")
    challenge = ROOT / "RegistryChallenge.lean"
    if config["challenge_module"] != challenge.stem or config["solution_module"] != "RegistrySolution":
        raise ValueError("Unexpected comparison modules.")
    if challenge.read_text().splitlines().count("  sorry") != len(claims):
        raise ValueError("The comparison must have exactly one open proof per statement.")
    return claims


def scan():
    for source in sorted(ROOT.rglob("*.lean")):
        if ".lake" in source.relative_to(ROOT).parts:
            continue
        for number, line in enumerate(source.read_text().splitlines(), 1):
            if source == ROOT / "RegistryChallenge.lean" and line == "  sorry":
                continue
            if BAD.search(line):
                raise ValueError(f"{source}:{number} contains a forbidden declaration or tactic")


def check_dependencies(names):
    output = subprocess.check_output(["lake", "env", "lean", "PrintAxioms.lean"],
                                     cwd=ROOT, text=True)
    reports = {}
    for name, terms in AXIOMS.findall(output):
        facts = {term.strip() for term in terms.split(",") if term.strip()}
        if name in reports or not facts <= ALLOWED:
            raise ValueError(f"Unexpected dependency report for {name}: {facts}")
        reports[name] = sorted(facts)
    if set(names) != set(reports):
        raise ValueError(f"Unmatched reports: {set(names) ^ set(reports)}")
    return reports


def render(reports):
    lines = ["# Kernel dependencies", "",
             f"Lean checked {len(reports)} declarations from the [claim map](CLAIM_MAP.tsv).",
             "Hypotheses in the theorem statements are separate from these kernel dependencies.", "",
             "| Declaration | Kernel axioms |", "| --- | --- |"]
    for name, terms in sorted(reports.items()):
        lines.append(f"| {name} | {', '.join(terms) or 'None'} |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    for option in ("--scan", "--markdown", "--test"):
        modes.add_argument(option, action="store_true")
    args = parser.parse_args()
    names = check_list()
    scan()
    if args.scan:
        print(f"Source scan passed for {len(names)} mapped statements.")
        return
    report = render(check_dependencies(names))
    if args.markdown:
        sys.stdout.write(report)
    elif (ROOT / "AUDIT.md").read_text() != report:
        raise ValueError("The checked dependencies differ from AUDIT.md.")
    else:
        print(f"Verified {len(names)} dependency reports.")


if __name__ == "__main__":
    main()
