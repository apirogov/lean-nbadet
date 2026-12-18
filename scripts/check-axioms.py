#!/usr/bin/env python3
"""Audit the axioms used by the main main theorems.

Runs `#print axioms` for every main theorem in `THESIS_MAP.md` §5 and fails unless
each theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`
(or a subset).  This is a hard check, not a print-only report.
"""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

MAIN_THEOREMS = [
    "LeanNbadet.Determinize.Completeness.determinizeG_language",
    "LeanNbadet.Determinize.Completeness.determinizeE_language",
    "LeanNbadet.Determinize.Completeness.exists_finite_dpa_all",
    "LeanNbadet.Determinize.Completeness.exists_finite_dpa_card",
    "LeanNbadet.Determinize.modular_language_of_nonempty_total",
    "LeanNbadet.Determinize.modular_language_scc",
    "LeanNbadet.Determinize.mDPA_single_language",
    "LeanNbadet.Determinize.heuristicDPAFam_language_of_admissible",
    "LeanNbadet.Determinize.heuristicDPAFam_language",
    "LeanNbadet.Determinize.heuristicDPAFam_language_total_any",
    "LeanNbadet.Determinize.mDPAE_language",
    "LeanNbadet.Determinize.mDPAE_language_sccE",
    "LeanNbadet.Determinize.mDPAE_language_eq_determinizeG",
    "LeanNbadet.Determinize.executableHeuristic_language_generic",
    "LeanNbadet.Determinize.executableHeuristic_language_generic_total_any",
    "LeanNbadet.Determinize.nbaToDpaWithMerge_language",
    "LeanNbadet.Determinize.nbaToDpaWithMerge_language_eq",
    "LeanNbadet.Determinize.nbaToDpaWithOptionsAndMerge_language",
    "LeanNbadet.Determinize.nbaToDpaWithOptionsAndMerge_language_eq",
    "LeanNbadet.Determinize.nbaToDpa_language",
    "LeanNbadet.Determinize.nbaToDpaWithOptions_language",
    "LeanNbadet.Determinize.ConstructionParams.build_language",
    "LeanNbadet.Determinize.ConstructionParams.build_language_of_exact",
    "LeanNbadet.Determinize.ConstructionParams.build_toNBA_language",
    "LeanNbadet.Determinize.ConstructionParams.build_totalize_language",
    "LeanNbadet.Determinize.ConstructionParams.build_totalizeReuse_language",
    "LeanNbadet.Determinize.ConstructionParams.checkAndMaterialize_language",
    "LeanNbadet.Determinize.materialize_ok_valid",
    "LeanNbadet.Determinize.DpaTable.toDPA_language",
    "LeanNbadet.Determinize.DpaTable.materialize_language",
    "LeanNbadet.Determinize.ConstructionParams.materialize_build_language",
]

DEPENDS_RE = re.compile(r"'([^']+)' depends on axioms: \[(.*?)\]", re.DOTALL)
NO_AXIOMS_RE = re.compile(r"'([^']+)' does not depend on any axioms")


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="lean-nbadet-axioms-") as tmp:
        lean_file = Path(tmp) / "AxiomAudit.lean"
        lines = ["import LeanNbadet", "import LeanNbadetExec", ""]
        lines.extend(f"#print axioms {name}" for name in MAIN_THEOREMS)
        lean_file.write_text("\n".join(lines) + "\n", encoding="utf-8")

        proc = subprocess.run(
            ["lake", "env", "lean", str(lean_file)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )

    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        print("Axiom audit FAIL: `#print axioms` invocation failed.", file=sys.stderr)
        return 1

    axioms_by_name: dict[str, list[str]] = {}
    for match in DEPENDS_RE.finditer(proc.stdout):
        name = match.group(1)
        axioms = [part.strip() for part in match.group(2).split(",") if part.strip()]
        axioms_by_name[name] = axioms
    for match in NO_AXIOMS_RE.finditer(proc.stdout):
        axioms_by_name[match.group(1)] = []

    failures: list[str] = []
    for name in MAIN_THEOREMS:
        if name not in axioms_by_name:
            failures.append(f"{name}: missing `#print axioms` result")
            continue
        bad = sorted(set(axioms_by_name[name]) - ALLOWED_AXIOMS)
        if bad:
            failures.append(f"{name}: disallowed axiom(s): {', '.join(bad)}")

    if failures:
        for failure in failures:
            print(f"Axiom audit FAIL: {failure}", file=sys.stderr)
        return 1

    print(
        f"Axiom audit OK: {len(MAIN_THEOREMS)} main theorems use only "
        "propext, Classical.choice, and Quot.sound."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
