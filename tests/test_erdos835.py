"""Adversarial Formal-Methods & Mathematical QA Audit for Euclid Erdős #835.

Independently verifies:
1. Pure Lean 4 kernel build (`warningAsError = true`), zero forbidden tokens
   (`sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`,
   `implemented_by`, `partial def`), live `#print axioms` core-only audit across
   all major theorems, and predicate non-vacuity.
2. Computational Kramer-Mesner search for S(4, 5, 21) (strict JSON parsing,
   exact orbit partitions summing to 5,985 and 20,349 across all 82 groups,
   independent Schreier-Sims order verification, independent W_12 = S(5, 6, 12)
   132-block exact-cover verification, solution verification if any, and
   report-vs-JSON consistency).
3. Algebraic obstruction script execution, exact scholarly attributions,
   mathematical honesty invariants, and zero personal-path leaks repo-wide.
"""

from __future__ import annotations

import itertools
import json
import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Set, Tuple

import pytest

PROJECT_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = PROJECT_ROOT / "lean_project"
RESEARCH_DIR = PROJECT_ROOT / "research"
README_PATH = PROJECT_ROOT / "README.md"
S4521_JSON_PATH = RESEARCH_DIR / "s4521_results.json"
S4521_REPORT_PATH = RESEARCH_DIR / "S4521_SEARCH_REPORT.md"
OBSTRUCTION_SCRIPT_PATH = RESEARCH_DIR / "algebraic_obstructions.py"
OBSTRUCTION_REPORT_PATH = RESEARCH_DIR / "OBSTRUCTION_REPORT.md"

CORE_LEAN_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}

MAJOR_THEOREMS: List[str] = [
    # Structure.lean
    "Erdos835.erdos835_k2_exists",
    "Erdos835.erdos835_iff_johnsonProper",
    "Erdos835.erdos835_iff_steiner_compl",
    "Erdos835.erdos835_iff_largeSet",
    "Erdos835.steiner_contract",
    "Erdos835.largeSet_contract",
    "Erdos835.erdos835_contract",
    "Erdos835.steiner_card_mul_choose",
    "Erdos835.steiner_divisibility",
    "Erdos835.erdos835_divisibility",
    # Primality.lean
    "Erdos835.steiner_implies_prime",
    "Erdos835.erdos835_implies_prime",
    "Erdos835.erdos835_k3_false",
    "Erdos835.erdos835_k5_false",
    "Erdos835.erdos835_k7_false",
    "Erdos835.erdos835_k8_false",
    "Erdos835.erdos835_k9_false",
    "Erdos835.erdos835_k11_false",
    "Erdos835.erdos835_k13_false",
    "Erdos835.erdos835_k14_false",
    "Erdos835.erdos835_k15_false",
    # CaseK4.lean
    "Erdos835.CaseK4.allFanoParams_length",
    "Erdos835.CaseK4.steiner237_eq_canonical",
    "Erdos835.CaseK4.fano_disjoint_opp_sign",
    "Erdos835.CaseK4.no_three_disjoint_steiner_2_3_7",
    "Erdos835.CaseK4.not_isLargeSet_2_3_7",
    "Erdos835.erdos835_k4_false",
    # CaseK6.lean
    "Erdos835.CaseK6.golay_min_distance_and_w12",
    "Erdos835.CaseK6.w12_block_count",
    "Erdos835.CaseK6.w12_is_steiner",
    "Erdos835.CaseK6.w12_two_disjoint_exist",
    "Erdos835.CaseK6.exists_even_aut_fixing_prefix",
    "Erdos835.CaseK6.even_tail_perm_intersects_w12",
    "Erdos835.CaseK6.w12_even_perm_intersects",
    "Erdos835.CaseK6.no_three_disjoint_w12_isomorphic",
    "Erdos835.CaseK6.not_isLargeSet_5_6_12_of_w12_unique",
    "Erdos835.CaseK6.erdos835_k6_false_of_w12_unique",
]


def _lake_bin() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.exists():
        return str(elan_lake)
    raise FileNotFoundError("Could not locate `lake` binary on PATH or in ~/.elan/bin")


def _strict_load_json(path: Path) -> Dict[str, object]:
    raw = path.read_text(encoding="utf-8")

    def _reject_constant(token: str) -> None:
        raise ValueError(f"Non-standard JSON constant forbidden: {token!r}")

    return json.loads(raw, parse_constant=_reject_constant)


def _verify_steiner_system(
    blocks: Sequence[Sequence[int]], t: int, k: int, v: int
) -> None:
    """Independently verify that `blocks` forms an exact S(t, k, v) (lambda = 1)."""
    expected_blocks = math.comb(v, t) // math.comb(k, t)
    assert math.comb(v, t) % math.comb(k, t) == 0
    assert len(blocks) == expected_blocks, (
        f"Expected {expected_blocks} blocks for S({t},{k},{v}), got {len(blocks)}"
    )

    seen_blocks: Set[Tuple[int, ...]] = set()
    covered_t: Dict[Tuple[int, ...], int] = {}

    for blk in blocks:
        norm = tuple(sorted(int(x) for x in blk))
        assert len(norm) == k, f"Block {norm} does not have size {k}"
        assert len(set(norm)) == k, f"Block {norm} has duplicate vertices"
        assert all(0 <= x < v for x in norm), f"Block {norm} has vertex out of range 0..{v-1}"
        assert norm not in seen_blocks, f"Duplicate block {norm}"
        seen_blocks.add(norm)
        for tsub in itertools.combinations(norm, t):
            covered_t[tsub] = covered_t.get(tsub, 0) + 1

    expected_t_count = math.comb(v, t)
    assert len(covered_t) == expected_t_count, (
        f"Covered {len(covered_t)} {t}-subsets, expected {expected_t_count}"
    )
    bad = [tsub for tsub, cnt in covered_t.items() if cnt != 1]
    assert not bad, f"{len(bad)} {t}-subsets had coverage count != 1 (first: {bad[0]})"


# =============================================================================
# 1. Lean 4 Kernel, Zero-Axiom-Cheat & Non-Vacuity Audit
# =============================================================================


def test_lean_project_configuration_and_imports() -> None:
    lakefile = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    assert "warningAsError = true" in lakefile, "lakefile.toml must set warningAsError = true"
    assert "mathlib" not in lakefile.lower(), "Project must be pure Lean 4 core (no Mathlib)"

    root_lean = (LEAN_DIR / "Erdos835.lean").read_text(encoding="utf-8")
    for mod in [
        "Erdos835.Defs",
        "Erdos835.Structure",
        "Erdos835.Primality",
        "Erdos835.CaseK4",
        "Erdos835.CaseK6",
    ]:
        assert f"import {mod}" in root_lean, f"Erdos835.lean must import {mod}"


def test_lean_source_scan_zero_forbidden_tokens() -> None:
    lean_files = sorted(
        p for p in LEAN_DIR.rglob("*.lean") if ".lake" not in p.parts
    )
    expected_names = {
        "Erdos835.lean",
        "Defs.lean",
        "Structure.lean",
        "Primality.lean",
        "CaseK4.lean",
        "CaseK6.lean",
    }
    found_names = {p.name for p in lean_files}
    assert expected_names.issubset(found_names), (
        f"Missing expected Lean files: {expected_names - found_names}"
    )

    forbidden_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\bsorryAx\b", "sorryAx"),
        (r"\badmit\b", "admit"),
        (r"\baxiom\b", "axiom"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bunsafe\b", "unsafe"),
        (r"\bimplemented_by\b", "implemented_by"),
        (r"\bpartial\s+def\b", "partial def"),
        (r"\bLean\.ofReduceBool\b", "Lean.ofReduceBool"),
        (r"\bLean\.trustCompiler\b", "Lean.trustCompiler"),
    ]

    violations: List[str] = []
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), start=1):
            for pat, label in forbidden_patterns:
                if re.search(pat, line):
                    violations.append(f"{path.relative_to(PROJECT_ROOT)}:{lineno}: forbidden `{label}`")

    assert not violations, "Forbidden Lean tokens found:\n" + "\n".join(violations)


def test_lake_build_erdos835_passes_cleanly() -> None:
    proc = subprocess.run(
        [_lake_bin(), "build", "Erdos835"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    assert proc.returncode == 0, f"`lake build Erdos835` failed (rc={proc.returncode}):\n{combined}"
    assert "error:" not in combined.lower(), f"Build output contained error:\n{combined}"
    assert "warning:" not in combined.lower(), f"Build output contained warning:\n{combined}"


def test_live_print_axioms_core_lean_only() -> None:
    lines = ["import Erdos835"] + [f"#print axioms {thm}" for thm in MAJOR_THEOREMS]
    snippet = "\n".join(lines) + "\n"

    proc = subprocess.run(
        [_lake_bin(), "env", "lean", "--stdin"],
        cwd=LEAN_DIR,
        input=snippet,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    assert proc.returncode == 0, f"`#print axioms` check failed (rc={proc.returncode}):\n{combined}"

    output_lines = [ln.strip() for ln in (proc.stdout or "").splitlines() if ln.strip()]
    parsed: Dict[str, Set[str]] = {}
    for ln in output_lines:
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        if m_none:
            parsed[m_none.group(1)] = set()
            continue
        m_ax = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
        if m_ax:
            axioms = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
            parsed[m_ax.group(1)] = axioms
            continue

    for thm in MAJOR_THEOREMS:
        assert thm in parsed, f"Theorem `{thm}` missing from `#print axioms` output:\n{proc.stdout}"
        extra = parsed[thm] - CORE_LEAN_AXIOMS
        assert not extra, (
            f"Theorem `{thm}` depends on disallowed axioms: {sorted(extra)} "
            f"(full set: {sorted(parsed[thm])})"
        )


def test_lean_definitions_non_vacuous_and_type_consistent() -> None:
    """Confirm positive & negative theorems target the exact same Defs.lean predicates."""
    snippet = """import Erdos835

open Erdos835

-- Same `Erdos835Exists` predicate holds for k = 2 and fails for k = 3, 4:
example : Erdos835Exists 2 := erdos835_k2_exists
example : ¬ Erdos835Exists 3 := erdos835_k3_false
example : ¬ Erdos835Exists 4 := erdos835_k4_false

-- Primality theorem targets exact same `Erdos835Exists` and `Nat.Prime`:
example (k : Nat) (hk : k ≥ 3) (h : Erdos835Exists k) : Nat.Prime (k + 1) :=
  erdos835_implies_prime k hk h

-- Same `IsLargeSet` predicate holds for (1, 2, 4) and fails for (2, 3, 7):
example : IsLargeSet 1 2 4 := (erdos835_iff_largeSet (k := 2) (by decide)).mp erdos835_k2_exists
example : ¬ IsLargeSet 2 3 7 := CaseK4.not_isLargeSet_2_3_7

-- Same `IsSteiner` predicate holds constructively for W_12 = S(5, 6, 12):
example : IsSteiner 5 6 12 CaseK6.w12Design := CaseK6.w12_is_steiner

-- Conditional k = 6 theorem targets exact same `Erdos835Exists 6`:
example
    (h_unique : ∀ B : KSubset 12 6 → Prop, IsSteiner 5 6 12 B →
      ∃ σ : CaseK6.Perm12, ∀ S : KSubset 12 6, B S ↔ CaseK6.Perm12.imageDesign σ CaseK6.w12Design S) :
    ¬ Erdos835Exists 6 :=
  CaseK6.erdos835_k6_false_of_w12_unique h_unique
"""
    proc = subprocess.run(
        [_lake_bin(), "env", "lean", "--stdin"],
        cwd=LEAN_DIR,
        input=snippet,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    assert proc.returncode == 0, f"Non-vacuity / type consistency check failed:\n{combined}"


# =============================================================================
# 2. Computational Kramer-Mesner & W_12 Positive-Control Audit
# =============================================================================


def test_s4521_results_json_strict_parse_and_invariants() -> None:
    assert S4521_JSON_PATH.exists(), f"Missing {S4521_JSON_PATH}"
    data = _strict_load_json(S4521_JSON_PATH)

    params = data["parameters"]
    assert isinstance(params, dict)
    assert params["v"] == 21
    assert params["t"] == 4
    assert params["k"] == 5
    assert params["lambda"] == 1
    assert params["n_4_subsets"] == 5985
    assert params["n_5_subsets"] == 20349
    assert params["required_blocks"] == 1197

    groups = data["s4521_group_results"]
    assert isinstance(groups, list)
    assert len(groups) >= 15, f"Expected >= 15 groups, got {len(groups)}"

    names = [g["group_name"] for g in groups]
    assert len(set(names)) == len(names), "Duplicate group_name entries in s4521_results.json"

    for g in groups:
        assert sum(g["point_orbit_sizes"]) == 21, (
            f"{g['group_name']}: point orbits do not sum to 21: {g['point_orbit_sizes']}"
        )
        assert g["group_order"] >= 1
        assert g["n_t_orbits"] >= 1
        assert g["n_k_orbits"] >= 1

    summary = data["summary"]
    assert isinstance(summary, dict)
    assert summary["total_groups_tested"] == len(groups)
    assert summary["min_group_order"] == min(g["group_order"] for g in groups)
    assert summary["max_group_order"] == max(g["group_order"] for g in groups)

    counted_proofs: Dict[str, int] = {}
    for g in groups:
        pt = g["proof_type"]
        counted_proofs[pt] = counted_proofs.get(pt, 0) + 1
    assert summary["proof_type_breakdown"] == counted_proofs

    w12 = data["w12_positive_control"]
    assert isinstance(w12, dict)
    for key in ("psl2_11_result", "m12_result"):
        ctrl = w12[key]
        assert ctrl["solution_found"] is True, f"W12 control {key} did not find solution"
        assert ctrl["verified_blocks_count"] == 132
        assert ctrl["proof_type"] == "solution_verified"
    assert w12["total_isomorphic_w12_copies"] == 5040
    assert w12["copies_disjoint_from_base_w12"] == 144
    assert w12["disjoint_pairs_within_disjoint_neighborhood"] == 0
    assert w12["exact_max_pairwise_disjoint_w12"] == 2


def test_w12_positive_control_independent_block_verification() -> None:
    """Re-run W_12 = S(5, 6, 12) solver and independently verify all 792 5-subsets."""
    sys.path.insert(0, str(RESEARCH_DIR))
    try:
        import kramer_mesner_s4521 as km  # type: ignore
    finally:
        sys.path.pop(0)

    space12 = km.SubsetSpace(n=12, t=5, k=6)
    t_gen = tuple((x + 1) % 11 if x < 11 else 11 for x in range(12))
    s_gen = tuple(
        11 if x == 0 else (0 if x == 11 else (-pow(x, 9, 11)) % 11)
        for x in range(12)
    )
    m_gen = tuple(
        11 if x == 11 else (4 * pow(x, 2, 11) - 3 * pow(x, 7, 11)) % 11
        for x in range(12)
    )

    res_psl, blocks_psl = km.solve_km_system(
        space12,
        group_name="PSL2_11",
        family="W12_control",
        description="PSL(2,11) audit",
        gens=[t_gen, s_gen],
        expected_order=660,
        return_blocks=True,
    )
    assert res_psl.solution_found is True
    assert blocks_psl is not None
    _verify_steiner_system(blocks_psl, t=5, k=6, v=12)

    res_m12, blocks_m12 = km.solve_km_system(
        space12,
        group_name="M12",
        family="W12_control",
        description="M_12 audit",
        gens=[t_gen, s_gen, m_gen],
        expected_order=95040,
        bfs_verify_limit=0,
        return_blocks=True,
    )
    assert res_m12.solution_found is True
    assert blocks_m12 is not None
    _verify_steiner_system(blocks_m12, t=5, k=6, v=12)


def test_s4521_all_groups_exact_orbit_partitions_and_orders() -> None:
    """Independently verify sum(|O_4|) == 5985, sum(|O_5|) == 20349, and |G| for every group."""
    data = _strict_load_json(S4521_JSON_PATH)
    json_by_name = {g["group_name"]: g for g in data["s4521_group_results"]}

    sys.path.insert(0, str(RESEARCH_DIR))
    try:
        import kramer_mesner_s4521 as km  # type: ignore
    finally:
        sys.path.pop(0)

    catalog = km.build_s4521_group_catalog()
    assert len(catalog) == len(json_by_name) >= 15

    space21 = km.SubsetSpace(n=21, t=4, k=5)
    for name, family, _desc, gens, expected_order in catalog:
        assert name in json_by_name, f"Catalog group {name} missing from s4521_results.json"
        rec = json_by_name[name]
        assert rec["family"] == family
        for g in gens:
            km.validate_perm(g, 21)

        actual_order = km.schreier_sims_order(gens, 21)
        assert actual_order == expected_order == rec["group_order"], (
            f"{name}: order mismatch SS={actual_order}, cat={expected_order}, json={rec['group_order']}"
        )

        _, t_sizes, _ = space21.compute_orbits(gens, "t")
        _, k_sizes, _ = space21.compute_orbits(gens, "k")
        assert int(t_sizes.sum()) == 5985, f"{name}: sum(|O_4|) = {int(t_sizes.sum())} != 5985"
        assert int(k_sizes.sum()) == 20349, f"{name}: sum(|O_5|) = {int(k_sizes.sum())} != 20349"
        assert len(t_sizes) == rec["n_t_orbits"], f"{name}: n_t_orbits mismatch"
        assert len(k_sizes) == rec["n_k_orbits"], f"{name}: n_k_orbits mismatch"


def test_s4521_discovered_solutions_independent_verification() -> None:
    """If any S(4, 5, 21) solution was found, verify all 1,197 blocks cover all 5,985 4-subsets."""
    data = _strict_load_json(S4521_JSON_PATH)
    groups = data["s4521_group_results"]
    found_groups = [g for g in groups if g["solution_found"]]
    discovered = data["discovered_solutions"]
    assert isinstance(discovered, list)
    assert len(found_groups) == data["summary"]["solutions_found"] == len(discovered)

    for sol in discovered:
        blocks = sol["blocks"]
        _verify_steiner_system(blocks, t=4, k=5, v=21)


def test_s4521_report_matches_json_exactly() -> None:
    data = _strict_load_json(S4521_JSON_PATH)
    by_name = {g["group_name"]: g for g in data["s4521_group_results"]}
    md = S4521_REPORT_PATH.read_text(encoding="utf-8")

    # Verify W12 PSL2_11 and M12 positive-control text matches JSON
    psl = data["w12_positive_control"]["psl2_11_result"]
    assert (
        f"${psl['n_t_orbits']} \\times {psl['n_k_orbits']}$ KM matrix, "
        f"${psl['n_valid_columns']}$ valid columns"
    ) in md, "PSL2_11 KM dimensions in S4521_SEARCH_REPORT.md do not match JSON"

    # Verify all 82 group table rows match JSON
    row_pat = re.compile(
        r"^\| (\d+) \| `([^`]+)` \| `([^`]+)` \| ([0-9,]+) \| `([^`]+)` \| "
        r"\$(\d+) \\times (\d+)\$ \| ([0-9,]+) \| (\d+) \| `([^`]+)` \| ([^|]+) \| ([0-9.]+) \|$",
        re.MULTILINE,
    )
    rows = row_pat.findall(md)
    assert len(rows) == len(by_name), f"Expected {len(by_name)} table rows, parsed {len(rows)}"

    for _idx, name, fam, order_s, _pts, nt_s, nk_s, nval_s, nunc_s, lp, cert, _t_s in rows:
        rec = by_name[name]
        assert fam == rec["family"]
        assert int(order_s.replace(",", "")) == rec["group_order"]
        assert int(nt_s) == rec["n_t_orbits"]
        assert int(nk_s) == rec["n_k_orbits"]
        assert int(nval_s.replace(",", "")) == rec["n_valid_columns"]
        assert int(nunc_s) == rec["n_uncovered_t_orbits"]
        assert lp == rec["lp_status"]
        assert rec["proof_type"] in cert


# =============================================================================
# 3. Algebraic Obstruction, Attribution & Honesty Audit
# =============================================================================


def test_algebraic_obstructions_script_passes_cleanly() -> None:
    assert OBSTRUCTION_SCRIPT_PATH.exists()
    proc = subprocess.run(
        [sys.executable, str(OBSTRUCTION_SCRIPT_PATH)],
        cwd=PROJECT_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    assert proc.returncode == 0, f"algebraic_obstructions.py failed:\n{combined}"
    assert "ALL ALGEBRAIC OBSTRUCTION COMPUTATIONS & ASSERTIONS PASSED!" in proc.stdout
    assert "omega=2 < 5" in proc.stdout
    assert "omega=2 < 7" in proc.stdout
    assert "EXACT omega = 5 < 7" in proc.stdout


def test_reports_and_readme_attributions_and_honesty() -> None:
    assert OBSTRUCTION_REPORT_PATH.exists()
    assert S4521_REPORT_PATH.exists()
    assert README_PATH.exists()

    obstruction_md = OBSTRUCTION_REPORT_PATH.read_text(encoding="utf-8")
    search_md = S4521_REPORT_PATH.read_text(encoding="utf-8")
    readme_md = README_PATH.read_text(encoding="utf-8")

    # Verify exact scholarly attributions in BOTH OBSTRUCTION_REPORT.md and README.md
    required_citations = [
        ("Cayley", r"Cayley.*1850|1850.*Cayley"),
        ("Mendelsohn-Hung (1972)", r"Mendelsohn.{0,10}Hung.{0,10}1972"),
        ("Kramer-Mesner (1974)", r"Kramer.{0,10}Mesner.{0,10}1974"),
        ("Ostergard-Pottonen (2008)", r"(?:Östergård|Ostergard).{0,10}Pottonen.{0,10}2008"),
        ("Ma-Tang", r"Ma.{0,6}Tang"),
    ]
    for doc_name, text in [
        ("OBSTRUCTION_REPORT.md", obstruction_md),
        ("README.md", readme_md),
    ]:
        for label, pat in required_citations:
            assert re.search(pat, text, re.IGNORECASE), (
                f"{doc_name} missing required attribution for {label}"
            )

    # Verify S4521_SEARCH_REPORT.md also cites the prior prime milestones cleanly
    for label, pat in required_citations[:4]:
        assert re.search(pat, search_md, re.IGNORECASE), (
            f"S4521_SEARCH_REPORT.md missing required attribution for {label}"
        )

    # Verify mathematical honesty: k = 16 / S(4,5,21) reported as OPEN,
    # and k = 6 Lean theorem honestly documented as conditional on Witt uniqueness.
    assert re.search(r"k\s*=\s*16.*open|open.*k\s*=\s*16", readme_md, re.IGNORECASE | re.DOTALL)
    assert re.search(r"Witt.*1938|h_unique|conditional", readme_md, re.IGNORECASE)
    assert "erdos835_k6_false_of_w12_unique" in readme_md


def test_zero_personal_paths_across_entire_repo() -> None:
    forbidden_substrings = [
        "/" + "Users" + "/",
        "/" + "home" + "/",
        "C:\\" + "Users",
    ]
    skip_dirs = {".lake", "__pycache__", ".pytest_cache", ".git", ".venv"}
    text_exts = {".lean", ".toml", ".py", ".md", ".json", ".txt", ".yml", ".yaml"}

    leaks: List[str] = []
    for root, dirs, files in os.walk(PROJECT_ROOT):
        dirs[:] = [d for d in dirs if d not in skip_dirs]
        for fname in files:
            path = Path(root) / fname
            if path.suffix.lower() not in text_exts and fname != "lean-toolchain":
                continue
            try:
                content = path.read_text(encoding="utf-8")
            except UnicodeDecodeError:
                continue
            for bad in forbidden_substrings:
                if bad in content:
                    leaks.append(f"{path.relative_to(PROJECT_ROOT)} contains {bad!r}")

    assert not leaks, "Personal path leaks detected:\n" + "\n".join(leaks)
