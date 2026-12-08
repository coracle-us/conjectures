#!/usr/bin/env python3
"""
I1 + I2 Reproducibility & Protocol Integrity Harness for formal-papers-audit.
Executes all 31 Play B verifiers and both Play A differential suites from scratch,
audits AST float usage across all 33 scripts, verifies preregistration &
random-seed reproducibility, lints the blind firewall, and emits repro_check.json.
"""

import ast
import glob
import json
import os
import random
import re
import subprocess
import sys
import time

import compute_stats

ROOT = os.path.dirname(os.path.abspath(__file__))

EXACT_MATH_ATTRS = frozenset({
    "gcd", "lcm", "comb", "perm", "factorial", "isqrt", "floor", "ceil", "trunc", "prod"
})
SUSPECT_MODULES = frozenset({"math", "cmath", "numpy", "scipy", "decimal", "mpmath"})


def run_script(path: str) -> dict:
    t0 = time.monotonic()
    proc = subprocess.run([sys.executable, path], capture_output=True, text=True)
    dt = round(time.monotonic() - t0, 3)
    lines = proc.stdout.strip().splitlines()
    last_line = lines[-1] if lines else ""
    return {
        "script": os.path.relpath(path, ROOT),
        "returncode": proc.returncode,
        "elapsed_sec": dt,
        "last_stdout_line": last_line,
        "stderr": proc.stderr.strip(),
    }


def ast_audit_script(path: str) -> dict:
    """Inspect a Python script's AST for float literals, float() calls, and float math imports/calls."""
    src = open(path, encoding="utf-8").read()
    tree = ast.parse(src, filename=path)

    float_literals = []
    float_calls = []
    float_math_calls = []
    exact_math_calls = []
    suspect_imports = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals.append({"line": node.lineno, "value": node.value})
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in SUSPECT_MODULES:
                    suspect_imports.append({"line": node.lineno, "module": alias.name})
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                top = node.module.split(".")[0]
                if top in SUSPECT_MODULES:
                    names = [a.name for a in node.names]
                    suspect_imports.append({"line": node.lineno, "module": node.module, "names": names})
                    if top == "math":
                        for nm in names:
                            if nm in EXACT_MATH_ATTRS:
                                exact_math_calls.append({"line": node.lineno, "name": f"math.{nm}"})
                            else:
                                float_math_calls.append({"line": node.lineno, "name": f"math.{nm}"})
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls.append({"line": node.lineno})
            elif isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                if node.func.value.id == "math":
                    attr = node.func.attr
                    if attr in EXACT_MATH_ATTRS:
                        exact_math_calls.append({"line": node.lineno, "name": f"math.{attr}"})
                    else:
                        float_math_calls.append({"line": node.lineno, "name": f"math.{attr}"})

    # Also catch math.pi / math.e attribute reads
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            if node.value.id == "math" and node.attr in ("pi", "e", "tau", "inf", "nan"):
                float_math_calls.append({"line": node.lineno, "name": f"math.{node.attr}"})

    is_strictly_zero_float = (len(float_literals) == 0 and len(float_calls) == 0 and len(float_math_calls) == 0)
    return {
        "script": os.path.relpath(path, ROOT),
        "strictly_zero_float": is_strictly_zero_float,
        "float_literals": float_literals,
        "float_calls": float_calls,
        "float_math_calls": float_math_calls,
        "exact_math_calls": exact_math_calls,
        "suspect_imports": suspect_imports,
    }


def verify_preregistration() -> dict:
    ref_data = json.load(open(os.path.join(ROOT, "play_b_refutations.json")))
    c1 = json.load(open(os.path.join(ROOT, "PREREGISTERED_COHORT.json")))
    c2 = json.load(open(os.path.join(ROOT, "PREREGISTERED_COHORT_ARM2.json")))

    # Arm 1 check: top 12 zero-axiom stronghold Refuted Key Results
    stronghold_cands = [
        p["arxiv"] for p in ref_data["top_40_stronghold_candidates"]
        if p["has_refuted_section"] and len(p["extra_axioms"]) == 0
    ][:12]
    arm1_ids = [p["arxiv_id"] for p in c1["play_b"]["papers"]]
    arm1_matches_sampler = (arm1_ids == stronghold_cands)

    # Arm 2 check: exact random.Random(20261207) reproduction over remaining 97
    already = set(arm1_ids)
    all_ref = ref_data["all_refuted_section_papers"]
    remaining = sorted([p for p in all_ref if p.get("arxiv") not in already], key=lambda x: x["rel_dir"])
    rng = random.Random(20261207)
    repro_sample = sorted(rng.sample(remaining, 18), key=lambda x: x["rel_dir"])
    repro_ids = [p["arxiv"] for p in repro_sample]
    arm2_ids = [p["arxiv_id"] for p in c2["papers"]]

    arm2_matches_seed = (repro_ids == arm2_ids)
    zero_overlap = len(set(arm1_ids) & set(arm2_ids)) == 0

    # Zero silent drops: every ID has spec, lean (30 papers), verdict, verifier
    missing_artifacts = []
    for aid in arm1_ids + arm2_ids:
        for rel in [
            f"play_b/specs/{aid}.md",
            f"play_b/lean/{aid}.md",
            f"play_b/verdicts/{aid}.md",
            f"play_b/verdicts/verify_{aid}.py",
        ]:
            if not os.path.isfile(os.path.join(ROOT, rel)):
                missing_artifacts.append(rel)
    for rel in [
        "play_b/specs/2601.12383v1.md",
        "play_b/verdicts/2601.12383v1.md",
        "play_b/verdicts/verify_2601.12383v1.py",
    ]:
        if not os.path.isfile(os.path.join(ROOT, rel)):
            missing_artifacts.append(rel)

    # Play A target files exist
    play_a_targets = c1["play_a"]["cohort_a1_unchecked"] + c1["play_a"]["cohort_a2_formula_table_high_blast"]
    missing_play_a = [
        x["file"] for x in play_a_targets
        if not os.path.isfile(os.path.join(ROOT, "repos", "formal-papers", x["file"]))
    ]

    return {
        "arm1_count": len(arm1_ids),
        "arm1_matches_stronghold_top12": arm1_matches_sampler,
        "arm2_pool_size": len(remaining),
        "arm2_count": len(arm2_ids),
        "arm2_seed_20261207_exact_match": arm2_matches_seed,
        "zero_arm_overlap": zero_overlap,
        "missing_play_b_artifacts": missing_artifacts,
        "play_a_count": len(play_a_targets),
        "missing_play_a_files": missing_play_a,
    }


def lint_blind_firewall() -> dict:
    spec_tokens = [
        (r"\.lean\b", ".lean"),
        (r"\bREADME\.md\b", "README.md"),
        (r"formal-papers-2026", "formal-papers-2026"),
        (r"Papers\.arxiv_", "Papers.arxiv_"),
        (r"play_b/lean", "play_b/lean"),
        (r"formalization\.yaml", "formalization.yaml"),
    ]
    lean_tokens = [
        (r"\.tex\b", ".tex"),
        (r"\bREADME\.md\b", "README.md"),
        (r"\bsources/", "sources/"),
        (r"play_b/specs", "play_b/specs"),
        (r"play_b_shortlist", "play_b_shortlist"),
        (r"play_b_refutations", "play_b_refutations"),
    ]

    spec_hits = []
    spec_files = sorted(glob.glob(os.path.join(ROOT, "play_b", "specs", "*.md")))
    for p in spec_files:
        rel = os.path.relpath(p, ROOT)
        for ln_no, line in enumerate(open(p, encoding="utf-8", errors="replace").read().splitlines(), 1):
            for pat, tok in spec_tokens:
                if re.search(pat, line):
                    spec_hits.append({"file": rel, "line": ln_no, "token": tok, "snippet": line.strip()[:180]})

    lean_hits = []
    lean_files = sorted(glob.glob(os.path.join(ROOT, "play_b", "lean", "*.md")))
    for p in lean_files:
        rel = os.path.relpath(p, ROOT)
        for ln_no, line in enumerate(open(p, encoding="utf-8", errors="replace").read().splitlines(), 1):
            for pat, tok in lean_tokens:
                if re.search(pat, line):
                    lean_hits.append({"file": rel, "line": ln_no, "token": tok, "snippet": line.strip()[:180]})

    return {
        "specs_scanned": len(spec_files),
        "specs_hits_count": len(spec_hits),
        "specs_hits": spec_hits,
        "lean_scanned": len(lean_files),
        "lean_hits_count": len(lean_hits),
        "lean_hits": lean_hits,
    }


def main():
    play_b_scripts = sorted(glob.glob(os.path.join(ROOT, "play_b", "verdicts", "verify_*.py")))
    play_a_scripts = [
        os.path.join(ROOT, "play_a", "oracle", "test_fast_batch.py"),
        os.path.join(ROOT, "play_a", "oracle", "test_remaining_batch.py"),
    ]
    all_scripts = play_b_scripts + play_a_scripts

    print(f"[I1] Executing {len(all_scripts)} verifier/test scripts from scratch...")
    exec_results = [run_script(s) for s in all_scripts]
    failed_runs = [r for r in exec_results if r["returncode"] != 0]

    print(f"[I1] Auditing AST zero-float compliance across {len(all_scripts)} scripts...")
    ast_results = [ast_audit_script(s) for s in all_scripts]
    non_zero_float_scripts = [a for a in ast_results if not a["strictly_zero_float"]]

    print("[I1] Recomputing statistics & diffing against markdown reports...")
    stats_report = compute_stats.compute_all()

    print("[I2] Verifying cohort preregistration & blind firewall hygiene...")
    prereg = verify_preregistration()
    firewall = lint_blind_firewall()

    arm1_hist = json.load(open(os.path.join(ROOT, "arm1_version_history.json")))
    lean_feas = json.load(open(os.path.join(ROOT, "lean_feasibility.json")))
    prov_path = os.path.join(ROOT, "version_provenance_reconciliation.json")
    prov_rec = json.load(open(prov_path)) if os.path.exists(prov_path) else None
    kernel_path = os.path.join(ROOT, "lean_kernel_spotcheck.json")
    kernel_spot = json.load(open(kernel_path)) if os.path.exists(kernel_path) else None

    out = {
        "generated_at": "2026-12-07",
        "i1_execution": {
            "total_scripts": len(all_scripts),
            "play_b_count": len(play_b_scripts),
            "play_a_count": len(play_a_scripts),
            "passed_count": len(all_scripts) - len(failed_runs),
            "failed_count": len(failed_runs),
            "results": exec_results,
        },
        "i1_ast_zero_float_audit": {
            "total_scripts": len(ast_results),
            "strictly_zero_float_count": len(ast_results) - len(non_zero_float_scripts),
            "flagged_scripts": non_zero_float_scripts,
            "all_scripts": ast_results,
        },
        "i1_stats_and_markdown_diff": stats_report,
        "i2_preregistration_check": prereg,
        "i2_blind_firewall_lint": firewall,
        "task3_arm1_version_history": arm1_hist,
        "task4_lean_v4_36_0_feasibility": lean_feas,
        "task5_m4_version_provenance_reconciliation": prov_rec,
        "task6_lean_v4_36_0_kernel_spotcheck": kernel_spot,
    }

    out_path = os.path.join(ROOT, "repro_check.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print(f"Wrote {out_path}")
    print(f"  Executions: {len(all_scripts) - len(failed_runs)}/{len(all_scripts)} passed")
    print(f"  AST strictly zero-float: {len(ast_results) - len(non_zero_float_scripts)}/{len(ast_results)} (flagged={len(non_zero_float_scripts)})")
    print(f"  Play B markdown diffs: {len(stats_report['play_b']['markdown_diffs'])}")
    print(f"  Play A markdown diffs: {len(stats_report['play_a']['markdown_diffs'])}")
    print(f"  Preregistration exact match: Arm1={prereg['arm1_matches_stronghold_top12']}, Arm2={prereg['arm2_seed_20261207_exact_match']}, Missing={len(prereg['missing_play_b_artifacts'])}")
    print(f"  Firewall hits: specs={firewall['specs_hits_count']}, lean={firewall['lean_hits_count']}")

    if failed_runs or not prereg["arm2_seed_20261207_exact_match"] or prereg["missing_play_b_artifacts"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
