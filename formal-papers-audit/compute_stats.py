#!/usr/bin/env python3
"""
Deterministic statistics & markdown-consistency checker for Play A and Play B.
Computes exact counts, proportions, Wilson 95% CIs (z = 1.96), and exact
two-sided Fisher's exact test p-values (using integer math.comb).
"""

import glob
import json
import math
import os
import re
from collections import Counter, defaultdict

ROOT = os.path.dirname(os.path.abspath(__file__))

VALID_LABELS = {
    "GENUINE_MAIN_REFUTATION",
    "GENUINE_MINOR_ERRATUM",
    "AI_SEMANTIC_SHIFT",
    "AMBIGUOUS_SPEC",
    "PDF_ONLY",
    "WITHDRAWN",
}
Z_95 = 1.96


def wilson_ci(k: int, n: int, z: float = Z_95) -> tuple[float, float]:
    """Exact Wilson score interval endpoints as percentages [0, 100]."""
    if n == 0:
        return (0.0, 0.0)
    p = k / n
    z2 = z * z
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt((p * (1.0 - p)) / n + z2 / (4.0 * n * n))
    lo = max(0.0, (center - half) * 100.0)
    hi = min(100.0, (center + half) * 100.0)
    return (round(lo, 2), round(hi, 2))


def fisher_exact_two_sided(a: int, b: int, c: int, d: int) -> float:
    """Exact two-sided Fisher's exact test p-value for 2x2 table [[a, b], [c, d]]."""
    r1 = a + b
    r2 = c + d
    col1 = a + c
    n = r1 + r2
    if n == 0:
        return 1.0
    total_ways = math.comb(n, col1)
    obs_ways = math.comb(r1, a) * math.comb(r2, c)
    lo = max(0, col1 - r2)
    hi = min(r1, col1)
    p_num = 0
    for x in range(lo, hi + 1):
        ways = math.comb(r1, x) * math.comb(r2, col1 - x)
        if ways <= obs_ways:
            p_num += ways
    return round(min(1.0, p_num / total_ways), 4)


def parse_verdict_file(path: str) -> dict:
    """Parse classification label(s) from a Play B verdict markdown file."""
    txt = open(path, encoding="utf-8").read()
    # Look for explicit dual labels first
    m_form = re.search(
        r'(?mi)^-\s*\*\*[^*\n]*verdict_vs_formalized_version[^*\n]*\*\*[:\s]*`([A-Z_]+)`',
        txt,
    )
    m_live = re.search(
        r'(?mi)^-\s*\*\*[^*\n]*verdict_vs_live_arxiv[^*\n]*\*\*[:\s]*`([A-Z_]+)`',
        txt,
    )
    m_cls = re.search(
        r'(?mi)^-\s*\*\*Classification:\*\*\s*`([A-Z_]+)`',
        txt,
    )
    if m_form and m_live:
        v_form = m_form.group(1)
        v_live = m_live.group(1)
    elif m_cls:
        v_form = m_cls.group(1)
        v_live = m_cls.group(1)
    else:
        raise ValueError(f"Could not parse verdict labels from {path}")

    if v_form not in VALID_LABELS:
        raise ValueError(f"Invalid verdict_vs_formalized_version {v_form!r} in {path}")
    if v_live not in VALID_LABELS:
        raise ValueError(f"Invalid verdict_vs_live_arxiv {v_live!r} in {path}")
    return {"verdict_vs_formalized_version": v_form, "verdict_vs_live_arxiv": v_live}


def summarize_group(labels: list[str]) -> dict:
    n = len(labels)
    c = Counter(labels)
    any_gen = c["GENUINE_MAIN_REFUTATION"] + c["GENUINE_MINOR_ERRATUM"]
    metrics = {
        "ANY_GENUINE": any_gen,
        "GENUINE_MAIN_REFUTATION": c["GENUINE_MAIN_REFUTATION"],
        "GENUINE_MINOR_ERRATUM": c["GENUINE_MINOR_ERRATUM"],
        "AI_SEMANTIC_SHIFT": c["AI_SEMANTIC_SHIFT"],
        "AMBIGUOUS_SPEC": c["AMBIGUOUS_SPEC"],
        "PDF_ONLY": c["PDF_ONLY"],
        "WITHDRAWN": c["WITHDRAWN"],
    }
    out = {"n": n, "metrics": {}}
    for k, count in metrics.items():
        pct = round(100.0 * count / n, 1) if n else 0.0
        lo, hi = wilson_ci(count, n)
        out["metrics"][k] = {
            "count": count,
            "n": n,
            "pct": pct,
            "wilson_95_ci": [lo, hi],
        }
    return out


def compare_arm1_arm2(arm1_labels: list[str], arm2_labels: list[str]) -> dict:
    s1 = summarize_group(arm1_labels)
    s2 = summarize_group(arm2_labels)
    pooled = summarize_group(arm1_labels + arm2_labels)
    fisher = {}
    for metric in s1["metrics"]:
        a = s1["metrics"][metric]["count"]
        b = s1["n"] - a
        c = s2["metrics"][metric]["count"]
        d = s2["n"] - c
        fisher[metric] = fisher_exact_two_sided(a, b, c, d)
    return {
        "arm1": s1,
        "arm2": s2,
        "pooled": pooled,
        "fisher_exact_p": fisher,
    }


def diff_play_b_markdown(stats: dict, arm2_cohort: dict) -> list[dict]:
    """Compare freshly computed stats against every table in PLAY_B_FORENSIC_AUDIT_N30.md."""
    md_path = os.path.join(ROOT, "PLAY_B_FORENSIC_AUDIT_N30.md")
    md_text = open(md_path, encoding="utf-8").read()
    diffs = []

    row_map = {
        "**Any Genuine Refutation**": "ANY_GENUINE",
        "`GENUINE_MAIN_REFUTATION`": "GENUINE_MAIN_REFUTATION",
        "`GENUINE_MINOR_ERRATUM`": "GENUINE_MINOR_ERRATUM",
        "`AI_SEMANTIC_SHIFT`": "AI_SEMANTIC_SHIFT",
        "`AMBIGUOUS_SPEC`": "AMBIGUOUS_SPEC",
        "`PDF_ONLY`": "PDF_ONLY",
        "`WITHDRAWN`": "WITHDRAWN",
    }

    def check_section(section_header: str, block_stats: dict, section_name: str):
        m = re.search(
            rf"(?ms){re.escape(section_header)}.*?(?=\n###|\n##|\n>|\Z)",
            md_text,
        )
        if not m:
            diffs.append({"section": section_name, "error": f"Section header {section_header!r} not found"})
            return
        sec_txt = m.group(0)
        for line in sec_txt.splitlines():
            if not line.startswith("|"):
                continue
            cols = [c.strip() for c in line.strip().strip("|").split("|")]
            if len(cols) != 8:
                continue
            metric_key = None
            for prefix, key in row_map.items():
                if cols[0].startswith(prefix):
                    metric_key = key
                    break
            if not metric_key:
                continue

            # Parse each arm/pooled cell + CI + Fisher p
            for idx_group, gname in [(1, "arm1"), (3, "arm2"), (5, "pooled")]:
                cell = cols[idx_group].replace("*", "")
                ci_cell = cols[idx_group + 1]
                cm = re.match(r"(\d+)\s*/\s*(\d+)\s*\(([0-9.]+)%\)", cell)
                cim = re.match(r"\[([0-9.]+)%,\s*([0-9.]+)%\]", ci_cell)
                if not cm or not cim:
                    diffs.append({"section": section_name, "metric": metric_key, "group": gname, "error": f"Unparseable cell: {cell!r} / {ci_cell!r}"})
                    continue
                rep_k, rep_n, rep_pct = int(cm.group(1)), int(cm.group(2)), float(cm.group(3))
                rep_lo, rep_hi = float(cim.group(1)), float(cim.group(2))
                exp = block_stats[gname]["metrics"][metric_key]
                if (rep_k, rep_n, rep_pct, rep_lo, rep_hi) != (
                    exp["count"], exp["n"], exp["pct"], exp["wilson_95_ci"][0], exp["wilson_95_ci"][1]
                ):
                    diffs.append({
                        "section": section_name,
                        "metric": metric_key,
                        "group": gname,
                        "reported": [rep_k, rep_n, rep_pct, [rep_lo, rep_hi]],
                        "computed": [exp["count"], exp["n"], exp["pct"], exp["wilson_95_ci"]],
                    })
            p_cell = cols[7].strip("` ")
            try:
                rep_p = float(p_cell)
            except ValueError:
                diffs.append({"section": section_name, "metric": metric_key, "error": f"Bad p cell {p_cell!r}"})
                continue
            exp_p = block_stats["fisher_exact_p"][metric_key]
            if abs(rep_p - exp_p) > 1e-6:
                diffs.append({
                    "section": section_name,
                    "metric": metric_key,
                    "field": "fisher_exact_p",
                    "reported": rep_p,
                    "computed": exp_p,
                })

    check_section("### 2A. Verdicts vs. Formalized arXiv Version", stats["vs_formalized_version"], "Section 2A (vs formalized)")
    check_section("### 2B. Verdicts vs. Live arXiv Version", stats["vs_live_arxiv"], "Section 2B (vs live)")

    # Check Section 3A ce_hits Fisher p-value
    m3a = re.search(r"(?ms)### 3A\. Breakdown by `ce_hits`.*?(?=\n###|\n##|\Z)", md_text)
    if m3a:
        pm = re.search(r"\$p\s*=\s*([0-9.]+)\$", m3a.group(0))
        if pm:
            rep_ce_p = float(pm.group(1))
            exp_ce_p = stats["arm2_ce_breakdown"]["fisher_main_p"]
            if abs(rep_ce_p - exp_ce_p) > 1e-6:
                diffs.append({
                    "section": "Section 3A (ce_hits)",
                    "field": "fisher_main_p",
                    "reported": rep_ce_p,
                    "computed": exp_ce_p,
                })

    # Check Section 3B primary subject counts against PREREGISTERED_COHORT_ARM2.json
    m3b = re.search(r"(?ms)### 3B\. Breakdown by Primary arXiv Subject.*?(?=\n---|\n##|\Z)", md_text)
    if m3b:
        reported_subjs = {}
        for line in m3b.group(0).splitlines():
            if not line.startswith("|"):
                continue
            cols = [c.strip() for c in line.strip().strip("|").split("|")]
            if len(cols) != 6 or cols[0].startswith(("Primary", "---", "**Total")):
                continue
            sm = re.match(r"`([^`]+)`", cols[0])
            subj = sm.group(1) if sm else "_unlisted"
            reported_subjs[subj] = {
                "n": int(cols[1]),
                "main": int(cols[2]),
                "minor": int(cols[3]),
            }
        exp_subjs = stats["arm2_primary_subject_breakdown"]
        if reported_subjs != exp_subjs:
            diffs.append({
                "section": "Section 3B (primary subjects)",
                "reported": reported_subjs,
                "computed": exp_subjs,
            })

    return diffs


def audit_play_a_counts(cohort1: dict) -> dict:
    """Verify Play A target counts, sanity-check coverage (152/159), and markdown consistency."""
    paperlib_root = os.path.join(ROOT, "repos", "formal-papers", "PaperLib")
    areas = ["Combinatorics", "LinearAlgebra", "NumberTheory", "GroupTheory", "Computability"]
    files_with_mega = 0
    files_with_sanity = 0
    files_without_sanity = []
    for area in areas:
        for p in sorted(glob.glob(os.path.join(paperlib_root, area, "**", "*.lean"), recursive=True)):
            txt = open(p, errors="replace").read()
            megas = re.findall(r"(?m)^megatheorem\s+([A-Za-z0-9_.\']+)", txt)
            if not megas:
                continue
            files_with_mega += 1
            sanity = bool(re.search(r"(?i)base.?case|sharpness|non.?vacuity|counterexample|example\s|private theorem base_", txt))
            if sanity:
                files_with_sanity += 1
            else:
                files_without_sanity.append(os.path.relpath(p, paperlib_root))

    play_a_targets = cohort1["play_a"]["cohort_a1_unchecked"] + cohort1["play_a"]["cohort_a2_formula_table_high_blast"]
    md_text = open(os.path.join(ROOT, "PLAY_A_MEGATHEOREM_AUDIT.md"), encoding="utf-8").read()
    row_ids = re.findall(r"(?m)^\|\s*`(A[12]-\d+)`\s*\|", md_text)
    expected_ids = [x["id"] for x in play_a_targets]

    diffs = []
    if row_ids != expected_ids:
        diffs.append({"section": "PLAY_A_MEGATHEOREM_AUDIT.md", "reported_ids": row_ids, "expected_ids": expected_ids})

    # Verify 0 sorry/axiom/ofReduceBool/trustCompiler across all 15 target files
    forbidden_hits = []
    for item in play_a_targets:
        fp = os.path.join(ROOT, "repos", "formal-papers", item["file"])
        txt = open(fp, encoding="utf-8", errors="replace").read()
        for ln_no, line in enumerate(txt.splitlines(), 1):
            if re.search(r"\bsorry\b|\baxiom\b|ofReduceBool|trustCompiler", line):
                forbidden_hits.append({"file": item["file"], "line": ln_no, "text": line.strip()})

    return {
        "paperlib_checked_out_areas": areas,
        "files_with_megatheorem": files_with_mega,
        "files_with_sanity_checks": files_with_sanity,
        "files_without_sanity_checks": len(files_without_sanity),
        "unchecked_files_list": files_without_sanity,
        "target_count": len(play_a_targets),
        "markdown_row_ids_match": row_ids == expected_ids,
        "forbidden_token_hits_in_15_files": forbidden_hits,
        "markdown_diffs": diffs,
    }


def compute_all() -> dict:
    cohort1 = json.load(open(os.path.join(ROOT, "PREREGISTERED_COHORT.json")))
    cohort2 = json.load(open(os.path.join(ROOT, "PREREGISTERED_COHORT_ARM2.json")))
    arm1_hist = json.load(open(os.path.join(ROOT, "arm1_version_history.json")))

    arm1_ids = [p["arxiv_id"] for p in cohort1["play_b"]["papers"]]
    arm2_ids = [p["arxiv_id"] for p in cohort2["papers"]]

    arm1_form_labels = []
    arm1_live_labels = []
    per_paper_arm1 = {}
    for aid in arm1_ids:
        if aid == "2601.12383":
            v_live = parse_verdict_file(os.path.join(ROOT, "play_b", "verdicts", "2601.12383.md"))
            v_form = parse_verdict_file(os.path.join(ROOT, "play_b", "verdicts", "2601.12383v1.md"))
            form_lbl = v_form["verdict_vs_formalized_version"]
            live_lbl = v_live["verdict_vs_live_arxiv"]
        else:
            v = parse_verdict_file(os.path.join(ROOT, "play_b", "verdicts", f"{aid}.md"))
            form_lbl = v["verdict_vs_formalized_version"]
            live_lbl = v["verdict_vs_live_arxiv"]
        arm1_form_labels.append(form_lbl)
        arm1_live_labels.append(live_lbl)
        per_paper_arm1[aid] = {"vs_formalized_version": form_lbl, "vs_live_arxiv": live_lbl}

    arm2_form_labels = []
    arm2_live_labels = []
    per_paper_arm2 = {}
    ce0_labels = []
    cegt0_labels = []
    subj_counter = defaultdict(lambda: {"n": 0, "main": 0, "minor": 0})
    for p in cohort2["papers"]:
        aid = p["arxiv_id"]
        v = parse_verdict_file(os.path.join(ROOT, "play_b", "verdicts", f"{aid}.md"))
        form_lbl = v["verdict_vs_formalized_version"]
        live_lbl = v["verdict_vs_live_arxiv"]
        arm2_form_labels.append(form_lbl)
        arm2_live_labels.append(live_lbl)
        per_paper_arm2[aid] = {"vs_formalized_version": form_lbl, "vs_live_arxiv": live_lbl}

        if p["ce_hits"] == 0:
            ce0_labels.append(form_lbl)
        else:
            cegt0_labels.append(form_lbl)

        primary = p["subjects"][0] if p["subjects"] else "_unlisted"
        subj_counter[primary]["n"] += 1
        if form_lbl == "GENUINE_MAIN_REFUTATION":
            subj_counter[primary]["main"] += 1
        elif form_lbl == "GENUINE_MINOR_ERRATUM":
            subj_counter[primary]["minor"] += 1

    ce0_sum = summarize_group(ce0_labels)
    cegt0_sum = summarize_group(cegt0_labels)
    ce_fisher_main = fisher_exact_two_sided(
        ce0_sum["metrics"]["GENUINE_MAIN_REFUTATION"]["count"],
        ce0_sum["n"] - ce0_sum["metrics"]["GENUINE_MAIN_REFUTATION"]["count"],
        cegt0_sum["metrics"]["GENUINE_MAIN_REFUTATION"]["count"],
        cegt0_sum["n"] - cegt0_sum["metrics"]["GENUINE_MAIN_REFUTATION"]["count"],
    )

    play_b_stats = {
        "vs_formalized_version": compare_arm1_arm2(arm1_form_labels, arm2_form_labels),
        "vs_live_arxiv": compare_arm1_arm2(arm1_live_labels, arm2_live_labels),
        "arm2_ce_breakdown": {
            "ce_hits_0": ce0_sum,
            "ce_hits_gt_0": cegt0_sum,
            "fisher_main_p": ce_fisher_main,
        },
        "arm2_primary_subject_breakdown": dict(subj_counter),
        "per_paper_arm1": per_paper_arm1,
        "per_paper_arm2": per_paper_arm2,
    }
    play_b_stats["markdown_diffs"] = diff_play_b_markdown(play_b_stats, cohort2)
    play_a_stats = audit_play_a_counts(cohort1)

    return {
        "play_b": play_b_stats,
        "play_a": play_a_stats,
        "arm1_version_parity_summary": {
            "total": arm1_hist["total_arm1"],
            "drift_count": arm1_hist["drift_count"],
            "drift_ids": [r["arxiv_id"] for r in arm1_hist["papers"] if r["version_drift_detected"]],
        },
    }


if __name__ == "__main__":
    res = compute_all()
    print(json.dumps(res, indent=2))
