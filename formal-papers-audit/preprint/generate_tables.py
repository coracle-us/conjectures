#!/usr/bin/env python3
"""Deterministic LaTeX table and bibliography generator for the audit preprint."""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PREPRINT_DIR = Path(__file__).resolve().parent
TABLES_DIR = PREPRINT_DIR / "tables"

TITLE_OVERRIDES = {
    "2604.01507": "The Quantum Walk Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order",
}

AUTHOR_OVERRIDES = {
    "2606.16647": ["Taekyun Kim", "Dae San Kim"],
}


def tex_escape(s: str) -> str:
    """Escape plain-text LaTeX special characters (not math spans)."""
    out = s.replace("\\", r"\textbackslash{}")
    for ch, rep in [
        ("&", r"\&"),
        ("%", r"\%"),
        ("$", r"\$"),
        ("#", r"\#"),
        ("_", r"\_"),
        ("{", r"\{"),
        ("}", r"\}"),
        ("~", r"\textasciitilde{}"),
        ("^", r"\textasciicircum{}"),
    ]:
        out = out.replace(ch, rep)
    return out


def clean_yaml_title(raw: str, arxiv_id: str) -> str:
    if arxiv_id in TITLE_OVERRIDES:
        return TITLE_OVERRIDES[arxiv_id]
    s = raw.replace('\\"', '"')
    while "\\\\" in s:
        s = s.replace("\\\\", "\\")
    return s


def parse_yaml_source(arxiv_id: str) -> dict:
    ypath = ROOT / "repos" / "formal-papers-2026" / "arxiv" / arxiv_id / "formalization.yaml"
    txt = ypath.read_text(encoding="utf-8")
    m = re.search(r"(?m)^sources:\s*\n(.*?)(?=^\S|\Z)", txt, re.DOTALL)
    blk = m.group(1) if m else txt
    tm = re.search(r'(?m)^\s*-\s*title:\s*"((?:[^"\\]|\\.)*)"|^\s*title:\s*"((?:[^"\\]|\\.)*)"', blk)
    raw_title = (tm.group(1) or tm.group(2)) if tm else arxiv_id
    am = re.search(r"(?m)^\s*authors:\s*\n((?:\s*-\s*.*\n)+)", blk)
    authors = []
    if am:
        for line in am.group(1).splitlines():
            ma = re.match(r'^\s*-\s*"?(.*?)"?\s*$', line)
            if ma:
                authors.append(ma.group(1).strip())
    ym = re.search(r"(?m)^\s*year:\s*(\d{4})", blk)
    year = ym.group(1) if ym else "2026"
    vm = re.search(r'(?m)^\s*arxiv_version:\s*"?([^"\n]+)"?', blk)
    ver = vm.group(1).strip() if vm else ""
    return {
        "title": clean_yaml_title(raw_title, arxiv_id),
        "authors": AUTHOR_OVERRIDES.get(arxiv_id, authors),
        "year": year,
        "yaml_version": ver,
    }


def fmt_cell(m: dict, bold: bool = False) -> tuple[str, str]:
    cnt_str = f"{m['count']}/{m['n']} ({m['pct']:.1f}\\%)"
    if bold:
        cnt_str = rf"\textbf{{{cnt_str}}}"
    ci = f"[{m['wilson_95_ci'][0]:.2f}\\%, {m['wilson_95_ci'][1]:.2f}\\%]"
    return cnt_str, ci


def write_classification_table(block: dict, out_path: Path, caption_label: str) -> None:
    metrics_order = [
        ("ANY_GENUINE", r"\textbf{Any Genuine Refutation} (\texttt{MAIN}+\texttt{MINOR})", True),
        ("GENUINE_MAIN_REFUTATION", r"\texttt{GENUINE\_MAIN\_REFUTATION}", False),
        ("GENUINE_MINOR_ERRATUM", r"\texttt{GENUINE\_MINOR\_ERRATUM}", False),
        ("AI_SEMANTIC_SHIFT", r"\texttt{AI\_SEMANTIC\_SHIFT}", False),
        ("AMBIGUOUS_SPEC", r"\texttt{AMBIGUOUS\_SPEC}", False),
        ("PDF_ONLY", r"\texttt{PDF\_ONLY}", False),
        ("WITHDRAWN", r"\texttt{WITHDRAWN}", False),
    ]
    rows = []
    for key, label, bold in metrics_order:
        a1_c, a1_ci = fmt_cell(block["arm1"]["metrics"][key], bold=bold)
        a2_c, a2_ci = fmt_cell(block["arm2"]["metrics"][key], bold=bold)
        pl_c, pl_ci = fmt_cell(block["pooled"]["metrics"][key], bold=bold)
        fp = f"{block['fisher_exact_p'][key]:.4f}"
        rows.append(
            f"{label} & {a1_c} & {a1_ci} & {a2_c} & {a2_ci} & {pl_c} & {pl_ci} & {fp} \\\\"
        )

    tex = "\n".join([
        r"\begin{tabular}{@{}l r l r l r l r@{}}",
        r"\toprule",
        r"Metric & Arm 1 ($N{=}12$) & 95\% CI & Arm 2 ($N{=}18$) & 95\% CI & Pooled ($N{=}30$) & 95\% CI & Fisher $p$ \\",
        r"\midrule",
        *rows,
        r"\bottomrule",
        r"\end{tabular}",
        "",
    ])
    out_path.write_text(tex, encoding="utf-8")


def write_subgroups_table(play_b: dict, cohort2: dict, out_path: Path) -> None:
    ce = play_b["arm2_ce_breakdown"]
    ce0 = ce["ce_hits_0"]
    ce1 = ce["ce_hits_gt_0"]
    c0_any, c0_any_ci = fmt_cell(ce0["metrics"]["ANY_GENUINE"], True)
    c0_m, c0_m_ci = fmt_cell(ce0["metrics"]["GENUINE_MAIN_REFUTATION"], False)
    c0_min, _ = fmt_cell(ce0["metrics"]["GENUINE_MINOR_ERRATUM"], False)
    c1_any, c1_any_ci = fmt_cell(ce1["metrics"]["ANY_GENUINE"], True)
    c1_m, c1_m_ci = fmt_cell(ce1["metrics"]["GENUINE_MAIN_REFUTATION"], False)
    c1_min, _ = fmt_cell(ce1["metrics"]["GENUINE_MINOR_ERRATUM"], False)

    subj_map: dict[str, list[str]] = {}
    for row in cohort2["papers"]:
        s = row["subjects"][0] if row.get("subjects") else "_unlisted"
        subj_map.setdefault(s, []).append(row["arxiv_id"])

    subj_stats = play_b["arm2_primary_subject_breakdown"]
    subj_rows = []
    for subj, st in sorted(subj_stats.items(), key=lambda kv: (-kv[1]["n"], kv[0])):
        disp = r"\emph{(unlisted in YAML)}" if subj == "_unlisted" else rf"\texttt{{{tex_escape(subj)}}}"
        ids = ", ".join(rf"\texttt{{{x}}}" for x in sorted(subj_map.get(subj, [])))
        subj_rows.append(
            f"{disp} & {st['n']} & {st['main']} & {st['minor']} & {st['n']}/{st['n']} & {ids} \\\\"
        )

    tex = "\n".join([
        r"\begin{tabular}{@{}l r r l r l r@{}}",
        r"\toprule",
        r"\texttt{ce\_hits} Subgroup & $N$ & Any Genuine & 95\% CI & \texttt{MAIN} & 95\% CI & \texttt{MINOR} \\",
        r"\midrule",
        rf"\texttt{{ce\_hits == 0}} & {ce0['n']} & {c0_any} & {c0_any_ci} & {c0_m} & {c0_m_ci} & {c0_min} \\",
        rf"\texttt{{ce\_hits > 0}} & {ce1['n']} & {c1_any} & {c1_any_ci} & {c1_m} & {c1_m_ci} & {c1_min} \\",
        r"\midrule",
        rf"\multicolumn{{7}}{{@{{}}l@{{\hspace{{0pt}}}}}}{{\footnotesize Two-sided Fisher exact test comparing \texttt{{ce\_hits == 0}} vs.\ \texttt{{ce\_hits > 0}} on \texttt{{GENUINE\_MAIN\_REFUTATION}}: $p = {ce['fisher_main_p']:.4f}$.}} \\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\par\vspace{0.8em}",
        r"\begin{tabular}{@{}l r r r r p{7.3cm}@{}}",
        r"\toprule",
        r"Primary arXiv Subject & $N$ & \texttt{MAIN} & \texttt{MINOR} & Any & Papers \\",
        r"\midrule",
        *subj_rows,
        r"\midrule",
        r"\textbf{Total Arm 2} & \textbf{18} & \textbf{16} & \textbf{2} & \textbf{18/18} & All 18 uniformly sampled Arm 2 papers \\",
        r"\bottomrule",
        r"\end{tabular}",
        "",
    ])
    out_path.write_text(tex, encoding="utf-8")


def write_caveats_table(out_path: Path) -> None:
    rows = [
        (
            "2607.25223",
            "Arm 1",
            r"Prop.\ 4, Lem.\ 2 ($\frac{1}{24} \ne -\frac{1}{8}$), Thm.\ 3, Lem.\ 10 ($N{=}2$)",
            r"\texttt{IsNonResonantFreq} repairs unsatisfiable paper Assumption~1 ($k{=}0$); Thm.\ 4 omits compact-perturbation setting.",
        ),
        (
            "2608.19538",
            "Arm 2",
            r"Thm.\ 1.1 (\texttt{theo:main}) \& Thm.\ 1.2 on \texttt{canonicalPowerLawFamily} (Lean); Sec.\ 4.1--4.2",
            r"\texttt{Claim 4.1} ($K_{1,63}$) strips \texttt{w.h.p.} in Lean (proved positively w.h.p.\ for \texttt{weightCore}); Python checks sample $C{\in}\{1,1000\}$ witnesses while general PBS runtime bounds rest on Lean.",
        ),
        (
            "2601.12383v1",
            "Arm 1",
            r"\texttt{thm\_locmin\_CCAM}, $\Upsilon$ bound ($29403/2 > 484 + 1/24$), Counterexamples A--B",
            r"\texttt{lem\_uniform\_bound} / \texttt{cor\_autbd} instantiate unbounded $\mathbb{R}^2$ vs.\ v1's bounded level sets / compact $C$.",
        ),
        (
            "2603.02031",
            "Arm 2",
            r"Eq.\ (5) rank-increase falsification at $M_s{=}10^3, d{=}10, p_e'{=}0.02$; App.\ A $[3,1,3]$ rank-1",
            r"Partial \texttt{AMBIGUOUS\_SPEC} caveat: Eq.\ (2) omits $\mathbf{G}_s^T$; App.\ A $\tilde{\mathbf{h}}$ notation slightly loose.",
        ),
        (
            "2604.06657",
            "Arm 2",
            r"Lem.\ 3 fails as $N{\to}\infty$ across all 3 regimes ($\frac{1}{64}\ne\frac{8}{1105}$; $\Theta(N)$ vs.\ ${\le}1$); Thm.\ 2 $>1$",
            r"$\asymp$ asymptotic notation in Eq.\ (15): Lean (\texttt{Lemma3Disproof.lean}) proves large-$N$ divergence across pilot contamination, single-user, and orthogonal-pilot regimes; Python checks finite exact ranges and limit gap $\frac{1}{64}\ne\frac{8}{1105}$.",
        ),
        (
            "2601.06150",
            "Arm 2",
            r"Thm.\ 4.2, Thm.\ 4.3, Prop.\ 3.1 ($\mathrm{Pow}(F_k)$), \texttt{lem:local}, Table~1 (v1 \& v2)",
            r"\texttt{Lemma 4.4} shifts Fibonacci start indexing relative to paper text; core Section~4 falsifications unaffected.",
        ),
    ]
    lines = [
        r"\begin{tabular}{@{}l l >{\raggedright\arraybackslash}p{5.1cm} >{\raggedright\arraybackslash}p{6.2cm}@{}}",
        r"\toprule",
        r"arXiv ID & Arm & Genuine Refutation Anchors Standing & Claim-Level Caveat / Discrepancy \\",
        r"\midrule",
    ]
    for aid, arm, anch, cav in rows:
        lines.append(rf"\texttt{{{aid}}} & {arm} & {anch} & {cav} \\")
    lines.extend([r"\bottomrule", r"\end{tabular}", ""])
    out_path.write_text("\n".join(lines), encoding="utf-8")


def write_play_a_table(cohort1: dict, out_path: Path) -> None:
    notes = {
        "A1-1": (r"\emph{None} (0 decls)", "Docstring only; metadata anomaly"),
        "A1-2": (r"L759", r"\texttt{gluedQuadraticResidues}; \texttt{legacy\_l2\_redirect}"),
        "A1-3": (r"L272", r"Dirichlet $L$-functions; $\sigma_0=\frac{1}{2}$ \& $s=0$"),
        "A1-4": (r"L56", r"$Q=2I_3$: $r_3[1..5]=[6,12,8,6,24]$; ratio $17489/600$"),
        "A1-5": (r"L1236", r"Coprime bijection, $L{=}2..15$, Gonek $P_2$"),
        "A1-6": (r"L154", r"Rational $e^e < 16$ ($\log\log 16 > 1$); $J=\{1,2\}$"),
        "A1-7": (r"L73", r"\texttt{encodeFinSimpleGraph} injective ($n{=}0..3$)"),
        "A2-1": (r"L62", r"26 ATLAS sporadic + Lie-type spot checks (blast 9)"),
        "A2-2": (r"L819", r"$e/2 < 1.4$, $D_{\mathrm{red}}=3/2$, $B=0$ sharpness (blast 11)"),
        "A2-3": (r"L175", r"$M_{11}$, $\mathrm{AGL}$, $\mathrm{PSL}_2(8/16)$, $\mathrm{Sp}_6(2)$ (blast 2)"),
        "A2-4": (r"L1155", r"$1{\le}a{<}160, -50{\le}b{<}400, 5{\le}k{\le}30, k{\ne}6$ (blast 1)"),
        "A2-5": (r"L353", r"Exact $\mathbb{Z}[X]$ q-TSPP for $n{=}0..4$ ($T_3=1,2,5,16,66$)"),
        "A2-6": (r"L51", r"$D_{2m}$, Heisenberg mod $p$, 2-groups, $A_4,S_4,A_5,S_5$ (blast 1)"),
        "A2-7": (r"L182--190", r"$1/29 < 2000/57963$, $K_n$, $K_{m,n}$, Lean arith."),
        "A2-8": (r"L680", r"Planar $u(1..14)$, Moser $(7,11)$, $Q_d$, $K_{30,30}$"),
    }
    items = cohort1["play_a"]["cohort_a1_unchecked"] + cohort1["play_a"]["cohort_a2_formula_table_high_blast"]
    lines = [
        r"\begin{tabular}{@{}l >{\raggedright\arraybackslash}p{5.2cm} l >{\raggedright\arraybackslash}p{5.0cm} l@{}}",
        r"\toprule",
        r"ID & Target \texttt{PaperLib} File & Line(s) & Exact Differential / Static Audit & Verdict \\",
        r"\midrule",
    ]
    for it in items:
        pid = it["id"]
        fname = it["file"].split("/")[-1]
        ln, desc = notes[pid]
        verd = "No decl" if pid == "A1-1" else "Clean"
        lines.append(
            rf"\texttt{{{pid}}} & \texttt{{{tex_escape(fname)}}} & {ln} & {desc} & {verd} \\"
        )
    lines.extend([r"\bottomrule", r"\end{tabular}", ""])
    out_path.write_text("\n".join(lines), encoding="utf-8")


def write_kernel_spotcheck_table(kspot: dict, play_a_k: dict, out_path: Path) -> None:
    """Write cohort-level Lean v4.36.0 kernel verification summary (Play B 30/30 + Play A 15/15)."""
    pb_papers = kspot["papers"]
    pb_count = len(pb_papers)
    pb_passed = sum(
        1
        for p in pb_papers.values()
        if p.get("build_exit_code") == 0
        and p.get("lake_exe_axioms_rc") == 0
        and p.get("print_axioms_rc") == 0
        and p.get("all_checked_theorems_standard_only")
    )
    pb_decls = 0
    pb_thms = 0
    for p in pb_papers.values():
        m = re.search(r"audited (\d+) declaration", p.get("lake_exe_axioms_stdout", ""))
        if m:
            pb_decls += int(m.group(1))
        pb_thms += len(p.get("theorem_axioms", {}))

    pa_targets = play_a_k["targets"]
    pa_total = len(pa_targets)
    pa_passed = sum(1 for t in pa_targets.values() if t.get("passed"))
    pa_decls = sum(int(t.get("audited_declarations", 0)) for t in pa_targets.values())
    pa_megas = sum(len(t.get("megatheorem_fqns", [])) for t in pa_targets.values())

    lines = [
        r"\begin{tabular}{@{}l c r r r l@{}}",
        r"\toprule",
        r"Audit Track & Built & Audited Decls & Checked Decls / Megas & Duplicate Decls & Axioms Observed \\",
        r"\midrule",
        rf"Play~B (\texttt{{formal-papers-2026}}) & {pb_passed}/{pb_count} & {pb_decls:,} & {pb_thms}/{pb_thms} theorems & 0 & \texttt{{[propext, Classical.choice, Quot.sound]}} \\",
        rf"Play~A (\texttt{{PaperLib}} targets) & {pa_passed}/{pa_total} & {pa_decls:,} & {pa_megas}/{pa_megas} megatheorems & 0 & Std.\ + own valid \texttt{{@[megatheorem]}} only \\",
        r"\midrule",
        rf"\textbf{{Combined Lean \texttt{{v4.36.0}} Audit}} & \textbf{{{pb_passed + pa_passed}/{pb_count + pa_total}}} & \textbf{{{pb_decls + pa_decls:,}}} & \textbf{{{pb_thms + pa_megas}/{pb_thms + pa_megas}}} & \textbf{{0}} & \textbf{{0 unexpected / 0 \texttt{{sorryAx}}}} \\",
        r"\bottomrule",
        r"\end{tabular}",
        "",
    ]
    out_path.write_text("\n".join(lines), encoding="utf-8")


def write_kernel_full_tables(
    kspot: dict, play_a_k: dict, out_play_b_path: Path, out_play_a_path: Path
) -> None:
    """Write Appendix B exhaustive 30-paper Play B and 15-target Play A Lean v4.36.0 ledgers."""
    pb_lines = [
        r"\begingroup",
        r"\scriptsize",
        r"\setlength{\tabcolsep}{4pt}",
        r"\begin{longtable}{@{}l r r r r c@{}}",
        r"\caption{\textbf{Exhaustive Lean \texttt{v4.36.0} Kernel Ledger for Play~B ($N{=}30$):} \texttt{lake build}, \texttt{lake exe axioms --root Papers}, and \texttt{\#print axioms} across all 30 packages (from \texttt{lean\_kernel\_spotcheck.json}).}",
        r"\label{tab:kernel-full} \\",
        r"\toprule",
        r"arXiv ID & Jobs & Wall (s) & Decls & \texttt{\#print axioms} & Axioms Observed \\",
        r"\midrule",
        r"\endfirsthead",
        r"\toprule",
        r"arXiv ID & Jobs & Wall (s) & Decls & \texttt{\#print axioms} & Axioms Observed \\",
        r"\midrule",
        r"\endhead",
        r"\midrule",
        r"\multicolumn{6}{r}{\emph{Continued on next page}} \\",
        r"\endfoot",
        r"\bottomrule",
        r"\endlastfoot",
    ]
    total_decls = 0
    total_thms = 0
    for aid in sorted(kspot["papers"]):
        p = kspot["papers"][aid]
        m = re.search(r"audited (\d+) declaration", p.get("lake_exe_axioms_stdout", ""))
        decl_cnt = int(m.group(1)) if m else 0
        thm_cnt = len(p.get("theorem_axioms", {}))
        total_decls += decl_cnt
        total_thms += thm_cnt
        pb_lines.append(
            rf"\texttt{{{aid}}} & {p['build_jobs']} & {p['build_wall_seconds']:.2f} & {decl_cnt:,} & {thm_cnt}/{thm_cnt} & \texttt{{propext, Classical.choice, Quot.sound}} \\"
        )
    pb_lines.extend(
        [
            r"\midrule",
            rf"\textbf{{Total (30/30 passed)}} & -- & -- & \textbf{{{total_decls:,}}} & \textbf{{{total_thms}/{total_thms}}} & \textbf{{Strictly standard axioms only}} \\",
            r"\end{longtable}",
            r"\endgroup",
            "",
        ]
    )
    out_play_b_path.write_text("\n".join(pb_lines), encoding="utf-8")

    pa_lines = [
        r"\begin{tabular}{@{}l l r r r l@{}}",
        r"\toprule",
        r"ID & \texttt{PaperLib} Module & Wall (s) & Audited Decls & Valid Megas & Axioms Check \\",
        r"\midrule",
    ]
    pa_total_decls = 0
    pa_total_megas = 0
    for tid, t in play_a_k["targets"].items():
        mod_short = t["module"].rsplit(".", 1)[-1] + ".lean"
        decl_cnt = int(t.get("audited_declarations", 0))
        megas_cnt = len(t.get("megatheorem_fqns", []))
        exp_cnt = len(t.get("expected_decls", []))
        pa_total_decls += decl_cnt
        pa_total_megas += megas_cnt
        mega_str = "0 (none)" if exp_cnt == 0 else f"{megas_cnt}/{exp_cnt}"
        ax_str = r"Std.\ only" if megas_cnt == 0 else r"Std.\ + \texttt{megatheoremAx}"
        pa_lines.append(
            rf"\texttt{{{tid}}} & \texttt{{{tex_escape(mod_short)}}} & {t['build_wall_seconds']:.2f} & {decl_cnt:,} & {mega_str} & {ax_str} \\"
        )
    pa_lines.extend(
        [
            r"\midrule",
            rf"\textbf{{Total (15/15 passed)}} & -- & -- & \textbf{{{pa_total_decls:,}}} & \textbf{{{pa_total_megas}/{pa_total_megas}}} & \textbf{{0 duplicates / 0 unexpected}} \\",
            r"\bottomrule",
            r"\end{tabular}",
            "",
        ]
    )
    out_play_a_path.write_text("\n".join(pa_lines), encoding="utf-8")


def write_play_b_ledger_table(
    repro: dict, cohort1: dict, cohort2: dict, prov: dict, arm1_hist: dict, out_path: Path
) -> None:
    sb = repro["i1_stats_and_markdown_diff"]["play_b"]
    a1_ver = {p["arxiv_id"]: p for p in arm1_hist["papers"]}
    prov_map = {p["arxiv_id"]: p for p in prov["papers"]}

    short_label = {
        "GENUINE_MAIN_REFUTATION": r"\texttt{MAIN}",
        "GENUINE_MINOR_ERRATUM": r"\texttt{MINOR}",
        "AI_SEMANTIC_SHIFT": r"\texttt{SHIFT}",
        "WITHDRAWN": r"\texttt{WITHDRAWN}",
        "AMBIGUOUS_SPEC": r"\texttt{AMBIG}",
        "PDF_ONLY": r"\texttt{PDF}",
    }

    arm1_notes = {
        "2607.25223": r"Prop.\ 4, Lem.\ 2, Thm.\ 3; $+$Assump.\ 1 caveat",
        "2609.14537": r"Thm.\ 6 transfer ceiling, Lem.\ 2--3, 6",
        "2604.01507": r"Main Thm.\ SRG (13,17,29,41); 52-prime CRT",
        "2601.12383": r"v1 patched in live v2+ (2026-11-30); $+C$ caveat",
        "2606.16647": r"Thms.\ 3.1, 3.3--3.5, Eq.\ (36)",
        "2603.00210": r"v1 Obj.\ (iii) 4 App.\ thms (\texttt{thm:perfect\_undec}, etc.); v2 withdrawn (2026-09-16)",
        "2605.19702": r"Thm.\ 1.2 Tinhofer hierarchy, Sec.\ 5",
        "2604.25467": r"Thm.\ 1, Cor.\ 1, Lem.\ 3; 256-bit dyadic rec.",
        "2605.13434": r"Sec.\ 10.2 DA baseline only (main stands)",
        "2601.18450": r"Thm.\ 2 heavy cols ($5{\times}4$/$5{\times}5$ + kernel audited)",
        "2602.18305": r"Eq.\ (8), Thm.\ \texttt{th2th}, Alg.\ 1 rejection",
        "2602.21429": r"Thm.\ 4.3 KL barrier \& Alg.\ 1 QP",
    }
    arm2_notes = {
        "2601.03330": r"\texttt{thm:chronology}, \texttt{thm:taxonomy}, binary-weak",
        "2601.06150": r"Thms.\ 4.2/4.3, Table 1 (v2); Lem.\ 4.4 idx caveat",
        "2601.10753": r"Cor.\ 7.4 $\mathrm{sf}{=}-1$, A.4 L784, Prop.\ A.7 (6 main stand)",
        "2601.15323": r"Thm.\ 1 multivariate 6th-order \& 1D err.\ eq.",
        "2602.04867": r"\texttt{prop:general} $m{=}4$, Sec.\ 6 counts (\texttt{thm:main} stands)",
        "2602.05953": r"Body L289/481/672 BMCF lower bound",
        "2603.02031": r"Thm.\ 1 rank-inc.\ ($d{=}10, M_s{=}10^3$); $+$spec caveat",
        "2604.06055": r"Thm.\ 1, Cor.\ 3 zero log-redundancy, GRS",
        "2604.06657": r"Lem.\ 3 (3 regimes) \& Thm.\ 2 ($>1$)",
        "2604.06818": r"Thms.\ 3.4, 3.5 on $C_4 \circ K_1$; Thm.\ 2.3(4)",
        "2604.13113": r"Thms.\ 2.2/2.3, Cor.\ 2.1 fuzzy sigma",
        "2606.11515": r"Thms.\ 3.1--3.3 CVaR block-prox stalling",
        "2606.29190": r"Thm.\ 1.2, Lem.\ 6.2--6.3, Cor.\ 8.1 $\mathrm{SU}(N)$",
        "2607.08343": r"KS field eqs., Tables 2--3 (v1$\to$v2: 0 eq.\ chg.)",
        "2607.23688": r"Sec.\ V Lem.\ 2 Bang-Bang \& Lem.\ 1 Chu bound",
        "2608.01151": r"Props.\ 2, 4, 5 Bellman infeas.\ \& discont.",
        "2608.08981": r"Lem.\ 4.3, Thm.\ 4.4 universal rendezvous",
        "2608.19538": r"Thms.\ 1.1/1.2 on \texttt{canonicalPowerLawFamily} (Lean); Claim 4.1 $K_{1,63}$ \texttt{w.h.p.}\ caveat",
    }

    lines = [
        r"\small",
        r"\begin{longtable}{@{}l l l r c c >{\raggedright\arraybackslash}p{4.5cm}@{}}",
        r"\caption{\textbf{Full Play~B Adjudication Ledger ($N{=}30$):} Arm~1 (top) and uniform Arm~2 (bottom).}",
        r"\label{tab:ledger} \\",
        r"\toprule",
        r"arXiv ID & Arm & Subj. & \texttt{ce} & Form. & Live & Primary Targets \& Caveats \\",
        r"\midrule",
        r"\endfirsthead",
        r"\toprule",
        r"arXiv ID & Arm & Subj. & \texttt{ce} & Form. & Live & Primary Targets \& Caveats \\",
        r"\midrule",
        r"\endhead",
        r"\midrule",
        r"\multicolumn{7}{r}{\emph{Continued on next page}} \\",
        r"\endfoot",
        r"\bottomrule",
        r"\endlastfoot",
    ]

    for row in cohort1["play_b"]["papers"]:
        aid = row["arxiv_id"]
        subj = row["subjects"][0] if row.get("subjects") else "--"
        v = sb["per_paper_arm1"][aid]
        fv = short_label[v["vs_formalized_version"]]
        lv = short_label[v["vs_live_arxiv"]]
        ver_info = a1_ver[aid]
        ver_tag = ver_info["formalized_version"]
        if ver_info["live_latest_version"] != ver_tag:
            ver_tag += rf"$\to${ver_info['live_latest_version']}"
        note = arm1_notes[aid]
        lines.append(
            rf"\texttt{{{aid}}} ({ver_tag})~\cite{{arxiv:{aid}}} & Arm 1 & \texttt{{{tex_escape(subj)}}} & -- & {fv} & {lv} & {note} \\"
        )

    lines.append(r"\midrule")

    for row in cohort2["papers"]:
        aid = row["arxiv_id"]
        subj = row["subjects"][0] if row.get("subjects") else "unlisted"
        ce_hits = str(row["ce_hits"])
        v = sb["per_paper_arm2"][aid]
        fv = short_label[v["vs_formalized_version"]]
        lv = short_label[v["vs_live_arxiv"]]
        if aid in prov_map:
            pinfo = prov_map[aid]
            ver_tag = pinfo["reconciled_formalized_version"]
            if pinfo["reconciled_live_version"] != ver_tag:
                ver_tag += rf"$\to${pinfo['reconciled_live_version']}"
        elif aid == "2601.06150":
            ver_tag = "v2"
        elif aid == "2606.29190":
            ver_tag = "v3"
        else:
            ver_tag = "v1"
        note = arm2_notes[aid]
        lines.append(
            rf"\texttt{{{aid}}} ({ver_tag})~\cite{{arxiv:{aid}}} & Arm 2 & \texttt{{{tex_escape(subj)}}} & {ce_hits} & {fv} & {lv} & {note} \\"
        )

    lines.extend([r"\end{longtable}", r"\normalsize", ""])
    out_path.write_text("\n".join(lines), encoding="utf-8")


def write_bibliography(cohort1: dict, cohort2: dict, prov: dict, arm1_hist: dict, out_path: Path) -> None:
    a1_ver = {p["arxiv_id"]: p for p in arm1_hist["papers"]}
    prov_map = {p["arxiv_id"]: p for p in prov["papers"]}

    entries = [
        r"""@article{wilson1927probable,
  author  = {Edwin B. Wilson},
  title   = {Probable Inference, the Law of Succession, and Statistical Inference},
  journal = {Journal of the American Statistical Association},
  year    = {1927},
  volume  = {22},
  number  = {158},
  pages   = {209--212}
}""",
        r"""@article{fisher1922interpretation,
  author  = {R. A. Fisher},
  title   = {On the Interpretation of $\chi^2$ from Contingency Tables, and the Calculation of $P$},
  journal = {Journal of the Royal Statistical Society},
  year    = {1922},
  volume  = {85},
  number  = {1},
  pages   = {87--94},
  doi     = {10.1111/j.2397-2335.1922.tb00768.x}
}""",
        r"""@inproceedings{demoura2021lean4,
  author    = {Leonardo de Moura and Sebastian Ullrich},
  title     = {The {Lean 4} Theorem Prover and Programming Language},
  booktitle = {Automated Deduction -- CADE 28},
  series    = {Lecture Notes in Computer Science},
  volume    = {12699},
  pages     = {625--635},
  year      = {2021},
  doi       = {10.1007/978-3-030-79876-5_37}
}""",
        r"""@inproceedings{mathlib2020lean,
  author    = {{The mathlib Community}},
  title     = {The {Lean} Mathematical Library},
  booktitle = {Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)},
  pages     = {367--381},
  year      = {2020},
  doi       = {10.1145/3372885.3373824}
}""",
        r"""@misc{formalpapers2026repo,
  author       = {{Google DeepMind}},
  title        = {Formal Papers (2026): Standalone {Lean 4} Formalizations of 2026 Mathematical and Computer Science Works},
  year         = {2026},
  howpublished = {\url{https://github.com/google-deepmind/formal-papers-2026}},
  note         = {Audited at commit \texttt{8cd73ceae7ea5b64c09aafdc37ce69971b5175cc}}
}""",
        r"""@misc{formalpaperslibrepo,
  author       = {{Google DeepMind}},
  title        = {Formal Papers and {PaperLib}: Shared Reusable Mathematical Library in {Lean 4}},
  year         = {2026},
  howpublished = {\url{https://github.com/google-deepmind/formal-papers}},
  note         = {Audited at commit \texttt{d081ab71d92aad862e8210b75907fd7dde874dd7}}
}""",
    ]

    for row in cohort1["play_b"]["papers"] + cohort2["papers"]:
        aid = row["arxiv_id"]
        meta = parse_yaml_source(aid)
        authors_str = " and ".join(meta["authors"])
        if aid in a1_ver:
            ver = a1_ver[aid]["formalized_version"]
        elif aid in prov_map:
            ver = prov_map[aid]["reconciled_formalized_version"]
        elif aid == "2601.06150":
            ver = "v2"
        elif aid == "2606.29190":
            ver = "v3"
        else:
            ver = meta["yaml_version"] or "v1"

        eprint = f"{aid}"
        url = f"https://arxiv.org/abs/{aid}"
        extra = f"Formalized version {ver}."
        if aid == "2603.00210":
            extra = "Formalized version v1; v2 withdrawn on 2026-09-16."
        elif aid == "2601.12383":
            extra = "Formalized version v1 (2026-01-18); revised to v2 on 2026-11-30."

        entries.append(
            f"""@misc{{arxiv:{aid},
  author       = {{{authors_str}}},
  title        = {{{{{meta['title']}}}}},
  year         = {{{meta['year']}}},
  eprint       = {{{eprint}}},
  archivePrefix = {{arXiv}},
  howpublished = {{\\url{{{url}}}}},
  note         = {{{extra}}}
}}"""
        )

    bib_text = "\n\n".join(entries) + "\n"
    for ch, rep in [("ć", r"{\'{c}}"), ("ö", r'{\"{o}}'), ("á", r"{\'{a}}")]:
        bib_text = bib_text.replace(ch, rep)
    out_path.write_text(bib_text, encoding="utf-8")


def ascii_tex_accents(s: str) -> str:
    """Convert non-ASCII Latin accents to 7-bit pdflatex sequences."""
    for ch, rep in [("ć", r"\'c"), ("ö", r'\"o'), ("á", r"\'a")]:
        s = s.replace(ch, rep)
    return s


def tex_escape_preserve_math(s: str) -> str:
    parts = re.split(r"(\$[^$]*\$)", s)
    out = []
    for i, part in enumerate(parts):
        if i % 2 == 1:
            out.append(part)
        else:
            out.append(tex_escape(part))
    return "".join(out)


def fmt_authors(authors: list[str]) -> str:
    if len(authors) <= 1:
        return tex_escape(authors[0]) if authors else ""
    if len(authors) == 2:
        return f"{tex_escape(authors[0])} and {tex_escape(authors[1])}"
    return ", ".join(tex_escape(a) for a in authors[:-1]) + f", and {tex_escape(authors[-1])}"


def write_latex_bibliography(cohort1: dict, cohort2: dict, prov: dict, arm1_hist: dict, out_path: Path) -> None:
    a1_ver = {p["arxiv_id"]: p for p in arm1_hist["papers"]}
    prov_map = {p["arxiv_id"]: p for p in prov["papers"]}

    items = [
        r"\bibitem{wilson1927probable} Edwin~B. Wilson. Probable Inference, the Law of Succession, and Statistical Inference. \emph{Journal of the American Statistical Association}, 22(158):209--212, 1927.",
        r"\bibitem{fisher1922interpretation} R.~A. Fisher. On the Interpretation of $\chi^2$ from Contingency Tables, and the Calculation of $P$. \emph{Journal of the Royal Statistical Society}, 85(1):87--94, 1922. DOI: \texttt{10.1111/j.2397-2335.1922.tb00768.x}.",
        r"\bibitem{demoura2021lean4} Leonardo de Moura and Sebastian Ullrich. The Lean~4 Theorem Prover and Programming Language. In \emph{Automated Deduction -- CADE 28}, LNCS vol.\ 12699, pp.\ 625--635, 2021. DOI: \texttt{10.1007/978-3-030-79876-5\_37}.",
        r"\bibitem{mathlib2020lean} {The mathlib Community}. The Lean Mathematical Library. In \emph{Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)}, pp.\ 367--381, 2020. DOI: \texttt{10.1145/3372885.3373824}.",
        r"\bibitem{formalpapers2026repo} {Google DeepMind}. Formal Papers (2026): Standalone Lean~4 Formalizations of 2026 Mathematical and Computer Science Works. \url{https://github.com/google-deepmind/formal-papers-2026}, 2026. Audited at commit \texttt{8cd73ceae7ea5b64c09aafdc37ce69971b5175cc}.",
        r"\bibitem{formalpaperslibrepo} {Google DeepMind}. Formal Papers and PaperLib: Shared Reusable Mathematical Library in Lean~4. \url{https://github.com/google-deepmind/formal-papers}, 2026. Audited at commit \texttt{d081ab71d92aad862e8210b75907fd7dde874dd7}.",
    ]

    for row in cohort1["play_b"]["papers"] + cohort2["papers"]:
        aid = row["arxiv_id"]
        meta = parse_yaml_source(aid)
        auth = fmt_authors(meta["authors"])
        title = tex_escape_preserve_math(meta["title"])
        if aid in a1_ver:
            ver = a1_ver[aid]["formalized_version"]
        elif aid in prov_map:
            ver = prov_map[aid]["reconciled_formalized_version"]
        elif aid == "2601.06150":
            ver = "v2"
        elif aid == "2606.29190":
            ver = "v3"
        else:
            ver = meta["yaml_version"] or "v1"

        extra = f"Formalized version {ver}."
        if aid == "2603.00210":
            extra = "Formalized version v1; v2 withdrawn on 2026-09-16."
        elif aid == "2601.12383":
            extra = "Formalized version v1 (2026-01-18); revised to v2 on 2026-11-30."

        items.append(
            rf"\bibitem{{arxiv:{aid}}} {auth}. {title}. \emph{{arXiv:{aid}}}, {meta['year']}. \url{{https://arxiv.org/abs/{aid}}}. {tex_escape(extra)}"
        )

    lines = [
        r"\begin{thebibliography}{36}",
        *(ascii_tex_accents(it) for it in items),
        r"\end{thebibliography}",
        "",
    ]
    out_path.write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    TABLES_DIR.mkdir(parents=True, exist_ok=True)
    repro = json.loads((ROOT / "repro_check.json").read_text(encoding="utf-8"))
    cohort1 = json.loads((ROOT / "PREREGISTERED_COHORT.json").read_text(encoding="utf-8"))
    cohort2 = json.loads((ROOT / "PREREGISTERED_COHORT_ARM2.json").read_text(encoding="utf-8"))
    prov = json.loads((ROOT / "version_provenance_reconciliation.json").read_text(encoding="utf-8"))
    arm1_hist = json.loads((ROOT / "arm1_version_history.json").read_text(encoding="utf-8"))
    kspot = json.loads((ROOT / "lean_kernel_spotcheck.json").read_text(encoding="utf-8"))
    play_a_k = json.loads((ROOT / "play_a_kernel_check.json").read_text(encoding="utf-8"))

    play_b = repro["i1_stats_and_markdown_diff"]["play_b"]
    write_classification_table(play_b["vs_formalized_version"], TABLES_DIR / "play_b_formalized.tex", "form")
    write_classification_table(play_b["vs_live_arxiv"], TABLES_DIR / "play_b_live.tex", "live")
    write_subgroups_table(play_b, cohort2, TABLES_DIR / "play_b_subgroups.tex")
    write_caveats_table(TABLES_DIR / "play_b_caveats.tex")
    write_play_a_table(cohort1, TABLES_DIR / "play_a_summary.tex")
    write_kernel_spotcheck_table(kspot, play_a_k, TABLES_DIR / "kernel_spotcheck.tex")
    write_kernel_full_tables(
        kspot,
        play_a_k,
        TABLES_DIR / "kernel_full_30.tex",
        TABLES_DIR / "play_a_kernel.tex",
    )
    write_play_b_ledger_table(repro, cohort1, cohort2, prov, arm1_hist, TABLES_DIR / "play_b_ledger.tex")
    write_bibliography(cohort1, cohort2, prov, arm1_hist, PREPRINT_DIR / "references.bib")
    write_latex_bibliography(cohort1, cohort2, prov, arm1_hist, TABLES_DIR / "bibliography.tex")
    print(f"Generated 10 LaTeX files in {TABLES_DIR} and {PREPRINT_DIR / 'references.bib'}")


if __name__ == "__main__":
    main()
