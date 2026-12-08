#!/usr/bin/env python3
"""
Phase 1 Recon for google-deepmind/formal-papers:
  Play A: Megatheorem blast-radius & red-team falsifiability shortlist
  Play B: 2026 Refuted Key Results & Counterexample definition-fidelity triage
"""

import glob
import json
import os
import re
from collections import Counter, defaultdict

ROOT = os.path.dirname(os.path.abspath(__file__))
REPOS = os.path.join(ROOT, "repos")
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

STRONGHOLD_SUBJECTS = {
    "math.CO", "math.RA", "math.NT", "math.GR",
    "cs.DM", "cs.CC", "math.OC", "math.AC", "math.LO"
}


def parse_yaml_light(text: str) -> dict:
    """Lightweight stdlib parser for formalization.yaml v0.4 fields we need."""
    res = {
        "name": "",
        "title": "",
        "arxiv": "",
        "license": "",
        "subjects": [],
        "axioms": [],
        "sorry_count": None,
        "divergences": "",
        "review_status": "",
    }
    m = re.search(r'(?m)^\s*name:\s*"?([^"\n]+)"?', text)
    if m:
        res["name"] = m.group(1).strip()
    m = re.search(r'(?m)^\s*-\s*title:\s*"?(.*?)"?\s*$', text)
    if m:
        res["title"] = m.group(1).strip()
    m = re.search(r'(?m)^\s*arxiv:\s*"?([0-9]+\.[0-9]+)"?', text)
    if m:
        res["arxiv"] = m.group(1).strip()
    m = re.search(r'(?m)^\s*license:\s*"?([^"\n]+)"?', text)
    if m:
        res["license"] = m.group(1).strip()

    # classification.arxiv list
    cm = re.search(r'(?m)^classification:\s*\n\s*arxiv:\s*\n((?:\s+-\s+.*\n)*)', text)
    if cm:
        for line in cm.group(1).splitlines():
            s = line.strip()
            if s.startswith("- "):
                res["subjects"].append(s[2:].strip().strip('"\''))

    # status block
    sm = re.search(r'(?ms)^status:\s*\n(.*?)(?=^\S|\Z)', text)
    if sm:
        block = sm.group(1)
        am = re.search(r'(?m)^\s*axioms:\s*\n((?:\s+-\s+.*\n)*)', block)
        if am:
            for line in am.group(1).splitlines():
                s = line.strip()
                if s.startswith("- "):
                    res["axioms"].append(s[2:].strip().strip('"\''))
        sc = re.search(r'(?m)^\s*sorry_count:\s*(\d+)', block)
        if sc:
            res["sorry_count"] = int(sc.group(1))

    # fidelity.divergences
    dm = re.search(r'(?ms)^fidelity:\s*\n\s*divergences:\s*"?(.*?)"?\s*$', text)
    if dm:
        res["divergences"] = dm.group(1).strip()

    # review.status
    rm = re.search(r'(?ms)^review:\s*\n\s*status:\s*"?([^"\n]+)"?', text)
    if rm:
        res["review_status"] = rm.group(1).strip()

    return res


def load_open_prs() -> list:
    pr_path = os.path.join(ROOT, "open_prs.json")
    if not os.path.exists(pr_path):
        return []
    try:
        data = json.load(open(pr_path))
        if isinstance(data, list):
            return data
    except Exception:
        pass
    return []


def parse_megatheorems_in_paperlib():
    """Scan checked-out PaperLib areas for `megatheorem` declarations."""
    paperlib_root = os.path.join(REPOS, "formal-papers", "PaperLib")
    areas = ["Combinatorics", "LinearAlgebra", "NumberTheory", "GroupTheory", "Computability"]
    decls = []
    for area in areas:
        area_dir = os.path.join(paperlib_root, area)
        if not os.path.isdir(area_dir):
            continue
        for path in sorted(glob.glob(os.path.join(area_dir, "**", "*.lean"), recursive=True)):
            rel = os.path.relpath(path, os.path.join(REPOS, "formal-papers"))
            lines = open(path, errors="replace").read().splitlines()
            ns_stack = []
            for idx, line in enumerate(lines):
                stripped = line.strip()
                # Track naive namespace stack (good enough for PaperLib modules)
                ns_m = re.match(r'^namespace\s+([A-Za-z0-9_.]+)', stripped)
                if ns_m:
                    ns_stack.append(ns_m.group(1))
                    continue
                end_m = re.match(r'^end\s+([A-Za-z0-9_.]+)', stripped)
                if end_m and ns_stack:
                    if ns_stack[-1] == end_m.group(1) or ns_stack[-1].endswith("." + end_m.group(1)):
                        ns_stack.pop()
                    continue

                mg_m = re.match(r'^megatheorem\s+([A-Za-z0-9_.\']+)(.*)', stripped)
                if not mg_m:
                    continue
                short_name = mg_m.group(1)
                # Extract docstring immediately above
                doc_lines = []
                j = idx - 1
                while j >= 0 and (lines[j].strip() == "" or lines[j].strip().startswith("@[") or lines[j].strip().startswith("--")):
                    j -= 1
                if j >= 0 and lines[j].strip().endswith("-/"):
                    k = j
                    while k >= 0 and "/--" not in lines[k] and "/-!" not in lines[k]:
                        k -= 1
                    if k >= 0:
                        doc_lines = lines[k:j+1]
                docstring = "\n".join(doc_lines).strip()

                # Extract signature until `:=` or `where` or blank line after `:`
                sig_lines = [line]
                k = idx + 1
                while k < len(lines) and k < idx + 35:
                    nxt = lines[k]
                    if re.match(r'^\s*:=\s*', nxt) or nxt.strip().endswith(":="):
                        # include up to `:=` without body
                        before = nxt.split(":=")[0].rstrip()
                        if before:
                            sig_lines.append(before)
                        break
                    if nxt.strip() == "" and any(":" in s for s in sig_lines):
                        break
                    sig_lines.append(nxt)
                    if ":=" in nxt and not nxt.strip().startswith("--"):
                        sig_lines[-1] = nxt.split(":=")[0].rstrip()
                        break
                    k += 1
                signature = "\n".join(sig_lines).strip()

                full_ns = ".".join(ns_stack)
                full_name = f"{full_ns}.{short_name}" if full_ns else short_name
                decls.append({
                    "area": area,
                    "file": rel,
                    "line": idx + 1,
                    "short_name": short_name,
                    "full_name": full_name,
                    "docstring": docstring,
                    "signature": signature,
                })
    return decls


def score_red_team_megatheorem(d: dict, blast_count: int, open_pr_text: str) -> tuple:
    """Heuristic red-team falsifiability score + hypothesized attack vectors."""
    sig = d["signature"]
    name = d["short_name"]
    full = d["full_name"]
    doc = d["docstring"]
    flags = []
    score = 0

    # Check if claimed by open PR
    claimed = False
    if name.lower() in open_pr_text or full.lower() in open_pr_text:
        claimed = True

    # Blast radius bonus
    if blast_count > 0:
        score += min(30, blast_count * 5)
        flags.append(f"blast_radius={blast_count}")

    # Deprioritize pure famous open conjectures / deep analytic number theory unless tiny guard missing
    famous_open = any(k in name.lower() for k in [
        "riemannhypothesis", "re_eq_half", "bourgain", "maynard", "mordelllang",
        "gross_zagier", "hilbert_level", "serre_modularity", "coleman_edixhoven"
    ])
    if famous_open:
        score -= 25
        flags.append("famous_open_or_deep_arithmetic")

    # 1. Missing positivity / size guards on Nat / Int / Real
    nat_vars = re.findall(r'[\(\{]([a-zA-Z_][a-zA-Z0-9_\s]*)\s*:\s*ℕ[\)\}]', sig)
    if nat_vars:
        # Check if there's an explicit bound or NeZero
        if not re.search(r'(?:0\s*<|1\s*≤|2\s*≤|3\s*≤|NeZero|≠\s*0|PNat|ℕ\+)', sig):
            score += 18
            flags.append("unconstrained_Nat_param(n=0,1_risk)")
        elif not re.search(r'(?:2\s*≤|3\s*≤|1\s*<)', sig):
            score += 6
            flags.append("weak_Nat_lower_bound(n=1_risk)")

    # 2. Nat subtraction / division totalization traps
    if re.search(r'\b[a-zA-Z0-9_]+\s*-\s*[a-zA-Z0-9_]+', sig) and "ℕ" in sig:
        score += 12
        flags.append("Nat_sub_truncation_risk")
    if "/" in sig and ("ℕ" in sig or "ℝ" in sig or "ℂ" in sig):
        score += 8
        flags.append("division_by_zero_totalization_risk")

    # 3. Graph / Finset / Matrix / Group missing non-emptiness or connectedness
    if "SimpleGraph" in sig:
        if not re.search(r'Nonempty\s+V|Fintype\.card|IsConnected|Preconnected|Connected', sig):
            score += 15
            flags.append("SimpleGraph_empty_or_disconnected_risk")
        score += 10
        flags.append("combinatorial_testable")
    if "Finset" in sig and not re.search(r'Nonempty|\.Nonempty', sig):
        score += 10
        flags.append("Finset_empty_risk")
    if "Matrix" in sig:
        score += 12
        flags.append("Matrix_testable(zero_or_1x1_risk)")
    if re.search(r'\bGroup\b|\bPerm\b|\bSimpleGroup\b|\bMulAction\b', sig):
        score += 10
        flags.append("Group_testable(trivial_or_small_group)")

    # 4. Ring / Field missing CharZero / IsDomain / Nontrivial
    if re.search(r'\[(Comm)?Ring\s+([A-Za-z]+)\]', sig):
        if not re.search(r'Nontrivial|IsDomain|CharZero|Field', sig):
            score += 14
            flags.append("Ring_missing_Nontrivial_or_IsDomain")
    if re.search(r'\[Field\s+([A-Za-z]+)\]', sig) and not re.search(r'CharZero|char|ringChar|Fintype', sig):
        score += 8
        flags.append("Field_char2_or_finite_risk")

    # 5. Concrete numeric inequalities or Ramsey/extremal constants
    if re.search(r'\b(?:≤|<|≥|>)\s*\d+', sig) and not famous_open:
        score += 10
        flags.append("explicit_numeric_bound")

    # 6. Algorithmic / complexity classes (fragile formal encodings)
    if re.search(r'\binP\b|\binNP\b|PolyTime|Complexity', sig, re.I):
        score += 12
        flags.append("complexity_encoding_fidelity_risk")

    # 7. Short clean signatures are way easier to inspect and refute than 30-line typeclass towers
    sig_len = len(sig)
    if sig_len < 350:
        score += 10
        flags.append("compact_signature")
    elif sig_len > 1400:
        score -= 8

    # 8. Area relevance bonus for our repo strengths
    if d["area"] in ("Combinatorics", "LinearAlgebra", "GroupTheory"):
        score += 8

    if claimed:
        score -= 50
        flags.append("CLAIMED_BY_OPEN_PR")

    return score, flags, claimed


def run_play_a(open_prs: list):
    print("[Play A] Scanning formalization.yaml across 2025 + 2026...")
    axiom_to_papers = defaultdict(list)
    total_yaml = 0
    papers_with_extra = 0

    for yr in ("2026", "2025"):
        pattern = os.path.join(REPOS, f"formal-papers-{yr}", "**", "formalization.yaml")
        for ypath in sorted(glob.glob(pattern, recursive=True)):
            total_yaml += 1
            meta = parse_yaml_light(open(ypath, errors="replace").read())
            extra = [a for a in meta["axioms"] if a not in STD_AXIOMS]
            if extra:
                papers_with_extra += 1
                rel_paper = os.path.relpath(os.path.dirname(ypath), os.path.join(REPOS, f"formal-papers-{yr}"))
                for ax in extra:
                    axiom_to_papers[ax].append({
                        "year": yr,
                        "path": rel_paper,
                        "arxiv": meta["arxiv"],
                        "title": meta["title"],
                        "subjects": meta["subjects"],
                    })

    print(f"[Play A] Scanned {total_yaml} YAMLs; {papers_with_extra} depend on >=1 extra axiom; {len(axiom_to_papers)} distinct extra axioms.")

    open_pr_text = "\n".join(
        f"{pr.get('title', '')} {pr.get('body', '') or ''}" for pr in open_prs
    ).lower()

    print("[Play A] Scanning checked-out PaperLib areas for `megatheorem` declarations...")
    decls = parse_megatheorems_in_paperlib()
    print(f"[Play A] Found {len(decls)} `megatheorem` declarations in Combinatorics/LinearAlgebra/NumberTheory/GroupTheory/Computability.")

    # Match blast radius to declarations
    # Build lookup by short_name and suffix
    by_short = defaultdict(list)
    for d in decls:
        by_short[d["short_name"]].append(d)

    # Top 40 blast radius table
    top_blast = []
    for ax, papers in sorted(axiom_to_papers.items(), key=lambda kv: (-len(kv[1]), kv[0]))[:40]:
        short = ax.split(".")[-1]
        matched = by_short.get(short, [])
        # try exact suffix match if multiple
        best_match = None
        for m in matched:
            if ax.endswith(m["short_name"]):
                best_match = m
                break
        claimed = (short.lower() in open_pr_text) or (ax.lower() in open_pr_text)
        top_blast.append({
            "axiom": ax,
            "blast_count_2025_2026": len(papers),
            "claimed_by_open_pr": claimed,
            "local_file": best_match["file"] if best_match else None,
            "local_line": best_match["line"] if best_match else None,
            "signature": best_match["signature"] if best_match else None,
            "papers": papers,
        })

    # Score all local megatheorem declarations for red-team falsifiability
    scored_decls = []
    # Also build quick axiom lookup by short name
    ax_counts_by_short = Counter()
    for ax, papers in axiom_to_papers.items():
        ax_counts_by_short[ax.split(".")[-1]] += len(papers)

    for d in decls:
        bcount = ax_counts_by_short.get(d["short_name"], 0)
        sc, flags, claimed = score_red_team_megatheorem(d, bcount, open_pr_text)
        scored_decls.append({
            **d,
            "blast_count_2025_2026": bcount,
            "red_team_score": sc,
            "flags": flags,
            "claimed_by_open_pr": claimed,
        })

    scored_decls.sort(key=lambda x: (-x["red_team_score"], -x["blast_count_2025_2026"], x["file"]))

    # Save JSON
    play_a_json = {
        "stats": {
            "total_yaml_2025_2026": total_yaml,
            "papers_with_extra_axioms": papers_with_extra,
            "distinct_extra_axioms": len(axiom_to_papers),
            "local_megatheorems_scanned": len(decls),
            "by_area": dict(Counter(d["area"] for d in decls)),
        },
        "top_40_blast_radius": top_blast,
        "top_40_red_team_targets": scored_decls[:40],
    }
    with open(os.path.join(ROOT, "play_a_megatheorems.json"), "w") as f:
        json.dump(play_a_json, f, indent=2)

    # Render Markdown shortlist
    md = [
        "# Play A Shortlist: `PaperLib` `@[megatheorem]` Red-Teaming",
        "",
        f"- **2025 + 2026 papers scanned:** `{total_yaml}` (`{papers_with_extra}` depend on `>= 1` non-standard axiom; `{len(axiom_to_papers)}` distinct extra axioms)",
        f"- **Checked-out `PaperLib` areas scanned:** `Combinatorics`, `LinearAlgebra`, `NumberTheory`, `GroupTheory`, `Computability` (`{len(decls)}` `megatheorem` declarations found: "
        + ", ".join(f"`{k}`: {v}" for k, v in sorted(Counter(d["area"] for d in decls).items())) + ")",
        "",
        "## Part 1: Top 30 Highest-Blast-Radius Axioms (2025–2026)",
        "",
        "| Rank | 25–26 Papers | Open PR? | Axiom | Local `PaperLib` File |",
        "|---:|---:|:---:|:---|:---|",
    ]
    for i, item in enumerate(top_blast[:30], 1):
        loc = f"`{item['local_file']}:{item['local_line']}`" if item["local_file"] else "_outside checked-out areas / TauCeti_"
        pr_flag = "YES" if item["claimed_by_open_pr"] else "No"
        md.append(f"| {i} | **{item['blast_count_2025_2026']}** | {pr_flag} | `{item['axiom']}` | {loc} |")

    md += [
        "",
        "## Part 2: Top 25 Red-Team Falsifiability Candidates (Local Signatures)",
        "",
        "Ranked by heuristic falsifiability signals (missing `n ≥ 1`/`Nonempty`/`Nontrivial` guards, `Nat.sub` / division totalization traps, concrete combinatorial/matrix bounds, blast radius, excluding open PRs).",
        "",
    ]
    for i, item in enumerate(scored_decls[:25], 1):
        md += [
            f"### {i}. `{item['full_name']}` (score `{item['red_team_score']}`, blast `{item['blast_count_2025_2026']}`)",
            f"- **Area / File:** `{item['area']}` · [`{item['file']}#L{item['line']}`](repos/formal-papers/{item['file']}#L{item['line']})",
            f"- **Flags:** {', '.join(f'`{fl}`' for fl in item['flags']) if item['flags'] else 'none'}",
        ]
        if item["docstring"]:
            doc_clean = " ".join(item["docstring"].splitlines())[:320]
            md.append(f"- **Docstring:** {doc_clean}")
        md += [
            "```lean",
            item["signature"][:1200],
            "```",
            "",
        ]

    with open(os.path.join(ROOT, "play_a_shortlist.md"), "w") as f:
        f.write("\n".join(md))
    print("[Play A] Wrote play_a_megatheorems.json and play_a_shortlist.md")


def extract_readme_analysis(readme_text: str) -> dict:
    has_notes = "## Formalization Notes" in readme_text
    has_refuted_section = bool(re.search(r'(?i)#+\s*Refuted Key Results', readme_text))
    has_refuted_word = bool(re.search(r'(?i)\brefuted\b', readme_text))
    erratum_hits = len(re.findall(r'(?i)\berratum\b', readme_text))
    ce_hits = len(re.findall(r'(?i)\bcounterexample\b', readme_text))
    false_hits = len(re.findall(r'(?i)\bfalse\b|\bfails\b|\bdoes not hold\b|\binvalid\b', readme_text))

    # Extract numbered Formalization Notes headings
    note_headings = re.findall(r'(?m)^###\s+\d+\.\s+(.+)$', readme_text)
    # Extract backticked counterexample declaration names
    ce_decls = re.findall(r'\*\*Counterexample[s]?\*\*:\s*[^\n]*?`([A-Za-z0-9_.]+)`', readme_text)
    if not ce_decls:
        ce_decls = re.findall(r'Counterexample[s]?:\s*\[`([^`]+)`\]', readme_text)

    # Extract snippet of first Formalization Note or Refuted section
    snippet = ""
    m = re.search(r'(?ms)(##\s+Formalization Notes.*?)(?=\n##\s+|\Z)', readme_text)
    if m:
        snippet = m.group(1)[:900].strip()
    elif has_refuted_section:
        m2 = re.search(r'(?ms)(#+\s*Refuted Key Results.*?)(?=\n##\s+|\Z)', readme_text)
        if m2:
            snippet = m2.group(1)[:900].strip()

    # Check if notes look trivial (e.g. purely missing n >= 1 / standing convention)
    trivial_only = False
    if note_headings and all(
        re.search(r'(?i)standing|convention|omitted|implicit|notation|typographical|minor|renaming|edge case|n\s*=\s*0|empty', h)
        for h in note_headings
    ) and not has_refuted_section and erratum_hits == 0:
        trivial_only = True

    return {
        "has_notes": has_notes,
        "has_refuted_section": has_refuted_section,
        "has_refuted_word": has_refuted_word,
        "erratum_hits": erratum_hits,
        "ce_hits": ce_hits,
        "false_hits": false_hits,
        "note_count": len(note_headings),
        "note_headings": note_headings,
        "ce_decls": ce_decls[:10],
        "trivial_only": trivial_only,
        "snippet": snippet,
    }


def run_play_b():
    print("[Play B] Scanning 2026 papers for Refuted Key Results & Counterexample notes...")
    repo_2026 = os.path.join(REPOS, "formal-papers-2026")
    papers = []
    subj_stats = defaultdict(lambda: {"total": 0, "notes": 0, "counterexample": 0, "refuted_section": 0, "erratum": 0})

    for ypath in sorted(glob.glob(os.path.join(repo_2026, "**", "formalization.yaml"), recursive=True)):
        rpath = os.path.join(os.path.dirname(ypath), "README.md")
        meta = parse_yaml_light(open(ypath, errors="replace").read())
        rtxt = open(rpath, errors="replace").read() if os.path.exists(rpath) else ""
        ra = extract_readme_analysis(rtxt)
        rel_dir = os.path.relpath(os.path.dirname(ypath), repo_2026)

        extra_axioms = [a for a in meta["axioms"] if a not in STD_AXIOMS]
        for s in meta["subjects"] or ["unknown"]:
            subj_stats[s]["total"] += 1
            if ra["has_notes"]:
                subj_stats[s]["notes"] += 1
            if ra["ce_hits"] > 0:
                subj_stats[s]["counterexample"] += 1
            if ra["has_refuted_section"]:
                subj_stats[s]["refuted_section"] += 1
            if ra["erratum_hits"] > 0:
                subj_stats[s]["erratum"] += 1

        # Score for Play B triage (focusing on stronghold domains + substantive error claims)
        in_stronghold = bool(set(meta["subjects"]) & STRONGHOLD_SUBJECTS)
        score = 0
        if ra["has_refuted_section"]:
            score += 40
        elif ra["has_refuted_word"]:
            score += 20
        score += min(25, ra["erratum_hits"] * 10)
        score += min(20, ra["ce_hits"] * 5)
        score += min(15, len(ra["ce_decls"]) * 5)
        score += min(10, ra["note_count"] * 2)
        if len(extra_axioms) == 0:
            score += 10  # strictly standard axioms
        else:
            score -= 10
        if ra["trivial_only"]:
            score -= 20
        if not in_stronghold:
            score -= 30

        papers.append({
            "rel_dir": rel_dir,
            "arxiv": meta["arxiv"],
            "title": meta["title"],
            "license": meta["license"],
            "subjects": meta["subjects"],
            "in_stronghold": in_stronghold,
            "extra_axioms": extra_axioms,
            "divergences": meta["divergences"],
            "play_b_score": score,
            **ra,
        })

    # Corpus stats
    total = len(papers)
    with_notes = sum(1 for p in papers if p["has_notes"])
    with_ce = sum(1 for p in papers if p["ce_hits"] > 0)
    with_ref_sec = sum(1 for p in papers if p["has_refuted_section"])
    with_erratum = sum(1 for p in papers if p["erratum_hits"] > 0)

    stronghold_candidates = [
        p for p in papers
        if p["in_stronghold"] and (p["has_refuted_section"] or p["erratum_hits"] > 0 or p["ce_hits"] > 0)
    ]
    stronghold_candidates.sort(key=lambda x: (-x["play_b_score"], -x["erratum_hits"], -x["ce_hits"], x["rel_dir"]))

    all_refuted_section = [p for p in papers if p["has_refuted_section"]]
    all_refuted_section.sort(key=lambda x: (-x["play_b_score"], x["rel_dir"]))

    play_b_json = {
        "stats": {
            "total_2026_papers": total,
            "with_formalization_notes": with_notes,
            "with_counterexample_mention": with_ce,
            "with_refuted_key_results_section": with_ref_sec,
            "with_erratum_mention": with_erratum,
        },
        "subject_breakdown": dict(sorted(subj_stats.items(), key=lambda kv: -kv[1]["total"])),
        "top_40_stronghold_candidates": stronghold_candidates[:40],
        "all_refuted_section_papers": [
            {k: v for k, v in p.items() if k != "snippet"} for p in all_refuted_section
        ],
    }
    with open(os.path.join(ROOT, "play_b_refutations.json"), "w") as f:
        json.dump(play_b_json, f, indent=2)

    md = [
        "# Play B Shortlist: 2026 \"Refuted Key Results\" & Counterexample Fidelity Audit",
        "",
        f"- **Total `formal-papers-2026` papers:** `{total}`",
        f"- **With `## Formalization Notes`:** `{with_notes}` ({100*with_notes/max(1,total):.1f}%)",
        f"- **Mentioning `counterexample`:** `{with_ce}` ({100*with_ce/max(1,total):.1f}%)",
        f"- **Mentioning `erratum`:** `{with_erratum}` ({100*with_erratum/max(1,total):.1f}%)",
        f"- **Explicit `Refuted Key Results` section:** `{with_ref_sec}` ({100*with_ref_sec/max(1,total):.1f}%)",
        "",
        "## Subject Breakdown (Top 18 by Volume)",
        "",
        "| Subject | Total | Notes | Counterexample | `erratum` | `Refuted Key Results` |",
        "|:---|---:|---:|---:|---:|---:|",
    ]
    for s, st in sorted(subj_stats.items(), key=lambda kv: -kv[1]["total"])[:18]:
        md.append(f"| `{s}` | {st['total']} | {st['notes']} | {st['counterexample']} | {st['erratum']} | {st['refuted_section']} |")

    md += [
        "",
        "## Top 30 Stronghold Audit Candidates (`math.CO`, `math.RA`, `math.NT`, `math.GR`, `cs.DM`, `cs.CC`, `math.OC`, `math.AC`, `math.LO`)",
        "",
        "Ranked by explicit `Refuted Key Results` section, `erratum` / Lean counterexample density, zero extra axioms, and non-triviality.",
        "",
    ]
    for i, p in enumerate(stronghold_candidates[:30], 1):
        subjs = ", ".join(f"`{s}`" for s in p["subjects"])
        tags = []
        if p["has_refuted_section"]:
            tags.append("`Refuted Key Results`")
        if p["erratum_hits"]:
            tags.append(f"`erratum×{p['erratum_hits']}`")
        if p["ce_hits"]:
            tags.append(f"`counterexample×{p['ce_hits']}`")
        if not p["extra_axioms"]:
            tags.append("`0-extra-axioms`")
        md += [
            f"### {i}. `arXiv:{p['arxiv'] or p['rel_dir']}` — {p['title']} (score `{p['play_b_score']}`)",
            f"- **Subjects:** {subjs} · **License:** `{p['license']}` · **Path:** [`{p['rel_dir']}/README.md`](repos/formal-papers-2026/{p['rel_dir']}/README.md)",
            f"- **Signals:** {' · '.join(tags)}",
        ]
        if p["note_headings"]:
            md.append("- **Note headings:** " + " | ".join(f"({j}) {h}" for j, h in enumerate(p["note_headings"][:5], 1)))
        if p["ce_decls"]:
            md.append("- **Counterexample decls:** " + ", ".join(f"`{d}`" for d in p["ce_decls"][:5]))
        md.append("")

    with open(os.path.join(ROOT, "play_b_shortlist.md"), "w") as f:
        f.write("\n".join(md))
    print("[Play B] Wrote play_b_refutations.json and play_b_shortlist.md")


if __name__ == "__main__":
    open_prs = load_open_prs()
    run_play_a(open_prs)
    run_play_b()
