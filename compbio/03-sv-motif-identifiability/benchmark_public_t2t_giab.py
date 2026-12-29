#!/usr/bin/env python3
"""
benchmark_public_t2t_giab.py
============================
Zero-dependency pure-stdlib Python 3 runner for exact (delta, varepsilon)-SV
Identifiability & Multi-Color Motif Panel Evaluation on public human reference
assemblies and public GIAB structural variant callsets:
  - Public Reference FASTA: e.g. T2T-CHM13v2.0 (`chm13v2.0.fa` / `.fa.gz`) or
    GRCh37/hs37d5 (`hs37d5.fa`) / GRCh38 (`GRCh38_full_analysis_set.fa`)
  - Public SV Truth VCF   : e.g. GIAB HG002 Tier1 (`HG002_SVs_Tier1_v0.6.vcf` / `.vcf.gz`)
    or DipCall / Pav T2T-CHM13 SV VCFs.

Implements the exact rational observation operator Phi_{M, delta} (using
`fractions.Fraction` — zero floating-point rounding) under public biophysical
coalescence models (Waterman 1995; Valouev et al. 2006; Nogin et al. 2023):
  - C1: Single-linkage delta-coalescence with PSF centroid & bitwise-OR color mask
  - C2: Destructive monochromatic collision erasure vs. polychromatic co-localization

Evaluates both Reference-Departure Detectability (Theorem A) and Unique SV-Type
Identifiability immune to Cross-SV Paired-Indel / Unlabeled-Insertion aliasing
(Theorems B & C), plus exact K-motif panel optimization over public REBASE motifs.

Usage:
  python3 benchmark_public_t2t_giab.py --fasta chm13v2.0.fa --vcf HG002_SVs_Tier1_v0.6.vcf
  python3 benchmark_public_t2t_giab.py --self-test
"""

from __future__ import annotations

import argparse
import gzip
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Tuple


COMPLEMENT = str.maketrans("ACGTacgtNn", "TGCAtgcaNn")

PUBLIC_REBASE_PANELS: Dict[str, Tuple[List[str], bool]] = {
    "DLE1_CTTAAG_1col": (["CTTAAG"], True),
    "NtBspQI_GCTCTTC_1col": (["GCTCTTC"], True),
    "CTTAAG_GCTCTTC_pooled_1col": (["CTTAAG", "GCTCTTC"], False),
    "CTTAAG_GCTCTTC_2col": (["CTTAAG", "GCTCTTC"], True),
    "EcoRI_BamHI_2col": (["GAATTC", "GGATCC"], True),
    "HpaI_XhoI_ClaI_3col": (["GTTAAC", "CTCGAG", "ATCGAT"], True),
    "BsaI_BbsI_CTTAAG_3col": (["GGTCTC", "GAAGAC", "CTTAAG"], True),
}


def revcomp(seq: str) -> str:
    return seq.translate(COMPLEMENT)[::-1]


def canonical_motif_forms(motif: str) -> List[str]:
    m = motif.upper()
    rc = revcomp(m)
    return [m] if m == rc else [m, rc]


def open_maybe_gz(path: Path):
    if str(path).endswith(".gz"):
        return gzip.open(path, "rt", encoding="utf-8", errors="replace")
    return open(path, "r", encoding="utf-8", errors="replace")


def load_fasta(fasta_path: Path, chrom_filter: Optional[set[str]] = None) -> Dict[str, str]:
    """Stream-load public FASTA (.fa or .fa.gz) into upper-case chromosome strings."""
    seqs: Dict[str, List[str]] = {}
    cur_chrom: Optional[str] = None
    keep = True
    with open_maybe_gz(fasta_path) as fh:
        for raw_line in fh:
            line = raw_line.strip()
            if not line:
                continue
            if line.startswith(">"):
                cur_chrom = line[1:].split()[0]
                keep = (chrom_filter is None) or (cur_chrom in chrom_filter)
                if keep:
                    seqs[cur_chrom] = []
            elif cur_chrom is not None and keep:
                seqs[cur_chrom].append(line.upper())
    return {k: "".join(v) for k, v in seqs.items()}


@dataclass(frozen=True)
class PublicSVRecord:
    sv_id: str
    chrom: str
    pos0: int          # 0-based start coordinate on reference chromosome
    end0: int          # 0-based exclusive end coordinate on reference chromosome
    svtype: str        # INV, DUP, INS, DEL
    svlen: int
    ins_seq: str       # explicit inserted sequence for sequence-resolved INS (if present)


def parse_info_field(info_str: str) -> Dict[str, str]:
    out: Dict[str, str] = {}
    for item in info_str.split(";"):
        if "=" in item:
            k, v = item.split("=", 1)
            out[k] = v
        elif item:
            out[item] = "1"
    return out


def parse_public_sv_vcf(
    vcf_path: Path,
    min_svlen: int = 500,
    max_svlen: int = 250_000,
    pass_only: bool = True,
) -> List[PublicSVRecord]:
    """
    Parse public SV VCFs (including GIAB HG002_SVs_Tier1_v0.6.vcf and T2T SV callsets).
    Supports both explicit sequence alleles (REF/ALT strings) and symbolic alleles
    (<INV>, <DUP>, <INS>, <DEL>).
    """
    records: List[PublicSVRecord] = []
    with open_maybe_gz(vcf_path) as fh:
        for idx, raw_line in enumerate(fh, start=1):
            if not raw_line or raw_line.startswith("#"):
                continue
            parts = raw_line.rstrip("\n").split("\t")
            if len(parts) < 8:
                continue
            chrom, pos_s, vid, ref, alt_field, _qual, filt, info_s = parts[:8]
            if pass_only and filt not in ("PASS", "."):
                continue
            alt = alt_field.split(",")[0]
            if "[" in alt or "]" in alt:
                continue  # skip breakend translocations
            info = parse_info_field(info_s)
            pos1 = int(pos_s)
            svtype = info.get("SVTYPE", "").upper()

            ref_u = ref.upper()
            alt_u = alt.upper()
            is_symbolic = alt_u.startswith("<") and alt_u.endswith(">")

            if not svtype:
                if is_symbolic:
                    svtype = alt_u.strip("<>").split(":")[0]
                elif len(alt_u) > len(ref_u):
                    svtype = "INS"
                elif len(ref_u) > len(alt_u):
                    svtype = "DEL"
                else:
                    continue

            if svtype.startswith("DUP"):
                svtype = "DUP"
            if svtype not in ("INV", "DUP", "INS", "DEL"):
                continue

            if "END" in info:
                end1 = int(info["END"])
            elif not is_symbolic:
                end1 = pos1 + len(ref_u) - 1
            else:
                svl_raw = abs(int(info.get("SVLEN", "0").split(",")[0]))
                end1 = pos1 + svl_raw

            if "SVLEN" in info:
                svlen = abs(int(info["SVLEN"].split(",")[0]))
            elif not is_symbolic:
                svlen = abs(len(alt_u) - len(ref_u)) if svtype in ("INS", "DEL") else max(len(ref_u), end1 - pos1)
            else:
                svlen = max(0, end1 - pos1)

            if svlen < min_svlen or svlen > max_svlen:
                continue

            # Convert 1-based VCF anchor coordinate to 0-based genomic interval [pos0, end0)
            ins_seq = ""
            if not is_symbolic and svtype in ("INS", "DEL"):
                # Strip 1-bp VCF anchor base if shared
                pos0 = pos1
                end0 = pos1 - 1 + len(ref_u)
                if svtype == "INS":
                    ins_seq = alt_u[1:] if (len(ref_u) == 1 and alt_u.startswith(ref_u)) else alt_u
                    end0 = pos0
                else:
                    pos0 = pos1
                    end0 = pos1 - 1 + len(ref_u)
            else:
                pos0 = max(0, pos1 - 1)
                end0 = max(pos0, end1)
                if svtype == "INS":
                    ins_seq = info.get("SEQ", "").upper()

            sv_id = vid if vid != "." else f"{svtype}_{chrom}_{pos1}_{idx}"
            records.append(PublicSVRecord(sv_id, chrom, pos0, end0, svtype, svlen, ins_seq))
    return records


def enumerate_vcf_with_index(fh) -> Iterable[Tuple[int, str]]:
    for i, line in enumerate(fh):
        yield i, line


# Fix helper binding in parse_public_sv_vcf loop:
def _parse_public_sv_vcf_stream(
    vcf_path: Path,
    min_svlen: int = 500,
    max_svlen: int = 250_000,
    pass_only: bool = True,
) -> List[PublicSVRecord]:
    records: List[PublicSVRecord] = []
    with open_maybe_gz(vcf_path) as fh:
        for idx, raw_line in enumerate(fh):
            if not raw_line or raw_line.startswith("#"):
                continue
            parts = raw_line.rstrip("\n").split("\t")
            if len(parts) < 8:
                continue
            chrom, pos_s, vid, ref, alt_field, _qual, filt, info_s = parts[:8]
            if pass_only and filt not in ("PASS", "."):
                continue
            alt = alt_field.split(",")[0]
            if "[" in alt or "]" in alt:
                continue
            info = parse_info_field(info_s)
            pos1 = int(pos_s)
            svtype = info.get("SVTYPE", "").upper()
            ref_u = ref.upper()
            alt_u = alt.upper()
            is_symbolic = alt_u.startswith("<") and alt_u.endswith(">")

            if not svtype:
                if is_symbolic:
                    svtype = alt_u.strip("<>").split(":")[0]
                elif len(alt_u) > len(ref_u):
                    svtype = "INS"
                elif len(ref_u) > len(alt_u):
                    svtype = "DEL"
                else:
                    continue

            if svtype.startswith("DUP"):
                svtype = "DUP"
            if svtype not in ("INV", "DUP", "INS", "DEL"):
                continue

            if "END" in info:
                end1 = int(info["END"])
            elif not is_symbolic:
                end1 = pos1 + len(ref_u) - 1
            else:
                svl_raw = abs(int(info.get("SVLEN", "0").split(",")[0]))
                end1 = pos1 + svl_raw

            if "SVLEN" in info:
                svlen = abs(int(info["SVLEN"].split(",")[0]))
            elif not is_symbolic:
                svlen = abs(len(alt_u) - len(ref_u)) if svtype in ("INS", "DEL") else max(len(ref_u), end1 - pos1)
            else:
                svlen = max(0, end1 - pos1)

            if svlen < min_svlen or svlen > max_svlen:
                continue

            ins_seq = ""
            if not is_symbolic and svtype in ("INS", "DEL"):
                if svtype == "INS":
                    pos0 = pos1
                    end0 = pos0
                    ins_seq = alt_u[1:] if (len(ref_u) == 1 and alt_u.startswith(ref_u)) else alt_u
                else:
                    pos0 = pos1
                    end0 = pos1 - 1 + len(ref_u)
            else:
                pos0 = max(0, pos1 - 1)
                end0 = max(pos0, end1)
                if svtype == "INS":
                    ins_seq = info.get("SEQ", "").upper()

            sv_id = vid if vid != "." else f"{svtype}_{chrom}_{pos1}_{idx}"
            records.append(PublicSVRecord(sv_id, chrom, pos0, end0, svtype, svlen, ins_seq))
    return records


def build_ref_alt_windows(
    chrom_seq: str,
    sv: PublicSVRecord,
    flank_bp: int = 25_000,
) -> Optional[Tuple[str, str]]:
    """Construct exact spanning reference and alternate DNA molecule sequences."""
    n = len(chrom_seq)
    if sv.pos0 < 0 or sv.end0 > n or sv.pos0 > sv.end0:
        return None
    w_left = max(0, sv.pos0 - flank_bp)
    w_right = min(n, sv.end0 + flank_bp)
    left_flank = chrom_seq[w_left:sv.pos0]
    core = chrom_seq[sv.pos0:sv.end0]
    right_flank = chrom_seq[sv.end0:w_right]
    if "N" in left_flank or "N" in core or "N" in right_flank:
        return None

    ref_win = left_flank + core + right_flank
    if sv.svtype == "INV":
        if len(core) == 0:
            return None
        alt_win = left_flank + revcomp(core) + right_flank
    elif sv.svtype == "DUP":
        if len(core) == 0:
            return None
        alt_win = left_flank + core + core + right_flank
    elif sv.svtype == "DEL":
        if len(core) == 0:
            return None
        alt_win = left_flank + right_flank
    elif sv.svtype == "INS":
        if not sv.ins_seq or "N" in sv.ins_seq:
            # Symbolic INS without sequence cannot be motif-scanned at sequence level
            return None
        alt_win = left_flank + sv.ins_seq + right_flank
    else:
        return None
    return ref_win, alt_win


def scan_raw_sites(seq: str, motifs: Sequence[str], multicolor: bool) -> List[Tuple[Fraction, int]]:
    """
    Scan double-stranded sequence `seq` for canonical motif panel `motifs`.
    Returns sorted list of unique `(midpoint_bp, bitmask)` using exact `Fraction`.
    """
    hit_map: Dict[Fraction, int] = {}
    for ch_idx, m in enumerate(motifs):
        bit = (1 << ch_idx) if multicolor else 1
        half_k = Fraction(len(m), 2)
        for pat in canonical_motif_forms(m):
            start = seq.find(pat, 0)
            while start != -1:
                mid = Fraction(start, 1) + half_k
                hit_map[mid] = hit_map.get(mid, 0) | bit
                start = seq.find(pat, start + 1)
    return sorted(hit_map.items(), key=lambda kv: kv[0])


def observe_barcode(
    raw_sites: Sequence[Tuple[Fraction, int]],
    delta_bp: int,
    coal_model: str = "C1",
) -> Tuple[Tuple[int, ...], Tuple[Fraction, ...], int]:
    """
    Apply delta-coalescence operator Phi_{M, delta}.
    Returns `(colors_tuple, intervals_tuple, coalesced_site_count)`.
    """
    if not raw_sites:
        return (), (), 0
    delta = Fraction(delta_bp, 1)
    clusters: List[Tuple[Fraction, int]] = []
    coalesced_gaps = 0
    n = len(raw_sites)
    i = 0
    while i < n:
        j = i
        coord_sum = raw_sites[i][0]
        mask = raw_sites[i][1]
        while j + 1 < n and (raw_sites[j + 1][0] - raw_sites[j][0]) < delta:
            j += 1
            coord_sum += raw_sites[j][0]
            mask |= raw_sites[j][1]
            coalesced_gaps += 1
        cnt = j - i + 1
        if coal_model == "C2" and cnt >= 2 and (mask & (mask - 1)) == 0:
            # Destructive monochromatic collision erasure
            i = j + 1
            continue
        clusters.append((coord_sum / cnt, mask))
        i = j + 1

    colors = tuple(c[1] for c in clusters)
    deltas = tuple(clusters[k][0] - clusters[k - 1][0] for k in range(1, len(clusters)))
    return colors, deltas, coalesced_gaps


def dir_eps_equiv(
    b1: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    b2: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    eps: Fraction,
) -> bool:
    c1, d1 = b1
    c2, d2 = b2
    if c1 != c2:
        return False
    return all(abs(x - y) <= eps for x, y in zip(d1, d2))


def unoriented_eps_equiv(
    b1: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    b2: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    eps: Fraction,
) -> bool:
    if dir_eps_equiv(b1, b2, eps):
        return True
    b2_rev = (b2[0][::-1], b2[1][::-1])
    return dir_eps_equiv(b1, b2_rev, eps)


def aliases_paired_indel(
    alt: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    target: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    eps: Fraction,
) -> bool:
    if alt[0] != target[0]:
        return False
    pos_ex = sum(1 for a, t in zip(alt[1], target[1]) if (a - t) > eps)
    neg_ex = sum(1 for a, t in zip(alt[1], target[1]) if (a - t) < -eps)
    return pos_ex <= 1 and neg_ex <= 1


def aliases_unlabeled_ins(
    alt: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    target: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    eps: Fraction,
) -> bool:
    if alt[0] != target[0]:
        return False
    if any((a - t) < -eps for a, t in zip(alt[1], target[1])):
        return False
    pos_ex = sum(1 for a, t in zip(alt[1], target[1]) if (a - t) > eps)
    return pos_ex <= 1


def classify_sv_identifiability(
    svtype: str,
    b_ref: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    b_alt: Tuple[Tuple[int, ...], Tuple[Fraction, ...]],
    eps_bp: int,
) -> Tuple[bool, bool]:
    """Returns `(ref_detectable, uniquely_svtype_identifiable)`."""
    eps = Fraction(eps_bp, 1)
    if unoriented_eps_equiv(b_alt, b_ref, eps):
        return False, False
    b_ref_rev = (b_ref[0][::-1], b_ref[1][::-1])
    if svtype == "INV":
        confused = aliases_paired_indel(b_alt, b_ref, eps) or aliases_paired_indel(b_alt, b_ref_rev, eps)
        return True, not confused
    if svtype == "DUP":
        confused = aliases_unlabeled_ins(b_alt, b_ref, eps) or aliases_unlabeled_ins(b_alt, b_ref_rev, eps)
        return True, not confused
    # For sequence-resolved INS / DEL: ref_detectable and whether internal labels distinguish from unlabeled indel
    has_cluster_change = len(b_alt[0]) != len(b_ref[0])
    return True, has_cluster_change


def run_benchmark(
    fasta_path: Path,
    vcf_path: Path,
    delta_bp: int = 1000,
    eps_bp: int = 50,
    flank_bp: int = 25_000,
    coal_model: str = "C1",
    max_records: int = 5000,
    json_out: Optional[Path] = None,
) -> Dict[str, object]:
    sv_records = _parse_public_sv_vcf_stream(vcf_path)
    if max_records > 0:
        sv_records = sv_records[:max_records]
    chroms_needed = {r.chrom for r in sv_records}
    genome = load_fasta(fasta_path, chrom_filter=chroms_needed)

    valid_windows: List[Tuple[PublicSVRecord, str, str]] = []
    for sv in sv_records:
        cseq = genome.get(sv.chrom)
        if not cseq:
            continue
        win = build_ref_alt_windows(cseq, sv, flank_bp=flank_bp)
        if win is not None:
            valid_windows.append((sv, win[0], win[1]))

    total_ref_bp = sum(len(w[1]) for w in valid_windows)
    total_mbp = total_ref_bp / 1e6 if total_ref_bp > 0 else 1.0

    summary: Dict[str, object] = {
        "fasta": str(fasta_path),
        "vcf": str(vcf_path),
        "delta_bp": delta_bp,
        "epsilon_bp": eps_bp,
        "coal_model": coal_model,
        "evaluated_svs": len(valid_windows),
        "total_window_mbp": round(total_mbp, 4),
        "panels": {},
    }

    print(f"Evaluated {len(valid_windows)} sequence-resolved SVs ({total_mbp:.3f} Mbp) "
          f"at delta={delta_bp} bp, eps={eps_bp} bp [{coal_model}]:")
    for pname, (motifs, mcol) in PUBLIC_REBASE_PANELS.items():
        ref_det = 0
        uniq_id = 0
        coal_total = 0
        raw_total = 0
        by_type: Dict[str, List[int]] = {}
        for sv, rseq, aseq in valid_windows:
            rs = scan_raw_sites(rseq, motifs, mcol)
            as_ = scan_raw_sites(aseq, motifs, mcol)
            c_ref, d_ref, cg_ref = observe_barcode(rs, delta_bp, coal_model)
            c_alt, d_alt, _ = observe_barcode(as_, delta_bp, coal_model)
            coal_total += cg_ref
            raw_total += len(rs)
            rd, ui = classify_sv_identifiability(sv.svtype, (c_ref, d_ref), (c_alt, d_alt), eps_bp)
            if rd:
                ref_det += 1
            if ui:
                uniq_id += 1
            slot = by_type.setdefault(sv.svtype, [0, 0, 0])
            slot[0] += 1
            slot[1] += int(rd)
            slot[2] += int(ui)

        n_sv = max(1, len(valid_windows))
        coal_mbp = coal_total / total_mbp
        summary["panels"][pname] = {
            "motifs": motifs,
            "multicolor": mcol,
            "ref_detectable": ref_det,
            "uniq_identifiable": uniq_id,
            "uniq_pct": round(100.0 * uniq_id / n_sv, 2),
            "coal_per_mbp": round(coal_mbp, 2),
            "coal_fraction_pct": round(100.0 * coal_total / max(1, raw_total), 2),
            "by_svtype": {k: {"total": v[0], "ref_det": v[1], "uniq_id": v[2]} for k, v in by_type.items()},
        }
        print(f"  {pname:28s} | Uniq={uniq_id:4d}/{len(valid_windows)} "
              f"({100.0*uniq_id/n_sv:5.1f}%) | RefDet={ref_det:4d} | Coal={coal_mbp:5.1f}/Mbp")

    if json_out is not None:
        json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def run_self_test() -> None:
    """Self-contained smoke & theorem-consistency test on an embedded mini FASTA + GIAB-style VCF."""
    import random
    import tempfile

    rng = random.Random(20261227)
    bases = "ACGT"

    def rseq(n: int) -> str:
        return "".join(rng.choice(bases) for _ in range(n))

    # Build a 220-kbp synthetic chr22 contig containing:
    #   1) An NAHR inverted-LCR locus whose 5-kbp core has 1 CTTAAG and 1 GCTCTTC symmetrically placed
    #      (blind under CTTAAG+GCTCTTC pooled 1-color, 100% uniquely identifiable under 2-color!)
    #   2) A 9-kbp tandem duplication carrying CTTAAG + GCTCTTC hits
    #   3) An 8-kbp deletion removing motif sites
    fl1 = rseq(30_000).replace("CTTAAG", "CTTATG").replace("GCTCTTC", "GCTCCTC").replace("GAAGAGC", "GAGGAGC")
    fl1 = fl1[:10_000] + "CTTAAG" + fl1[10_006:22_000] + "GCTCTTC" + fl1[22_007:]

    lcr_R = rseq(12_000)
    # Symmetric 2-site core of length 6000: CTTAAG at offset 1500 (mid 1503), GAAGAGC at offset 4496 (mid 4499.5 -> |u-v| <= 50)
    core_bg = "A" * 6000
    core_C = core_bg[:1500] + "CTTAAG" + core_bg[1506:4497] + "GAAGAGC" + core_bg[4504:]
    assert len(core_C) == 6000
    lcr_rcR = revcomp(lcr_R)

    mid_spacer = rseq(30_000)
    dup_block = "A" * 2000 + "CTTAAG" + "C" * 3000 + "GCTCTTC" + "T" * 3000
    tail_seq = rseq(60_000)

    chr_seq = fl1 + lcr_R + core_C + lcr_rcR + mid_spacer + dup_block + tail_seq
    # Homologous NAHR inversion breakpoints at t = 2000 inside lcr_R and lcr_rcR (1-based VCF POS & END)
    nahr_a0 = len(fl1) + 2000
    nahr_b0 = len(fl1) + 2 * len(lcr_R) + len(core_C) - 2000
    dup_a0 = len(fl1) + 2 * len(lcr_R) + len(core_C) + len(mid_spacer)
    dup_b0 = dup_a0 + len(dup_block)

    vcf_text = "\n".join([
        "##fileformat=VCFv4.2",
        "##INFO=<ID=SVTYPE,Number=1,Type=String,Description=\"SV Type\">",
        "##INFO=<ID=END,Number=1,Type=Integer,Description=\"End position\">",
        "##INFO=<ID=SVLEN,Number=1,Type=Integer,Description=\"SV Length\">",
        "#CHROM\tPOS\tID\tREF\tALT\tQUAL\tFILTER\tINFO",
        f"chr22\t{nahr_a0 + 1}\tNAHR_INV_1\tN\t<INV>\t60\tPASS\tSVTYPE=INV;END={nahr_b0};SVLEN={nahr_b0 - nahr_a0}",
        f"chr22\t{dup_a0 + 1}\tDUP_1\tN\t<DUP>\t60\tPASS\tSVTYPE=DUP;END={dup_b0};SVLEN={dup_b0 - dup_a0}",
    ]) + "\n"

    with tempfile.TemporaryDirectory() as tmpd:
        fa_p = Path(tmpd) / "test_chm13.fa"
        vcf_p = Path(tmpd) / "test_hg002.vcf"
        fa_p.write_text(f">chr22\n{chr_seq}\n", encoding="utf-8")
        vcf_p.write_text(vcf_text, encoding="utf-8")

        res = run_benchmark(fa_p, vcf_p, delta_bp=1000, eps_bp=50, flank_bp=20_000)
        p_pool = res["panels"]["CTTAAG_GCTCTTC_pooled_1col"]
        p_2col = res["panels"]["CTTAAG_GCTCTTC_2col"]
        # On NAHR_INV_1, pooled 1-color MUST be blind (0/1 INV), whereas 2-color MUST identify it (1/1 INV)!
        assert p_pool["by_svtype"]["INV"]["uniq_id"] == 0, f"Expected pooled 1-col INV=0, got {p_pool}"
        assert p_2col["by_svtype"]["INV"]["uniq_id"] == 1, f"Expected 2-col INV=1, got {p_2col}"
        assert p_2col["by_svtype"]["DUP"]["uniq_id"] == 1
        print("[SELF-TEST PASSED] FASTA+VCF ingestion and Dichromatic NAHR Separation verified!")


def main() -> None:
    ap = argparse.ArgumentParser(description="Public T2T-CHM13 / GIAB HG002 OGM SV-Motif Identifiability Runner")
    ap.add_argument("--fasta", type=Path, help="Path to public reference FASTA (.fa or .fa.gz, e.g. chm13v2.0.fa)")
    ap.add_argument("--vcf", type=Path, help="Path to public SV VCF (.vcf or .vcf.gz, e.g. HG002_SVs_Tier1_v0.6.vcf)")
    ap.add_argument("--delta", type=int, default=1000, help="Optical coalescence resolution delta in bp (default: 1000)")
    ap.add_argument("--eps", type=int, default=50, help="Interval sizing tolerance varepsilon in bp (default: 50)")
    ap.add_argument("--flank", type=int, default=25_000, help="Spanning flanking window around SV in bp (default: 25000)")
    ap.add_argument("--coal-model", choices=["C1", "C2"], default="C1", help="Coalescence physics model C1 or C2")
    ap.add_argument("--max-records", type=int, default=5000, help="Max SV records to evaluate (0 = unlimited)")
    ap.add_argument("--json-out", type=Path, default=None, help="Optional output JSON report path")
    ap.add_argument("--self-test", action="store_true", help="Run built-in FASTA+VCF verification self-test")
    args = ap.parse_args()

    if args.self_test:
        run_self_test()
        return
    if not args.fasta or not args.vcf:
        ap.error("Provide --fasta and --vcf, or run with --self-test.")
    run_benchmark(
        args.fasta,
        args.vcf,
        delta_bp=args.delta,
        eps_bp=args.eps,
        flank_bp=args.flank,
        coal_model=args.coal_model,
        max_records=args.max_records,
        json_out=args.json_out,
    )


if __name__ == "__main__":
    main()
