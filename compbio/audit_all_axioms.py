#!/usr/bin/env python3
"""Assemble and run the unified Lean 4.33.1 #print axioms audit across all 5 compbio tracks."""
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
FILES = [
    BASE / "01-canonical-minimizers/CanonicalMinimizers.lean",
    BASE / "01-canonical-minimizers/dna_forward_kille/CanonicalForwardObstruction.lean",
    BASE / "02-multiprobe-shortcake/MultiProbeHalving.lean",
    BASE / "03-sv-motif-identifiability/SVIdentifiability.lean",
    BASE / "04-spaced-seed-rc-debruijn/SpacedSeedRC.lean",
    BASE / "05-coalescent-homometric-graphs/CoalescentAssembly.lean",
]

AXIOM_CHECKS = """
#print axioms CanonicalMinimizers.no_odd_palindrome
#print axioms CanonicalMinimizers.kmerAt_rc_reflection
#print axioms CanonicalMinimizers.even_w_odd_k_parity_obstruction
#print axioms CanonicalMinimizers.modeA_palindrome_needs_distinct_pair
#print axioms CanonicalMinimizers.innermost_shift_strict
#print axioms CanonicalMinimizers.kille_cycle_lower_bound
#print axioms CanonicalMinimizers.palindrome_antichain_obstruction
#print axioms CanonicalMinimizers.no_w2_rc_tie_even_k
#print axioms CanonicalMinimizers.homopolymer_pair_uncharged_gain
#print axioms CanonicalMinimizers.no_odd_self_rc_necklace
#print axioms CanonicalForwardObstruction.canonical_forward_kille_obstruction

#print axioms MultiProbeHalving.inPal_and_outPal_eq_altWord
#print axioms MultiProbeHalving.imbalance_closed_form
#print axioms MultiProbeHalving.zero_waste_probe_threshold
#print axioms MultiProbeHalving.multiprobe_flow_lower_bound
#print axioms MultiProbeHalving.multiprobe_unified_fixed_parity_lower_bound
#print axioms MultiProbeHalving.bounded_length_probe_count_lower_bound

#print axioms SVIdentifiability.theoremA_case1_zero_internal
#print axioms SVIdentifiability.theoremA_case2_one_internal_iff
#print axioms SVIdentifiability.theoremA_case3_general_m_internal_iff
#print axioms SVIdentifiability.theoremA_case4A_zero_observed_label_split
#print axioms SVIdentifiability.theoremA_case4B_asymmetric_2color_hidden
#print axioms SVIdentifiability.theoremB_nahr_sequence_invariance
#print axioms SVIdentifiability.theoremB_nahr_zero_offset_asymmetry
#print axioms SVIdentifiability.monochromatic_two_site_always_confused_with_paired_indel
#print axioms SVIdentifiability.dichromatic_two_site_always_identifiable
#print axioms SVIdentifiability.monochromatic_pooling_non_monotonicity

#print axioms SpacedSeedRC.project_rcWord_eq_rcWord_project_revMask
#print axioms SpacedSeedRC.active_center_zero_strand_collision
#print axioms SpacedSeedRC.asymmetric_mask_gap_escape
#print axioms SpacedSeedRC.palindromic_mask_window_lower_bound
#print axioms SpacedSeedRC.double_cyclic_xor_mod4_eq_zero
#print axioms SpacedSeedRC.mod4_palindromic_window_sum_zero

#print axioms CoalescentAssembly.append_eq_rev_append_imp_pal
#print axioms CoalescentAssembly.unoriented_inverted_repeat_flip_theorem
#print axioms CoalescentAssembly.rawUp_at_delta2_ambiguous_up_to_k4
#print axioms CoalescentAssembly.rawDown_at_delta0_ambiguous_k3
#print axioms CoalescentAssembly.rawDown_at_delta5_symmetrizes_core
#print axioms CoalescentAssembly.rawHom_coalescent_homometric_at_delta2
"""

def main() -> int:
    lean_bin = Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
    cmd_bin = str(lean_bin) if lean_bin.exists() else "lean"
    combined = "\n\n".join(f.read_text() for f in FILES) + "\n" + AXIOM_CHECKS
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tmp:
        tmp.write(combined)
        tmp_path = Path(tmp.name)
    try:
        proc = subprocess.run([cmd_bin, str(tmp_path)], text=True, capture_output=True)
        sys.stdout.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        if proc.returncode != 0:
            return proc.returncode
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for line in proc.stdout.strip().splitlines():
            if "depends on axioms:" in line:
                ax_str = line.split("depends on axioms:", 1)[1].strip().strip("[]")
                axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
                bad = axioms - allowed
                if bad:
                    print(f"FAIL: Disallowed axioms {bad} in {line}", file=sys.stderr)
                    return 1
        print("PASS: All 39/39 headline theorems verified cleanly in Lean 4.33.1.")
        return 0
    finally:
        tmp_path.unlink(missing_ok=True)

if __name__ == "__main__":
    raise SystemExit(main())
