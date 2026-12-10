import Conjectures.LiebOrder7.CharTableS7Base
import Conjectures.LiebOrder7.CharTableS7_0
import Conjectures.LiebOrder7.CharTableS7_1
import Conjectures.LiebOrder7.CharTableS7_2
import Conjectures.LiebOrder7.CharTableS7_3
import Conjectures.LiebOrder7.CharTableS7_4

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

private def cte_pairBT_S7 : Fin 15 → CntBT 8
  | ⟨0, _⟩ => cte_pairBT_S7_0
  | ⟨1, _⟩ => cte_pairBT_S7_1
  | ⟨2, _⟩ => cte_pairBT_S7_2
  | ⟨3, _⟩ => cte_pairBT_S7_3
  | ⟨4, _⟩ => cte_pairBT_S7_4
  | ⟨5, _⟩ => cte_pairBT_S7_5
  | ⟨6, _⟩ => cte_pairBT_S7_6
  | ⟨7, _⟩ => cte_pairBT_S7_7
  | ⟨8, _⟩ => cte_pairBT_S7_8
  | ⟨9, _⟩ => cte_pairBT_S7_9
  | ⟨10, _⟩ => cte_pairBT_S7_10
  | ⟨11, _⟩ => cte_pairBT_S7_11
  | ⟨12, _⟩ => cte_pairBT_S7_12
  | ⟨13, _⟩ => cte_pairBT_S7_13
  | ⟨14, _⟩ => cte_pairBT_S7_14
private lemma cte_pair_bt_S7 (m : Fin 15) : tallySlices 8 (cte_pairIdx_S7 m) (show 7 * (15 * 48) = 5040 by decide) = cte_pairBT_S7 m := by
  fin_cases m
  · exact cte_pair_bt_S7_0
  · exact cte_pair_bt_S7_1
  · exact cte_pair_bt_S7_2
  · exact cte_pair_bt_S7_3
  · exact cte_pair_bt_S7_4
  · exact cte_pair_bt_S7_5
  · exact cte_pair_bt_S7_6
  · exact cte_pair_bt_S7_7
  · exact cte_pair_bt_S7_8
  · exact cte_pair_bt_S7_9
  · exact cte_pair_bt_S7_10
  · exact cte_pair_bt_S7_11
  · exact cte_pair_bt_S7_12
  · exact cte_pair_bt_S7_13
  · exact cte_pair_bt_S7_14
private lemma cte_pairCnt_ok_S7 : ∀ m c1 c2 : Fin 15,
    (Finset.univ.filter fun a : Fin 5040 => cte_cl_S7 a = c1 ∧ cte_cl_S7 (cte_pos_S7 (p7InvMulFin (cte_elem_S7 a) (cte_elem_S7 (cte_rep_S7 m)))) = c2).card = cte_pairCnt_S7 m c1 c2 := by
  intro m c1 c2
  have hj : c1.1 * 15 + c2.1 < 2 ^ 8 := by
    have h1 := c1.2; have h2 := c2.2
    have hlt : c1.1 * 15 + c2.1 < 256 := by nlinarith
    simpa [show 2 ^ 8 = 256 by decide] using hlt
  rw [filter_card_pairIdx]
  change (Finset.univ.filter fun a : Fin 5040 => cte_pairIdx_S7 m a = c1.1 * 15 + c2.1).card = cte_pairCnt_S7 m c1 c2
  rw [← tallySlices_get_eq_card (show 7 * (15 * 48) = 5040 by decide) (by decide) (by decide) (cte_pairIdx_S7 m) (cte_pairIdx_lt_S7 m) (j := c1.1 * 15 + c2.1) hj, cte_pair_bt_S7]
  exact (by decide +kernel : ∀ m c1 c2 : Fin 15, (cte_pairBT_S7 m).get (c1.1 * 15 + c2.1) = cte_pairCnt_S7 m c1 c2) m c1 c2
noncomputable def cte_char_S7 (i : Fin 15) (g : canonS7) : ℂ :=
  (Int.cast : ℤ → ℂ) (cte_tbl_S7 i (cte_cl_S7 (cte_pos_S7 (finOfPerm7 g.1))))

theorem char_complete_canonS7
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonS7 V) [Representation.IsIrreducible ρ] :
    ∃ i₀ : Fin 15, ∀ A : Matrix (Fin 7) (Fin 7) ℂ,
      d_chi_H canonS7 ρ.character A = d_chi_H canonS7 (cte_char_S7 i₀) A := by
  exact char_complete_of_ring_table7
    (0 : ℤ) Int.add Int.mul id (fun n x => (n : ℤ) * x) (fun n => (n : ℤ)) (Int.cast : ℤ → ℂ) Int.cast_zero Int.cast_add Int.cast_mul (fun x => (star_intCast x).symm) (fun n x => by push_cast; rfl) (fun n => by push_cast; rfl)
    cte_canonS7_eq (by decide) cte_inH_S7 (fun p => by simp [canonS7, cte_inH_S7])
    cte_elem_S7 cte_pos_S7 (fun _ => rfl) (fun _ => rfl) (fun p _ => rfl)
    cte_cl_S7 cte_rep_S7 cte_wit_S7 cte_cSize_S7 cte_pairCnt_S7
    cte_wit_ok_S7 cte_conjA_ok_S7 cte_conjB_ok_S7 cte_cSize_ok_S7 cte_pairCnt_ok_S7
    cte_tbl_S7 cte_dims_S7
    (fun i => by fin_cases i <;> decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ρ
end LiebOrder7
