import Immanant.Minors

/-! Only five permutations in the leading four-by-four quantum minor
can have nonzero pairing with the functional. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


def pad1 (w : W 4) : U := ![(w 0).castSucc,0,(w 1).castSucc,(w 2).castSucc,(w 3).castSucc]
def pad2 (w : W 4) : U := ![(w 0).castSucc,(w 1).castSucc,0,(w 2).castSucc,(w 3).castSucc]

lemma pad1_inj : Function.Injective pad1 := by
  intro w z h
  apply Equiv.ext
  intro i
  apply Fin.castSucc_inj.mp
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 3
  exact congrFun h 4

lemma pad2_inj : Function.Injective pad2 := by
  intro w z h
  apply Equiv.ext
  intro i
  apply Fin.castSucc_inj.mp
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 3
  exact congrFun h 4

def z0 : W 4 := 1
def z1 : W 4 := Equiv.swap 2 3
def z2 : W 4 := Equiv.swap 1 2 * z1
def z3 : W 4 := Equiv.swap 0 1
def z4 : W 4 := z3 * z1

def five : Finset (W 4) := {z0,z1,z2,z3,z4}

lemma pad1_mem {w : W 4} (h : six (pad1 w)) : w ∈ five := by
  have aux : pad1 w 1 = 0 := rfl
  rcases h with h|h|h|h|h|h
  · rw [pad1_inj (show pad1 w = pad1 z1 from h.trans (by decide))];decide
  · rw [pad1_inj (show pad1 w = pad1 z2 from h.trans (by decide))];decide
  · exact ((by decide : cC 1 ≠ 0) ((congrFun h 1).symm.trans aux)).elim
  · exact ((by decide : cD 1 ≠ 0) ((congrFun h 1).symm.trans aux)).elim
  · rw [pad1_inj (show pad1 w = pad1 z3 from h.trans (by decide))];decide
  rw [pad1_inj (show pad1 w = pad1 z4 from h.trans (by decide))];decide

lemma pad2_mem {w : W 4} (h : six (pad2 w)) : w ∈ five := by
  have aux : pad2 w 2 = 0 := rfl
  rcases h with h|h|h|h|h|h
  · exact ((by decide : cA 2 ≠ 0) ((congrFun h 2).symm.trans aux)).elim
  · exact ((by decide : cB 2 ≠ 0) ((congrFun h 2).symm.trans aux)).elim
  · rw [pad2_inj (show pad2 w = pad2 z0 from h.trans (by decide))];decide
  · rw [pad2_inj (show pad2 w = pad2 z1 from h.trans (by decide))];decide
  · rw [pad2_inj (show pad2 w = pad2 z3 from h.trans (by decide))];decide
  rw [pad2_inj (show pad2 w = pad2 z4 from h.trans (by decide))];decide

lemma five_sum (hv : v ≠ 0) {c : Ix → W 4 → K} (hc : ∀ w, c 4 w = (-v⁻¹)^invs w) :
    ev (witness v) (jtX v c) =
    ∑ w ∈ five, (-v⁻¹)^invs w *
      (sel v (pad1 w) + rate v (w 1).castSucc 0 * sel v (pad2 w)) := by
  rw [select_principal hv hc]
  simp only [col_ops hv]
  symm
  apply sum_subset (subset_univ five)
  intro w _ hw
  rw [sel_zero v (show ¬six (pad1 w) from fun h => hw (pad1_mem h)),
      sel_zero v (show ¬six (pad2 w) from fun h => hw (pad2_mem h)),mul_zero,add_zero,mul_zero]

lemma evaluate_target (hv : v ≠ 0) {c : Ix → W 4 → K} (hc : ∀ w, c 4 w = (-v⁻¹)^invs w) :
    ev (witness v) (jtX v c) = (1-v)/v^2 := by
  rw [five_sum hv hc,five,sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_pair (by decide)]
  rw [show invs z0 = 0 by decide,show invs z1 = 1 by decide,show invs z2 = 2 by decide,
    show invs z3 = 1 by decide,show invs z4 = 2 by decide,
    sel_zero v (show ¬six (pad1 z0) by unfold six;decide),show pad2 z0 = cC by decide,
    show pad1 z1 = cA by decide,show pad2 z1 = cD by decide,show pad1 z2 = cB by decide,
    sel_zero v (show ¬six (pad2 z2) by unfold six;decide),
    show pad1 z3 = cE by decide,show pad2 z3 = cE by decide,
    show pad1 z4 = cF by decide,show pad2 z4 = cF by decide,
    sel_a,sel_b,sel_c,sel_d,sel_e,sel_f,
    show (z0 1).castSucc = (1:Ix) by decide,show (z1 1).castSucc = (1:Ix) by decide,
    show (z3 1).castSucc = (0:Ix) by decide,show (z4 1).castSucc = (0:Ix) by decide,
    rate_eq,rate_gt v (by decide : (0:Ix) < 1),mul_zero]
  field_simp
  ring

end Immanant
