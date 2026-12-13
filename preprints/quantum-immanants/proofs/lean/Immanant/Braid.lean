import Immanant.Moves
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


lemma adjacent_indices {i j : I} (h : i.val+1 = j.val) :
    i.succ = j.castSucc ∧ i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧
    i.succ ≠ j.succ :=
  (by decide : ∀ i j : I, i.val+1 = j.val →
    i.succ = j.castSucc ∧ i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧
    i.succ ≠ j.succ) i j h

lemma critical (hv : v ≠ 0) (a b c : Ix) (x y z : K) (h : a=b → y=x) (j : b=c → z=x) :
    (rate v a c * rate v b a + rate v a b * rate v b c - rate v b c * rate v a c)*y +
    (rate v a b * rate v a c - rate v a c * rate v c b - rate v b c * rate v a b)*z +
    rate v a b * rate v b c * (rate v a b - rate v b c)*x = 0 := by
  rcases lt_trichotomy a b with ab|rfl|ba
  · rw [rate_lt v ab,rate_gt v ab]
    rcases lt_trichotomy b c with bc|rfl|cb
    · rw [rate_lt v bc,rate_gt v bc,rate_lt v (ab.trans bc)];ring
    · rw [rate_eq,rate_lt v ab];ring
    · rw [rate_lt v cb,rate_gt v cb];ring
  · rw [h rfl,rate_eq]
    rcases lt_trichotomy a c with ac|rfl|ca
    · rw [rate_lt v ac,rate_gt v ac];ring
    · rw [rate_eq,j rfl];ring
    · rw [rate_gt v ca,rate_lt v ca];field_simp;ring
  · rw [rate_lt v ba,rate_gt v ba]
    rcases lt_trichotomy b c with bc|rfl|cb
    · rw [rate_lt v bc,rate_gt v bc];ring
    · rw [j rfl,rate_eq,rate_gt v ba];field_simp;ring
    · rw [rate_lt v cb,rate_gt v cb,rate_gt v (cb.trans ba)];ring

lemma op_braid (hv : v≠0) (i j : I) (h : i.val+1 = j.val) (f : V K) :
    op v i (op v j (op v i f)) = op v j (op v i (op v j f)) := by
  obtain ⟨e,e1,e2,e3⟩ := adjacent_indices h
  funext a
  have hcrit := critical hv (a i.castSucc) (a i.succ) (a j.succ)
    (f a) (f (flipAt a i)) (f (flipAt a j))
    (fun h => congrArg f (flip_same h)) (fun h => congrArg f (flip_same (by rw [flat,← e];exact h)))
  simp only [op,flip_twice,flip_braid a i j h]
  simp only [flip_left,flip_right, flip_ne _ j i.castSucc e1 e2,flip_ne _ i j.succ e2.symm e3.symm]
  have ej (u : U) : flipAt u j i.succ = u j.succ := by rw [e,flip_left]
  simp only [ej,flip_right, flip_ne _ j i.castSucc e1 e2,
    flip_ne _ i j.succ e2.symm e3.symm,← e]
  linear_combination hcrit
end Immanant
