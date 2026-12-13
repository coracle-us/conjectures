import Pivot.Away
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


omit [Fintype V] [DecidableEq V] in
lemma uniq {t : Box V} {z i j : V} (hi : joined z t i) (hj : joined z t j) : i=j :=
  (t.1 0).injective ((hi 0).trans (hj 0).symm)

lemma sole (p : ℕ) {z i : V} {t : Box V} (h : joined z t i) :
    weight p z t = (p.ascFactorial 4 : ℤ) * signP t.1 := by
  have he : marks z (arm t.1 i) = univ := by
    ext k
    simp only [mem_marks,arm,h k,mem_univ]
  rw [weight,prod_eq_single i]
  · rw [he,card_univ,show Fintype.card K = 4 by decide,mul_comm]
  · intro j _ hn
    have hz : marks z (arm t.1 j) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      exact hn ((t.1 k).injective (((mem_marks ..).mp hk).trans (h k).symm))
    simp [hz]
  · simp

lemma split_t (p : ℕ) (z : V) (t : Box V) :
   weight p z t * br (openBox p z t) = away p z t +
     (p.ascFactorial 4 : ℤ) * ∑ i, signP t.1 * br (fixed p z t i) := by
  by_cases h : ∃ i, joined z t i
  · have hnot : ¬(openBox p z t ∧ scattered z t) := fun w => w.2 h
    obtain ⟨i,hi⟩ := h
    rw [away,brF hnot,mul_zero,zero_add,sum_eq_single i]
    · rw [fixed,br_and,brT hi,mul_one,sole p hi,mul_assoc]
    · intro j _ hn
      rw [brF (fun hj => hn (uniq hj.2 hi)),mul_zero]
    · simp
  · have hz (i : V) : ¬fixed p z t i := fun e => h ⟨i,e.2⟩
    simp only [away,br_and,brT (show scattered z t from h),mul_one,brF (hz _),
      mul_zero,sum_const_zero,add_zero]

theorem reduce_point (hp : 5 ≤ p) (hv : Fintype.card V = 2*p+1) (z : V) :
  total V (p-2) = (∑ t, away p z t) +
     (p.ascFactorial 4 : ℤ) * ((2*(p:ℤ)+1) * centre p z z) := by
  rw [change_col hp hv z]
  simp_rw [split_t]
  rw [sum_add_distrib,← mul_sum,sum_comm (s:=univ) (t:=univ)
    (f:=fun (t : Box V) (i : V) => signP t.1 * br (fixed p z t i))]
  have trans (i : V) : centre p z i = centre p z z := by
    simpa using shift_centre (p:=p) (swap z i) (Equiv.refl V) z z
  change _ + _ * ∑ i, centre p z i = _
  simp_rw [trans]
  rw [sum_const,card_univ,hv,nsmul_eq_mul]
  push_cast
  rfl

lemma reduce_both [Fact p.Prime] (hp : 5 ≤ p) :
    let K0 := centre p (none : Nodes p) none
    (p:ℤ)^4 ∣ K0 ∧
    total (Nodes p) (p-2) ≡ 6*(p:ℤ)*K0 [ZMOD (p:ℤ)^6] := by
  dsimp only
  refine ⟨centre_four hp,?_⟩
  rw [reduce_point hp size none]
  have hd := centre_four hp
  have h := Int.modEq_zero_iff_dvd.mpr (away_six hp)
  apply (h.add_right _).trans
  rw [zero_add,Int.modEq_iff_dvd]
  obtain ⟨c,hc⟩ := hd
  rw [hc]
  refine ⟨(-(2*(p:ℤ)^3+13*(p:ℤ)^2+28*(p:ℤ)+23))*c,?_⟩
  norm_num [Nat.ascFactorial_succ]
  ring

end Pivot
