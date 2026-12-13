import Bridge.Costs
/-!
# Unipotent divisibility recovered after removing the factorial
-/
set_option autoImplicit false
noncomputable section
namespace Bridge
open Finset Carry
open scoped Nat

variable {p n a m z : ℕ}

lemma decompose (hp : p.Prime) (hn : 0 < n) (hu : n ≤ p^2) :
    ∃ a m, a*p+m=n ∧ a < p ∧ 1 ≤ m ∧ m ≤ p := by
  have hd := Nat.div_add_mod (n-1) p
  have hl := Nat.mod_lt (n-1) hp.pos
  refine ⟨(n-1)/p,(n-1)%p+1,?_,?_,by omega,by omega⟩
  · rw [mul_comm]
    omega
  · rw [Nat.div_lt_iff_lt_mul hp.pos,← sq]
    omega

lemma cost [Fact p.Prime] (hl : 1 ≤ a) (ha : a < p) (hm : 1 ≤ m) (hu : m ≤ p) :
    profile p (a*p+m-1) = PositiveSheet.e p a m := by
  rw [split_cost hl ha.le hm hu (by omega),ite_eq_right_iff.mpr (by intro h;omega),add_zero]

theorem normalized : Normalized := by
  intro p n h hp hp5 hu h1 h2 z hs
  let _ : Fact p.Prime := ⟨hp⟩
  have hn := Nat.pos_of_ne_zero h.out
  have hz := (common (p:=p) (by omega) hn (Nat.sub_le n 1) z).mp hs
  obtain ⟨a,m,rfl,ha,hm,ht⟩ := decompose hp hn hu
  by_cases hl : 1 ≤ a
  · have he : 3 ≤ a ∨ 2 ≤ m := by
      by_contra! hb
      rcases (show a=1 ∨ a=2 by omega) with rfl|rfl
      · rw [one_mul] at h1;omega
      · omega
    rw [cost hl ha hm ht] at hz
    exact dvd_trans (pow_dvd_pow _ hz) (Positive.in_range p a m hp hp5 hl ha hm ht he)
  · rw [show a=0 by omega,zero_mul,zero_add,short (by omega)] at hz
    simp [show z=0 by omega]

theorem extra : Extra := by
  intro p n h hp hl hu hd z hs
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := hd
  have hb1 : 5 ≤ b := by
    rw [hb,mul_comm p b] at hl
    exact Nat.le_of_mul_le_mul_right hl hp.pos
  have hb2 : b ≤ p := by
    rw [hb,sq] at hu
    exact Nat.le_of_mul_le_mul_left hu hp.pos
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [mul_comm,Nat.succ_mul] at hb
  subst n
  have hz := (common (p:=p) (by omega) (Nat.pos_of_ne_zero h.out) (Nat.sub_le _ 1) z).mp hs
  rw [cost (by omega) (by omega) hp.pos le_rfl] at hz
  exact dvd_trans (pow_dvd_pow _ (Nat.succ_le_succ hz))
    (Positive.at_multiple p a hp (by omega) (by omega))

theorem after : After := by
  intro p n h hp hp7 hl hu z hs
  let _ : Fact p.Prime := ⟨hp⟩
  rw [sq] at hl hu
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hl.le
  have hm : 1 ≤ m := by omega
  have ht : m < p := by omega
  have hz := (common (p:=p) (by omega) (Nat.pos_of_ne_zero h.out) (Nat.sub_le _ 1) z).mp hs
  rw [split_cost hp.pos le_rfl hm ht.le (by omega),PositiveSheet.e,
    ite_eq_right_iff.mpr (by intro h;omega),
    ite_eq_left_iff.mpr (by intro h;omega)] at hz
  have hd' := mul_dvd_mul (dvd_refl (p:ℤ)) (Positive.after_square p m hp hp7 hm ht.le)
  rw [← pow_succ'] at hd'
  exact dvd_trans (pow_dvd_pow _ (by omega)) hd'

end Bridge
