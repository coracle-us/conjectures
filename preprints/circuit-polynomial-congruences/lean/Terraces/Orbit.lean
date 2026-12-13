import Terraces.Kernel
/-! Retain the cost of removed bundles and recur on the fixed bundles. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)


open Module
open Rotation (Arc Shifts Params Forms States Other Space choice offset ends remaining cross
  translate step weight Live Stay)
variable {p : ℕ} [Fact p.Prime] {A B M : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]

abbrev score (p : ℕ) (M : Type) [Fintype M] [DecidableEq M] [Fact p.Prime] (j : B → Arc A) :=
  weight (cross M ∘ j) (remaining (p:=p)) step choice

lemma full_shift (hp : 3 ≤ p) (ha : 1 ≤ Fintype.card A)
    (j : B → Arc A) (inj : Function.Injective j)
    (h r : ℕ) (hr : 2*r ≤ h) (hh : h+Fintype.card B = Fintype.card A * (Fintype.card A - 1))
    (y : ℤ[X]) (hy : y ∈ removed p h r) (x : States p B (Other p A M) (A × M)) :
    ∑ z, y * score p M j (Rotation.translate z x) ∈ steps p (Fintype.card A) (Fintype.card M) := by
  classical
  rw [← mul_sum]
  simp only [score,Rotation.translate_weight,Rotation.signed]
  by_cases hx : routes (Edge p M j) x.1
  · let t := finrank (ZMod p) (grad p (fun i => (j i).val)).range
    let v := Fintype.card B + Fintype.card A * Fintype.card M
    let n := Fintype.card A
    have ht : t ≤ v := by
      have e := (grad p (fun i => (j i).val)).range.finrank_le
      rw [finrank_pi] at e
      exact le_trans e (Nat.le_add_right _ _)
    have hb : Fintype.card B ≤ t*(t+1) := rank_bound hp j inj
    have hh' : n*(n-1) ≤ h+t*(t+1) := hh ▸ Nat.add_le_add_left hb h
    have hv : h+v = n*(n-1) + n*Fintype.card M := by
      unfold v n; rw [← add_assoc,hh]
    have he := affine x.1 (Change p A B M) (Rotation.volts B Rotation.step choice x.2) t
      (dim_ker j x.1 hx)
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_prod] at he
    apply spend (by omega : 2 ≤ p) ha hr hh' ht hv
    apply Ideal.mul_mem_mul hy
    unfold Edge at hx
    simpa only [hx,ite_true] using he
  · unfold Edge at hx
    simp [hx]

lemma spend_all (hp : 3 ≤ p) (ha : 1 ≤ Fintype.card A)
    (j : B → Arc A) (inj : Function.Injective j)
    (h r : ℕ) (hr : 2*r ≤ h) (hh : h+Fintype.card B = Fintype.card A * (Fintype.card A - 1))
    (y : ℤ[X]) (hy : y ∈ removed p h r) :
    y * ∑ x, score p M j x ∈ steps p (Fintype.card A) (Fintype.card M) := by
  classical
  induction n : Fintype.card B using Nat.strong_induction_on generalizing B h r y with
  | h n ih =>
    subst n
    rw [mul_sum]
    refine Rotation.sum_mem_of_fixed (G:=Shifts p B (A × M)) (S:=States p B (Other p A M) (A × M))
      univ Rotation.translate Rotation.translate_add Rotation.translate_zero (fun _ _ _ => mem_univ _)
      (fun x => y * score p M j x) _ (fun x _ => full_shift hp ha j inj h r hr hh y hy x) ?_
    rintro ⟨d,a⟩ hne
    by_cases h0 : a = 0
    · subst a
      have hd : d ≠ 0 := fun eq => hne (Prod.ext eq rfl)
      obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra! hj
        exact hd (funext hj)
      have lt : Fintype.card (Stay d) < Fintype.card B :=
        Fintype.card_subtype_lt (p:=fun i => ¬d i≠0) (not_not.mpr hi)
      have hs : Fintype.card B = Fintype.card (Live d) + Fintype.card (Stay d) := by
        have le := Fintype.card_subtype_le (fun i => d i≠0)
        unfold Live Stay
        rw [Fintype.card_subtype_compl (fun i => d i≠0)]
        omega
      have eq : Rotation.fixedSum univ Rotation.translate (fun x => y * score p M j x) (d,0) =
          y * Rotation.fixedSum univ Rotation.translate (score p M j) (d,0) := by
        simp only [Rotation.fixedSum,mul_sum,mul_ite,mul_zero]
      rw [eq,score,Rotation.parts_sum,← mul_assoc,Finset.mul_sum _ _ y,sum_mul]
      apply Ideal.sum_mem
      intro π _
      obtain ⟨s,hs',hh'⟩ := live hp (cross M ∘ j)
        (fun i => fun h => (j i).property (Sum.inl.inj h)) d π
      have he := Ideal.mul_mem_mul hy hh'
      rw [combine_removed hr hs'] at he
      exact ih _ lt (fun i : Stay d => j i) (inj.comp Subtype.val_injective)
        (h+Fintype.card (Live d)) (r+s) (by omega) (by omega) _ he rfl
    · rw [Rotation.fixedSum, sum_eq_zero]
      · exact Ideal.zero_mem _
      · intro x _
        split_ifs with eq
        · exact (h0 ((Rotation.translate_fixed _ _).mp eq).2).elim
        · rfl

theorem complete (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (A M : Type)
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] (ha : 1 ≤ Fintype.card A) :
    ∑ x, score p M (id : Arc A → Arc A) x ∈ steps p (Fintype.card A) (Fintype.card M) := by
  simpa only [one_mul] using spend_all (M:=M) hp ha id Function.injective_id 0 0
    (by simp) (by rw [zero_add,Rotation.arc_card]) 1 (by simp [removed])

end Terraces
