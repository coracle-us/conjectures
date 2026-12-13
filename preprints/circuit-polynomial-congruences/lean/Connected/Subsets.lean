import Cumulants.Difference
/-! Functions on finite sets. Exempt coordinates have no cost. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Ring (inverse)
variable {A R : Type} [DecidableEq A] [CommRing R]
variable {p : R} {B L : Finset A} {d : ℕ} {f g : Finset A → R}

def mark (U : Finset A) (c : R) (X : Finset A) : R := if U ⊆ X then c else 0

inductive Good (p : R) (L : Finset A) (d : ℕ) : (Finset A → R) → Prop where
  | basis (U : Finset A) (c : R) (hc : p^(d + #(U \ L)) ∣ c) : Good p L d (mark U c)
  | add {f g : Finset A → R} (hf : Good p L d f) (hg : Good p L d g) :
    Good p L d (fun X => f X + g X)

lemma Good.const (x : R) : Good p L 0 (fun _ => x) := by
  rw [show (fun _ : Finset A => x) = mark ∅ x by funext; simp [mark]]
  exact Good.basis _ _ (by simp)

lemma Good.zero : Good p L d (fun _ => 0) := by
  rw [show (fun _ : Finset A => (0:R)) = mark ∅ 0 by funext; simp [mark]]
  exact Good.basis _ _ (dvd_zero _)

lemma Good.congr (hf : Good p L d f) (h : ∀ X, f X = g X) : Good p L d g :=
  funext h ▸ hf

lemma Good.sum {I : Type} (S : Finset I) (F : I → Finset A → R)
    (h : ∀ i ∈ S, Good p L d (F i)) : Good p L d (fun X => ∑ i ∈ S, F i X) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Good.zero (p:=p) (L:=L) (d:=d))
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

lemma Good.mono (hf : Good p L d f) (h : L ⊆ B) : Good p B d f := by
  induction hf with
  | basis U c hc =>
    exact Good.basis _ _ ((pow_dvd_pow p (Nat.add_le_add_left
      (card_le_card (sdiff_subset_sdiff_right U h)) d)).trans hc)
  | add _ _ hf hg => exact hf.add hg

lemma Good.mul (hf : Good p L 0 f) (hg : Good p L 0 g) :
    Good p L 0 (fun X => f X * g X) := by
  induction hf with
  | add _ _ hf hg => simp only [add_mul]; exact hf.add hg
  | basis U c hc =>
    induction hg with
    | add _ _ hf hg => simp only [mul_add]; exact hf.add hg
    | basis V x hx =>
      have h : p^(0 + #((U ∪ V) \ L)) ∣ c*x := by
        rw [union_sdiff_distrib]
        have h' := mul_dvd_mul hc hx
        rw [← pow_add,zero_add,zero_add] at h'
        exact (pow_dvd_pow p (by rw [zero_add];exact card_union_le ..)).trans h'
      apply (Good.basis (U ∪ V) _ h).congr
      intro X
      simp only [mark,union_subset_iff]
      split_ifs <;> simp_all

lemma Good.sub (hf : Good p L 0 f) (hg : Good p L 0 g) :
    Good p L 0 (fun X => f X - g X) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Good.const (-1)).mul hg)

lemma Good.pay (hf : Good p L 0 f) (c : R) (hc : p^#(L \ B) ∣ c) :
    Good p B 0 (fun X => c * f X) := by
  induction hf with
  | add _ _ hf hg => simp only [mul_add];exact hf.add hg
  | basis U x hx =>
    have h : p^(0 + #(U \ B)) ∣ c * x := by
      have hs : U \ B ⊆ (L \ B) ∪ (U \ L) := by
        intro i hi
        simp only [mem_sdiff,mem_union] at *
        tauto
      have h' := mul_dvd_mul hc hx
      rw [← pow_add,zero_add] at h'
      exact (pow_dvd_pow p (by rw [zero_add];exact (card_le_card hs).trans (card_union_le ..))).trans h'
    apply (Good.basis U _ h).congr
    intro X
    simp [mark]

lemma Good.inv [Fintype A] (hf : Good p L 0 f) (hu : ∀ X, IsUnit (f X)) :
    Good p L 0 (fun X => inverse (f X)) := by
  have e (S : Finset (Finset A)) :
      ∃ g, Good p L 0 g ∧ ∀ X ∈ S, g X = inverse (f X) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,Good.const 0,by simp⟩
    | @insert X S _ ih =>
      obtain ⟨g,hg,he⟩ := ih
      refine ⟨_,hg.add (((Good.const 1).sub (hg.mul hf)).mul (Good.const (inverse (f X)))),?_⟩
      intro Y hY
      rcases mem_insert.mp hY with rfl|hy
      · rw [sub_mul,one_mul,mul_assoc,Ring.mul_inverse_cancel _ (hu _)]
        ring
      · rw [he _ hy,Ring.inverse_mul_cancel _ (hu _)]
        ring
  obtain ⟨g,hg,he⟩ := e univ
  exact hg.congr fun X => he _ (mem_univ X)

lemma Good.mark_one : Good (A:=A) p L 0 (mark L 1) :=
  .basis L 1 (by simp)

end Connected
