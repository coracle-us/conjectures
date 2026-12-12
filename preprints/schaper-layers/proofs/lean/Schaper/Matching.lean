import Schaper.Extract
import Schaper.Question
/-! # Counting bijections between colored sets and signing row permutations -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {α β : Type} {n : ℕ}
def fiberMatch {γ : Type} (A : α → γ) (B : β → γ) :
    {e : α ≃ β // ∀ i, B (e i) = A i} ≃
      ((w : γ) → ({i : α // A i = w} ≃ {j : β // B j = w})) where
  toFun e w := e.1.subtypeEquiv fun i => by rw [e.2 i]
  invFun f := ⟨((sigmaFiberEquiv A).symm.trans (sigmaCongrRight f)).trans
    (sigmaFiberEquiv B), fun i => (f (A i) ⟨i,rfl⟩).2⟩
  left_inv _ := by apply Subtype.ext; apply Equiv.ext; intro i; rfl
  right_inv f := by funext w; apply Equiv.ext; rintro ⟨i,rfl⟩; rfl

variable [Fintype α] [Fintype β]
def hist (A : α → Cell n) : Table n := ∑ i, Finsupp.single (A i) 1

lemma hist_at (A : α → Cell n) (w : Cell n) :
    hist A w = Fintype.card {i // A i = w} := by
  simp [hist,Finsupp.finsetSum_apply,Finsupp.single_apply,Fintype.card_subtype]



variable [DecidableEq α] [DecidableEq β]
lemma card_matches (A : α → Cell n) (B : β → Cell n) :
    Fintype.card {e : α ≃ β // ∀ i, B (e i) = A i} =
    if hist B = hist A then mfact (hist A) else 0 := by
  rw [Fintype.card_congr (fiberMatch A B)]
  split_ifs with he
  · rw [Fintype.card_pi,mfact]
    refine prod_congr rfl fun w _ => ?_
    have eq := DFunLike.congr_fun he.symm w
    rw [hist_at,hist_at] at eq
    rw [hist_at,Fintype.card_equiv (Fintype.equivOfCardEq eq)]
  · apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun f => he ?_⟩
    ext w
    rw [hist_at,hist_at]
    exact (Fintype.card_congr (f w)).symm

lemma signRows {δ : α → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (σ : (i : α) → Perm (δ i)) :
    Perm.sign (Perm.sigmaCongrRight σ) = ∏ i, Perm.sign (σ i) := by
  let G := fun s : Finset α => Perm.sigmaCongrRight (β:=δ)
    (fun i => if i ∈ s then σ i else 1)
  suffices H : ∀ s, Perm.sign (G s) = ∏ i ∈ s, Perm.sign (σ i) by
    simpa [G] using H univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : G ∅ = 1 := by
      apply Equiv.ext
      rintro ⟨a,b⟩
      change Sigma.mk a ((if a ∈ (∅ : Finset α) then σ a else 1) b) = _
      simp
    rw [he,Perm.sign_one,prod_empty]
  | @insert a s ha ih =>
    have he : G (insert a s) = G {a} * G s := by
      apply Equiv.ext
      rintro ⟨i,b⟩
      change Sigma.mk i ((if i ∈ insert a s then σ i else 1) b) =
        Sigma.mk i ((if i ∈ ({a}:Finset α) then σ i else 1)
          ((if i ∈ s then σ i else 1) b))
      by_cases h : i=a
      · subst i; simp [ha]
      · simp [h]
    rw [he,Perm.sign_mul,ih,prod_insert ha]
    congr 1
    symm
    have hx : ∀ b : δ a, G {a} ⟨a,b⟩ = ⟨a,σ a b⟩ := by
      intro b
      change Sigma.mk a ((if a ∈ ({a}:Finset α) then σ a else 1) b) = _
      simp
    apply Perm.sign_bij (fun b _ => Sigma.mk a b)
    · exact fun b _ _ => (hx b).symm
    · intro x y _ _ h; simpa using h
    rintro ⟨i,b⟩ h
    by_cases g : i=a
    · subst i
      refine ⟨b,?_,rfl⟩
      intro e; exact h (by rw [hx,e])
    · change Sigma.mk i ((if i ∈ ({a}:Finset α) then σ i else 1) b) ≠ _ at h
      simp [g] at h

end Schaper
end
