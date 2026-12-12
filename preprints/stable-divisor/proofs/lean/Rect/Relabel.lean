/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.MinorTest
import Rect.Straighten

/-!
# Moving a submatrix into the principal block

The same argument treats a prescribed subset of a routing. Labels that are
not moved by the shuffle stay in the base monomial.
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

variable {k m n r : ℕ} {z : ℤ}

def changeLabels (B : Table m) (ρ κ : Perm (Fin m)) : Table m :=
  Finsupp.equivFunOnFinite.symm (fun w => B (ρ w.1,κ w.2))

@[simp] lemma change_apply (B : Table m) (ρ κ : Perm (Fin m)) (x : Cell m) :
    changeLabels B ρ κ x = B (ρ x.1,κ x.2) := rfl

lemma changed (r : ℕ) (B : Table m) (ρ κ : Perm (Fin m)) :
    signed r (changeLabels B ρ κ) = (sgn κ ^ r * sgn ρ ^ r) * signed r B := by
  have he : mfact (changeLabels B ρ κ) = mfact B := by
    unfold mfact
    exact Fintype.prod_equiv (ρ.prodCongr κ) _ _ (fun _ => rfl)
  let M : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun i j => B (i,j)
  rw [signed,signed,he]
  have hb : expOf M = B := by ext ⟨i,j⟩; rfl
  have hb' : expOf ((M.submatrix ρ id).submatrix id κ) = changeLabels B ρ κ := by
    ext ⟨i,j⟩; rfl
  rw [←hb']
  conv_rhs =>
    arg 2
    arg 2
    rw [←hb]
  change _ * detCoeff r ((M.submatrix ρ id).submatrix id κ) =
    _ * (_ * detCoeff r M)
  rw [detCoeff_permCols,detCoeff_permRows]
  ring

lemma align {f g : Fin k → Fin m} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ ρ : Perm (Fin m), ∀ i, ρ (f i) = g i := by
  classical
  let F := Equiv.ofInjective f hf
  let G := Equiv.ofInjective g hg
  let L := F.symm.trans G
  refine ⟨L.extendSubtype,fun i => ?_⟩
  have hi : f i ∈ Set.range f := ⟨i,rfl⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ hi]
  change (L (F i)).val = _
  rw [show L (F i) = G i by simp [L]]
  rfl

lemma align_table (B : Table m) (v u f : Fin k → Fin m) (ρ κ : Perm (Fin m))
    (hr : ∀ i, ρ (f i) = v i) (hc : ∀ i, κ (f i) = u i) (π : Perm (Fin k)) :
    B + links v u π = changeLabels (changeLabels B ρ κ + links f f π) ρ.symm κ.symm := by
  ext ⟨i,j⟩
  obtain ⟨a,rfl⟩ := ρ.surjective i
  obtain ⟨b,rfl⟩ := κ.surjective j
  simp only [Finsupp.add_apply,change_apply, Equiv.symm_apply_apply, links,arm,
    Finsupp.finsetSum_apply,Finsupp.single_apply,Prod.mk.injEq,←hr,←hc,Equiv.apply_eq_iff_eq]

theorem test_any (hk : 0 < k) (hd : ∀ d : Table m, z ∣ signed r d)
    (B : Table m) (v u : Fin k → Fin m) :
    (rising (r+1) k : ℤ) * z ∣ testSum (r+1) B v u := by
  by_cases h : testSum (r+1) B v u = 0
  · rw [h]; exact dvd_zero _
  obtain ⟨hv,hu⟩ := test_inj B h
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective _ hv
  let e := cutting hkm
  let f := left e
  have hf : Function.Injective f := fun _ _ hh => Sum.inl.inj (e.injective hh)
  obtain ⟨ρ,hr⟩ := align hf hv
  obtain ⟨κ,hc⟩ := align hf hu
  let B' := changeLabels B ρ κ
  have he : testSum (r+1) B v u = (sgn κ.symm ^ (r+1) * sgn ρ.symm ^ (r+1)) *
      testSum (r+1) B' f f := by
    rw [testSum,testSum,mul_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [align_table B v u f ρ κ hr hc π,changed,mul_left_comm]
  rw [he]
  exact dvd_mul_of_dvd_right (test_principal e hk hd B') _

lemma alt_links (B : Table m) (v u : Fin n → Fin m) (τ : Perm (Fin n)) (e : Fin k ↪ Fin n) :
    ∃ C : Table m, ∀ r, alt (fun σ => signed r (B + links v u σ)) τ e =
      testSum r C (v ∘ e) (u ∘ τ ∘ e) := by
  classical
  let S := univ.map e
  let f := fun i => Finsupp.single (v i,u (τ i)) (1 : ℕ)
  refine ⟨B + ∑ i ∈ Sᶜ, f i, fun r => ?_⟩
  rw [alt,testSum]
  refine sum_congr rfl fun π _ => ?_
  have hh : links v u (τ * π.viaEmbedding e) =
      ∑ i ∈ Sᶜ, f i + links (v ∘ e) (u ∘ τ ∘ e) π := by
    rw [links,arm,←sum_compl_add_sum S]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hne : i ∉ Set.range e := by simpa [S] using hi
      rw [Perm.mul_apply,Perm.viaEmbedding_apply_of_notMem _ _ _ hne]
    · rw [show S = _ from rfl, sum_map]
      simp only [Perm.mul_apply,Perm.viaEmbedding_apply,links,arm,Function.comp_apply]
  rw [hh,add_assoc]

end Rect
end
