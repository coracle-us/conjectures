import Imports

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace LogDet

open Matrix

variable {V : Type*} [DecidableEq V]

def minor (A : Matrix V V ℝ) (s : Finset V) : ℝ :=
  (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det

lemma minor_pos {A : Matrix V V ℝ} (hA : A.PosDef) (s : Finset V) : 0 < minor A s :=
  (hA.submatrix (show Function.Injective (fun i : s => i.val) from Subtype.val_injective)).det_pos

lemma oneTest {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℝ} (hD : D.PosDef) (b : n → ℝ) (j : n) (u : ℝ)
    [Invertible D] :
    2 * u * b j - u ^ 2 * D j j ≤ b ⬝ᵥ ((⅟D) *ᵥ b) := by
  let w := (⅟D) *ᵥ b
  let c : n → ℝ := Pi.single j 1
  have hDw : D *ᵥ w = b := by
    unfold w
    rw [mulVec_mulVec, mul_invOf_self, one_mulVec]
  have htr : Dᵀ = D := by
    ext i k
    simpa only [transpose_apply, star_trivial] using hD.isHermitian.apply i k
  have hcw : c ⬝ᵥ (D *ᵥ w) = b j := by
    rw [hDw]
    simp [c]
  have hwc : w ⬝ᵥ (D *ᵥ c) = b j := by
    rw [dotProduct_mulVec, ← mulVec_transpose, htr, hDw]
    simp [c]
  have hcc : c ⬝ᵥ (D *ᵥ c) = D j j := by
    simp [c]
  have hww : w ⬝ᵥ (D *ᵥ w) = b ⬝ᵥ ((⅟D) *ᵥ b) := by
    rw [hDw, dotProduct_comm]
  have hh := hD.posSemidef.dotProduct_mulVec_nonneg (w - u • c)
  rw [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    hcw, hwc, hcc, hww] at hh
  simp only [smul_eq_mul] at hh
  linarith

def grow {s : Finset V} {x : V} (hx : x ∉ s) : (Unit ⊕ s) ≃ ↥(insert x s : Finset V) :=
  Equiv.ofBijective
    (Sum.elim (fun _ => ⟨x, mem_insert_self x s⟩)
      (fun j : s => ⟨j.val, mem_insert_of_mem j.property⟩)) (by
        constructor
        · intro a b he
          have he' := congrArg Subtype.val he
          cases a with
          | inl a =>
            cases b with
            | inl b => rfl
            | inr b =>
              change x = b.val at he'
              exact (hx (he'.symm ▸ b.property)).elim
          | inr a =>
            cases b with
            | inl b =>
              change a.val = x at he'
              exact (hx (he' ▸ a.property)).elim
            | inr b => exact congrArg Sum.inr (Subtype.ext he')
        · intro a
          rcases mem_insert.mp a.property with he | hm
          · exact ⟨Sum.inl (), Subtype.ext he.symm⟩
          · exact ⟨Sum.inr ⟨a.val, hm⟩, rfl⟩)

theorem minor_insert_le {A : Matrix V V ℝ} (hA : A.PosDef) {s : Finset V}
    {i j : V} (hi : i ∉ s) (hj : j ∈ s) (u : ℝ) :
    minor A (insert i s) ≤ minor A s * (A i i - 2 * u * A j i + u ^ 2 * A j j) := by
  let D := A.submatrix (fun x : s => x.val) (fun x : s => x.val)
  have hD : D.PosDef := hA.submatrix Subtype.val_injective
  let P : Matrix Unit Unit ℝ := of fun _ _ => A i i
  let Q : Matrix Unit s ℝ := of fun _ y => A y.val i
  let b : s → ℝ := fun y => A y.val i
  have he : minor A (insert i s) = (fromBlocks P Q Qᵀ D).det := by
    unfold minor
    rw [← det_submatrix_equiv_self (grow hi)]
    congr 1
    ext a c
    cases a <;> cases c
    · rfl
    · rename_i a c
      change A i c.val = A c.val i
      simpa using hA.isHermitian.apply c.val i
    · rfl
    · rfl
  let _ := hD.isUnit.invertible
  rw [he, det_fromBlocks₂₂, det_unique (n := Unit), Matrix.sub_apply, Matrix.mul_assoc]
  change D.det * (A i i - (b ⬝ᵥ ((⅟D) *ᵥ b))) ≤ D.det * _
  apply mul_le_mul_of_nonneg_left _ hD.det_pos.le
  have htest := oneTest hD b ⟨j, hj⟩ u
  change 2 * u * A j i - u ^ 2 * A j j ≤ b ⬝ᵥ ((⅟D) *ᵥ b) at htest
  linarith

end LogDet
