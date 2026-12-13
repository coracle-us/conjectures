import Schmidt.Energy
import Rect.Swap

/-!
# Elementary unitaries

Permutation matrices, a one-coordinate phase and a two-coordinate
mixing unitary suffice to determine the one-pair commutant.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset
open scoped Kronecker

variable {I : Type} [DecidableEq I]

def perm (p : Equiv.Perm I) : Sq I := of fun i j => if p i = j then 1 else 0

theorem perm_apply (p : Equiv.Perm I) (i j : I) :
    perm p i j = if p i = j then 1 else 0 := rfl

theorem perm_adjoint (p : Equiv.Perm I) : (perm p)ᴴ = perm p.symm := by
  ext i j
  simp [perm_apply,Equiv.eq_symm_apply,eq_comm]

theorem perm_kron (p : Equiv.Perm I) : perm p ⊗ₖ perm p = perm (p.prodCongr p) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [kronecker_apply,perm_apply,Equiv.prodCongr_apply]
  split_ifs <;> simp_all

theorem move_two {i j k l : I} (h : i ≠ j) (g : k ≠ l) :
    ∃ p : Equiv.Perm I, p i = k ∧ p j = l := by
  let e := Equiv.swap i k
  have he : e i = k := Equiv.swap_apply_left _ _
  have hj : k ≠ e j := fun hf => h (e.injective (he.trans hf))
  refine ⟨e.trans (Equiv.swap (e j) l),?_,?_⟩
  · rw [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hj g]
  · exact Equiv.swap_apply_left _ _

def phase (m i : I) : ℂ := if m = i then Complex.I else 1

theorem phase_one (m i j : I) : phase m i * phase m j = 1 ↔ m ≠ i ∧ m ≠ j := by
  have h : Complex.I ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    norm_num at hi
  unfold phase
  split_ifs <;> norm_num [Complex.I_mul_I,h] <;> grind

variable [Fintype I]

theorem perm_left (p : Equiv.Perm I) (X : Sq I) (i j : I) :
    (perm p * X) i j = X (p i) j := by
  simp [mul_apply,perm_apply]

theorem perm_right (p : Equiv.Perm I) (X : Sq I) (i j : I) :
    (X * perm p) i (p j) = X i j := by
  simp [mul_apply,perm_apply]

theorem unitary_perm (p : Equiv.Perm I) : Unitary (perm p) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose,perm_adjoint]
  ext i j
  rw [perm_left,perm_apply,Equiv.symm_apply_apply,Matrix.one_apply]

theorem unitary_phase (m : I) : Unitary (diagonal (phase m)) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose]
  ext i j
  rw [diagonal_mul,conjTranspose_apply,diagonal_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    by_cases hi : m = i <;> simp [phase,hi,Complex.I_mul_I]
  · simp [h,Ne.symm h]

def mixer (i j : I) : Sq I :=
  Rect.rootRatio 1 2 • (1 + Complex.I • perm (Equiv.swap i j))

theorem unitary_mixer (i j : I) : Unitary (mixer i j) := by
  let P := perm (Equiv.swap i j)
  have hp : Pᴴ = P := by rw [show P = _ from rfl,perm_adjoint,Equiv.symm_swap]
  have hh : P*P = 1 := by
    have h := (unitary_perm (Equiv.swap i j)).right
    change P * Pᴴ = 1 at h
    rwa [hp] at h
  have he : (1 + Complex.I • P) * (1 + Complex.I • P)ᴴ = (2:ℂ) • (1 : Sq I) := by
    rw [conjTranspose_add,conjTranspose_one,conjTranspose_smul,hp,Complex.star_def,
      Complex.conj_I,add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,
      Matrix.smul_mul,Matrix.mul_smul,hh,smul_smul,mul_neg,Complex.I_mul_I,
      neg_neg,one_smul,neg_smul,two_smul]
    abel
  apply Matrix.mem_unitaryGroup_iff.mpr
  change (Rect.rootRatio 1 2 • (1 + Complex.I • P)) *
    (Rect.rootRatio 1 2 • (1 + Complex.I • P))ᴴ = 1
  rw [conjTranspose_smul,Rect.star_root,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Rect.root_mul,he,smul_smul]
  norm_num

omit [Fintype I] in
theorem mixer_nonzero {i j : I} (h : i ≠ j) : mixer i j i i * mixer i j j i ≠ 0 := by
  have hr : Rect.rootRatio 1 2 ≠ 0 := by
    intro he
    have hs := Rect.root_mul 1 2
    rw [he] at hs
    norm_num at hs
  simp [mixer,perm_apply,Ne.symm h,hr,Complex.I_ne_zero]

end Schmidt
