import Schmidt.Permutations

/-!
# The one-pair Werner commutant

A phase separates unordered pairs. Permutations identify the off-diagonal
coefficients, and a two-coordinate mixer determines the diagonal value.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset
open scoped Kronecker

variable {I : Type} [DecidableEq I]

def flipOp (I : Type) [DecidableEq I] : Op I := perm (Equiv.prodComm I I)

theorem flip_apply (i j k l : I) :
    flipOp I (i,j) (k,l) = if (j,i) = (k,l) then 1 else 0 := rfl

theorem flip_adjoint : (flipOp I)ᴴ = flipOp I :=
  perm_adjoint _

variable [Fintype I]

theorem flip_square : flipOp I * flipOp I = 1 := by
  have h := (unitary_perm (Equiv.prodComm I I)).right
  change flipOp I * (flipOp I)ᴴ = 1 at h
  rwa [flip_adjoint] at h

def PairInv (X : Op I) : Prop :=
  ∀ U : Sq I, Unitary U → (U ⊗ₖ U) * X = X * (U ⊗ₖ U)

theorem pair_one : PairInv (1 : Op I) := by
  intro U _
  rw [mul_one,one_mul]

theorem pair_flip : PairInv (flipOp I) := by
  intro U _
  ext ⟨i,j⟩ ⟨k,l⟩
  unfold flipOp
  have he := perm_right (Equiv.prodComm I I) (U ⊗ₖ U) (i,j) (l,k)
  rw [perm_left]
  change ((U ⊗ₖ U) * perm (Equiv.prodComm I I)) (i,j) (k,l) =
    (U ⊗ₖ U) (j,i) (k,l)
  exact he.trans (mul_comm _ _)

variable {X : Op I}

theorem PairInv.support (h : PairInv X) {i j k l : I} (he : X (i,j) (k,l) ≠ 0) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hs (m : I) : (m ≠ i ∧ m ≠ j) ↔ (m ≠ k ∧ m ≠ l) := by
    have hh := congrArg (fun A : Op I => A (i,j) (k,l))
      (h (diagonal (phase m)) (unitary_phase m))
    simp only [diagonal_kronecker_diagonal,diagonal_mul,mul_diagonal] at hh
    rw [mul_comm (X (i,j) (k,l))] at hh
    have eq := mul_right_cancel₀ he hh
    rw [←phase_one,←phase_one,eq]
  have hi := hs i
  have hj := hs j
  have hk := hs k
  have hl := hs l
  grind

theorem PairInv.permute (h : PairInv X) (p : Equiv.Perm I) (i j k l : I) :
    X (p i,p j) (p k,p l) = X (i,j) (k,l) := by
  have he := h (perm p) (unitary_perm p)
  rw [perm_kron] at he
  let q := p.prodCongr p
  have hh := congrArg (fun A : Op I => A (i,j) (q (k,l))) he
  change (perm q * X) (i,j) (q (k,l)) = (X * perm q) (i,j) (q (k,l)) at hh
  rw [perm_left,perm_right] at hh
  exact hh

theorem PairInv.diagonal (h : PairInv X) {i j : I} (hij : i ≠ j) :
    X (i,i) (i,i) = X (i,j) (i,j) + X (i,j) (j,i) := by
  let U := mixer i j
  let T := U ⊗ₖ U
  have hl : (T * X) (i,j) (i,i) = T (i,j) (i,i) * X (i,i) (i,i) := by
    rw [mul_apply]
    refine sum_eq_single_of_mem _ (mem_univ (i,i)) ?_
    rintro ⟨k,l⟩ _ hn
    have hz : X (k,l) (i,i) = 0 := by
      by_contra he
      rcases h.support he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
    rw [hz,mul_zero]
  have hr : (X * T) (i,j) (i,i) = X (i,j) (i,j) * T (i,j) (i,i)
      + X (i,j) (j,i) * T (j,i) (i,i) := by
    rw [mul_apply,←sum_subset (subset_univ {(i,j),(j,i)}),sum_pair (by simp [hij])]
    rintro ⟨k,l⟩ _ hn
    have hz : X (i,j) (k,l) = 0 := by
      by_contra he
      rcases h.support he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hn
    rw [hz,zero_mul]
  have hT : T * X = X * T := h U (unitary_mixer i j)
  rw [hT,hr] at hl
  simp only [T,kronecker_apply] at hl
  rw [mul_comm (U j i) (U i i),←add_mul,mul_comm (U i i * U j i)] at hl
  exact (mul_right_cancel₀ (mixer_nonzero hij) hl).symm

theorem PairInv.form (h : PairInv X) {p q : I} (hpq : p ≠ q) :
    X = X (p,q) (p,q) • (1 : Op I) + X (p,q) (q,p) • flipOp I := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    Matrix.one_apply,flip_apply]
  by_cases hd : (i,j) = (k,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
    by_cases hij : i = j
    · subst j
      have he := h.permute (Equiv.swap p i) p p p p
      rw [Equiv.swap_apply_left] at he
      simp only [↓reduceIte,mul_one,he,h.diagonal hpq]
    · obtain ⟨e,hi,hj⟩ := move_two hpq hij
      have he := h.permute e p q p q
      rw [hi,hj] at he
      simp [he,Ne.symm hij]
  · by_cases hf : (j,i) = (k,l)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
      have hij : i ≠ j := fun he => hd (by rw [he])
      obtain ⟨e,hi,hj⟩ := move_two hpq hij
      have he := h.permute e p q q p
      rw [hi,hj] at he
      rw [if_neg hd,if_pos rfl,mul_zero,zero_add,mul_one,he]
    · have hz : X (i,j) (k,l) = 0 := by
        by_contra he
        rcases h.support he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
      rw [if_neg hd,if_neg hf,hz,mul_zero,mul_zero,add_zero]

end Schmidt
