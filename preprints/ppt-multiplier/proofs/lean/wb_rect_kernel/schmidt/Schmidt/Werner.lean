import Schmidt.Box

/-!
# Two invariant pairs

Taking blocks in the other pair leaves the one-pair commutant.
Consequently a two-pair invariant matrix is a linear combination
of the identity and the three nontrivial partial swaps.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset
open scoped Kronecker

variable {I J : Type}

def leftBlock (X : Op (I × J)) (y w : J × J) : Op I :=
  of fun x z => X (join x y) (join z w)

def rightBlock (X : Op (I × J)) (x z : I × I) : Op J :=
  of fun y w => X (join x y) (join z w)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {X Y : Op (I × J)}

theorem Werner.left (h : Werner X) (y w : J × J) : PairInv (leftBlock X y w) := by
  intro U hu
  have he := h U 1 hu (unitary _).one_mem
  rw [localW_box,one_kronecker_one] at he
  ext x z
  have hh : (box (U ⊗ₖ U) (1 : Op J) * X) (join x y) (join z w) =
      (X * box (U ⊗ₖ U) (1 : Op J)) (join x y) (join z w) := by rw [he]
  rw [mul_apply,mul_apply,sum_join,sum_join] at hh
  simp [box_apply,Matrix.one_apply] at hh
  simpa only [mul_apply,leftBlock,of_apply,kroneckerMap_apply] using hh

theorem Werner.right (h : Werner X) (x z : I × I) : PairInv (rightBlock X x z) := by
  intro V hv
  have he := h 1 V (unitary _).one_mem hv
  rw [localW_box,one_kronecker_one] at he
  ext y w
  have hh : (box (1 : Op I) (V ⊗ₖ V) * X) (join x y) (join z w) =
      (X * box (1 : Op I) (V ⊗ₖ V)) (join x y) (join z w) := by rw [he]
  rw [mul_apply,mul_apply,sum_join,sum_join] at hh
  conv_lhs at hh => rw [sum_comm]
  conv_rhs at hh => rw [sum_comm]
  simp [box_apply,Matrix.one_apply] at hh
  simpa only [mul_apply,rightBlock,of_apply,kroneckerMap_apply] using hh

theorem Werner.two_blocks (h : Werner X) {p q : I} (hpq : p ≠ q) :
    X = box 1 (rightBlock X (p,q) (p,q)) + box (flipOp I) (rightBlock X (p,q) (q,p)) := by
  apply join_ext
  intro x z y w
  have he := (h.left y w).form hpq
  have hh : leftBlock X y w x z =
      ((leftBlock X y w (p,q) (p,q)) • (1 : Op I) +
       (leftBlock X y w (p,q) (q,p)) • flipOp I) x z := by rw [←he]
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_comm (leftBlock X y w (p,q) (p,q)),mul_comm (leftBlock X y w (p,q) (q,p))] at hh
  rw [Matrix.add_apply,box_apply,box_apply]
  exact hh

theorem Werner.form [Nontrivial I] [Nontrivial J] (h : Werner X) :
    ∃ c u v w : ℂ, X = (c • 1 + v • swapB I J) + (u • swapA I J + w • swapAB I J) := by
  obtain ⟨p,q,hpq⟩ := exists_pair_ne I
  obtain ⟨s,t,hst⟩ := exists_pair_ne J
  let A := rightBlock X (p,q) (p,q)
  let B := rightBlock X (p,q) (q,p)
  refine ⟨A (s,t) (s,t),B (s,t) (s,t),A (s,t) (t,s),B (s,t) (t,s),?_⟩
  have ha : PairInv A := h.right _ _
  have hb : PairInv B := h.right _ _
  calc
    X = box 1 A + box (flipOp I) B := h.two_blocks hpq
    _ = _ := by
      conv_lhs => rw [ha.form hst,hb.form hst]
      simp only [box_right_add,box_right_scale,box_one,swapA,swapB,swapAB]

theorem Werner.add (h : Werner X) (g : Werner Y) : Werner (X+Y) := by
  intro U V hu hv
  rw [mul_add,add_mul,h U V hu hv,g U V hu hv]

theorem Werner.sub (h : Werner X) (g : Werner Y) : Werner (X-Y) := by
  intro U V hu hv
  rw [mul_sub,sub_mul,h U V hu hv,g U V hu hv]

theorem Werner.scale (h : Werner X) (c : ℝ) : Werner (c • X) := by
  intro U V hu hv
  rw [Matrix.smul_mul,Matrix.mul_smul,h U V hu hv]

theorem swapA_werner : Werner (swapA I J) := pair_flip.box pair_one
theorem swapB_werner : Werner (swapB I J) := pair_one.box pair_flip
theorem swapAB_werner : Werner (swapAB I J) := pair_flip.box pair_flip

omit [Fintype I] [Fintype J] in
theorem swapA_adjoint : (swapA I J)ᴴ = swapA I J := by
  rw [swapA,box_adjoint,conjTranspose_one,flip_adjoint]

omit [Fintype I] [Fintype J] in
theorem swapB_adjoint : (swapB I J)ᴴ = swapB I J := by
  rw [swapB,box_adjoint,conjTranspose_one,flip_adjoint]

omit [Fintype I] [Fintype J] in
theorem swapAB_adjoint : (swapAB I J)ᴴ = swapAB I J := by
  rw [swapAB,box_adjoint,flip_adjoint,flip_adjoint]

end Schmidt
