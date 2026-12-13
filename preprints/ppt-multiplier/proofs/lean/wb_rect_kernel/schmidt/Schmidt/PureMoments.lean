import Schmidt.Contractions

/-!
# Swap coordinates of a partially transposed ket projector
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset

variable {I J : Type} [DecidableEq I] [DecidableEq J]

theorem swap_both : swapAB I J = flipOp (I × J) := by
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨u,v⟩,⟨s,t⟩⟩
  simp only [swapAB,box_entry,flip_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

variable [Fintype I] [Fintype J]

theorem swapA_left (X : Op (I × J)) (x z : I × I) (y w : J × J) :
    (swapA I J * X) (join x y) (join z w) = X (join x.swap y) (join z w) := by
  rw [mul_apply,sum_join]
  rw [sum_eq_single_of_mem x.swap (mem_univ _)]
  · rw [sum_eq_single_of_mem y (mem_univ _)]
    · simp [swapA,box_apply,flipOp,perm_apply]
    · intro t _ ht
      rw [swapA,box_apply,Matrix.one_apply,if_neg (Ne.symm ht),mul_zero,zero_mul]
  · intro s _ hs
    apply sum_eq_zero
    intro t _
    rw [swapA,box_apply,flipOp,perm_apply,if_neg (show (Equiv.prodComm I I) x ≠ s from Ne.symm hs),zero_mul,zero_mul]

theorem swapB_left (X : Op (I × J)) (x z : I × I) (y w : J × J) :
    (swapB I J * X) (join x y) (join z w) = X (join x y.swap) (join z w) := by
  rw [mul_apply,sum_join]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · rw [sum_eq_single_of_mem y.swap (mem_univ _)]
    · simp [swapB,box_apply,flipOp,perm_apply]
    · intro t _ ht
      rw [swapB,box_apply,flipOp,perm_apply,if_neg (show (Equiv.prodComm J J) y ≠ t from Ne.symm ht),mul_zero,zero_mul]
  · intro s _ hs
    apply sum_eq_zero
    intro t _
    rw [swapB,box_apply,Matrix.one_apply,if_neg (Ne.symm hs),zero_mul,zero_mul]

theorem moment_first (X : Op (I × J)) :
    (swapA I J * pt X).trace = (reduceB X).trace := by
  rw [Matrix.trace,sum_join,sum_comm,Matrix.trace]
  apply sum_congr rfl
  intro y _
  simp only [diag_apply,swapA_left,reduceB_apply,Fintype.sum_prod_type]
  exact sum_comm

theorem moment_second (X : Op (I × J)) :
    (swapB I J * pt X).trace = (reduceA X).trace := by
  rw [Matrix.trace,sum_join,Matrix.trace]
  apply sum_congr rfl
  intro x _
  simp only [diag_apply,swapB_left,reduceA_apply,Fintype.sum_prod_type]
  exact sum_comm

variable {a b d : ℕ}

theorem pt_pure_moments (M : Rect.Bip a b) :
    Moments (pt (pureOp M)) (energy M) (energy (Rect.secondMarginal M))
      (energy (Rect.firstMarginal M)) (Complex.normSq M.trace) := by
  constructor
  · rw [pt_trace,pure_trace]
  · rw [moment_first,reduceB_pure,pure_trace]
  · rw [moment_second,reduceA_pure,pure_trace]
  · rw [swap_both,←cap_swap,cap_pure]

theorem identity_energy (hd : 0 < d) :
    energy ((d:ℂ)⁻¹ • (1 : Sq (Fin d))) = (d:ℝ)⁻¹ := by
  have hc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  apply Complex.ofReal_injective
  rw [energy_cast,conjTranspose_smul,star_inv₀,star_natCast,conjTranspose_one,
    Matrix.smul_mul,one_mul,trace_smul,trace_smul,trace_one,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ hc,mul_one,Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem pt_uniform_moments (ha : 0 < a) (hb : 0 < b) {M : Rect.Bip a b}
    (hm : Rect.Uniform M) :
    Moments (pt (pureOp M)) (energy M) (b:ℝ)⁻¹ (a:ℝ)⁻¹ 1 := by
  have h := pt_pure_moments M
  rw [hm.1,hm.2,identity_energy ha,identity_energy hb,hm.trace ha,map_one] at h
  exact h

end Schmidt
