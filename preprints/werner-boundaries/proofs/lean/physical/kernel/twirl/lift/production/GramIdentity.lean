import Amplitude

/-! # The physical trace statistic is the Gram matrix of the amplitudes -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

theorem amplitude_gram (e : Others q ≃ β) (i j : ι) (x : Ket ι β) :
    inner ℂ (amplitude e i x) (amplitude e j x) = Y (proj x) i j := by
  classical
  let f : Word ι β → ℂ := fun u => average q j x u * conj (average q i x u)
  have hz : ∑ u : {u : Word ι β // ¬DistinctAway q u}, f u.val = 0 := by
    apply sum_eq_zero
    intro u _
    unfold f
    rw [repeated u.property,zero_mul]
  have he (p : Others q ↪ β) : ∑ a : β, f (fill q p a) =
      inner ℂ (amplitude e i x) (amplitude e j x) := by
    obtain ⟨σ,hσ,h⟩ := alignment e p
    rw [PiLp.inner_apply]
    apply sum_congr rfl
    intro a _
    unfold f
    rw [← h,average_move hσ,average_move hσ,map_mul,sgn_conj,RCLike.inner_apply,
      amplitude_apply,amplitude_apply,mul_mul_mul_comm,sgn_sq,one_mul]
  have hh : (smallH ι:ℂ) ≠ 0 := by exact_mod_cast (smallH_pos ι).ne'
  have hc : Fintype.card (Others q ↪ β) = (Fintype.card ι-1).factorial := by
    rw [Fintype.card_embedding_eq,← Fintype.card_congr e,Nat.descFactorial_self,others_card]
  apply mul_left_cancel₀ hh
  rw [← average_gram q,PiLp.inner_apply (average q i x)]
  change _ = ∑ u : Word ι β, f u
  rw [← Fintype.sum_subtype_add_sum_subtype (DistinctAway q) f,hz,add_zero,
    ← Equiv.sum_comp (labelEquiv q β),Fintype.sum_prod_type]
  change _ = ∑ p : Others q ↪ β, ∑ a : β, f (fill q p a)
  simp only [he,Finset.sum_const,card_univ,nsmul_eq_mul,hc,smallH,Complex.ofReal_natCast]

theorem Y_amplitude (e : Others q ≃ β) (x : Ket ι β) :
    Y (proj x) = gramOf (fun i => amplitude e i x) := by
  ext i j
  exact (amplitude_gram e i j x).symm

theorem amplitude_sum (e : Others q ≃ β) (x : Ket ι β) : ∑ i, amplitude e i x = 0 := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr (Nonempty.intro q)
  have hd : Fintype.card β < Fintype.card ι := by
    rw [← Fintype.card_congr e,others_card]; omega
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [sum_inner]
  apply sum_eq_zero
  intro i _
  rw [inner_sum]
  simp only [amplitude_gram]
  exact Kernel.rows_zero hd (proj x) i

end WBBoundary.Production
