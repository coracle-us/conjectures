import Alternation

/-! # The two scalar readings of the signed moment matrix -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder InnerProductSpace
namespace WBBoundary.Physical

variable {α β J : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] {r : ℕ} {C : ℝ}

def Ymap (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Operator α β →ₗ[ℂ] Mat α where
  toFun := Y
  map_add' := Y_add
  map_smul' := fun a X => Y_smul X a

def sumForm (U : Finset α) (v : α → ℂ) : Mat α →ₗ[ℂ] ℂ where
  toFun M := ∑ i ∈ U, ∑ j ∈ U, conj (v i) * (v j * M i j)
  map_add' M N := by simp only [Matrix.add_apply,mul_add,sum_add_distrib]
  map_smul' a M := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_left_comm a]

def residual (c : Circuits α r C) : Mat α →ₗ[ℂ] ℂ :=
  sumForm univ (fun _ => 1) +
    ∑ U ∈ powersetCard (r+1) (univ : Finset α), sumForm U (c.coeff U)

def realTrace (ι : Type*) [Fintype ι] : Mat ι →ₗ[ℝ] ℝ where
  toFun M := M.trace.re
  map_add' M N := by rw [trace_add,Complex.add_re]
  map_smul' a M := by rw [trace_smul,Complex.smul_re]; rfl

def observables (β : Type*) [Fintype β] [DecidableEq β] (c : Circuits α r C) :
    Readings (Operator α β) where
  mass := realTrace _
  R := (realTrace α).comp ((Ymap α β).restrictScalars ℝ)
  K := Complex.reLm.comp (((residual c).comp (Ymap α β)).restrictScalars ℝ)

theorem mass_apply (c : Circuits α r C) (X : Operator α β) :
    (observables β c).mass X = X.trace.re := rfl

theorem R_apply (c : Circuits α r C) (X : Operator α β) :
    (observables β c).R X = (Y X).trace.re := rfl

theorem K_apply (c : Circuits α r C) (X : Operator α β) :
    (observables β c).K X = (residual c (Y X)).re := rfl

def gramOf (v : α → J) : Mat α := Matrix.of fun i j => inner ℂ (v i) (v j)

theorem Y_proj (q : α) (x : Ket α β) :
    Y (proj x) = gramOf (fun i => output q i x) := by
  ext i j
  exact (gram q i j x).symm

omit [DecidableEq α] in
theorem gram_trace (v : α → J) : (gramOf v).trace = (signal v : ℂ) := by
  simp only [signal,Matrix.trace,diag_apply,gramOf,Matrix.of_apply,inner_self_eq_norm_sq_to_K,
    Complex.ofReal_sum, Complex.ofReal_pow]
  rfl

omit [DecidableEq α] [Fintype α] in
theorem gram_sum (U : Finset α) (a : α → ℂ) (v : α → J) :
    sumForm U a (gramOf v) = (‖∑ i ∈ U, a i • v i‖:ℂ)^2 := by
  let x := ∑ i ∈ U, a i • v i
  refine Eq.trans (b := inner ℂ x x) ?_ (inner_self_eq_norm_sq_to_K x)
  change (∑ i ∈ U, ∑ j ∈ U, conj (a i) * (a j * inner ℂ (v i) (v j))) = _
  unfold x
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,mul_left_comm]

omit [DecidableEq α] in
theorem gram_defect (c : Circuits α r C) (v : α → J) :
    residual c (gramOf v) = (defect c v : ℂ) := by
  simp only [residual,LinearMap.add_apply,LinearMap.sum_apply,gram_sum,one_smul,defect,
    Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_pow]

theorem mass_proj (c : Circuits α r C) (x : Ket α β) :
    (observables β c).mass (proj x) = ‖x‖^2 := by
  rw [mass_apply,proj_trace,← Complex.ofReal_pow,Complex.ofReal_re]

theorem R_proj (c : Circuits α r C) (q : α) (x : Ket α β) :
    (observables β c).R (proj x) = signal (fun i => output q i x) := by
  rw [R_apply,Y_proj q,gram_trace,Complex.ofReal_re]

theorem K_proj (c : Circuits α r C) (q : α) (x : Ket α β) :
    (observables β c).K (proj x) = defect c (fun i => output q i x) := by
  rw [K_apply,Y_proj q,gram_defect,Complex.ofReal_re]

omit [DecidableEq α] in
theorem target_null (c : Circuits α r C) (v : α → J) (hv : ∑ i, v i = 0)
    (hc : ∀ U : Finset α, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0) :
    residual c (gramOf v) = 0 := by
  have h : defect c v = 0 := by
    rw [defect,hv,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    apply sum_eq_zero
    intro U hU
    rw [hc U (mem_powersetCard.mp hU).2,norm_zero]
    norm_num
  rw [gram_defect,h,Complex.ofReal_zero]

end WBBoundary.Physical
