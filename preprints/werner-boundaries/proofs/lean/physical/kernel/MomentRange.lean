import Assignment

/-! # The missing-moment kernel by finite-dimensional duality -/
noncomputable section
open Equiv Finset Matrix WBDispersion WBDispersion.Permutations WBBoundary.Physical
open scoped ComplexConjugate
namespace WBBoundary.Kernel
variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

def moments (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Operator α β →ₗ[ℂ] (Perm α → ℂ) where
  toFun := readings
  map_add' := by
    intro X Y
    funext σ
    simp [readings,add_mul]
  map_smul' := by
    intro a X
    funext σ
    simp [readings]

theorem moments_unit (w u : Word α β) (σ : Perm α) :
    moments α β (Matrix.single w u 1) σ = if move σ w = u then 1 else 0 := by
  change trace (Matrix.single w u 1 * P β σ) = _
  simp [Matrix.trace,Matrix.mul_apply,Matrix.single_apply,P,ite_and,eq_comm]

def weight (φ : (Perm α → ℂ) →ₗ[ℂ] ℂ) (σ : Perm α) := φ (Pi.single σ 1)

theorem eval_dual (φ : (Perm α → ℂ) →ₗ[ℂ] ℂ) (μ : Perm α → ℂ) :
    φ μ = ∑ σ, μ σ * weight φ σ := by
  have he : μ = ∑ σ, μ σ • (Pi.single σ 1 : Perm α → ℂ) := by
    funext τ
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [he]
  simp only [weight,map_sum,map_smul,smul_eq_mul]

theorem low_range (hd : Fintype.card α - 2 ≤ Fintype.card β) (b : α) (μ : Perm α → ℂ)
    (hz : ∀ i j, restricted i j (fun σ => sgn σ * μ σ) = 0) :
    μ ∈ LinearMap.range (moments α β) := by
  by_contra hn
  obtain ⟨φ,hφ,hr⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hkill : Kills β (weight φ) := by
    intro w u
    have he : φ (moments α β (Matrix.single w u 1)) ∈
        Submodule.map φ (LinearMap.range (moments α β)) :=
      Submodule.mem_map.mpr ⟨_,LinearMap.mem_range_self _ _,rfl⟩
    rw [hr,Submodule.mem_bot,eval_dual] at he
    simp only [moments_unit,ite_mul,one_mul,zero_mul] at he
    exact he
  exact hφ ((eval_dual φ μ).trans (hkill.orthogonal hd b hz))

theorem lift (hd : Fintype.card α - 2 ≤ Fintype.card β) (b : α) {X : Operator α γ}
    (hz : Y X = 0) : ∃ A : Operator α β, readings A = readings X :=
  low_range hd b _ (fun i j => congrFun (congrFun hz i) j)

theorem star_read (X : Operator α γ) (σ : Perm α) :
    readings Xᴴ σ = conj (readings X σ⁻¹) := by
  rw [readings,readings,← Complex.star_def,← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul,P_star,inv_inv,trace_mul_comm]

theorem hermitian_lift (hd : Fintype.card α - 2 ≤ Fintype.card β) (b : α)
    {X : Operator α γ} (hx : X.IsHermitian) (hz : Y X = 0) :
    ∃ A : Operator α β, A.IsHermitian ∧ readings A = readings X := by
  obtain ⟨R,hR⟩ := lift hd b hz
  refine ⟨(1/2:ℂ) • (R+Rᴴ),?_,?_⟩
  · change ((1/2:ℂ) • (R+Rᴴ))ᴴ = _
    simp [Matrix.conjTranspose_smul,add_comm]
  funext σ
  change moments α β _ σ = _
  rw [map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  change (1/2:ℂ) * (readings R σ + readings Rᴴ σ) = readings X σ
  rw [star_read,hR,← star_read,hx.eq]
  ring

end WBBoundary.Kernel
