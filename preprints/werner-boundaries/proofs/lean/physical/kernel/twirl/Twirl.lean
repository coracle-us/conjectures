import Minimum

/-! # The collective twirl is determined by permutation traces -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder
namespace WBBoundary.Collective
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {X Y : Operator ι α}

theorem invariant_zero (h : Werner X) (hz : ∀ σ, readings X σ = 0) : X = 0 := by
  have he (A : Operator ι α) (ha : A ∈ permSpace ι α) : trace (X * Aᴴ) = 0 := by
    induction ha using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨σ,rfl⟩ := hA
      rw [permOp,P_star,inv_inv]
      exact hz σ
    | zero => simp
    | add A B _ _ hA hB => rw [conjTranspose_add,mul_add,trace_add,hA,hB,add_zero]
    | smul a A _ hA =>
      rw [conjTranspose_smul,Matrix.mul_smul,trace_smul,hA,smul_zero]
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp (he X (schur_weyl h))

theorem invariant_eq (hx : Werner X) (hy : Werner Y) (he : readings X = readings Y) :
    X = Y := by
  apply sub_eq_zero.mp
  apply invariant_zero (hx.sub hy)
  intro σ
  rw [readings,sub_mul,trace_sub]
  exact sub_eq_zero.mpr (congrFun he σ)

theorem rotate_read {U : Square α} (hu : Uᴴ * U = 1) (X : Operator ι α) :
    readings (rotate U X) = readings X := by
  have hp : (collective ι U)ᴴ * collective ι U = 1 := by
    rw [collective_star,collective_mul,hu,collective_one]
  funext σ
  rw [readings,readings,rotate,powerOp,Matrix.mul_assoc,Matrix.mul_assoc,
    trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,← (collective_commute U σ).eq,
    ← Matrix.mul_assoc (collective ι U)ᴴ,hp,Matrix.one_mul]

theorem averaged_read (h : Y ∈ convexHull ℝ (orbit X)) : readings Y = readings X := by
  obtain ⟨γ,fg,w,z,_,hn,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp h
  let M := (Kernel.moments ι α).restrictScalars ℝ
  have hm (i : γ) : M (z i) = readings X := by
    obtain ⟨U,hU,he⟩ := hz i
    rw [← he]
    exact rotate_read hU X
  change M _ = _
  rw [map_sum]
  simp only [map_smul,hm,← Finset.sum_smul,hn,one_smul]

variable [Nonempty α]

def twirl (X : Operator ι α) : Operator ι α := Classical.choose (invariant_average X)

theorem in_orbit_hull (X : Operator ι α) : twirl X ∈ convexHull ℝ (orbit X) :=
  (Classical.choose_spec (invariant_average X)).1

theorem invariant (X : Operator ι α) : Werner (twirl X) :=
  (Classical.choose_spec (invariant_average X)).2

theorem twirl_read (X : Operator ι α) : readings (twirl X) = readings X :=
  averaged_read (in_orbit_hull X)

theorem twirl_trace (X : Operator ι α) : trace (twirl X) = trace X := by
  have h := congrFun (twirl_read X) 1
  rwa [readings,readings,P_one,mul_one,mul_one] at h

theorem twirl_Y (X : Operator ι α) : Physical.Y (twirl X) = Physical.Y X := by
  rw [Physical.Y,Physical.Y,twirl_read]

theorem twirl_fixed (h : Werner X) : twirl X = X :=
  invariant_eq (invariant X) h (twirl_read X)

theorem twirl_eq (h : Werner Y) (he : readings X = readings Y) : twirl X = Y :=
  invariant_eq (invariant X) h ((twirl_read X).trans he)

theorem twirl_add (X Y : Operator ι α) : twirl (X+Y) = twirl X + twirl Y := by
  apply twirl_eq
  · intro U hu
    rw [mul_add,add_mul,invariant X U hu,invariant Y U hu]
  change Kernel.moments ι α (X+Y) = Kernel.moments ι α (twirl X + twirl Y)
  rw [map_add,map_add]
  exact congrArg₂ (· + ·) (twirl_read X).symm (twirl_read Y).symm

theorem twirl_smul (X : Operator ι α) (s : ℝ) : twirl (s • X) = s • twirl X := by
  apply twirl_eq
  · intro U hu
    rw [Matrix.mul_smul,Matrix.smul_mul,invariant X U hu]
  let M := (Kernel.moments ι α).restrictScalars ℝ
  change M (s • X) = M (s • twirl X)
  rw [map_smul,map_smul]
  exact congrArg (s • ·) (twirl_read X).symm

def twirlMap (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α] :
    Operator ι α →ₗ[ℝ] Operator ι α where
  toFun := twirl
  map_add' := twirl_add
  map_smul' := fun a X => twirl_smul X a

theorem twirl_star (X : Operator ι α) : twirl Xᴴ = (twirl X)ᴴ := by
  apply twirl_eq
  · intro U hu
    have h := congrArg Matrix.conjTranspose (invariant X U hu)
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc] at h
  funext σ
  rw [Kernel.star_read,Kernel.star_read,twirl_read]

theorem twirl_hermitian (hx : X.IsHermitian) : (twirl X).IsHermitian := by
  change (twirl X)ᴴ = _
  rw [← twirl_star,hx.eq]

end WBBoundary.Collective
