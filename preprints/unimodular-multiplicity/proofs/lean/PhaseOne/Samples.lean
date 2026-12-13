import PhaseOne.Differences

/-! # Sampled subspaces and projections -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

def takeV (n : ℕ) (p : ℕ → ℂ) : Vec n :=
  WithLp.toLp 2 (fun j : Fin n ↦ p j.val)

@[simp] lemma takeV_apply (j : Fin n) : takeV n p j = p j.val := rfl

@[simp] lemma takeV_add (p q : ℕ → ℂ) :
    takeV n (p+q) = takeV n p + takeV n q := rfl
@[simp] lemma takeV_sub (p q : ℕ → ℂ) :
    takeV n (p-q) = takeV n p - takeV n q := rfl
@[simp] lemma takeV_smul (c : ℂ) (p : ℕ → ℂ) :
    takeV n (c • p) = c • takeV n p := rfl

def space (m n : ℕ) : Submodule ℂ (Vec n) where
  carrier := {x | ∃ p, Low m p ∧ x = takeV n p}
  zero_mem' := ⟨0,zero_low _,rfl⟩
  add_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨p+q,hp.add hq,rfl⟩
  smul_mem' := by
    rintro c _ ⟨p,hp,rfl⟩
    exact ⟨c • p,hp.scale c,rfl⟩

lemma Low.mem (hp : Low m p) (n : ℕ) : takeV n p ∈ space m n :=
  ⟨p,hp,rfl⟩

abbrev proj (m n : ℕ) := (space m n).starProjection

lemma proj_mem (m : ℕ) (x : Vec n) : proj m n x ∈ space m n := by
  rw [proj,Submodule.starProjection_apply]
  exact Subtype.property _

lemma proj_self {x : Vec n} (hx : x ∈ space m n) : proj m n x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

lemma proj_inner {x : Vec n} (hx : x ∈ space m n) (y : Vec n) :
    ⟪x,proj m n y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have h := ((space m n).mem_orthogonal _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := space m n) y) x hx
  rw [inner_sub_right, sub_eq_zero] at h
  exact h.symm

lemma proj_bound {y : Vec n} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ space m n, ‖⟪x,y⟫_ℂ‖ ≤ ‖x‖ * c) : ‖proj m n y‖ ≤ c := by
  set v := proj m n y
  have hv : v ∈ space m n := proj_mem _ _
  have ht := h v hv
  rw [← proj_inner hv,show proj m n y = v from rfl,inner_self_eq_norm_sq_to_K] at ht
  simp at ht
  nlinarith [norm_nonneg v]

def mass (n : ℕ) (p : ℕ → ℂ) : ℝ := ∑ j ∈ range n, ‖p j‖^2

lemma mass_nonneg (n : ℕ) (p : ℕ → ℂ) : 0 ≤ mass n p := sum_nonneg (by intros; positivity)

lemma takeV_sq (n : ℕ) (p : ℕ → ℂ) : ‖takeV n p‖^2 = mass n p := by
  rw [EuclideanSpace.norm_sq_eq,mass,sum_range]; rfl

lemma takeV_inner (n : ℕ) (p q : ℕ → ℂ) :
    ⟪takeV n p,takeV n q⟫_ℂ = ∑ j ∈ range n, q j * conj (p j) := by
  rw [PiLp.inner_apply,sum_range]; simp [RCLike.inner_apply]

lemma takeV_re (n : ℕ) (p q : ℕ → ℂ) :
    (⟪takeV n p,takeV n q⟫_ℂ).re = ∑ j ∈ range n, (q j * conj (p j)).re := by
  rw [takeV_inner,Complex.re_sum]

lemma Low.split (hp : Low (m+1) p) (n : ℕ) :
    ∃ a b, Low m a ∧ Low (m+1) b ∧ p = a+b ∧
      (∀ q, Low m q → ⟪takeV n b,takeV n q⟫_ℂ = 0) ∧
      mass n p = mass n a + mass n b := by
  obtain ⟨a,ha,he⟩ := proj_mem m (takeV n p)
  have ho : ∀ q, Low m q → ⟪takeV n (p-a),takeV n q⟫_ℂ = 0 := by
    intro q hq
    rw [takeV_sub,← he]
    exact ((space m n).mem_orthogonal' _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := space m n) _) _ (hq.mem _)
  refine ⟨a,p-a,ha,hp.sub ha.up,(add_sub_cancel _ _).symm,ho,?_⟩
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (ho a ha)
  rw [takeV_sub,sub_add_cancel,← sq,← sq,← sq,takeV_sq,takeV_sq,← takeV_sub,takeV_sq] at h
  linarith

end PhaseOne
