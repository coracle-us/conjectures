import Rotation.Weights
/-!
# Cycles with affine voltages

We use the description of the skew product in Juenemann's
AlonTarsiOrders.Lucas. The fiber of each cycle now carries a further
voltage weight, which must be summed before reducing.
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Polynomial Equiv AlonTarsiOrders
variable {p : ℕ} [Fact p.Prime]
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def tour (π : Perm Q) (v : Q → ZMod p) : ℤ[X] :=
  ∏ C ∈ cycleSets π, wt (∑ i ∈ C, v i)

lemma tour_eq (π : Perm Q) (v : Q → ZMod p) :
    tour π v = X ^ numCycles (skew π v) := by
  rw [numCycles_skew, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl (fun C _ => by unfold wt; split <;> simp)

section Sums
variable (π : Perm Q) (q : Q) (d : Q → ZMod p)

/-- A path length to each element of the cycle. -/
def reach (π : Perm Q) (q i : Q) : ℕ :=
  if h : i ∈ cycleSet π q then (mem_cycleSet.mp h).exists_nat_pow_eq.choose else 0

lemma reach_spec {i : Q} (hi : i ∈ cycleSet π q) :
    (π ^ reach π q i) q = i := by
  rw [reach,dite_eq_left hi]
  exact (mem_cycleSet.mp hi).exists_nat_pow_eq.choose_spec

def sumForm (C : Finset Q) : (Q → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ i ∈ C, LinearMap.proj i

def pathForm (π : Perm Q) (q : Q) (d : Q → ZMod p) :
    (Q → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ i ∈ cycleSet π q, d i •
    (∑ j ∈ range (reach π q i), (LinearMap.proj ((π^j) q) : (Q → ZMod p) →ₗ[ZMod p] ZMod p))

omit [Fintype Q] [DecidableEq Q] in
@[simp] lemma sumForm_apply (C : Finset Q) (b : Q → ZMod p) :
    sumForm C b = ∑ i ∈ C, b i := by simp [sumForm,LinearMap.sum_apply]

lemma skew_zero_sum (b : Q → ZMod p) (h0 : ∑ i ∈ cycleSet π q, b i = 0) (u : ZMod p) :
    ∑ y ∈ cycleSet (skew π b) (u,q), d y.2 * y.1 =
      pathForm π q d b + (∑ i ∈ cycleSet π q, d i) * u := by
  let F (i : Q) := (skew π b ^ reach π q i) (u,q)
  have hi (i : Q) : F i ∈ cycleSet (skew π b) (u,q) :=
    mem_cycleSet.mpr (Perm.sameCycle_pow_right.2 (.refl _ _))
  have hs (i : Q) (h : i ∈ cycleSet π q) : (F i).2 = i := by
    simp only [F, skew_pow_apply,reach_spec π q h]
  have eq : cycleSet (skew π b) (u,q) = (cycleSet π q).image F := by
    ext y
    constructor
    · intro hy
      have hj : y.2 ∈ cycleSet π q := by
        rw [← image_snd_cycleSet_skew π b u]
        exact mem_image_of_mem _ hy
      refine mem_image.mpr ⟨y.2,hj,Prod.ext ?_ (hs _ hj)⟩
      have he : cycleSet π y.2 = cycleSet π q :=
        (cycleSet_eq_iff.mpr (mem_cycleSet.mp hj)).symm
      apply eq_of_sameCycle_skew π b y.2 (by rw [he,h0])
      rw [show ((F y.2).1, y.2) = F y.2 from Prod.ext rfl (hs _ hj).symm,Prod.eta]
      exact (mem_cycleSet.mp (hi _)).symm.trans (mem_cycleSet.mp hy)
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact hi _
  rw [eq,sum_image]
  · simp only [pathForm,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i h
    rw [hs i h]
    simp only [F,skew_pow_apply]
    ring
  · intro i hi' j hj' e
    rw [← hs i hi', e,hs j hj']

lemma skew_ne_sum (b : Q → ZMod p) (hn : ∑ i ∈ cycleSet π q, b i ≠ 0) :
    ∑ y ∈ cycleSet (skew π b) (0,q), d y.2 * y.1 =
      (∑ i ∈ cycleSet π q, d i) * ∑ u : ZMod p, u := by
  have eq : cycleSet (skew π b) (0,q) = univ ×ˢ cycleSet π q := by
    ext y
    simp only [mem_product,mem_univ,true_and]
    constructor
    · intro h
      rw [← image_snd_cycleSet_skew π b 0]
      exact mem_image_of_mem _ h
    · intro h
      have he : cycleSet π y.2 = cycleSet π q :=
        (cycleSet_eq_iff.mpr (mem_cycleSet.mp h)).symm
      rw [← image_snd_cycleSet_skew π b 0] at h
      obtain ⟨⟨u,r⟩,hr,ey⟩ := mem_image.mp h
      change r = y.2 at ey
      subst r
      exact mem_cycleSet.mpr ((mem_cycleSet.mp hr).trans
        (sameCycle_skew_of_ne π b _ (by rw [he]; exact hn) u y.1))
  rw [eq,sum_product,mul_sum]
  exact sum_congr rfl (fun i _ => (sum_mul _ _ _).symm)
end Sums

end Rotation
