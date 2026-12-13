import Hypertree.Projective

/-! The unsigned incidence lattice and its monomials on the projective quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Hypertree
open Module Finset
open Matrix


variable {I T : Type} [LinearOrder I] (f : T → Triple I)

/-- The orientation is fixed once and for all by the order on the labels. -/
structure Edge where
  left : I
  right : I
  lt : left < right
  together : ∃ t, left ∈ (f t).vertices ∧ right ∈ (f t).vertices

instance [Fintype I] : Fintype (Edge f) :=
  Fintype.ofInjective (fun e ↦ (e.left, e.right)) (by
    rintro ⟨i, j, _, _⟩ ⟨a, b, _, _⟩ e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl)

variable {f}

def Edge.incident (e : Edge f) (i : I) (n : ℤ) : ℤ :=
  (if i = e.left then n else 0) + (if i = e.right then n else 0)

variable [Fintype I]

def incidence : (Edge f → ℤ) →+ (I → ℤ) where
  toFun u i := ∑ e : Edge f, e.incident i (u e)
  map_zero' := by ext i; simp [Edge.incident]
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine sum_congr rfl (fun e _ ↦ ?_)
    unfold Edge.incident
    split_ifs <;> ring

def Balanced (u : Edge f → ℤ) : Prop := incidence u = 0

/-- An integral weighting with zero sum at every vertex. -/
abbrev Lattice (f : T → Triple I) := {u : Edge f → ℤ // Balanced u}

def monomial (V : Configuration I) (u : Edge f → ℤ) : ℂ :=
  ∏ e, br V e.left e.right ^ u e

theorem Balanced.at_label {u : Edge f → ℤ} (h : Balanced u) (i : I) :
    ∑ e : Edge f, e.incident i (u e) = 0 :=
  congrFun h i

theorem Balanced.total {u : Edge f → ℤ} (h : Balanced u) : ∑ e, u e = 0 := by
  have hh : (∑ i, ∑ e : Edge f, e.incident i (u e)) = 0 := by simp [h.at_label]
  rw [Finset.sum_comm] at hh
  simp [Edge.incident, Finset.sum_add_distrib] at hh
  omega

theorem product_zpow {A : Type} (S : Finset A) (u : A → ℤ) {c : ℂ} (hc : c ≠ 0) :
    ∏ e ∈ S, c ^ u e = c ^ (∑ e ∈ S, u e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hc]

theorem Edge.prod_incident (e : Edge f) (s : I → ℂ) (hs : ∀ i, s i ≠ 0) (n : ℤ) :
    ∏ i, s i ^ (e.incident i n) = (s e.left * s e.right) ^ n := by
  simp only [incident, zpow_add₀ (hs _), Finset.prod_mul_distrib, mul_zpow]
  simp [apply_ite]

theorem Balanced.prod_scalings {u : Edge f → ℤ} (h : Balanced u)
    (s : I → ℂ) (hs : ∀ i, s i ≠ 0) :
    ∏ e, (s e.left * s e.right) ^ u e = 1 := by
  calc
    _ = ∏ e : Edge f, ∏ i, s i ^ (e.incident i (u e) : ℤ) :=
      prod_congr rfl fun e _ ↦ (e.prod_incident s hs (u e)).symm
    _ = 1 := by
      rw [Finset.prod_comm]
      exact prod_eq_one fun i _ ↦ by rw [product_zpow _ _ (hs i), h.at_label, zpow_zero]

theorem Equivalent.monomial_eq {V W : Configuration I} (h : Equivalent V W)
    {u : Edge f → ℤ} (hu : Balanced u) : monomial W u = monomial V u := by
  obtain ⟨δ, s, hδ, hs, hb⟩ := h.brackets
  simp only [monomial, hb, mul_zpow, Finset.prod_mul_distrib]
  rw [product_zpow _ _ hδ, hu.total, zpow_zero]
  have he := hu.prod_scalings s hs
  simp only [mul_zpow, Finset.prod_mul_distrib] at he
  rw [he, one_mul, one_mul]

def phi (f : T → Triple I) : Moduli I → (Lattice f → ℂ) :=
  Quotient.lift (s := projective I) (fun V u ↦ monomial V u.val) (by
    intro V W h
    have he : Equivalent V W := h
    exact funext fun u ↦ (he.monomial_eq u.property).symm)

@[simp] theorem phi_point (V : Configuration I) (u : Lattice f) :
    phi f (point V) u = monomial V u.val := rfl

def SameEdges (f : T → Triple I) (V W : Configuration I) : Prop :=
  ∀ e : Edge f, br V e.left e.right = br W e.left e.right

theorem SameEdges.image {V W : Configuration I} (h : SameEdges f V W) :
    phi f (point V) = phi f (point W) := by
  ext u
  simp only [phi_point, monomial, h _]

theorem noninjective_of_cross {V W : Configuration I} (h : SameEdges f V W)
    {i j k l : I} (hne : cross V i j k l ≠ cross W i j k l) :
    ¬Function.Injective (phi f) := fun hinj ↦ point_ne_of_cross hne (hinj h.image)

end Hypertree
