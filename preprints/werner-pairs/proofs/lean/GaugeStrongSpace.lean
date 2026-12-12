import GaugeStrongMinimum

/-! # Real coefficient space for extending the supporting functional

The two distinguished real parameters represent the identity coefficient
and the multiplier of a fixed Hermitian array. Auxiliary parameters
represent arbitrary laboratory offsets and actions on each full Pauli word.
Taking Hermitian parts makes this a real-linear map on all complex matrices.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

abbrev Coeff (β ι : Type) := (ι → Fin 3) → Lab β
abbrev Space (β ι : Type) := (ℝ × ℝ) × Lab β × Coeff β ι

variable {β ι : Type}

def axis (l t : ℝ) : Space β ι := ((l,t),0,0)
def test (M : Lab β) (C : Coeff β ι) : Space β ι := ((0,0),M,C)

def plane (β ι : Type) : Submodule ℝ (Space β ι) :=
  LinearMap.ker (LinearMap.snd ℝ (ℝ × ℝ) (Lab β × Coeff β ι))

theorem axis_mem (l t : ℝ) : axis l t ∈ plane β ι := rfl

theorem plane_mem {x : Space β ι} (h : x ∈ plane β ι) : x = axis x.1.1 x.1.2 :=
  Prod.ext rfl (show x.2 = 0 from h)

def hermList : Coeff β ι →ₗ[ℝ] Coeff β ι where
  toFun C w := herm (C w)
  map_add' C D := by ext w : 1; exact map_add herm _ _
  map_smul' t C := by ext w : 1; exact map_smul herm t _

theorem hermList_eq {C : Coeff β ι} (hc : ∀ w, (C w).IsHermitian) : hermList C = C :=
  funext (fun w => herm_eq (hc w))

def target (L : ℝ) : Space β ι →ₗ[ℝ] ℝ where
  toFun x := x.1.1 - x.1.2*L
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

variable [Fintype ι] [DecidableEq ι]

theorem body_add (A B : Coeff β ι) : body (A+B) = body A + body B := by
  simp only [body,Pi.add_apply,add_kronecker,Finset.sum_add_distrib]

theorem body_zero : body (0 : Coeff β ι) = 0 := by simp [body]

theorem body_neg (B : Coeff β ι) : body (-B) = -body B := by
  rw [← neg_one_smul ℝ B,body_smul,neg_one_smul]

variable [DecidableEq β]

theorem state_add (l t : ℝ) (A B : Coeff β ι) :
    state (l+t) (A+B) = state l A + state t B := by
  simp only [state,add_smul,body_add]
  abel

theorem state_scale (t l : ℝ) (B : Coeff β ι) :
    state (t*l) (t • B) = t • state l B := by
  rw [state,state,body_smul,smul_add,smul_smul]

theorem state_shift (l t : ℝ) (M : Lab β) (B : Coeff β ι) :
    state (l+t) B + M ⊗ₖ (1 : Singles ι) =
      state l B + (t • (1 : Lab β) + M) ⊗ₖ (1 : Singles ι) := by
  rw [state,state,add_smul,add_kronecker,smul_kronecker,one_kronecker_one]
  abel

def realize (B : Coeff β ι) : Space β ι →ₗ[ℝ] Full β ι where
  toFun x := state x.1.1 (x.1.2 • B - hermList x.2.2) + (herm x.2.1) ⊗ₖ (1 : Singles ι)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul,add_kronecker]
    rw [show x.1.2 • B + y.1.2 • B - (hermList x.2.2 + hermList y.2.2) =
      (x.1.2 • B - hermList x.2.2) + (y.1.2 • B - hermList y.2.2) by abel,state_add]
    abel
  map_smul' r x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,RingHom.id_apply]
    rw [← smul_smul,← smul_sub,state_scale,smul_kronecker,smul_add]

theorem realize_axis (B : Coeff β ι) (l t : ℝ) :
    realize B (axis l t) = state l (t • B) := by
  simp [realize,axis]

theorem realize_test (B C : Coeff β ι) (M : Lab β) :
    realize B (test M C) = (herm M) ⊗ₖ (1 : Singles ι) - body (hermList C) := by
  simp [realize,test,state,body_neg,sub_eq_add_neg,add_comm]

def positiveCone (B : Coeff β ι) : PointedCone ℝ (Space β ι) where
  carrier := {x | Separable (realize B x)}
  zero_mem' := by
    change Separable (realize B 0)
    rw [map_zero]
    exact Separable.zero
  add_mem' := by
    intro x y hx hy
    change Separable (realize B (x+y))
    rw [map_add]
    exact Separable.add hx hy
  smul_mem' := by
    rintro ⟨r,hr⟩ x hx
    change Separable (realize B (r • x))
    rw [map_smul]
    exact Separable.smul hx hr

end Bell.Gauge
