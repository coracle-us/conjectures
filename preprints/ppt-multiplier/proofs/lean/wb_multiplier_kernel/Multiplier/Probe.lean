import Multiplier.Action
import Multiplier.Bell

/-! The contraction estimate and its converse for a maximally entangled factor.
Only real parts are tested. For Hermitian operators these are the ordinary
real quadratic forms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

variable {A B C D K L : Type} {a r s d : ℕ}
variable [Fintype A] [Fintype B]

def expect (X : Op A B) (M : Ket A B) : ℝ := (X * pureOp M).trace.re

def BP (r : ℕ) (X : Op A B) : Prop := ∀ M : Ket A B, M.rank ≤ r → 0 ≤ expect X M

def Negative (r : ℕ) (X : Op A B) : Prop := ∃ M : Ket A B, M.rank ≤ r ∧ expect X M < 0

variable {X Y : Op A B}

theorem negative_iff : Negative r X ↔ ¬BP r X := by simp [Negative,BP]

theorem BP.add (hx : BP r X) (hy : BP r Y) : BP r (X+Y) := by
  intro M hM
  rw [expect,Matrix.add_mul,trace_add,Complex.add_re]
  exact add_nonneg (hx M hM) (hy M hM)

theorem BP.scale {q : ℝ} (hq : 0 ≤ q) (hx : BP r X) : BP r (q • X) := by
  intro M hM
  rw [expect,Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  exact mul_nonneg hq (hx M hM)

theorem BP.cancel_scale {q : ℝ} (hq : 0 < q) (hx : BP r (q • X)) : BP r X := by
  have hh := BP.scale (inv_nonneg.mpr hq.le) hx
  rwa [inv_smul_smul₀ hq.ne'] at hh

theorem BP.act [Fintype C] [Fintype D] {F : Joint A B C D} (hx : BP (a*r) X)
    (hf : Width a F) : BP r (act F X) := by
  intro M hM
  rw [expect,act_dual,act_pure]
  exact hx _ ((hf.adjoint.rank M).trans (Nat.mul_le_mul_left _ hM))

section Contraction
variable [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] in
def bra (N : Ket K L) : Joint (A × K) (B × L) A B :=
  Matrix.of fun x y => (if x.1 = y.1.1 then 1 else 0) *
    (if x.2 = y.2.1 then 1 else 0) * star (N y.1.2 y.2.2)

theorem bra_act (X : Op A B) (N : Ket K L) : act (bra N)ᴴ X = par X (pureOp N) := by
  ext ⟨⟨i,k⟩,⟨j,l⟩⟩ ⟨⟨x,z⟩,⟨y,w⟩⟩
  simp [act_apply,Matrix.mul_apply,Fintype.sum_prod_type,par_apply,bra,pure_apply,apply_ite]
  ring

variable [Fintype K] [Fintype L]

omit [Fintype A] [Fintype B] in
theorem bra_width {N : Ket K L} (hn : N.rank ≤ s) :
    Width s (bra N : Joint (A × K) (B × L) A B) := by
  obtain ⟨U,V,rfl⟩ := factor_fin hn
  refine ⟨fun t => Matrix.of fun x y => if x = y.1 then star (U y.2 t) else 0,
    fun t => Matrix.of fun x y => if x = y.1 then star (V t y.2) else 0,?_⟩
  ext ⟨i,j⟩ ⟨⟨x,k⟩,⟨y,l⟩⟩
  by_cases hi : i = x <;> by_cases hj : j = y <;>
    simp [bra,Matrix.sum_apply,kroneckerMap_apply,Matrix.mul_apply,hi,hj,star_sum,star_mul']

theorem bra_send (N : Ket K L) (Z : Ket (A × K) (B × L)) (i : A) (j : B) :
    send (bra N) Z i j = ∑ k, ∑ l, star (N k l) * Z (i,k) (j,l) := by
  simp [send,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,bra,vector,Matrix.vec]

theorem lift_probe {M : Ket A B} (hr : M.rank ≤ r*d) :
    ∃ Z : Ket (A × Fin d) (B × Fin d),
      Z.rank ≤ r ∧ send (bra (1 : Ket (Fin d) (Fin d))) Z = M := by
  obtain ⟨U,V,h⟩ := factor (M:=M) (K:=Fin r × Fin d) (by simpa using hr)
  let C : Ket (A × Fin d) (Fin r) := Matrix.of fun x t => U x.1 (t,x.2)
  let D : Ket (Fin r) (B × Fin d) := Matrix.of fun t y => V (t,y.2) y.1
  refine ⟨C * D,by simpa using rank_through C D,?_⟩
  ext i j
  rw [bra_send,←h,Matrix.mul_apply]
  simp [Matrix.one_apply,C,D,Matrix.mul_apply,Fintype.sum_prod_type]
  exact sum_comm

end Contraction

theorem BP.par [Fintype K] [Fintype L] {Y : Op K L} (hx : BP (r*s) X)
    (hy : Bound s Y) : BP r (par X Y) := by
  classical
  induction hy with
  | ket N hs =>
    rw [←bra_act]
    rw [Nat.mul_comm] at hx
    exact hx.act (bra_width hs).adjoint
  | add _ _ u v => rw [par_add_right]; exact .add u v
  | scale hc _ u => rw [par_scale_right]; exact .scale hc u

theorem bp_bell : BP r (par X (bell d)) ↔ BP (r*d) X := by
  classical
  refine ⟨?_,fun h => h.par (bell_bound d)⟩
  intro h M hr
  obtain ⟨Z,hz,rfl⟩ := lift_probe hr
  have hh := h Z hz
  rw [bell,←bra_act,expect,act_dual,conjTranspose_conjTranspose,act_pure] at hh
  exact hh

end Multiplier
