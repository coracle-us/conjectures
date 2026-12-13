import Multiplier.Criterion

/-! The divisible PPT resource from the rectangular line.
Contraction of the first pair gives a nonzero pure output. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

abbrev Site (a s : ℕ) := Fin a × Fin (a*s)

def tau (a s : ℕ) (p : ℝ) : Op (Site a s) (Site a s) := Schmidt.line a (a*s) p

def endpoint (a s : ℕ) : ℝ := Schmidt.limitP a (a*s)

structure Admissible (a s : ℕ) (p : ℝ) : Prop where
  a_ge : 2 ≤ a
  s_ge : 2 ≤ s
  pos : 0 < p
  le : p ≤ endpoint a s

variable {a s b : ℕ} {p : ℝ}

theorem Admissible.a_pos (h : Admissible a s p) : 0 < a := lt_of_lt_of_le (by decide) h.a_ge

theorem Admissible.s_pos (h : Admissible a s p) : 0 < s := lt_of_lt_of_le (by decide) h.s_ge

theorem dim_lt (ha : 2 ≤ a) (hs : 2 ≤ s) : a < a*s := by
  have h := Nat.mul_le_mul_left a hs
  omega

theorem endpoint_pos (ha : 2 ≤ a) (hs : 2 ≤ s) : 0 < endpoint a s :=
  Schmidt.limit_pos ha (dim_lt ha hs).le

theorem Admissible.le_one (h : Admissible a s p) : p ≤ 1 :=
  h.le.trans (Schmidt.limit_le_one h.a_ge (dim_lt h.a_ge h.s_ge).le)

theorem tau_costs (h : Admissible a s p) :
    PPT (tau a s p) ∧ Exact s (tau a s p) ∧ Exact 2 (pt (tau a s p)) := by
  have hd := dim_lt h.a_ge h.s_ge
  obtain ⟨⟨hp,ht,hn⟩,hx,hy⟩ := Schmidt.positive_line_pair h.a_ge hd.le h.pos h.le
  have he : Rect.threshold a (a*s) = s := by
    rw [Nat.mul_comm a s,Rect.threshold_edge h.a_pos h.s_pos]
  rw [he] at hx
  rw [if_neg hd.ne] at hy
  exact ⟨⟨⟨hp,ht⟩,hn⟩,square_exact_iff.mpr hx,square_exact_iff.mpr hy⟩

theorem tau_zero (ha : 2 ≤ a) (hs : 2 ≤ s) :
    Exact 1 (tau a s 0) ∧ Exact 1 (pt (tau a s 0)) := by
  obtain ⟨hx,hy⟩ := Schmidt.line_zero_exact ha (ha.trans (dim_lt ha hs).le)
  exact ⟨square_exact_iff.mpr hx,square_exact_iff.mpr hy⟩

theorem insertBell_width {K L : Type} [DecidableEq K] [DecidableEq L] (a : ℕ) :
    Width a (insertBell (A:=K) (B:=L) a) := by
  refine ⟨fun t => Matrix.of fun x i =>
    (if x.1 = t then 1 else 0) * (if x.2 = i then 1 else 0),
    fun t => Matrix.of fun y j => (if y.1 = t then 1 else 0) * (if y.2 = j then 1 else 0),?_⟩
  ext ⟨⟨u,x⟩,⟨v,y⟩⟩ ⟨i,j⟩
  simp [insertBell,Matrix.sum_apply,kroneckerMap_apply,Matrix.one_apply,eq_comm]

theorem contract_first (X : Op (Fin a × Fin b) (Fin a × Fin b)) :
    act (insertBell a)ᴴ X = Schmidt.reduceB X := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [act_apply,Matrix.mul_apply,Fintype.sum_prod_type,insertBell,Matrix.one_apply,
    apply_ite,Schmidt.reduceB_apply,Schmidt.join]
  exact sum_comm

theorem contract_tau (ha : 2 ≤ a) (s : ℕ) (p : ℝ) :
    act (insertBell a)ᴴ (tau a s p) = (p * a) • P (a*s) := by
  rw [contract_first,tau,Schmidt.reduceB_line ha,P,smul_smul]
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rfl

theorem tau_converts (ha : 2 ≤ a) (hs : 0 < s) (hp : 0 < p) :
    Converts a (a*s) (tau a s p) := by
  have ha' : 0 < a := by omega
  refine (converts_iff ha' (Nat.mul_pos ha' hs)).mpr
    ⟨(insertBell a)ᴴ,(insertBell_width a).adjoint,
      p * a * ((a*s:ℕ):ℝ)⁻¹,by positivity,?_⟩
  rw [contract_tau ha,P,smul_smul]

end Multiplier
