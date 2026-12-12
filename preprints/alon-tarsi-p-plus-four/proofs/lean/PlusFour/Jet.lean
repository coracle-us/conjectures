import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Three formal exponential variables

We work over the rationals to use the standard ring of multivariate
power series. All coefficients in derivative normalization will be
integers. No analytic convergence is assumed.
-/

noncomputable section
set_option autoImplicit false
namespace PlusFour
open MvPowerSeries Finsupp
open scoped Nat

abbrev Jet := MvPowerSeries (Fin 3) ℚ
def T : Jet := X 0
def S : Jet := X 1
def R : Jet := X 2
def lin : Jet := 1 - 2*T
def den : Jet := lin^2 + S*R

def key3 (i j k : ℕ) : Fin 3 →₀ ℕ := single 0 i + single 1 j + single 2 k

@[simp] theorem key0 (i j k : ℕ) : key3 i j k 0 = i := by simp [key3]
@[simp] theorem key1 (i j k : ℕ) : key3 i j k 1 = j := by simp [key3]
@[simp] theorem key2 (i j k : ℕ) : key3 i j k 2 = k := by simp [key3]

lemma key_eta (b : Fin 3 →₀ ℕ) : key3 (b 0) (b 1) (b 2) = b := by
  ext x
  fin_cases x <;> simp

def raw (i j k : ℕ) : Jet →ₗ[ℚ] ℚ :=
  ((i ! : ℚ)*(j ! : ℚ)*(k ! : ℚ)) • coeff (key3 i j k)

lemma raw_def (i j k : ℕ) (F : Jet) : raw i j k F =
    (i ! : ℚ)*(j ! : ℚ)*(k ! : ℚ) * coeff (key3 i j k) F := rfl

theorem raw_ext {F G : Jet} (h : ∀ i j k, raw i j k F = raw i j k G) : F = G := by
  apply MvPowerSeries.ext
  intro b
  have hh := h (b 0) (b 1) (b 2)
  rw [raw_def,raw_def,key_eta] at hh
  exact mul_left_cancel₀ (by positivity) hh

def series (f : ℕ → ℕ → ℕ → ℤ) : Jet :=
  fun b => (f (b 0) (b 1) (b 2) : ℚ) / (((b 0) ! : ℚ)*((b 1) ! : ℚ)*((b 2) ! : ℚ))

@[simp] lemma raw_series (i j k : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    raw i j k (series f) = (f i j k : ℚ) := by
  rw [raw_def,coeff_apply,series,key0,key1,key2]
  exact mul_div_cancel₀ _ (by positivity)

@[simp] lemma raw_int (i j k : ℕ) (F : Jet) (z : ℤ) :
    raw i j k ((z:Jet) * F) = z * raw i j k F := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

@[simp] lemma raw_nat (i j k : ℕ) (F : Jet) (z : ℕ) :
    raw i j k ((z:Jet) * F) = z * raw i j k F := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

@[simp] lemma raw_num (i j k : ℕ) (F : Jet) (z : ℕ) [z.AtLeastTwo] :
    raw i j k (ofNat(z) * F) = ofNat(z) * raw i j k F := by
  exact raw_nat i j k F z

@[simp] lemma raw_zero (F : Jet) : raw 0 0 0 F = constantCoeff F := by
  simp [raw_def,key3,coeff_zero_eq_constantCoeff]


lemma shiftT (i j k d : ℕ) (F : Jet) :
    raw i j k (T^d*F) = (i.descFactorial d : ℚ) * raw (i-d) j k F := by
  have hs : single 0 d ≤ key3 i j k ↔ d ≤ i := by
    constructor
    · intro h
      simpa using (show (single 0 d : Fin 3 →₀ ℕ) 0 ≤ key3 i j k 0 from h 0)
    · intro h x
      fin_cases x <;> simp [h]
  rw [raw_def,raw_def,T,X_pow_eq,coeff_monomial_mul]
  by_cases h : d ≤ i
  · have he : key3 i j k - single 0 d = key3 (i-d) j k := by
      ext x
      fin_cases x <;> simp [Finsupp.tsub_apply]
    rw [ite_eq_left (hs.mpr h),he,← Nat.factorial_mul_descFactorial h]
    push_cast
    ring
  · rw [ite_eq_right (mt hs.mp h),Nat.descFactorial_of_lt (lt_of_not_ge h)]
    simp

@[simp] lemma raw_T (i j k : ℕ) (F : Jet) :
    raw i j k (T*F) = (i:ℚ) * raw (i-1) j k F := by
  simpa using shiftT i j k 1 F

@[simp] lemma diffT (i j k : ℕ) (F : Jet) :
    raw i j k (pderiv 0 F) = raw (i+1) j k F := by
  have he : key3 i j k + single 0 1 = key3 (i+1) j k := by
    ext x
    fin_cases x <;> simp
  rw [raw_def,raw_def,coeff_pderiv,he,key0,Nat.factorial_succ]
  push_cast
  ring


lemma shiftS (i j k d : ℕ) (F : Jet) :
    raw i j k (S^d*F) = (j.descFactorial d : ℚ) * raw i (j-d) k F := by
  have hs : single 1 d ≤ key3 i j k ↔ d ≤ j := by
    constructor
    · intro h
      simpa using (show (single 1 d : Fin 3 →₀ ℕ) 1 ≤ key3 i j k 1 from h 1)
    · intro h x
      fin_cases x <;> simp [h]
  rw [raw_def,raw_def,S,X_pow_eq,coeff_monomial_mul]
  by_cases h : d ≤ j
  · have he : key3 i j k - single 1 d = key3 i (j-d) k := by
      ext x
      fin_cases x <;> simp [Finsupp.tsub_apply]
    rw [ite_eq_left (hs.mpr h),he,← Nat.factorial_mul_descFactorial h]
    push_cast
    ring
  · rw [ite_eq_right (mt hs.mp h),Nat.descFactorial_of_lt (lt_of_not_ge h)]
    simp

@[simp] lemma raw_S (i j k : ℕ) (F : Jet) :
    raw i j k (S*F) = (j:ℚ) * raw i (j-1) k F := by
  simpa using shiftS i j k 1 F

@[simp] lemma diffS (i j k : ℕ) (F : Jet) :
    raw i j k (pderiv 1 F) = raw i (j+1) k F := by
  have he : key3 i j k + single 1 1 = key3 i (j+1) k := by
    ext x
    fin_cases x <;> simp
  rw [raw_def,raw_def,coeff_pderiv,he,key1,Nat.factorial_succ]
  push_cast
  ring


lemma shiftR (i j k d : ℕ) (F : Jet) :
    raw i j k (R^d*F) = (k.descFactorial d : ℚ) * raw i j (k-d) F := by
  have hs : single 2 d ≤ key3 i j k ↔ d ≤ k := by
    constructor
    · intro h
      simpa using (show (single 2 d : Fin 3 →₀ ℕ) 2 ≤ key3 i j k 2 from h 2)
    · intro h x
      fin_cases x <;> simp [h]
  rw [raw_def,raw_def,R,X_pow_eq,coeff_monomial_mul]
  by_cases h : d ≤ k
  · have he : key3 i j k - single 2 d = key3 i j (k-d) := by
      ext x
      fin_cases x <;> simp [Finsupp.tsub_apply]
    rw [ite_eq_left (hs.mpr h),he,← Nat.factorial_mul_descFactorial h]
    push_cast
    ring
  · rw [ite_eq_right (mt hs.mp h),Nat.descFactorial_of_lt (lt_of_not_ge h)]
    simp

@[simp] lemma raw_R (i j k : ℕ) (F : Jet) :
    raw i j k (R*F) = (k:ℚ) * raw i j (k-1) F := by
  simpa using shiftR i j k 1 F

@[simp] lemma diffR (i j k : ℕ) (F : Jet) :
    raw i j k (pderiv 2 F) = raw i j (k+1) F := by
  have he : key3 i j k + single 2 1 = key3 i j (k+1) := by
    ext x
    fin_cases x <;> simp
  rw [raw_def,raw_def,coeff_pderiv,he,key2,Nat.factorial_succ]
  push_cast
  ring


end PlusFour
