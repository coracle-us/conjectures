import Onset.Pair
set_option autoImplicit false
noncomputable section
namespace Onset
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
variable {p r m n k a b d s t z : ℕ}


lemma first_digit (p v : ℕ) [hp : Fact p.Prime] : (p:ℤ)^(v/p) ∣ (v ! : ℤ) := by
  have hl : p * (v/p) ≤ v := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hd : p ^ (v/p) ∣ (p*(v/p))! := by
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _),padicValNat_factorial_mul]
    omega
  exact_mod_cast hd.trans (Nat.factorial_dvd_factorial hl)

lemma row_cost (p : ℕ) [Fact p.Prime] (i : Fin m) (D : Table m)
    (hi : t ≤ ∑ j, D (i,j)/p) : (p:ℤ)^t ∣ ∏ j, ((D (i,j))! : ℤ) := by
  refine (pow_dvd_pow _ hi).trans ?_
  rw [←prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ (fun j _ => first_digit _ _)

lemma high_row {D : Table m} (hd : m*d < ∑ ij, D ij/p) :
    ∃ i : Fin m, d+1 ≤ ∑ j, D (i,j)/p := by
  by_contra! hn
  rw [Fintype.sum_prod_type] at hd
  have hh := sum_le_sum (s:=univ) (fun i _ => Nat.le_of_lt_succ (hn i))
  apply hd.not_ge
  simpa using hh

lemma repeated [Fact p.Prime] (D : Table (m+1)) (hd : (m+1)*d < ∑ ij, D ij/p)
    (hw : ∀ M : Table m, (p:ℤ)^a ∣ signed r M)
    (ha : z ≤ a+d+1) : monomial D 1 ∈ ann (m+1) r ((p:ℤ)^z) := by
  obtain ⟨i,hi⟩ := high_row hd
  apply belongs
  intro B
  rw [monomial_mul_monomial,one_mul,pair_mono,one_mul]
  have hh : d+1 ≤ ∑ j, (B+D) (i,j)/p := by
    refine hi.trans (sum_le_sum fun j _ => Nat.div_le_div_right ?_)
    rw [Finsupp.add_apply]
    exact Nat.le_add_left _ _
  have hr := any_row hw (B+D) i (row_cost p i _ hh)
  rw [←pow_add] at hr
  exact (pow_dvd_pow _ (by omega : z ≤ d+1+a)).trans hr

lemma in_power [Fact p.Prime] (d : ℕ)
    (hw : ∀ M : Table m, (p:ℤ)^a ∣ signed r M)
    (ha : z ≤ a+d+1) :
    Socle.entries (Socle.Generic.matrix ℤ (m+1) (m+1)) p ^ ((m+1)*d+1) ≤
      ann (m+1) r ((p:ℤ)^z) := by
  rw [Socle.entries,Socle.span_pow,Ideal.span_le]
  intro P hP
  obtain ⟨D,hD,rfl⟩ := Socle.Generic.chunks P (Fact.out : p.Prime).pos ((m+1)*d+1) hP
  exact repeated D (d:=d) (by omega) hw ha

lemma signed_area (D : Table m) (h : (detX m ^ r).coeff D ≠ 0) :
    ∑ i, D i = m*r := by
  rw [Fintype.sum_prod_type]
  simp only [coeff_detX_pow_rowSum h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

lemma by_degree {I : Ideal (ZPoly m)}
    (hh : Socle.entries (Socle.Generic.matrix ℤ m m) 1 ^ (m*r) ≤ I)
    (D : Table m) (h : (detX m ^ r).coeff D ≠ 0) : monomial D 1 ∈ I := by
  rw [←signed_area D h] at hh
  exact hh (Socle.Generic.hit ℤ D)

end Onset
