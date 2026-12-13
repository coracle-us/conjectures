import Pencils.Corners

noncomputable section
namespace Pencils.RealNonSOS
open MvPolynomial Finset


variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

abbrev Exponents (ι : Type) := (ι × Bool) →₀ ℕ

def gridExp (m : ι → ℕ) (x : Grid m) : Exponents ι :=
  Finsupp.ofSupportFinite
    (fun j ↦ if j.2 then (x j.1).val else m j.1 - (x j.1).val) (Set.toFinite _)

def weight (i : ι) (p : Exponents ι) : ℤ := p (i,false) + (p (i,true) : ℤ)

omit [DecidableEq ι] [Fintype ι] in
lemma weight_add (i : ι) (x y : Exponents ι) :
    weight i (x+y)=weight i x+weight i y := by
  simp only [weight,Finsupp.add_apply]
  omega

omit [DecidableEq ι] in
lemma on_grid (i : ι) (x : Grid m) : weight i (gridExp m x) = m i := by
  change ((m i - (x i).val : ℕ) : ℤ) + (x i).val = m i
  have := (x i).isLt
  omega

omit [DecidableEq ι] in
lemma inj_grid : Function.Injective (gridExp m) := by
  intro x y h
  funext i
  exact Fin.ext (DFunLike.congr_fun h (i,true))

omit [DecidableEq ι] in
lemma grid_of_weight {p : Exponents ι} (h : ∀ i, weight i p = m i) :
    ∃ x : Grid m, gridExp m x=p := by
  have hw (i : ι) := h i
  unfold weight at hw
  let x : Grid m := fun i ↦ ⟨p (i,true),by have := hw i; omega⟩
  refine ⟨x,?_⟩
  ext ⟨i,b⟩
  cases b
  · change m i - p (i,true) = p (i,false)
    have := hw i
    omega
  · rfl

omit [DecidableEq ι] in
theorem monomial_grid (x : Grid m) (a : ℝ) :
    monomial (gridExp m x) a = C a * powerPair m x := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro; exact pow_zero _),
    Fintype.prod_prod_type,powerPair]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.prod_bool,mul_comm]
  rfl

omit [DecidableEq ι] in
lemma product_grid (x y : Grid m) (a : ℝ) :
    C a * powerPair m x * powerPair m y = monomial (gridExp m x + gridExp m y) a := by
  have hy : powerPair m y = monomial (gridExp m y) (1 : ℝ) := by
    rw [monomial_grid,map_one,one_mul]
  rw [← monomial_grid,hy,monomial_mul,mul_one]

theorem support_polynomial (H : Matrix (Grid m) (Grid m) ℝ) (i : ι) :
    ∀ p ∈ (polynomial m H).support, weight i p=2*m i := by
  intro p hp
  unfold polynomial at hp
  obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hp)
  obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hx)
  rw [product_grid] at hy
  have he := Finset.mem_singleton.mp (support_monomial_subset hy)
  rw [he,weight_add,on_grid,on_grid,two_mul]

theorem factor_of_weights {p : PolynomialOn ι}
    (h : ∀ i, ∀ e ∈ p.support, weight i e = m i) :
    ∃ b : Grid m → ℝ, p = factor m b := by
  use fun x ↦ coeff (gridExp m x) p
  apply MvPolynomial.ext
  intro e
  rw [factor,coeff_sum]
  simp_rw [← monomial_grid,coeff_monomial]
  by_cases he : ∃ x : Grid m, gridExp m x=e
  · obtain ⟨x,rfl⟩ := he
    simp only [inj_grid.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · have hz : coeff e p=0 := by
      by_contra hn
      exact he (grid_of_weight (fun i ↦ h i e (mem_support_iff.mpr hn)))
    push Not at he
    simp [he,hz]

end Pencils.RealNonSOS

