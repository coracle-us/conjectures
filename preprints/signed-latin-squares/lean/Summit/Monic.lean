import Summit.Precision
/-! Recovering the low coefficients and the stronger valuation at the centre. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat
open Rotation (reduce reduced_coeff)
variable {p n r : ℕ} [hp : Fact p.Prime] {R : ℤ[X]}

omit hp in
lemma divisible_iff (p r : ℕ) (f : ℤ[X]) :
    (p:ℤ[X])^r ∣ f ↔ (∀ i, (p:ℤ)^r ∣ f.coeff i) := by
  rw [← C_dvd_iff_dvd_coeff,map_pow,map_natCast]

lemma monic_descent (h : ∀ i, power p n ≤ i → (p:ℤ)^r ∣ (layers p n * R).coeff i) :
    (p:ℤ[X])^r ∣ R := by
  by_cases hr : r=0
  · simp [hr]
  let _ : Fact (1 < p^r) := ⟨one_lt_pow₀ hp.out.one_lt hr⟩
  let e := Int.castRingHom (ZMod (p^r))
  have hh := (monic_layers p n).map e
  have hz : R.map e=0 := by
    by_contra hn
    have hd := hh.natDegree_mul' hn
    have hk := (monic_layers p n).natDegree_map e
    rw [degree_layers] at hk
    rw [hk,← Polynomial.map_mul] at hd
    let g := (layers p n*R).map e
    have hl : power p n ≤ g.natDegree := by unfold g;omega
    have hx : g.coeff g.natDegree=0 := reduced_coeff.mpr (h _ hl)
    have hg := leadingCoeff_eq_zero.mp hx
    unfold g at hg
    rw [Polynomial.map_mul] at hg
    exact hn (hh.mul_right_eq_zero_iff.mp hg)
  rw [divisible_iff]
  intro i
  apply reduced_coeff.mp
  change (R.map e).coeff i=0
  rw [hz,coeff_zero]

def atTop (p n : ℕ) := fac p n + power p n - loss p n

lemma descend (hp5 : 5 ≤ p) (hf : FlagClaim p) (n : ℕ) :
    ∃ R E, liftAt p n=layers p n*R+E ∧ (p:ℤ[X])^atTop p n ∣ R ∧ E ∈ errorIdeal p n := by
  obtain ⟨R,E,he,_,hE⟩ := precision_mem.mp (hf n)
  refine ⟨R,E,he,monic_descent (n:=n) ?_,hE⟩
  intro i hi
  have ht := high_coeff hp5 (scaled_of_flag hf) hi
  rw [he,coeff_add] at ht
  exact (dvd_add_left (dvd_trans (pow_dvd_pow _ (Nat.sub_le _ (loss p n)))
    (scaled_only (error_lower hE).1 i))).mp ht

lemma all_scaled (hp5 : 5 ≤ p) (hf : FlagClaim p) (n : ℕ) :
    (p:ℤ[X])^atTop p n ∣ liftAt p n := by
  obtain ⟨R,E,he,hr,hE⟩ := descend hp5 hf n
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hr _)
    (dvd_trans (pow_dvd_pow _ (Nat.sub_le _ _)) (error_lower hE).1)

lemma centre (hp5 : 5 ≤ p) (hf : FlagClaim p) (n : ℕ) :
    (p:ℤ)^(atTop p n+tailCost p n) ∣ (liftAt p n).eval 0 := by
  obtain ⟨R,E,he,hr,hE⟩ := descend hp5 hf n
  rw [he,eval_add,eval_mul]
  apply dvd_add
  · rw [pow_add,mul_comm]
    refine mul_dvd_mul (layers_at_zero _ _) ?_
    obtain ⟨s,rfl⟩ := hr
    rw [eval_mul,eval_pow,eval_natCast]
    exact dvd_mul_right _ _
  · exact dvd_trans (pow_dvd_pow _ (Nat.add_le_add_right
        (Nat.sub_le _ _) _)) (error_lower hE).2

end Summit
