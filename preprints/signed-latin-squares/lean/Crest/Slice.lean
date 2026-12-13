import Crest.Window
/-! Truncating to a consecutive block of high coefficients before dividing. -/
set_option autoImplicit false
noncomputable section
namespace Crest
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open Summit
open scoped Nat

variable {p n t j : ℕ} [hp : Fact p.Prime]

def slice (a t : ℕ) (F : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range t, monomial (a+i) (F.coeff (a+i))

omit hp in
lemma slice_coeff (F : ℤ[X]) (a t j : ℕ) :
    (slice a t F).coeff (a+j) = if j < t then F.coeff (a+j) else 0 := by
  simp [slice,finsetSum_coeff,coeff_monomial,sum_ite_eq']

def readout (p n t : ℕ) :=
    slice (power p n) t (liftAt p n) /ₘ layers p n

omit hp in
lemma above (F : ℤ[X]) (hi : power p n ≤ j) :
    (layers p n * (F /ₘ layers p n)).coeff j = F.coeff j := by
  have h := degree_modByMonic_lt F (monic_layers p n)
  rw [degree_eq_natDegree (monic_layers p n).ne_zero,degree_layers] at h
  have h0 : (F %ₘ layers p n).coeff j=0 :=
    coeff_eq_zero_of_degree_lt (h.trans_le (by exact_mod_cast hi))
  have h1 := congrArg (fun f : ℤ[X] => f.coeff j) (modByMonic_add_div F (layers p n))
  simpa only [coeff_add,h0,zero_add] using h1

omit hp in
lemma after (hu : works p n t) {E : ℤ[X]} (hE : E ∈ errorIdeal p n) :
    (p:ℤ[X])^(fac p n+power p n+t) ∣ E ∧
    (p:ℤ)^(fac p n+power p n+t+tailCost p n) ∣ E.eval 0 := by
  have h := hu.1
  obtain ⟨h1,h2⟩ := error_mem.mp hE
  exact ⟨dvd_trans (pow_dvd_pow _ (by omega)) h1,dvd_trans (pow_dvd_pow _ (by omega)) h2⟩

lemma read_correct (hp5 : 5 ≤ p) (hu : works p n t)
    {Q E : ℤ[X]} (he : liftAt p n=layers p n*Q+E) (hE : E ∈ errorIdeal p n) :
    (p:ℤ[X])^(fac p n+power p n+t) ∣ Q-readout p n t := by
  apply monic_descent (n:=n)
  intro i hi
  rw [mul_sub,coeff_sub,readout,above _ hi]
  have hw : (p:ℤ)^(fac p n+power p n+t) ∣ (liftAt p n).coeff i -
      (slice (power p n) t (liftAt p n)).coeff i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [slice_coeff]
    split
    · simp
    · rw [sub_zero]
      exact high hp5 hu (by omega)
  have hd := scaled_only (after hu hE).1 i
  nth_rw 1 [he,coeff_add] at hw
  rw [add_sub_right_comm,dvd_add_left hd] at hw
  exact hw

theorem recover (hp5 : 5 ≤ p) (hu : works p n t) :
    liftAt p n - layers p n * readout p n t ∈
      Ideal.span {(p:ℤ[X])^(fac p n+power p n+t)} ⊓
        Ideal.comap (evalRingHom 0) (Ideal.span {(p:ℤ)^(fac p n+power p n+t+tailCost p n)}) := by
  obtain ⟨Q,E,he,_,hE⟩ := precision_mem.mp (Passage.flags hp5 n)
  have h := read_correct hp5 hu he hE
  have h' := after hu hE
  rw [Ideal.mem_inf,Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton,
    he,add_sub_right_comm,← mul_sub]
  constructor
  · exact dvd_add (dvd_mul_of_dvd_right h _) h'.1
  · change _ ∣ eval 0 _
    rw [eval_add,eval_mul]
    apply dvd_add _ h'.2
    rw [pow_add,mul_comm]
    refine mul_dvd_mul (layers_at_zero _ _) ?_
    obtain ⟨S,hs⟩ := h
    rw [hs,eval_mul,eval_pow,eval_natCast]
    exact dvd_mul_right _ _

end Crest
