import Socle.Bound
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

open scoped Pointwise

lemma span_pow (T : Set R) (e : ℕ) : (Ideal.span T)^e = Ideal.span (T^e) := by
  induction e with
  | zero => rw [pow_zero,pow_zero,←Set.singleton_one,Ideal.span_singleton_one,Ideal.one_eq_top]
  | succ e ih => rw [pow_succ,pow_succ T,ih,Ideal.span_mul_span]

lemma pow_terms (Y : Matrix (Fin m) (Fin m) R) (e : ℕ) :
    ∀ z ∈ Set.range (fun x : Fin m × Fin m => Y x.1 x.2 ^ 1) ^ e,
    ∃ A : Grid m, area A = e ∧ value Y A = z := by
  induction e with
  | zero =>
    rw [pow_zero,←Set.singleton_one]
    intro z hz
    obtain rfl : z = 1 := hz
    exact ⟨0,by simp [area],by simp [value]⟩
  | succ e ih =>
    rw [pow_succ]
    intro z hz
    obtain ⟨u,hu,_,⟨⟨a,b⟩,rfl⟩,rfl⟩ := Set.mem_mul.mp hz
    obtain ⟨A,hA,hv⟩ := ih _ hu
    exact ⟨A + point a b 1,by rw [area_add,hA,area_point],by rw [value_add,value_point,hv]⟩

lemma entry (Z : Matrix (Fin m) (Fin n) R) (Q : ℕ) (a : Fin m) (b : Fin n) :
    Z a b ^ Q ∈ entries Z Q := Ideal.subset_span ⟨(a,b),rfl⟩

universe v
lemma entries_map {S : Type v} [CommRing S] (f : R →+* S)
    (Z : Matrix (Fin m) (Fin n) R) (Q : ℕ) :
    (entries Z Q).map f = entries (Z.map f) Q := by
  rw [entries,entries,Ideal.map_span,← Set.range_comp]
  simp only [Function.comp_def,map_pow,Matrix.map_apply]

lemma map_zero_criterion {I K : Ideal R} :
    I.map (Ideal.Quotient.mk K) = ⊥ ↔ I ≤ K := by
  rw [Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker]

lemma quotient_char [Fact p.Prime] [CharP R p] {K : Ideal R} (hk : K ≠ ⊤) :
    CharP (R ⧸ K) p := by
  have := Ideal.Quotient.nontrivial_iff.mpr hk
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [←map_natCast (Ideal.Quotient.mk K),CharP.cast_eq_zero R p,map_zero]

lemma nil_bound [Fact p.Prime] [CharP R p] (hy : kills k Y)
    (hn : entries Y p ^ (h+1) = ⊥) :
    entries Y 1 ^ (m*k*(p-1)+p*h+1) = ⊥ := by
  apply bot_unique
  rw [entries,span_pow,Ideal.span_le]
  intro x hx
  obtain ⟨A,hA,he⟩ := pow_terms Y _ _ hx
  change x ∈ (⊥ : Ideal R)
  rw [Ideal.mem_bot,←he]
  by_contra! hv
  have ha : Live.{u} p k h 0 A :=
    ⟨R,inferInstance,inferInstance,entries Y p,1,Y,hn,by simp,hy,entry _ _,by simpa using hv⟩
  have := ha.bound
  omega

lemma first_step [Fact p.Prime] [CharP R p] (hy : kills k Y) (h : ℕ) :
    entries Y 1 ^ (m*k*(p-1)+p*h+1) ≤ entries Y p ^ (h+1) := by
  let K := entries Y p ^ (h+1)
  change _ ≤ K
  by_cases ht : K = ⊤
  · rw [ht]
    exact le_top
  have : CharP (R ⧸ K) p := quotient_char ht
  rw [←map_zero_criterion,Ideal.map_pow,entries_map]
  apply nil_bound (hy.map _)
  rw [←entries_map,←Ideal.map_pow]
  exact Ideal.map_quotient_self K

lemma square [Fact p.Prime] [CharP R p] (hy : kills k Y) (e h : ℕ) :
    entries Y 1 ^ (limit m k (p^e) h + 1) ≤ entries Y (p^e) ^ (h+1) := by
  induction e generalizing Y with
  | zero => simp [limit]
  | succ e ih =>
    have hh := ih (hy.map (frobenius R p))
    have he (n : ℕ) : entries (Y.map (frobenius R p)) n = entries Y (p*n) := by
      simp only [entries,Matrix.map_apply,frobenius_def,pow_mul]
    rw [he,he,mul_one] at hh
    rw [pow_succ' p e]
    have hp := (Fact.out : p.Prime).pos
    have hu : limit m k (p * p^e) h = m*k*(p-1)+p*limit m k (p^e) h := by
      unfold limit
      have hn : 1 ≤ p^e := pow_pos hp e
      have hm : 1 ≤ p * p^e := Nat.mul_pos hp hn
      zify
      push_cast [Nat.cast_sub hm,Nat.cast_sub hn,Nat.cast_sub hp]
      ring
    rw [hu]
    exact (first_step hy _).trans hh

end Socle
