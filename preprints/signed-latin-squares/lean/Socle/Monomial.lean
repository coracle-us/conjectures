import Socle.Pad
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

open MvPolynomial
open scoped Pointwise
namespace Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Q : ℕ}

lemma chunks (x : MvPolynomial ι R) (hq : 0 < Q) (h : ℕ)
    (hx : x ∈ (Set.range (fun i : ι => (X i : MvPolynomial ι R)^Q)) ^ h) :
    ∃ D : ι →₀ ℕ, (∑ i, D i / Q) = h ∧ monomial D 1 = x := by
  induction h generalizing x with
  | zero =>
    rw [pow_zero,←Set.singleton_one] at hx
    obtain rfl : x = 1 := hx
    exact ⟨0,by simp,by simp⟩
  | succ h ih =>
    rw [pow_succ] at hx
    obtain ⟨u,hu,_,⟨i,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨D,hd,he⟩ := ih u hu
    refine ⟨D + Finsupp.single i Q,?_,by rw [monomial_add_single,he]⟩
    have hh (j : ι) : (D + Finsupp.single i Q) j / Q =
        D j / Q + if i=j then 1 else 0 := by
      rw [Finsupp.add_apply,Finsupp.single_apply]
      split
      · simpa using Nat.add_mul_div_left (D j) 1 hq
      simp
    simp only [hh,sum_add_distrib,hd,sum_ite_eq,ite_eq_left (mem_univ i)]

lemma miss [Nontrivial R] (hq : 0 < Q) (D : ι →₀ ℕ) (hd : ∑ i, D i / Q = h) :
    monomial D (1:R) ∉ Ideal.span (Set.range (fun i : ι => (X i : MvPolynomial ι R)^Q)) ^ (h+1) := by
  let V := {B : ι →₀ ℕ | (∑ i, B i / Q) = h+1}
  rw [span_pow]
  have hi : (Set.range (fun i : ι => (X i : MvPolynomial ι R)^Q)) ^ (h+1) ⊆
      (fun s => monomial s (1:R)) '' V := by
    intro x hx
    obtain ⟨A,ha,he⟩ := chunks x hq _ hx
    exact ⟨A,ha,he⟩
  intro hn
  have hs := mem_ideal_span_monomial_image.mp (Ideal.span_mono hi hn)
  obtain ⟨A,ha,hA⟩ := hs D (by simp [mem_support_iff,coeff_monomial])
  have he := sum_le_sum (s:=univ) (fun i _ => Nat.div_le_div_right (hA i) (c:=Q))
  change (∑ i, A i / Q) = h+1 at ha
  rw [ha,hd] at he
  omega

omit [DecidableEq ι] in
lemma hit (R : Type u) [CommRing R] (D : ι →₀ ℕ) :
    monomial D (1:R) ∈ Ideal.span (Set.range (fun i : ι => (X i : MvPolynomial ι R)^1)) ^
      (∑ i, D i) := by
  let J := Ideal.span (Set.range (fun i : ι => (X i : MvPolynomial ι R)^1))
  have hg (i : ι) : (X i : MvPolynomial ι R) ∈ J := by
    have : (X i : MvPolynomial ι R)^1 ∈ J := Ideal.subset_span ⟨i,rfl⟩
    rwa [pow_one] at this
  have hp := Ideal.prod_mem_prod (s:=univ) (I:=fun i => J^(D i))
    (x:=fun i => (X i : MvPolynomial ι R) ^ D i)
    (fun i _ => Ideal.pow_mem_pow (hg i) _)
  have he : (∏ i, (X i : MvPolynomial ι R) ^ D i) = monomial D 1 := by
    rw [←prod_X_pow_eq_monomial]
    symm
    apply prod_subset (subset_univ _)
    intro j _ hj
    have hz : D j = 0 := by simpa using hj
    rw [hz,pow_zero]
  rw [he,Finset.prod_pow_eq_pow_sum] at hp
  exact hp

lemma construct (m k : ℕ) (hq : 0 < Q) (hpos : 0 < k ∨ h = 0) (hk : k ≤ m) :
    ∃ D : Fin m × Fin k →₀ ℕ, (∑ i, D i) = limit m k Q h ∧ (∑ i, D i / Q) = h := by
  have hu : ∃ u : Fin m × Fin k → ℕ, (∑ i, u i) = h := by
    rcases hpos with hp|hh
    · let c : Fin m × Fin k := (⟨0,by omega⟩,⟨0,hp⟩)
      exact ⟨fun i => if c = i then h else 0,by simp⟩
    exact ⟨fun _ => 0,by simp [hh]⟩
  obtain ⟨u,hu⟩ := hu
  let D := Finsupp.equivFunOnFinite.symm (fun i => Q-1+Q*u i)
  have he (i : Fin m × Fin k) : D i = Q-1 + Q*u i := by simp [D]
  refine ⟨D,?_,?_⟩
  · simp only [he,sum_add_distrib,←mul_sum,hu,sum_const,card_univ,
      Fintype.card_prod,Fintype.card_fin,smul_eq_mul,limit]
  · simp only [he,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (show Q-1 < Q by omega),
      zero_add,hu]

lemma lower_free (R : Type u) [CommRing R] [Nontrivial R]
    (hq : 0 < Q) (hpos : 0 < k ∨ h = 0) (hk : k ≤ m) :
    ¬ entries (matrix R m k) 1 ^ limit m k Q h ≤ entries (matrix R m k) Q ^ (h+1) := by
  obtain ⟨D,hd,hh⟩ := construct m k hq hpos hk
  intro hl
  rw [←hd] at hl
  exact miss (R:=R) hq D hh (hl (hit R D))

end Generic
end Socle
