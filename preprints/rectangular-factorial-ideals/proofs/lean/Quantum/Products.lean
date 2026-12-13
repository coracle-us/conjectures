import Quantum.QuantumNumber

/-!
# Exact products without quotients

An interval a ≤ i < b contributes [a+1] through [b].
Each factorial [z i]! appears once at each j with i ≤ j < m.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable {x y : R} {c : ℕ → R} {z : ℕ → ℕ}
variable {Q : R} {ρ : R →+* ZMod p}

def segment (Q : R) (a b : ℕ) := ∏ i ∈ Ico a b, qnum Q (i+1)

def hook (Q : R) (r m : ℕ) := ∏ j ∈ range r, segment Q j (m+j)

def chain (Q : R) (r m : ℕ) (z : ℕ → ℕ) :=
  ∏ j ∈ range m, (segment Q (pref z j+j) (r+j) *
                   ∏ i ∈ range (j+1), segment Q 0 (z i))

def chainIdeal (Q : R) (r m : ℕ) : Ideal R :=
  Ideal.span {d | ∃ z, pref z m = r ∧ d = chain Q r m z}

lemma flags (b e : ℕ) : (∑ i ∈ range b, flag (i+1) e) = b/e := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ,ih,Nat.succ_div];rfl

lemma flag_Ico (h : a ≤ b) (e : ℕ) :
    (∑ i ∈ Ico a b, flag (i+1) e) = b/e - a/e := by
  have ht := sum_range_add_sum_Ico (fun i => flag (i+1) e) h
  rw [flags,flags] at ht
  omega

lemma prod_powers (I : Finset ℕ) (f : ℕ → R) (u : ℕ → ℕ → ℕ)
    (h : ∀ i ∈ I, Associated (f i) (powers x y c p n (u i))) :
    Associated (∏ i ∈ I, f i) (powers x y c p n (fun e => ∑ i ∈ I, u i e)) := by
  refine (Associated.prod I f _ h).trans (Associated.of_eq ?_)
  unfold powers higher
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,prod_comm]
  simp_rw [prod_pow_eq_pow_sum]

lemma mul_powers (u v : ℕ → ℕ) {d w : R}
    (h : Associated d (powers x y c p n u))
    (g : Associated w (powers x y c p n v)) :
    Associated (d*w) (powers x y c p n (fun e => u e + v e)) := by
  refine (h.mul_mul g).trans (Associated.of_eq ?_)
  unfold powers higher
  simp only [pow_add,prod_mul_distrib]
  ring

lemma Spot.interval (t : Spot ρ Q) (hp : Nat.Prime p) (h : a ≤ b) (hb : b < idx p (n+2)) :
    Associated (segment Q a b)
      (powers (base Q) (next Q p) (tails Q p) p n (fun e => b/e - a/e)) := by
  have hz : (fun e => b/e - a/e) = (fun e => ∑ i ∈ Ico a b, flag (i+1) e) :=
    funext fun e => (flag_Ico h e).symm
  rw [hz]
  exact prod_powers _ (fun i => qnum Q (i+1)) (fun i => flag (i+1))
    (fun i hi => t.factors hp (by omega) (by have := (mem_Ico.mp hi).2; omega))

lemma Spot.hooks (t : Spot ρ Q) (hp : Nat.Prime p) (hb : r+m < idx p (n+2)) :
    Associated (hook Q r m) (hookprod (base Q) (next Q p) (tails Q p) p n r m) := by
  exact prod_powers _ (fun j => segment Q j (m+j)) (fun j e => (m+j)/e - j/e)
    (fun j hj => t.interval hp (by omega) (by have := mem_range.mp hj; omega))

lemma Spot.block (t : Spot ρ Q) (hp : Nat.Prime p) (hb : r+m < idx p (n+2))
    (hz : pref z m = r) (hj : j < m) :
    Associated (∏ i ∈ range (j+1), segment Q 0 (z i))
      (powers (base Q) (next Q p) (tails Q p) p n (fun e => parts z e j)) := by
  apply prod_powers _ (fun i => segment Q 0 (z i)) (fun i e => z i / e)
  intro i hi
  have hu : z i ≤ pref z j := single_le_sum (f:=z) (fun i _ => Nat.zero_le _) hi
  have hs := pref_mono z hj.le
  simpa using t.interval hp (Nat.zero_le (z i)) (by omega : z i < idx p (n+2))

lemma per_prefix (h : pref z j ≤ r) (e : ℕ) :
    (r+j)/e - (pref z j+j)/e + parts z e j = (r+j)/e - (digits z e j+j)/e := by
  by_cases he : e = 0
  · simp [he,parts,pref]
  have hq : (pref z j+j)/e = (digits z e j+j)/e + parts z e j := by
    rw [divide_prefix z e j,add_right_comm,Nat.add_mul_div_left _ _ (by omega)]
  have hx := Nat.div_le_div_right (c:=e) (Nat.add_le_add_right h j)
  omega

theorem Spot.chain_factors (t : Spot ρ Q) (hp : Nat.Prime p) (hb : r+m < idx p (n+2))
    (hz : pref z m = r) :
    Associated (chain Q r m z) (value (base Q) (next Q p) (tails Q p) p n r m z) := by
  unfold chain
  refine prod_powers _ _ (fun j e => (r+j)/e - (digits z e j+j)/e) ?_
  intro j hj
  have h := mem_range.mp hj
  have hq : pref z j ≤ r := hz ▸ pref_mono z h.le
  simp_rw [← per_prefix hq]
  exact mul_powers _ _ (t.interval hp (by omega) (by omega : r+j < idx p (n+2)))
    (t.block hp hb hz h)

theorem Spot.chain_profile (t : Spot ρ Q) (hp : Nat.Prime p) (hb : r+m < idx p (n+2)) :
    chainIdeal Q r m = profile (base Q) (next Q p) (tails Q p) p n r m := by
  apply le_antisymm
  · rw [chainIdeal,Ideal.span_le]
    rintro _ ⟨z,hz,rfl⟩
    exact Ideal.mem_of_dvd _ (t.chain_factors hp hb hz).dvd'
      (Ideal.subset_span ⟨z,hz,rfl⟩)
  · rw [profile_le]
    intro z hz
    exact Ideal.mem_of_dvd _ (t.chain_factors hp hb hz).dvd
      (Ideal.subset_span ⟨z,hz,rfl⟩)

lemma cutoff (hp : Nat.Prime p) (a : ℕ) : a < idx p (a+2) := by
  have h := Nat.lt_pow_self (n:=a+2) hp.one_lt
  unfold idx
  omega

theorem Spot.local_formula (t : Spot ρ Q) (hp : Nat.Prime p)
    (lo : p < r) (hi : r < 2*p) (hm : r ≤ m) :
    chainIdeal Q r m = corners (base Q) (next Q p) r m p := by
  rw [t.chain_profile hp (cutoff hp (r+m)), profile_exact hi lo hp.two_le hm]

end Quantum
