import Crest.Long
/-! A window of consecutive Taylor coefficients with a growing guaranteed length. -/
set_option autoImplicit false
noncomputable section
namespace Crest
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open Summit
open scoped Nat

variable {p k q x n t : ℕ} [hp : Fact p.Prime]

lemma linear (hp5 : 5 ≤ p) (k : ℕ) (hq : 0 < q) (x : ℕ) :
    5*(demand p k q x+2*(p^k*q))+2*x ≤ 5*(surplus p (p^k*q) x+10) := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    simp only [demand,pow_zero,one_mul,Nat.sub_self,zero_mul,add_zero]
    exact one_long hp5 hq x
  · exact long_many hp5 h hq x

def rangeOK (p n t : ℕ) := 4*p < n ∧
  (p*(t+9)<2*n ∨ (t≤1 ∧ (p≠5 ∨ n≠25)))

lemma range_first (hp5 : 5 ≤ p) (hk : 0 < k) (hq : 0 < q) (hn : p≠5 ∨ x+p*(p^k*q)≠25) :
    demand p k q x+1 ≤ surplus p (p^k*q) x := by
  have h := long_many hp5 hk hq x
  have hm : p ≤ p^k := Nat.le_self_pow hk.ne' p
  have hq' := Nat.le_mul_of_pos_right (p^k) hq
  by_contra hbad
  have hx : x=0 := by omega
  have ha : p^k*q=5 := by omega
  rw [ha,hx] at hn
  omega

lemma gain (hp5 : 5 ≤ p) (ht : rangeOK p (x+p*(p^k*q)) t) (hq : 0 < q) :
    demand p k q x+t ≤ surplus p (p^k*q) x := by
  obtain ⟨hn,h|⟨h,h5⟩⟩ := ht
  · have h1 := linear hp5 k hq x
    by_contra hb
    have h2 : 10*(p^k*q)+2*x ≤ 5*(t+9) := by omega
    have h3 := Nat.mul_le_mul_left p h2
    have h4 := Nat.mul_le_mul_left (2*x) hp5
    nlinarith only [h3,h4,h]
  · apply le_trans (Nat.add_le_add_left h _)
    rcases Nat.eq_zero_or_pos k with hk|hk
    · subst k
      simp only [demand,pow_zero,one_mul,Nat.sub_self,zero_mul,add_zero] at hn h5 ⊢
      exact one_first hp5 hq hn h5
    exact range_first hp5 hk hq h5

def works (p n t : ℕ) :=
  fac p n + t ≤ room p n ∧ GapAt p n (power p n+t) 0

lemma window (hp5 : 5 ≤ p) (ht : rangeOK p n t) : works p n t := by
  constructor
  · rcases ht with ⟨hn,h|⟨h,_⟩⟩
    · have h1 := Nat.mul_le_mul_right (t+9) hp5
      have h2 : (n-1-1)/(p-1) ≤ (n-1-1)/4 := Nat.div_le_div_left (by omega) (by decide)
      have h3 := fact_le hp5 ((n-1-1)/(p-1))
      have h4 := fact_le hp5 n
      simp only [room]
      omega
    · exact le_trans (Nat.add_le_add_left h _) (room_le _ _)
  · intro k q x hq hn
    subst n
    have h1 := gain hp5 ht hq
    have h2 := surplus_eq (show 2 ≤ p by omega) (p^k*q) x
    unfold demand at h1
    omega

omit hp in
lemma smaller (hu : works p n t) {j : ℕ} (h : j ≤ t) : works p n j := by
  obtain ⟨h1,h2⟩ := hu
  refine ⟨by omega,?_⟩
  intro k q x hq hn
  have := h2 k q x hq hn
  omega

theorem high (hp5 : 5 ≤ p) (hu : works p n t) {i : ℕ} (hi : power p n+t ≤ i) :
    (p:ℤ)^(fac p n+power p n+t) ∣ (liftAt p n).coeff i := by
  rw [add_assoc]
  exact upperAt (by omega) (scaled_of_flag (Passage.flags hp5)) (easy (by omega)) hu.2 hi

end Crest
