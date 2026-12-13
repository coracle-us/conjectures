import Retain.Index
/-! Integral divisibility of the scalar by the retained linear factors. -/
set_option autoImplicit false
noncomputable section
namespace Retain
open Finset Polynomial Summit
open scoped Nat
variable {p n m k l r h d x w j u i : ℕ}

def price (p h : ℕ) (T : ℤ[X]) : ℤ[X] :=
  ∏ u ∈ range h, ∏ i ∈ range (u/(p-1)+1), (T+h-u-1-i)

def strand (p w : ℕ) : ℤ[X] := (p:ℤ[X])*(X-C (w:ℤ))
def chunk (p r l : ℕ) : ℤ[X] := ∏ j ∈ range r, strand p (j+1) ^ kept p r l (j+1)
def centre (p r : ℕ) : ℤ[X] := (p:ℤ[X])*(X:ℤ[X])-(r:ℤ[X])

lemma price_succ (p h : ℕ) (T : ℤ[X]) :
    price p (h+1) T = price p h (T+1) * ∏ i ∈ range (h/(p-1)+1), (T-i) := by
  rw [price,prod_range_succ,price,Nat.cast_add,Nat.cast_one]
  congr 1
  · refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
    ring
  · refine prod_congr rfl fun i _ => ?_
    ring

lemma width_shift (hp : 0 < p) (hm : 0 < m) (he : d+p*k=m*r) :
    r=p*k/m+Ladder.width d m ∧ k/m=(p*k/m)/p := by
  constructor
  · have h1 := Nat.div_mul_le_self (p*k) m
    have h2 := Nat.lt_div_mul_add (a:=p*k) hm
    have h3 : p*k/m ≤ r := by
      rw [Nat.div_le_iff_le_mul_add_pred hm]
      omega
    rw [Ladder.width]
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h3
    rw [ha,mul_add,mul_comm m (_ / _),mul_comm m a] at he
    rw [ha]
    congr 1
    symm
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]
      omega
  · rw [Nat.div_div_eq_div_mul,mul_comm m p,Nat.mul_div_mul_left _ _ hp]

lemma root_dvd {e : ℕ} (hp : 2 ≤ p) (hr : r=e+h) (hl : l=e/p) :
    chunk p r l ∣ price p h (centre p r) := by
  let f (q : Pair) := centre p r + h - q.1 - 1 - q.2
  have ht : (roots p r l).image (place p e l) ⊆ entries p h := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact (info hp hr hl hq).1
  have h1 : (∏ q ∈ entries p h, f q) = price p h (centre p r) := by
    rw [entries,prod_sigma]
    rfl
  rw [← h1]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ f ht)
  rw [prod_image (distinct hp hr hl)]
  apply dvd_of_eq
  have h2 (q) (hq : q ∈ roots p r l) : f (place p e l q) = strand p (q.1+1) := by
    have h3 := (info hp hr hl hq).2.1
    have h4 : (e:ℤ[X])+(place p e l q).1+1+(place p e l q).2=p*((q.1+1:ℕ):ℤ[X]) := by
      exact_mod_cast h3
    unfold f strand centre
    rw [hr,Nat.cast_add,C_eq_natCast]
    linear_combination -h4
  rw [prod_congr rfl h2,roots,prod_sigma,chunk]
  simp only [prod_const,card_range]

end Retain
