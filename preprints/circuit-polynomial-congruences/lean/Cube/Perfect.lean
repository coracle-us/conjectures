import Cube.Mark
import Cube.Small
/-! The entire minimum-cost part of the prime kernel resums to a power. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}
open Leading
variable {R S : Type} [CommRing R] [CommRing S] {φ : ℤ[X] →+* R}
variable {x a b : R} {l : List ℕ}

open Equiv
variable [hp : Fact p.Prime] {π : Spin p}

def term (x y : R) (π : Spin p) := x^(p.choose 2 - score π)*y^score π

lemma shifted_sum (hc : (p:R)=0) (ho : 2 < p) (n : ℕ) :
    shifted p φ n = ∑ π : Spin p, term (φ X) (1+(n:R)*φ X) π := by
  rw [shifted,prime_eval hc (prime_translate kernel_reduction n),kernel,Polynomial.sum_comp,
    reflect_sum,_root_.map_sum]
  apply sum_congr rfl
  intro π _
  rw [pow_comp,X_comp,reflect_shift n (ceiling ho _)]
  simp [term]

lemma term_pairs (ho : 2 < p) (h : π ∈ pairs p j) (x y : R) :
    term x y π = (x^(p-2)*y^2)^j * (y^p)^((p-1)/2-j) := by
  obtain ⟨hn,hf⟩ := mem_pairs.mp h
  have hm := hn.min ho
  have ht := (hn.other_eq ho).trans hf
  have he := twice ho
  rw [term,score,ht,show #(zeroes π)=(p-1)/2-j by omega,N_half ho,mul_pow,
    ← pow_mul,← pow_mul,← pow_mul,pow_add]
  have hh : p*((p-1)/2) - (p*((p-1)/2-j)+2*j) = (p-2)*j := by
    have := Nat.mul_le_mul_left p (show j ≤ (p-1)/2 by omega)
    rw [Nat.mul_sub,Nat.sub_mul]
    omega
  rw [hh]
  ring

open Classical in
def perfect (p : ℕ) [Fact p.Prime] := univ.filter (nice (p:=p))

lemma mem_perfect : π ∈ perfect p ↔ nice π := by simp [perfect]

theorem perfect_sum (ho : 2 < p) (x y : R) :
    ∑ π ∈ perfect p, term x y π = (x^(p-2)*y^2+y^p)^((p-1)/2) := by
  have hm (π : Spin p) (h : π ∈ perfect p) : #(fixed π)/2 ∈ range ((p-1)/2+1) := by
    have hn := mem_perfect.mp h
    have he := hn.min ho
    have hf := hn.other_eq ho
    rw [mem_range]
    omega
  have he (j : ℕ) :
      (perfect p).filter (fun π => #(fixed π)/2=j) = pairs p j := by
    ext π
    rw [mem_filter,mem_perfect,mem_pairs]
    refine and_congr_right fun hn => ?_
    have h := hn.min ho
    have ht := hn.other_eq ho
    have := twice ho
    omega
  rw [← sum_fiberwise_of_maps_to (g:=fun π => #(fixed π)/2) hm,add_pow]
  apply sum_congr rfl
  intro j _
  rw [he,sum_congr rfl (fun π h => term_pairs ho h x y),sum_const,nsmul_eq_mul,pairs_count ho,
    mul_comm]

def phi (x : R) (n : ℕ) := (1+(n:R)*x)^2+(n:R)*x^2
def block (t x : R) (n : ℕ) := 1+t*phi x n

lemma top_block (hc : (p:R)=0) (ho : 2 < p) (x : R) (n : ℕ) :
    ∑ π ∈ perfect p, term x (1+(n:R)*x) π = block (x^(p-2)) x n ^ ((p-1)/2) := by
  rw [perfect_sum ho,one_fp hc,mul_pow,nat_fp hc,block,phi]
  congr 1
  rw [show x^p=x^(p-2)*x^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
  ring

end Cube

