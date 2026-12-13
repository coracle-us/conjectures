import Cube.Perfect
/-! After the equality class, two layers suffice. -/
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

def gap (π : Spin p) := (p-1)/2-#(zeroes π)
def remnant (p : ℕ) [Fact p.Prime] := univ \ perfect p
def layer (p : ℕ) [Fact p.Prime] (j : ℕ) :=
  (remnant p).filter (fun π => gap π = j)
def count (p : ℕ) [Fact p.Prime] (a : ℕ) :=
  #((layer p 2).filter (fun π => #(other π)=a))

lemma rem_mem : π ∈ remnant p ↔ ¬nice π := by simp [remnant,mem_perfect]

lemma gap_info (ho : 2 < p) (h : π ∈ remnant p) :
    0 < gap π ∧ #(other π) < 2*gap π ∧ #(zeroes π) = (p-1)/2 - gap π := by
  have ht := twice ho
  have hq := cost_bound π
  have he := mt min_nice (rem_mem.mp h)
  unfold gap
  omega

lemma term_layer (ho : 2 < p) (h : π ∈ layer p j) (x y : R) :
    term x y π = (x^(p-2))^j * x^(2*j-#(other π)) *
      (y^p)^((p-1)/2-j) * y^#(other π) := by
  obtain ⟨h₀,h₁⟩ := mem_filter.mp h
  have hi := gap_info ho h₀
  have hl : j ≤ (p-1)/2 := h₁ ▸ Nat.sub_le _ _
  rw [h₁] at hi
  have he : p*((p-1)/2) - (p*((p-1)/2-j)+#(other π)) = (p-2)*j+(2*j-#(other π)) := by
    have := Nat.mul_le_mul_left p hl
    have := Nat.mul_le_mul_right j (show 2 ≤ p by omega)
    rw [Nat.mul_sub,Nat.sub_mul]
    omega
  rw [term,score,hi.2.2,N_half ho,he,pow_add,pow_add,← pow_mul,← pow_mul,← mul_assoc]

lemma term_dead (ho : 2 < p) (h : π ∈ remnant p) (hg : 3 ≤ gap π)
    (hx : (x^(p-2))^3*x=0) (y : R) : term x y π = 0 := by
  have hi := gap_info ho h
  rw [term_layer ho (show π ∈ layer p (gap π) from mem_filter.mpr ⟨h,rfl⟩),
     ← pow_mul,← pow_add]
  rw [← pow_mul,← pow_succ] at hx
  have hh := Nat.mul_le_mul_left (p-2) hg
  rw [pow_eq_zero_of_le (by omega : (p-2)*3+1 ≤ (p-2)*gap π+(2*gap π - #(other π))) hx]
  simp

lemma layer_one (ho : 2 < p) (x y : R) :
    ∑ π ∈ layer p 1, term x y π = (#(layer p 1):R)*x^p*(y^p)^((p-1)/2-1) := by
  have hf (π : Spin p) (h : π ∈ layer p 1) : term x y π = x^p*(y^p)^((p-1)/2-1) := by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp h
    have hh := (gap_info ho h₀).2.1
    have hn := not_single ho π
    rw [term_layer ho h,show #(other π)=0 by omega,pow_zero,mul_one,pow_one,← pow_add,
      show p-2+(2*1-0)=p by omega]
  rw [sum_congr rfl hf,sum_const,nsmul_eq_mul,mul_assoc]

def Q (x y : R) (e : ℕ → R) :=
  e 0*x^4 + e 1*x^3*y + e 2*x^2*y^2 + e 3*x*y^3

lemma layer_two (ho : 2 < p) (x y : R) :
    ∑ π ∈ layer p 2, term x y π =
      (x^(p-2))^2*(y^p)^((p-1)/2-2)*Q x y (fun a => (count p a:R)) := by
  have hm (π : Spin p) (h : π ∈ layer p 2) : #(other π) ∈ range 4 := by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp h
    have hh := (gap_info ho h₀).2.1
    rw [mem_range]
    omega
  have he (a : ℕ) (_ : a ∈ range 4) :
      ∑ π ∈ (layer p 2).filter (fun π => #(other π) = a), term x y π =
        (count p a:R) * ((x^(p-2))^2*x^(4-a)*(y^p)^((p-1)/2-2)*y^a) := by
    rw [count,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro π h
    obtain ⟨h₀,h₁⟩ := mem_filter.mp h
    rw [term_layer ho h₀,h₁]
  rw [← sum_fiberwise_of_maps_to (g:=fun π => #(other π)) hm,sum_congr rfl he]
  norm_num [sum_range_succ,Q]
  ring

lemma split_rest (ho : 2 < p) (hx : (x^(p-2))^3*x=0) (y : R) :
    ∑ π : Spin p, term x y π = ∑ π ∈ perfect p, term x y π +
      ∑ π ∈ layer p 1, term x y π + ∑ π ∈ layer p 2, term x y π := by
  have h₀ : (layer p 1) ⊆ remnant p := filter_subset ..
  have h₁ : (layer p 2) ⊆ remnant p \ layer p 1 := by
    intro π h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨ha,fun e => by have := (mem_filter.mp e).2;omega⟩
  rw [add_assoc,← sum_sdiff (subset_univ (perfect p)),add_comm]
  change _ + (∑ π ∈ remnant p, term x y π) = _
  rw [← sum_sdiff h₀,add_comm (∑ π ∈ remnant p \ layer p 1, term x y π)]
  congr 2
  symm
  apply sum_subset h₁
  intro π h hn
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  have h₂ := (gap_info ho ha).1
  have h₃ : gap π ≠ 1 := fun he => hb (mem_filter.mpr ⟨ha,he⟩)
  have h₄ : gap π ≠ 2 := fun he => hn (mem_filter.mpr ⟨ha,he⟩)
  exact term_dead ho ha (by omega) hx y

lemma split_shift (hc : (p:R)=0) (ho : 2 < p) (hx : (φ X^(p-2))^3*φ X=0) (n : ℕ) :
    shifted p φ n = block (φ X^(p-2)) (φ X) n ^ ((p-1)/2) +
      (#(layer p 1):R)*φ X^p*(1+(n:R)*φ X^p)^((p-1)/2-1) +
      (φ X^(p-2))^2*(1+(n:R)*φ X^p)^((p-1)/2-2)*
        Q (φ X) (1+(n:R)*φ X) (fun a => (count p a:R)) := by
  rw [shifted_sum hc ho,split_rest ho hx,top_block hc ho,layer_one ho,layer_two ho,
     one_fp hc,mul_pow,nat_fp hc]

end Cube
