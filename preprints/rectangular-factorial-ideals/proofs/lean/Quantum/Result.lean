import Quantum.Rectangle
import Quantum.Statement

/-! Connecting the independent statement sheet, including the formula in powers of factorials. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable {x y : R} {c : ℕ → R} {z : ℕ → ℕ}
variable {Q : R} {ρ : R →+* ZMod p}

open Polynomial

lemma triangular_prod (f : ℕ → R) (m : ℕ) :
    (∏ j ∈ range m, ∏ i ∈ range (j+1), f i) =
      ∏ i ∈ range m, f i ^ (m-i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,ih,prod_range_succ (n:=m) f,prod_range_succ,← mul_assoc,
      ← prod_mul_distrib,show m+1-m=1 by omega,pow_one]
    congr 1
    exact prod_congr rfl fun i hi => by
      rw [show m+1-i=m-i+1 by have := mem_range.mp hi;omega,pow_succ]

lemma sheet_ideal (Q : R) (r m : ℕ) : Rectangular.J Q r m = chainIdeal Q r m := by
  have he (z : ℕ → ℕ) : chain Q r m z = Rectangular.C Q r m z := by
    rw [chain,prod_mul_distrib,triangular_prod (fun i => segment Q 0 (z i))]
    rfl
  simp only [Rectangular.J,chainIdeal,he,pref]

lemma square_over_four (r : ℕ) : r/2*((r+1)/2) = r*r/4 := by
  rcases Nat.even_or_odd r with ⟨k,h⟩|⟨k,h⟩
  · have a : r/2=k := by omega
    have b : (r+1)/2=k := by omega
    rw [a,b,h,show (k+k)*(k+k)=4*(k*k) by ring]
    omega
  · have a : r/2=k := by omega
    have b : (r+1)/2=k+1 := by omega
    rw [a,b,h,show (2*k+1)*(2*k+1)=4*(k*(k+1))+1 by ring]
    omega

lemma switch_prime (x : R) {y w : R} (h : Associated y w) (r m p : ℕ) :
    corners x y r m p ≤ corners x w r m p := by
  rw [corners,Ideal.span_le]
  rintro _ ⟨k,hk,rfl⟩
  have hh : Associated (corner x y r m p k) (corner x w r m p k) :=
    Associated.mul_left _ h.pow_pow
  exact Ideal.mem_of_dvd _ hh.dvd' (Ideal.subset_span ⟨k,hk,rfl⟩)

theorem sheet_center (p : ℕ) [Fact p.Prime] : (Rectangular.P p).IsPrime := center_prime

theorem formula : Rectangular.Formula := by
  intro p r m _ _ A _ _ loc lo hi hm
  have : IsLocalization.AtPrime A (center p) := loc
  have hp : Nat.Prime p := Fact.out
  have h := local_associate (R:=A) hp
  have h' := le_antisymm (switch_prime (base (parameter A)) h.symm r m p)
    (switch_prime _ h _ _ _)
  dsimp only
  rw [sheet_ideal]
  change chainIdeal (parameter A) r m = _
  rw [(local_spot (p:=p)).local_formula hp lo hi hm,h']
  simp only [corners,corner,initial_value hm,square_over_four]
  rfl

theorem localized : Rectangular.Local := by
  intro p r m _ _ A _ _ loc ι _ _ G H lo hi hm h
  have : IsLocalization.AtPrime A (center p) := loc
  obtain ⟨ha,hb,hh⟩ := h
  rw [sheet_ideal] at ha hb
  exact local_obstruction lo hi hm ha hb hh

theorem integral : Rectangular.Global := by
  intro r m ι _ _ G H hr hm h
  obtain ⟨ha,hb,hh⟩ := h
  rw [sheet_ideal] at ha hb
  exact laurent_obstruction hr hm ha hb hh

end Quantum
