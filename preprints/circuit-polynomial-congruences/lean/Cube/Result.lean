import Cube.Lower
/-! Exact content and first surviving terms for the indicated dimensions. -/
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

open AlonTarsiOrders CubeSheet
variable {d r i q : ℕ} {z : ℤ}

variable [hp : Fact p.Prime]

lemma cover_info (h : Covers p r d z) :
    3 ≤ r ∧ 1 ≤ d ∧ d ≤ 2*p ∧ d+3 ≤ 2*p+(r-1)-1 ∧ ¬p ∣ z.natAbs ∧ Digit p (r-1) d z := by
  have ht := hp.out.two_le
  rcases h with ⟨rfl,hn,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,hn,rfl,rfl⟩|⟨rfl,hn,rfl,rfl⟩
  · refine ⟨by decide,by omega,by omega,by omega,?_,cube_digit⟩
    exact fun he => hn ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 11)).mp he)
  · exact ⟨by decide,by decide,by decide,by decide,by decide,eleven⟩
  · refine ⟨by decide,by omega,by omega,by omega,?_,four_digit hn⟩
    change ¬p ∣ 2*2*2*3
    have hu : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega
    have hv : ¬p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h;omega
    simp only [hp.out.dvd_mul,hu,hv,or_self,not_false_eq_true]
  · refine ⟨by decide,by omega,by omega,by omega,?_,five_digit hn⟩
    change ¬p ∣ 2*3*5
    intro h
    rw [hp.out.dvd_mul,hp.out.dvd_mul] at h
    rcases h with (h|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

lemma amp (hq : q ≠ 0) (hz : ¬ p ∣ z.natAbs) :
    ¬ (p:ℤ)^(padicValNat p q+1) ∣ (q:ℤ)*z := by
  have hv : z.natAbs ≠ 0 := fun e => hz (e.symm ▸ dvd_zero _)
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    padicValNat_dvd_iff_le (Nat.mul_ne_zero hq hv),padicValNat.mul hq hv,
    padicValNat.eq_zero_of_not_dvd hz]
  omega

lemma found (hm : l.prod ≠ 0) (h : Covers p l.length d z) (m : ℕ) :
    let q := qv p (l.length-1) l
    let w := (p:ℤ)^(padicValNat p q+1)
    let N := (weights p l m).1
    (∀ i < d, w ∣ (Y p m l).coeff (N-i)) ∧ w ∣ (Y p m l).coeff (N-d) - (q:ℤ)*z ∧
      ¬ w ∣ (Y p m l).coeff (N-d) := by
  obtain ⟨hr,hj,hs,hb,hz,hd⟩ := cover_info h
  have he {i : ℕ} := descending (i:=i) hd (by omega) hj hb hs (by omega : l.length=l.length-1+1) hm m
  have hh := he (le_refl d)
  rw [ite_eq_left rfl] at hh
  refine ⟨?_,hh,?_⟩
  · intro i hi
    have hi' := he hi.le
    rwa [ite_eq_right (ne_of_lt hi),sub_zero] at hi'
  · intro hv
    exact amp (q:=qv p (l.length-1) l) (Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hm)
      hz ((dvd_sub_right hv).mp hh)

theorem content (hm : l.prod ≠ 0) (h : Covers p l.length d z) (m k : ℕ) :
    (p:ℤ[X])^k ∣ Y p m l ↔ k ≤ padicValNat p (qv p (l.length-1) l) := by
  constructor
  · intro he
    by_contra! hn
    have hd := (pow_dvd_pow (p:ℤ[X]) hn).trans he
    rw [← C_eq_natCast,← _root_.map_pow,C_dvd_iff_dvd_coeff] at hd
    exact (found hm h m).2.2 (hd _)
  · exact fun ht => (pow_dvd_pow _ ht).trans (whole (cover_info h).1 hm m)

lemma literal : SpinSheet.j=circuitPolyStar := funext Rotation.same_j

theorem exact_test : CubeSheet.ExactContent := by
  intro p m k _ l d z hm h
  rw [literal]
  exact content hm h m k

theorem location_test : CubeSheet.Location := by
  intro p m _ l d z hm h
  obtain ⟨hr,_,hs,_⟩ := cover_info h
  obtain ⟨ha,hb⟩ := faces p m l
  rw [literal]
  dsimp only
  rw [ha.degree,hb.degree,balance_degree hr]
  exact ⟨rfl,hs.trans (space hr hm m),found hm h m⟩

end Cube
