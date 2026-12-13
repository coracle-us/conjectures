import Leading.Corners
/-! Exact p-primary content for every positive rectangle. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Polynomial AlonTarsiOrders
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] {φ : ℤ[X] →+* R} {n i : ℕ}
variable {m u v r q k : ℕ}

lemma amplitude (hu : 0 < u) (hv : 0 < v) :
    ¬ (p:ℤ)^(padicValNat p (p*u*v)+1) ∣ ((scale p*(p*u*v):ℕ):ℤ) := by
  have hq := Nat.mul_pos (Nat.mul_pos hp.out.pos hu) hv
  have hs : ¬ p ∣ scale p := by
    unfold scale
    split_ifs with e
    · exact fun h => hp.out.ne_one (Nat.eq_one_of_dvd_one h)
    · rwa [Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three]
  have hn : scale p ≠ 0 := fun e => hs (by rw [e];exact dvd_zero _)
  rw [← Nat.cast_pow,Int.natCast_dvd_natCast,
    padicValNat_dvd_iff_le (Nat.mul_ne_zero hn hq.ne'),
    padicValNat.mul hn hq.ne',padicValNat.eq_zero_of_not_dvd hs]
  omega

lemma exact_coeff (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    ¬ (p:ℤ)^(padicValNat p (p*u*v)+1) ∣ (E p m u v).coeff (N p m u v - depth p) := by
  have e := first_coeff hu hv (pow_padicValNat_dvd (p:=p) (n:=p*u*v)) m (le_refl (depth p))
  rw [ite_eq_left rfl] at e
  intro h
  exact amplitude (p:=p) hu hv ((dvd_add_right h).mp e)

lemma complete_content (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    (p:ℤ[X])^padicValNat p (p*u*v) ∣ E p m u v := by
  have he := Connected.rectangle p m (pow_padicValNat_dvd (p:=p) (n:=u))
    (pow_padicValNat_dvd (p:=p) (n:=v))
  rw [Nat.add_comm (p*(u+v)) m,Nat.add_comm (p*u) m,Nat.add_comm (p*v) m,
    ← Nat.mul_assoc p u v] at he
  rw [padicValNat.mul (Nat.mul_pos hp.out.pos hu).ne' hv.ne',
    padicValNat.mul hp.out.ne_zero hu.ne',padicValNat.self hp.out.one_lt]
  rw [E,← mul_assoc]
  exact he

lemma escape (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    ¬ (p:ℤ[X])^(padicValNat p (p*u*v)+1) ∣ E p m u v := by
  intro h
  rw [← C_eq_natCast,← _root_.map_pow,C_dvd_iff_dvd_coeff] at h
  exact exact_coeff hu hv m (p:=p) (h _)

theorem content (hu : 0 < u) (hv : 0 < v) (m k : ℕ) :
    (p:ℤ[X])^k ∣ E p m u v ↔ k ≤ padicValNat p (p*u*v) := by
  constructor
  · intro h
    by_contra! hh
    exact escape hu hv m (p:=p) ((pow_dvd_pow _ hh).trans h)
  · exact fun h => (pow_dvd_pow _ h).trans (complete_content hu hv m)

end Leading
