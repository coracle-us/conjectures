import Rotation.Review
/-!
# Carry arithmetic for any highest digit of a cyclic rotation
-/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open scoped Nat
class Stage (p : ℕ) where
  height : ℕ

def H (p : ℕ) [Stage p] := p^(Stage.height p)

instance (p : ℕ) [Fact p.Prime] [Stage p] : NeZero (H p) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]

abbrev Big (p : ℕ) [Stage p] := ZMod (H p*p)
def lo (p : ℕ) [Stage p] : Big p →+* ZMod (H p) := ZMod.castHom (dvd_mul_right _ p) (ZMod (H p))

def up (p : ℕ) [Stage p] : ZMod p →+ Big p :=
  ZMod.lift p ⟨{
    toFun := fun x => (H p:Big p)*x
    map_zero' := by simp
    map_add' := by intros; simp [mul_add]
  },by
    change (H p:Big p) * ((p:ℤ):Big p) = 0
    rw [Int.cast_natCast,← Nat.cast_mul,ZMod.natCast_self]⟩

lemma up_cast (p n : ℕ) [Stage p] : up p n = (H p:Big p)*n := by
  rw [show (n:ZMod p) = ((n:ℤ):ZMod p) by simp,up,ZMod.lift_coe]
  change (H p:Big p)*((n:ℤ):Big p) = _
  rw [Int.cast_natCast]

lemma up_inj (p : ℕ) [hp : Fact p.Prime] [Stage p] : Function.Injective (up p) := by
  intro x y e
  have he : up p (x-y) = 0 := by rw [map_sub,e,sub_self]
  apply sub_eq_zero.mp
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (k:ZMod p)=x-y := ⟨(x-y).val,ZMod.natCast_zmod_val _⟩
  rw [← hk,up_cast,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
    Nat.mul_dvd_mul_iff_left (NeZero.pos (H p))] at he
  rw [← hk,ZMod.natCast_eq_zero_iff]
  exact he

@[simp] lemma up_eq_zero (x : ZMod p) : up p x = 0 ↔ x = 0 := map_eq_zero_iff _ (up_inj p)

@[simp] lemma lo_up (x : ZMod p) : lo p (up p x) = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, (k:ZMod p)=x := ⟨x.val,ZMod.natCast_zmod_val _⟩
  rw [up_cast,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

lemma digits {z : Big p} (h : lo p z = 0) : ∃ c, z = up p c := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, (k:Big p)=z := ⟨z.val,ZMod.natCast_zmod_val _⟩
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at h
  obtain ⟨b,rfl⟩ := h
  exact ⟨b,by rw [up_cast,Nat.cast_mul]⟩

lemma p_up (z : ZMod p) : (p:Big p)*up p z = 0 := by
  rw [← nsmul_eq_mul,← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]

def count (s : Big p) := Nat.gcd (H p*p) s.val

omit hp in
lemma count_nat (k : ℕ) : count (k:Big p) = Nat.gcd (H p*p) k := by
  rw [count,ZMod.val_natCast,Nat.gcd_comm,← Nat.gcd_rec]

lemma gcd_low {k : ℕ} (hk : ¬ H p ∣ k) :
    Nat.gcd (H p*p) k = Nat.gcd (H p) k := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    obtain ⟨z,hz,he⟩ := (Nat.dvd_prime_pow hp.out).mp
      (show Nat.gcd (H p*p) k ∣ p^(st.height+1) from by
        rw [pow_succ];exact Nat.gcd_dvd_left _ _)
    rw [he]
    apply pow_dvd_pow
    by_contra! h
    apply hk
    apply dvd_trans _ (Nat.gcd_dvd_right (H p*p) k)
    rw [he]
    exact pow_dvd_pow _ h.le
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _) (Nat.gcd_dvd_right ..)

lemma count_add {s : Big p} (h : lo p s ≠ 0) (z : ZMod p) :
    count (s+up p z) = count s := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, (u:Big p)=s := ⟨s.val,ZMod.natCast_zmod_val _⟩
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, (k:ZMod p)=z := ⟨z.val,ZMod.natCast_zmod_val _⟩
  rw [Ne,map_natCast,ZMod.natCast_eq_zero_iff] at h
  rw [up_cast,← Nat.cast_mul,← Nat.cast_add,count_nat,count_nat,gcd_low h,
    gcd_low (show ¬ H p ∣ u+H p*k from fun hh => h (by simpa using Nat.dvd_sub hh (dvd_mul_right (H p) k))),Nat.gcd_comm,
    Nat.gcd_add_mul_left_left,Nat.gcd_comm]

lemma count_p {s : Big p} (h : lo p s ≠ 0) :
    count ((p:Big p)*s) = count s * p := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, (u:Big p)=s := ⟨s.val,ZMod.natCast_zmod_val _⟩
  rw [Ne,map_natCast,ZMod.natCast_eq_zero_iff] at h
  rw [← Nat.cast_mul,count_nat,count_nat,gcd_low h,mul_comm p u,Nat.gcd_mul_right]

lemma count_up (z : ZMod p) : count (up p z) = if z=0 then H p*p else H p := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, (k:ZMod p)=z := ⟨z.val,ZMod.natCast_zmod_val _⟩
  rw [up_cast,← Nat.cast_mul,count_nat,Nat.gcd_mul_left]
  simp only [ZMod.natCast_eq_zero_iff]
  split
  · rw [Nat.gcd_eq_left (by assumption)]
  · rw [(hp.out.coprime_iff_not_dvd.mpr (by assumption)).gcd_eq_one,mul_one]

end Summit
