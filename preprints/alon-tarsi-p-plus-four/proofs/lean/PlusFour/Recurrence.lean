import PlusFour.Seed

/-!
# Two integer recurrences

The scalar core is needed only at indices (i,k,k). These identities
reduce i+k. Both recurrences are over the integers with no divisions.
-/
noncomputable section
set_option autoImplicit false
namespace PlusFour
open MvPowerSeries

def G (i k : ℕ) : ℚ := raw i k k core

lemma den_raw (i j k : ℕ) (F : Jet) :
    raw i j k (den * F) =
      raw i j k F - 4*(i:ℚ)*raw (i-1) j k F +
      4*(i:ℚ)*↑(i-1)*raw (i-2) j k F +
      (j:ℚ)*k*raw i (j-1) (k-1) F := by
  rw [show den * F = F - 4*(T*F) + 4*(T*(T*F)) + S*(R*F) by unfold den lin; ring]
  simp only [map_add,map_sub,raw_num,raw_T,raw_R,raw_S,Nat.sub_sub]
  norm_num
  ring

lemma lin_raw (i j k : ℕ) (F : Jet) :
    raw i j k (lin * F) = raw i j k F - 2*(i:ℚ)*raw (i-1) j k F := by
  rw [show lin * F = F - 2*(T*F) by unfold lin; ring]
  simp only [map_sub,raw_num,raw_T]
  ring

lemma rec_start : G 0 0 = 1 := core_start

lemma rec_k (k : ℕ) :
    G 0 (k+1) = -((k:ℚ)+3)*(k+1)*G 0 k + 6*(k:ℚ)^2*(k+1)*G 0 (k-1) := by
  have h := congrArg (raw 0 k (k+1)) core_ds
  rw [show (6*den-9)*R*core = 6*(den*(R*core)) - 9*(R*core) by ring] at h
  simp only [map_sub,raw_num,den_raw,diffS,raw_R, Nat.cast_zero,zero_mul,mul_zero,
    Nat.succ_sub_one,sub_zero,add_zero,Nat.cast_add,Nat.cast_one] at h
  cases k with
  | zero =>
    unfold G
    norm_num at h ⊢
    linear_combination h
  | succ k =>
    unfold G
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one] at h ⊢
    linear_combination h

lemma rec_i (i k : ℕ) :
    G (i+1) k =
      (4*(i:ℚ)+12)*G i k + (24*(i:ℚ)-4*i*↑(i-1))*G (i-1) k -
      96*(i:ℚ)*↑(i-1)*G (i-2) k -
      (k:ℚ)^2*(G (i+1) (k-1) + 24*G i (k-1)) := by
  have h := congrArg (raw i k k) core_dt
  rw [show (-24*den+36*lin)*core = 36*(lin*core) - 24*(den*core) by ring] at h
  simp only [map_sub,raw_num,den_raw,lin_raw,diffT] at h
  unfold G
  cases i with
  | zero =>
    norm_num at h ⊢
    linear_combination h
  | succ i =>
    cases i with
    | zero =>
      norm_num at h ⊢
      linear_combination h
    | succ i =>
      rw [show i+1+1-2 = i by omega] at h ⊢
      simp only [Nat.succ_sub_one] at h ⊢
      linear_combination h

end PlusFour
