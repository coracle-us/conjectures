import Cumulants.Moment
/-! Unit moments with small cumulants have smooth successive ratios. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
variable {R : Type} [CommRing R]

def Thru (p : R) (n : ℕ) (f : ℕ → R) : Prop := ∀ k ≤ n, ∀ b, p^k ∣ fd f k b

variable {p : R} {n : ℕ} {f g : ℕ → R}

lemma Thru.const (p x : R) (n : ℕ) : Thru p n (fun _ => x) := by
  intro k _ b
  simpa only [zero_add] using (Smooth.const (p:=p) x) k b

lemma Thru.mul (hf : Thru p n f) (hg : Thru p n g) :
    Thru p n (fun i => f i * g i) := by
  intro k hk b
  rw [fd_mul]
  apply cut_dvd
  intro i j he
  rw [← he,pow_add]
  exact mul_dvd_mul (hf i (by omega) _) (hg j (by omega) _)

lemma Thru.shift (hf : Thru p n f) (d : ℕ) : Thru p n (fun i => f (i+d)) := by
  intro k hk b; rw [fd_shift]; exact hf k hk _

lemma Thru.inverse (hf : Thru p n f) (hfg : ∀ b, g b * f b = 1) :
    Thru p n g := by
  intro k hk b
  induction k using Nat.strong_induction_on generalizing b with
  | h k ih =>
    have h : p^k ∣ fd (fun i => g i * f i) k b := by
      simp_rw [hfg]
      exact Thru.const _ _ n k hk b
    rw [fd_mul,cut,sum_range_succ,Nat.choose_self,Nat.cast_one,Nat.sub_self,
      one_mul,fd_zero] at h
    have hh : p^k ∣ fd g k b * f (b+k) := by
      apply (dvd_add_right _).mp h
      apply dvd_sum
      intro i hi
      have lt := mem_range.mp hi
      apply dvd_mul_of_dvd_right
      have H := mul_dvd_mul (ih i lt (by omega) b) (hf (k-i) (by omega) (b+i))
      rwa [← pow_add,Nat.add_sub_of_le lt.le] at H
    simpa only [mul_assoc,mul_comm (f _),hfg,mul_one] using dvd_mul_of_dvd_left hh (g (b+k))

lemma mix_diff (V : ℕ → ℕ → R) (k b : ℕ) :
    fd (fun i => cut i V) k b = cut b fun i j =>
      cut k fun r s => fd (V (i+r)) s j := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [fd_succ,ih,ih,cut_succ,← cut_add,← cut_sub]
    apply cut_congr
    intro i j _
    rw [cut_succ,← cut_add,← cut_sub,← cut_add]
    apply cut_congr
    intro r s _
    rw [fd_succ,show i+1+r=i+(r+1) by omega]
    ring

variable {z K U : ℕ → R} {F : ℕ → ℕ → R}

lemma ratio_mix (hz : Law z K) (hu : ∀ i, IsUnit (z i)) (hr : ∀ b, U b * z b = z (b+1))
    (hf : ∀ i b, F i b * z (b+i) = z b) :
    U = fun b => cut b fun i j => K i * F i j := by
  funext b
  apply (hu b).mul_left_inj.mp
  rw [hr,hz.2,cut_mul]
  apply cut_congr
  intro i j he
  rw [mul_assoc,← he,show i+j=j+i by omega,hf]

lemma ratio_inv (hu : ∀ i, IsUnit (z i)) (hr : ∀ b, U b * z b = z (b+1))
    (hf : ∀ i b, F i b * z (b+i) = z b) (b i : ℕ) :
    F i b * (∏ j ∈ range i, U (b+j)) = 1 := by
  have h (i : ℕ) : (∏ j ∈ range i, U (b+j)) * z b = z (b+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [prod_range_succ,mul_comm _ (U _),mul_assoc,ih,hr,add_assoc]
  apply (hu b).mul_left_inj.mp
  rw [mul_assoc,h,hf,one_mul]

lemma inv_thru (hu : ∀ i, IsUnit (z i)) (hr : ∀ b, U b * z b = z (b+1))
    (hf : ∀ i b, F i b * z (b+i) = z b) (h : Thru p n U) (i : ℕ) : Thru p n (F i) := by
  have hh : Thru p n (fun b => ∏ j ∈ range i, U (b+j)) := by
    induction i with
    | zero => simp only [range_zero,prod_empty];exact Thru.const _ _ _
    | succ i ih =>
      simp only [prod_range_succ]
      exact ih.mul (h.shift i)
  exact hh.inverse (fun b => ratio_inv hu hr hf b i)

theorem smooth_ratio (hz : Law z K) (hu : ∀ i, IsUnit (z i)) (hr : ∀ b, U b * z b = z (b+1))
    (hf : ∀ i b, F i b * z (b+i) = z b) (hk : ∀ j, p^j ∣ K j) : Smooth p 0 U := by
  have H (q : ℕ) : Thru p q U := by
    induction q with
    | zero =>
      intro k h b
      rw [show k=0 by omega,pow_zero]; exact one_dvd _
    | succ q ih =>
      intro k h b
      rw [ratio_mix hz hu hr hf,mix_diff]
      apply cut_dvd
      intro i j hij
      apply cut_dvd
      intro r s he
      have eq : fd (fun a => K (i+r) * F (i+r) a) s j = K (i+r) * fd (F (i+r)) s j := by
        clear he hij
        induction s generalizing j with
        | zero => rfl
        | succ s hs => rw [fd_succ,fd_succ,hs,hs,mul_sub]
      rw [eq]
      by_cases hi : i+r = 0
      · rw [hi]
        have hc : F 0 = fun _ => 1 := by
          funext t
          exact (hu t).mul_left_inj.mp (by simpa using hf 0 t)
        rw [hc]
        have hs : s=k := by omega
        rw [hs]
        exact dvd_mul_of_dvd_right (Thru.const _ _ k k le_rfl j) _
      have hx := inv_thru hu hr hf ih (i+r)
      have hd : p^(min q s) ∣ fd (F (i+r)) s j := by
        by_cases hs : s ≤ q
        · rw [min_eq_right hs];exact hx s hs j
        · have eh : s=q+1 := by omega
          rw [eh,min_eq_left (by omega),fd_succ]
          exact dvd_sub (hx q le_rfl _) (hx q le_rfl _)
      have hu' := mul_dvd_mul (hk (i+r)) hd
      rw [← pow_add] at hu'
      exact dvd_trans (pow_dvd_pow _ (by omega)) hu'
  intro k b
  rw [zero_add]
  exact H k k le_rfl b

end Cumulants
