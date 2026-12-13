import Tilt.Eigen
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p : ℕ}


open Kneser

lemma converge_two (ha : 2 ≤ a) (hc : converges p a t) : converges p 2 t := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a=1
    · subst a; exact hc
    apply ih (by omega)
    intro d
    obtain ⟨m,hm⟩ := hc d
    exact ⟨m,down hm⟩

lemma large_abs {n : ℤ} (hp : p.Prime) (hn : 1 < n.natAbs)
    (h : ∀ d : ℕ, ∃ m : ℕ, (p:ℤ)^d ∣ n^m*(n-1)) : p ∣ n.natAbs := by
  by_contra bad
  let d := (n-1).natAbs
  obtain ⟨m,hm⟩ := h d
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast] at hm
  have hd := ((hp.coprime_iff_not_dvd.mpr bad).pow d m).dvd_of_dvd_mul_left hm
  have hpos : 0 < d := by
    apply Int.natAbs_pos.mpr
    intro he
    rw [sub_eq_zero.mp he] at hn
    exact (lt_irrefl _ hn)
  exact (Nat.lt_pow_self hp.one_lt).not_ge (Nat.le_of_dvd hpos hd)

lemma necessary (hp : p.Prime) (hc : converges p 2 t)
    (r : ℕ) (hr : 1 ≤ r) (ht : r ≤ t) : p ∣ (t+r).choose r := by
  have he : (eigen t r).natAbs = (t+r).choose r := by
    simp [eigen,Int.natAbs_mul,Int.natAbs_pow]
  rw [←he]
  apply large_abs hp
  · rw [he]
    have le := Nat.choose_le_choose r (show r+1 ≤ t+r by omega)
    rw [Nat.choose_succ_self_right] at le
    omega
  · intro d
    obtain ⟨m,hm⟩ := hc d
    exact ⟨m,consequence hm ht⟩

lemma vandermonde {r : ℕ} (h : ∀ j, 1 ≤ j → j ≤ t → p ∣ (t+j).choose j)
    (hr : 1 ≤ r) (ht : r ≤ t) : p ∣ (t+1).choose r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have h₀ := h r hr ht
    rw [show t+r=t+1+(r-1) by omega,Nat.add_choose_eq] at h₀
    have hx : (r,0) ∈ antidiagonal r := by simp
    rw [←add_sum_erase _ _ hx] at h₀
    simp only [Nat.choose_zero_right,mul_one] at h₀
    refine (Nat.dvd_add_left ?_).mp h₀
    apply dvd_sum
    rintro ⟨i,j⟩ hq
    obtain ⟨ne,hm⟩ := mem_erase.mp hq
    rw [mem_antidiagonal] at hm
    change i+j=r at hm
    by_cases he : i=0
    · have hj := Nat.choose_eq_zero_of_lt (show r-1 < j by omega)
      simp [hj]
    have hi : i<r := by
      by_contra! hle
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact dvd_mul_of_dvd_left (ih i hi (by omega) (by omega)) _

theorem recover_power (hp : p.Prime) (ha : 2 ≤ a) (hc : converges p a t) :
    ∃ s : ℕ, t+1=p^s := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨_,Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (Nat.succ_pos t) ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  exact Nat.modEq_zero_iff_dvd.mpr (vandermonde
    (necessary hp (converge_two ha hc)) lo (by omega))

lemma rate_limit (h : rate p a t) : converges p a t := by
  intro d
  refine ⟨a+d,?_⟩
  intro I _ _ F x hx
  exact dvd_trans (pow_dvd_pow _ (by omega)) (h _ I F x hx)

theorem rate_exact : rateQuestion := by
  intro p a t hp ha _
  exact ⟨fun ⟨_,h⟩ => rate_of_power (by omega) hp h,fun h =>
    recover_power hp ha (rate_limit h)⟩

theorem limit_exact : limitQuestion := by
  intro p a t hp ha ht
  exact ⟨fun h => rate_limit ((rate_exact p a t hp ha ht).mp h), recover_power hp ha⟩
end Tilt
