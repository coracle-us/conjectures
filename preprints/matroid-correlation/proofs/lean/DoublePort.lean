import OnePort
import Ladder

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin


variable {κ : Type*} [Fintype κ]
def missing (u v : κ → ℝ) (φ : κ ≃ κ) : ℝ := ∑ c, u c*v (φ c)

lemma twice_missing (u v : κ → ℝ) (φ : κ ≃ κ) :
    2*missing u v φ ≤ (∑ c, u c^2)+(∑ c, v c^2) := by
  unfold missing
  rw [← Equiv.sum_comp φ (fun i => v i^2), ← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (u i-v (φ i))]

lemma joint (q : ℝ) (hq : 1 ≤ q) (u v : κ → ℝ) (φ : κ ≃ κ) {a b x t p : ℝ}
    (ha : 2*a ≤ 1-(∑ c, u c^2)+(1-1/q)*x^2)
    (hb : 2*b ≤ 1-(∑ c, v c^2)+(1-1/q)*x^2)
    (ht : 4*x^2 ≤ t) (hp : p=1-missing u v φ+t-a-b) :
    (3*q+1)*t ≤ 4*q*p := by
  have h0 : 0<q := by linarith
  have ha' := mul_le_mul_of_nonneg_left ha h0.le
  have hb' := mul_le_mul_of_nonneg_left hb h0.le
  have hc := mul_le_mul_of_nonneg_left (twice_missing u v φ) h0.le
  have hd := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hq)
  have hh : q*(1-1/q) = q-1 := by field_simp
  rw [hp]
  linear_combination 2*ha' + 2*hb' + 2*hc + hd + 4*x^2*hh

open Corr
variable {α β K V W : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    [Field K] [Fintype K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem two_ports (d : Pair α) (d' : Pair β) {v : α → V →ₗ[K] K}
    {v' : β → W →ₗ[K] K} {w : Finset α → V} {w' : Finset β → W}
    (h : Represents d.M v) (hn : Normal d v w) (h' : Represents d'.M v') (hn' : Normal d' v' w')
    (hi : d.I.Nonempty) (hs : d.S.Nonempty) (hi' : d'.I.Nonempty) (hs' : d'.S.Nonempty)
    (he : rate d = rate d') (φ : K ≃ K) {t p : ℝ} (ht : 4*rate d^2 ≤ t)
    (hp : p=1-missing (colorLaw d v w) (colorLaw d' v' w') φ + t - gain d - gain d') :
    (3*(Fintype.card K:ℝ)+1)*t ≤ 4*Fintype.card K*p := by
  exact joint _ (by exact_mod_cast Fintype.card_pos) _ _ φ (one_port h hn hi hs)
    (by rw [he]; exact one_port h' hn' hi' hs') ht hp

end Twin

