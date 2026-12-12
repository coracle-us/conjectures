import Covariance

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Corr
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]
  {X L I S Q P : Finset ι} {C D : ι → Finset ι} {s t : ℝ}

open scoped Classical

def hist (Q : Finset ι) (g : ι → κ) (c : κ) : ℝ := ((Q.filter (fun x => g x=c)).card:ℝ)/Q.card

lemma test_hist {g : ι → κ} (hQ : 0 < (Q.card:ℝ)) (p : κ → ℝ)
    (e : ∀ c, p c=hist Q g c) (F : κ → ℝ) :
    ∑ x ∈ Q, F (g x) = Q.card * ∑ c, p c*F c := by
  rw [← sum_fiberwise Q g, mul_sum]
  refine sum_congr rfl (fun c _ => ?_)
  rw [sum_congr rfl (show ∀ x ∈ Q.filter (fun x => g x=c), F (g x) = F c from
    fun x hx => by rw [(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul,e,hist]
  field_simp

lemma hist_mass {g : ι → κ} (hQ : 0 < (Q.card:ℝ)) (p : κ → ℝ) (e : ∀ c, p c=hist Q g c) :
    ∑ c, p c=1 := by
  have he := test_hist hQ _ e (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  exact mul_left_cancel₀ hQ.ne' (show (Q.card:ℝ)*(∑ c, p c)=Q.card*1 by simpa using he.symm)

lemma jensen {g : ι → κ} (hQ : 0 < (Q.card:ℝ)) {p : κ → ℝ} (e : ∀ c, p c=hist Q g c)
    (w : ι → ℝ) (hw : ∑ x ∈ Q, w x = Q.card*t)
    (he : (∑ x ∈ Q, (w x)^2) + 2*(∑ x ∈ Q, w x*p (g x)) ≤
      Q.card*t*(1+∑ c, p c^2)+Q.card*s) :
    t^2 - s ≤ t*(1-∑ c, p c^2) + (∑ c, p c^3) - (∑ c, p c^2)^2 := by
  let m := ∑ c, p c^2
  have h1 : ∑ x ∈ Q, p (g x) = Q.card*m := by
    rw [test_hist hQ _ e p]
    simp only [m,sq]
  have h2 : ∑ x ∈ Q, p (g x)^2 = Q.card*∑ c, p c^3 := by
    rw [test_hist hQ _ e (fun i => p i^2)]
    simp [pow_succ']
  have h3 : 0 ≤ ∑ x ∈ Q, (w x ^2 + 2*(w x * p (g x)) + p (g x)^2 -
      2*(m+t)*(w x + p (g x)) + (m+t)^2) := by
    apply sum_nonneg
    exact fun x _ => by nlinarith only [sq_nonneg (w x+p (g x)-(m+t))]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hw,h1,h2,sum_const,nsmul_eq_mul] at h3
  apply (mul_le_mul_iff_right₀ hQ).mp
  unfold m at h3
  linarith only [he,h3]
open Corr Corr.Pair
variable {α K V : Type*} [DecidableEq α] [Fintype α] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d : Pair α} {v : α → V →ₗ[K] K} {i j X Y : Finset α}

def labelsOf (d : Pair α) (v : α → V →ₗ[K] K) (w : Finset α → V) (A : Finset α) := v d.e (w A)
def colorLaw (d : Pair α) (v : α → V →ₗ[K] K) (w : Finset α → V) := hist d.Q (labelsOf d v w)
def rate (d : Pair α) : ℝ := Real.sqrt ((d.I.card:ℝ)*d.S.card)/d.Q.card
def gain (d : Pair α) : ℝ := rate d ^2 - ((d.P \ d.Q).card:ℝ)/d.Q.card

theorem one_port [Fintype K] (h : Represents d.M v) (hn : Normal d v w)
    (hi : d.I.Nonempty) (hs : d.S.Nonempty) :
    2 * gain d ≤ 1 - (∑ c, colorLaw d v w c^2) + (1-1/(Fintype.card K:ℝ))*rate d^2 := by
  have hq := d.nonemptyQ hi hs
  have hc : 0 < (d.Q.card:ℝ) := by exact_mod_cast hq.card_pos
  have hC : ∀ i ∈ d.I, d.C i ⊆ d.Q := fun _ _ => filter_subset _ _
  have hD : ∀ j ∈ d.S, d.D j ⊆ d.Q := fun _ _ => filter_subset _ _
  obtain ⟨s,t,hst,h₁,h₂,⟨F⟩⟩ := transfers hi hs (Cne hs) (Dne hi) (compatible hi hs hq)
  have htest := linear_energy (g := labelsOf d v w) (chart hq) F hst hC hD d.lower_colors d.upper_colors
    (fun _ hᵢ _ hx _ hy => lower_iff h hn hᵢ hx hy) (fun _ hⱼ _ hx _ hy => upper_join h hn hⱼ hx hy)
    (colorLaw d v w) h₁ h₂
  have ht : (d.Q.card:ℝ)*rate d = Real.sqrt ((d.I.card:ℝ)*d.S.card) := by
    rw [rate]; field_simp
  have hv : (d.Q.card:ℝ)*(((d.P \ d.Q).card:ℝ)/d.Q.card) = (d.P \ d.Q).card := by field_simp
  have hw : (∑ x ∈ d.Q, s*loadAt d.I d.C F.a x) = d.Q.card*rate d := by
    rw [ht,← mul_sum,loadAt_sum hC,sum_congr rfl F.massA,sum_const,nsmul_eq_mul]
    linarith only [h₁]
  have eq : ∀ c, colorLaw d v w c = hist d.Q (labelsOf d v w) c := fun _ => rfl
  have h₃ := jensen (s := ((d.P \ d.Q).card:ℝ)/d.Q.card) hc eq _ hw
    (by rw [ht,hv]; exact htest)
  have h₄ := newton _ (hist_mass hc _ eq)
    (show 0 < (Fintype.card K:ℝ) by exact_mod_cast Fintype.card_pos) (rate d)
  unfold gain
  dsimp only at h₄
  linarith only [h₃,h₄]

end Twin
