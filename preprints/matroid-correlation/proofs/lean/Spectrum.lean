import Palette
/-!
The field-independent part of the palette estimate.
-/
open Finset
noncomputable section
namespace Corr

def factor (q : ℝ) : ℝ := 1-(1-1/q)*(3-2*Real.sqrt 2)

lemma factor_pos (q : ℝ) (hq : 1 ≤ q) : 0 < factor q := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h' := Real.sqrt_nonneg 2
  have hh : 0 < q := by linarith
  have h₁ : 0 ≤ 3-2*Real.sqrt 2 := by nlinarith
  have h₂ : 0 < 1-(3-2*Real.sqrt 2) := by nlinarith
  unfold factor
  linarith only [h₂,mul_nonneg (show 0 ≤ 1/q by positivity) h₁]

lemma euclidean {r u g : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hg : 0 ≤ g) (h : g^2 = r^2+u^2) :
    (r+u-g)^2 ≤ 2*(3-2*Real.sqrt 2)*r*u := by
  have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  have h₁ : g ≤ r+u := by
    apply (sq_le_sq₀ hg (by positivity)).mp
    nlinarith [mul_nonneg hr hu]
  have hx : r+u ≤ Real.sqrt 2*g := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,h₂,h]
    nlinarith [sq_nonneg (r-u)]
  have hy : r+u-g ≤ (3-2*Real.sqrt 2)*(r+u+g) := by
    have ht : 0 ≤ 2*Real.sqrt 2-2 := by nlinarith
    linarith only [mul_nonneg ht (sub_nonneg.mpr hx),congrArg (fun w => w*g) h₂]
  linarith only [mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h₁),
    congrArg (fun w => (3-2*Real.sqrt 2)*w) h]

lemma spectrum_scalar {r u g z q : ℝ} (hr : 0 < r) (hu : 0 < u) (hg : 0 ≤ g)
    (h : g^2 = r^2+u^2) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (he : ∀ a c : ℝ, a-c=g-u →
      (2*r*g-r^2-a^2-(q-1)*c^2+2*r*c)*z ≤ 2*r^2*u^2) :
    (factor q)^2*z^2 ≤ r^2*u^2 := by
  have hq₀ : 0 < q := by linarith
  let δ := r+u-g
  let c := δ/q
  let a := g-u+c
  have hh : 2*r*g-r^2-a^2-(q-1)*c^2+2*r*c = 2*r*u-(1-1/q)*δ^2 := by
    unfold a c δ
    field_simp
    ring
  have h' := he a c (by unfold a; ring)
  rw [hh] at h'
  have hk : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_one hq₀).mpr hq)
  have hf : 2*r*u*factor q ≤ 2*r*u-(1-1/q)*δ^2 := by
    unfold factor δ
    linarith only [mul_le_mul_of_nonneg_left (euclidean hr.le hu.le hg h) hk]
  have hb : factor q*z ≤ r*u := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2*r*u by positivity)).mp
    linarith only [h',mul_le_mul_of_nonneg_right hf hz]
  rw [← mul_pow,← mul_pow]
  exact (sq_le_sq₀ (mul_nonneg (factor_pos q hq).le hz) (by positivity)).mpr hb

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]
variable {L I S Q P : Finset ι} {C D : ι → Finset ι} {s t : ℝ}
variable {tag : ι → κ} {zero : κ}

lemma palette_all (f : ι → ι → ℝ) (hf : ∀ i ∈ I, ∑ x ∈ C i, f i x = s)
    (hc : ∀ i ∈ I, Colored (C i) L S D)
    (hp : ∀ i ∈ I, Palette (C i) L S D tag zero) (r a c : ℝ) :
    r^2*(∑ i ∈ I, ∑ j ∈ S, off (C i ∩ D j) (f i)) +
      2*r*(a-c)*(∑ x ∈ L, s*loadAt I C f x) ≤
      (r^2+a^2+(Fintype.card κ-(1:ℝ))*c^2-2*r*c)*((I.card:ℝ)*s^2) := by
  have h := sum_le_sum (s := I) fun i hi =>
    palette_cost (hc i hi) (hp i hi) (f i) (hf i hi) r a c
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  rw [← mul_sum,loadAt_subsum]
  linarith only [h]

lemma palette_energy (T : Chart I S Q P C D) (F : Flows I S C D s t) (hst : s*t=1)
    (hC : ∀ i ∈ I, C i ⊆ Q) (hL : ∀ i ∈ I, Colored (C i) (Q \ P) S D)
    (hR : ∀ j ∈ S, Colored (D j) (Q \ P) I C)
    (hc : ∀ i ∈ I, Palette (C i) (Q \ P) S D tag zero)
    (hd : ∀ j ∈ S, Palette (D j) (Q \ P) I C tag zero)
    {z : ℝ} (hs : I.card*s^2=z) (ht : S.card*t^2=z) (r a c : ℝ) :
    r^2*(∑ x ∈ Q, (s*loadAt I C F.a x)^2) +
      2*r*(a-c)*(∑ x ∈ Q \ P, s*loadAt I C F.a x) ≤
      (r^2+a^2+(Fintype.card κ-(1:ℝ))*c^2-2*r*c)*z + r^2*(P \ Q).card := by
  rw [gather hC F hst]
  have he := sum_le_sum (s := I) fun i hi =>
      sum_le_sum (s := S) fun j hj => cell_bound T F i hi j hj
  simp only [sum_add_distrib, ← mul_sum] at he
  have hl := palette_all F.a F.massA hL hc r a c
  have hr := palette_all F.b F.massB hR hd r a c
  rw [sum_comm (s := S) (t := I),ht] at hr
  simp_rw [← F.balance] at hr
  rw [hs] at hl
  have et : (∑ i ∈ I, ∑ j ∈ S, ∑ v ∈ P \ Q, tileCost T F v i j) ≤ ((P \ Q).card:ℝ) := by
    have ha := sum_le_sum (s := P \ Q) fun v hv => tile_total T F hst v hv
    rw [sum_comm, sum_const, nsmul_eq_mul, mul_one] at ha
    apply le_trans _ ha
    exact le_of_eq (sum_congr rfl fun i _ => sum_comm)
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r),hl,hr,
    mul_le_mul_of_nonneg_left et (sq_nonneg r)]

lemma palette_finish (W : ι → ℝ) {z q : ℝ} (hz : 0 ≤ z) (hq : 1 ≤ q)
    (hQ : Q.Nonempty) (hP : P.Nonempty) (hW : ∑ x ∈ Q, W x = z)
    (h : ∀ r a c : ℝ, r^2*(∑ x ∈ Q, (W x)^2) +
      2*r*(a-c)*(∑ x ∈ Q \ P, W x) ≤
      (r^2+a^2+(q-1)*c^2-2*r*c)*z + r^2*(P \ Q).card) :
    (factor q)^2*z^2 ≤ (Q.card:ℝ)*P.card := by
  let r := Real.sqrt (Q.card:ℝ)
  let u := Real.sqrt (P.card:ℝ)
  let g := Real.sqrt (r^2+u^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hQ.card_pos)
  have hu : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hP.card_pos)
  have hr₂ : r^2 = Q.card := Real.sq_sqrt (by positivity)
  have hu₂ : u^2 = P.card := Real.sq_sqrt (by positivity)
  have hg : g^2 = r^2+u^2 := Real.sq_sqrt (by positivity)
  rw [← hr₂,← hu₂]
  apply spectrum_scalar hr hu (Real.sqrt_nonneg _) hg hz hq
  intro a c ha
  have he := h r a c
  rw [ha] at he
  have h₁ := lineSq (Q \ P) W r u
  have h₂ := lineSq (Q \ (Q \ P)) W r g
  have hsub : Q \ P ⊆ Q := sdiff_subset
  rw [sum_sdiff_eq_sub hsub,hW,sum_sdiff_eq_sub hsub,
    card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),hg,← hr₂] at h₂
  have hcard : ((P \ Q).card:ℝ) = u^2-r^2+(Q \ P).card := by
    have ha' := card_sdiff_add_card_inter P Q
    have hb' := card_sdiff_add_card_inter Q P
    rw [inter_comm Q P] at hb'
    have h' : (P \ Q).card + Q.card = P.card + (Q \ P).card := by omega
    have h'' := congrArg Nat.cast (α := ℕ) (β := ℝ) h'
    push_cast at h''
    rw [hr₂,hu₂]
    linarith only [h'']
  rw [hcard] at he
  linarith only [he,h₁,h₂]

end Corr
