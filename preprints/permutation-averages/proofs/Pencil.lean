import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/- Supporting algebra and real inequalities for Permutation averages of balanced real stable forms.
   The matrix representation and global stability claims remain on paper. -/

namespace BalancedPencil

/-- Page 3. Put v = conjugate w, u real for the Hermitian pencil.
    This polynomial identity holds with u, w, v independent. -/
theorem weightedDet {R : Type*} [CommRing R] (a b c u w v : R) :
    Matrix.det !![a, b*u, c*v; c*u, a, b*u; b*w, c*u, a] =
      a^3 - (2*u^2 + w*v)*a*b*c + u^2*w*b^3 + u^2*v*c^3 := by
  rw [Matrix.det_fin_three]
  change a * a * a - a * (b*u) * (c*u) - (b*u)*(c*u)*a +
    (b*u)*(b*u)*(b*w) + (c*v)*(c*u)*(c*u) - (c*v)*a*(b*w) = _
  ring

/-- Page 4. The real cubic factor in abc after inverse Fourier transformation. -/
theorem threeFactors {R : Type*} [CommRing R] (x y z w : R) (hw : w^2+w+1=0) :
    (x+y+z)*(x+w*y+w^2*z)*(x+w^2*y+w*z) =
      x^3+y^3+z^3-3*x*y*z := by
  have h2 : w^2 = -1-w := by linear_combination hw
  rw [h2]
  linear_combination (x+y+z)*(y-z)^2*(-1)*hw

/-- Page 3. Full modulus range. Squared weights (u²,u²,t²) sum to 3s.
    We also record that strict slack in the disk yields unequal weights. -/
theorem chooseWeights (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : r^2 ≤ s^3) :
    ∃ u t : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ 2*u^2+t^2 = 3*s ∧ u^2*t = r ∧
      (r^2 < s^3 → t^2 < u^2) := by
  let f : ℝ → ℝ := fun x => x*(3*s-x^2)/2
  have hh₀ := Real.sqrt_nonneg s
  have hh₂ := Real.sq_sqrt hs
  have upper : r ≤ Real.sqrt s * s := by
    apply (sq_le_sq₀ hr (mul_nonneg hh₀ hs)).mp
    rw [mul_pow, hh₂]
    nlinarith
  have hv : r ∈ Set.Icc (f 0) (f (Real.sqrt s)) := by
    unfold f
    rw [Set.mem_Icc, hh₂]
    constructor <;> linarith
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hh₀ hc.continuousOn hv
  have hts : t^2 ≤ s := by
    have h := (sq_le_sq₀ ht.1 hh₀).mpr ht.2
    rwa [hh₂] at h
  let u := Real.sqrt ((3*s - t^2)/2)
  have hu : u^2 = (3*s - t^2)/2 := Real.sq_sqrt (by linarith)
  refine ⟨u, t, ht.1, Real.sqrt_nonneg _, by linarith, ?_, ?_⟩
  · unfold f at he
    rw [hu]
    linarith
  · intro strict
    have hlt : t^2 < s := by
      apply lt_of_le_of_ne hts
      intro heq
      unfold f at he
      rw [heq] at he
      have hr' : r = t*s := by linarith
      rw [hr', mul_pow, heq] at strict
      nlinarith
    linarith

/-- Page 3. No positive root of det(λI + 3B) is possible. -/
theorem noPositiveRoot (s z x : ℝ) (hs : s ≤ 1) (hz : 0 ≤ 1-3*s+2*z) (hx : 0 < x) :
    0 < x^3+3*x^2+(3-3*s)*x+(1-3*s+2*z) := by
  have h₁ : 0 ≤ 3-3*s := by linarith
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg h₁ hx.le)) hz

/-- Page 4. Exact projection to the real coefficient at s = r².
    The two linear inequalities on z arise from the disk and half-plane. -/
theorem exactInterval (r D : ℝ) (hr : 0 ≤ r) :
    (∃ z : ℝ, z^2 ≤ (r^2)^3 ∧ 0 ≤ 1-3*r^2+2*z ∧ D=(2+3*r^2+4*z)/9) ↔
      max (r^2) ((2+3*r^2-4*r^3)/9) ≤ D ∧ D ≤ (2+3*r^2+4*r^3)/9 := by
  have hp : 0 ≤ r^3 := by positivity
  have hh (z : ℝ) : z^2 ≤ (r^2)^3 ↔ -r^3 ≤ z ∧ z ≤ r^3 := by
    rw [show (r^2)^3=(r^3)^2 by ring]
    constructor
    · intro h
      constructor
      · by_contra! h'
        have h'' := (sq_lt_sq₀ hp (show 0 ≤ -z by linarith)).mpr
          (show r^3 < -z by linarith)
        nlinarith
      · by_contra! h'
        exact (not_lt_of_ge h) ((sq_lt_sq₀ hp (by linarith : 0 ≤ z)).mpr h')
    · rintro ⟨l, h⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r^3+z by linarith)]
  rw [max_le_iff]
  constructor
  · rintro ⟨z, ht, hz, hD⟩
    obtain ⟨hl,hu⟩ := (hh z).mp ht
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨hl,hc⟩,hu⟩
    refine ⟨(9*D-2-3*r^2)/4, ?_, by linarith, by ring⟩
    rw [hh]
    constructor <;> linarith

/-- Page 5. The outer extremum. Here t denotes the signed w on page 5. -/
theorem outerBranch (s t : ℝ) (h : 3*s=1+t+t^2) (lo : -(1:ℝ)/2 < t) (hi : t < 1) :
    2*((1+t)/2)+t^2=3*s ∧ (1+t)/2*t=(3*s-1)/2 ∧ t^2<(1+t)/2 ∧
      (2+3*s+4*((1+t)/2*t))/9=s := by
  have g := mul_pos (by linarith : 0 < 1+2*t) (by linarith : 0 < 1-t)
  exact ⟨by linarith, by linarith, by nlinarith, by linarith⟩

/-- Page 2. The discriminant factor for a proper moved orbit. -/
theorem movedOrbit (p : ℝ) (hp : 0 < p) (h : p < 1) : p^3-p^2 < 0 := by
  nlinarith [mul_pos (pow_pos hp 2) (show 0 < 1-p by linarith)]

/-- Page 2. The discriminant factor in the transitive case. -/
theorem transitive (m : ℝ) (hm : 4 ≤ m) :
    (m-1)^3-((m-1)*(m-2))^2 < 0 := by
  have h : 0 < (m-2)^2-(m-1) := by nlinarith [sq_nonneg (m-4)]
  nlinarith [mul_pos (pow_pos (by linarith : 0 < m-1) 2) h]

/-- Page 5. The determinant deficit controls the spectral spread for a normalized triple. -/
theorem spread (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c=3) : (a-c)^2 ≤ 9*(1-a*b*c) := by
  have hi : 9*(1-a*b*c)-(a-c)^2 = b*(6-b)+(4-9*b)*(a*c) := by
    linear_combination -(a+c+3-b)*hs
  have hb3 : b ≤ 3 := by linarith
  apply sub_nonneg.mp
  rw [hi]
  by_cases h : 0 ≤ 4-9*b
  · exact add_nonneg (mul_nonneg hb (by linarith)) (mul_nonneg h (mul_nonneg ha hc))
  · have hp : a*c ≤ (3-b)^2/4 := by
      rw [show 3-b=a+c by linarith]
      nlinarith [sq_nonneg (a-c)]
    have hq := mul_le_mul_of_nonpos_left hp (by linarith : 4-9*b ≤ 0)
    have hr : 0 ≤ (1-b)^2*(4-b) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith

/-- Page 5. Numerical inference with δ the normalized spread, q the squared
    commutator norm of the first two slots and p the normalized product. -/
theorem commBound (s δ q p D : ℝ) (hs : 0 ≤ s)
    (hδ : δ^2 ≤ 9*(1-p)) (hq : 27*q ≤ 2*s^2*δ^2)
    (hD : (9*D-2-3*s)^2 ≤ 16*s^3*p) :
    (9*D-2-3*s)^2 + 24*s*q ≤ 16*s^3 := by
  linarith [mul_le_mul_of_nonneg_left hδ (pow_nonneg hs 3),
    mul_le_mul_of_nonneg_left hq hs]

end BalancedPencil

#print axioms BalancedPencil.weightedDet
#print axioms BalancedPencil.threeFactors
#print axioms BalancedPencil.chooseWeights
#print axioms BalancedPencil.noPositiveRoot
#print axioms BalancedPencil.exactInterval
#print axioms BalancedPencil.outerBranch
#print axioms BalancedPencil.movedOrbit
#print axioms BalancedPencil.transitive
#print axioms BalancedPencil.spread
#print axioms BalancedPencil.commBound
