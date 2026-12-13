import PhaseOne.Energy

/-! # Bounds for both weighted difference operators -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

def Subquad (E : (ℕ → ℂ) → ℝ) : Prop :=
  ∀ (a b : ℕ → ℂ) {s t : ℝ}, 0 < s → 0 < t →
    s*t*E (a+b) ≤ (s+t)*(t*E a+s*E b)

lemma Subquad.add {E F : (ℕ → ℂ) → ℝ} (hE : Subquad E) (hF : Subquad F) :
    Subquad (fun p ↦ E p + F p) := by
  intro a b s t hs ht
  dsimp
  linarith [hE a b hs ht,hF a b hs ht]

lemma Subquad.sum (f : ℕ → (ℕ → ℂ) → ℝ) (hf : ∀ j < n, Subquad (f j)) :
    Subquad (fun p ↦ ∑ j ∈ range n, f j p) := by
  intro a b s t hs ht
  dsimp
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j hj ↦ hf j (mem_range.mp hj) a b hs ht

lemma Subquad.term {w : ℝ} (hw : 0 ≤ w) (f : (ℕ → ℂ) → ℂ)
    (hf : ∀ a b, f (a+b) = f a + f b) :
    Subquad (fun p ↦ w * ‖f p‖^2) := by
  intro a b s t hs ht
  dsimp
  rw [hf]
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f a) (f b)) 2
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ s*t from by positivity)
  have ht' := sq_nonneg (t*‖f a‖-s*‖f b‖)
  have : s*t*‖f a+f b‖^2 ≤ (s+t)*(t*‖f a‖^2+s*‖f b‖^2) := by linarith
  linarith [mul_le_mul_of_nonneg_left this hw]

lemma right_subquad (n : ℕ) : Subquad (rightE n) := by
  unfold rightE
  apply Subquad.add
  · exact Subquad.term (Nat.cast_nonneg n) (fun p ↦ p (n-1)) (fun _ _ ↦ rfl)
  · apply Subquad.sum
    intro j _
    exact Subquad.term (Nat.cast_nonneg j) (fun p ↦ p j - p (j-1))
      (fun a b ↦ by simp; ring)

lemma left_subquad (n : ℕ) : Subquad (leftE n) := by
  unfold leftE
  apply Subquad.add
  · exact Subquad.term (Nat.cast_nonneg n) (fun p ↦ p 0) (fun _ _ ↦ rfl)
  · apply Subquad.sum
    intro j hj
    have hw : 0 ≤ (n:ℝ)-1-j := by
      have : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      linarith
    exact Subquad.term hw (fun p ↦ diff p j) (fun a b ↦ by simp [diff]; ring)

theorem trace_bound (n : ℕ) (E : (ℕ → ℂ) → ℝ) (hE : Subquad E)
    (hz : E 0 = 0)
    (htop : ∀ {m : ℕ} {p : ℕ → ℂ}, Low (m+1) p →
      (∀ q, Low m q → ⟪takeV n p,takeV n q⟫_ℂ = 0) →
        E p = (2*(m:ℝ)+1)*mass n p)
    (hp : Low m p) : E p ≤ (m:ℝ)^2 * mass n p := by
  induction m generalizing p with
  | zero =>
    have h : p = 0 := funext hp
    rw [h,hz]; simp
  | succ m ih =>
    obtain ⟨a,b,ha,hb,he,ho,hm⟩ := hp.split n
    rw [hm,he]
    have ht := htop hb ho
    rcases m with _|m
    · have h : a = 0 := funext ha
      rw [h,zero_add,ht]; simp [mass]
    · set s : ℝ := ((m+1:ℕ):ℝ)^2
      set t : ℝ := 2*((m+1:ℕ):ℝ)+1
      have hs : 0 < s := by unfold s; positivity
      have htp : 0 < t := by unfold t; positivity
      have hadd : ((m+1+1:ℕ):ℝ)^2 = s+t := by unfold s t; push_cast; ring
      rw [hadd]
      apply le_of_mul_le_mul_left _ (mul_pos hs htp)
      refine (hE a b hs htp).trans ?_
      have ha' : E a ≤ s * mass n a := ih ha
      rw [ht]
      change (s+t)*(t*E a+s*(t*mass n b)) ≤ _
      calc
        _ ≤ (s+t)*(t*(s * mass n a)+s*(t*mass n b)) := by gcongr
        _ = _ := by ring

lemma right_bound (hp : Low m p) (n : ℕ) : rightE n p ≤ (m:ℝ)^2 * mass n p :=
  trace_bound n (rightE n) (right_subquad n) (by simp [rightE]) right_top hp

lemma left_bound (hp : Low m p) (n : ℕ) : leftE n p ≤ (m:ℝ)^2 * mass n p :=
  trace_bound n (leftE n) (left_subquad n) (by simp [leftE,diff]) left_top hp

lemma diff_bound (hp : Low m p) (n : ℕ) :
    ((n:ℝ)+1)*(‖p 0‖^2+‖p n‖^2+mass n (diff p)) ≤
      2*(m:ℝ)^2*mass (n+1) p := by
  rw [← joint_identity]
  linarith [left_bound hp (n+1),right_bound hp (n+1)]

end PhaseOne
