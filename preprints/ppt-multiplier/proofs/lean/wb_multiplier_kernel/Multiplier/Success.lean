import Multiplier.Protocol

/-! Optimal success, simultaneously for one-way protocols, finite separable
operations and every linear operation preserving all Schmidt cones. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix
open scoped ComplexOrder

variable {A B C D : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def coneWeights (X : Op A B) (Y : Op C D) : Set ℝ :=
  {q | 0 ≤ q ∧ ∃ E, Gain 1 E ∧ TraceBound E ∧ E X = q • Y}

def separableWeights (X : Op A B) (Y : Op C D) : Set ℝ :=
  {q | 0 ≤ q ∧ ∃ E, Separable E ∧ E X = q • Y}

def localWeights [DecidableEq A] [DecidableEq D] (X : Op A B) (Y : Op C D) : Set ℝ :=
  {q | 0 ≤ q ∧ OneWay X (q • Y)}

theorem local_subset [DecidableEq A] [DecidableEq D] (X : Op A B) (Y : Op C D) :
    localWeights X Y ⊆ separableWeights X Y :=
  fun _ h => ⟨h.1,h.2.separable⟩

theorem separable_subset (X : Op A B) (Y : Op C D) :
    separableWeights X Y ⊆ coneWeights X Y := by
  rintro q ⟨hq,E,he,hh⟩
  exact ⟨hq,E,he.gain,he.1,hh⟩

variable {a s l : ℕ} {p q : ℝ}

theorem tau_mix (a s : ℕ) (p : ℝ) :
    tau a s p = mix p (par (P a) (P (a*s))) (tau a s 0) := by
  rw [tau,tau,Schmidt.line_zero,mix,P_schmidt,P_schmidt]
  rfl

theorem tau_upper (h : Admissible a s p) (hl : 0 < l) (n : ℕ)
    (hq : q ∈ coneWeights (copies (P l) (tau a s p) n) (P (l*s^n))) : q ≤ p^n := by
  obtain ⟨_,E,hg,ht,he⟩ := hq
  have hm := (tau_costs h).2.1.1
  rw [tau_mix] at hm he
  exact success_upper h.pos h.le_one h.s_ge (P_state hl) (P_bound l)
    ((P_state h.a_pos).par (P_state (Nat.mul_pos h.a_pos h.s_pos)))
    (tau_zero h.a_ge h.s_ge).1.1 hm (Nat.mul_pos hl (pow_pos h.s_pos n))
    le_rfl E hg ht he

theorem optimal_success (h : Admissible a s p) (hl : 0 < l) (hd : a ∣ l) (n : ℕ) :
    IsGreatest (localWeights (copies (P l) (tau a s p) n) (P (l*s^n))) (p^n) ∧
    IsGreatest (separableWeights (copies (P l) (tau a s p) n) (P (l*s^n))) (p^n) ∧
    IsGreatest (coneWeights (copies (P l) (tau a s p) n) (P (l*s^n))) (p^n) := by
  let X := copies (P l) (tau a s p) n
  let Y := P (l*s^n)
  have h1 : p^n ∈ localWeights X Y := ⟨pow_nonneg h.pos.le n,protocol h.a_ge s p hd n⟩
  have h2 := local_subset X Y h1
  have h3 := separable_subset X Y h2
  exact ⟨⟨h1,fun _ ht => tau_upper h hl n (separable_subset X Y (local_subset X Y ht))⟩,
    ⟨h2,fun _ ht => tau_upper h hl n (separable_subset X Y ht)⟩,
    ⟨h3,fun _ ht => tau_upper h hl n ht⟩⟩

end Multiplier
