import ThresholdOrder

/-! # Combinatorial inequalities for the arc parameters -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace Bell.Threshold

theorem M_pos_succ (n : ℕ) : 0 < M (n+1) := by
  induction n with
  | zero => rw [M_succ,N_zero,M_zero]; decide
  | succ n ih => rw [M_succ (n+1)]; omega

theorem M_eq_zero (n : ℕ) : M n = 0 ↔ n = 0 := by
  cases n with
  | zero => simp [M_zero]
  | succ n => simp [(M_pos_succ n).ne']

theorem gap_strict {m : ℕ} (hm : 0 < m) (h : m ≠ 2) :
    2*N m < 3*M m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [N_succ,M_succ]
    have : 0 < N m := by
      cases m with
      | zero => rw [N_zero]; decide
      | succ m =>
        cases m with
        | zero => omega
        | succ m =>
          rw [N_succ]
          have := M_pos_succ m
          omega
    omega

theorem gap (m : ℕ) (hm : 0 < m) : 2*(N m:ℝ) ≤ 3*(M m:ℝ) := by
  by_cases h : m=2
  · subst m
    norm_num [M,N,counts]
  · exact_mod_cast (gap_strict hm h).le

theorem pair_bounds (g h : ℕ) (hm : 0 < g+h) :
    0 ≤ arcB g h ∧ arcB g h ≤ (N (g+h):ℝ) ∧
    2*(N (g+h):ℝ) ≤ arcV g h ∧ 0 ≤ arcC g h := by
  refine ⟨by unfold arcB; positivity,?_,by rw [arcV_eq]; exact gap _ hm,?_⟩
  · rw [N_add,arcB]
    push_cast
    exact le_add_of_nonneg_left (by positivity)
  · rw [arcC_eq]
    positivity

theorem arcB_zero (g h : ℕ) : arcB g h = 0 ↔ g=0 ∨ h=0 := by
  simp [arcB,M_eq_zero]

theorem pair_count (g h : ℕ) :
    (N (g+h+2):ℝ) = 3*(N (g+h):ℝ)+2*arcV g h := by
  rw [N_pair,arcV_eq]
  push_cast
  rfl

theorem normalizer_pos (m : ℕ) : 0 < (N (m+2):ℝ) := by
  have hp : 0 < N (m+2) := by
    rw [N_succ]
    have := M_pos_succ m
    omega
  exact_mod_cast hp

def lambda (g h : ℕ) : ℝ := top (arcA g h) (arcD g h) (arcC g h)

def baseline (m : ℕ) : ℝ := first (N m) (3*(M m:ℝ))

theorem lambda_eq (g h : ℕ) : lambda g h = cost (N (g+h)) (arcV g h) (arcB g h) := rfl

theorem baseline_eq (g h : ℕ) : baseline (g+h) = first (N (g+h)) (arcV g h) := by
  rw [baseline,arcV_eq]

theorem lambda_positive (g h : ℕ) (hm : 0 < g+h) : 0 < lambda g h := by
  have hb := (pair_bounds g h hm).2.1
  have hu : 0 ≤ (N (g+h):ℝ) := by positivity
  have hv := (pair_bounds g h hm).2.2.1
  have hn := normalizer_pos (g+h)
  rw [pair_count] at hn
  have hc : 0 ≤ arcC g h := (pair_bounds g h hm).2.2.2
  have ha : 0 ≤ arcA g h := by rw [arcA]; linarith
  have hd : 0 ≤ arcD g h := by rw [arcD_eq]; positivity
  obtain ⟨h1,h2⟩ := bounds (arcA g h) (arcD g h) (arcC g h)
  change arcA g h ≤ lambda g h at h1
  change arcD g h ≤ lambda g h at h2
  by_contra! hneg
  have he := characteristic (arcA g h) (arcD g h) (arcC g h)
  rw [show top (arcA g h) (arcD g h) (arcC g h) = 0 by exact le_antisymm hneg (ha.trans h1),
    show arcA g h = 0 by linarith,show arcD g h = 0 by linarith] at he
  have h0 : arcC g h = 0 := by nlinarith only [he]
  rw [arcC] at h0
  rw [arcA] at ha h1
  linarith

theorem exact_adjacent (g h : ℕ) (hm : 0 < g+h) :
    lambda g h ≤ baseline (g+h) ∧ (lambda g h = baseline (g+h) ↔ g=0 ∨ h=0) := by
  obtain ⟨hb,hbu,hv,_⟩ := pair_bounds g h hm
  rw [lambda_eq,baseline_eq,← arcB_zero]
  rcases hb.eq_or_lt with hz | hb
  · rw [← hz,cost_zero]
    simp
  · have ht := cost_lt hb hbu hv
    exact ⟨ht.le,iff_of_false ht.ne hb.ne'⟩

theorem exact_minimum (m : ℕ) (hm : 0 < m) :
    baseline m ≤ (N (m+2):ℝ)*worst ∧ (baseline m = (N (m+2):ℝ)*worst ↔ m=2) := by
  rw [N_pair,baseline]
  push_cast
  by_cases h : m = 2
  · rw [h,show 3*(M 2:ℝ) = 2*(N 2:ℝ) by norm_num [N,M,counts],first_eq _ (by positivity)]
    simp
  · have hl := first_lt (u := (N m:ℝ)) (v := 3*(M m:ℝ)) (by positivity)
      (by exact_mod_cast gap_strict hm h)
    exact ⟨hl.le,iff_of_false hl.ne h⟩

end Bell.Threshold
