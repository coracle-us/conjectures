import ThresholdPrimal
import Bell
import Gauge

/-! # The exact matrix threshold for a prescribed pair of qubits -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace Bell.Threshold

open Bell.Gauge
variable {g h : ℕ} {ε : ℝ}

theorem dual_feasible (he : ε=1 ∨ ε= -1) (x y : ℝ) (v : Arcs g h → Vec)
    (hv : UnitBloch v) :
    ((R x y)^2 + eval (duals g h ε x y) v).PosSemidef ∧
    ((R x y)^2 - eval (duals g h ε x y) v).PosSemidef :=
  Y_bound he x y v hv

theorem dual_reading (g h : ℕ) (he : ε=1 ∨ ε= -1) (x y : ℝ) :
    (∑ w, (blocks g h ε w * duals g h ε x y w).trace.re) =
        arcA g h*x^2 + 4*arcC g h*x*y + 3*arcD g h*y^2 := by
  rw [← Complex.re_sum]
  unfold blocks duals
  rw [dual_sum g h he x y,Complex.ofReal_re]

theorem pair_scale_iff (hm : 0 < g+h) (he : ε=1 ∨ ε= -1) (l t : ℝ) :
    Separable (state l (t • blocks g h ε)) ↔ |t| * lambda g h ≤ l := by
  let _ := arcs_nonempty hm
  obtain ⟨x,y,hp,hv⟩ := (optimum (a := arcA g h) (d := arcD g h)
    (pair_bounds g h hm).2.2.2).2
  have ht : ((R x y)^2).trace.re = x^2 + 3*y^2 := by
    rw [pow_two,R_sq,R_trace_formula,Complex.ofReal_re]
  exact matched (Y := duals g h ε x y) (G := (R x y)^2)
    (upper hm he le_rfl) (by rw [ht]; exact hp)
    (fun v hu => (dual_feasible he x y v hu).1)
    (fun v hu => (dual_feasible he x y v hu).2)
    (by rw [dual_reading g h he x y,ht]; exact hv)

def pairState (g h : ℕ) (t : ℝ) : Full Site (Arcs g h) :=
  (1/(2:ℝ)^(g+h+2)) •
    state 1 ((t / (N (g+h+2):ℝ)) • blocks g h (epsilon (g+h)))

theorem pair_trace (hm : 0 < g+h) (t : ℝ) : (pairState g h t).trace = 1 := by
  let _ := arcs_nonempty hm
  rw [pairState,Matrix.trace_smul,state_trace,Complex.real_smul]
  simp only [Arcs,Site,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem pair_iff (hm : 0 < g+h) (t : ℝ) :
    Separable (pairState g h t) ↔ |t| ≤ (N (g+h+2):ℝ) / lambda g h := by
  have hn := normalizer_pos (g+h)
  have hl := lambda_positive g h hm
  rw [pairState,Separable.smul_iff (by positivity), pair_scale_iff hm (epsilon_sign _) 1,abs_div,
    abs_of_pos hn,le_div_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ hn,one_mul]

theorem all_pairs_iff {m : ℕ} (hm : 0 < m) (t : ℝ) :
    (∀ g h : ℕ, g+h=m → Separable (pairState g h t)) ↔
      |t| ≤ (N (m+2):ℝ) / baseline m := by
  have hb := (exact_adjacent m 0 (by omega)).2.mpr (Or.inr rfl)
  change lambda m 0 = baseline m at hb
  have hp : 0 < baseline m := hb ▸ lambda_positive m 0 (by omega)
  constructor
  · intro h
    simpa only [Nat.add_zero,hb] using (pair_iff (g := m) (h := 0) (by omega) t).mp (h m 0 rfl)
  · intro h g k hk
    subst m
    exact (pair_iff hm t).mpr (h.trans (div_le_div_of_nonneg_left (by positivity)
      (lambda_positive _ _ hm) (exact_adjacent _ _ hm).1))

theorem rational_pair (hm : 0 < g+h) : Separable (pairState g h (3/2)) := by
  have ht := (exact_minimum _ hm).1
  have hn := normalizer_pos (g+h)
  rw [pair_iff hm,abs_of_pos (by norm_num),le_div_iff₀ (lambda_positive _ _ hm)]
  nlinarith only [ht,(exact_adjacent g h hm).1,mul_lt_mul_of_pos_left worst_bounds.2 hn]

end Bell.Threshold
