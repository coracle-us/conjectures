import Schmidt.Contractions
import Rect

/-!
# Support and the unrestricted rank obstruction

Every positive-weight ket of every ensemble on the line has both
partial traces proportional to identity. At positive line parameter
at least one has nonzero trace, so rescaling it solves the unrestricted
rectangular rank problem. No positivity of that ket matrix is assumed.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset

variable {n d a b r : ℕ} {p : ℝ}

theorem squares_zero (f : Fin n → ℂ) (h : ∑ t, f t * star (f t) = 0) :
    ∀ t, f t = 0 := by
  simp only [Complex.star_def,Complex.mul_conj,←Complex.ofReal_sum,Complex.ofReal_eq_zero] at h
  intro t
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)).mp h t (mem_univ t))

theorem scalar_summands (hd : 0 < d) (M : Fin n → Sq (Fin d)) {c : ℂ}
    (h : ∑ t, pureOp (M t) = c • pureOp (1 : Sq (Fin d))) (t : Fin n) :
    M t = ((M t).trace / (d:ℂ)) • 1 := by
  let z : Fin d := ⟨0,hd⟩
  have he (i j k l : Fin d) : ∑ s, M s i j * star (M s k l) =
      c * ((if i = j then (1:ℂ) else 0) * star (if k = l then (1:ℂ) else 0)) := by
    have hh := congrArg (fun X : Op (Fin d) => X (i,j) (k,l)) h
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pure_apply,Matrix.one_apply] using hh
  have hs : M t = M t z z • (1 : Sq (Fin d)) := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl,mul_one]
      apply sub_eq_zero.mp
      refine squares_zero (fun s => M s i i - M s z z) ?_ t
      simp only [star_sub,sub_mul,mul_sub,sum_sub_distrib,he,↓reduceIte]
      ring
    · rw [if_neg hij,mul_zero]
      exact squares_zero (fun s => M s i j) (by rw [he i j i j,if_neg hij,zero_mul,mul_zero]) t
  have ht : (M t).trace = M t z z * d := by
    conv_lhs => rw [hs]
    rw [trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
  rw [ht,mul_div_cancel_right₀ _ (by exact_mod_cast hd.ne')]
  exact hs

theorem second_trace (M : Rect.Bip a b) : (Rect.secondMarginal M).trace = M.trace := by
  simp only [Matrix.trace,diag_apply,Rect.secondMarginal,of_apply,Fintype.sum_prod_type]
  exact sum_comm

def Supported (M : Rect.Bip a b) : Prop :=
  Rect.firstMarginal M = (M.trace / (a:ℂ)) • 1 ∧
  Rect.secondMarginal M = (M.trace / (b:ℂ)) • 1

theorem ensemble_support (ha : 2 ≤ a) (hb : 2 ≤ b)
    (M : Fin n → Rect.Bip a b) (he : ∑ i, pureOp (M i) = line a b p) (i : Fin n) :
    Supported (M i) := by
  have hA := congrArg reduceA he
  have hB := congrArg reduceB he
  rw [map_sum,reduceA_line hb] at hA
  rw [map_sum,reduceB_line ha] at hB
  simp_rw [reduceA_pure] at hA
  simp_rw [reduceB_pure] at hB
  have h₁ := scalar_summands (show 0 < a by omega) (fun j => Rect.firstMarginal (M j)) hA i
  have h₂ := scalar_summands (show 0 < b by omega) (fun j => Rect.secondMarginal (M j)) hB i
  rw [Rect.first_trace] at h₁
  rw [second_trace] at h₂
  exact ⟨h₁,h₂⟩

theorem ensemble_nonzero (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 < p)
    (M : Fin n → Rect.Bip a b) (he : ∑ i, pureOp (M i) = line a b p) :
    ∃ i, (M i).trace ≠ 0 := by
  by_contra! hz
  have hA := congrArg reduceA he
  rw [map_sum,reduceA_line hb] at hA
  have hs (i : Fin n) : reduceA (pureOp (M i)) = 0 := by
    rw [reduceA_pure,(ensemble_support ha hb M he i).1,hz i,zero_div,zero_smul,pure_zero]
  rw [sum_eq_zero (fun i _ => hs i)] at hA
  let z : Fin a := ⟨0,by omega⟩
  have hh := congrArg (fun X : Op (Fin a) => X (z,z) (z,z)) hA
  simp only [Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul,pure_apply,Matrix.one_apply,
    ↓reduceIte,star_one,mul_one] at hh
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  exact (mul_ne_zero (mul_ne_zero hp' hb') (inv_ne_zero ha')) hh.symm

theorem Supported.normalize {M : Rect.Bip a b} (h : Supported M) (ht : M.trace ≠ 0) :
    Rect.Uniform (M.trace⁻¹ • M) := by
  constructor
  · rw [Rect.first_smul,h.1,smul_smul,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ ht,one_mul]
  · rw [Rect.second_smul,h.2,smul_smul,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ ht,one_mul]

theorem line_lower (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 < p)
    (h : Bound r (line a b p)) : Rect.threshold a b ≤ r := by
  obtain ⟨n,M,hr,he⟩ := h.ensemble
  obtain ⟨i,hi⟩ := ensemble_nonzero ha hb hp M he
  have hm := (ensemble_support ha hb M he i).normalize hi
  exact (Rect.rank_lower (by omega) (by omega) _ hm).trans
    ((rank_scale_le _ _).trans (hr i))

end Schmidt
