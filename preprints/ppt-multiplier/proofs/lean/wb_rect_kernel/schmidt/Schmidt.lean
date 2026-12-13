import Schmidt.Support
import Schmidt.Upper
import Schmidt.Normalized

/-!
# Both Schmidt numbers on the two-sector line

The line is PPT exactly for 0 ≤ p ≤ (ab+b−a)⁻¹ when 2 ≤ a ≤ b.
Every positive p in this interval has original Schmidt number equal
to the rectangular threshold. Its transpose has Schmidt number two
in unequal dimensions and one in equal dimensions.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] {a b : ℕ} {p : ℝ}

def PPT (X : Op I) : Prop := X.PosSemidef ∧ X.trace = 1 ∧ (pt X).PosSemidef

theorem ppt_iff (ha : 2 ≤ a) (hab : a ≤ b) :
    PPT (line a b p) ↔ 0 ≤ p ∧ p ≤ limitP a b := by
  have hb := ha.trans hab
  constructor
  · rintro ⟨h,_,ht⟩
    exact ⟨line_nonnegative ha hb h,line_limit ha hab ht⟩
  · rintro ⟨hp,hl⟩
    exact ⟨line_positive ha hb hp (hl.trans (limit_le_one ha hab)),line_trace ha hb _,
      (transpose_upper ha hab hp hl).positive⟩

theorem line_exact (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 < p) (hm : p*a*b ≤ 1) :
    Exact (Rect.threshold a b) (line a b p) :=
  ⟨line_upper ha hb hp.le hm,fun _ => line_lower ha hb hp⟩

theorem line_zero_exact (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Exact 1 (line a b 0) ∧ Exact 1 (pt (line a b 0)) := by
  have ht := line_trace ha hb 0
  exact ⟨⟨line_zero_separable ha hb,fun _ h => h.at_least_one ht⟩,
    ⟨line_zero_separable_pt ha hb,fun _ h => h.at_least_one ((pt_trace _).trans ht)⟩⟩

theorem transpose_exact_two (ha : 2 ≤ a) (hab : a < b) (hp : 0 < p) (hl : p ≤ limitP a b) :
    Exact 2 (pt (line a b p)) := by
  refine ⟨transpose_upper ha hab.le hp.le hl,?_⟩
  intro k hk
  by_contra! he
  have hs := separable_pt.mp (hk.mono (show k ≤ 1 by omega))
  have hn := line_lower ha (ha.trans hab.le) hp hs
  have ht := threshold_two (show 0 < a by omega) hab
  omega

theorem equal_dimensions (ha : 2 ≤ a) (hp : 0 < p) (hl : p ≤ limitP a a) :
    Exact 1 (line a a p) ∧ Exact 1 (pt (line a a p)) := by
  have h := line_exact ha ha hp (mass_le_one ha le_rfl hp.le hl)
  rw [Rect.threshold_square (by omega)] at h
  exact ⟨h,h.1.transpose,fun _ h' =>
    h'.at_least_one ((pt_trace _).trans (line_trace ha ha p))⟩

theorem positive_line_pair (ha : 2 ≤ a) (hab : a ≤ b) (hp : 0 < p) (hl : p ≤ limitP a b) :
    PPT (line a b p) ∧ Exact (Rect.threshold a b) (line a b p) ∧
      Exact (if a = b then 1 else 2) (pt (line a b p)) := by
  refine ⟨(ppt_iff ha hab).mpr ⟨hp.le,hl⟩,
    line_exact ha (ha.trans hab) hp (mass_le_one ha hab hp.le hl),?_⟩
  split
  · next he => subst b; exact (equal_dimensions ha hp hl).2
  · next he => exact transpose_exact_two ha (lt_of_le_of_ne hab he) hp hl

/-- The minima are over finite probability ensembles of unit kets. -/
theorem schmidt_numbers (ha : 2 ≤ a) (hab : a ≤ b) (hp : 0 ≤ p) (hl : p ≤ limitP a b) :
    number (line a b p) = (if p = 0 then 1 else Rect.threshold a b) ∧
    number (pt (line a b p)) = (if p = 0 ∨ a = b then 1 else 2) := by
  have ht := line_trace ha (ha.trans hab) p
  have ht' := (pt_trace _).trans ht
  rcases hp.eq_or_lt with he|hp'
  · subst p
    obtain ⟨h,h'⟩ := line_zero_exact ha (ha.trans hab)
    simp [h.number ht,h'.number ht']
  · obtain ⟨_,h,h'⟩ := positive_line_pair ha hab hp' hl
    simp only [ne_of_gt hp',false_or,↓reduceIte]
    exact ⟨h.number ht,h'.number ht'⟩

theorem three_five :
    PPT (line 3 5 (1/17)) ∧ number (line 3 5 (1/17)) = 3 ∧
      number (pt (line 3 5 (1/17))) = 2 := by
  have hl : (1:ℝ)/17 ≤ limitP 3 5 := by norm_num [limitP]
  refine ⟨(ppt_iff (by decide) (by decide)).mpr ⟨by norm_num,hl⟩,?_⟩
  simpa [Rect.threshold_three_five] using
    schmidt_numbers (by decide) (by decide) (by norm_num) hl

end Schmidt
