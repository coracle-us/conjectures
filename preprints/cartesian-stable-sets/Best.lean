import Profile

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Cart


variable {V W : Type*} [Fintype V] [Fintype W]

def Good (G : V → V → Prop) (D : Pick V) := Stable (ladder G) D

theorem exists_best (G : V → V → Prop) (f : Pick V → ℝ) :
    ∃ D, Good G D ∧ ∀ D', Good G D' → f D' ≤ f D := by
  classical
  let S := univ.filter (Good G)
  have hn : S.Nonempty := by
    refine ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i j _ hi; cases hi
  obtain ⟨D,hD,hmax⟩ := exists_max_image S f hn
  exact ⟨D,(mem_filter.mp hD).2,fun D' h' => hmax _ (mem_filter.mpr ⟨mem_univ _,h'⟩)⟩

def best (G : V → V → Prop) (f : Pick V → ℝ) :=
  max 0 (f (exists_best G f).choose)

theorem best_nonneg (G : V → V → Prop) (f : Pick V → ℝ) : 0 ≤ best G f :=
  le_max_left _ _

theorem holds {G : V → V → Prop} (f : Pick V → ℝ) {D : Pick V} (h : Good G D) :
    f D ≤ best G f :=
  le_trans ((exists_best G f).choose_spec.2 _ h) (le_max_right _ _)

theorem best_le {G : V → V → Prop} {f : Pick V → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ D, Good G D → f D ≤ x) : best G f ≤ x :=
  max_le hx (h _ (exists_best G f).choose_spec.1)

theorem attains {G : V → V → Prop} {f : Pick V → ℝ} (h : 0 < best G f) :
    ∃ D, Good G D ∧ best G f = f D := by
  unfold best at *
  refine ⟨_, (exists_best G f).choose_spec.1, max_eq_right ?_⟩
  exact le_of_lt (lt_of_not_ge fun hn => (not_le_of_gt h) (max_le le_rfl hn))

def profile (G : V → V → Prop) (p : Law V) (t d : ℝ) :=
  best G (fun D => score p D t d / t)

theorem profile_nn (G : V → V → Prop) (p : Law V) (t d : ℝ) : 0 ≤ profile G p t d :=
  best_nonneg _ _

theorem profile_one (G : V → V → Prop) (p : Law V) {t d : ℝ} (ht : 0 < t)
    (hd : 0 ≤ d) : profile G p t d ≤ 1 := by
  apply best_le zero_le_one
  intro D hD
  obtain ⟨h1,h2⟩ := quantities p hd hD
  apply (div_le_iff₀ ht).mpr
  unfold score; linarith [mul_le_mul_of_nonneg_left h1 ht.le]

theorem score_le {G : V → V → Prop} (p : Law V) {D : Pick V} (h : Good G D)
    {t : ℝ} (ht : 0 < t) (d : ℝ) : score p D t d ≤ t * profile G p t d := by
  rw [mul_comm]
  exact (div_le_iff₀ ht).mp (holds (fun D => score p D t d / t) h)

theorem profile_le {G : V → V → Prop} (p : Law V) {t d x : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (h : ∀ D, Good G D → score p D t d ≤ t * x) : profile G p t d ≤ x := by
  apply best_le hx
  intro D hD
  rw [div_le_iff₀ ht, mul_comm x]
  exact h D hD

end Cart
