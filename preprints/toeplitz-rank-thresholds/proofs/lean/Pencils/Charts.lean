import Pencils.ChartRegular
import Pencils.ChartShear

/-!
Simultaneous charts for symmetric shifts (§2.2). Every change preserves all
the local Hankel identities, in both directions and for every endomorphism.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Pencils

variable {ι H : Type} [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Chart

private def law (T : Module.End ℝ H) (p q : H × H) : Prop :=
  ⟪T p.2, q.1⟫ = ⟪T p.1, q.2⟫

private theorem law_left (T : Module.End ℝ H) (q : H × H) : Closed (fun p => law T p q) := by
  intro a b ha hb t
  unfold law at ha hb ⊢
  simp [inner_add_left, real_inner_smul_left, ha, hb]

private theorem law_right (T : Module.End ℝ H) (p : H × H) : Closed (law T p) := by
  intro a b ha hb t
  unfold law at ha hb ⊢
  simp [inner_add_right, real_inner_smul_right, ha, hb]

/-- Apply the change to the two arguments separately. The extra term in the
pairing is identical on both sides and cancels. -/
theorem along_iff (m : ι → ℕ) (i j : ι) (t : ℝ) (g : (ι → ℕ) → H)
    (T : Module.End ℝ H) : Along m (shear m i t g) T j ↔ Along m g T j := by
  let p := fun x => (shear m i t g x, shear m i t g (inc j x))
  let q := fun x => (g x + (if i = j then t else 0) • g (inc j x), g (inc j x))
  have hl (z : H × H) := pair_iff m i j t g _ (law_left T z)
  have hr (z : H × H) := pair_iff m i j t g _ (law_right T z)
  have cancel (x y) : law T (q x) (q y) ↔ ⟪T (g (inc j x)), g y⟫ = ⟪T (g x), g (inc j y)⟫ := by
    simp only [q, law, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, add_left_inj]
  constructor
  · intro h x y hx hy
    apply (cancel x y).mp
    refine (hl (q y)).mp (fun u hu => ?_) x hx
    exact (hr (p u)).mp (fun v hv => h u v hu hv) y hy
  · intro h x y hx hy
    refine (hl (p y)).mpr (fun u hu => ?_) x hx
    exact (hr (q u)).mpr (fun v hv => (cancel u v).mpr (h u v hu hv)) y hy

private theorem shift_iff (m : ι → ℕ) (i j : ι) (t : ℝ) (g : (ι → ℕ) → H)
    (A : Module.End ℝ H) :
    (∀ x, Short m j x → A (shear m i t g x) = shear m i t g (inc j x)) ↔
    ∀ x, Short m j x → A (g x + (if i = j then t else 0) • g (inc j x)) = g (inc j x) := by
  apply pair_iff m i j t g (fun p => A p.1 = p.2)
  intro a b ha hb c
  simp [ha, hb]

variable [FiniteDimensional ℝ H]

/-- Add one direction at a time. A new shear leaves every previously realized
shift valid. The equivalence for all T is retained throughout the construction. -/
private theorem simultaneous {m : ι → ℕ} {g : (ι → ℕ) → H} (hg : Full m g)
    (hh : Hankel m g 1) (s : Finset ι) :
    ∃ f : (ι → ℕ) → H, Full m f ∧ (∀ T, Hankel m f T ↔ Hankel m g T) ∧
      ∀ i ∈ s, ∃ A : Module.End ℝ H, A.IsSymmetric ∧
        ∀ x, Short m i x → A (f x) = f (inc i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, fun _ => Iff.rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, hpres, hold⟩ := ih
    let a : {x // Short m i x} → H := fun x => u x.val
    let b : {x // Short m i x} → H := fun x => u (inc i x.val)
    have hiu := ((hpres 1).mpr hh) i
    obtain ⟨t, A, hA, hshift⟩ := regularize_pairs a b
      (fun x y => (hiu x.val y.val x.property y.property).symm)
    refine ⟨shear m i t u, full_shear hu i t, ?_, ?_⟩
    · intro T
      exact (forall_congr' (fun j => along_iff m i j t u T)).trans (hpres T)
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j
        refine ⟨A, hA, (shift_iff m i i t u A).mpr ?_⟩
        intro x hx
        simpa only [if_true] using hshift ⟨x, hx⟩
      · obtain ⟨B, hB, hstep⟩ := hold j hj
        have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
        refine ⟨B, hB, (shift_iff m i j t u B).mpr ?_⟩
        simpa only [if_neg hne, zero_smul, add_zero] using hstep

end Chart

/-- Simultaneous regularization of all coordinate shifts. -/
theorem charts (ι H : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] : Charts ι H := by
  intro m g _ hg hh
  obtain ⟨f, hf, hpres, hs⟩ := Chart.simultaneous hg hh Finset.univ
  choose A hA using fun i => hs i (Finset.mem_univ i)
  exact ⟨f, A, hf, hA, fun T _ => (hpres T).mp⟩

end Pencils
