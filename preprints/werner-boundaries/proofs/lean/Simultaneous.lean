import Scaling

/-! # Intersections of finitely many list tests -/
noncomputable section
open Finset
namespace WBBoundary
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : PointedCone ℝ X} {V : Submodule ℝ X} {L : Readings X}
  {B E W u : X} {a : ℕ} {μ r M c t s l h : ℝ}

theorem Bounds.distance (p : Path L B E W μ s) (ht : t ∈ Set.Icc 0 1)
    (hb : Bounds L P (ray B E μ t) W l h) :
    ∃ v ∈ P, L.mass v = 1 ∧ l ≤ ‖v-ray B E μ t‖ ∧
      ‖v-ray B E μ t‖ ≤ h * (‖W‖ + (‖B‖ + ‖E‖)) := by
  obtain ⟨z,hz,hmem,hhigh⟩ := hb.2.2
  have hm : L.mass (mix (ray B E μ t) W z) = 1 := by
    rw [mix,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,(p.along ht).1,p.white_mass]
    ring
  exact ⟨_,hmem,hm,hb.2.1 _ hmem hm,(mix_bound p.nonneg ht hz.1 _ _ _).trans
    (mul_le_mul_of_nonneg_right hhigh (by positivity))⟩

def Sharp (L : Readings X) (P : PointedCone ℝ X) (B E W : X) (μ : ℝ) (a : ℕ) : Prop :=
  ∃ l h δ : ℝ, 0 < l ∧ 0 < h ∧ 0 < δ ∧ ∀ t ∈ Set.Ioc 0 δ,
    if a = 0 then ray B E μ t ∈ P else
      Bounds L P (ray B E μ t) W (l * t ^ exponent a) (h * t ^ exponent a)

theorem exact_ray (hr : 0 < r) (hb : Absorbs P B V r) (hx : u ∈ P) (he : E-u ∈ V)
    (hμ : 0 ≤ μ) (W : X) (L : Readings X) : Sharp L P B E W μ 0 := by
  refine ⟨1,1,r/(‖E-u‖+1),zero_lt_one,zero_lt_one,by positivity,?_⟩
  intro t ht
  rw [if_pos rfl]
  have hm : ‖t • (E-u)‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.1.le).trans
      ((le_div_iff₀ (by positivity)).mp ht.2)
  have h := P.add_mem (hb _ (V.smul_mem t he) hm) (PointedCone.smul_mem P ht.1.le hx)
  rw [smul_sub,add_assoc,sub_add_cancel] at h
  exact PointedCone.smul_mem P (inv_nonneg.mpr (add_nonneg zero_le_one
    (mul_nonneg ht.1.le hμ))) h

variable {ι : Type*} [Fintype ι]

theorem Sharp.simultaneous (P : ι → PointedCone ℝ X) (a : ι → ℕ)
    (i : ι) (hmax : ∀ j, a j ≤ a i) (hw : ∀ j, W ∈ P j)
    (h : ∀ j, Sharp L (P j) B E W μ (a j)) :
    Sharp L (⨅ j, P j) B E W μ (a i) := by
  unfold Sharp at *
  choose l b δ hl hb hδ hdata using h
  have hne : (univ : Finset ι).Nonempty := ⟨i,mem_univ i⟩
  let b' := univ.sup' hne b
  let δ' := min 1 (univ.inf' hne δ)
  have hb' (j : ι) : b j ≤ b' := le_sup' b (mem_univ j)
  have hd' : 0 < δ' :=
    lt_min zero_lt_one ((lt_inf'_iff hne).mpr (fun j _ => hδ j))
  refine ⟨l i,b',δ',hl i,(hb i).trans_le (hb' i),hd',?_⟩
  intro t ht
  have ht1 := ht.2.trans (min_le_left _ _)
  have htt (j : ι) : t ∈ Set.Ioc 0 (δ j) :=
    ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (inf'_le δ (mem_univ j)))⟩
  by_cases hi : a i = 0
  · rw [if_pos hi, Submodule.mem_iInf]
    intro j
    have hj : a j = 0 := Nat.eq_zero_of_le_zero ((hmax j).trans hi.le)
    exact (if_pos hj).mp (hdata j t (htt j))
  rw [if_neg hi]
  have htest := (if_neg hi).mp (hdata i t (htt i))
  refine ⟨fun z hz hp => htest.1 z hz ((Submodule.mem_iInf P).mp hp i),
    fun v hv hm => htest.2.1 v ((Submodule.mem_iInf P).mp hv i) hm,?_⟩
  let z := min 1 (b' * t ^ exponent (a i))
  have hz1 : z ≤ 1 := min_le_left _ _
  have hz0 : 0 ≤ z := le_min zero_le_one
    (mul_nonneg ((hb i).le.trans (hb' i)) (Real.rpow_nonneg ht.1.le _))
  refine ⟨z,⟨hz0,hz1⟩,?_,min_le_right _ _⟩
  rw [Submodule.mem_iInf]
  intro j
  by_cases hj : a j = 0
  · have he : ray B E μ t ∈ P j := (if_pos hj).mp (hdata j t (htt j))
    exact (P j).add_mem (PointedCone.smul_mem _ (sub_nonneg.mpr hz1) he)
      (PointedCone.smul_mem _ hz0 (hw j))
  obtain ⟨w,hwe,hwp,hwl⟩ := ((if_neg hj).mp (hdata j t (htt j))).2.2
  have hexp : exponent (a i) ≤ exponent (a j) := by
    have hj0 : 0 < a j := Nat.pos_of_ne_zero hj
    apply add_le_add le_rfl
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
      (show (a j:ℝ) ≤ a i by exact_mod_cast hmax j)
  have hle : w ≤ z := by
    refine le_min hwe.2 (hwl.trans ?_)
    exact mul_le_mul (hb' j) (Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 hexp)
      (Real.rpow_nonneg ht.1.le _) ((hb j).le.trans (hb' j))
  exact mix_monotone (hw j) hwp hle hz1

end WBBoundary
