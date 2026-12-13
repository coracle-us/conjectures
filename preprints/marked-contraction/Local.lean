import Charges

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr.Pair


variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α}
  {i j X Y Z : Finset α} {w g : α → ℝ} {l : ℝ}

lemma lower_edge (hi : i ∈ d.I) (hx : X ∈ d.C i) (hy : Y ∈ d.C i) :
    Joinable d.S d.D X Y ↔ X ∪ Y ∈ d.S := by
  constructor
  · rintro ⟨hne,j,hj,hx',hy'⟩
    rw [(cap_cup hi hj hx hx' hy hy' hne).2]; exact hj
  intro h
  have hne : X ≠ Y := by
    rintro rfl; rw [union_idempotent] at h
    have hp := qs (memC.mp hx).1 h; omega
  exact ⟨hne,_,h,memD.mpr ⟨(memC.mp hx).1,subset_union_left⟩,
    memD.mpr ⟨(memC.mp hy).1,subset_union_right⟩⟩

lemma upper_edge (hj : j ∈ d.S) (hx : X ∈ d.D j) (hy : Y ∈ d.D j) :
    Joinable d.I d.C X Y ↔ X ∩ Y ∈ d.I := by
  constructor
  · rintro ⟨hne,i,hi,hx',hy'⟩
    rw [(cap_cup hi hj hx' hx hy' hy hne).1]; exact hi
  intro h
  have hne : X ≠ Y := by
    rintro rfl; rw [inter_self] at h
    have hp := iq h (memD.mp hx).1; omega
  exact ⟨hne,_,h,memC.mpr ⟨(memD.mp hx).1,inter_subset_left⟩,
    memC.mpr ⟨(memD.mp hy).1,inter_subset_right⟩⟩

def groupAt (d : Pair α) (i X : Finset α) := (d.C i).filter fun Y => X ∪ Y ∉ d.S

def colorsAt (d : Pair α) (i : Finset α) := (d.lowSet i).image (d.groupAt i)

def Bounded (d : Pair α) (k : ℕ) := ∀ i ∈ d.I, (d.colorsAt i).card ≤ k

lemma bounded (d : Pair α) : ∃ k, 0 < k ∧ d.Bounded k := by
  refine ⟨Fintype.card (Finset (Finset α)), Fintype.card_pos,fun i _ => card_le_univ _⟩

lemma groupAt_iff (hi : i ∈ d.I) (hx : X ∈ d.C i) (hy : Y ∈ d.C i) :
    d.groupAt i X = d.groupAt i Y ↔ X ∪ Y ∉ d.S := by
  obtain ⟨c,z,_,hc,_⟩ := lower_colors d i hi
  have hh : ∀ A ∈ d.C i, ∀ B ∈ d.C i, A ∪ B ∉ d.S ↔ c A = c B := by
    intro A hA B hB
    rw [← lower_edge hi hA hB, Joinable, ← hc A hA B hB, not_not]
  rw [hh X hx Y hy]
  constructor
  · intro he
    have hw : Y ∈ d.groupAt i Y := mem_filter.mpr ⟨hy,(hh Y hy Y hy).mpr rfl⟩
    rw [← he] at hw
    exact (hh X hx Y hy).mp (mem_filter.mp hw).2
  intro he
  ext Z
  simp only [groupAt,mem_filter]
  exact and_congr_right fun hz => by rw [hh X hx Z hz,hh Y hy Z hz,he]

lemma low_group (hi : i ∈ d.I) (hx : X ∈ d.lowSet i) :
    d.groupAt i X = (d.lowSet i).filter fun Y => d.groupAt i X = d.groupAt i Y := by
  rw [lowSet_eq] at hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  ext Y
  rw [mem_filter, lowSet_eq, mem_sdiff]
  change Y ∈ ((d.C i).filter (fun Z => X ∪ Z ∉ d.S)) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨hy,he⟩
    have hy' : Y ∉ d.Q \ d.P := by
      intro h
      exact he ((lower_edge hi hx hy).mp ((lower_L hi hy h hx).mpr hn).rev)
    exact ⟨⟨hy,hy'⟩,(groupAt_iff hi hx hy).mpr he⟩
  rintro ⟨⟨hy,_⟩,he⟩
  exact ⟨hy,(groupAt_iff hi hx hy).mp he⟩

def groupMass (d : Pair α) (g : α → ℝ) (i : Finset α) (z : Finset (Finset α)) :=
  ∑ X ∈ d.lowSet i with d.groupAt i X = z, step g X i

def reserve (d : Pair α) (g : α → ℝ) (i : Finset α) :=
  ∑ z ∈ d.colorsAt i, (d.groupMass g i z)^2

lemma Port.reserve_eq (h : d.Port w g l) (hi : i ∈ d.I) :
    d.mixed g i + d.reserve g i = d.bottom g i := by
  have he := same_sum (d.lowSet i) (d.groupAt i) (fun X => step g X i)
  simp only [mixed,reserve,colorsAt,groupMass]
  rw [← he,← sum_add_distrib]
  apply sum_congr rfl
  intro X hx
  rw [← sum_filter, ← low_group hi hx, ← mul_sum,← mul_add]
  have hs : d.lowPay g i X + (∑ y ∈ d.groupAt i X, step g y i) = 1 := by
    exact (sum_filter_add_sum_filter_not (d.C i) (fun Y => X ∪ Y ∈ d.S)
      (fun Y => step g Y i)).trans (h.row i hi)
  rw [hs, mul_one]


lemma reserve_nn (d : Pair α) (g : α → ℝ) (i : Finset α) : 0 ≤ d.reserve g i :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma reserve_CS {k : ℕ} (hb : d.Bounded k) (hi : i ∈ d.I) (g : α → ℝ) :
    (d.bottom g i)^2 ≤ k * d.reserve g i := by
  have hm := sum_fiberwise_of_maps_to (g := d.groupAt i) (t := d.colorsAt i)
    (s := d.lowSet i) (fun x hx => mem_image_of_mem _ hx) (fun x => step g x i)
  have he := sum_mul_sq_le_sq_mul_sq (d.colorsAt i) (fun _ => (1:ℝ)) (d.groupMass g i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  rw [bottom,← hm]
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb i hi) (reserve_nn d g i))

def surplus (d : Pair α) (w g : α → ℝ) (l : ℝ) (j : Finset α) :=
  d.top w g j * d.deltaPort w g l j - d.deltaPort w g l j ^ 2

lemma Port.surplus_zero (h : d.Port w g l) (hj : j ∈ d.S) (hx : X ∈ d.D j)
    (he : X ∈ d.Q \ d.P) : d.surplus w g l j = 0 := by
  have heq : (d.D j).filter (fun Y => X ∩ Y ∈ d.I) = d.upSet j := by
    rw [upSet_eq]
    ext Y; rw [mem_filter,mem_sdiff]
    exact and_congr_right fun hy => (upper_edge hj hx hy).symm.trans (upper_L hj hx he hy)
  have hs := h.delta (memD.mp hx).1 (j := j) (mem_filter.mpr ⟨hj,(memD.mp hx).2⟩)
  rw [upPay, heq] at hs
  rw [surplus,top,hs,sq,sub_self]

lemma Port.surplus_formula (h : d.Port w g l) (hj : j ∈ d.S)
    (hle : ∀ X ∈ d.D j, X ∉ d.Q \ d.P) :
    ∃ k : ℕ, d.top w g j = k * (d.top w g j - d.deltaPort w g l j) ∧
    d.surplus w g l j = (k-1:ℝ) * (d.top w g j - d.deltaPort w g l j)^2 ∧
      ((d.D j).Nonempty → 1 ≤ k) := by
  obtain ⟨c,z,_,hc,_⟩ := d.upper_colors j hj
  have hu : d.upSet j = d.D j := by
    rw [upSet_eq]
    ext x; exact ⟨fun h => (mem_sdiff.mp h).1,fun h => mem_sdiff.mpr ⟨h,hle x h⟩⟩
  have he : ∀ a ∈ (d.D j).image c, (∑ Y ∈ d.D j with c Y = a, step (g/w) j Y)
      = d.top w g j - d.deltaPort w g l j := by
    intro a ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    have hX := h.delta (memD.mp hx).1 (j := j) (mem_filter.mpr ⟨hj,(memD.mp hx).2⟩)
    rw [top,hu,← hX,upPay,eq_sub_iff_add_eq,add_comm]
    have hh : (d.D j).filter (fun Y => c Y = c X) =
        (d.D j).filter (fun Y => X ∩ Y ∉ d.I) := by
      ext Y; rw [mem_filter,mem_filter]
      exact and_congr_right fun hy => by
        rw [← upper_edge hj hx hy,Joinable,← hc X hx Y hy,not_not,eq_comm]
    rw [hh]
    exact sum_filter_add_sum_filter_not (d.D j) (fun Y => X ∩ Y ∈ d.I) _
  let k := ((d.D j).image c).card
  have hm : d.top w g j = k * (d.top w g j - d.deltaPort w g l j) := by
    conv_lhs => rw [top,hu]
    rw [← sum_fiberwise_of_maps_to (g := c) (t := (d.D j).image c)
      (fun x hx => mem_image_of_mem _ hx) (fun X => step (g/w) j X)]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  refine ⟨k, hm, ?_,fun hn => card_pos.mpr (hn.image _)⟩
  unfold surplus
  linear_combination (d.top w g j - d.deltaPort w g l j) * hm

lemma Port.surplus_nonneg (h : d.Port w g l) (hI : d.I.Nonempty) (hj : j ∈ d.S) :
    0 ≤ d.surplus w g l j := by
  by_cases hh : ∃ X ∈ d.D j, X ∈ d.Q \ d.P
  · obtain ⟨X,hx,he⟩ := hh
    rw [h.surplus_zero hj hx he]
  push Not at hh
  obtain ⟨k,_,he,hk⟩ := h.surplus_formula hj hh
  rw [he]
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk (Dne hI _ hj)
  exact mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg _)

end Corr.Pair
