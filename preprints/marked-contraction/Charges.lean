import Ports

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr.Pair


variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α}
  {i j X Y Z : Finset α} {w g : α → ℝ} {l : ℝ}

def alphaPort (d : Pair α) (w g : α → ℝ) (j : Finset α) :=
  ∑ Y ∈ d.missingD j, step (g/w) j Y

def deltaPort (d : Pair α) (w g : α → ℝ) (l : ℝ) (j : Finset α) :=
  l - d.alphaPort w g j

def upPay (d : Pair α) (w g : α → ℝ) (j X : Finset α) :=
  ∑ Y ∈ d.D j with X ∩ Y ∈ d.I, step (g/w) j Y

def lowPay (d : Pair α) (g : α → ℝ) (i X : Finset α) :=
  ∑ Y ∈ d.C i with X ∪ Y ∈ d.S, step g Y i

lemma Port.delta (h : d.Port w g l) (hx : X ∈ d.Q) (hj : j ∈ d.cols X) :
    d.upPay w g j X = d.deltaPort w g l j := by
  rw [upPay,deltaPort,alphaPort,eq_sub_iff_add_eq, ← (upper_bij hx hj).sum,
    ← (missing_bij hx hj).sum]
  simp only [step_inv _ (mem_filter.mp hj).2]
  rw [sum_filter_add_sum_filter_not, h.col X hx]

lemma Port.swap (h : d.Port w g l) (hx : X ∈ d.Q) :
    (∑ i ∈ d.rows X, coin w i * step g X i * d.lowPay g i X) =
    ∑ j ∈ d.cols X, coin w j * step (g/w) j X * d.deltaPort w g l j := by
  have hl : ∀ i ∈ d.rows X, d.lowPay g i X =
      ∑ j ∈ d.cols X, if other X i j ∈ d.Q then step g j X else 0 := by
    intro i hi
    unfold lowPay
    rw [← (lower_bij hx hi).sum (fun Y => step g Y i)]
    simp only [sum_filter,step_other _ (mem_filter.mp hi).2]
  have hr : ∀ j ∈ d.cols X, d.deltaPort w g l j =
      ∑ i ∈ d.rows X, if other X i j ∈ d.Q then step (g/w) X i else 0 := by
    intro j hj
    rw [← h.delta hx hj, upPay, ← (upper_bij hx hj).sum (fun Y => step (g/w) j Y)]
    simp only [sum_filter,step_inv _ (mem_filter.mp hj).2]
  calc
    _ = ∑ i ∈ d.rows X, ∑ j ∈ d.cols X, coin w X * step (g/w) X i *
        (if other X i j ∈ d.Q then step g j X else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [hl i hi, ← mul_sum, step_eq h.pos g (mem_filter.mp hi).2
        (iq (mem_filter.mp hi).1 hx)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [hr j hj, step_eq h.pos g (mem_filter.mp hj).2 (qs hx (mem_filter.mp hj).1),mul_sum]
      apply sum_congr rfl
      intro i _
      split <;> ring

lemma Port.missing (h : d.Port w g l) (hq : d.Q.Nonempty) (ha : X ∈ d.P \ d.Q) :
    ∑ j ∈ d.cols X, coin w j * step (g/w) j X = coin w X := by
  obtain ⟨Z,hz⟩ := hq
  obtain ⟨x,_,_,hi⟩ := r_add ha hz
  have h' : X.erase x ∈ d.rows X := mem_filter.mpr ⟨hi, erase_subset _ _⟩
  have he := (tile_across ha h').sum (fun Y => step g Y (X.erase x))
  rw [h.row _ hi] at he
  calc
    _ = coin w X * (∑ j ∈ d.cols X, step g (other X (X.erase x) j) (X.erase x)) := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by
        rw [step_eq h.pos g (mem_filter.mp hj).2 (ps (mem_sdiff.mp ha).1 (mem_filter.mp hj).1),
          step_other _ (erase_subset _ _)]
    _ = _ := by rw [he,mul_one]


omit [Fintype α] in
lemma cross_sum (A B : Finset (Finset α)) (f : Finset α → Finset α → ℝ) :
    (∑ X ∈ A, ∑ Y ∈ B with X ⊆ Y, f X Y) = ∑ Y ∈ B, ∑ X ∈ A with X ⊆ Y, f X Y := by
  simp only [sum_filter]
  rw [sum_comm]

lemma Port.missing_sum (h : d.Port w g l) (hq : d.Q.Nonempty) :
    ∑ j ∈ d.S, coin w j * d.alphaPort w g j = volume w (d.P \ d.Q) := by
  simp only [alphaPort,missingD,mul_sum]
  rw [← cross_sum (d.P \ d.Q) d.S (fun X j => coin w j * step (g/w) j X)]
  exact sum_congr rfl (fun _ ha => h.missing hq ha)

lemma Port.delta_sum (h : d.Port w g l) (hq : d.Q.Nonempty) :
    ∑ j ∈ d.S, coin w j * d.deltaPort w g l j =
      l * volume w d.S - volume w (d.P \ d.Q) := by
  simp only [deltaPort,mul_sub,sum_sub_distrib,← sum_mul,h.missing_sum hq]
  rw [mul_comm l]; rfl

lemma Port.incidence (h : d.Port w g l) {A : Finset (Finset α)} (ha : A ⊆ d.Q) :
    (∑ i ∈ d.I, coin w i * ∑ X ∈ A with i ⊆ X, step g X i) = l * volume w A := by
  simp only [mul_sum,volume]
  rw [cross_sum d.I A (fun i X => coin w i * step g X i)]
  apply sum_congr rfl
  intro X hx
  rw [mul_comm l, ← h.col _ (ha hx), mul_sum]
  exact sum_congr rfl fun i hi =>
    (step_eq h.pos g (mem_filter.mp hi).2 (iq (mem_filter.mp hi).1 (ha hx))).symm

lemma Port.constant (h : d.Port w g l) :
    l * volume w d.Q = volume w d.I := by
  rw [← h.incidence (Subset.refl d.Q)]
  apply sum_congr rfl
  intro i hi
  rw [show (∑ X ∈ d.Q with i ⊆ X, step g X i) = 1 from h.row _ hi, mul_one]

def common (d : Pair α) := d.Q ∩ d.P
def lowSet (d : Pair α) (i : Finset α) := d.common.filter fun X => i ⊆ X
def upSet (d : Pair α) (j : Finset α) := d.common.filter fun X => X ⊆ j

lemma lowSet_eq (d : Pair α) (i : Finset α) : d.lowSet i = d.C i \ (d.Q \ d.P) := by
  ext X; simp only [lowSet,common,C,mem_filter,mem_inter,mem_sdiff]; tauto

lemma upSet_eq (d : Pair α) (j : Finset α) : d.upSet j = d.D j \ (d.Q \ d.P) := by
  ext X; simp only [upSet,common,D,mem_filter,mem_inter,mem_sdiff]; tauto

def bottom (d : Pair α) (g : α → ℝ) (i : Finset α) :=
  ∑ X ∈ d.lowSet i, step g X i

def top (d : Pair α) (w g : α → ℝ) (j : Finset α) :=
  ∑ X ∈ d.upSet j, step (g/w) j X

def mixed (d : Pair α) (g : α → ℝ) (i : Finset α) :=
  ∑ X ∈ d.lowSet i, step g X i * d.lowPay g i X

lemma Port.bottom_sum (h : d.Port w g l) :
    (∑ i ∈ d.I, coin w i * d.bottom g i) = l * volume w d.common :=
  h.incidence inter_subset_left

lemma Port.mixed_sum (h : d.Port w g l) :
    (∑ i ∈ d.I, coin w i * d.mixed g i) =
      ∑ j ∈ d.S, coin w j * (d.top w g j * d.deltaPort w g l j) := by
  simp only [mixed,top,lowSet,upSet,mul_sum,sum_mul,← mul_assoc]
  rw [cross_sum d.I d.common (fun i X => coin w i * step g X i * d.lowPay g i X),
    ← cross_sum d.common d.S (fun X j => coin w j * step (g/w) j X * d.deltaPort w g l j)]
  exact sum_congr rfl fun X hx => h.swap (mem_inter.mp hx).1

end Corr.Pair
