import PlusFour.Keys

/-!
# Seven ordinary variables and eight anticommuting variables

There is one ordinary variable for the four-element set and six for
pairs of the four free labels. They are ordered in complementary pairs,
so the three products in the Pfaffian have signs +, −, +.
-/
set_option autoImplicit false
namespace PlusFour
open Finset AlonTarsiOrders
open scoped Nat
variable {N : ℕ}

abbrev Seven := ℕ × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

def multi (a : Seven) : ℕ :=
  a.1 ! * (a.2.1.1 ! * a.2.1.2 !) *
  (a.2.2.1.1 ! * a.2.2.1.2 !) * (a.2.2.2.1 ! * a.2.2.2.2 !)

def ordinary (a b : Seven) : ℕ := if a = b then multi a else 0

def full : Block := {0,2,3,4}
def A₁ : Block := {0,2}
def A₂ : Block := {3,4}
def C₁ : Block := {0,3}
def C₂ : Block := {2,4}
def D₁ : Block := {0,4}
def D₂ : Block := {2,3}

def bundle (f : Block → ℕ) : Seven :=
  (f full, (f A₁, f A₂), (f C₁, f C₂), (f D₁, f D₂))

def present (τ : Part) (D : Block) : ℕ := if D ∈ τ.parts then 1 else 0
def rowEven (τ : Part) : Seven := bundle (present τ)
def evenWord (τ : Fin N → Part) : Seven := bundle (rowCount τ)

lemma present_sum (τ : Fin N → Part) (D : Block) :
    rowCount τ D = ∑ v, present (τ v) D := by
  simp [rowCount, present]

lemma evenWord_sum (τ : Fin N → Part) :
    evenWord τ = ∑ v, rowEven (τ v) := by
  unfold evenWord rowEven bundle
  ext <;> simp [present_sum, Prod.fst_sum, Prod.snd_sum]

def freeBlocks : Finset Block := univ.filter fun D => star ∉ D
def evenBlocks : List Block := [full,A₁,A₂,C₁,C₂,D₁,D₂,∅]

set_option maxRecDepth 6000 in
lemma evenBlocks_eq :
    freeBlocks.filter (fun D => ¬ Odd #D) = evenBlocks.toFinset := by decide +kernel

lemma evenBlocks_nodup : evenBlocks.Nodup := by decide +kernel

def cmpFact (x y : ℕ) : ℕ := if x = y then x ! else 0

lemma ordinary_product (a b : Seven) :
    cmpFact a.1 b.1 * (cmpFact a.2.1.1 b.2.1.1 * (cmpFact a.2.1.2 b.2.1.2 *
      (cmpFact a.2.2.1.1 b.2.2.1.1 * (cmpFact a.2.2.1.2 b.2.2.1.2 *
        (cmpFact a.2.2.2.1 b.2.2.2.1 * cmpFact a.2.2.2.2 b.2.2.2.2))))) =
      ordinary a b := by
  by_cases h : a = b
  · subst b; simp [ordinary, cmpFact, multi, mul_assoc]
  · rw [ordinary, ite_eq_right h]
    simp only [cmpFact, mul_eq_zero]
    by_contra! hn
    apply h
    ext <;> by_contra hne <;> simp_all

lemma rowCount_empty (τ : Fin N → Part) : rowCount τ ∅ = 0 := by
  have h : ∀ v, (∅ : Block) ∉ (τ v).parts := fun v => (τ v).bot_notMem
  simp [rowCount, h]

lemma match_even (τ σ : Fin N → Part) :
    (∏ D ∈ freeBlocks with ¬ Odd #D, cmpFact (rowCount τ D) (rowCount σ D)) =
      ordinary (evenWord τ) (evenWord σ) := by
  rw [evenBlocks_eq, List.prod_toFinset _ evenBlocks_nodup]
  simp only [evenBlocks, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    rowCount_empty, show cmpFact 0 0 = 1 from rfl]
  exact ordinary_product (evenWord τ) (evenWord σ)

lemma perm_criterion (τ σ : Fin N → Part) :
    (oddWord τ).Perm (oddWord σ) ↔
    ∀ D ∈ freeBlocks.filter (fun D => Odd #D), rowCount τ D = rowCount σ D := by
  rw [List.perm_iff_count]
  constructor
  · intro h D hd
    have ha := (mem_filter.mp (mem_filter.mp hd).1).2
    have ho := (mem_filter.mp hd).2
    rw [← oddWord_count τ D ha ho, ← oddWord_count σ D ha ho, h]
  · intro h i
    by_cases hm : ∃ D, star ∉ D ∧ Odd #D ∧ ord.idx D = i
    · obtain ⟨D,ha,ho,rfl⟩ := hm
      rw [oddWord_count τ D ha ho, oddWord_count σ D ha ho]
      exact h D (by simp [freeBlocks, ha, ho])
    · have hz : ∀ ρ : Fin N → Part, i ∉ oddWord ρ := by
        intro ρ hi
        rw [oddWord_eq] at hi
        obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hi
        have hd : star ∉ D ∧ Odd #D := of_decide_eq_true (List.mem_filter.mp hD).2
        exact hm ⟨D,hd.1,hd.2,rfl⟩
      simp [List.count_eq_zero.mpr (hz τ), List.count_eq_zero.mpr (hz σ)]

lemma match_odd (τ σ : Fin N → Part) (hg : Good star τ) :
    (∏ D ∈ freeBlocks with Odd #D, cmpFact (rowCount τ D) (rowCount σ D)) =
      if (oddWord τ).Perm (oddWord σ) then 1 else 0 := by
  unfold cmpFact
  rw [prod_ite_zero]
  have hv : (∏ D ∈ freeBlocks with Odd #D, (rowCount τ D)!) = 1 := by
    refine prod_eq_one fun D hd => ?_
    have ha := (mem_filter.mp (mem_filter.mp hd).1).2
    have ho := (mem_filter.mp hd).2
    have hh := hg D ha ho
    rcases (show rowCount τ D = 0 ∨ rowCount τ D = 1 by omega) with h | h <;> rw [h] <;> rfl
  rw [hv]
  by_cases h : (oddWord τ).Perm (oddWord σ)
  · rw [ite_eq_left ((perm_criterion τ σ).mp h), ite_eq_left h]
  · rw [ite_eq_right (mt (perm_criterion τ σ).mpr h), ite_eq_right h]

lemma match_formula (τ σ : Fin N → Part) (hg : Good star τ) :
    matchCount star τ σ = if (oddWord τ).Perm (oddWord σ)
      then ordinary (evenWord τ) (evenWord σ) else 0 := by
  change (∏ D ∈ freeBlocks, cmpFact (rowCount τ D) (rowCount σ D)) = _
  rw [← prod_filter_mul_prod_filter_not freeBlocks (fun D => Odd #D), match_odd τ σ hg,
    match_even, ite_mul, one_mul, zero_mul]

end PlusFour
