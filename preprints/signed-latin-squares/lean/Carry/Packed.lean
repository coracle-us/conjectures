import Carry.Shape
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

def dig (p h i : ℕ) := min (p-1) (h-i*(p-1))

lemma dig_lt (p h i : ℕ) [Fact p.Prime] : dig p h i < p := by
  have := pp p
  unfold dig
  omega

def bin (p : ℕ) : List ℕ → ℕ → ℕ
 | [], _ => 0
 | h::L, i => dig p h i + p*bin p L i

def nums (p : ℕ) (L : List ℕ) : ℕ → ℕ
 | 0 => 0
 | i+1 => bin p L i

lemma gives_packed (p m : ℕ) [Fact p.Prime] (L : List ℕ) :
    Ladder.packed p m (nums p L) := by
  refine ⟨rfl,?_⟩
  rintro a (_|i) hi hj hz
  · omega
  simp only [nums] at hz ⊢
  induction L generalizing a with
  | nil => simp [bin] at hz
  | cons h L ih =>
    cases a with
    | zero =>
      simp only [bin,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (dig_lt ..)] at hz ⊢
      rw [dig,Nat.succ_mul] at hz
      rw [dig]
      omega
    | succ a =>
      simp only [bin,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (pp p),
        Nat.div_eq_of_lt (dig_lt ..),zero_add] at hz ⊢
      exact ih a hz

def Full (p m : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ i, i+1 < m → g (i+1) ≠ 0 → g i = p-1

lemma full_prefix {g : ℕ → ℕ} (ha : Full p m g) (hi : i < j)
    (hj : j < m) (hg : g j ≠ 0) : g i = p-1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' := ha j hj hg
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hs
    · exact hj'
    exact ih hs (by omega) (by rw [hj'];exact (pt p).ne')

lemma full_sum {g : ℕ → ℕ} (ha : Full p m g) (hg : ∀ i, g i < p)
    (hi : i ≤ m) : (∑ j ∈ range i, g j) = min (∑ j ∈ range m, g j) (i*(p-1)) := by
  by_cases h : ∀ j ∈ range i, g j = p-1
  · have he := sum_congr (s₁:=range i) rfl h
    have hl := sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (f:=g) (by intros;omega)
    rw [sum_const,card_range,smul_eq_mul] at he
    rw [←he,min_eq_right hl]
  push Not at h
  obtain ⟨j,hj,hz⟩ := h
  have he : ∑ j ∈ range i, g j = ∑ j ∈ range m, g j := by
    apply sum_subset (range_mono hi)
    intro k hk hm
    by_contra h
    exact hz (full_prefix ha (lt_of_lt_of_le (mem_range.mp hj)
        (le_of_not_gt (fun he => hm (mem_range.mpr he)))) (mem_range.mp hk) h)
  have hb := sum_le_sum (s:=range i) (f:=g) (g:=fun _ => p-1)
    (by intro k _; have := hg k; omega)
  rw [sum_const,card_range,smul_eq_mul] at hb
  omega

lemma full_digits {g : ℕ → ℕ} (ha : Full p m g) (hg : ∀ i, g i < p)
    (hi : i < m) : g i = dig p (∑ j ∈ range m, g j) i := by
  have hd := full_sum ha hg hi
  rw [sum_range_succ,Nat.succ_mul,full_sum ha hg hi.le] at hd
  rw [dig]
  omega

lemma pack_list_bound {n : ℕ → ℕ} (hn : Ladder.packed p m n)
    (hb : ∀ i < m, n (i+1) ≤ r) :
    ∃ L, Fits p m L ∧ ∀ i < m, bin p L i = n (i+1) := by
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    by_cases hr : r=0
    · exact ⟨[],by simp [Fits],fun i hi => (Nat.eq_zero_of_le_zero
        (by simpa [hr] using hb i hi)).symm⟩
    let y (i : ℕ) := n i / p
    have hy : Ladder.packed p m y := by
      refine ⟨by simp [y,hn.1],?_⟩
      intro a i hi hj hz
      have he := hn.2 (a+1) i hi hj
      simp only [pow_succ',←Nat.div_div_eq_div_mul] at he
      exact he hz
    have hs : r/p < r := Nat.div_lt_self (by omega) (Fact.out : p.Prime).one_lt
    obtain ⟨L,hl,he⟩ := ih (r/p) hs hy
      (fun i hi => Nat.div_le_div_right (hb i hi))
    let g (i : ℕ) := n (i+1) % p
    have hg (i : ℕ) : g i < p := Nat.mod_lt _ (pp p)
    have ha : Full p m g := by
      intro i hi
      simpa [g] using hn.2 0 (i+1) (Nat.succ_pos i) hi
    have hm := full_sum ha hg (le_refl m)
    refine ⟨(∑ j ∈ range m, g j)::L, fits_cons.mpr ⟨by omega,hl⟩,?_⟩
    intro i hi
    rw [bin,←full_digits ha hg hi,he i hi]
    exact Nat.mod_add_div _ _

lemma pack_list {n : ℕ → ℕ} (hn : Ladder.packed p m n) :
    ∃ L, Fits p m L ∧ ∀ i ≤ m, nums p L i = n i := by
  have hb : ∀ i < m, n (i+1) ≤ Ladder.partialSum n m :=
    fun i hi => single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  obtain ⟨L,hL,he⟩ := pack_list_bound hn hb
  refine ⟨L,hL,?_⟩
  rintro (_|i) hi
  · exact hn.1.symm
  exact he i (by omega)
end Carry
