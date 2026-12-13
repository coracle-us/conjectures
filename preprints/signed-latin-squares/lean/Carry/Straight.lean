import Carry.Prefix
import Carry.Shift
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

lemma straighten (hf : Fits p m L) :
    ∃ B, Fits p m B ∧ total p B = total p L ∧
      Tame p B ∧ gain p m L ≤ gain p m B := by
  generalize hb : base p m (total p L) - gain p m L = d
  induction d using Nat.strong_induction_on generalizing L with
  | h d ih =>
    by_cases ht : Tame p L
    · exact ⟨L,hf,rfl,ht,le_rfl⟩
    obtain ⟨N,hN,he,hg⟩ := smooth hf ht
    have hd := gain_le p m N
    have hl : base p m (total p N) - gain p m N < d := by
      rw [he] at hd ⊢
      omega
    obtain ⟨B,hB,ha,ht,hx⟩ := ih _ hl hN rfl
    exact ⟨B,hB,ha.trans he,ht,hg.le.trans hx⟩

lemma improve (hf : Fits p m L) :
    ∃ B, Fits p m B ∧ total p B = total p L ∧
      bill p m B = energy p m B ∧ energy p m B ≤ bill p m L ∧
      bill p m B ≤ energy p m L := by
  obtain ⟨B,hB,he,ht,hg⟩ := straighten hf
  have h1 := bill_exact hB ht
  have h2 := energy_eq m ht
  rw [he] at h1 h2
  have h3 := bill_bound hf
  have h4 := energy_bound p m L
  exact ⟨B,hB,he,by omega⟩

lemma bill_dvd (hf : Fits p m L) :
    (p:ℤ)^z ∣ (Ladder.multiple (total p L) m (nums p L) : ℤ) ↔ z ≤ bill p m L := by
  have ht := (prefix_nums p m L).trans (vol_total hf)
  have he : Ladder.multiple (total p L) m (nums p L) ≠ 0 := by
    rw [←ht,Ladder.multiple_eq]
    exact Rect.witness_ne _ _ _
  unfold bill
  rw [←padicValNat_dvd_iff_le he]
  norm_cast

lemma partial_eq {n n' : ℕ → ℕ} (he : ∀ i ≤ m, n i = n' i) (hj : j ≤ m) :
    Ladder.partialSum n j = Ladder.partialSum n' j :=
  sum_congr rfl fun i hi => he i (by have := mem_range.mp hi;omega)

lemma multiple_eq (r : ℕ) {n n' : ℕ → ℕ} (he : ∀ i ≤ m, n i = n' i) :
    Ladder.multiple r m n = Ladder.multiple r m n' := by
  apply prod_congr rfl
  intro j hj
  have hl := (mem_range.mp hj).le
  rw [he j hl,partial_eq he hl]

theorem exact_energy (hm : 0 < m) :
    (∀ D : Ladder.Board m, (p:ℤ)^z ∣ Ladder.divided r D) ↔
      ∀ L, Fits p m L → total p L = r → z ≤ energy p m L := by
  rw [Ladder.all_packed r m p (Fact.out : p.Prime) hm]
  constructor
  · intro ha L hf hr
    obtain ⟨B,hB,he,_,_,hq⟩ := improve hf
    have hb := he.trans hr
    apply le_trans _ hq
    rw [←bill_dvd hB,hb]
    exact ha _ (((prefix_nums ..).trans (vol_total hB)).trans hb) (gives_packed ..)
  intro ha n hr hn
  obtain ⟨L,hL,he⟩ := pack_list hn
  have ht := (prefix_nums p m L).symm.trans ((partial_eq he le_rfl).trans hr)
  rw [vol_total hL] at ht
  obtain ⟨B,hB,hb,_,hl,_⟩ := improve hL
  rw [←multiple_eq r he,←ht,bill_dvd hL]
  exact (ha B hB (hb.trans ht)).trans hl
end Carry
