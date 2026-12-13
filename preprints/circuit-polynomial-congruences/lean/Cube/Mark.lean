import Leading.High
/-! Equality configurations of every even size, counted by marking one step. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}

open Leading Equiv
variable [hp : Fact p.Prime] {π : Spin p} {x : Step p}

def flip (x : Step p) (π : Spin p) : Spin p := π * swap x (opp p x)

lemma flip_flip (x : Step p) (π : Spin p) : flip x (flip x π) = π := by
  simp [flip,mul_assoc]

lemma nice_flip (h : nice π) (x : Step p) : nice (flip x π) := by
  intro y
  rw [flip,Perm.mul_apply]
  by_cases e : y=x
  · subst y
    rw [swap_apply_left]
    simpa only [opp_opp,or_comm] using h (opp p x)
  by_cases f : y=opp p x
  · subst y
    rw [swap_apply_right,opp_opp,or_comm]
    exact h x
  rw [swap_apply_of_ne_of_ne e f]
  exact h y

lemma flip_mark (ho : 2 < p) (h : nice π) :
    x ∈ fixed (flip x π) ↔ x ∉ fixed π := by
  rw [mem_fixed,flip,Perm.mul_apply,swap_apply_left,mem_fixed]
  constructor
  · exact fun e f => opp_ne ho x (π.injective (e.trans f.symm))
  · intro f
    have he := (h x).resolve_left f
    rcases h (opp p x) with e|e
    · exact False.elim (opp_ne ho x (π.injective (e.trans he.symm)))
    · rw [e,opp_opp]

lemma flip_card (ho : 2 < p) (h : nice π) (hx : x ∈ fixed π) :
    #(fixed π) = 2 + #(fixed (flip x π)) := by
  have hu : fixed π = {x,opp p x} ∪ fixed (flip x π) := by
    ext y
    rw [mem_union,mem_insert,mem_singleton]
    by_cases e : y=x
    · subst y
      simp [hx]
    by_cases f : y=opp p x
    · subst y
      simp [h.opp_fixed hx]
    simp only [e,f,false_or,mem_fixed,flip,Perm.mul_apply,swap_apply_of_ne_of_ne e f]
  have hd : Disjoint ({x,opp p x}: Finset _) (fixed (flip x π)) := by
    rw [disjoint_insert_left,disjoint_singleton_left]
    have hn : x ∉ fixed (flip x π) := fun e => (flip_mark ho h).mp e hx
    exact ⟨hn,fun he => hn (by simpa only [opp_opp] using (nice_flip h x).opp_fixed he)⟩
  rw [hu,card_union_of_disjoint hd,card_pair (opp_ne ho x).symm]

open Classical in
def pairs (p : ℕ) [Fact p.Prime] (j : ℕ) :=
  univ.filter (fun π : Spin p => nice π ∧ #(fixed π) = 2*j)

lemma mem_pairs : π ∈ pairs p j ↔ nice π ∧ #(fixed π) = 2*j := by simp [pairs]

lemma marked (ho : 2 < p) (j : ℕ) (x : Step p) :
    #((pairs p (j+1)).filter (fun π => x ∈ fixed π)) =
      #((pairs p j).filter (fun π => x ∉ fixed π)) := by
  apply card_bij' (fun π _ => flip x π) (fun π _ => flip x π)
  · intro π h
    obtain ⟨hu,hx⟩ := mem_filter.mp h
    obtain ⟨hn,he⟩ := mem_pairs.mp hu
    have hc := flip_card ho hn hx
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨nice_flip hn x,by omega⟩,fun h => (flip_mark ho hn).mp h hx⟩
  · intro π h
    obtain ⟨hu,hx⟩ := mem_filter.mp h
    obtain ⟨hn,he⟩ := mem_pairs.mp hu
    have hm := (flip_mark ho hn).mpr hx
    have hc := flip_card ho (nice_flip hn x) hm
    rw [flip_flip] at hc
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨nice_flip hn x,by omega⟩,hm⟩
  · exact fun _ _ => flip_flip _ _
  · exact fun _ _ => flip_flip _ _

lemma pairs_count (ho : 2 < p) (j : ℕ) : #(pairs p j) = ((p-1)/2).choose j := by
  induction j with
  | zero =>
    have he : pairs p 0 = {opp p} := by
      ext π
      rw [mem_pairs,mem_singleton,mul_zero]
      exact ⟨fun h => h.1.unique h.2, fun h => h.symm ▸
        ⟨reverse_nice p,by rw [reverse_fixed ho,card_empty]⟩⟩
    rw [he,card_singleton,Nat.choose_zero_right]
  | succ j ih =>
    have he (x : Step p) :
        ∑ π ∈ pairs p (j+1), (if x ∈ fixed π then 1 else 0 : ℕ) =
        ∑ π ∈ pairs p j, (if x ∉ fixed π then 1 else 0 : ℕ) := by
      rw [← sum_filter,← sum_filter,sum_const,sum_const,marked ho]
    have h := sum_congr (s₁:=univ) rfl (fun x _ => he x)
    have hl (π : Spin p) (hh : π ∈ pairs p (j+1)) :
        ∑ x, (if x ∈ fixed π then 1 else 0 : ℕ) = 2*(j+1) := by
      simpa [← sum_filter] using (mem_pairs.mp hh).2
    have hr (π : Spin p) (hh : π ∈ pairs p j) :
        ∑ x, (if x ∉ fixed π then 1 else 0 : ℕ) = p-1-2*j := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← sdiff_eq_filter,
        card_sdiff_of_subset (subset_univ _),card_univ,step_card,(mem_pairs.mp hh).2]
    rw [sum_comm,sum_congr rfl hl,sum_const,smul_eq_mul,sum_comm,sum_congr rfl hr,sum_const,
      smul_eq_mul,ih,show p-1-2*j=2*((p-1)/2-j) by rw [Nat.mul_sub,twice ho],
      mul_left_comm, mul_left_comm (((p-1)/2).choose j) 2,← Nat.choose_succ_right_eq] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)

end Cube

