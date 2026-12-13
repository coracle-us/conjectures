import Leading.Penalty
/-! The top configurations and their multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Equiv Polynomial AlonTarsiOrders
variable {p : ℕ} [hp : Fact p.Prime]
variable {π : Spin p} {C : Finset (Step p)}

lemma mem_fixed {x : Step p} : x ∈ fixed π ↔ π x = x := by simp [fixed]

lemma nice.orbit (h : nice π) (x : Step p) :
    (cycleSet π x = {x} ∧ π x = x) ∨ cycleSet π x = {x,opp p x} := by
  by_cases he : π x = x
  · exact .inl ⟨(eq_cycleSet_of_mem ((singleton_mem_cycleSets_iff π x).mpr he)
      (mem_singleton_self _)).symm,he⟩
  have hh := (h x).resolve_left he
  right
  apply Subset.antisymm
  · intro y hy
    have ht : ∀ z, π z ∈ ({x,opp p x} : Finset _) ↔ z ∈ ({x,opp p x} : Finset _) := by
      intro z
      rcases h z with hz|hz
      · rw [hz]
      · have hn : opp p z = x ↔ z = opp p x :=
          ⟨fun e => (opp_opp z).symm.trans (congrArg _ e),fun e => by rw [e,opp_opp]⟩
        simp [hz,hn,or_comm]
    exact (iff_of_sameCycle (P:=fun z => z ∈ ({x,opp p x}:Finset _)) ht
      (mem_cycleSet.mp hy)).mp (mem_insert_self ..)
  · apply insert_subset (self_mem_cycleSet π x)
    rw [singleton_subset_iff,← hh,mem_cycleSet]
    exact Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl

lemma pair_balance (ho : 2 < p) (x : Step p) : balance {x,opp p x}=0 := by
  rw [balance,sum_pair (opp_ne ho x).symm,opp_val,add_neg_cancel]

lemma nice.min (h : nice π) (ho : 2 < p) : 2*#(zeroes π) + #(other π) = p-1 := by
  rw [exact_iff]
  intro C hC
  obtain ⟨x,rfl⟩ := mem_cycleSets.mp hC
  rcases h.orbit x with ⟨e,_⟩|e
  · simp [partSize,e,balance,x.property]
  · rw [e,partSize,ite_eq_left (pair_balance ho x),card_pair (opp_ne ho x).symm]

lemma nice.other_eq (h : nice π) (ho : 2 < p) : #(other π) = #(fixed π) := by
  have he : other π = (fixed π).image (fun x => {x}) := by
    ext C
    rw [other,mem_filter,mem_image]
    constructor
    · rintro ⟨hc,hn⟩
      obtain ⟨x,rfl⟩ := mem_cycleSets.mp hc
      rcases h.orbit x with ⟨e,g⟩|e
      · exact ⟨x,mem_fixed.mpr g,e.symm⟩
      · exact False.elim (hn (e.symm ▸ pair_balance ho x))
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(singleton_mem_cycleSets_iff ..).mpr (mem_fixed.mp hx),by simp [balance,x.property]⟩
  rw [he,card_image_of_injective]
  intro x y hxy
  simpa using hxy

lemma nice.opp_fixed (h : nice π) {x : Step p} (hx : x ∈ fixed π) : opp p x ∈ fixed π := by
  rcases h (opp p x) with he|he
  · exact mem_fixed.mpr he
  · have hq := π.injective (he.trans ((opp_opp x).trans (mem_fixed.mp hx).symm))
    rwa [hq]

lemma nice.unique (h : nice π) (h₀ : #(fixed π)=0) : π = opp p := by
  ext x : 1
  exact (h x).resolve_left fun e => (ne_of_gt (card_pos.mpr ⟨_,mem_fixed.mpr e⟩)) h₀

def broken (x : Step p) : Spin p :=
  Function.Involutive.toPerm (fun y =>
    if y=x ∨ y=opp p x then y else opp p y) (by
      intro y
      dsimp only
      split_ifs with h e
      · rfl
      · rcases e with e|e
        · exact False.elim (h (.inr ((opp_opp y).symm.trans (congrArg _ e))))
        · exact False.elim (h (.inl ((opp p).injective e)))
      · exact opp_opp y)

lemma broken_apply (x y : Step p) :
    broken x y = if y=x ∨ y=opp p x then y else opp p y := rfl

lemma broken_nice (x : Step p) : nice (broken x) := by
  intro y
  rw [broken_apply]
  split <;> simp

lemma broken_fixed (ho : 2 < p) (x : Step p) : fixed (broken x) = {x,opp p x} := by
  ext y
  rw [mem_fixed,broken_apply,mem_insert,mem_singleton]
  split <;> simp_all [opp_ne ho]

lemma nice.two (h : nice π) (ho : 2 < p) (hf : #(fixed π)=2)
    {x : Step p} (hx : x ∈ fixed π) : π = broken x := by
  have eq : ({x,opp p x} : Finset _) = fixed π := by
    apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr (h.opp_fixed hx)))
    rw [card_pair (opp_ne ho x).symm,hf]
  ext y : 1
  have hy : (y=x ∨ y=opp p x) ↔ π y = y := by rw [← mem_fixed,← eq,mem_insert,mem_singleton]
  rw [broken_apply]
  split_ifs with e
  · exact hy.mp e
  · exact (h y).resolve_left (mt hy.mpr e)

open Classical in
def brokenSet (p : ℕ) [Fact p.Prime] := univ.filter (fun π : Spin p => nice π ∧ #(fixed π)=2)

lemma mem_broken : π ∈ brokenSet p ↔ nice π ∧ #(fixed π) = 2 := by simp [brokenSet]

lemma brokenSet_card (ho : 2 < p) : #(brokenSet p)=(p-1)/2 := by
  have hh (x : Step p) : ∑ π ∈ brokenSet p, (if x ∈ fixed π then 1 else 0 : ℕ) = 1 := by
    have hx : broken x ∈ brokenSet p := mem_broken.mpr
      ⟨broken_nice _,by rw [broken_fixed ho,card_pair (opp_ne ho x).symm]⟩
    rw [sum_eq_single_of_mem _ hx]
    · simp [broken_fixed ho]
    · intro π hπ he
      obtain ⟨hm,hf⟩ := mem_broken.mp hπ
      exact ite_eq_right fun e => he (hm.two ho hf e)
  have he := sum_congr (s₁:=univ) rfl (fun x _ => hh x)
  rw [sum_comm] at he
  have h₂ (π : Spin p) (hπ : π ∈ brokenSet p) :
      ∑ x : Step p, (if x ∈ fixed π then 1 else 0 : ℕ) = 2 := by
    simpa [← sum_filter] using (mem_broken.mp hπ).2
  rw [sum_congr rfl h₂,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,
    card_univ,step_card] at he
  omega

end Leading
