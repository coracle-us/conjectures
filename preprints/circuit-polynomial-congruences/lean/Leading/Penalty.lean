import Leading.Steps
/-! A permutation visible in the first p coefficients almost reverses all steps. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Equiv Polynomial AlonTarsiOrders
variable {p : ℕ} [hp : Fact p.Prime]

variable {π : Spin p} {C : Finset (Step p)}
def partSize (C : Finset (Step p)) := if balance C = 0 then 2 else (1:ℕ)
def nice (π : Spin p) : Prop := ∀ x, π x = x ∨ π x = opp p x
def fixed (π : Spin p) := univ.filter (fun x => π x = x)

lemma min_part (hC : C ∈ cycleSets π) : partSize C ≤ #C := by
  have he := card_pos.mpr (nonempty_of_mem_cycleSets hC)
  unfold partSize
  split_ifs with h
  · by_contra! hn
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show #C = 1 by omega)
    exact x.property (by simpa [balance] using h)
  · exact he

lemma full_part (π : Spin p) : ∑ C ∈ cycleSets π, #C = p-1 := by
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,step_card] using
    sum_cycleSets_sum π (fun _ => (1:ℕ))

lemma min_sum (π : Spin p) :
    ∑ C ∈ cycleSets π, partSize C = 2*#(zeroes π) + #(other π) := by
  have hz : ∑ C ∈ zeroes π, partSize C = ∑ _ ∈ zeroes π, (2:ℕ) := by
    exact sum_congr rfl fun C hc => ite_eq_left (mem_filter.mp hc).2
  have hn : ∑ C ∈ other π, partSize C = ∑ _ ∈ other π, (1:ℕ) := by
    exact sum_congr rfl fun C hc => ite_eq_right (mem_filter.mp hc).2
  rw [← sum_filter_add_sum_filter_not _ (fun C => balance C = 0)]
  change (∑ C ∈ zeroes π, _) + (∑ C ∈ other π, _) = _
  rw [hz,hn,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

lemma cost_bound (π : Spin p) : 2*#(zeroes π) + #(other π) ≤ p-1 := by
  simpa only [min_sum,full_part] using (sum_le_sum fun C (hC : C ∈ cycleSets π) => min_part hC)

lemma exact_iff (π : Spin p) :
    2*#(zeroes π) + #(other π) = p-1 ↔ ∀ C ∈ cycleSets π, partSize C = #C := by
  rw [← min_sum,← full_part π]
  exact sum_eq_sum_iff_of_le fun _ h => min_part h

lemma not_single (ho : 2 < p) (π : Spin p) : #(other π) ≠ 1 := by
  intro h
  obtain ⟨C,hC⟩ := card_eq_one.mp h
  have hn := (mem_filter.mp (show C ∈ other π by rw [hC];exact mem_singleton_self _)).2
  have he := total_zero ho π
  rw [hC,sum_singleton] at he
  exact hn he

lemma twice (ho : 2 < p) : 2*((p-1)/2)=p-1 :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (hp.out.even_sub_one (by omega)))

lemma N_half (ho : 2 < p) : p.choose 2 = p*((p-1)/2) := by
  rw [Nat.choose_two_right]
  conv_lhs =>
    rw [← twice ho,← Nat.mul_assoc,Nat.mul_right_comm,Nat.mul_div_cancel _ (by decide : 0 < 2)]

lemma visible (ho : 2 < p) (h : p.choose 2 < score π + p) :
    2*#(zeroes π) + #(other π) = p-1 ∧ (#(other π) = 0 ∨ #(other π) = 2) := by
  have hc := cost_bound π
  have hh := twice ho
  have hs := not_single ho π
  rw [N_half ho,score] at h
  have h₁ : (p-1)/2 ≤ #(zeroes π) + 1 := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left p (show #(zeroes π)+2 ≤ (p-1)/2 by omega)
    have : #(other π) < p := by omega
    nlinarith
  have h₂ : #(other π) = 0 → #(zeroes π) = (p-1)/2 := by
    intro he
    by_contra! hn
    have hm := Nat.mul_le_mul_left p (show #(zeroes π)+1 ≤ (p-1)/2 by omega)
    nlinarith
  omega

lemma ceiling (ho : 2 < p) (π : Spin p) : score π ≤ p.choose 2 := by
  have hc := cost_bound π
  have hh := twice ho
  have e := Nat.mul_le_mul_left p hc
  have f := Nat.mul_le_mul_right (#(other π)) (show 2 ≤ p by omega)
  rw [score,N_half ho]
  nlinarith

lemma min_nice (h : 2*#(zeroes π) + #(other π) = p-1) : nice π := by
  intro x
  by_cases he : π x = x
  · exact Or.inl he
  have hc := (exact_iff π).mp h _ (cycleSet_mem_cycleSets π x)
  have hx : π x ∈ cycleSet π x :=
    mem_cycleSet.mpr (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
  have hs : ({π x,x} : Finset (Step p)) ⊆ cycleSet π x :=
    insert_subset hx (singleton_subset_iff.mpr (self_mem_cycleSet π x))
  have hu : ({π x,x} : Finset (Step p)) = cycleSet π x := by
    apply eq_of_subset_of_card_le hs
    rw [card_pair he,← hc,partSize]
    split <;> decide
  rw [← hu,card_pair he,partSize] at hc
  have hb : balance {π x,x} = 0 := by split_ifs at hc with e <;> first | exact e | contradiction
  rw [balance,sum_pair he] at hb
  exact Or.inr (Subtype.ext (eq_neg_of_add_eq_zero_left hb))

end Leading
