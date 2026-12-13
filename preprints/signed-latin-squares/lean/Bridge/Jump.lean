import Bridge.Statement
import Carry.Result
/-! Each jump of T contributes on a half-open integer interval. -/
set_option autoImplicit false
noncomputable section
namespace Bridge
open Finset Carry
open scoped Nat

variable {p r m n k d i : ℕ} [hp : Fact p.Prime]

def weight (p w : ℕ) := 1+padicValNat p w
def heapAt (p r d : ℕ) := ∑ i ∈ range r, T p (i/d)

lemma jumps (p k : ℕ) [Fact p.Prime] :
    T p k = ∑ i ∈ range k, weight p (i+1) := by
  induction k with
  | zero => simp [T,f]
  | succ k ih =>
    rw [sum_range_succ,← ih,T,T,f,f,weight,Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k),Nat.succ_eq_add_one]
    omega

lemma parts (p : ℕ) [Fact p.Prime] (hi : i < r) (hd : 0 < d) :
    T p (i/d) =
      ∑ j ∈ range r, if (j+1)*d ≤ i then weight p (j+1) else 0 := by
  rw [jumps,← sum_filter]
  have h : (range r).filter (fun j => (j+1)*d ≤ i) = range (i/d) := by
    ext j
    rw [mem_filter,mem_range,mem_range,← Nat.le_div_iff_mul_le hd]
    have := Nat.div_le_self i d
    omega
  rw [h]

lemma heap_sum (p r : ℕ) [Fact p.Prime] (hd : 0 < d) :
    heapAt p r d = ∑ j ∈ range r, (r-(j+1)*d)*weight p (j+1) := by
  rw [heapAt,sum_congr rfl (fun i hi => parts p (mem_range.mp hi) hd),sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,show (range r).filter (fun i => (j+1)*d ≤ i) = Ico ((j+1)*d) r by
    ext; simp [and_comm],sum_const,Nat.card_Ico,smul_eq_mul]

lemma energy (p r : ℕ) [Fact p.Prime] :
    profile p r + F p r = V p r := by
  have hF : F p r = heapAt p r p := by simp only [F,heapAt,ft]
  change _ = heapAt p r (p-1)
  rw [hF,heap_sum p r (pp p), heap_sum p r (pt p),profile,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [weight,←add_mul]
  have hv : (j+1)*(p-1)+(j+1)=(j+1)*p := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (pp p)]
  unfold h
  congr 1
  omega

lemma all_units (hp3 : 3 ≤ p) (hr : r ≤ m) :
    opt p m r = V p r := by
  apply opt_plateau
  intro j hj
  have hi := Nat.div_mul_le_self j (p-1)
  have hj2 := Nat.mul_le_mul_left (j/(p-1)) (show 2 ≤ p-1 by omega)
  have hf := padicValNat_factorial_le p (j/(p-1))
  unfold T f
  omega

theorem common (hp3 : 3 ≤ p) (hm : 0 < m) (hr : r ≤ m) (z : ℕ) :
    (∀ M : ArrayExp m, (p:ℤ)^z ∣ signed r M) ↔ z ≤ profile p r := by
  change (∀ M : Ladder.Board m, (p:ℤ)^z ∣ Ladder.divided r M) ↔ _
  rw [exact_opt hm,all_units hp3 hr,← energy]
  omega

theorem count : Profile := by
  intro p r m hp hp3 hm hr
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨(common hp3 hm hr _).mpr le_rfl,?_⟩
  by_contra! h
  have := (common hp3 hm hr _).mp h
  omega

end Bridge
