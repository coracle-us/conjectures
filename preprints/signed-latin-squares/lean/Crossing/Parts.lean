import Crossing.Zero
import Crossing.Statement
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Crossing
open Finset Equiv Pivot
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}

open CrossingSheet

def mix (p : ℕ) (w : Cut N) :=
   allowed (p-2) w.1 ∧ PivotSheet.bit w.1 = 0 ∧
     pattern w.1 w.2.1 w.2.2 ∧ crossing w.1 w.2.1 w.2.2 = 2

def score (p : ℕ) (w : Cut N) := sgn w.1 * br (mix p w)
def before (p : ℕ) := ∑ w : Cut (2*p+1), score p w

lemma per_site (p : ℕ) (t : Packet N) (i j : Fin N) :
  score p (t,i,j) + raw p 0 2 (t,i,j) =
    sgn t * br (allowed (p-2) t ∧ PivotSheet.bit t = 0) *
      br (i ≠ 0 ∧ (i,0) ∈ t.2) * br (j ≠ 0 ∧ crossing t i j = 2) := by
  by_cases h : (0,j) ∈ t.2 <;>
     simp [score,mix,raw,good,pattern,marked,br_and,h] <;> ring

lemma four_sites (t : Packet N) (i : Fin N) (ha : allowed d t) (hi : i ≠ 0) :
    (∑ j, br (j ≠ 0 ∧ crossing t i j = 2)) = 4 := by
  classical
  have he : univ.filter (fun j => j ≠ 0 ∧ crossing t i j = 2) =
      univ.image (fun k => t.1 k i) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,cross_marks,mem_image]
    exact and_iff_right_of_imp fun ⟨k,e⟩ hn =>
      hi ((t.1 k).injective (e.trans (hn.trans (ha.2.1 k).symm)))
  rw [count,Fintype.card_subtype,he,card_image_of_injective _ (ha.2.2 i hi).1]
  simp

lemma per_packet (p : ℕ) (t : Packet N) :
    (∑ i, ∑ j, (score p (t,i,j) + raw p 0 2 (t,i,j))) =
       sgn t * br (allowed (p-2) t ∧ PivotSheet.bit t = 0) * ((p-2:ℕ):ℤ) * 4 := by
  simp_rw [per_site,←mul_sum]
  by_cases h : allowed (p-2) t ∧ PivotSheet.bit t = 0
  · have ht (i : Fin N) :
        br (i ≠ 0 ∧ (i,0) ∈ t.2) * (∑ j, br (j ≠ 0 ∧ crossing t i j = 2)) =
        br (i ≠ 0 ∧ (i,0) ∈ t.2) * 4 := by
      by_cases hi : i=0
      · simp [hi]
      · rw [four_sites t i h.1 hi]
    have h0 : (0,0) ∉ t.2 := by
      intro he
      have he' := h.2
      simp [PivotSheet.bit,he] at he'
    have hx := Migrate.sum_remove (0 : Fin N) (fun i => (i,0) ∈ t.2)
    rw [brF h0,sub_zero,(h.1.1 0).2] at hx
    simp only [mul_assoc,←mul_sum,ht,←sum_mul,hx]
  · simp only [brF h,mul_zero,zero_mul,sum_const_zero]

lemma sum_before (p : ℕ) :
    before p + crossSum p 0 2 = smallK p 0 * ((p-2:ℕ):ℤ) * 4 := by
  rw [before,crossSum,←sum_add_distrib,Fintype.sum_prod_type,smallK,sum_mul,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  exact per_packet p t

end Crossing
