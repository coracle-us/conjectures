import Migrate.Orbit
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Migrate
open Finset Equiv Trail Pivot
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


def mark (z j : V) (t : Box V) := br (j ≠ z ∧ (z,j) ∈ t.2)
def stamp (p : ℕ) (z : V) (t : Box V) := signP t.1 * br (fixed p z t z)
def black (p : ℕ) (z : V) := ∑ t : Box V, br ((z,z) ∈ t.2) * stamp p z t

lemma unify (p : ℕ) (z j : V) :
    (∑ t, diff p z j t) =
      (∑ t, mark z j t * stamp p z t) - br (j≠z) * black p z := by
  unfold diff
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun D _ => ?_
    change (∑ P : Pack V, br (j ≠ z ∧ (z,j) ∈ D) *
        (signP P * br (fixed p z (P,D) z))) = _
    simp_rw [← as_ind]
    change (∑ P : Pack V, br (j ≠ z ∧ (z,j) ∈ D) *
        (signP P * (br (regular (p-2) D) * ordinary z (P,D)))) =
      ∑ P : Pack V, br (j ≠ z ∧ (z,j) ∈ D) * signP P * br (regular (p-2) D) * changed z j (P,D)
    have h (P : Pack V) : br (j ≠ z ∧ (z,j) ∈ D) * signP P *
        br (regular (p-2) D) * changed z j (P,D) =
        br (j ≠ z ∧ (z,j) ∈ D) *
        (signP P * (br (regular (p-2) D) * changed z j (P,D))) := by ring
    simp_rw [h, mul_left_comm (signP _) (br (regular (p-2) D)),←mul_sum]
    rw [show (∑ P : Pack V, signP P * changed z j (P,D)) =
      ∑ P : Pack V, signP P * ordinary z (P,D) from replace j (rowTest z D)]
  · rw [black,mul_sum]
    refine Fintype.sum_equiv (exchange z j) _ _ fun t => ?_
    rw [stamp,← as_ind]
    change _ = br (j≠z) * (br ((z,z) ∈ newX z j t.2) *
        (signP t.1 * (br (regular (p-2) (newX z j t.2)) * ordinary z (exchange z j t))))
    rw [memX,swap_apply_left,regularX,br_and]
    ring

lemma sum_remove (z : V) (P : V → Prop) [DecidablePred P] :
    (∑ j, br (j ≠ z ∧ P j)) = (#(univ.filter P) : ℤ) - br (P z) := by
  have h (j : V) : br (j ≠ z ∧ P j) = br (P j) - br (j=z) * br (P z) := by
    by_cases e : j=z
    · subst j; simp
    · simp [e]
  simp_rw [h]
  rw [sum_sub_distrib,←sum_mul,count,Fintype.card_subtype]
  have hs : (∑ j, br (j=z)) = 1 := by simpa only [@eq_comm _ z] using sum_br z
  rw [hs,one_mul]

lemma tally (p : ℕ) (z : V) :
   (∑ t, ∑ j, diff p z j t) =
     ((p-2:ℕ):ℤ)*centre p z z - (Fintype.card V : ℤ)*black p z := by
  rw [sum_comm]
  simp_rw [unify]
  rw [sum_sub_distrib,←sum_mul,sum_comm]
  have hne : (∑ j, br (j ≠ z)) = (Fintype.card V : ℤ)-1 := by
    simpa using sum_remove z (fun _ : V => True)
  have hi (t : Box V) : (∑ j, mark z j t * stamp p z t) =
      ((p-2:ℕ):ℤ)*stamp p z t - br ((z,z) ∈ t.2)*stamp p z t := by
    rw [←sum_mul,← sub_mul]
    by_cases h : fixed p z t z
    · rw [show (∑ j, mark z j t) = (row t.2 z : ℤ) - br ((z,z) ∈ t.2) from
             sum_remove z (fun j => (z,j) ∈ t.2),(h.1.1 z).1]
    · simp only [stamp,brF h,mul_zero]
  simp_rw [hi]
  rw [hne,sum_sub_distrib,←mul_sum]
  change _ * centre p z z - black p z - _ = _
  ring

end Migrate
