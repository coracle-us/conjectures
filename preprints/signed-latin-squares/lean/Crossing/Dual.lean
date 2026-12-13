import Crossing.Orbit
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Crossing
open Finset Equiv Trail Pivot Migrate
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


lemma column_total (p : ℕ) (z j : V) (D : Edges V) :
  (∑ P : Pack V, gap p z j (P,D)) =
    ∑ P : Pack V, (stamp p z (P,D) - stamp p z (exchange z j (P,D))) := by
  have he (P : Pack V) :
     gap p z j (P,D) = br (regular (p-2) D) * (signP P * changed z j (P,D)) -
                         stamp p z (exchange z j (P,D)) := by
    rw [gap,stamp,← as_ind]
    change signP P * br (regular (p-2) D) * _ =
       _ - signP P * (br (regular (p-2) (newX z j D)) * _)
    rw [regularX]
    ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum]
  rw [show (∑ P : Pack V, signP P * changed z j (P,D)) =
      ∑ P : Pack V, signP P * ordinary z (P,D) from replace j (rowTest z D)]
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun P _ => ?_
  rw [stamp,← as_ind]
  dsimp only
  ring

lemma pair_sum (p : ℕ) (z j : V) (w : Edges V → ℤ) :
    (∑ t : Box V, w t.2 * gap p z j t) =
      ∑ t : Box V, (w t.2 - w (newX z j t.2)) * stamp p z t := by
  calc
    _ = ∑ t : Box V, w t.2 * (stamp p z t - stamp p z (exchange z j t)) := by
       rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
       symm
       rw [sum_comm]
       refine sum_congr rfl fun D _ => ?_
       simp only [←mul_sum,column_total]
    _ = _ := by
       simp_rw [mul_sub,sub_mul]
       rw [sum_sub_distrib,sum_sub_distrib]
       congr 1
       refine Fintype.sum_equiv (exchange z j) _ _ fun t => ?_
       have e : newX z j (newX z j t.2) = t.2 := by
         ext ⟨x,y⟩
         simp
       change _ = w (newX z j (newX z j t.2)) * _
       rw [e]

theorem duality [Fact p.Prime] (hp : 5 ≤ p) (w : Nodes p → Edges (Nodes p) → ℤ)
    (h0 : ∀ D, w none D = 0)
    (hw : ∀ g : H p, ∀ t : Box (Nodes p), ∀ j, w (rot g.2 j) (Pivot.spin g t).2 = w j t.2) :
    (p:ℤ)^5 ∣ ∑ j, ∑ t : Box (Nodes p), (w j t.2 - w j (newX none j t.2)) * stamp p none t := by
  have h := sum_weighted hp w h0 hw
  rw [sum_comm] at h
  simp_rw [pair_sum] at h
  exact h

end Crossing
