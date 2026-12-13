import Socle.Expand
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}

variable {X : Grid m}

theorem positive (ht : 0 < t) (hx : ∀ i j, X i j ≤ t)
    (hr : Interlace t X) (hc : Interlace t (tr X)) {a b : Fin m}
    (hab : (a.val+b.val)*m*t < area X) : 0 < X a b := by
  have hs (i j : Fin m) : ∃ Y : Grid t, Regular (X i j) Y ∧ Ordered Y ∧ Ordered (tr Y) :=
    block_exists (hx i j)
  choose B hY h1 h2 using hs
  have hu : Binary (joined B) := by
    intro i j
    obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨b,j⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [joined_at]
    exact (hY a b).small i j
  have hv : Ordered (tr (joined B)) :=
    inter_order (B:=fun i j => tr (B j i)) hc (fun i j => (hY j i).flip)
      (fun i j => h2 j i)
  let z : Fin t := ⟨0,ht⟩
  have he := corner hu (inter_order hr hY h1) hv
    (finProdFinEquiv (a,z)) (finProdFinEquiv (b,z))
  have hw : B a b z z = 1 := by
    rw [joined_at] at he
    apply he
    rw [joined_area hY]
    simp only [finProdFinEquiv_apply_val,z,zero_add]
    convert Nat.mul_lt_mul_of_pos_left hab ht using 1
    ring
  rw [←(hY a b).row z]
  exact lt_of_lt_of_le (show 0 < B a b z z by omega)
    (single_le_sum (f:=B a b z) (s:=univ) (fun _ _ => Nat.zero_le _) (mem_univ _))

end Socle
