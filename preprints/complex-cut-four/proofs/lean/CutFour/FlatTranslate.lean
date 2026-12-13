import CutFour.FlatLength

/-! # The obstruction inside any higher moment matrix

The first moments have order x, y, z, 1. Translating the six labels by the exponent
of x gives x², xy, xz, x, y, z. Equality on equal differences identifies this
translated block with a paired lift, including its forced rank.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutFlat
open CutShort (I)
open scoped Matrix ComplexOrder
noncomputable section

abbrev Q (m : ℕ) := {p : Fin 3 → ℕ // ∑ i, p i ≤ m}

scoped instance pointFintype (m : ℕ) : Fintype (Q m) :=
  Fintype.ofInjective (fun p : Q m ↦ fun i : Fin 3 ↦
    (⟨p.val i, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (f := p.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      p.property)⟩ : Fin (m + 1)))
    (fun _ _ h ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i)))

def axis (i j : Fin 3) : ℕ := if i = j then 1 else 0

private theorem axis_sum (i : Fin 3) : ∑ j, axis i j = 1 := by simp [axis]

variable {m : ℕ}

def first (hm : 2 ≤ m) (i : Fin 4) : Q m :=
  ⟨![axis 0,axis 1,axis 2,0] i, by
    fin_cases i <;> simp [axis_sum] <;> omega⟩

def shifted (hm : 2 ≤ m) (p : I 3) : Q m :=
  ⟨fun k ↦ axis p.2 k + if p.1 then 0 else axis 0 k, by
    rcases p with ⟨a,i⟩
    cases a <;> simp [Finset.sum_add_distrib, axis_sum] <;> omega⟩

theorem shift_pick (hm : 2 ≤ m) (i : Fin 4) (k : Fin 3) :
    (shifted hm (pick i)).val k = (first hm i).val k + axis 0 k := by
  fin_cases i <;> simp [pick, first, shifted]

def Difference (M : Matrix (Q m) (Q m) ℂ) : Prop :=
  ∀ p q r s : Q m, (∀ i, (p.val i : ℤ) - q.val i = (r.val i : ℤ) - s.val i) →
    M p q = M r s

variable {M : Matrix (Q m) (Q m) ℂ}

theorem shifted_lift (hm : 2 ≤ m) (hp : M.PosSemidef) (hd : Difference M)
    (hx : M.submatrix (first hm) (first hm) = X) :
    Lifts (M.submatrix (shifted hm) (shifted hm)) := by
  refine ⟨hp.submatrix _, ⟨?_,?_,?_⟩, ?_⟩
  · intro p
    have he : M (first hm 0) (first hm 0) = 1 :=
      (congrArg (fun S : Matrix (Fin 4) (Fin 4) ℂ ↦ S 0 0) hx).trans (X_diag 0)
    exact (hd _ _ (first hm 0) (first hm 0) (fun _ ↦ by simp)).trans he
  · intro i j
    apply hd
    intro k
    simp [shifted]
  · intro i j
    apply hd
    intro k
    simp [shifted]
  · rw [← hx]
    ext i j
    apply hd
    intro k
    rw [shift_pick, shift_pick]
    omega

theorem shifted_rank (hm : 2 ≤ m) (hp : M.PosSemidef) (hd : Difference M)
    (hx : M.submatrix (first hm) (first hm) = X) :
    (M.submatrix (shifted hm) (shifted hm)).rank = 4 := by
  obtain ⟨hp',ht,hx'⟩ := shifted_lift hm hp hd hx
  exact lift_rank hp' ht hx'

theorem extension_rank_ge (hm : 2 ≤ m) (hp : M.PosSemidef) (hd : Difference M)
    (hx : M.submatrix (first hm) (first hm) = X) : 4 ≤ M.rank := by
  rw [← shifted_rank hm hp hd hx]
  exact M.rank_submatrix_le _ _

theorem extension_not_flat (hm : 2 ≤ m) (hp : M.PosSemidef) (hd : Difference M)
    (hx : M.submatrix (first hm) (first hm) = X) : X.rank < M.rank := by
  rw [X_rank]
  exact extension_rank_ge hm hp hd hx

end
end CutFlat
