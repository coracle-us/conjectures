import Rect.Intervals
import Rect.Swap

/-!
# Constructing the stack from the overlap matching

Each overlap of size m contributes √(m/a) in its color. Each Gram
diagonal is a sum of the corresponding overlap lengths divided by a.
The matching property handles all off-diagonal entries.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Rect
open Matrix Finset

variable {a b r : ℕ}

def tile (t : Fin r) (i : Fin a) (j : Fin b) : ℂ :=
  if (i.val+j.val)%r = t.val then rootRatio (overlap a b i j) a else 0

def coloring (a b r : ℕ) : Stack a b r := of fun ti j => tile ti.1 ti.2 j

@[simp] theorem tile_real (t : Fin r) (i : Fin a) (j : Fin b) :
    star (tile t i j) = tile t i j := by
  unfold tile
  split <;> simp

theorem tile_support {t : Fin r} {i : Fin a} {j : Fin b} (h : tile t i j ≠ 0) :
    overlap a b i j ≠ 0 ∧ (i.val+j.val)%r = t.val := by
  unfold tile at h
  split at h
  · next he =>
    refine ⟨fun hz => h ?_,he⟩
    rw [hz,root_zero]
  · exact (h rfl).elim

theorem tile_norm (hr : 0 < r) (i : Fin a) (j : Fin b) :
    ∑ t : Fin r, tile t i j * tile t i j = (overlap a b i j:ℂ)/a := by
  let p : Fin r := ⟨(i.val+j.val)%r,Nat.mod_lt _ hr⟩
  rw [sum_eq_single p]
  · simp [tile,p,root_mul]
  · intro t _ hne
    have h : (i.val+j.val)%r ≠ t.val := fun he => hne (Fin.ext he.symm)
    simp [tile,h]
  · simp

theorem tile_row_zero (h : a+b ≤ r*a) (t : Fin r) (i : Fin a)
    {j k : Fin b} (hjk : j ≠ k) : tile t i j * tile t i k = 0 := by
  by_cases hj : tile t i j = 0
  · rw [hj,zero_mul]
  by_cases hk : tile t i k = 0
  · rw [hk,mul_zero]
  obtain ⟨hj',ej⟩ := tile_support hj
  obtain ⟨hk',ek⟩ := tile_support hk
  exact (hjk (Fin.ext (match_row h hj' hk' (ej.trans ek.symm)))).elim

theorem tile_column_zero (h : b+a ≤ r*b) (t : Fin r) {i k : Fin a}
    (hik : i ≠ k) (j : Fin b) : tile t i j * tile t k j = 0 := by
  by_cases hi : tile t i j = 0
  · rw [hi,zero_mul]
  by_cases hk : tile t k j = 0
  · rw [hk,mul_zero]
  obtain ⟨hi',ei⟩ := tile_support hi
  obtain ⟨hk',ek⟩ := tile_support hk
  exact (hik (Fin.ext (match_column h hi' hk' (ei.trans ek.symm)))).elim

theorem coloring_frame (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h₁ : a+b ≤ r*a) (h₂ : b+a ≤ r*b) :
    Frame (coloring a b r) (coloring a b r)ᴴ := by
  constructor
  · ext j k
    simp only [mul_apply,Fintype.sum_prod_type,conjTranspose_apply,coloring,of_apply,
      tile_real,Matrix.one_apply]
    by_cases he : j = k
    · subst k
      rw [if_pos rfl,sum_comm]
      simp_rw [tile_norm hr]
      rw [←Finset.sum_div,←Nat.cast_sum,overlap_column hb,
        div_self (by exact_mod_cast ha.ne')]
    · simp [he,tile_row_zero h₁ _ _ he]
  · ext i k
    simp only [secondMarginal,of_apply,mul_apply,conjTranspose_apply,coloring,
      tile_real,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    by_cases he : i = k
    · subst k
      rw [if_pos rfl,mul_one,sum_comm]
      simp_rw [tile_norm hr]
      rw [←Finset.sum_div,←Nat.cast_sum,overlap_row ha]
    · simp [he,tile_column_zero h₂ _ he]

theorem isometric_bulk (ha : 0 < a) (hab : a ≤ b) (h : a+b ≤ r*a) :
    Isometric a b r := by
  have hr : 0 < r := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_mul] at h
    omega
  have hs : b+a ≤ r*b := by rw [Nat.add_comm]; exact h.trans (Nat.mul_le_mul_left r hab)
  exact ⟨coloring a b r,coloring_frame ha (ha.trans_le hab) hr h hs⟩

end Rect
