import Ladder.Orbit
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}

abbrev Rates (m : ℕ) := Fin m → ℕ

def slots (N : Rates m) := ∑ i, N i
def size (N : Rates m) := ∑ i, (i.val+1) * N i
def width (d m : ℕ) := (d+m-1)/m
def load (m t d : ℕ) : Rates m := fun i => min t (width d m-i.val*t)

lemma telescope (m t h : ℕ) :
    (∑ i ∈ range m, min t (h-i*t)) + (h-m*t) = h := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,Nat.succ_mul]; omega

lemma count_load (hm : 0 < m) (hd : d ≤ m*m*t) :
    slots (load m t d) = width d m ∧
    d ≤ m*slots (load m t d) := by
  have hl : width d m ≤ m*t := by
    rw [width, Nat.div_le_iff_le_mul_add_pred hm]
    rw [←mul_assoc]
    omega
  have he : slots (load m t d) = width d m := by
    have hh := telescope m t (width d m)
    rw [Nat.sub_eq_zero_of_le hl,add_zero] at hh
    simp only [slots,load,←Fin.sum_univ_eq_sum_range] at *
    exact hh
  refine ⟨he,?_⟩
  rw [he,width]
  have := Nat.mod_add_div (d+m-1) m
  have := Nat.mod_lt (d+m-1) hm
  omega

lemma fill_le (ht : 0 < t) {X : Grid m} (hx : ∀ i j, X i j ≤ t)
    (hr : Interlace t X) (hc : Interlace t (tr X)) {a b : Fin m}
    (k : Fin m) (hk : a.val+b.val = k.val) :
    load m t (area X) k ≤ X a b := by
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

  have hbound := corner hu (inter_order hr hY h1) hv (finProdFinEquiv (a,z))
  let l := load m t (area X) k
  have hl : l ≤ t := min_le_left _ _
  have hn : ∀ j : Fin t, j.val < l → B a b z j = 1 := by
    intro j hj
    have hj' : k.val*t+j.val < width (area X) m := by
      unfold l load at hj
      omega
    have hm : 0 < m := by omega
    have hstep := (Nat.lt_div_iff_mul_lt hm).mp (show k.val*t+j.val <
      (area X + m-1)/m from hj')
    have hw : (k.val*t+j.val)*m < area X := by omega
    have he := hbound (finProdFinEquiv (b,j))
    rw [joined_at] at he
    apply he
    rw [joined_area hY]
    simp only [finProdFinEquiv_apply_val,z,zero_add]
    rw [←hk] at hw
    convert Nat.mul_lt_mul_of_pos_left hw ht using 1
    ring
  rw [←(hY a b).row z]
  have he : (∑ j : Fin t, if j.val < l then 1 else 0 : ℕ) = l := by
    rw [←sum_filter,Finset.sum_const,smul_eq_mul,mul_one,cut_size hl]
  refine he.symm.le.trans ?_
  exact sum_le_sum fun j _ => by split <;> [rw [hn j ‹_›];exact Nat.zero_le _]
end Ladder
