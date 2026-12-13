import Socle.Block
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}


def Interlace (t : ℕ) (X : Grid m) : Prop :=
  ∀ (a b : Fin m), a < b → ∀ j : Fin m,
    pref X b j.val + min (X b j) (t-X a j) ≤ pref X a j.val

abbrev Tile (m t : ℕ) := Fin m → Fin m → Grid t

def joined (B : Tile m t) : Grid (m*t) := fun i j =>
  B (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

lemma joined_at (B : Tile m t) (i j : Fin m) (a b : Fin t) :
    joined B (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) = B i j a b := by simp [joined]

variable {X : Grid m} {B : Tile m t}

lemma joined_area (hb : ∀ i j, Regular (X i j) (B i j)) :
    area (joined B) = t*area X := by
  rw [area,←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,area,mul_sum]
  apply sum_congr rfl
  intro a _
  have he (i : Fin t) : ∑ l, joined B (finProdFinEquiv (a,i)) l = ∑ j, X a j := by
    rw [←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
    simp only [joined_at,fun j => (hb a j).row i]
  simp only [he,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]

lemma block_first {a b : Fin m} (hab : a < b) (i j : Fin t) :
    (finProdFinEquiv (a,i)).val < (finProdFinEquiv (b,j)).val := by
  simp only [finProdFinEquiv_apply_val]
  have hh := Nat.mul_le_mul_left t (show a.val+1 ≤ b.val by omega)
  rw [mul_add,mul_one] at hh
  omega

lemma joined_pref (hb : ∀ i j, Regular (X i j) (B i j))
    (a b : Fin m) (i j : Fin t) :
    pref (joined B) (finProdFinEquiv (a,i)) (finProdFinEquiv (b,j)).val =
      pref X a b.val + pref (B a b) i j.val := by
  rw [pref,←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  conv => rhs; rhs; rw [show pref (B a b) i j.val =
    ∑ c : Fin m, if b = c then pref (B a c) i j.val else 0 from by simp]
  rw [pref,←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  simp only [joined_at]
  rcases lt_trichotomy c b with lt|eq|gt
  · simp only [fun l => block_first lt l j,ite_true,ite_eq_left (show c.val < b.val from lt),
      ite_eq_right (ne_of_gt lt),add_zero,(hb a c).row]
  · subst c
    simp [finProdFinEquiv_apply_val,pref]
  · simp only [fun l => not_lt_of_gt (block_first gt j l),ite_false,
      ite_eq_right (show ¬ c.val < b.val by omega),ite_eq_right (ne_of_lt gt),sum_const_zero,add_zero]

lemma part_bound {Y Z : Grid t} {x y : ℕ} (hx : Regular x Y) (hy : Regular y Z)
    (a b j : Fin t) :
    pref Z b j.val ≤ pref Y a j.val + min y (t-x) := by
  have h1 := pref_monotone Z b (show j.val ≤ t by omega)
  rw [pref_full hy b le_rfl] at h1
  have h2 := pref_slope hx a j.val t
  rw [pref_full hx a le_rfl] at h2
  have h3 := pref_slope hy b 0 j.val
  rw [pref_zero] at h3
  omega

lemma inter_order (hr : Interlace t X) (hb : ∀ i j, Regular (X i j) (B i j))
    (ho : ∀ i j, Ordered (B i j)) : Ordered (joined B) := by
  intro a b hab s
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b,l⟩,rfl⟩ := finProdFinEquiv.surjective b
  have hab' : a ≤ b := le_of_not_gt (fun h => (block_first h l i).not_ge hab)
  by_cases hs : s < m*t
  · obtain ⟨⟨c,j⟩,he⟩ := finProdFinEquiv.surjective (⟨s,hs⟩ : Fin (m*t))
    have he' : s = (finProdFinEquiv (c,j)).val := by rw [he]
    rw [he',joined_pref hb,joined_pref hb]
    rcases hab'.eq_or_lt with rfl|hlt
    · have hil : i ≤ l := by simpa only [Fin.le_def,finProdFinEquiv_apply_val,Nat.add_le_add_iff_right] using hab
      exact Nat.add_le_add_left (ho a c i l hil _) _
    have hgap := hr a b hlt c
    have hp := part_bound (hb a c) (hb b c) i l j
    omega
  · have he (u : Fin m) (v : Fin t) :
        pref (joined B) (finProdFinEquiv (u,v)) s = ∑ c, X u c := by
      rw [pref,←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
      simp only [fun z : Fin (m*t) => lt_of_lt_of_le z.isLt (not_lt.mp hs),ite_true,
        joined_at,fun j => (hb u j).row v]
    rw [he,he]
    rcases hab'.eq_or_lt with e|hlt
    · rw [e]
    have ht : 0 < m := by omega
    let c : Fin m := ⟨m-1,by omega⟩
    have hp := hr a b hlt c
    have he' (u : Fin m) : ∑ j, X u j = pref X u c.val + X u c := by
      have hh := pref_succ X u c.isLt
      rw [show c.val+1=m from by change m-1+1=m; omega] at hh
      simpa [pref] using hh
    have hl : X b c ≤ t := by
      rw [←(hb b c).row l]
      simpa using sum_le_sum (s:=univ) (fun j _ => (hb b c).small l j)
    rw [he',he']
    omega
end Socle
