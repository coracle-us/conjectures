import Trail.Invariants
import Trail.Shuffle
/-! # The rooted cofactor modulo p only sees the commuting permutations -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}

def ground (a : Table (Nodes p)) := (pad ℤ a.2).updateRow none (Pi.single none 1)
def mon (a : Table (Nodes p)) (q : Perm (Nodes p)) : ℤ :=
  (Perm.sign q : ℤ) * ∏ v, ground a v (q v)
def tree (a : Table (Nodes p)) := (pad ℤ a.2).adjugate none none
lemma mon_sum (a : Table (Nodes p)) : tree a = ∑ q, mon a q := by
  rw [tree,Matrix.adjugate_apply,← Matrix.det_transpose,Matrix.det_apply']
  simp [mon,ground]

lemma ground_rot (h : turn g a = a) (v w : Nodes p) :
    ground a (rot g v) (rot g w) = ground a v w := by
  have he := row_move (rot g) a v
  rw [show move (rot g) a = a from h] at he
  have en (u) : rot g u = none ↔ u = none :=
    (rot g).injective.eq_iff (a:=u) (b:=none)
  simp [ground,Matrix.updateRow_apply,Pi.single_apply,pad,mat,en,he,t_mem h]

lemma ground_twist (t : ZMod p) (v w : Nodes p) :
    ground (twist t a) v (fibre t v w) = ground a v w := by
  have he : v = fibre t v w ↔ v = w := by
    conv_lhs => lhs; rw [← fibre_fix t v]
    exact (fibre t v).injective.eq_iff
  by_cases hv : v = none
  · subst v; simp [ground]
  · simp [ground,Matrix.updateRow_apply,hv,pad,mat,he]

lemma mon_rot (h : turn g a = a) (q : Perm (Nodes p)) : mon a (spinPerm g q) = mon a q := by
  have hs : Perm.sign (spinPerm g q) = Perm.sign q := Perm.sign_permCongr _ _
  rw [mon,mon,hs]
  congr 1
  exact (Fintype.prod_equiv (rot g) _ _ (fun v => by rw [spinPerm_at,ground_rot h])).symm

lemma mon_bend (hp : 3 ≤ p) (hg : both g) (t : ZMod p) (q : Perm (Nodes p)) (hq : link g q) :
    mon (twist t a) (bend t q) = mon a q := by
  simp [mon,bend_sign hp,bend_at hg hq,ground_twist]

open Classical in
lemma tree_dvd (h : turn g a = a) :
    (p:ℤ) ∣ tree a - ∑ q ∈ univ.filter (link g), mon a q := by
  rw [mon_sum]
  exact keep_only _ _ (fun t q => mon_rot (turn_scale h t) q)

lemma tree_twist (hp : 3 ≤ p) (hg : both g) (h : turn g a = a) (t : ZMod p) :
    (p:ℤ) ∣ tree (twist t a) - tree a := by
  classical
  have he : ∑ q ∈ univ.filter (link g), mon a q =
      ∑ q ∈ univ.filter (link g), mon (twist t a) q := by
    refine sum_bij' (fun q _ => bend t q) (fun q _ => bend (-t) q)
      (fun q hq => mem_filter.mpr ⟨mem_univ _,bend_link hg (mem_filter.mp hq).2 t⟩)
      (fun q hq => mem_filter.mpr ⟨mem_univ _,bend_link hg (mem_filter.mp hq).2 (-t)⟩)
      (fun q _ => by rw [← bend_add,neg_add_cancel,bend_zero])
      (fun q _ => by rw [← bend_add,add_neg_cancel,bend_zero])
      (fun q hq => (mon_bend hp hg t q (mem_filter.mp hq).2).symm)
  have d := tree_dvd h
  rw [he] at d
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (tree_dvd (t_twist h t)) d

end Trail
