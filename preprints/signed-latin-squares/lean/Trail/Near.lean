import Trail.Ground
/-! # Congruence of the weights under a shift in a single direction -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}

lemma root_expansion (ha : good a) (hr : occ a.1 none = 0) (he : 0 < row a.2 none) :
    err p a = (p:ℤ)*(unit a * tree a * ∏ i, bill a i) := by
  have hn : ¬plain p a := fun hu => absurd (hr.symm.trans (hu none).1) (by decide)
  rw [irregular hn,mass_eq ha he]; rfl

lemma twist_err (hp : 3 ≤ p) (hg : both g) (h : turn g a = a) (ha : good a)
    (hl : ¬(p:ℤ)^3 ∣ err p a) (t : ZMod p) : (p:ℤ)^3 ∣ err p (twist t a) - err p a := by
  have hr := t_root hg h
  have he := root_live hr hl
  have hi : ¬normal p a none := fun hu => absurd (hr.symm.trans hu.1) (by decide)
  have hb : (p:ℤ) ∣ ∏ i, bill a i := (bill_bad size (by omega) hi).trans
    (dvd_prod_of_mem _ (mem_univ _))
  have ht := good_twist hg h ha t
  rw [root_expansion ht (t_root hg (t_twist h t)) (by rwa [row_twist]),
    root_expansion ha hr he,unit_twist hp hg h]
  simp_rw [bill_twist hg h]
  rw [← mul_sub,← sub_mul,← mul_sub,pow_succ',sq]
  exact mul_dvd_mul dvd_rfl (mul_dvd_mul (dvd_mul_of_dvd_right (tree_twist hp hg h t) _) hb)

lemma twist_low (hp : 3 ≤ p) (hg : both g) (h : turn g a = a) (ha : good a)
    (hl : ¬(p:ℤ)^3 ∣ err p a) (t : ZMod p) : ¬(p:ℤ)^3 ∣ err p (twist t a) := by
  intro he
  exact hl ((dvd_sub_right he).mp (twist_err hp hg h ha hl t))

lemma near_sum (hp : 3 ≤ p) (hg : both g) (h : turn g a = a) (ha : good a)
    (hl : ¬(p:ℤ)^3 ∣ err p a) : (p:ℤ)^3 ∣ ∑ t : ZMod p, err p (twist t a) := by
  have hc : (p:ℤ)^3 ∣ ∑ _ : ZMod p, err p a := by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,pow_succ']
    exact mul_dvd_mul dvd_rfl (base_dvd size ha)
  rw [← dvd_sub_left hc,← sum_sub_distrib]
  exact dvd_sum fun t _ => twist_err hp hg h ha hl t

end Trail
