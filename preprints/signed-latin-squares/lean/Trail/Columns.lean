import Trail.Residual
/-! # Removing the choice of the first marked matching -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} {a : Table V}


def permuteCols (m : Perm V) : Table V ≃ Table V :=
  (Equiv.piCongrRight fun _ : Fin 2 => Equiv.mulLeft m).prodCongr
    ((Equiv.refl V).prodCongr m).finsetCongr

omit [Fintype V] [DecidableEq V] in
@[simp] lemma entry_cols (m : Perm V) (a : Table V) (k : Fin 2) (v : V) :
    (permuteCols m a).1 k v = m (a.1 k v) := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] lemma col_at (m : Perm V) (a : Table V) (v w : V) :
    (v,m w) ∈ (permuteCols m a).2 ↔ (v,w) ∈ a.2 := by
  let e := (Equiv.refl V).prodCongr m
  change e.toEmbedding (v,w) ∈ a.2.map e.toEmbedding ↔ _
  rw [mem_map']

@[simp] lemma match_cols (m : Perm V) (a : Table V) (v : V) :
    row (permuteCols m a).2 v = row a.2 v := by
  rw [row,row,card_filter,card_filter]
  exact (Fintype.sum_equiv m _ _ fun _ => by simp).symm

lemma signed_cols (m : Perm V) (a : Table V) (q : Perm V) :
    signed4 m (permuteCols m a) (m*q) = signed4 1 a q := by
  have he (k) : (permuteCols m a).1 k = m * a.1 k := rfl
  have e : (Perm.sign m : ℤ) * (Perm.sign m : ℤ) = 1 := by
    rw [← Units.val_mul,Int.units_mul_self];rfl
  simp only [signed4,pairSign,Fin.prod_univ_two,he,Perm.sign_mul,Units.val_mul,map_one,
    Units.val_one,one_mul]
  linear_combination ((Perm.sign (a.1 0) : ℤ) * (Perm.sign (a.1 1) : ℤ) *
    (Perm.sign q : ℤ) * ((Perm.sign m : ℤ) ^ 2+1)) * e

lemma filling_cols (d : ℕ) (m : Perm V) (a : Table V) (q : Perm V) :
    filling d m (permuteCols m a) (m*q) ↔ filling d 1 a q := by
  have he (v) : col (permuteCols m a).2 (m v) = col a.2 v := by simp [col]
  have he' : (∀ v, row (permuteCols m a).2 v = d ∧ col (permuteCols m a).2 v = d) ↔
      (∀ v, row a.2 v = d ∧ col a.2 v = d) := by
    simp only [match_cols,forall_and]
    rw [← m.forall_congr_right (q:=fun v => col (permuteCols m a).2 v = d)]
    simp only [he]
  rw [filling,filling,he']
  apply and_congr _ (and_congr _ Iff.rfl)
  · simp
  · apply forall_congr'
    intro v
    rw [← m.forall_congr_right]
    simp

lemma group_invariant (d : ℕ) (m : Perm V) :
    groupSum d m = groupSum d (1 : Perm V) := by
  classical
  symm
  refine Fintype.sum_equiv ((permuteCols m).prodCongr (Equiv.mulLeft m)) _ _ ?_
  rintro ⟨a,q⟩
  simp [filling_cols,signed_cols]

open Classical in
theorem four_formula (hc : Fintype.card V = 2*p+1) (hp : 2 ≤ p) :
    four V (p-2) = ((2*p+1)! : ℤ) * ∑ a ∈ univ.filter (@good V _ _), target p a := by
  classical
  unfold four
  rw [sum_congr rfl (show ∀ m ∈ (univ : Finset (Perm V)), groupSum (p-2) m = _ from
    fun m _ => (group_invariant _ m).trans (group_one hc hp))]
  rw [sum_const,card_univ,Fintype.card_perm,hc,nsmul_eq_mul]

end Trail
