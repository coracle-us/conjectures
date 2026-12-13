import Trail.FirstMark
import Rotation.EulerFactor
/-! # Tables for the derivative at −1 -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

abbrev Edges (V : Type) := Finset (V × V)
abbrev Pair (V : Type) := Fin 2 → Perm V
abbrev Table (V : Type) := Pair V × Edges V
variable {V : Type} [Fintype V] [DecidableEq V]

def net (D : Edges V) : Multidigraph V D := ⟨fun e => e.val.1,fun e => e.val.2⟩
def row (D : Edges V) (v : V) := #(univ.filter (fun w => (v,w) ∈ D))
def col (D : Edges V) (v : V) := #(univ.filter (fun w => (w,v) ∈ D))
def occ (P : Pair V) (v : V) := #(univ.filter (fun k => P k v ≠ v))
def side (P : Pair V) : Edges V := univ.filter fun e => e.1 ≠ e.2 ∧ ∃ k, P k e.1 = e.2

def separate (P : Pair V) : Prop := ∀ i j, i ≠ j → ∀ v, P i v ≠ v → P i v ≠ P j v
def fits (P : Pair V) (D : Edges V) : Prop :=
  ∀ i j, (i,j) ∈ D → i ≠ j ∧ ∀ c, P c i ≠ j
def good (a : Table V) : Prop :=
  separate a.1 ∧ fits a.1 a.2 ∧ IsEulerianArcSet a.2

def mass (a : Table V) : ℤ :=
  (-1) ^ #(side a.1) * pairSign a.1 * (net a.2).numEulerianCircuits *
    ∏ i, ((Fintype.card V - (occ a.1 i + row a.2 i))! : ℤ)

def normal (p : ℕ) (a : Table V) (v : V) : Prop := occ a.1 v = 2 ∧ row a.2 v = p

open Classical in
def total (V : Type) [Fintype V] [DecidableEq V] : ℤ :=
  ∑ a ∈ univ.filter (@good V _ _), mass a

lemma net_out (D : Edges V) (v : V) :
    (net D).outDeg v = row D v := by
  unfold outDeg row
  refine card_bij (fun e _ => e.val.2) ?_ ?_ ?_
  · intro e he
    have h : e.val.1 = v := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,h ▸ e.property⟩
  · intro a ha b hb h
    exact Subtype.ext (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h)
  · intro j hj
    exact ⟨⟨(v,j),(mem_filter.mp hj).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

lemma net_in (D : Edges V) (v : V) : (net D).inDeg v = col D v := by
  unfold inDeg col
  refine card_bij (fun e _ => e.val.1) ?_ ?_ ?_
  · intro e he
    have h : e.val.2 = v := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,h ▸ e.property⟩
  · intro a ha b hb h
    exact Subtype.ext (Prod.ext h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  · intro i hi
    exact ⟨⟨(i,v),(mem_filter.mp hi).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

lemma flow_net (D : Edges V) : (net D).IsEulerian ↔ IsEulerianArcSet D := by
  simp only [IsEulerian,net_in,net_out,IsEulerianArcSet,row,col,eq_comm]

lemma mass_bad (P : Pair V) (D : Edges V) (h : ¬IsEulerianArcSet D) : mass (P,D) = 0 := by
  have e : (net D).numEulerianCircuits = 0 := by
    by_contra he
    exact h ((flow_net D).mp (Rotation.has_balance _ he))
  simp [mass,e]

open Classical in
lemma sum_tables (V : Type) [Fintype V] [DecidableEq V] :
    total V = ∑ P ∈ univ.filter (@separate V), ∑ D ∈ univ.filter (fits P), mass (P,D) := by
  classical
  unfold total
  rw [sum_filter,Fintype.sum_prod_type,sum_filter]
  refine sum_congr rfl fun P _ => ?_
  split
  next hp =>
    rw [sum_filter]
    refine sum_congr rfl fun D _ => ?_
    by_cases h : IsEulerianArcSet D
    · simp [good,hp,h]
    · simp [good,h,mass_bad P D h]
  next hp => simp [good,hp]

end Trail
