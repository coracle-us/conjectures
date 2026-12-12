import Energy
import Mathlib.Combinatorics.Matroid.Dual
/-! Matroid bases and the four cells in the two marked coordinates. -/
open Finset
noncomputable section
namespace Corr
variable {α : Type*} [DecidableEq α]

structure Pair (α : Type*) where
  M : Matroid α
  e : α
  f : α
  ne : e ≠ f

namespace Pair
variable (d : Pair α)

def flip : Pair α := ⟨d.M,d.f,d.e,d.ne.symm⟩

def Base (A : Finset α) : Prop := d.M.IsBase (A : Set α)
def Clean (A : Finset α) : Prop := d.e ∉ A ∧ d.f ∉ A

variable {d} {A B : Finset α} {x y : α}
lemma Base.exchange (ha : d.Base A) (hb : d.Base B) (hx : x ∈ A) (hx' : x ∉ B) :
    ∃ y ∈ B, y ∉ A ∧ d.Base (insert y (A.erase x)) := by
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := Matroid.IsBase.exchange_mem ha hb (e := x) hx hx'
  exact ⟨y,hy,hy',by simpa only [Base, coe_insert, coe_erase] using he⟩

lemma Base.into (ha : d.Base A) (hb : d.Base B) (hy : y ∈ B) (hy' : y ∉ A) :
    ∃ x ∈ A, x ∉ B ∧ d.Base (insert y (A.erase x)) := by
  have ha' := Matroid.IsBase.compl_isBase_dual ha
  have hb' := Matroid.IsBase.compl_isBase_dual hb
  have hey : y ∈ d.M.E := Matroid.IsBase.subset_ground hb hy
  obtain ⟨x,⟨⟨hxE,hx'⟩,hx⟩,he⟩ :=
    ha'.exchange_mem hb' (e := y) ⟨hey,hy'⟩ (by simp [hy])
  have hxA : x ∈ A := by
    by_contra h
    exact hx ⟨hxE,h⟩
  refine ⟨x,hxA,hx',?_⟩
  have h := (Matroid.dual_isBase_iff'.mp he).1
  have heq : d.M.E \ insert x ((d.M.E \ (A:Set α)) \ {y}) =
      (↑(insert y (A.erase x)) : Set α) := by
    have has : ∀ z ∈ A, z ∈ d.M.E := fun _ h => Matroid.IsBase.subset_ground ha h
    ext z
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,mem_coe,mem_insert,mem_erase]
    grind
  rw [heq] at h
  exact h

omit [DecidableEq α] in
lemma Base.eqcard (ha : d.Base A) (hb : d.Base B) : A.card = B.card := by
  simpa only [Set.ncard_coe_finset] using Matroid.IsBase.ncard_eq_ncard_of_isBase ha hb

variable [Fintype α] (d)
open scoped Classical in
def I := univ.filter (fun a : Finset α => d.Clean a ∧ d.Base (insert d.e (insert d.f a)))
open scoped Classical in
def S := univ.filter (fun a : Finset α => d.Clean a ∧ d.Base a)
open scoped Classical in
def P := univ.filter (fun a : Finset α => d.Clean a ∧ d.Base (insert d.e a))
open scoped Classical in
def Q := univ.filter (fun a : Finset α => d.Clean a ∧ d.Base (insert d.f a))

def C (i : Finset α) := d.Q.filter fun B => i ⊆ B
def D (j : Finset α) := d.Q.filter fun B => B ⊆ j

variable {d}
@[simp] lemma memI : A ∈ d.I ↔ d.Clean A ∧ d.Base (insert d.e (insert d.f A)) := by
  simp [I]
omit [DecidableEq α] in
@[simp] lemma memS : A ∈ d.S ↔ d.Clean A ∧ d.Base A := by simp [S]
@[simp] lemma memP : A ∈ d.P ↔ d.Clean A ∧ d.Base (insert d.e A) := by simp [P]
@[simp] lemma memQ : A ∈ d.Q ↔ d.Clean A ∧ d.Base (insert d.f A) := by simp [Q]
lemma memC : B ∈ d.C A ↔ B ∈ d.Q ∧ A ⊆ B := mem_filter
lemma memD : B ∈ d.D A ↔ B ∈ d.Q ∧ B ⊆ A := mem_filter

lemma flip_I (d : Pair α) : d.flip.I = d.I := by
  ext a
  simp only [memI, flip, Clean, Base]
  rw [insert_comm d.f]; tauto
omit [DecidableEq α] in
lemma flip_S (d : Pair α) : d.flip.S = d.S := by
  ext a
  simp only [memS, flip, Clean, Base]
  tauto
lemma flip_P (d : Pair α) : d.flip.P = d.Q := by
  ext a
  simp only [memP, memQ, flip, Clean, Base]
  tauto
lemma flip_Q (d : Pair α) : d.flip.Q = d.P := by
  ext a
  simp only [memP, memQ, flip, Clean, Base]
  tauto

lemma iq (hi : A ∈ d.I) (hq : B ∈ d.Q) : A.card+1=B.card := by
  obtain ⟨⟨he,hf⟩,hb⟩ := memI.mp hi
  obtain ⟨⟨_,h'⟩,hb'⟩ := memQ.mp hq
  have h := hb.eqcard hb'
  rw [card_insert_of_notMem (by simp [d.ne,he]),card_insert_of_notMem hf,card_insert_of_notMem h'] at h
  omega

lemma qs (hq : A ∈ d.Q) (hs : B ∈ d.S) : A.card+1=B.card := by
  obtain ⟨⟨_,hf⟩,hb⟩ := memQ.mp hq
  simpa only [card_insert_of_notMem hf] using hb.eqcard (memS.mp hs).2

lemma ip (hi : A ∈ d.I) (hp : B ∈ d.P) : A.card+1=B.card :=
  iq (d:=d.flip) (by rwa [flip_I]) (by rwa [flip_Q])
lemma ps (hp : A ∈ d.P) (hs : B ∈ d.S) : A.card+1=B.card :=
  qs (d:=d.flip) (by rwa [flip_Q]) (by rwa [flip_S])
lemma qq (ha : A ∈ d.Q) (hb : B ∈ d.Q) : A.card=B.card := by
  obtain ⟨⟨_,hf⟩,h⟩ := memQ.mp ha
  obtain ⟨⟨_,hf'⟩,h'⟩ := memQ.mp hb
  simpa [card_insert_of_notMem hf,card_insert_of_notMem hf'] using h.eqcard h'

lemma exIS (hi : A ∈ d.I) (hs : B ∈ d.S) :
    ∃ y ∈ B, y ∉ A ∧ insert y A ∈ d.Q := by
  obtain ⟨⟨he,hf⟩,ha⟩ := memI.mp hi
  obtain ⟨⟨he',hf'⟩,hb⟩ := memS.mp hs
  obtain ⟨y,hy,hy',h⟩ := ha.exchange hb (mem_insert_self _ _) he'
  rw [erase_insert (by simp [d.ne,he]),insert_comm] at h
  refine ⟨y,hy,by grind,memQ.mpr ⟨?_,h⟩⟩
  unfold Clean
  grind

lemma exSI (hi : A ∈ d.I) (hs : B ∈ d.S) :
    ∃ y ∈ B, y ∉ A ∧ B.erase y ∈ d.Q := by
  obtain ⟨⟨he,hf⟩,ha⟩ := memI.mp hi
  obtain ⟨⟨he',hf'⟩,hb⟩ := memS.mp hs
  obtain ⟨y,hy,hy',h⟩ := hb.into ha (show d.f ∈ insert d.e (insert d.f A) by simp) hf'
  refine ⟨y,hy,by grind,memQ.mpr ⟨?_,h⟩⟩
  unfold Clean
  grind

lemma Cne (hS : d.S.Nonempty) (A) (hi : A ∈ d.I) : (d.C A).Nonempty := by
  obtain ⟨B,hs⟩ := hS
  obtain ⟨x,_,_,hq⟩ := exIS hi hs
  exact ⟨_,memC.mpr ⟨hq,subset_insert _ _⟩⟩

lemma Dne (hI : d.I.Nonempty) (B) (hs : B ∈ d.S) : (d.D B).Nonempty := by
  obtain ⟨A,hi⟩ := hI
  obtain ⟨x,_,_,hq⟩ := exSI hi hs
  exact ⟨_,memD.mpr ⟨hq,erase_subset _ _⟩⟩

end Pair
end Corr
