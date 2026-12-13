import Support
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.Matroid.IndepAxioms

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


namespace Pair
open Sum
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {d : Pair α} {l : Pair β} {a : α} {b : β}
  {A A' : Finset α} {B B' : Finset β}

def Glue (d : Pair α) (l : Pair β) (a : α) (b : β) (A : Finset α) (B : Finset β) :=
  a ∉ A ∧ b ∉ B ∧
  (d.Base A ∧ l.Base (insert b B) ∨ d.Base (insert a A) ∧ l.Base B)

lemma Glue.rev (h : Glue d l a b A B) : Glue l d b a B A := by
  unfold Glue at *
  tauto

lemma Glue.exchange (h : Glue d l a b A B) (h' : Glue d l a b A' B')
    {x : α} (hx : x ∈ A) (hn : x ∉ A') :
    (∃ y ∈ A', y ∉ A ∧ Glue d l a b (insert y (A.erase x)) B) ∨
    (∃ y ∈ B', y ∉ B ∧ Glue d l a b (A.erase x) (insert y B)) := by
  obtain ⟨ha,hb,⟨hA,hB⟩|⟨hA,hB⟩⟩ := h <;>
    obtain ⟨ha',hb',⟨hA',hB'⟩|⟨hA',hB'⟩⟩ := h'
  · obtain ⟨y,hy,hny,hy'⟩ := hA.exchange hA' hx hn
    exact .inl ⟨y,hy,hny,by grind,hb,.inl ⟨hy',hB⟩⟩
  · obtain ⟨y,hy,hny,hy'⟩ := hA.exchange hA' hx (by grind)
    rcases mem_insert.mp hy with rfl|hy
    · obtain ⟨z,hz,hnz,hz'⟩ := hB.exchange hB' (mem_insert_self _ _) hb'
      rw [erase_insert hb] at hz'
      exact .inr ⟨z,hz,by grind,by grind,by grind,.inr ⟨hy',hz'⟩⟩
    exact .inl ⟨y,hy,hny,by grind,hb,.inl ⟨hy',hB⟩⟩
  · obtain ⟨y,hy,hny,hy'⟩ := hA.exchange hA' (mem_insert_of_mem hx) hn
    rw [erase_insert_of_ne (show a ≠ x by grind), insert_comm] at hy'
    exact .inl ⟨y,hy,by grind,by grind,hb,.inr ⟨hy',hB⟩⟩
  · obtain ⟨y,hy,hny,hy'⟩ := hA.exchange hA' (mem_insert_of_mem hx) (by grind)
    rw [erase_insert_of_ne (show a ≠ x by grind), insert_comm] at hy'
    exact .inl ⟨y,by grind,by grind,by grind,hb,.inr ⟨hy',hB⟩⟩

lemma fswap {X Y : Finset (α ⊕ β)} (h : Glue d l a b X.toLeft X.toRight)
    (h' : Glue d l a b Y.toLeft Y.toRight) {x} (hx : x ∈ X) (hn : x ∉ Y) :
    ∃ y ∈ Y, y ∉ X ∧ Glue d l a b (insert y (X.erase x)).toLeft
      (insert y (X.erase x)).toRight := by
  cases x with
  | inl x =>
    have e1 : (X.erase (inl x)).toLeft = X.toLeft.erase x := by ext; simp
    have e2 : (X.erase (inl x)).toRight = X.toRight := by ext; simp
    rcases h.exchange h' (mem_toLeft.mpr hx) (mt mem_toLeft.mp hn) with
      ⟨y,hy,hny,hy'⟩|⟨y,hy,hny,hy'⟩
    · exact ⟨inl y,mem_toLeft.mp hy,mt mem_toLeft.mpr hny,by simpa [e1,e2] using hy'⟩
    · exact ⟨inr y,mem_toRight.mp hy,mt mem_toRight.mpr hny,by simpa [e1,e2] using hy'⟩
  | inr x =>
    have e1 : (X.erase (inr x)).toLeft = X.toLeft := by ext; simp
    have e2 : (X.erase (inr x)).toRight = X.toRight.erase x := by ext; simp
    rcases h.rev.exchange h'.rev (mem_toRight.mpr hx) (mt mem_toRight.mp hn) with
      ⟨y,hy,hny,hy'⟩|⟨y,hy,hny,hy'⟩
    · exact ⟨inr y,mem_toRight.mp hy,mt mem_toRight.mpr hny,by simpa [e1,e2] using hy'.rev⟩
    · exact ⟨inl y,mem_toLeft.mp hy,mt mem_toLeft.mpr hny,by simpa [e1,e2] using hy'.rev⟩


variable [Fintype α] [Fintype β]

structure Rich (d : Pair α) : Prop where
  hi : d.I.Nonempty
  hs : d.S.Nonempty

lemma Rich.hq (A : d.Rich) : d.Q.Nonempty := d.nonemptyQ A.hi A.hs
lemma Rich.rev (A : d.Rich) : d.flip.Rich :=
  ⟨by rw [flip_I]; exact A.hi, by rw [flip_S]; exact A.hs⟩
lemma Rich.hp (A : d.Rich) : d.P.Nonempty := by simpa only [flip_Q] using A.rev.hq

open scoped Classical in
def glBase (d : Pair α) (l : Pair β) (U : Set (α ⊕ β)) : Prop :=
  Glue d l d.f l.e U.toFinset.toLeft U.toFinset.toRight

lemma glBase_fs (U : Finset (α ⊕ β)) :
    glBase d l (U : Set (α ⊕ β)) ↔ Glue d l d.f l.e U.toLeft U.toRight := by
  classical
  simp [glBase]

lemma glExchange (d : Pair α) (l : Pair β) : Matroid.ExchangeProperty (glBase d l) := by
  classical
  intro X Y h h' x hx
  obtain ⟨y,hy,hny,he⟩ := fswap (X := X.toFinset) (Y := Y.toFinset)
    (a := d.f) (b := l.e) (d := d) (l := l) h h' (x := x)
    (by simpa using hx.1) (by simpa using hx.2)
  refine ⟨y,⟨by simpa using hy,by simpa using hny⟩,?_⟩
  have he' := (glBase_fs (insert y (X.toFinset.erase x))).mpr he
  simpa only [coe_insert,coe_erase,Set.coe_toFinset] using he'

variable (hd : d.Rich) (hl : l.Rich)

include hd hl in
lemma glExists : ∃ U, glBase d l U := by
  obtain ⟨U,hU⟩ := hd.hs
  obtain ⟨V,hV⟩ := hl.hp
  obtain ⟨⟨_,hu⟩,hA⟩ := memS.mp hU
  obtain ⟨⟨hv,_⟩,hB⟩ := memP.mp hV
  refine ⟨↑(U.disjSum V), (glBase_fs _).mpr ?_⟩
  rw [toLeft_disjSum,toRight_disjSum]
  exact ⟨hu,hv,.inl ⟨hA,hB⟩⟩

def link : Pair (α ⊕ β) :=
  ⟨Matroid.ofIsBaseOfFinite (Set.toFinite Set.univ) (glBase d l) (glExists hd hl)
    (glExchange d l) (fun _ _ => Set.subset_univ _),inl d.e,inr l.f,by simp⟩

lemma link_base (U : Finset (α ⊕ β)) :
    (link hd hl).Base U ↔ Glue d l d.f l.e U.toLeft U.toRight := glBase_fs _

lemma link_clean (U : Finset (α ⊕ β)) :
    (link hd hl).Clean U ↔ d.e ∉ U.toLeft ∧ l.f ∉ U.toRight := by simp [Clean,link]


lemma link_S (U : Finset (α ⊕ β)) :
    U ∈ (link hd hl).S ↔ (U.toLeft ∈ d.S ∧ U.toRight ∈ l.P) ∨
        (U.toLeft ∈ d.Q ∧ U.toRight ∈ l.S) := by
  simp only [memS,memP,memQ,link_clean,link_base,Glue]
  unfold Clean
  tauto
lemma link_P (U : Finset (α ⊕ β)) :
    U ∈ (link hd hl).P ↔ (U.toLeft ∈ d.P ∧ U.toRight ∈ l.P) ∨
        (U.toLeft ∈ d.I ∧ U.toRight ∈ l.S) := by
  simp only [memP,memI,memS,link_clean,link_base,Glue]
  unfold Clean
  rw [show (link hd hl).e = inl d.e by rfl, toLeft_insert_inl, toRight_insert_inl,
    insert_comm d.f d.e]
  simp only [mem_insert,d.ne.symm,false_or]
  tauto
lemma link_Q (U : Finset (α ⊕ β)) :
    U ∈ (link hd hl).Q ↔ (U.toLeft ∈ d.Q ∧ U.toRight ∈ l.Q) ∨
        (U.toLeft ∈ d.S ∧ U.toRight ∈ l.I) := by
  simp only [memQ,memI,memS,link_clean,link_base,Glue]
  unfold Clean
  rw [show (link hd hl).f = inr l.f by rfl, toLeft_insert_inr, toRight_insert_inr]
  simp only [mem_insert,l.ne,false_or]
  tauto
lemma link_I (U : Finset (α ⊕ β)) :
    U ∈ (link hd hl).I ↔ (U.toLeft ∈ d.P ∧ U.toRight ∈ l.I) ∨
        (U.toLeft ∈ d.I ∧ U.toRight ∈ l.Q) := by
  simp only [memI,memP,memQ,link_clean,link_base,Glue]
  unfold Clean
  rw [show (link hd hl).f = inr l.f by rfl,show (link hd hl).e = inl d.e by rfl,
    toLeft_insert_inl,toRight_insert_inl,toLeft_insert_inr,toRight_insert_inr,insert_comm d.f d.e]
  simp only [mem_insert,d.ne.symm,l.ne,false_or]
  tauto
lemma link_W (U : Finset (α ⊕ β)) :
    U ∈ (link hd hl).W ↔ U.toLeft ∈ d.W ∧ U.toRight ∈ l.W := by
  simp only [W,mem_inter,link_P,link_Q]
  constructor
  · rintro ⟨⟨hp,hp'⟩|⟨hi,hs'⟩,⟨hq,hq'⟩|⟨hs,hi'⟩⟩
    · exact ⟨⟨hp,hq⟩,hp',hq'⟩
    · have := ps hp hs
      omega
    · have := iq hi hq
      omega
    · obtain ⟨a,ha⟩ := hd.hp
      have := ip hi ha
      have := ps ha hs
      omega
  exact fun h => ⟨.inl ⟨h.1.1,h.2.1⟩,.inl ⟨h.1.2,h.2.2⟩⟩

end Pair

end Corr
