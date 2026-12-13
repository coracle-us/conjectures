import Connected.Cases
/-! For a component consisting entirely of two-block types a directed pair supports
exactly p² distinguishable arcs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Equiv Polynomial AlonTarsiOrders
open Rotation (Arc Space move)
variable {p : ℕ} {m : ℕ}
variable {A : Type} [DecidableEq A] {G H : Pile A}

abbrev Dart (G : Pile A) := {e : A × A // ({e.1,e.2} : Finset A) ∈ G}
def kind (e : Dart G) : Finset A := {e.val.1,e.val.2}

def rev (G : Pile A) : Perm (Dart G) :=
  Perm.subtypePerm (Equiv.prodComm A A) (p:=fun e => ({e.1,e.2} : Finset A) ∈ G)
    (fun e => by simp [pair_comm])

def src (e : Dart G) : area G := ⟨e.val.1,subset_area e.property (mem_insert_self ..)⟩

lemma rev_rev (e : Dart G) : rev G (rev G e) = e := rfl

lemma kind_rev (e : Dart G) : kind (rev G e) = kind e := pair_comm _ _

lemma same_kind (e j : Dart G) (he : kind e = kind j) : e = j ∨ e = rev G j := by
  have h₁ : e.val.1 = j.val.1 ∨ e.val.1 = j.val.2 := by
    have : e.val.1 ∈ kind j := he ▸ mem_insert_self _ _
    simpa only [kind,mem_insert,mem_singleton] using this
  have h₂ : e.val.2 = j.val.1 ∨ e.val.2 = j.val.2 := by
    have : e.val.2 ∈ kind j := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa only [kind,mem_insert,mem_singleton] using this
  have h₃ : j.val.1 = e.val.1 ∨ j.val.1 = e.val.2 := by
    have : j.val.1 ∈ kind e := he.symm ▸ mem_insert_self _ _
    simpa only [kind,mem_insert,mem_singleton] using this
  have h₄ : j.val.2 = e.val.1 ∨ j.val.2 = e.val.2 := by
    have : j.val.2 ∈ kind e := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa only [kind,mem_insert,mem_singleton] using this
  rw [Subtype.ext_iff,Subtype.ext_iff,Prod.ext_iff,Prod.ext_iff]
  change (_ ∧ _) ∨ (e.val.1 = j.val.2 ∧ e.val.2 = j.val.1)
  grind

lemma pairs.ne (h : pairs G) (e : Dart G) : e.val.1 ≠ e.val.2 := by
  have hr := h _ e.property
  intro he
  simp [he] at hr

lemma pairs.rev_ne (h : pairs G) (e : Dart G) : e ≠ rev G e :=
  fun he => h.ne e (congrArg (fun i : Dart G => i.val.1) he)

lemma pairs.source (h : pairs G) : Function.Surjective (src (G:=G)) := by
  intro i
  obtain ⟨t,ht,hi⟩ := mem_biUnion.mp i.property
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h t ht)
  change i.val ∈ ({a,b} : Finset A) at hi
  rcases mem_insert.mp hi with ha|hb
  · exact ⟨⟨(a,b),ht⟩,Subtype.ext ha.symm⟩
  · exact ⟨rev G ⟨(a,b),ht⟩,Subtype.ext (mem_singleton.mp hb).symm⟩

lemma pairs.size (h : pairs G) (hg : 2 ≤ #G) : 3 ≤ #(area G) := by
  by_contra! hh
  have he (t) (ht : t ∈ G) : t = area G :=
    eq_of_subset_of_card_le (subset_area ht) (by rw [h _ ht];omega)
  have : #G ≤ 1 := card_le_one.mpr fun _ h₁ _ h₂ => (he _ h₁).trans (he _ h₂).symm
  omega

def packet (h : pairs G) (m : ℕ) (e : Dart G) (x y : ZMod p) : Wire p m G :=
  ⟨⟨(.inl (x,e.val.1),.inl (y,e.val.2)),fun he => h.ne e (Prod.mk.inj (Sum.inl.inj he)).2⟩,
    by simpa [colour,tag] using e.property⟩

lemma packet_kind (h : pairs G) (m : ℕ) (e : Dart G) (x y : ZMod p) :
    colour p m A (packet h m e x y).val = kind e := by simp [packet,kind,colour,tag]

lemma packet_inj (h : pairs G) {e i : Dart G} {x y u v : ZMod p}
    (he : packet h m e x y = packet h m i u v) : e = i ∧ x = u ∧ y = v := by
  have hh := congrArg (fun z : Wire p m G => z.val.val) he
  simp only [packet,Prod.mk.injEq,Sum.inl.injEq] at hh
  exact ⟨Subtype.ext (Prod.ext hh.1.2 hh.2.2),hh.1.1,hh.2.1⟩

lemma as_packet (h : pairs G) (z : Wire p m G) : ∃ e x y, z = packet h m e x y := by
  rcases z with ⟨⟨⟨⟨x,i⟩|u,⟨y,j⟩|v⟩,hne⟩,ht⟩
  · exact ⟨⟨(i,j),by simpa [colour,tag] using ht⟩,x,y,rfl⟩
  all_goals have hh := h _ ht; simp [colour,tag] at hh

def slot (h : pairs G) (z : Wire p m G) := (as_packet h z).choose

lemma slot_packet (h : pairs G) (m : ℕ) (e : Dart G) (x y : ZMod p) :
    slot h (packet h m e x y) = e := by
  obtain ⟨_,_,he⟩ := (as_packet h (packet h m e x y)).choose_spec
  exact (packet_inj h he).1.symm

lemma slot_surj (h : pairs G) : Function.Surjective (slot (p:=p) (m:=m) h) :=
  fun e => ⟨_,slot_packet h m e 0 0⟩

lemma kind_slot (h : pairs G) (z : Wire p m G) : kind (slot h z) = colour p m A z.val := by
  obtain ⟨e,x,y,rfl⟩ := as_packet h z
  rw [slot_packet,packet_kind]

end Connected
