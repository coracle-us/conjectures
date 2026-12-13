import Connected.Dart
import Connected.Euler
/-! Full stabilizer projections force a permutation of the directed pairs.
Connectedness of the original type component gives the transitivity used in Euler's bound. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Equiv Polynomial AlonTarsiOrders
open Rotation (Arc Space move)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable {A : Type} [DecidableEq A] {G H : Pile A}

lemma spin_packet (h : pairs G) (m : ℕ) (u : Turns p G) (e : Dart G) (x y : ZMod p) :
    spin m u (packet h m e x y) = packet h m e (x+extend u e.val.1) (y+extend u e.val.2) :=
  rfl

lemma slot_spin (h : pairs G) (u : Turns p G) (z : Wire p m G) :
    slot h (spin m u z) = slot h z := by
  obtain ⟨e,x,y,rfl⟩ := as_packet h z
  rw [spin_packet,slot_packet,slot_packet]

lemma large.free (π : Route p m G) (_h : pairs G) (hj : joined π) (hl : large π)
    (e : Dart G) (a b : ZMod p) :
    ∃ u ∈ fixes (spin m) π, extend u e.val.1 = a ∧ extend u e.val.2 = b := by
  let φ : fixes (spin m) π → ZMod p × ZMod p :=
    fun u => (extend u.val e.val.1,extend u.val e.val.2)
  have hi : Function.Injective φ := by
    intro u v he
    apply Subtype.ext
    apply propagate π hj e.property u.property v.property
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact congrArg Prod.fst he
    · rw [mem_singleton.mp hi]
      exact congrArg Prod.snd he
  have he : Fintype.card (fixes (spin m) π) = Fintype.card (ZMod p × ZMod p) := by
    rw [Fintype.card_coe,Fintype.card_prod,ZMod.card,← pow_two]
    exact hl
  obtain ⟨u,hu⟩ := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hi,he⟩).surjective (a,b)
  exact ⟨u.val,u.property,congrArg Prod.fst hu,congrArg Prod.snd hu⟩

lemma large.send (π : Route p m G) (h : pairs G) (hj : joined π) (hl : large π)
    (e : Dart G) (a b : ZMod p) :
    slot h (π (packet h m e a b)) = slot h (π (packet h m e 0 0)) := by
  obtain ⟨u,hu,ha,hb⟩ := large.free π h hj hl e a b
  have hh : spin m u (packet h m e 0 0) = packet h m e a b := by
    rw [spin_packet,ha,hb,zero_add,zero_add]
  rw [← hh,← show spin m u (π (packet h m e 0 0)) = π (spin m u (packet h m e 0 0)) from
    DFunLike.congr_fun (mem_fixes.mp hu).eq _,slot_spin]

def covers (h : pairs G) (π : Route p m G) (d : Perm (Dart G)) : Prop :=
  ∀ z, slot h (π z) = d (slot h z)

omit [Fact p.Prime] in
lemma covers.unique {h : pairs G} {π : Route p m G} {d u : Perm (Dart G)}
    (hd : covers h π d) (hu : covers h π u) : d = u := by
  ext e : 1
  obtain ⟨z,rfl⟩ := slot_surj (p:=p) (m:=m) h e
  exact (hd z).symm.trans (hu z)

variable [Fintype A]

lemma large.quot (π : Route p m G) (h : pairs G) (hj : joined π) (hl : large π) :
    ∃ d, covers h π d := by
  let d : Dart G → Dart G := fun e => slot h (π (packet h m e 0 0))
  have he (z) : slot h (π z) = d (slot h z) := by
    obtain ⟨e,x,y,rfl⟩ := as_packet h z
    rw [slot_packet]
    exact large.send π h hj hl e x y
  have hd : Function.Surjective d := by
    intro e
    obtain ⟨z,rfl⟩ := slot_surj (p:=p) (m:=m) h e
    obtain ⟨x,rfl⟩ := π.surjective z
    exact ⟨_,(he x).symm⟩
  exact ⟨Equiv.ofBijective d (Finite.surjective_iff_bijective.mp hd),he⟩

omit [Fintype A] [Fact p.Prime] in
lemma covers.route {h : pairs G} {π : Route p m G} {d : Perm (Dart G)}
    (hd : covers h π d) (hv : legal π) (e : Dart G) :
    (d e).val.1 = e.val.2 := by
  obtain ⟨j,x,y,he⟩ := as_packet h (π (packet h m e 0 0))
  have hs := hd (packet h m e 0 0)
  rw [he,slot_packet,slot_packet] at hs
  have hh := hv (packet h m e 0 0)
  rw [he] at hh
  rw [← hs]
  exact (Prod.mk.inj (Sum.inl.inj hh)).2.symm

omit [Fintype A] [Fact p.Prime] in
lemma covers.linked {h : pairs G} {π : Route p m G} {d : Perm (Dart G)}
    (hd : covers h π d) (hj : joined π) (g : Dart G → ℚ)
    (hr : ∀ e, g (rev G e) = g e) (hp : ∀ e, g (d e) = g e) (e j : Dart G) : g e = g j := by
  let f (t : Finset A) := ∃ i, kind i = t ∧ g i = g j
  have test (i : Dart G) : f (kind i) ↔ g i = g j := by
    constructor
    · rintro ⟨k,hk,he⟩
      rcases same_kind k i hk with h₁|h₁
      · rwa [h₁] at he
      · rwa [h₁,hr] at he
    · exact fun hi => ⟨i,rfl,hi⟩
  have he (z : Wire p m G) : f (colour p m A z.val) ↔ f (colour p m A (π z).val) := by
    rw [← kind_slot h,← kind_slot h,test,test,hd,hp]
  exact (test e).mp (whole_equal hj f he (u:=kind j) (v:=kind e)
    j.property e.property ((test j).mpr rfl))

def face (d : Perm (Dart G)) (e : Dart G) : cycleSets d :=
  ⟨cycleSet d e,cycleSet_mem_cycleSets ..⟩

lemma face_surj (d : Perm (Dart G)) : Function.Surjective (face d) := by
  rintro ⟨C,hC⟩
  obtain ⟨e,rfl⟩ := mem_cycleSets.mp hC
  exact ⟨e,rfl⟩

omit [Fact p.Prime] in
lemma covers.bound {h : pairs G} {π : Route p m G} {d : Perm (Dart G)}
    (hd : covers h π d) (hj : joined π) (hv : legal π) (hg : 2 ≤ #G) :
    #(area G)-1 + #(cycleSets d)*2 ≤ Fintype.card (Dart G) := by
  have H : Euler.MapData (rev G) d src (face d) := {
    rev := rev_rev
    ne := h.rev_ne
    step := fun e => Subtype.ext (hd.route hv e)
    face := fun _ => Subtype.ext (cycleSet_eq_iff.mpr
      (Perm.sameCycle_apply_left.mpr Perm.SameCycle.rfl))
    source := h.source
    faces := face_surj d
    linked := hd.linked hj }
  have hn := h.size hg
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(area G) by omega)
  obtain ⟨o,_⟩ := h.source ⟨i,hi⟩
  have he := H.ineq o
  simp only [Fintype.card_coe] at he
  omega

end Connected
