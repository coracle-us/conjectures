import Connected.Board
/-! A stabilizing shift is determined on every incident coordinate by any one type. -/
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

abbrev Turns (p : ℕ) (G : Pile A) := area G → ZMod p

def extend (d : Turns p G) (i : A) : ZMod p :=
  if h : i ∈ area G then d ⟨i,h⟩ else 0

lemma extend_eq (d : Turns p G) (i : A) (h : i ∈ area G) :
    extend d i = d ⟨i,h⟩ := by simp [extend,h]

lemma extend_zero : extend (0 : Turns p G) = 0 := by
  funext i
  simp only [extend,Pi.zero_apply]
  split <;> rfl

lemma extend_add (d e : Turns p G) : extend (d+e) = extend d + extend e := by
  funext i
  simp only [extend,Pi.add_apply]
  split <;> simp

omit [Fact p.Prime] in
lemma colour_turn (d : A → ZMod p) (x : Arc (Point p m A)) :
    colour p m A (Rotation.arcs (move d) x) = colour p m A x := by
  have h (u : Point p m A) : tag (move d u) = tag u := by
    rcases u with ⟨_,_⟩|_ <;> rfl
  simp only [colour,Rotation.arcs_apply,h]

def spin (m : ℕ) (d : Turns p G) : Perm (Wire p m G) :=
  Perm.subtypePerm (Rotation.arcs (move (R:=Fin m) (extend d)))
    (p:=fun x => colour p m A x ∈ G) (fun x => by rw [colour_turn])

lemma spin_eq (d : Turns p G) (x : Wire p m G) :
    (spin m d x).val = Rotation.arcs (move (extend d)) x.val := rfl

lemma spin_zero : spin m (0 : Turns p G) = 1 := by
  ext x : 1
  apply Subtype.ext
  rw [spin_eq,extend_zero,Rotation.move_zero,Rotation.arcs_one]
  rfl

lemma spin_add (d e : Turns p G) : spin m (d+e) = spin m d * spin m e := by
  ext x : 1
  apply Subtype.ext
  rw [Perm.mul_apply,spin_eq,spin_eq,spin_eq,extend_add,Rotation.move_add]
  rfl

def agree (d e : Turns p G) (t : Finset A) := ∀ i ∈ t, extend d i = extend e i

lemma point_iff (d e : Turns p G) (x : Point p m A) :
    move (extend d) x = move (extend e) x ↔ agree d e (tag x) := by
  rcases x with ⟨u,i⟩|v <;> simp [agree,tag]

lemma spin_iff (d e : Turns p G) (x : Wire p m G) :
    spin m d x = spin m e x ↔ agree d e (colour p m A x.val) := by
  rw [Subtype.ext_iff,spin_eq,spin_eq,Subtype.ext_iff,Rotation.arcs_apply,
    Rotation.arcs_apply,Prod.mk.injEq,point_iff,point_iff]
  simp only [agree,colour,mem_union]
  grind

omit [Fact p.Prime] in
lemma keep_join (π : Route p m G) (e : Perm (Wire p m G))
    (he : ∀ x, colour p m A (e x).val = colour p m A x.val) (h : joined π) :
    joined (e.permCongr π) := by
  intro J hj hc
  apply h J hj
  intro x
  have hx := hc (e x)
  rw [permCongr_apply,symm_apply_apply,he,he] at hx
  exact hx

lemma spin_join (π : Route p m G) (d : Turns p G) (h : joined π) :
    joined ((spin m d).permCongr π) :=
  keep_join π _ (fun x => colour_turn _ x.val) h

lemma spin_legal (π : Route p m G) (d : Turns p G) (h : legal π) :
    legal ((spin m d).permCongr π) := by
  unfold legal Valid
  rw [Rotation.routes_congr]
  exact fun x => congrArg (move (R:=Fin m) (extend d)) (h x)

variable [Fintype A]

omit [Fintype A] in
lemma propagate (π : Route p m G) (h : joined π) {t : Finset A} (ht : t ∈ G)
    {d e : Turns p G} (hd : d ∈ fixes (spin m) π) (he : e ∈ fixes (spin m) π)
    (ha : agree d e t) : d = e := by
  have keep (x : Wire p m G) :
      agree d e (colour p m A x.val) ↔ agree d e (colour p m A (π x).val) := by
    rw [← spin_iff,← spin_iff]
    have ed : spin m d (π x) = π (spin m d x) :=
      DFunLike.congr_fun (mem_fixes.mp hd).eq x
    have ee : spin m e (π x) = π (spin m e x) :=
      DFunLike.congr_fun (mem_fixes.mp he).eq x
    rw [ed,ee,π.injective.eq_iff]
  funext i
  obtain ⟨u,hu,hi⟩ := mem_biUnion.mp i.property
  have hx := whole_equal h (agree d e) keep ht hu ha i.val hi
  rw [extend_eq d _ i.property,extend_eq e _ i.property] at hx
  exact hx

omit [Fintype A] in
lemma control (π : Route p m G) (h : joined π) {t : Finset A} (ht : t ∈ G) :
    #(fixes (spin m) π) ≤ p^#t := by
  have hi : Function.Injective (fun d : fixes (spin m) π => fun i : t => extend d.val i) := by
    intro d e hd
    exact Subtype.ext (propagate π h ht d.property e.property
      (fun i hi => congrFun hd ⟨i,hi⟩))
  have hc := Fintype.card_le_of_injective _ hi
  simpa only [Fintype.card_fun,ZMod.card,Fintype.card_coe] using hc

end Connected
