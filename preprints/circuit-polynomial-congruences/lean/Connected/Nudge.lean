import Connected.Quotient
/-! Independent shifts on the tails of directed pairs. At the head use the next
tail's shift so that routing is preserved. -/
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

abbrev Labels (p : ℕ) (G : Pile A) := Dart G → ZMod p

variable (h : pairs G) (d : Perm (Dart G))

def tweak (u : Labels p G) (z : Wire p m G) :=
  let hx := (as_packet h z).choose_spec
  packet h m (slot h z) (hx.choose + u (slot h z)) (hx.choose_spec.choose + u (d (slot h z)))

lemma tweak_packet (u : Labels p G) (e : Dart G) (x y : ZMod p) :
    tweak h d u (packet h m e x y) = packet h m e (x+u e) (y+u (d e)) := by
  let hx := (as_packet h (packet h m e x y)).choose_spec
  have he := packet_inj h hx.choose_spec.choose_spec
  change packet h m (slot h _) (hx.choose + u (slot h _))
    (hx.choose_spec.choose + u (d (slot h _))) = _
  rw [slot_packet,← he.2.2,← he.2.1]

def nudge (m : ℕ) (u : Labels p G) : Perm (Wire p m G) where
  toFun := tweak h d u
  invFun := tweak h d (-u)
  left_inv z := by
    obtain ⟨e,x,y,rfl⟩ := as_packet h z
    rw [tweak_packet,tweak_packet]
    simp
  right_inv z := by
    obtain ⟨e,x,y,rfl⟩ := as_packet h z
    rw [tweak_packet,tweak_packet]
    simp

lemma nudge_packet (u : Labels p G) (e : Dart G) (x y : ZMod p) :
    nudge h d m u (packet h m e x y) = packet h m e (x+u e) (y+u (d e)) :=
  tweak_packet ..

lemma nudge_zero : nudge h d m (0 : Labels p G) = 1 := by
  ext z : 1
  obtain ⟨e,x,y,rfl⟩ := as_packet h z
  rw [nudge_packet]
  simp

lemma nudge_add (u v : Labels p G) :
    nudge h d m (u+v) = nudge h d m u * nudge h d m v := by
  ext z : 1
  obtain ⟨e,x,y,rfl⟩ := as_packet h z
  rw [Perm.mul_apply,nudge_packet,nudge_packet,nudge_packet]
  simp [add_comm,add_left_comm]

lemma slot_nudge (u : Labels p G) (z : Wire p m G) :
    slot h (nudge h d m u z) = slot h z := by
  obtain ⟨e,x,y,rfl⟩ := as_packet h z
  rw [nudge_packet,slot_packet,slot_packet]

lemma nudge_spin (u : Labels p G) (v : Turns p G) :
    Commute (nudge h d m u) (spin m v) := by
  unfold Commute SemiconjBy
  ext z : 1
  obtain ⟨e,x,y,rfl⟩ := as_packet h z
  rw [Perm.mul_apply,Perm.mul_apply,spin_packet,nudge_packet,nudge_packet,spin_packet]
  rw [add_right_comm,add_right_comm y]

variable {h d} {π : Route p m G}

lemma covers.nudge (hd : covers h π d) (u : Labels p G) :
    covers h ((Connected.nudge h d m u).permCongr π) d := by
  intro z
  obtain ⟨z,rfl⟩ := (Connected.nudge h d m u).surjective z
  rw [permCongr_apply,symm_apply_apply,slot_nudge,slot_nudge,hd]

lemma nudge_legal (hd : covers h π d) (hv : legal π) (u : Labels p G) :
    legal ((nudge h d m u).permCongr π) := by
  unfold legal Valid
  rw [Rotation.routes_congr]
  intro z
  obtain ⟨e,x,y,rfl⟩ := as_packet h z
  obtain ⟨j,a,b,hj⟩ := as_packet h (π (packet h m e x y))
  have hq := hd (packet h m e x y)
  rw [hj,slot_packet,slot_packet] at hq
  have he := hv (packet h m e x y)
  rw [hj] at he
  have hh : (y,e.val.2) = (a,j.val.1) := Sum.inl.inj he
  simp only [Function.comp_apply,hj,nudge_packet]
  change Sum.inl (y+u (d e),e.val.2) = (Sum.inl (a+u j,j.val.1) : Point p m A)
  rw [← hq,(Prod.mk.inj hh).1,(Prod.mk.inj hh).2]

variable [Fintype A]

lemma nudge_high (hπ : π ∈ high p m G) (hd : covers h π d) (u : Labels p G) :
    (nudge h d m u).permCongr π ∈ high p m G := by
  obtain ⟨⟨hj,hv⟩,hl⟩ := mem_high.mp hπ
  refine mem_high.mpr ⟨⟨keep_join π _ ?_ hj,nudge_legal hd hv u⟩,
    (large_stable π _ (nudge_spin h d u)).mpr hl⟩
  intro x
  rw [← kind_slot h,← kind_slot h,slot_nudge]

end Connected
