import Trail.Cross
/-! # Independent translation on the B to A entries -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}
variable {q : Perm (Nodes p)}

def fibre (t : ZMod p) (v : Nodes p) : Perm (Nodes p) :=
  if v ∈ blk p true then rot (axis false t) else 1
@[simp] lemma fibre_none (t : ZMod p) : fibre t none = 1 := by simp [fibre]
@[simp] lemma fibre_false (t x : ZMod p) : fibre t (pt false x) = 1 := by simp [fibre]
@[simp] lemma fibre_true (t x : ZMod p) : fibre t (pt true x) = rot (axis false t) := by simp [fibre]
@[simp] lemma fibre_fix (t : ZMod p) (v : Nodes p) : fibre t v v = v := by
  rcases v with _|⟨b,x⟩
  · simp
  change fibre t (pt b x) (pt b x) = pt b x
  cases b <;> simp [axis]
@[simp] lemma fibre_zero (v : Nodes p) : fibre (0:ZMod p) v = 1 := by
  have : rot (0:Trans p) = 1 := Equiv.ext rot_zero
  simp [fibre,this]
lemma fibre_add (t u : ZMod p) (v : Nodes p) : fibre (t+u) v = fibre t v * fibre u v := by
  by_cases h : v ∈ blk p true <;> simp [fibre,h,axis_add,rot_mul]

lemma rot_blk (g : Trans p) (v : Nodes p) (b : Bool) : rot g v ∈ blk p b ↔ v ∈ blk p b := by
  rcases v with _|⟨c,x⟩
  · simp
  change rot g (pt c x) ∈ blk p b ↔ pt c x ∈ blk p b
  simp

lemma fibre_rot (g : Trans p) (t : ZMod p) (v w : Nodes p) :
    fibre t (rot g v) (rot g w) = rot g (fibre t v w) := by
  simp only [fibre,rot_blk]
  split
  · rw [← rot_add,add_comm,rot_add]
  · rfl

open Classical in
def bend (t : ZMod p) (q : Perm (Nodes p)) : Perm (Nodes p) :=
  if swaps q then rot (axis false t) * q else q

lemma bend_at (hg : both g) (hq : link g q) (t : ZMod p) (v : Nodes p) :
    bend t q v = fibre t v (q v) := by
  classical
  have e : q none = none := fixed_root hg (hq none).symm
  rcases v with _|⟨b,x⟩
  · by_cases hs : swaps q <;> simp [bend,hs,e]
  change bend t q (pt b x) = fibre t (pt b x) (q (pt b x))
  by_cases hs : swaps q
  · obtain ⟨y,hy⟩ := cross_point hg hq hs b x
    cases b <;> simp [bend,hs,hy,axis]
  · obtain ⟨c,y,hy⟩ := hit_point hg hq b x
    have hn : ¬crosses q b := (swap_cross hg hq b).not.mp hs
    have hc : c=b := by
      by_contra h
      have : c = !b := by cases c <;> cases b <;> first | rfl | contradiction
      exact hn ⟨x,y,this ▸ hy⟩
    subst c
    cases b <;> simp [bend,hs,hy,axis]

lemma bend_link (hg : both g) (hq : link g q) (t : ZMod p) : link g (bend t q) := by
  intro v
  rw [bend_at hg hq,hq,fibre_rot,bend_at hg hq]

lemma bend_sign (hp : 3 ≤ p) (t : ZMod p) (q : Perm (Nodes p)) :
    Perm.sign (bend t q) = Perm.sign q := by
  unfold bend; split
  · rw [Perm.sign_mul,rot_sign hp,one_mul]
  · rfl

lemma swaps_iff (q : Perm (Nodes p)) :
    swaps q ↔ ∃ v ∈ blk p true, q v ∈ blk p false := by
  constructor
  · rintro ⟨x,y,hy⟩
    exact ⟨pt true x,by simp,by simp [hy]⟩
  · rintro ⟨v,hv,he⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    obtain ⟨y,_,hy⟩ := mem_image.mp he
    exact ⟨x,y,hy.symm⟩

@[simp] lemma bend_swaps (t : ZMod p) (q : Perm (Nodes p)) : swaps (bend t q) ↔ swaps q := by
  rw [swaps_iff,swaps_iff]
  unfold bend
  split
  · simp only [Perm.mul_apply,rot_blk]
  · rfl

@[simp] lemma bend_zero (q : Perm (Nodes p)) : bend 0 q = q := by
  have : rot (0:Trans p) = 1 := Equiv.ext rot_zero
  simp [bend,this]

lemma bend_add (t u : ZMod p) (q : Perm (Nodes p)) : bend (t+u) q = bend t (bend u q) := by
  by_cases hs : swaps q
  · rw [bend,bend,ite_eq_left hs,ite_eq_left ((bend_swaps _ _).mpr hs),bend,ite_eq_left hs,
      axis_add,rot_mul,mul_assoc]
  · simp [bend,hs]

def spinPerm (g : Trans p) (q : Perm (Nodes p)) := (rot g).permCongr q
@[simp] lemma spinPerm_at (g : Trans p) (q : Perm (Nodes p)) (v : Nodes p) :
    spinPerm g q (rot g v) = rot g (q v) := by
  change rot g (q ((rot g).symm (rot g v))) = _
  rw [symm_apply_apply]

lemma spin_swaps (g : Trans p) (q : Perm (Nodes p)) : swaps (spinPerm g q) ↔ swaps q := by
  rw [swaps_iff,swaps_iff,← (rot g).exists_congr_right]
  simp only [spinPerm_at,rot_blk]

lemma bend_rot (g : Trans p) (t : ZMod p) (q : Perm (Nodes p)) :
    bend t (spinPerm g q) = spinPerm g (bend t q) := by
  by_cases hs : swaps q
  · have hs' := (spin_swaps g q).mpr hs
    rw [bend,ite_eq_left hs',bend,ite_eq_left hs]
    apply Equiv.ext
    intro x
    obtain ⟨v,rfl⟩ := (rot g).surjective x
    rw [Perm.mul_apply,spinPerm_at,spinPerm_at,Perm.mul_apply,← rot_add,add_comm,rot_add]
  · have hs' := (spin_swaps g q).not.mpr hs
    rw [bend,ite_eq_right hs',bend,ite_eq_right hs]

end Trail
