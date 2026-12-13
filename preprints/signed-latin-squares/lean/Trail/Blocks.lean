import Trail.Effects
import Trail.Orbit
/-! # Two blocks of p vertices and one additional vertex -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat


abbrev Nodes (p : ℕ) := Option (Bool × ZMod p)
abbrev Trans (p : ℕ) := Bool → ZMod p
variable {p : ℕ}

def pt (b : Bool) (x : ZMod p) : Nodes p := some (b,x)
@[simp] lemma pt_inj (b c : Bool) (x y : ZMod p) :
    pt b x = pt c y ↔ b = c ∧ x = y := by simp [pt]
@[simp] lemma none_ne (b : Bool) (x : ZMod p) : (none : Nodes p) ≠ pt b x := by simp [pt]
@[simp] lemma pt_ne (b : Bool) (x : ZMod p) : pt b x ≠ none := by simp [pt]

variable [Fact p.Prime]
lemma size : Fintype.card (Nodes p) = 2*p+1 := by simp [Nodes,ZMod.card]
lemma sizeG : Fintype.card (Trans p) = p^2 := by simp [Trans,ZMod.card]

def rot (g : Trans p) : Perm (Nodes p) where
  toFun := fun x => x.map (fun v => (v.1,v.2+g v.1))
  invFun := fun x => x.map (fun v => (v.1,v.2-g v.1))
  left_inv := by rintro (_|⟨b,x⟩) <;> simp
  right_inv := by rintro (_|⟨b,x⟩) <;> simp

@[simp] lemma rot_pt (g : Trans p) (b : Bool) (x : ZMod p) :
    rot g (pt b x) = pt b (x+g b) := rfl
@[simp] lemma rot_none (g : Trans p) : rot g none = none := rfl
@[simp] lemma rot_zero (v : Nodes p) : rot 0 v = v := by
  rcases v with _|⟨b,x⟩
  · rfl
  · exact congrArg (pt b) (add_zero x)

lemma rot_add (g h : Trans p) (v : Nodes p) : rot (g+h) v = rot g (rot h v) := by
  rcases v with _|⟨b,x⟩
  · rfl
  · change pt b (x+(g b+h b)) = pt b (x+h b+g b)
    rw [add_comm (g b),add_assoc]

lemma table_ext {V : Type} {a b : Table V} (e : ∀ k x, a.1 k x = b.1 k x)
    (h : ∀ x y, (x,y) ∈ a.2 ↔ (x,y) ∈ b.2) : a = b := by
  exact Prod.ext (funext fun k => Equiv.ext (e k)) (Finset.ext fun ⟨x,y⟩ => h x y)

def turn (g : Trans p) (a : Table (Nodes p)) := move (rot g) a
@[simp] lemma turn_zero (a : Table (Nodes p)) : turn 0 a = a := by
  refine table_ext (fun k x => ?_) (fun x y => ?_)
  · simpa only [turn,rot_zero] using pair_move (rot 0) a k x
  · simpa only [turn,rot_zero] using mem_move (rot 0) a x y

lemma turn_add (g h : Trans p) (a : Table (Nodes p)) : turn (g+h) a = turn g (turn h a) := by
  refine table_ext (fun k x => ?_) (fun x y => ?_)
  · obtain ⟨v,rfl⟩ := (rot (g+h)).surjective x
    rw [turn,pair_move,rot_add,rot_add,turn,pair_move,turn,pair_move]
  · obtain ⟨v,rfl⟩ := (rot (g+h)).surjective x
    obtain ⟨w,rfl⟩ := (rot (g+h)).surjective y
    rw [turn,mem_move,rot_add,rot_add,turn,mem_move,turn,mem_move]

def axis (b : Bool) (t : ZMod p) : Trans p := fun c => if c=b then t else 0
@[simp] lemma axis_same (b : Bool) (t : ZMod p) : axis b t b = t := by simp [axis]
@[simp] lemma axis_other (b : Bool) (t : ZMod p) : axis b t (!b) = 0 := by cases b <;> simp [axis]
@[simp] lemma axis_zero (b : Bool) : axis (p:=p) b 0 = 0 := by ext; simp [axis]
lemma axis_add (b : Bool) (t u : ZMod p) : axis b (t+u) = axis b t + axis b u := by
  ext c; by_cases hc : c=b <;> simp [axis,hc]
lemma turn_comm (g h : Trans p) (a : Table (Nodes p)) : turn g (turn h a) = turn h (turn g a) := by
  rw [← turn_add,add_comm,turn_add]

variable {a : Table (Nodes p)} {g : Trans p}
lemma turn_scale (h : turn g a = a) (t : ZMod p) : turn (t • g) a = a := by
  suffices he : ∀ n : ℕ, turn ((n:ZMod p) • g) a = a by simpa using he t.val
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_smul,one_smul,turn_add,h,ih]

lemma t_pair (h : turn g a = a) (k : Fin 2) (v : Nodes p) :
    a.1 k (rot g v) = rot g (a.1 k v) := by
  have he := pair_move (rot g) a k v
  rwa [show move (rot g) a = a from h] at he

lemma t_mem (h : turn g a = a) (v w : Nodes p) :
    (rot g v,rot g w) ∈ a.2 ↔ (v,w) ∈ a.2 := by
  have he := mem_move (rot g) a v w
  rwa [show move (rot g) a = a from h] at he

lemma t_norm (h : turn g a = a) (v : Nodes p) :
    normal p a (rot g v) ↔ normal p a v := by
  have he := norm_move (p:=p) (rot g) a v
  rwa [show move (rot g) a = a from h] at he

end Trail
