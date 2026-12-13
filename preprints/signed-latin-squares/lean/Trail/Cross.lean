import Trail.One
/-! # Permutations commuting with the simultaneous rotation -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}

lemma rot_mul (g h : Trans p) : rot (g+h) = rot g * rot h := Equiv.ext (rot_add _ _)
lemma rot_pow (g : Trans p) (n : ℕ) : rot ((n:ZMod p) • g) = rot g ^ n := by
  induction n with
  | zero => ext; simp
  | succ n ih => rw [Nat.cast_succ,add_smul,one_smul,rot_mul,ih,pow_succ]

lemma rot_sign (hp : 3 ≤ p) (g : Trans p) : Perm.sign (rot g) = 1 := by
  have e : rot g ^ p = 1 := by rw [← rot_pow,ZMod.natCast_self,zero_smul]; ext; simp
  have hs := congrArg Perm.sign e
  rw [map_pow,map_one] at hs
  obtain ⟨k,hk⟩ := (Fact.out (p:=p.Prime)).odd_of_ne_two (by omega)
  have hh : Perm.sign (rot g) ^ (2*k+1) = 1 := (congrArg (fun n : ℕ => Perm.sign (rot g) ^ n) hk).symm.trans hs
  rw [pow_succ,pow_mul,Int.units_sq,one_pow,one_mul] at hh
  exact hh

def link (g : Trans p) (q : Perm (Nodes p)) := ∀ v, q (rot g v) = rot g (q v)
def swaps (q : Perm (Nodes p)) := ∃ x y : ZMod p, q (pt true x) = pt false y
def crosses (q : Perm (Nodes p)) (b : Bool) := ∃ x y : ZMod p, q (pt b x) = pt (!b) y
variable {q : Perm (Nodes p)}

lemma link_scale (h : link g q) (t : ZMod p) : link (t • g) q := by
  suffices he : ∀ n : ℕ, link ((n:ZMod p) • g) q by simpa using he t.val
  intro n v
  induction n generalizing v with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_smul,one_smul,rot_add,ih,h,← rot_add]

lemma hit (hq : link g q) {b c : Bool} {x y : ZMod p}
    (h : q (pt b x) = pt c y) (t : ZMod p) :
    q (pt b (x+t*g b)) = pt c (y+t*g c) := by
  have hh := link_scale hq t (pt b x)
  simpa only [h,rot_pt,Pi.smul_apply,smul_eq_mul] using hh

lemma cover_src (hg : both g) (hq : link g q) {b c : Bool} {x y : ZMod p}
    (h : q (pt b x) = pt c y) (w : ZMod p) : ∃ z, q (pt b w) = pt c z := by
  have e := hit hq h ((w-x)/g b)
  rw [div_mul_cancel₀ _ (hg b),add_sub_cancel] at e
  exact ⟨_,e⟩
lemma cover_dst (hg : both g) (hq : link g q) {b c : Bool} {x y : ZMod p}
    (h : q (pt b x) = pt c y) (z : ZMod p) : ∃ w, q (pt b w) = pt c z := by
  have e := hit hq h ((z-y)/g c)
  rw [div_mul_cancel₀ _ (hg c),add_sub_cancel] at e
  exact ⟨_,e⟩

lemma hit_point (hg : both g) (hq : link g q) (b : Bool) (x : ZMod p) :
    ∃ c y, q (pt b x) = pt c y := by
  have e : q none = none := fixed_root hg (hq none).symm
  rcases he : q (pt b x) with _|⟨c,y⟩
  · exact absurd (q.injective (he.trans e.symm)) (pt_ne b x)
  · exact ⟨c,y,rfl⟩

lemma other_hit (hg : both g) (hq : link g q) {b c : Bool} {x y : ZMod p}
    (h : q (pt b x) = pt c y) (u : ZMod p) :
    ∃ v, q (pt (!b) u) = pt (!c) v := by
  obtain ⟨d,v,he⟩ := hit_point hg hq (!b) u
  by_cases hd : d = c
  · subst d
    obtain ⟨w,hw⟩ := cover_dst hg hq h v
    have hv := q.injective (he.trans hw.symm)
    simp at hv
  have : d = !c := by cases c <;> cases d <;> first | rfl | contradiction
  exact ⟨v,this ▸ he⟩

lemma swap_cross (hg : both g) (hq : link g q) (b : Bool) : swaps q ↔ crosses q b := by
  cases b
  · constructor
    · rintro ⟨x,y,h⟩
      exact ⟨0,other_hit hg hq h 0⟩
    · rintro ⟨x,y,h⟩
      exact ⟨0,other_hit hg hq h 0⟩
  · rfl

lemma cross_point (hg : both g) (hq : link g q) (hs : swaps q) (b : Bool) (z : ZMod p) :
    ∃ t, q (pt b z) = pt (!b) t := by
  obtain ⟨x,y,h⟩ := (swap_cross hg hq b).mp hs
  exact cover_src hg hq h z

lemma no_cross {b : Bool} (hs : ¬crosses q b) (x : ZMod p) : q (pt b x) ∉ blk p (!b) := by
  intro h
  obtain ⟨y,_,hy⟩ := mem_image.mp h
  exact hs ⟨x,y,hy.symm⟩

end Trail
