import Trail.Shuffle
/-! # Two independent shifts act freely at valuation two -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}

lemma propagate {t : ZMod p} (ht : t ≠ 0) (P : ZMod p → Prop)
    (add : ∀ z, P z → P (z+t)) {y : ZMod p} (hy : P y) (w : ZMod p) : P w := by
  have h (n : ℕ) : P (y+n*t) := by
    induction n with
    | zero => simpa using hy
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]; exact add _ ih
  simpa only [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht,add_sub_cancel] using h ((w-y)/t).val

lemma rigid (hp : 3 ≤ p) (hg : both g) (h : turn g a = a) (ha : good a)
    (hl : ¬(p:ℤ)^3 ∣ err p a) (b : Bool) (t : ZMod p)
    (P : ∀ x y, a.1 0 (pt b x) = pt (!b) y → a.1 0 (pt b x) = pt (!b) (y+t))
    (E : ∀ x y, (pt b x,pt (!b) y) ∈ a.2 → (pt b x,pt (!b) (y+t)) ∈ a.2) :
    t = 0 := by
  by_contra ht
  have hn : ¬crosses (a.1 0) b := by
    rintro ⟨x,y,hy⟩
    have e := hy.symm.trans (P x y hy)
    exact ht ((add_eq_left.mp (((pt_inj _ _ _ _).mp e).2.symm)))
  have hu := usual_of_low hp hg h hl
  have he : ∀ v ∈ blk p b, out a v = blk p (!b) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy⟩ := capacity ha (hu b x) (by simp) (no_cross hn x)
    apply full_out (hu b x)
    exact propagate ht (fun w => (pt b x,pt (!b) w) ∈ a.2) (E x) hy
  have ht' := full_twins (by rw [card_blk];omega) he
  have hn' : ¬plain p a := fun hub => absurd ((t_root hg h).symm.trans (hub none).1) (by decide)
  exact hl (twin_three size (by omega) ha ht' hn')

abbrev Shifts (p : ℕ) := ZMod p × ZMod p
def slide (z : Shifts p) (a : Table (Nodes p)) := turn (axis true z.1) (twist z.2 a)
lemma slide_add (z w : Shifts p) (a : Table (Nodes p)) :
    slide (z+w) a = slide z (slide w a) := by
  simp only [slide,Prod.fst_add,Prod.snd_add,axis_add,turn_add,twist_add,twist_turn]
@[simp] lemma slide_zero (a : Table (Nodes p)) : slide 0 a = a := by simp [slide]

lemma free (hp : 3 ≤ p) (hg : both g) (h : turn g a = a) (ha : good a)
    (hl : ¬(p:ℤ)^3 ∣ err p a) {z : Shifts p} (hz : slide z a = a) : z = 0 := by
  obtain ⟨u,t⟩ := z
  change move (rot (axis true u)) (twist t a) = a at hz
  have hu : u = 0 := by
    apply rigid hp hg h ha hl false
    · intro x y e
      have he := pair_move (rot (axis true u)) (twist t a) 0 (pt false x)
      rw [hz,P_twist hg h,e] at he
      simpa [axis] using he
    · intro x y e
      have he := (mem_move (rot (axis true u)) (twist t a) (pt false x)
        (fibre t (pt false x) (pt true y))).mpr ((mem_twist _ _ _ _).mpr e)
      rw [hz] at he
      simpa [axis] using he
  subst u
  change turn (axis true 0) (twist t a) = a at hz
  rw [axis_zero,turn_zero] at hz
  have ht : t = 0 := by
    apply rigid hp hg h ha hl true
    · intro x y e
      have he := P_twist hg h t 0 (pt true x)
      rw [hz,e] at he
      simpa [axis,e] using he
    · intro x y e
      have he := (mem_twist t a (pt true x) (pt false y)).mpr e
      rw [hz] at he
      simpa [axis] using he
  subst t
  rfl

end Trail
