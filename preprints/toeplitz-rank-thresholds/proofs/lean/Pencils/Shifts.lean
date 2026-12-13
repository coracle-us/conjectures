import Pencils.Compression
import Pencils.Rectangle

/-! The only operator calculations needed on the array are successive shifts. -/
noncomputable section
namespace Pencils
open Module

variable {K H J : Type*} [Field K] [AddCommGroup H] [Module K H]

def Horizontal (a b : ℕ) (A : Module.End K H) (g : ℕ → ℕ → J → H) : Prop :=
  ∀ p q h, p < a → q ≤ b → A (g p q h) = g (p+1) q h

def Vertical (a b : ℕ) (B : Module.End K H) (g : ℕ → ℕ → J → H) : Prop :=
  ∀ p q h, p ≤ a → q < b → B (g p q h) = g p (q+1) h

variable {a b : ℕ} {g : ℕ → ℕ → J → H} {A B : Module.End K H}

theorem Horizontal.iterate (ha : Horizontal a b A g) {p q i : ℕ}
    (hp : p+i ≤ a) (hq : q ≤ b) (h : J) : (A^i) (g p q h) = g (p+i) q h := by
  induction i with
  | zero => rw [pow_zero,Module.End.one_apply,Nat.add_zero]
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega),ha _ _ _ (by omega) hq]
    rfl

theorem Vertical.iterate (hb : Vertical a b B g) {p q i : ℕ}
    (hp : p ≤ a) (hq : q+i ≤ b) (h : J) : (B^i) (g p q h) = g p (q+i) h := by
  induction i with
  | zero => rw [pow_zero,Module.End.one_apply,Nat.add_zero]
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega),hb _ _ _ hp (by omega)]
    rfl

def advance (A B : Module.End K H) (r s : ℕ) (t : K) (j : ℕ) : Module.End K H :=
  B^j * (A^r + t • A^s)

theorem advance_apply (ha : Horizontal a b A g) (hb : Vertical a b B g) {p q r s j : ℕ}
    (hr : p+r ≤ a) (hs : p+s ≤ a) (hq : q+j ≤ b) (t : K) (h : J) :
    advance A B r s t j (g p q h) =
      picked (fun p ↦ g p (q+j)) r s t p h := by
  rw [advance,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    ha.iterate hr (by omega),ha.iterate hs (by omega),map_add,map_smul,
    hb.iterate hr hq,hb.iterate hs hq]
  rfl

theorem advance_mem (ha : Horizontal a b A g) (hb : Vertical a b B g) {p q r s j : ℕ}
    (hr : p+r < a) (hs : p+s < a) (hq : q+j < b) (t : K) (h : J) :
    advance A B r s t j (g p q h) ∈ rect K g a b := by
  rw [advance_apply ha hb hr.le hs.le hq.le]
  exact (rect K g a b).add_mem (rect_mem hr hq h) ((rect K g a b).smul_mem _ (rect_mem hs hq h))

end Pencils
