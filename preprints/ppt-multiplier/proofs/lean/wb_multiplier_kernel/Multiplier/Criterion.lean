import Multiplier.Probe
import Multiplier.Seed

/-! Every exact, positive-weight conversion from seed a to pure output a*s
saturates both tensor estimates when the resource has Schmidt number at most s. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix
open scoped Kronecker ComplexOrder

variable {A B K L : Type} [Fintype A] [Fintype B] [Fintype K] [Fintype L]
variable {X W : Op A B} {Y : Op K L} {a s r l : ℕ}

theorem Converts.lower (ha : 0 < a) (hs : 0 < s) (hc : Converts a (a*s) Y)
    (h : Bound r (par X Y)) : Bound (r/s) X := by
  classical
  obtain ⟨F,hf,q,hq,he⟩ := (converts_iff ha (Nat.mul_pos ha hs)).mp hc
  have ht := h.act (hf.left (K:=A) (L:=B))
  rw [act_par,he,par_scale_right] at ht
  have hh := bell_lower (Nat.mul_pos ha hs) (ht.cancel_scale hq)
  rw [Nat.mul_div_mul_left _ _ ha] at hh
  exact hh

theorem Converts.exact (ha : 0 < a) (hs : 0 < s) (hc : Converts a (a*s) Y)
    (hy : Bound s Y) (hx : Exact r X) : Exact (r*s) (par X Y) :=
  ⟨hx.1.par hy,fun _ h => (Nat.le_div_iff_mul_le hs).mp (hx.2 _ (hc.lower ha hs h))⟩

theorem Converts.multiplicative (ha : 0 < a) (hs : 0 < s) (hc : Converts a (a*s) Y)
    (hy : Bound s Y) (hx : X.PosSemidef) : number (par X Y) = number X * s :=
  (hc.exact ha hs hy (exact_number hx)).eq

theorem Converts.bp_reverse (ha : 0 < a) (hs : 0 < s) (hc : Converts a (a*s) Y)
    (hl : a ∣ l) (h : BP l (par W Y)) : BP (l*s) W := by
  classical
  obtain ⟨k,rfl⟩ := hl
  obtain ⟨F,hf,q,hq,he⟩ := (converts_iff ha (Nat.mul_pos ha hs)).mp hc
  have ht := h.act (hf.left (K:=A) (L:=B))
  rw [act_par,he,par_scale_right] at ht
  rw [Nat.mul_comm a k,Nat.mul_assoc]
  exact bp_bell.mp (ht.cancel_scale hq)

theorem Converts.bp_iff (ha : 0 < a) (hs : 0 < s) (hc : Converts a (a*s) Y)
    (hy : Bound s Y) (hl : a ∣ l) : BP l (par W Y) ↔ BP (l*s) W :=
  ⟨hc.bp_reverse ha hs hl,fun h => h.par hy⟩

/-- The exact-output case requires no topological closure premise. -/
theorem exact_output_criterion (ha : 0 < a) (hs : 0 < s) (hy : Bound s Y)
    (hc : Converts a (a*s) Y) (hx : X.PosSemidef) (W : Op A B) (hl : a ∣ l) :
    number (par X Y) = number X * s ∧ (BP l (par W Y) ↔ BP (l*s) W) :=
  ⟨hc.multiplicative ha hs hy hx,hc.bp_iff ha hs hy hl⟩

end Multiplier
