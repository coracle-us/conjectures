import Pivot.Free
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}

variable [Fact p.Prime]

lemma cardH : ((Fintype.card (H p) : ℕ) : ℤ) = (p:ℤ)^4 := by
  rw [Fintype.card_prod,sizeG]
  push_cast
  ring

theorem four_gain (hp : 5 ≤ p) (f : Box (Nodes p) → ℤ) (d : ℤ)
    (inv : ∀ g : H p, ∀ t, f (spin g t) = f t)
    (support : ∀ t, ¬openBox p none t → f t = 0)
    (gain : ∀ t, d ∣ f t) : (p:ℤ)^4 * d ∣ ∑ t, f t := by
  classical
  apply sum_mem_of_fixed univ (fun g : H p => spin g) (spin_add (p:=p)) (spin_zero (p:=p)) (fun _ _ _ => mem_univ _) f
  · intro t _
    simp_rw [inv]
    rw [sum_const,card_univ,nsmul_eq_mul,cardH]
    exact mul_dvd_mul dvd_rfl (gain t)
  · intro g gn
    unfold fixedSum
    apply dvd_sum
    intro t _
    split_ifs with h
    · rw [support t fun ho => gn (free_spin hp ho h)]
      exact dvd_zero _
    · exact dvd_zero _

omit [Fact p.Prime] in section

def joined (z : V) (t : Box V) (i : V) := ∀ k, t.1 k i = z
def scattered (z : V) (t : Box V) := ¬∃ i, joined z t i
def fixed (p : ℕ) (z : V) (t : Box V) (i : V) := openBox p z t ∧ joined z t i
def centre (p : ℕ) (z i : V) : ℤ := ∑ t : Box V, signP t.1 * br (fixed p z t i)
def away (p : ℕ) (z : V) (t : Box V) :=
    weight p z t * br (openBox p z t ∧ scattered z t)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
@[simp] lemma shift_join (a b : V ≃ W) (z i : V) (t : Box V) :
    joined (b z) (shift a b t) (a i) ↔ joined z t i := by
  simp only [joined,shift_P,b.apply_eq_iff_eq]

@[simp] lemma shift_fixed (a b : V ≃ W) (z i : V) (t : Box V) :
    fixed p (b z) (shift a b t) (a i) ↔ fixed p z t i := by simp only [fixed,shift_open,shift_join]

lemma shift_centre (a b : V ≃ W) (z i : V) :
    centre p (b z) (a i) = centre p z i := by
  exact (Fintype.sum_equiv (shift a b) _ _ fun _ => by rw [shift_sgn,shift_fixed]).symm

@[simp] lemma shift_away (a b : V ≃ W) (z : V) (t : Box V) :
    away p (b z) (shift a b t) = away p z t := by
  rw [away,away,shift_weight,shift_open]
  simp only [scattered,← a.exists_congr_right,shift_join]

end

lemma centre_four (hp : 5 ≤ p) :
    (p:ℤ)^4 ∣ centre p (none : Nodes p) none := by
  apply (show (p:ℤ)^4 ∣ (p:ℤ)^4*1 from dvd_mul_right _ _).trans
  refine four_gain hp _ _ ?_ ?_ (fun t => one_dvd _)
  · intro g t
    unfold spin
    rw [shift_sgn]
    have h := shift_fixed (p:=p) (rot g.1) (rot g.2) none none t
    rw [rot_none,rot_none] at h
    rw [h]
  · intro t hn
    rw [brF (fun h => hn h.1),mul_zero]

end Pivot
