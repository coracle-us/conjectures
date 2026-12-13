import Pivot.Orbits
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


lemma asc_p (p : ℕ) {i : ℕ} (a : 0 < i) : p ∣ p.ascFactorial i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Nat.ascFactorial_succ]
    by_cases h : i=0
    · subst i
      simp
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

omit [Fintype V] in
lemma pivot_gain (p : ℕ) (z : V) (P : Pack V) (i : V) (k : K) (hi : P k i = z) :
   (p:ℤ) ∣ (p.ascFactorial #(marks z (arm P i)) : ℤ) := by
  exact_mod_cast asc_p _ (card_pos.mpr ⟨k,(mem_marks ..).mpr hi⟩)

lemma scattered_two (p : ℕ) (z : V) (t : Box V)
    (hs : scattered z t) : (p:ℤ)^2 ∣ weight p z t := by
  obtain ⟨i,hi⟩ := (t.1 0).surjective z
  have hn : ¬∀ k, t.1 k i = z := fun h => hs ⟨i,h⟩
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  obtain ⟨j,hj⟩ := (t.1 k).surjective z
  have jne : j ≠ i := by rintro rfl; contradiction
  apply dvd_mul_of_dvd_right
  rw [sq,← mul_prod_erase _ _ (mem_univ i)]
  exact mul_dvd_mul (pivot_gain _ _ _ i 0 hi)
    ((pivot_gain _ _ _ j k hj).trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨jne,mem_univ j⟩)))

lemma away_six [Fact p.Prime] (hp : 5 ≤ p) :
    (p:ℤ)^6 ∣ ∑ t : Box (Nodes p), away p none t := by
  rw [show 6=4+2 by decide,pow_add]
  refine four_gain hp _ _ ?_ ?_ ?_
  · intro g t
    simpa only [rot_none,spin] using shift_away (p:=p) (rot g.1) (rot g.2) none t
  · intro t hn
    rw [away,brF (fun h => hn h.1),mul_zero]
  · intro t
    by_cases he : scattered none t
    · exact dvd_mul_of_dvd_left (scattered_two p _ t he) _
    · rw [away,brF (fun h => he h.2),mul_zero]
      exact dvd_zero _

end Pivot
