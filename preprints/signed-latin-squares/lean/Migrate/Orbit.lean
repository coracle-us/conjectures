import Migrate.Free
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Migrate
open Finset Equiv Trail Pivot
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


theorem five [Fact p.Prime] (hp : 5 ≤ p) :
    (p:ℤ)^5 ∣ ∑ t : Box (Nodes p), ∑ j, diff p none j t := by
  classical
  rw [pow_succ]
  apply sum_mem_of_fixed univ (fun g : H p => spin g) (spin_add (p:=p)) (spin_zero (p:=p))
    (fun _ _ _ => mem_univ _) (fun t => ∑ j, diff p none j t)
  · intro t _
    have im (g : H p) :
        (∑ j, diff p none j (spin g t)) = ∑ j, diff p none j t := by
      symm
      exact Fintype.sum_equiv (rot g.2) _ _ fun j =>
        (move_diff (rot g.1) (rot g.2) none j t p rfl rfl).symm
    simp_rw [im]
    rw [sum_const,card_univ,nsmul_eq_mul,cardH]
    exact mul_dvd_mul dvd_rfl (dvd_sum fun j _ => gain hp size none j t)
  · intro g gn
    unfold fixedSum
    apply dvd_sum
    intro t _
    split_ifs with h
    · apply dvd_sum
      intro j _
      have he : diff p none j t = 0 := by
        by_contra hn
        exact gn (free_x hp hn h)
      rw [he]
      exact dvd_zero _
    · exact dvd_zero _

end Migrate
