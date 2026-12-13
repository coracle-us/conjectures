import Summit.Sylow
import Summit.Exceptions
/-! High-degree control from scaled divisibility at all smaller orders. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat

variable {p n i : ℕ} [hp : Fact p.Prime]

lemma all_gaps (hp5 : 5 ≤ p) (n : ℕ) : Gap p n (loss p n) := by
  intro k q x hq hx
  subst n
  have he := surplus_eq (show 2 ≤ p by omega) (p^k*q) x
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    simp only [pow_zero,one_mul,Nat.sub_self,zero_mul,add_zero] at he ⊢
    have := short_order hp5 hq x
    omega
  have := other_order hp5 h hq x
  omega

theorem high_coeff (hp5 : 5 ≤ p) (sc : Scaled p) (hl : power p n ≤ i) :
    (p:ℤ)^(fac p n+power p n-loss p n) ∣ (liftAt p n).coeff i :=
  upper (by omega) sc (easy (by omega)) (all_gaps hp5 n) hl

end Summit
