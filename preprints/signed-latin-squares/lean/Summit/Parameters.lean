import Summit.Zoom
import Summit.Orbits
import Bridge.Statement
/-! Interface with the determinant and arithmetic parts of the argument. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat

def fac (p n : ℕ) := padicValNat p (n)!
def load (p k q x : ℕ) := (k+1)*q + fac p q + fac p x
def power (p n : ℕ) := ∑ i ∈ range (n-1), Bridge.h p (n-1) (i+1)
def liftAt (p n : ℕ) := zoom p (1-n) (circuitPolyStar n)

def Scaled (p : ℕ) := ∀ n : ℕ, (p:ℤ[X])^power p n ∣ liftAt p n
def Step (p : ℕ) := ∀ a x : ℕ, 0 < a → power p (x+p*a) ≤ a*(a-1+x)+power p x
def Gap (p n δ : ℕ) := ∀ k q x : ℕ, 0 < q → n=x+p*(p^k*q) →
    power p n + load p k q x + (p^k-1)*(load p k q x-1) ≤
      p^k*q*(p^k*q-1+x) + power p x + δ

variable {p n k q x u : ℕ} [hp : Fact p.Prime] {c : ℤ}

lemma copies_dvd (b : ℕ)
    (hd : p^n ∣ b * ((q)! * (p^k*p)^q * (x)!)) : p^(n-load p k q x) ∣ b := by
  by_cases hb : b=0
  · rw [hb]; exact dvd_zero _
  have hp0 := hp.out.pos
  rw [padicValNat_dvd_iff_le hb]
  rw [padicValNat_dvd_iff_le (by positivity),padicValNat.mul hb (by positivity),
    padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.factorial_ne_zero _) (by positivity),
    ← pow_succ,padicValNat.pow,padicValNat.pow,padicValNat.self hp.out.one_lt,
    mul_one,mul_comm q] at hd
  unfold load fac
  omega

omit hp in
lemma start (sc : Scaled p) (hc : ∃ y : ℤ, c=p*y+(1-(n:ℤ))) :
    Depth p c u (power p n) (circuitPolyStar n) := by
  obtain ⟨y,rfl⟩ := hc
  refine .piece 0 (power p n) (by simp) (by simp) ?_
  obtain ⟨f,hf⟩ := sc n
  rw [← Rotation.zoom_shift,← liftAt] 
  rw [hf,taylor_mul,taylor_pow,← C_eq_natCast,taylor_C]
  exact dvd_mul_right _ _

omit hp in
lemma shift_down {a : ℕ} (he : n=x+p*a) (hc : ∃ y : ℤ, c=p*y+(1-(n:ℤ))) :
    ∃ y : ℤ, c=p*y+(1-(x:ℤ)) := by
  obtain ⟨y,rfl⟩ := hc
  refine ⟨y-a,?_⟩
  rw [he]
  push_cast
  ring

section
variable [Stage p] {V A M : Type} [Fintype V] [DecidableEq V] [Fintype A] [Fintype M]

omit [DecidableEq V] in
lemma top_size (e : Space (H p*p) A M ≃ V) :
    Fintype.card V=Fintype.card M+p*(H p*Fintype.card A) := by
  rw [← Fintype.card_congr e]
  simp only [Space,Fintype.card_sum,Fintype.card_prod,ZMod.card]
  ring

variable [DecidableEq A] [DecidableEq M] {g : Perm V}
lemma extend (hp2 : p ≠ 2) (hu : H p ≤ u+1) (hA : 0 < Fintype.card A)
    {σ : Perm M} (hs : σ^(H p)=1) (e : Space (H p*p) A M ≃ V)
    (he : ∀ z, g (e z) = e (turn (H p*p) A σ z))
    (hw : Depth p c u (power p (Fintype.card M)) (fixed σ)) :
    Depth p c u (H p*Fintype.card A*(H p*Fintype.card A-1+Fintype.card M) +
        power p (Fintype.card M)) (fixed g) := by
  rw [Rotation.fixed_congr e _ g he, fixed_turn hs,mul_assoc (H p) (Fintype.card A),
    mul_comm (H p) (Fintype.card A)]
  exact (jet_pow_depth hu c (high_bound hp2 hA σ)).mul hw
end
end Summit
