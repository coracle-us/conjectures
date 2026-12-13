import Trail.One
/-! # The contribution at and above valuation three -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}

open Classical

lemma fixedSum_filter {G S : Type} [DecidableEq S] (s : Finset S) (f : G → S → S) (w : S → ℤ) (t : G) :
    fixedSum s f w t = ∑ x ∈ s with f t x = x, w x := by
  rw [fixedSum,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : f t x = x <;> simp [e]

lemma both_axis {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0)
    (h₁ : turn (axis true x) a = a) (h₂ : turn (axis false y) a = a) :
    ∀ g, turn g a = a := by
  intro g
  have he : g = (g true/x) • axis true x + (g false/y) • axis false y := by
    ext b; cases b <;> simp [axis,div_mul_cancel₀ _ hx,div_mul_cancel₀ _ hy]
  rw [he,turn_add,turn_scale h₂,turn_scale h₁]

def spin (b : Bool) (x : ZMod p) := turn (axis b x)

lemma high_step (S : Finset (Table (Nodes p))) (b : Bool)
    (hs : ∀ a ∈ S, ∀ g, turn g a ∈ S) (h3 : ∀ a ∈ S, (p:ℤ)^3 ∣ err p a)
    (hf : ∀ t : ZMod p, t ≠ 0 → (p:ℤ)^4 ∣ ∑ a ∈ S with spin b t a = a, err p a) :
    (p:ℤ)^4 ∣ ∑ a ∈ S, err p a := by
  apply sum_mem_of_fixed S (spin b) (by intro x y a; rw [spin,axis_add,turn_add]; rfl)
    (by simp [spin]) (fun a ha _ => hs a ha _) _ _
  · intro a ha
    simp only [spin,turn,err_move,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    rw [pow_succ']
    exact mul_dvd_mul dvd_rfl (h3 a ha)
  · intro t ht
    rw [fixedSum_filter]
    exact hf t ht

theorem high (hp : 3 ≤ p) (S : Finset (Table (Nodes p)))
    (hs : ∀ a ∈ S, ∀ g, turn g a ∈ S) (h3 : ∀ a ∈ S, (p:ℤ)^3 ∣ err p a)
    (hg : ∀ a ∈ S, good a) : (p:ℤ)^4 ∣ ∑ a ∈ S, err p a := by
  apply high_step S true hs h3
  intro t ht
  apply high_step _ false _ (fun a ha => h3 a (mem_filter.mp ha).1)
  · intro u hu
    apply dvd_sum
    intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    obtain ⟨h0,h1⟩ := mem_filter.mp h1
    exact universal_four hp (hg a h0) (both_axis ht hu h1 h2)
  · intro a ha g
    obtain ⟨h0,h1⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hs a h0 g,(turn_comm _ _ _).trans (congrArg (turn g) h1)⟩

end Trail
