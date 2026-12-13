import Mathlib
set_option autoImplicit false
noncomputable section
namespace Flags
open Finset Equiv Matrix
variable {r m t i j : ℕ}

def inside (j r : ℕ) : ℤ := (j:ℤ)*(r-j)

lemma peak (f : ℕ → ℕ → ℤ) (h0 : ∀ t ≤ m, f 0 t ≤ 0) (h1 : ∀ t ≤ m, f r t ≤ 0)
    (h2 : ∀ j ≤ r, f j 0 ≤ 0) (h3 : ∀ j ≤ r, f j m ≤ 0)
    (h4 : ∀ j t, j+1 < r → t+1 < m →
      2*f (j+1) (t+1) ≤ max (f (j+1) t + f (j+1) (t+2))
        (f j t + f (j+2) (t+2))) (hj : j ≤ r) (ht : t ≤ m) :
    f j t ≤ 0 := by
  let D := range (r+1) ×ˢ range (m+1)
  have hd : ∀ u v, (u,v) ∈ D ↔ u ≤ r ∧ v ≤ m := by simp [D]
  obtain ⟨⟨u,v⟩,hd',hmax⟩ := exists_max_image D (fun x => f x.1 x.2)
    ⟨(j,t),(hd _ _).mpr ⟨hj,ht⟩⟩
  have hh : ∀ a b, a ≤ r → b ≤ m → f a b ≤ f u v :=
    fun a b ha hb => hmax (a,b) ((hd _ _).mpr ⟨ha,hb⟩)
  refine (hh _ _ hj ht).trans ?_
  by_contra! hp
  have low (y : ℕ) (hy : y ≤ m) (x : ℕ) (hx : x ≤ r) : f x y < f u v := by
    induction y generalizing x with
    | zero => exact lt_of_le_of_lt (h2 x hx) hp
    | succ y ih =>
      rcases hy.eq_or_lt with h | h
      · rw [h]
        exact lt_of_le_of_lt (h3 x hx) hp
      cases x with
      | zero => exact lt_of_le_of_lt (h0 _ hy) hp
      | succ x =>
        rcases hx.eq_or_lt with e | e
        · rw [e]
          exact lt_of_le_of_lt (h1 _ hy) hp
        have ht0 := ih (by omega) x (by omega)
        have ht1 := ih (by omega) (x+1) hx
        have ht2 := hh (x+1) (y+2) (by omega) (by omega)
        have ht3 := hh (x+2) (y+2) (by omega) (by omega)
        have hl := le_max_iff.mp (h4 x y e h)
        omega
  obtain ⟨hu,hv⟩ := (hd _ _).mp hd'
  exact lt_irrefl _ (low _ hv _ hu)

lemma bounded (f : ℕ → ℕ → ℤ) (h0 : ∀ t ≤ m, f 0 t = 0) (h1 : ∀ t ≤ m, f r t = 0)
    (h2 : ∀ j ≤ r, f j 0 = 0) (h3 : ∀ j ≤ r, f j m = 0)
    (h4 : ∀ j t, j+1 < r → t+1 < m →
      2*f (j+1) (t+1) ≤ max (f (j+1) t + f (j+1) (t+2))
        (2 + f j t + f (j+2) (t+2))) (hj : j ≤ r) (ht : t ≤ m) :
    f j t ≤ inside j r := by
  have hn (a : ℕ) (ha : a ≤ r) : 0 ≤ inside a r :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast ha))
  refine sub_nonpos.mp (peak (r:=r) (m:=m) (fun a b => f a b - inside a r) ?_ ?_ ?_ ?_
    ?_ hj ht)
  · intro t h
    rw [h0 t h]
    exact sub_nonpos.mpr (hn _ (Nat.zero_le _))
  · intro t h
    rw [h1 t h]
    exact sub_nonpos.mpr (hn _ le_rfl)
  · intro a h
    rw [h2 a h]
    exact sub_nonpos.mpr (hn _ h)
  · intro a h
    rw [h3 a h]
    exact sub_nonpos.mpr (hn _ h)
  · intro a b ha hb
    have he : 2 * inside (a+1) r = 2 + inside a r + inside (a+2) r := by
      unfold inside
      push_cast
      ring
    have hh := le_max_iff.mp (h4 _ _ ha hb)
    rw [le_max_iff]
    omega

end Flags
