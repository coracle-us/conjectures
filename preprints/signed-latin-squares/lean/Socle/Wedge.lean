import Flags.Triangle
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}

lemma peak (F : ℕ → ℕ → ℤ) (h0 : ∀ s ≤ m, F 0 s ≤ 0)
    (h1 : ∀ a ≤ m, F a a ≤ 0) (h2 : ∀ a ≤ m, F a m ≤ 0)
    (h3 : ∀ a s, a < s → s+1 < m →
      2*F (a+1) (s+1) ≤ max (F (a+1) s + F (a+1) (s+2))
        (F a s + F (a+2) (s+2))) (hj : j ≤ t) (ht : t ≤ m) :
    F j t ≤ 0 := by
  let A := (range (m+1) ×ˢ range (m+1)).filter (fun w => w.1 ≤ w.2)
  have hd : ∀ a b, (a,b) ∈ A ↔ a ≤ b ∧ b ≤ m := by
    intro a b
    simp [A]
    omega
  obtain ⟨⟨u,v⟩,hd',hmax⟩ := exists_max_image A (fun w => F w.1 w.2)
    ⟨(j,t),(hd _ _).mpr ⟨hj,ht⟩⟩
  have hh : ∀ a b, a ≤ b → b ≤ m → F a b ≤ F u v :=
    fun a b ha hb => hmax (a,b) ((hd _ _).mpr ⟨ha,hb⟩)
  refine (hh _ _ hj ht).trans ?_
  by_contra! hp
  have low (y : ℕ) (hy : y ≤ m) (x : ℕ) (hx : x ≤ y) : F x y < F u v := by
    induction y generalizing x with
    | zero =>
      rw [Nat.eq_zero_of_le_zero hx]
      exact lt_of_le_of_lt (h0 _ hy) hp
    | succ y ih =>
      rcases hy.eq_or_lt with h | h
      · rw [h]
        exact lt_of_le_of_lt (h2 x (by omega)) hp
      rcases hx.eq_or_lt with rfl | e
      · exact lt_of_le_of_lt (h1 _ hy) hp
      cases x with
      | zero => exact lt_of_le_of_lt (h0 _ hy) hp
      | succ x =>
        have ht0 := ih (by omega) x (by omega)
        have ht1 := ih (by omega) (x+1) (by omega)
        have ht2 := hh (x+1) (y+2) (by omega) (by omega)
        have ht3 := hh (x+2) (y+2) (by omega) (by omega)
        have hl := le_max_iff.mp (h3 x y (by omega) h)
        omega
  obtain ⟨hu,hv⟩ := (hd _ _).mp hd'
  exact lt_irrefl _ (low _ hv _ hu)

def area (X : Grid m) : ℕ := ∑ a, ∑ b, X a b

def tail (X : Grid m) (a : Fin m) (s : ℕ) :=
  ∑ b, if b.val < s then 0 else X a b

def Later (X : Grid m) : Prop :=
  ∀ a b, a ≤ b → ∀ s, tail X a s ≤ tail X b s

def Binary (X : Grid m) : Prop := ∀ a b, X a b ≤ 1
variable {X : Grid m}

lemma tail_full (X : Grid m) (a : Fin m) : tail X a 0 = ∑ b, X a b := by simp [tail]

lemma tail_slope (h : Binary X) (a : Fin m) (s t : ℕ) :
    tail X a s ≤ tail X a t + (t-s) := by
  induction t with
  | zero =>
    rw [tail_full]
    have hh : tail X a s ≤ ∑ b, X a b := sum_le_sum fun _ _ => by split <;> omega
    omega
  | succ t ih =>
    by_cases hh : t+1 ≤ s
    · rw [tail,tail,Nat.sub_eq_zero_of_le hh,add_zero]
      apply sum_le_sum
      intro b _
      split_ifs <;> omega
    have hl : tail X a t ≤ tail X a (t+1) + 1 := by
      by_cases ht : t < m
      · have he : 1 = ∑ b : Fin m, if (⟨t,ht⟩ : Fin m) = b then (1:ℕ) else 0 := by simp
        conv => rhs; rhs; rw [he]
        rw [tail,tail,←sum_add_distrib]
        apply sum_le_sum
        intro b _
        have := h a b
        simp only [Fin.ext_iff]
        split_ifs <;> omega
      · simp [tail,fun b : Fin m => lt_of_lt_of_le b.isLt (show m ≤ t by omega),
          fun b : Fin m => lt_of_lt_of_le b.isLt (show m ≤ t+1 by omega)]
    omega

lemma counting (h : Binary X) (hc : Ordered (tr X)) (j : ℕ) (ht : t < m) :
    trunc X j (t+1) = trunc X j t + tail X ⟨t,ht⟩ (tall X j t) := by
  rw [trunc,trunc,tail,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [pref_succ _ _ ht,tr_apply,is_tall hc]
  have := h ⟨t,ht⟩ k
  split <;> omega

lemma counting' (h : Binary X) (hc : Ordered (tr X)) (j : ℕ) (ht : t < m) :
    trunc X j (t+1) = trunc X j t + tail X ⟨t,ht⟩ (tall X (j+1) (t+1)) := by
  rw [counting h hc j ht]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [is_tall hc,pref_succ _ _ ht,tr_apply]
  have := h ⟨t,ht⟩ k
  split_ifs <;> omega

lemma local_step (h : Binary X) (hr : Later X) (hc : Ordered (tr X)) (j : ℕ)
    (ht : t+1 < m) :
    2*profile X (j+1) (t+1) ≤ max
      (profile X (j+1) t + profile X (j+1) (t+2))
      (2 + profile X j t + profile X (j+2) (t+2)) := by
  have ht' : t < m := by omega
  have h1 := counting h hc (j+1) ht'
  have h2 := counting' h hc (j+1) ht
  have h3 := column_step X j t
  have h4 := column_step X (j+1) (t+2)
  have h5 := hr ⟨t,ht'⟩ ⟨t+1,ht⟩ (by simp) (tall X (j+2) (t+2))
  have h6 := tail_slope h ⟨t,ht'⟩ (tall X (j+1) t) (tall X (j+2) (t+2))
  have he (a : ℕ) : profile X (j+1) (a+1) - profile X (j+1) a =
      (trunc X (j+1) (a+1):ℤ) - trunc X (j+1) a - (j+1) := by
    simp only [profile,Nat.cast_add,Nat.cast_one]
    ring
  have hu := he t
  have hv := he (t+1)
  simp only [show t+1+1=t+2 from rfl,show j+1+1=j+2 from rfl] at h2 h4 hv
  rw [le_max_iff]
  omega
end Socle
