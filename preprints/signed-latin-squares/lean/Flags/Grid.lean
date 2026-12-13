import Mathlib
set_option autoImplicit false
noncomputable section
namespace Flags
open Finset Equiv Matrix
variable {r m t i j : ℕ}

abbrev Grid (m : ℕ) := Fin m → Fin m → ℕ

def tr (X : Grid m) : Grid m := fun i j => X j i
@[simp] lemma tr_apply (X : Grid m) (i j : Fin m) : tr X i j = X j i := rfl
@[simp] lemma tr_tr (X : Grid m) : tr (tr X) = X := rfl

structure Regular (r : ℕ) (X : Grid m) : Prop where
  small : ∀ i j, X i j ≤ 1
  row : ∀ i, ∑ j, X i j = r
  col : ∀ j, ∑ i, X i j = r

theorem Regular.flip {X : Grid m} (h : Regular r X) : Regular r (tr X) :=
  ⟨fun i j => h.small j i,h.col,h.row⟩

def pref (X : Grid m) (i : Fin m) (t : ℕ) :=
  ∑ j, if j.val < t then X i j else 0

def Ordered (X : Grid m) : Prop :=
  ∀ i k, i ≤ k → ∀ t, pref X k t ≤ pref X i t

variable {X : Grid m}
lemma pref_zero (X : Grid m) (i : Fin m) : pref X i 0 = 0 := by simp [pref]
lemma pref_monotone (X : Grid m) (i : Fin m) : Monotone (pref X i) := by
  intro s t h
  apply sum_le_sum
  intro j _
  split_ifs <;> omega

lemma pref_full (h : Regular r X) (i : Fin m) (ht : m ≤ t) : pref X i t = r := by
  simp [pref,fun j : Fin m => lt_of_lt_of_le j.isLt ht,h.row]

lemma pref_succ (X : Grid m) (i : Fin m) (ht : t < m) :
    pref X i (t+1) = pref X i t + X i ⟨t,ht⟩ := by
  have H : X i ⟨t,ht⟩ = ∑ j : Fin m, if (⟨t,ht⟩ : Fin m) = j then X i j else 0 := by simp
  rw [H,pref,pref,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Fin.ext_iff]
  split_ifs <;> omega

lemma pref_slope (h : Regular r X) (i : Fin m) (s t : ℕ) :
    pref X i t ≤ pref X i s + (t-s) := by
  induction t with
  | zero => simp [pref_zero]
  | succ t ih =>
    by_cases ht : t < m
    · rw [pref_succ _ _ ht]
      have := h.small i ⟨t,ht⟩
      by_cases hts : t+1 ≤ s
      · have := pref_monotone X i hts
        rw [pref_succ _ _ ht] at this
        omega
      omega
    · have he : pref X i (t+1) = pref X i t := by
        rw [pref_full h _ (by omega),pref_full h _ (by omega)]
      omega


def tall (X : Grid m) (j t : ℕ) : ℕ :=
  #{k : Fin m | j ≤ pref (tr X) k t}

lemma is_tall (ho : Ordered (tr X)) (j t : ℕ) (k : Fin m) :
    k.val < tall X j t ↔ j ≤ pref (tr X) k t := by
  let A := univ.filter (fun u => j ≤ pref (tr X) u t)
  change k.val < A.card ↔ _
  constructor
  · contrapose!
    intro hk
    have hs : A ⊆ Iio k := by
      intro u hu
      simp only [A,mem_filter] at hu
      apply mem_Iio.mpr
      exact lt_of_not_ge fun hn => hk.not_ge (le_trans hu.2 (ho k u hn t))
    simpa using card_le_card hs
  · intro hk
    have hs : Iic k ⊆ A := by
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,le_trans hk (ho _ _ (mem_Iic.mp hu) _)⟩
    have := card_le_card hs
    rwa [Fin.card_Iic] at this

def trunc (X : Grid m) (j t : ℕ) : ℕ :=
  ∑ k, min j (pref (tr X) k t)

lemma taller (X : Grid m) (j t : ℕ) :
    trunc X (j+1) t = trunc X j t + tall X (j+1) t := by
  have he : tall X (j+1) t =
      ∑ k, if j+1 ≤ pref (tr X) k t then (1:ℕ) else 0 := by simp [sum_boole,tall]
  rw [he,trunc,trunc,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  split <;> omega

lemma trunc_total (h : Regular r X) (t : ℕ) (ht : t ≤ m) : trunc X r t = t*r := by
  have he : ∀ k, pref (tr X) k t ≤ r := by
    intro k
    exact (pref_monotone (tr X) k ht).trans_eq (pref_full h.flip k le_rfl)
  simp only [trunc,fun k => min_eq_right (he k)]
  simp only [pref,tr_apply]
  rw [sum_comm]
  simp only [sum_ite_irrel,h.row,sum_const_zero,←sum_filter,sum_const,smul_eq_mul]
  by_cases hm : t < m
  · have hh : univ.filter (fun a : Fin m => a.val < t) = Iio (⟨t,hm⟩ : Fin m) := by
      ext; simp [Fin.lt_def]
    rw [hh,Fin.card_Iio]
  · have hh : univ.filter (fun a : Fin m => a.val < t) = univ := by
      ext a; simp [show a.val < t by omega]
    rw [hh,card_univ,Fintype.card_fin,show t=m by omega]

end Flags
