/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import StableContent
import Rect.CommonTime

/-! Link each theorem to the Mathlib-only statement sheet. -/
set_option autoImplicit false
open Finset AlonTarsiConstants StableContent
open scoped Nat
namespace Rect

lemma stable_entry {m : ℕ} (r : ℕ) (D : Table m) : Entry r D = signed r D := by
  rw [Entry,signed,mfact,Nat.cast_prod,Fintype.prod_prod_type]
  rfl

lemma common_eq (p r m h : ℕ) : Common p r m h ↔
    ∀ D : Table m, (p : ℤ)^h ∣ signed r D := by simp only [Common,stable_entry]

theorem transfer : Recurrence := by
  intro p r m a b c d hp ha hb hc hq hf
  let _ : Fact p.Prime := ⟨hp⟩
  rw [common_eq] at ha hb hc ⊢
  refine permanent_step ha hb hc ?_ hf
  intro k hk hkm
  rw [factorialMin_eq hk]
  exact hq k hk hkm

theorem growth : Progress := by
  intro p r m hp hm
  let _ : Fact p.Prime := ⟨hp⟩
  rw [common_eq]
  exact stable_lower p r hm

theorem upper_limit : StableContent.Sharp := by
  intro p r m hp _
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,h⟩ := stable_upper p r m
  have hn : (detX m ^ r).coeff D ≠ 0 := by
    intro hz
    apply h
    simp [signed,hz]
  refine ⟨D, ⟨coeff_detX_pow_rowSum hn,coeff_detX_pow_colSum hn⟩,?_⟩
  rw [stable_entry]
  exact h

theorem wide : Threshold := by
  intro p r m hp hm
  let _ : Fact p.Prime := ⟨hp⟩
  rw [common_eq]
  exact stable_wide p r hm

theorem comparison : Ceiling := by
  refine ⟨?_,stable_two⟩
  intro p r hp
  let _ : Fact p.Prime := ⟨hp⟩
  exact stable_le p r

theorem linear : StableContent.Linear := by
  intro p r m hp
  let _ : Fact p.Prime := ⟨hp⟩
  rw [common_eq]
  exact linear_lower p r m

theorem delay : StableContent.Necessary := by
  intro p r m hp hr hm h
  let _ : Fact p.Prime := ⟨hp⟩
  cases r with
  | zero => omega
  | succ s =>
    rw [common_eq] at h
    exact necessary hm h

theorem simultaneous : StableContent.First := by
  intro r m hr hm
  cases r with
  | zero => omega
  | succ s =>
    simp only [common_eq,Nat.add_sub_cancel]
    exact first_stable s m hm

theorem stability : StableContent.Result :=
  ⟨transfer,growth,upper_limit,wide,comparison,linear,delay,simultaneous⟩

end Rect
