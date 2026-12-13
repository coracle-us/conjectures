import Pivot.Bridge
import Pivot.Statement
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


lemma form {N : ℕ} [NeZero N] (t : Box (Fin N)) :
    fixed p 0 t 0 ↔ PivotSheet.allowed (p-2) t := by
  constructor
  · rintro ⟨⟨hd,h⟩,e⟩
    refine ⟨hd,e,?_⟩
    intro i hi
    have hn (k : K) : arm t.1 i k ≠ 0 :=
      fun he => hi ((t.1 k).injective (he.trans (e k).symm))
    exact ⟨fun k l => (h i).1 k l (hn k),fun k hx =>
      (h i).2 k (hn k) ((mem_line ..).mpr hx)⟩
  · rintro ⟨hd,e,h⟩
    refine ⟨⟨hd,?_⟩,e⟩
    intro i
    by_cases hi : i=0
    · subst i
      simp [clear,arm,e]
    · exact ⟨fun _ _ _ f => (h i hi).1 f,fun k _ hx =>
        (h i hi).2 k ((mem_line ..).mp hx)⟩

lemma transfer [Fact p.Prime] :
    centre p (none : Nodes p) none = PivotSheet.K p := by
  classical
  let e : Nodes p ≃ Fin (2*p+1) := Fintype.equivFinOfCardEq size
  let f := e.trans (swap (e none) 0)
  have he := shift_centre (p:=p) f f none none
  have hf : f none = 0 := by simp [f]
  rw [hf] at he
  rw [← he,centre,PivotSheet.K]
  exact sum_congr rfl fun t _ => by
    rw [form]
    by_cases ht : PivotSheet.allowed (p-2) t <;> simp [ht,PivotSheet.sgn,signP,br]

lemma close (hp : 5 ≤ p) (x y : ℤ)
    (hy : (p:ℤ)^4 ∣ y)
    (h : (p:ℤ)^2 * x ≡ 6*(p:ℤ)*y [ZMOD (p:ℤ)^6]) :
    (p:ℤ)^3 ∣ x ∧ x / (p:ℤ)^3 ≡ 6*(y / (p:ℤ)^4) [ZMOD (p:ℤ)] := by
  have nz : (p:ℤ) ≠ 0 := by omega
  have e : x ≡ (p:ℤ)^3 * (6 * (y / (p:ℤ)^4)) [ZMOD (p:ℤ)^4] := by
    apply Int.ModEq.mul_left_cancel' (pow_ne_zero 2 nz)
    rw [← pow_add]
    convert h using 1
    calc
       _ = 6*(p:ℤ) * ((p:ℤ)^4 * (y/(p:ℤ)^4)) := by ring
       _ = _ := by rw [Int.mul_ediv_cancel' hy]
  have hd : (p:ℤ)^3 ∣ x := by
    have he := e.of_dvd (pow_dvd_pow (p:ℤ) (show 3 ≤ 4 by decide))
    exact Int.modEq_zero_iff_dvd.mp (he.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  refine ⟨hd,?_⟩
  apply Int.ModEq.mul_left_cancel' (pow_ne_zero 3 nz)
  rw [Int.mul_ediv_cancel' hd,← pow_succ]
  exact e

theorem reduction : PivotSheet.Reduction := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hy,hk⟩ := reduce_both h
  let e : Nodes p ≃ Fin (2*p+1) := Fintype.equivFinOfCardEq size
  rw [transfer] at hy
  rw [total_transfer e e,equals_four,transfer] at hk
  have he : FourSheet.signedSum (2*p+1) (p-2) = four (Fin (2*p+1)) (p-2) := sameF p
  rw [← he] at hk
  exact ⟨hy,close h _ _ hy (((fourMatchings p hp h).2.1).trans hk)⟩

end Pivot
