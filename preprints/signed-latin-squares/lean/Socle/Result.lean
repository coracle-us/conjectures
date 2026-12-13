import Socle.Monomial
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

namespace Generic
open MvPolynomial

variable (R : Type u) [CommRing R] [Nontrivial R]

lemma lower {Q : ℕ} (hn : n ≤ m) (hk : k ≤ n) (hq : 0 < Q) (hpos : 0 < k ∨ h = 0) :
    ¬ Included R m n k Q h (limit m k Q h) := by
  let Z := pad n (matrix R m k)
  let f : S R m n →+* S R m k := eval₂Hom C (fun i => Z i.1 i.2)
  have he : (matrix R m n).map f = Z := by
    ext i j
    simp only [matrix,Matrix.map_apply,of_apply,f,eval₂Hom_X']
  have hz : kills k Z := (few_columns (matrix R m k)).pad n
  have hm : Ideal.map f (minors R m n k) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker,minors,Ideal.span_le]
    rintro _ ⟨⟨a,b⟩,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,RingHom.map_det]
    change (((matrix R m n).map f).submatrix a b).det = 0
    rw [he,hz]
  intro hi
  have ht := Ideal.map_mono (f:=f) hi
  rw [Ideal.map_pow,entries_map,Ideal.map_sup,hm,bot_sup_eq,Ideal.map_pow,
    entries_map,he] at ht
  unfold Z at ht
  rw [pad_entries _ hk (by decide : 0 < 1),pad_entries _ hk hq] at ht
  exact lower_free R hq hpos (hk.trans hn) ht

theorem sharp : Sharp.{u} := by
  intro p hp S _ _ _ m n k e h D hn hk hpos
  have hp' := (Fact.out : p.Prime).pos
  constructor
  · intro hc
    by_contra! hD
    exact lower S hn hk (pow_pos hp' e) hpos ((Ideal.pow_le_pow_right hD).trans hc)
  · intro hD
    exact (Ideal.pow_le_pow_right hD).trans (upper S hn k e h)

lemma last_exact [Fact p.Prime] [CharP R p] (hn : n ≤ m) (hk : k ≤ n) (e : ℕ) :
    Last R m n k (p^e) = m*k*(p^e-1) := by
  have he : {D : ℕ | ¬ Included R m n k (p^e) 0 D} = Set.Iic (m*k*(p^e-1)) := by
    ext D
    simp only [Set.mem_ofPred_eq,Set.mem_Iic,
      sharp p R m n k e 0 D hn hk (Or.inr rfl),limit,mul_zero,add_zero,not_lt]
  rw [Last,he,csSup_Iic]

open Filter
theorem diagonal : DiagonalThreshold.{u} := by
  intro p hp S _ _ _ m n k hn hk
  have h1 := (Fact.out : p.Prime).one_lt
  have h2 : (1:ℝ) < p := by exact_mod_cast h1
  have hs := last_exact (p:=p) S hn hk
  refine ⟨hs,?_⟩
  simp only [hs]
  have hc := tendsto_const_nhds (x:=(m:ℝ)*k) (f:=atTop (α:=ℕ))
  have hu := hc.sub (hc.div_atTop (tendsto_pow_atTop_atTop_of_one_lt h2))
  rw [sub_zero] at hu
  refine hu.congr' (Eventually.of_forall fun e => ?_)
  have he : 1 ≤ p^e := pow_pos (by omega : 0 < p) e
  push_cast [Nat.cast_sub he]
  have hz : (p:ℝ)^e ≠ 0 := by positivity
  field_simp

end Generic
end Socle
