import Socle.Ideal
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

def pad (w : ℕ) (Z : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin w) R :=
  of fun i j => if h : j.val < n then Z i ⟨j.val,h⟩ else 0

lemma kills.pad {Z : Matrix (Fin m) (Fin n) R} (hz : kills k Z) (w : ℕ) :
    kills k (Socle.pad w Z) := by
  intro a b
  by_cases hb : ∀ j, (b j).val < n
  · let c : Fin (k+1) → Fin n := fun j => ⟨(b j).val,hb j⟩
    have he : (Socle.pad w Z).submatrix a b = Z.submatrix a c := by
      ext i j
      simp [Socle.pad,hb,c]
    rw [he,hz]
  push Not at hb
  obtain ⟨j,hj⟩ := hb
  rw [det_apply']
  apply sum_eq_zero
  intro σ _
  have he : ∏ i, ((Socle.pad w Z).submatrix a b) (σ i) i = 0 := by
    apply prod_eq_zero (mem_univ j)
    simp [Socle.pad,not_lt.mpr hj]
  rw [he,mul_zero]

lemma few_columns (Z : Matrix (Fin m) (Fin k) R) : kills k Z := by
  intro a b
  have hn : ¬ Function.Injective b := fun h => by
    have := Fintype.card_le_of_injective b h
    simp at this
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,hb,hne⟩ := hn
  apply det_zero_of_column_eq hne
  intro c
  simp [hb]

lemma pad_entries (Z : Matrix (Fin m) (Fin n) R) {w : ℕ}
    (hn : n ≤ w) (hq : 0 < d) : entries (pad w Z) d = entries Z d := by
  apply le_antisymm
  · rw [entries,Ideal.span_le]
    rintro _ ⟨⟨a,b⟩,rfl⟩
    simp only [pad,of_apply,SetLike.mem_coe]
    split
    · exact entry _ _ _ _
    · rw [zero_pow hq.ne']
      exact Ideal.zero_mem _
  · rw [entries,Ideal.span_le]
    rintro _ ⟨⟨a,b⟩,rfl⟩
    simpa [pad] using entry (pad w Z) d a (Fin.castLE hn b)

theorem universal : Containment.{u} := by
  intro p hp S _ _ m n k e h Z hn hz
  have hp' := (Fact.out : p.Prime).pos
  have hh := square (p:=p) (hz.pad m) e h
  rw [pad_entries _ hn (by decide : 0 < 1),pad_entries _ hn (pow_pos hp' e)] at hh
  exact hh

namespace Generic
variable (R : Type u) [CommRing R]

lemma minors_kill (m n k : ℕ) (K : Ideal (S R m n)) (hk : minors R m n k ≤ K) :
    kills k ((matrix R m n).map (Ideal.Quotient.mk K)) := by
  intro a b
  have hh : ((matrix R m n).submatrix a b).det ∈ K :=
    hk (Ideal.subset_span ⟨(a,b),rfl⟩)
  rw [←Ideal.Quotient.eq_zero_iff_mem,RingHom.map_det] at hh
  exact hh

lemma upper [Fact p.Prime] [CharP R p] (hn : n ≤ m) (k e h : ℕ) :
    Included R m n k (p^e) h (limit m k (p^e) h+1) := by
  let K := minors R m n k ⊔ entries (matrix R m n) (p^e) ^ (h+1)
  change _ ≤ K
  by_cases ht : K = ⊤
  · rw [ht]
    exact le_top
  have : CharP (S R m n ⧸ K) p := quotient_char ht
  have hc := universal p _ m n k e h _ hn (minors_kill R m n k K le_sup_left)
  have hm : entries (matrix R m n) (p^e) ^ (h+1) ≤ K := le_sup_right
  rw [←map_zero_criterion,Ideal.map_pow,entries_map] at hm ⊢
  exact bot_unique (hc.trans_eq hm)
end Generic
end Socle
