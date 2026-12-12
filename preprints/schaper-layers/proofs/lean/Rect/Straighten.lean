/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Paint

/-!
# Weighted integral straightening of a permanent

Suppose every k-fold alternating sum of an integer weight on permutations,
times p^(μ_p(n,k)), is divisible by z. Then the unsigned total is divisible
by z. This avoids a theorem about determinantal ideals over finite rings.
-/

open Finset Equiv AlonTarsiConstants
noncomputable section
namespace Rect

variable {p n k : ℕ} {z : ℤ}

lemma cost_anti [hp : Fact p.Prime] {i j : ℕ} (hi : 0 < i) (h : i ≤ j) :
    factorialMin p n j ≤ factorialMin p n i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ?_ ih
    rw [factorialMin_eq (by omega), factorialMin_eq (by omega)]
    exact sum_le_sum fun l _ => cost_width j n l hp.out.one_lt (by omega)

def Pays (p : ℕ) (z : ℤ) (w : Perm (Fin n) → ℤ) : Prop :=
  ∀ (k : ℕ) (_ : 0 < k) (e : Fin k ↪ Fin n) (σ : Perm (Fin n)),
    z ∣ (p : ℤ)^factorialMin p n k * alt w σ e

lemma Pays.leading {w : Perm (Fin n) → ℤ} (hw : Pays p z w)
    {σ : Perm (Fin n)} (hs : ∀ τ, key τ < key σ → z ∣ w τ)
    (hk : 0 < k) {e : Fin k ↪ Fin n}
    (he : ∀ π : Perm (Fin k), π ≠ 1 → key (σ * π.viaEmbedding e) < key σ) :
    z ∣ (p : ℤ)^factorialMin p n k * w σ := by
  have H := hw k hk e σ
  let f := fun π : Perm (Fin k) => sgn π * w (σ * π.viaEmbedding e)
  have hrest : z ∣ ∑ π ∈ univ.erase 1, f π :=
    dvd_sum (fun π hπ => dvd_mul_of_dvd_right (hs _ (he π (mem_erase.mp hπ).1)) _)
  have hone : f 1 = w σ := by
    have hh : (1 : Perm (Fin k)).viaEmbedding e = 1 := map_one (Perm.viaEmbeddingHom e)
    simp [f,hh,sgn]
  change z ∣ _ * ∑ π, f π at H
  rw [← add_sum_erase univ f (mem_univ 1), hone, mul_add] at H
  exact (dvd_add_left (dvd_mul_of_dvd_right hrest _)).mp H

lemma Pays.remove [Fact p.Prime] {w : Perm (Fin n) → ℤ} (hw : Pays p z w)
    (σ : Perm (Fin n)) (c : Fin n → Fin k)
    (hd : z ∣ (p : ℤ)^factorialMin p n k * w σ) :
    Pays p z (fun τ => w τ - w σ * paint σ c τ) := by
  intro l hl e τ
  have h : alt (fun ρ => w ρ - w σ * paint σ c ρ) τ e =
      alt w τ e - w σ * alt (paint σ c) τ e := by
    rw [alt,alt,alt,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun π _ => ?_
    ring
  rw [h,mul_sub]
  refine dvd_sub (hw l hl e τ) ?_
  by_cases hkl : k < l
  · simp [alt_paint _ _ _ _ hkl]
  rw [← mul_assoc]
  exact dvd_mul_of_dvd_left (hd.trans (mul_dvd_mul_right
    (pow_dvd_pow _ (cost_anti hl (by omega))) _)) _

private lemma close [Fact p.Prime] (hn : 0 < n) (S : Finset (Perm (Fin n))) :
    ∀ w, Pays p z w →
      (∀ σ ∈ S, ∀ τ, key σ ≤ key τ → τ ∈ S) →
      (∀ τ ∉ S, z ∣ w τ) → z ∣ ∑ τ, w τ := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro w hw hS hdiv
    by_cases hne : S.Nonempty
    · obtain ⟨σ,hσ,hfirst⟩ := exists_min_image S key hne
      obtain ⟨k,e,c,hk,he,hc⟩ := longest σ hn
      have hs : ∀ τ, key τ < key σ → z ∣ w τ :=
        fun τ ht => hdiv τ (fun h => ht.not_ge (hfirst τ h))
      have hd := hw.leading hs hk he
      have htot : z ∣ w σ * ∑ τ, paint σ c τ := by
        rw [mul_comm]
        exact hd.trans (mul_dvd_mul_right (paint_dvd p σ c) _)
      have hsub := ih (S.erase σ) (erase_ssubset hσ) _ (hw.remove σ c hd)
      have hU : ∀ ρ ∈ S.erase σ, ∀ τ, key ρ ≤ key τ → τ ∈ S.erase σ := by
        intro ρ hρ τ hle
        obtain ⟨hne',hm⟩ := mem_erase.mp hρ
        refine mem_erase.mpr ⟨?_,hS ρ hm τ hle⟩
        rintro rfl
        exact hne' (key_injective (le_antisymm hle (hfirst ρ hm)))
      have hZ : ∀ τ ∉ S.erase σ, z ∣ w τ - w σ * paint σ c τ := by
        intro τ ht
        by_cases heq : τ = σ
        · simp [heq]
        have hout : τ ∉ S := fun h => ht (mem_erase.mpr ⟨heq,h⟩)
        have hz : paint σ c τ = 0 := ite_eq_right fun h =>
          hout (hS σ hσ τ (colors_later hc h))
        simpa only [hz,mul_zero,sub_zero] using hdiv τ hout
      have H := hsub hU hZ
      rw [sum_sub_distrib,←mul_sum] at H
      exact (dvd_sub_left htot).mp H
    · exact dvd_sum fun τ _ => hdiv τ (fun h => hne ⟨τ,h⟩)

theorem straighten [Fact p.Prime] (hn : 0 < n) (w : Perm (Fin n) → ℤ)
    (hw : Pays p z w) : z ∣ ∑ τ, w τ :=
  close hn univ w hw (by simp) (by simp)

end Rect
end
