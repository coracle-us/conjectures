import Onset.Cost
set_option autoImplicit false
noncomputable section
namespace Onset
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
variable {p r m n k a b d s t z : ℕ}


lemma combine [Fact p.Prime] {w : ℕ} (hw : w ≤ s) (hm : m < W p w)
    (hp : ∀ i < w, W p i ≤ m)
    (width : ∀ D : Table m, (p:ℤ)^(stable p (s+1) - loss p (s+1) m) ∣ signed (s+1) D)
    (degree : ∀ D : Table (m+1), (p:ℤ)^(stable p s - loss p s (m+1)) ∣ signed s D) :
    ∀ D : Table (m+1), (p:ℤ)^(stable p (s+1) - loss p (s+1) (m+1)) ∣ signed (s+1) D := by
  have h1 := lower_cost p s
  have h2 := stable_succ p s
  have h3 := loss_succ p s (m+1)
  have h4 := increase p (s+1) m w hp
  have h5 := mono p hw
  rcases costs (p:=p) hw with he | ⟨k,hk,hk'⟩
  · intro D
    apply Dvd.dvd.trans _ (first_derivative (p:=p) (by omega) degree D)
    apply pow_dvd_pow
    omega
  exact bridge width degree (d:=s-w) (k:=k) (by omega) (by omega) hk

theorem global_lower (p r m : ℕ) [Fact p.Prime] (D : Table m) :
    (p:ℤ)^(stable p r - loss p r m) ∣ signed r D := by
  induction r generalizing m with
  | zero => simp [stable]
  | succ s ih =>
    induction m with
    | zero =>
      rw [Nat.sub_eq_zero_of_le (origin p _),pow_zero]
      exact one_dvd _
    | succ m hw =>
      by_cases h : m < W p s
      · obtain ⟨w,hw',hm,hp⟩ := first_cross h
        exact combine hw' hm hp hw (ih (m+1)) D
      have hh := preserve_width hw (show m ≤ m+1 by omega) D
      rw [finish p (not_lt.mp h)] at hh
      rwa [finish p (by omega)]

lemma common_iff (p r m a : ℕ) : common p r m a ↔
    ∀ D : Table m, (p:ℤ)^a ∣ signed r D := Rect.common_eq p r m a

theorem gain : Step := by
  intro p r m a b d k z hp hw hg hz hk hl
  have : Fact p.Prime := ⟨hp⟩
  rw [common_iff] at hw hg ⊢
  exact bridge hw hg hz hk hl

theorem lower : Lower := by
  intro p r m hp
  have : Fact p.Prime := ⟨hp⟩
  rw [common_iff]
  exact global_lower p r m

theorem exact_onset : ExactOnset := by
  intro p r m hp hr hm
  have : Fact p.Prime := ⟨hp⟩
  cases r with
  | zero => omega
  | succ s =>
    rw [Nat.add_sub_cancel,common_iff,common_iff]
    refine ⟨⟨fun h => necessary hm h,?_⟩,?_⟩
    · intro h D
      have hh := global_lower p (s+1) m D
      rw [finish p h,Nat.sub_zero] at hh
      exact hh
    · intro h
      obtain ⟨D,hd⟩ := stable_upper p (s+1) m
      exact hd (h D)

end Onset
