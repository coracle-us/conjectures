/-
  PassSub.AdditiveReverseMex
  Unconditional resolution of Larsson-Manabe-Miyadera Conjecture 2 and the
  additive case of Conjecture 1 (`arXiv:2605.14321`, Section 7):
  For every m, delta >= 1, S(m, delta) = {m, m + delta, 2*m + delta} satisfies
  1. Global reverse-mex: vWall m (m + delta) x = mex {v(x+s1), v(x+s2), v(x+s3)}
     for ALL x >= 0 (hence Conjecture 2 holds globally).
  2. Condition (a) unconditionally for ALL m, delta >= 1.
-/

import PassSub.Defs

namespace PassSub

open AdditiveSub

private theorem mex_not_mem_of_len_le_three {xs : List Nat} (hlen : xs.length ≤ 3) :
    mex xs ∉ xs := by
  have hlt := mex_lt_four xs
  match hm : mex xs with
  | 0 => exact (mex_eq_zero_iff xs).1 hm
  | 1 => exact ((mex_eq_one_iff xs).1 hm).2
  | 2 => exact ((mex_eq_two_iff xs).1 hm).2.2
  | 3 => exact ((mex_eq_three_of_len_le_three hlen).1 hm).2.2.2
  | _ + 4 => omega

private theorem mex_mem_of_lt_of_len_le_three {xs : List Nat} (hlen : xs.length ≤ 3)
    {u : Nat} (hu : u < mex xs) : u ∈ xs := by
  have hlt := mex_lt_four xs
  match hm : mex xs with
  | 0 => omega
  | 1 =>
    have h0 : u = 0 := by omega
    subst h0; exact ((mex_eq_one_iff xs).1 hm).1
  | 2 =>
    have hcases : u = 0 ∨ u = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ((mex_eq_two_iff xs).1 hm).1
    · exact ((mex_eq_two_iff xs).1 hm).2.1
  | 3 =>
    have hcases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    have h3 := (mex_eq_three_of_len_le_three hlen).1 hm
    rcases hcases with rfl | rfl | rfl
    · exact h3.1
    · exact h3.2.1
    · exact h3.2.2.1
  | _ + 4 => omega

theorem mex3_eq_of_mem {a b c v : Nat} (hv : v < 4)
    (hne0 : a ≠ v) (hne1 : b ≠ v) (hne2 : c ≠ v)
    (hbelow : ∀ u, u < v → u = a ∨ u = b ∨ u = c) :
    mex3 a b c = v := by
  unfold mex3
  have hmem : ∀ u, (u = a ∨ u = b ∨ u = c) → u ∈ [a, b, c] := by
    intro u hu
    rcases hu with rfl | rfl | rfl <;> simp
  have hnotmem : v ∉ [a, b, c] := by
    intro hv_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem
    rcases hv_mem with rfl | rfl | rfl
    · exact hne0 rfl
    · exact hne1 rfl
    · exact hne2 rfl
  match v with
  | 0 => exact (mex_eq_zero_iff [a, b, c]).2 hnotmem
  | 1 => exact (mex_eq_one_iff [a, b, c]).2 ⟨hmem 0 (hbelow 0 (by omega)), hnotmem⟩
  | 2 =>
    exact (mex_eq_two_iff [a, b, c]).2
      ⟨hmem 0 (hbelow 0 (by omega)), hmem 1 (hbelow 1 (by omega)), hnotmem⟩
  | 3 =>
    exact (mex_eq_three_of_len_le_three (by simp)).2
      ⟨hmem 0 (hbelow 0 (by omega)), hmem 1 (hbelow 1 (by omega)),
       hmem 2 (hbelow 2 (by omega)), hnotmem⟩
  | _ + 4 => omega

private theorem vWall_self_eq {s1 s2 x : Nat} (hs1 : 0 < s1) (hs2 : 0 < s2) :
    vWall s1 s2 x = mex (wallOpts s1 s2 x) :=
  vWall_eq hs1 hs2 x

private theorem vWall_rev_ne {s1 s2 i x : Nat} (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hi : i = s1 ∨ i = s2 ∨ i = s1 + s2) :
    vWall s1 s2 (x + i) ≠ vWall s1 s2 x := by
  rw [vWall_self_eq hs1 hs2]
  intro heq
  apply mex_not_mem_of_len_le_three (wallOpts_length_le_three s1 s2 (x + i))
  rw [heq, mem_wallOpts_iff]
  rcases hi with rfl | rfl | rfl
  · left; exact ⟨by omega, by simp⟩
  · right; left; exact ⟨by omega, by simp⟩
  · right; right; exact ⟨by omega, by simp⟩

private theorem vWall_pred_of_three {s1 s2 x : Nat} (hs1 : 0 < s1) (hs2 : 0 < s2) (hlt : s1 < s2)
    (hx3 : vWall s1 s2 x = 3) :
    s1 ≤ x ∧ vWall s1 s2 (x - s1) = 2 := by
  have hx3' : 2 < mex (wallOpts s1 s2 x) := by
    rw [← vWall_self_eq hs1 hs2, hx3]; omega
  have hmem2 : 2 ∈ wallOpts s1 s2 x :=
    mex_mem_of_lt_of_len_le_three (wallOpts_length_le_three s1 s2 x) hx3'
  rw [mem_wallOpts_iff] at hmem2
  rcases hmem2 with ⟨hle1, hv1⟩ | ⟨hle2, hv2⟩ | ⟨hle3, hv3⟩
  · exact ⟨hle1, hv1⟩
  · exfalso
    have h0 : vWall s1 s2 x = 0 := by
      have := (vWall_eq_two_iff hs1 hs2 hlt (x - s2)).1 hv2
      have heq : x - s2 + s2 = x := Nat.sub_add_cancel hle2
      rw [heq] at this
      exact this
    omega
  · exfalso
    have h0 : vWall s1 s2 (x - s1) = 0 := by
      have := (vWall_eq_two_iff hs1 hs2 hlt (x - (s1 + s2))).1 hv3
      have heq : x - (s1 + s2) + s2 = x - s1 := by omega
      rw [heq] at this
      exact this
    have h1 : vWall s1 s2 x = 1 :=
      (vWall_eq_one_iff hs1 hs2 hlt x).2 ⟨by omega, h0⟩
    omega

/-- Global reverse-mex property for all additive 3-move subtraction games `S(m, delta)`:
    Conjecture 2 and the additive case of Conjecture 1 of `arXiv:2605.14321`. -/
theorem vWall_reverse_mex (hm : 0 < m) (hdel : 0 < delta) (x : Nat) :
    vWall m (m + delta) x =
      revMex3 (vWall m (m + delta)) m (m + delta) (2 * m + delta) x := by
  let s1 := m
  let s2 := m + delta
  let s3 := 2 * m + delta
  have hs1 : 0 < s1 := hm
  have hs2 : 0 < s2 := by omega
  have hlt : s1 < s2 := by omega
  have hs3_eq : s3 = s1 + s2 := by omega
  have hne1 : vWall s1 s2 (x + s1) ≠ vWall s1 s2 x :=
    vWall_rev_ne hs1 hs2 (Or.inl rfl)
  have hne2 : vWall s1 s2 (x + s2) ≠ vWall s1 s2 x :=
    vWall_rev_ne hs1 hs2 (Or.inr (Or.inl rfl))
  have hne3 : vWall s1 s2 (x + s3) ≠ vWall s1 s2 x := by
    rw [hs3_eq]
    exact vWall_rev_ne hs1 hs2 (Or.inr (Or.inr rfl))
  have hlt4 : vWall s1 s2 x < 4 := vWall_lt_four hs1 hs2 x
  unfold revMex3
  symm
  apply mex3_eq_of_mem hlt4 hne1 hne2 hne3
  match hv : vWall s1 s2 x with
  | 0 => intro u hu; omega
  | 1 =>
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    have hxs1_lt4 : vWall s1 s2 (x + s1) < 4 := vWall_lt_four hs1 hs2 (x + s1)
    have hxs1_ne1 : vWall s1 s2 (x + s1) ≠ 1 := by rw [← hv]; exact hne1
    have hxs1_ne3 : vWall s1 s2 (x + s1) ≠ 3 := by
      intro h3
      obtain ⟨_, h2⟩ := vWall_pred_of_three hs1 hs2 hlt h3
      have heq : x + s1 - s1 = x := by omega
      rw [heq, hv] at h2
      omega
    have h02 : vWall s1 s2 (x + s1) = 0 ∨ vWall s1 s2 (x + s1) = 2 := by omega
    rcases h02 with h0 | h2
    · left; exact h0.symm
    · right; right
      have hxs3_zero := (vWall_eq_two_iff hs1 hs2 hlt (x + s1)).1 h2
      have heq : x + s1 + s2 = x + s3 := by omega
      rw [heq] at hxs3_zero
      exact hxs3_zero.symm
  | 2 =>
    intro u hu
    have hxs2_zero : vWall s1 s2 (x + s2) = 0 :=
      (vWall_eq_two_iff hs1 hs2 hlt x).1 hv
    have hxs3_one : vWall s1 s2 (x + s3) = 1 := by
      rw [vWall_eq_one_iff hs1 hs2 hlt (x + s3)]
      refine ⟨by omega, ?_⟩
      have heq : x + s3 - s1 = x + s2 := by omega
      rw [heq]
      exact hxs2_zero
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · right; left; exact hxs2_zero.symm
    · right; right; exact hxs3_one.symm
  | 3 =>
    intro u hu
    obtain ⟨hx_ge, hpred2⟩ := vWall_pred_of_three hs1 hs2 hlt hv
    have hxs2_lt4 : vWall s1 s2 (x + s2) < 4 := vWall_lt_four hs1 hs2 (x + s2)
    have hxs2_ne3 : vWall s1 s2 (x + s2) ≠ 3 := by rw [← hv]; exact hne2
    have hxs2_ne0 : vWall s1 s2 (x + s2) ≠ 0 := by
      intro h0
      have h2 := (vWall_eq_two_iff hs1 hs2 hlt x).2 h0
      omega
    have hxs2_ne2 : vWall s1 s2 (x + s2) ≠ 2 := by
      rw [vWall_self_eq hs1 hs2]
      intro heq
      apply mex_not_mem_of_len_le_three (wallOpts_length_le_three s1 s2 (x + s2))
      rw [heq, mem_wallOpts_iff]
      right; right
      refine ⟨by omega, ?_⟩
      have heq2 : x + s2 - (s1 + s2) = x - s1 := by omega
      rw [heq2]
      exact hpred2
    have hxs2_one : vWall s1 s2 (x + s2) = 1 := by omega
    have hxs1_lt4 : vWall s1 s2 (x + s1) < 4 := vWall_lt_four hs1 hs2 (x + s1)
    have hxs1_ne3 : vWall s1 s2 (x + s1) ≠ 3 := by rw [← hv]; exact hne1
    have hxs1_ne1 : vWall s1 s2 (x + s1) ≠ 1 := by
      intro h1
      have h0 := (vWall_eq_one_iff hs1 hs2 hlt (x + s1)).1 h1 |>.2
      have heq : x + s1 - s1 = x := by omega
      rw [heq] at h0
      omega
    have hxs3_lt4 : vWall s1 s2 (x + s3) < 4 := vWall_lt_four hs1 hs2 (x + s3)
    have hxs3_ne3 : vWall s1 s2 (x + s3) ≠ 3 := by rw [← hv]; exact hne3
    have hxs3_ne1 : vWall s1 s2 (x + s3) ≠ 1 := by
      intro h1
      have h0 := (vWall_eq_one_iff hs1 hs2 hlt (x + s3)).1 h1 |>.2
      have heq : x + s3 - s1 = x + s2 := by omega
      rw [heq] at h0
      omega
    have hxs1_ne_xs3 : vWall s1 s2 (x + s1) ≠ vWall s1 s2 (x + s3) := by
      have heq : x + s3 = (x + s1) + s2 := by omega
      rw [heq]
      exact (vWall_rev_ne hs1 hs2 (Or.inr (Or.inl rfl))).symm
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
    · have h0_case : vWall s1 s2 (x + s1) = 0 ∨ vWall s1 s2 (x + s3) = 0 := by omega
      rcases h0_case with h | h
      · left; exact h.symm
      · right; right; exact h.symm
    · right; left; exact hxs2_one.symm
    · have h2_case : vWall s1 s2 (x + s1) = 2 ∨ vWall s1 s2 (x + s3) = 2 := by omega
      rcases h2_case with h | h
      · left; exact h.symm
      · right; right; exact h.symm
  | _ + 4 => omega

/-- For every `m, delta >= 1`, `vWall m (m + delta)` satisfies Condition `(a)` on its
    pure period `pPeriod m delta`. -/
theorem additive_satisfies_cond_a (hm : 0 < m) (hdel : 0 < delta) :
    SatisfiesCondA (vWall m (m + delta)) 0 (pPeriod m delta) m (2 * m + delta) := by
  have hp : 0 < pPeriod m delta := pPeriod_pos hm hdel
  have hs1 : 0 < m := hm
  have hs2 : 0 < m + delta := by omega
  have hlt : m < m + delta := by omega
  refine ⟨hp, ?_⟩
  intro w d hw h0 hd hd_even hprev hmid
  simp only [Nat.zero_add] at h0 hprev hmid ⊢
  let p := pPeriod m delta
  have hp_ge : 2 * m + delta + 1 ≤ p := pPeriod_ge_s3_add_one hm hdel
  let W := w + d * p
  have hdp_ge : d * m ≤ d * p := Nat.mul_le_mul_left d (by omega)
  have hvw : ∀ k, k ≤ d → vWall m (m + delta) (W - k * m) =
      vWall m (m + delta) (subMod w (k * m) (pPeriod m delta)) := by
    intro k hk
    have hkm_le : k * m ≤ d * m := Nat.mul_le_mul_right m hk
    have hle : k * m ≤ W := by omega
    have hsub_eq : subMod W (k * m) (pPeriod m delta) = subMod w (k * m) (pPeriod m delta) := by
      unfold subMod
      have hmod := Nat.mod_lt (k * m) hp
      have heq : W + pPeriod m delta - (k * m) % pPeriod m delta =
          (w + pPeriod m delta - (k * m) % pPeriod m delta) + d * pPeriod m delta := by
        dsimp only [W, p]
        omega
      rw [heq, Nat.add_mul_mod_self_right]
    rw [vWall_mod_pPeriod hm hdel (W - k * m)]
    change vWall m (m + delta) ((W - k * m) % (pPeriod m delta)) =
      vWall m (m + delta) (subMod w (k * m) (pPeriod m delta))
    rw [← add_subMod_eq hp hle, hsub_eq]
  have hW0 : vWall m (m + delta) W = 0 := by
    have := hvw 0 (Nat.zero_le d)
    rw [Nat.zero_mul, Nat.sub_zero, subMod_zero, Nat.mod_eq_of_lt hw] at this
    rw [this, h0]
  have hWd0 : vWall m (m + delta) (W - d * m) = 0 := by
    rw [hvw d (Nat.le_refl d), hprev]
  have hmidW : ∀ k, 1 ≤ k → k < d → vWall m (m + delta) (W - k * m) ≠ 0 := by
    intro k hk1 hkd
    rw [hvw k (Nat.le_of_lt hkd)]
    exact hmid k hk1 hkd
  have h_dm1 : vWall m (m + delta) (W - (d - 1) * m) = 1 := by
    have hdm1_eq : (d - 1) * m + m = d * m := by
      rw [← Nat.succ_mul]; congr 1; omega
    rw [vWall_eq_one_iff hs1 hs2 hlt]
    refine ⟨by omega, ?_⟩
    have heq : W - (d - 1) * m - m = W - d * m := by omega
    rw [heq]
    exact hWd0
  -- Along j = d - 2 down to 1 (i.e. t <= d - 3), vWall (W - j * m) alternates 2, 3, 2, 3, ...
  have h_alt : ∀ t, t ≤ d - 3 →
      vWall m (m + delta) (W - (d - 2 - t) * m) = if t % 2 = 0 then 2 else 3 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.zero_mod, ↓reduceIte, Nat.sub_zero]
      have hpos : 1 ≤ d - 2 ∧ d - 2 < d := by omega
      have hne0 := hmidW (d - 2) hpos.1 hpos.2
      have hlt4 := vWall_lt_four hs1 hs2 (W - (d - 2) * m)
      have hdm2_eq : (d - 2) * m + m = (d - 1) * m := by
        rw [← Nat.succ_mul]; congr 1; omega
      have hdm2_le : (d - 2) * m ≤ d * m := Nat.mul_le_mul_right m (by omega)
      have hne1 : vWall m (m + delta) (W - (d - 2) * m) ≠ 1 := by
        intro h1
        have h0' := (vWall_eq_one_iff hs1 hs2 hlt _).1 h1 |>.2
        have heq : W - (d - 2) * m - m = W - (d - 1) * m := by omega
        rw [heq, h_dm1] at h0'; omega
      have hne3 : vWall m (m + delta) (W - (d - 2) * m) ≠ 3 := by
        intro h3
        obtain ⟨_, h2⟩ := vWall_pred_of_three hs1 hs2 hlt h3
        have heq : W - (d - 2) * m - m = W - (d - 1) * m := by omega
        rw [heq, h_dm1] at h2; omega
      omega
    | succ t ih =>
      intro htd
      have ih' := ih (by omega)
      have hpos : 1 ≤ d - 2 - (t + 1) ∧ d - 2 - (t + 1) < d := by omega
      have hne0 := hmidW _ hpos.1 hpos.2
      have hlt4 := vWall_lt_four hs1 hs2 (W - (d - 2 - (t + 1)) * m)
      have hle_step : (d - 2 - t) * m ≤ d * m := Nat.mul_le_mul_right m (by omega)
      have hsucc_eq : (d - 2 - (t + 1)) * m + m = (d - 2 - t) * m := by
        rw [← Nat.succ_mul]; congr 1; omega
      have hstep : W - (d - 2 - (t + 1)) * m - m = W - (d - 2 - t) * m := by omega
      have hne1 : vWall m (m + delta) (W - (d - 2 - (t + 1)) * m) ≠ 1 := by
        intro h1
        have h0' := (vWall_eq_one_iff hs1 hs2 hlt _).1 h1 |>.2
        rw [hstep] at h0'
        have hk2 : 1 ≤ d - 2 - t ∧ d - 2 - t < d := by omega
        exact hmidW _ hk2.1 hk2.2 h0'
      have hne_prev : vWall m (m + delta) (W - (d - 2 - (t + 1)) * m) ≠
          vWall m (m + delta) (W - (d - 2 - t) * m) := by
        have heq : W - (d - 2 - (t + 1)) * m = W - (d - 2 - t) * m + m := by omega
        rw [heq]
        exact vWall_rev_ne hs1 hs2 (Or.inl rfl)
      rw [ih'] at hne_prev
      by_cases ht2 : t % 2 = 0
      · have hs2' : (t + 1) % 2 ≠ 0 := by omega
        simp only [ht2, ↓reduceIte] at hne_prev
        simp only [hs2', ↓reduceIte]
        omega
      · have hs2' : (t + 1) % 2 = 0 := by omega
        simp only [ht2, ↓reduceIte] at hne_prev
        simp only [hs2', ↓reduceIte]
        omega
  -- Instantiate t = d - 4 (which is even since d >= 4 is even) -> W - 2*m has nimber 2
  have h_w2m : vWall m (m + delta) (W - 2 * m) = 2 := by
    have ht := h_alt (d - 4) (by omega)
    have hidx : d - 2 - (d - 4) = 2 := by omega
    have hev : (d - 4) % 2 = 0 := by omega
    rw [hidx] at ht
    simp only [hev, ↓reduceIte] at ht
    exact ht
  -- Thus z2: vWall (W - 2*m + (m + delta)) = 0
  have hz2_W : vWall m (m + delta) (W - 2 * m + (m + delta)) = 0 :=
    (vWall_eq_two_iff hs1 hs2 hlt (W - 2 * m)).1 h_w2m
  -- And z1: vWall (W + (m + delta)) != 0 (otherwise vWall W = 2)
  have hz1_W : vWall m (m + delta) (W + (m + delta)) ≠ 0 := by
    intro h0'
    have h2 := (vWall_eq_two_iff hs1 hs2 hlt W).2 h0'
    omega
  constructor
  · have hmod1 : (W + (m + delta)) % pPeriod m delta =
        subMod (w + (2 * m + delta)) m (pPeriod m delta) := by
      have hle : m ≤ W + (2 * m + delta) := by omega
      have h1 : subMod (W + (2 * m + delta)) m (pPeriod m delta) =
          subMod (w + (2 * m + delta)) m (pPeriod m delta) := by
        unfold subMod
        have hmod := Nat.mod_lt m hp
        have heq : W + (2 * m + delta) + pPeriod m delta - m % pPeriod m delta =
            (w + (2 * m + delta) + pPeriod m delta - m % pPeriod m delta) + d * pPeriod m delta := by
          dsimp only [W, p]
          omega
        rw [heq, Nat.add_mul_mod_self_right]
      rw [← h1, add_subMod_eq hp hle]
      congr 1; omega
    rw [vWall_mod_pPeriod hm hdel (W + (m + delta)), hmod1] at hz1_W
    exact hz1_W
  · have h3m_le : 3 * m ≤ W + (2 * m + delta) := by
      have h2m : 2 * m ≤ d * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hmod2 : (W - 2 * m + (m + delta)) % pPeriod m delta =
        subMod (w + (2 * m + delta)) (3 * m) (pPeriod m delta) := by
      have h1 : subMod (W + (2 * m + delta)) (3 * m) (pPeriod m delta) =
          subMod (w + (2 * m + delta)) (3 * m) (pPeriod m delta) := by
        unfold subMod
        have hmod := Nat.mod_lt (3 * m) hp
        have heq : W + (2 * m + delta) + pPeriod m delta - (3 * m) % pPeriod m delta =
            (w + (2 * m + delta) + pPeriod m delta - (3 * m) % pPeriod m delta) + d * pPeriod m delta := by
          dsimp only [W, p]
          omega
        rw [heq, Nat.add_mul_mod_self_right]
      rw [← h1, add_subMod_eq hp h3m_le]
      have h2m : 2 * m ≤ d * m := Nat.mul_le_mul_right m (by omega)
      congr 1; omega
    rw [vWall_mod_pPeriod hm hdel (W - 2 * m + (m + delta)), hmod2] at hz2_W
    exact hz2_W

end PassSub
