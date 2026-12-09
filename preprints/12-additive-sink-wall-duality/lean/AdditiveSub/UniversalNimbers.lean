/-
  AdditiveSub.UniversalNimbers
  Theorems 1 & 2: Universal characterization of ALL nimber classes {0, 1, 2, 3}
  for any 3-move additive subtraction game S = {s1, s2, s1 + s2} (0 < s1 < s2)
  under both Wall and Sink conventions, with ZERO periodicity assumptions.
-/

import AdditiveSub.Defs

namespace AdditiveSub

/-! ## Helper membership characterizations for `wallOpts` and `sinkOpts` -/

theorem mem_wallOpts_iff {s1 s2 x v : Nat} :
    v ∈ wallOpts s1 s2 x ↔
      (s1 ≤ x ∧ vWall s1 s2 (x - s1) = v) ∨
      (s2 ≤ x ∧ vWall s1 s2 (x - s2) = v) ∨
      (s1 + s2 ≤ x ∧ vWall s1 s2 (x - (s1 + s2)) = v) := by
  unfold wallOpts
  simp only [List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · split at h <;> simp at h; left; exact ⟨by assumption, h.symm⟩
    · split at h <;> simp at h; right; left; exact ⟨by assumption, h.symm⟩
    · split at h <;> simp at h; right; right; exact ⟨by assumption, h.symm⟩
  · rintro (⟨hle, hv⟩ | ⟨hle, hv⟩ | ⟨hle, hv⟩)
    · left; left; simp [hle, hv]
    · left; right; simp [hle, hv]
    · right; simp [hle, hv]

theorem mem_sinkOpts_iff {s1 s2 y v : Nat} :
    v ∈ sinkOpts s1 s2 y ↔
      vSink s1 s2 (y - s1) = v ∨
      vSink s1 s2 (y - s2) = v ∨
      vSink s1 s2 (y - (s1 + s2)) = v := by
  unfold sinkOpts
  simp [eq_comm]

/-! ## Theorem 1: Universal Additive Wall Nimber Theorem -/

theorem vWall_eq_zero_iff (hs1 : 0 < s1) (hs2 : 0 < s2) (x : Nat) :
    vWall s1 s2 x = 0 ↔
      (s1 ≤ x → vWall s1 s2 (x - s1) ≠ 0) ∧
      (s2 ≤ x → vWall s1 s2 (x - s2) ≠ 0) ∧
      (s1 + s2 ≤ x → vWall s1 s2 (x - (s1 + s2)) ≠ 0) := by
  rw [vWall_eq_mex_wallOpts hs1 hs2 x, mex_eq_zero_iff, mem_wallOpts_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro hle heq; exact h (Or.inl ⟨hle, heq⟩)
    · intro hle heq; exact h (Or.inr (Or.inl ⟨hle, heq⟩))
    · intro hle heq; exact h (Or.inr (Or.inr ⟨hle, heq⟩))
  · rintro ⟨h1, h2, h3⟩ (⟨hle, heq⟩ | ⟨hle, heq⟩ | ⟨hle, heq⟩)
    · exact h1 hle heq
    · exact h2 hle heq
    · exact h3 hle heq

/-- General Ferguson pairing (zero -> one shift): holds for any 0 < s1 < s2. -/
theorem vWall_eq_one_iff (hs1 : 0 < s1) (hs2 : 0 < s2) (hlt : s1 < s2) (x : Nat) :
    vWall s1 s2 x = 1 ↔ s1 ≤ x ∧ vWall s1 s2 (x - s1) = 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    constructor
    · intro hv1
      rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_one_iff] at hv1
      rcases hv1 with ⟨h0mem, h1nmem⟩
      rw [mem_wallOpts_iff] at h0mem
      have hs1x : s1 ≤ x := by
        rcases h0mem with ⟨hle, _⟩ | ⟨hle, _⟩ | ⟨hle, _⟩ <;> omega
      refine ⟨hs1x, ?_⟩
      by_cases hzero_eq : vWall s1 s2 (x - s1) = 0
      · exact hzero_eq
      exfalso
      have hne1 : vWall s1 s2 (x - s1) ≠ 1 := by
        intro heq1
        exact h1nmem ((mem_wallOpts_iff).2 (Or.inl ⟨hs1x, heq1⟩))
      have h0in : 0 ∈ wallOpts s1 s2 (x - s1) := by
        by_cases hmem : 0 ∈ wallOpts s1 s2 (x - s1)
        · exact hmem
        · exfalso
          have heq0 : vWall s1 s2 (x - s1) = 0 := by
            rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_zero_iff]; exact hmem
          exact hzero_eq heq0
      rw [mem_wallOpts_iff] at h0in
      rcases h0in with ⟨hsub, hzero⟩ | ⟨hsub, hzero⟩ | ⟨hsub, hzero⟩
      · have hlt_x : x - s1 < x := by omega
        have heq1 : vWall s1 s2 (x - s1) = 1 := (ih (x - s1) hlt_x).2 ⟨hsub, hzero⟩
        exact hne1 heq1
      · have hlt_x : x - s2 < x := by omega
        have hsub' : s1 ≤ x - s2 := by omega
        have heq_sub : (x - s2) - s1 = (x - s1) - s2 := by omega
        rw [← heq_sub] at hzero
        have heq1 : vWall s1 s2 (x - s2) = 1 := (ih (x - s2) hlt_x).2 ⟨hsub', hzero⟩
        exact h1nmem ((mem_wallOpts_iff).2 (Or.inr (Or.inl ⟨by omega, heq1⟩)))
      · have hlt_x : x - (s1 + s2) < x := by omega
        have hsub' : s1 ≤ x - (s1 + s2) := by omega
        have heq_sub : (x - (s1 + s2)) - s1 = (x - s1) - (s1 + s2) := by omega
        rw [← heq_sub] at hzero
        have heq1 : vWall s1 s2 (x - (s1 + s2)) = 1 :=
          (ih (x - (s1 + s2)) hlt_x).2 ⟨hsub', hzero⟩
        exact h1nmem ((mem_wallOpts_iff).2 (Or.inr (Or.inr ⟨by omega, heq1⟩)))
    · rintro ⟨hs1x, hz⟩
      rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_one_iff]
      refine ⟨(mem_wallOpts_iff).2 (Or.inl ⟨hs1x, hz⟩), ?_⟩
      intro h1in
      rw [mem_wallOpts_iff] at h1in
      rcases h1in with ⟨_, heq1⟩ | ⟨hle2, heq1⟩ | ⟨hle3, heq1⟩
      · omega
      · have hlt_x : x - s2 < x := by omega
        obtain ⟨hsub, hzero⟩ := (ih (x - s2) hlt_x).1 heq1
        have hz_eq := (vWall_eq_zero_iff hs1 hs2 (x - s1)).1 hz
        have : vWall s1 s2 ((x - s1) - s2) ≠ 0 := hz_eq.2.1 (by omega)
        have heq_sub : (x - s2) - s1 = (x - s1) - s2 := by omega
        rw [heq_sub] at hzero
        exact this hzero
      · have hlt_x : x - (s1 + s2) < x := by omega
        obtain ⟨hsub, hzero⟩ := (ih (x - (s1 + s2)) hlt_x).1 heq1
        have hz_eq := (vWall_eq_zero_iff hs1 hs2 (x - s1)).1 hz
        have : vWall s1 s2 ((x - s1) - (s1 + s2)) ≠ 0 := hz_eq.2.2 (by omega)
        have heq_sub : (x - (s1 + s2)) - s1 = (x - s1) - (s1 + s2) := by omega
        rw [heq_sub] at hzero
        exact this hzero

/-- Universal Wall 2-shift: for y >= s2, vWall y = 0 <-> vWall (y - s2) = 2. -/
theorem vWall_eq_zero_iff_sub_s2_eq_two (hs1 : 0 < s1) (hs2 : 0 < s2) (hlt : s1 < s2) (y : Nat)
    (hy : s2 ≤ y) :
    vWall s1 s2 y = 0 ↔ vWall s1 s2 (y - s2) = 2 := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    constructor
    · intro hy0
      have h0_spec := (vWall_eq_zero_iff hs1 hs2 y).1 hy0
      have hx_ne0 : vWall s1 s2 (y - s2) ≠ 0 := h0_spec.2.1 hy
      have hx_ne1 : vWall s1 s2 (y - s2) ≠ 1 := by
        intro hx1
        obtain ⟨hs1x, hxs1⟩ := (vWall_eq_one_iff hs1 hs2 hlt (y - s2)).1 hx1
        have hy3 : s1 + s2 ≤ y := by omega
        have := h0_spec.2.2 hy3
        have heq : y - (s1 + s2) = (y - s2) - s1 := by omega
        rw [heq] at this
        exact this hxs1
      have h0in : 0 ∈ wallOpts s1 s2 (y - s2) := by
        by_cases hmem : 0 ∈ wallOpts s1 s2 (y - s2)
        · exact hmem
        · exfalso
          have : vWall s1 s2 (y - s2) = 0 := by
            rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_zero_iff]; exact hmem
          exact hx_ne0 this
      have h1in : 1 ∈ wallOpts s1 s2 (y - s2) := by
        by_cases hmem : 1 ∈ wallOpts s1 s2 (y - s2)
        · exact hmem
        · exfalso
          have : vWall s1 s2 (y - s2) = 1 := by
            rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_one_iff]; exact ⟨h0in, hmem⟩
          exact hx_ne1 this
      have h2notin : 2 ∉ wallOpts s1 s2 (y - s2) := by
        intro h2in
        rw [mem_wallOpts_iff] at h2in
        rcases h2in with ⟨hle, heq2⟩ | ⟨hle, heq2⟩ | ⟨hle, heq2⟩
        · have hy1 : y - s1 < y := by omega
          have hs2_y1 : s2 ≤ y - s1 := by omega
          have heq_sub : (y - s1) - s2 = (y - s2) - s1 := by omega
          rw [← heq_sub] at heq2
          have hy1_0 := (ih (y - s1) hy1 hs2_y1).2 heq2
          exact h0_spec.1 (by omega) hy1_0
        · have hy2 : y - s2 < y := by omega
          have hs2_y2 : s2 ≤ y - s2 := by omega
          have heq_sub : (y - s2) - s2 = (y - s2) - s2 := rfl
          have hy2_0 := (ih (y - s2) hy2 hs2_y2).2 heq2
          exact h0_spec.2.1 (by omega) hy2_0
        · have hy3 : y - (s1 + s2) < y := by omega
          have hs2_y3 : s2 ≤ y - (s1 + s2) := by omega
          have heq_sub : (y - (s1 + s2)) - s2 = (y - s2) - (s1 + s2) := by omega
          rw [← heq_sub] at heq2
          have hy3_0 := (ih (y - (s1 + s2)) hy3 hs2_y3).2 heq2
          exact h0_spec.2.2 (by omega) hy3_0
      rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_two_iff]
      exact ⟨h0in, h1in, h2notin⟩
    · intro hx2
      rw [vWall_eq_mex_wallOpts hs1 hs2 (y - s2), mex_eq_two_iff] at hx2
      rcases hx2 with ⟨h0in, h1in, h2notin⟩
      have hs1x : s1 ≤ y - s2 := by
        rw [mem_wallOpts_iff] at h0in
        rcases h0in with ⟨hle, _⟩ | ⟨hle, _⟩ | ⟨hle, _⟩ <;> omega
      rw [vWall_eq_zero_iff hs1 hs2 y]
      refine ⟨?_, ?_, ?_⟩
      · intro _ hy1_0
        have hy1_lt : y - s1 < y := by omega
        have hs2_y1 : s2 ≤ y - s1 := by omega
        have h2 := (ih (y - s1) hy1_lt hs2_y1).1 hy1_0
        have heq : (y - s1) - s2 = (y - s2) - s1 := by omega
        rw [heq] at h2
        exact h2notin ((mem_wallOpts_iff).2 (Or.inl ⟨hs1x, h2⟩))
      · intro _ hy2_0
        have : vWall s1 s2 (y - s2) = 2 := by
          rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_two_iff]; exact ⟨h0in, h1in, h2notin⟩
        omega
      · intro _ hy3_0
        have heq : (y - s2) - s1 = y - (s1 + s2) := by omega
        have hx1 : vWall s1 s2 (y - s2) = 1 :=
          (vWall_eq_one_iff hs1 hs2 hlt (y - s2)).2 ⟨hs1x, by rw [heq]; exact hy3_0⟩
        have : vWall s1 s2 (y - s2) = 2 := by
          rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_two_iff]; exact ⟨h0in, h1in, h2notin⟩
        omega

theorem vWall_eq_two_iff (hs1 : 0 < s1) (hs2 : 0 < s2) (hlt : s1 < s2) (x : Nat) :
    vWall s1 s2 x = 2 ↔ vWall s1 s2 (x + s2) = 0 := by
  have h := vWall_eq_zero_iff_sub_s2_eq_two hs1 hs2 hlt (x + s2) (by omega)
  have heq : (x + s2) - s2 = x := by omega
  rw [heq] at h
  exact h.symm

theorem vWall_eq_three_iff (hs1 : 0 < s1) (hs2 : 0 < s2) (hlt : s1 < s2) (x : Nat) :
    vWall s1 s2 x = 3 ↔
      vWall s1 s2 x ≠ 0 ∧ ¬(s1 ≤ x ∧ vWall s1 s2 (x - s1) = 0) ∧ vWall s1 s2 (x + s2) ≠ 0 := by
  have hlt4 := vWall_lt_four hs1 hs2 x
  have h1 := vWall_eq_one_iff hs1 hs2 hlt x
  have h2 := vWall_eq_two_iff hs1 hs2 hlt x
  omega

/-! ## Theorem 2: Althöfer–Bültermann Translation & Universal Additive Sink Nimbers -/

theorem vSink_eq_zero_iff (hs1 : 0 < s1) (hs2 : 0 < s2) (y : Nat) (hy : 0 < y) :
    vSink s1 s2 y = 0 ↔ s1 + s2 + 1 ≤ y ∧ vWall s1 s2 (y - (s1 + s2) - 1) = 0 := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hle : y ≤ s1 + s2
    · constructor
      · intro h0
        rw [vSink_eq hs1 hs2 hy, mex_eq_zero_iff, mem_sinkOpts_iff] at h0
        exfalso
        apply h0
        right; right
        have hz : y - (s1 + s2) = 0 := by omega
        rw [hz, vSink_zero]
      · intro ⟨hbig, _⟩; omega
    · have hbig : s1 + s2 + 1 ≤ y := by omega
      have hsub_lt1 : y - s1 < y := by omega
      have hsub_lt2 : y - s2 < y := by omega
      have hsub_lt3 : y - (s1 + s2) < y := by omega
      have hpos1 : 0 < y - s1 := by omega
      have hpos2 : 0 < y - s2 := by omega
      have hpos3 : 0 < y - (s1 + s2) := by omega
      rw [vSink_eq hs1 hs2 hy, mex_eq_zero_iff, mem_sinkOpts_iff]
      rw [vWall_eq_zero_iff hs1 hs2 (y - (s1 + s2) - 1)]
      constructor
      · intro hns
        refine ⟨hbig, ?_, ?_, ?_⟩
        · intro hs1x heq
          apply hns; left
          rw [ih (y - s1) hsub_lt1 hpos1]
          have heq' : (y - s1) - (s1 + s2) - 1 = (y - (s1 + s2) - 1) - s1 := by omega
          rw [heq']
          exact ⟨by omega, heq⟩
        · intro hs2x heq
          apply hns; right; left
          rw [ih (y - s2) hsub_lt2 hpos2]
          have heq' : (y - s2) - (s1 + s2) - 1 = (y - (s1 + s2) - 1) - s2 := by omega
          rw [heq']
          exact ⟨by omega, heq⟩
        · intro hs3x heq
          apply hns; right; right
          rw [ih (y - (s1 + s2)) hsub_lt3 hpos3]
          have heq' : (y - (s1 + s2)) - (s1 + s2) - 1 = (y - (s1 + s2) - 1) - (s1 + s2) := by omega
          rw [heq']
          exact ⟨by omega, heq⟩
      · rintro ⟨_, hw1, hw2, hw3⟩ (hs | hs | hs)
        · rw [ih (y - s1) hsub_lt1 hpos1] at hs
          rcases hs with ⟨hle1, hw⟩
          have heq' : (y - s1) - (s1 + s2) - 1 = (y - (s1 + s2) - 1) - s1 := by omega
          rw [heq'] at hw
          exact hw1 (by omega) hw
        · rw [ih (y - s2) hsub_lt2 hpos2] at hs
          rcases hs with ⟨hle2, hw⟩
          have heq' : (y - s2) - (s1 + s2) - 1 = (y - (s1 + s2) - 1) - s2 := by omega
          rw [heq'] at hw
          exact hw2 (by omega) hw
        · rw [ih (y - (s1 + s2)) hsub_lt3 hpos3] at hs
          rcases hs with ⟨hle3, hw⟩
          have heq' : (y - (s1 + s2)) - (s1 + s2) - 1 = (y - (s1 + s2) - 1) - (s1 + s2) := by omega
          rw [heq'] at hw
          exact hw3 (by omega) hw

theorem vSink_eq_one_iff_shift (hs1 : 0 < s1) (hs2 : 0 < s2) (z : Nat) (hz : s1 + s2 + 1 ≤ z) :
    vSink s1 s2 z = 0 ↔ vSink s1 s2 (z - (s1 + s2)) = 1 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    have hypos : 0 < z - (s1 + s2) := by omega
    constructor
    · intro hz0
      have hz_opts : 0 ∉ sinkOpts s1 s2 z := by
        rw [vSink_eq hs1 hs2 (by omega), mex_eq_zero_iff] at hz0; exact hz0
      have hy_ne0 : vSink s1 s2 (z - (s1 + s2)) ≠ 0 := by
        intro heq; exact hz_opts ((mem_sinkOpts_iff).2 (Or.inr (Or.inr heq)))
      by_cases hy_eq1 : vSink s1 s2 (z - (s1 + s2)) = 1
      · exact hy_eq1
      exfalso
      have h1in : 1 ∈ sinkOpts s1 s2 (z - (s1 + s2)) := by
        by_cases hmem : 1 ∈ sinkOpts s1 s2 (z - (s1 + s2))
        · exact hmem
        · exfalso
          have : vSink s1 s2 (z - (s1 + s2)) = 1 := by
            rw [vSink_eq hs1 hs2 hypos, mex_eq_one_iff]
            refine ⟨?_, hmem⟩
            by_cases h0mem : 0 ∈ sinkOpts s1 s2 (z - (s1 + s2))
            · exact h0mem
            · exfalso
              have : vSink s1 s2 (z - (s1 + s2)) = 0 := by
                rw [vSink_eq hs1 hs2 hypos, mex_eq_zero_iff]; exact h0mem
              exact hy_ne0 this
          exact hy_eq1 this
      rw [mem_sinkOpts_iff] at h1in
      rcases h1in with h1 | h1 | h1
      · have hpos1 : 0 < (z - (s1 + s2)) - s1 := by
          by_cases h0 : (z - (s1 + s2)) - s1 = 0
          · rw [h0, vSink_zero] at h1; omega
          · omega
        have hz1_lt : z - s1 < z := by omega
        have hz1_big : s1 + s2 + 1 ≤ z - s1 := by omega
        have heq : (z - s1) - (s1 + s2) = (z - (s1 + s2)) - s1 := by omega
        rw [← heq] at h1
        have := (ih (z - s1) hz1_lt hz1_big).2 h1
        exact hz_opts ((mem_sinkOpts_iff).2 (Or.inl this))
      · have hpos2 : 0 < (z - (s1 + s2)) - s2 := by
          by_cases h0 : (z - (s1 + s2)) - s2 = 0
          · rw [h0, vSink_zero] at h1; omega
          · omega
        have hz2_lt : z - s2 < z := by omega
        have hz2_big : s1 + s2 + 1 ≤ z - s2 := by omega
        have heq : (z - s2) - (s1 + s2) = (z - (s1 + s2)) - s2 := by omega
        rw [← heq] at h1
        have := (ih (z - s2) hz2_lt hz2_big).2 h1
        exact hz_opts ((mem_sinkOpts_iff).2 (Or.inr (Or.inl this)))
      · have hpos3 : 0 < (z - (s1 + s2)) - (s1 + s2) := by
          by_cases h0 : (z - (s1 + s2)) - (s1 + s2) = 0
          · rw [h0, vSink_zero] at h1; omega
          · omega
        have hz3_lt : z - (s1 + s2) < z := by omega
        have hz3_big : s1 + s2 + 1 ≤ z - (s1 + s2) := by omega
        have heq : (z - (s1 + s2)) - (s1 + s2) = (z - (s1 + s2)) - (s1 + s2) := rfl
        have := (ih (z - (s1 + s2)) hz3_lt hz3_big).2 h1
        exact hz_opts ((mem_sinkOpts_iff).2 (Or.inr (Or.inr this)))
    · intro hy1
      have hy1_orig := hy1
      rw [vSink_eq hs1 hs2 hypos, mex_eq_one_iff, mem_sinkOpts_iff] at hy1
      rcases hy1 with ⟨_, h1notin⟩
      rw [vSink_eq hs1 hs2 (by omega), mex_eq_zero_iff, mem_sinkOpts_iff]
      rintro (hs | hs | hs)
      · rw [vSink_eq_zero_iff hs1 hs2 (z - s1) (by omega)] at hs
        have hz1_lt : z - s1 < z := by omega
        have hz1_big : s1 + s2 + 1 ≤ z - s1 := hs.1
        have hs' : vSink s1 s2 (z - s1) = 0 := (vSink_eq_zero_iff hs1 hs2 (z - s1) (by omega)).2 hs
        have h1 := (ih (z - s1) hz1_lt hz1_big).1 hs'
        have heq : (z - s1) - (s1 + s2) = (z - (s1 + s2)) - s1 := by omega
        rw [heq] at h1
        exact h1notin ((mem_sinkOpts_iff).2 (Or.inl h1))
      · rw [vSink_eq_zero_iff hs1 hs2 (z - s2) (by omega)] at hs
        have hz2_lt : z - s2 < z := by omega
        have hz2_big : s1 + s2 + 1 ≤ z - s2 := hs.1
        have hs' : vSink s1 s2 (z - s2) = 0 := (vSink_eq_zero_iff hs1 hs2 (z - s2) (by omega)).2 hs
        have h1 := (ih (z - s2) hz2_lt hz2_big).1 hs'
        have heq : (z - s2) - (s1 + s2) = (z - (s1 + s2)) - s2 := by omega
        rw [heq] at h1
        exact h1notin ((mem_sinkOpts_iff).2 (Or.inr (Or.inl h1)))
      · exact absurd hy1_orig (by rw [hs]; decide)

theorem vSink_eq_one_iff (hs1 : 0 < s1) (hs2 : 0 < s2) (y : Nat) (hy : 0 < y) :
    vSink s1 s2 y = 1 ↔ vWall s1 s2 (y - 1) = 0 := by
  have h := vSink_eq_one_iff_shift hs1 hs2 (y + (s1 + s2)) (by omega)
  have heq1 : (y + (s1 + s2)) - (s1 + s2) = y := by omega
  rw [heq1] at h
  rw [← h, vSink_eq_zero_iff hs1 hs2 _ (by omega)]
  have heq2 : (y + (s1 + s2)) - (s1 + s2) - 1 = y - 1 := by omega
  rw [heq2]
  exact ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨by omega, hw⟩⟩

theorem vSink_eq_two_iff (hs1 : 0 < s1) (hs2 : 0 < s2) (hlt : s1 < s2) (y : Nat) (hy : 0 < y) :
    vSink s1 s2 y = 2 ↔ s1 + 1 ≤ y ∧ vWall s1 s2 (y - s1 - 1) = 0 := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    constructor
    · intro hv2
      by_cases hle : y ≤ s1
      · have opts0 : sinkOpts s1 s2 y = [0, 0, 0] := by
          unfold sinkOpts
          have e1 : y - s1 = 0 := by omega
          have e2 : y - s2 = 0 := by omega
          have e3 : y - (s1 + s2) = 0 := by omega
          rw [e1, e2, e3, vSink_zero]
        rw [vSink_eq hs1 hs2 hy, opts0] at hv2
        simp [mex] at hv2
      · have hs1y : s1 + 1 ≤ y := by omega
        refine ⟨hs1y, ?_⟩
        by_cases hwx0 : vWall s1 s2 (y - s1 - 1) = 0
        · exact hwx0
        exfalso
        have h0in : 0 ∈ wallOpts s1 s2 (y - s1 - 1) := by
          by_cases hmem : 0 ∈ wallOpts s1 s2 (y - s1 - 1)
          · exact hmem
          · exfalso
            have : vWall s1 s2 (y - s1 - 1) = 0 := by
              rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_zero_iff]; exact hmem
            exact hwx0 this
        rw [vSink_eq hs1 hs2 hy, mex_eq_two_iff] at hv2
        rcases hv2 with ⟨_, _, h2notin⟩
        rw [mem_wallOpts_iff] at h0in
        rcases h0in with ⟨hle1, hz1⟩ | ⟨hle2, hz2⟩ | ⟨hle3, hz3⟩
        · have hy1_lt : y - s1 < y := by omega
          have hy1_pos : 0 < y - s1 := by omega
          have hsub : (y - s1) - s1 - 1 = (y - s1 - 1) - s1 := by omega
          have h2 : vSink s1 s2 (y - s1) = 2 :=
            (ih (y - s1) hy1_lt hy1_pos).2 ⟨by omega, by rw [hsub]; exact hz1⟩
          exact h2notin ((mem_sinkOpts_iff).2 (Or.inl h2))
        · have hy2_lt : y - s2 < y := by omega
          have hy2_pos : 0 < y - s2 := by omega
          have hsub : (y - s2) - s1 - 1 = (y - s1 - 1) - s2 := by omega
          have h2 : vSink s1 s2 (y - s2) = 2 :=
            (ih (y - s2) hy2_lt hy2_pos).2 ⟨by omega, by rw [hsub]; exact hz2⟩
          exact h2notin ((mem_sinkOpts_iff).2 (Or.inr (Or.inl h2)))
        · have hy3_lt : y - (s1 + s2) < y := by omega
          have hy3_pos : 0 < y - (s1 + s2) := by omega
          have hsub : (y - (s1 + s2)) - s1 - 1 = (y - s1 - 1) - (s1 + s2) := by omega
          have h2 : vSink s1 s2 (y - (s1 + s2)) = 2 :=
            (ih (y - (s1 + s2)) hy3_lt hy3_pos).2 ⟨by omega, by rw [hsub]; exact hz3⟩
          exact h2notin ((mem_sinkOpts_iff).2 (Or.inr (Or.inr h2)))
    · rintro ⟨hs1y, hwx⟩
      rw [vSink_eq hs1 hs2 hy, mex_eq_two_iff, mem_sinkOpts_iff, mem_sinkOpts_iff, mem_sinkOpts_iff]
      refine ⟨?_, ?_, ?_⟩
      · by_cases hle : y ≤ s1 + s2
        · right; right
          have hz : y - (s1 + s2) = 0 := by omega
          rw [hz, vSink_zero]
        · have hxs2 : s2 ≤ y - s1 - 1 := by omega
          have hw2 : vWall s1 s2 ((y - s1 - 1) - s2) = 2 :=
            (vWall_eq_zero_iff_sub_s2_eq_two hs1 hs2 hlt (y - s1 - 1) hxs2).1 hwx
          rw [vWall_eq_mex_wallOpts hs1 hs2, mex_eq_two_iff, mem_wallOpts_iff] at hw2
          rcases hw2 with ⟨h0in, _, _⟩
          rcases h0in with ⟨hle1, hz1⟩ | ⟨hle2, hz2⟩ | ⟨hle3, hz3⟩
          · exfalso
            have h0_spec := (vWall_eq_zero_iff hs1 hs2 (y - s1 - 1)).1 hwx
            have : vWall s1 s2 ((y - s1 - 1) - (s1 + s2)) ≠ 0 := h0_spec.2.2 (by omega)
            have heq : ((y - s1 - 1) - s2) - s1 = (y - s1 - 1) - (s1 + s2) := by omega
            rw [heq] at hz1; exact this hz1
          · right; left
            rw [vSink_eq_zero_iff hs1 hs2 (y - s2) (by omega)]
            refine ⟨by omega, ?_⟩
            have heq : (y - s2) - (s1 + s2) - 1 = ((y - s1 - 1) - s2) - s2 := by omega
            rw [heq]; exact hz2
          · right; right
            rw [vSink_eq_zero_iff hs1 hs2 (y - (s1 + s2)) (by omega)]
            refine ⟨by omega, ?_⟩
            have heq : (y - (s1 + s2)) - (s1 + s2) - 1 = ((y - s1 - 1) - s2) - (s1 + s2) := by omega
            rw [heq]; exact hz3
      · left
        rw [vSink_eq_one_iff hs1 hs2 (y - s1) (by omega)]
        have heq : (y - s1) - 1 = y - s1 - 1 := by omega
        rw [heq]; exact hwx
      · rintro (hs | hs | hs)
        · have h0_spec := (vWall_eq_zero_iff hs1 hs2 (y - s1 - 1)).1 hwx
          have hy1_lt : y - s1 < y := by omega
          have hy1_pos : 0 < y - s1 := by omega
          obtain ⟨hs1_y1, hwy1⟩ := (ih (y - s1) hy1_lt hy1_pos).1 hs
          have heq : (y - s1) - s1 - 1 = (y - s1 - 1) - s1 := by omega
          rw [heq] at hwy1
          exact h0_spec.1 (by omega) hwy1
        · have h0_spec := (vWall_eq_zero_iff hs1 hs2 (y - s1 - 1)).1 hwx
          by_cases hpos : y - s2 = 0
          · rw [hpos, vSink_zero] at hs; omega
          have hy2_lt : y - s2 < y := by omega
          obtain ⟨hs1_y2, hwy2⟩ := (ih (y - s2) hy2_lt (by omega)).1 hs
          have heq : (y - s2) - s1 - 1 = (y - s1 - 1) - s2 := by omega
          rw [heq] at hwy2
          exact h0_spec.2.1 (by omega) hwy2
        · have h0_spec := (vWall_eq_zero_iff hs1 hs2 (y - s1 - 1)).1 hwx
          by_cases hpos : y - (s1 + s2) = 0
          · rw [hpos, vSink_zero] at hs; omega
          have hy3_lt : y - (s1 + s2) < y := by omega
          obtain ⟨hs1_y3, hwy3⟩ := (ih (y - (s1 + s2)) hy3_lt (by omega)).1 hs
          have heq : (y - (s1 + s2)) - s1 - 1 = (y - s1 - 1) - (s1 + s2) := by omega
          rw [heq] at hwy3
          exact h0_spec.2.2 (by omega) hwy3

theorem vSink_eq_three_iff (hs1 : 0 < s1) (hs2 : 0 < s2) (hlt : s1 < s2) (y : Nat) (hy : 0 < y) :
    vSink s1 s2 y = 3 ↔
      ¬(s1 + s2 + 1 ≤ y ∧ vWall s1 s2 (y - (s1 + s2) - 1) = 0) ∧
      vWall s1 s2 (y - 1) ≠ 0 ∧
      ¬(s1 + 1 ≤ y ∧ vWall s1 s2 (y - s1 - 1) = 0) := by
  have hlt4 := vSink_lt_four s1 s2 y
  have h0 := vSink_eq_zero_iff hs1 hs2 y hy
  have h1 := vSink_eq_one_iff hs1 hs2 y hy
  have h2 := vSink_eq_two_iff hs1 hs2 hlt y hy
  omega

end AdditiveSub
