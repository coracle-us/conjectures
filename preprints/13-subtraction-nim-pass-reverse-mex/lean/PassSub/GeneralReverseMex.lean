/-
  PassSub.GeneralReverseMex
  Universal structure theory for 3-move subtraction games and periodic mex cycles,
  plus complete counterexamples refuting Larsson-Manabe-Miyadera Conjecture 1
  (`arXiv:2605.14321`, Section 7):
  1. General 3-move subtraction game `vWall3` and Ferguson 0-1 pairing (`vWall3_eq_one_iff`).
  2. Universal periodic inclusion-exclusion theorem: `T^+ = T^-`, reverse-mex on
     `0`, `1`, `2`, and classification of every reverse-mex failure as `(3, 2)`
     with `g (x + s1) = 0`.
  3. Concrete global counterexample `S = {1, 4, 10}` (`q = 16, p = 11`): satisfies
     Condition (a) and eventual reverse-mex from `x >= 16`, yet fails global
     reverse-mex at `x = 10` (`vWall3 = 3`, `revMex3 = 0`).
  4. Concrete abstract cycle counterexample (`p = 7, S = {3, 4, 6}`): satisfies
     forward-mex, Ferguson pairing, and reverse-mex everywhere, yet fails Condition (a).
-/

import PassSub.Defs
import PassSub.AdditiveReverseMex

namespace PassSub

open AdditiveSub

/-! ## 1. General 3-move Subtraction Game `vWall3` and Ferguson Pairing -/

def wall3Opts (s1 s2 s3 : Nat) (f : Nat → Nat) (x : Nat) : List Nat :=
  ((if s1 ≤ x then [f (x - s1)] else []) ++
   (if s2 ≤ x then [f (x - s2)] else [])) ++
   (if s3 ≤ x then [f (x - s3)] else [])

theorem wall3Opts_length_le_three (s1 s2 s3 : Nat) (f : Nat → Nat) (x : Nat) :
    (wall3Opts s1 s2 s3 f x).length ≤ 3 := by
  unfold wall3Opts
  simp only [List.length_append]
  by_cases h1 : s1 ≤ x <;> by_cases h2 : s2 ≤ x <;> by_cases h3 : s3 ≤ x <;>
    simp [h1, h2, h3]

theorem mem_wall3Opts_iff {s1 s2 s3 : Nat} {f : Nat → Nat} {x v : Nat} :
    v ∈ wall3Opts s1 s2 s3 f x ↔
      (s1 ≤ x ∧ f (x - s1) = v) ∨
      (s2 ≤ x ∧ f (x - s2) = v) ∨
      (s3 ≤ x ∧ f (x - s3) = v) := by
  unfold wall3Opts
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

def vWall3 (s1 s2 s3 x : Nat) : Nat :=
  if _h : s1 = 0 ∨ s2 = 0 ∨ s3 = 0 then 0
  else
    mex
      (((if _h1 : s1 ≤ x then [vWall3 s1 s2 s3 (x - s1)] else []) ++
        (if _h2 : s2 ≤ x then [vWall3 s1 s2 s3 (x - s2)] else [])) ++
        (if _h3 : s3 ≤ x then [vWall3 s1 s2 s3 (x - s3)] else []))
termination_by x
decreasing_by
  all_goals omega

theorem vWall3_eq {s1 s2 s3 : Nat} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (x : Nat) :
    vWall3 s1 s2 s3 x = mex (wall3Opts s1 s2 s3 (vWall3 s1 s2 s3) x) := by
  rw [vWall3.eq_1]
  have hnot : ¬ (s1 = 0 ∨ s2 = 0 ∨ s3 = 0) := by omega
  simp only [hnot, ↓reduceDIte]
  rfl

theorem vWall3_lt_four {s1 s2 s3 : Nat} (x : Nat) : vWall3 s1 s2 s3 x < 4 := by
  by_cases h : s1 = 0 ∨ s2 = 0 ∨ s3 = 0
  · rw [vWall3.eq_1]
    simp only [h, ↓reduceDIte]
    omega
  · rw [vWall3_eq (by omega) (by omega) (by omega)]
    exact mex_lt_four _

theorem vWall3_eq_zero_iff {s1 s2 s3 : Nat} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3)
    (x : Nat) :
    vWall3 s1 s2 s3 x = 0 ↔
      (s1 ≤ x → vWall3 s1 s2 s3 (x - s1) ≠ 0) ∧
      (s2 ≤ x → vWall3 s1 s2 s3 (x - s2) ≠ 0) ∧
      (s3 ≤ x → vWall3 s1 s2 s3 (x - s3) ≠ 0) := by
  rw [vWall3_eq hs1 hs2 hs3, mex_eq_zero_iff, mem_wall3Opts_iff]
  constructor
  · intro hnot
    refine ⟨fun hle heq => hnot (Or.inl ⟨hle, heq⟩),
            fun hle heq => hnot (Or.inr (Or.inl ⟨hle, heq⟩)),
            fun hle heq => hnot (Or.inr (Or.inr ⟨hle, heq⟩))⟩
  · rintro ⟨h1, h2, h3⟩ (⟨hle, heq⟩ | ⟨hle, heq⟩ | ⟨hle, heq⟩)
    · exact h1 hle heq
    · exact h2 hle heq
    · exact h3 hle heq

/-- Ferguson's Pairing Theorem for arbitrary 3-move subtraction games `0 < s1 <= s2, s3`. -/
theorem vWall3_eq_one_iff {s1 s2 s3 : Nat} (hs1 : 0 < s1) (hs12 : s1 ≤ s2) (hs13 : s1 ≤ s3) :
    ∀ x : Nat, vWall3 s1 s2 s3 x = 1 ↔ s1 ≤ x ∧ vWall3 s1 s2 s3 (x - s1) = 0 := by
  have hs2 : 0 < s2 := by omega
  have hs3 : 0 < s3 := by omega
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    constructor
    · intro h1
      rw [vWall3_eq hs1 hs2 hs3] at h1
      have h0mem := ((mex_eq_one_iff _).1 h1).1
      have h1not := ((mex_eq_one_iff _).1 h1).2
      rw [mem_wall3Opts_iff] at h0mem
      have hx_ge : s1 ≤ x := by
        rcases h0mem with ⟨hle, _⟩ | ⟨hle, _⟩ | ⟨hle, _⟩ <;> omega
      refine ⟨hx_ge, ?_⟩
      match hxs1 : vWall3 s1 s2 s3 (x - s1) with
      | 0 => rfl
      | k + 1 =>
        exfalso
        have hxs1_ne0 : vWall3 s1 s2 s3 (x - s1) ≠ 0 := by omega
        have hmem0 : 0 ∈ wall3Opts s1 s2 s3 (vWall3 s1 s2 s3) (x - s1) :=
          Classical.byContradiction fun hnot => by
            have h0' := (mex_eq_zero_iff _).2 hnot
            rw [← vWall3_eq hs1 hs2 hs3] at h0'
            exact hxs1_ne0 h0'
        rw [mem_wall3Opts_iff] at hmem0
        rcases hmem0 with ⟨hle, hv⟩ | ⟨hle, hv⟩ | ⟨hle, hv⟩
        · have hy1 : vWall3 s1 s2 s3 (x - s1) = 1 :=
            (ih (x - s1) (by omega)).2 ⟨hle, hv⟩
          exact h1not (mem_wall3Opts_iff.2 (Or.inl ⟨hx_ge, hy1⟩))
        · have hy_lt : x - s2 < x := by omega
          have hy_ge : s1 ≤ x - s2 := by omega
          have heq : x - s2 - s1 = x - s1 - s2 := by omega
          have hy1 : vWall3 s1 s2 s3 (x - s2) = 1 :=
            (ih (x - s2) hy_lt).2 ⟨hy_ge, by rw [heq]; exact hv⟩
          exact h1not (mem_wall3Opts_iff.2 (Or.inr (Or.inl ⟨by omega, hy1⟩)))
        · have hy_lt : x - s3 < x := by omega
          have hy_ge : s1 ≤ x - s3 := by omega
          have heq : x - s3 - s1 = x - s1 - s3 := by omega
          have hy1 : vWall3 s1 s2 s3 (x - s3) = 1 :=
            (ih (x - s3) hy_lt).2 ⟨hy_ge, by rw [heq]; exact hv⟩
          exact h1not (mem_wall3Opts_iff.2 (Or.inr (Or.inr ⟨by omega, hy1⟩)))
    · rintro ⟨hx_ge, h0⟩
      rw [vWall3_eq hs1 hs2 hs3, mex_eq_one_iff]
      refine ⟨mem_wall3Opts_iff.2 (Or.inl ⟨hx_ge, h0⟩), ?_⟩
      intro h1mem
      rw [mem_wall3Opts_iff] at h1mem
      rcases h1mem with ⟨hle, hv⟩ | ⟨hle, hv⟩ | ⟨hle, hv⟩
      · omega
      · obtain ⟨hle', hv'⟩ := (ih (x - s2) (by omega)).1 hv
        have heq : x - s2 - s1 = x - s1 - s2 := by omega
        rw [heq] at hv'
        have hnot0 := (vWall3_eq_zero_iff hs1 hs2 hs3 (x - s1)).1 h0 |>.2.1 (by omega)
        exact hnot0 hv'
      · obtain ⟨hle', hv'⟩ := (ih (x - s3) (by omega)).1 hv
        have heq : x - s3 - s1 = x - s1 - s3 := by omega
        rw [heq] at hv'
        have hnot0 := (vWall3_eq_zero_iff hs1 hs2 hs3 (x - s1)).1 h0 |>.2.2 (by omega)
        exact hnot0 hv'

/-! ## 2. Universal Periodic Inclusion-Exclusion Structure Theorem -/

private theorem mex3_lt_four (a b c : Nat) : mex3 a b c < 4 := by
  unfold mex3
  exact mex_lt_four [a, b, c]

theorem mex3_eq_zero_iff (a b c : Nat) :
    mex3 a b c = 0 ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  unfold mex3
  rw [mex_eq_zero_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hnot
    exact ⟨fun h => hnot (Or.inl h.symm),
           fun h => hnot (Or.inr (Or.inl h.symm)),
           fun h => hnot (Or.inr (Or.inr h.symm))⟩
  · rintro ⟨ha, hb, hc⟩ (h | h | h)
    · exact ha h.symm
    · exact hb h.symm
    · exact hc h.symm

theorem mex3_eq_one_iff (a b c : Nat) :
    mex3 a b c = 1 ↔ (a = 0 ∨ b = 0 ∨ c = 0) ∧ a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 := by
  unfold mex3
  rw [mex_eq_one_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, fun h => h1 (Or.inl h.symm),
                fun h => h1 (Or.inr (Or.inl h.symm)),
                fun h => h1 (Or.inr (Or.inr h.symm))⟩
    rcases h0 with h | h | h
    · left; exact h.symm
    · right; left; exact h.symm
    · right; right; exact h.symm
  · rintro ⟨h0, h1a, h1b, h1c⟩
    refine ⟨?_, ?_⟩
    · rcases h0 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
    · rintro (h | h | h)
      · exact h1a h.symm
      · exact h1b h.symm
      · exact h1c h.symm

theorem mex3_eq_two_iff (a b c : Nat) :
    mex3 a b c = 2 ↔
      (a = 0 ∨ b = 0 ∨ c = 0) ∧ (a = 1 ∨ b = 1 ∨ c = 1) ∧ a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 := by
  unfold mex3
  rw [mex_eq_two_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, fun h => h2 (Or.inl h.symm),
                fun h => h2 (Or.inr (Or.inl h.symm)),
                fun h => h2 (Or.inr (Or.inr h.symm))⟩
    · rcases h0 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
    · rcases h1 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
  · rintro ⟨h0, h1, h2a, h2b, h2c⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases h0 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
    · rcases h1 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
    · rintro (h | h | h)
      · exact h2a h.symm
      · exact h2b h.symm
      · exact h2c h.symm

theorem mex3_eq_three_iff (a b c : Nat) :
    mex3 a b c = 3 ↔
      (a = 0 ∨ b = 0 ∨ c = 0) ∧ (a = 1 ∨ b = 1 ∨ c = 1) ∧
      (a = 2 ∨ b = 2 ∨ c = 2) ∧ a ≠ 3 ∧ b ≠ 3 ∧ c ≠ 3 := by
  unfold mex3
  rw [mex_eq_three_of_len_le_three (by simp)]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, fun h => h3 (Or.inl h.symm),
                    fun h => h3 (Or.inr (Or.inl h.symm)),
                    fun h => h3 (Or.inr (Or.inr h.symm))⟩
    · rcases h0 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
    · rcases h1 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
    · rcases h2 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
  · rintro ⟨h0, h1, h2, h3a, h3b, h3c⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h0 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
    · rcases h1 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
    · rcases h2 with h | h | h
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; exact h.symm
    · rintro (h | h | h)
      · exact h3a h.symm
      · exact h3b h.symm
      · exact h3c h.symm

private theorem mex3_not_mem (a b c : Nat) :
    mex3 a b c ≠ a ∧ mex3 a b c ≠ b ∧ mex3 a b c ≠ c := by
  have hlt := mex3_lt_four a b c
  match hm : mex3 a b c with
  | 0 =>
    have hz := (mex3_eq_zero_iff a b c).1 hm
    exact ⟨hz.1.symm, hz.2.1.symm, hz.2.2.symm⟩
  | 1 =>
    have ho := (mex3_eq_one_iff a b c).1 hm
    exact ⟨ho.2.1.symm, ho.2.2.1.symm, ho.2.2.2.symm⟩
  | 2 =>
    have ht := (mex3_eq_two_iff a b c).1 hm
    exact ⟨ht.2.2.1.symm, ht.2.2.2.1.symm, ht.2.2.2.2.symm⟩
  | 3 =>
    have hth := (mex3_eq_three_iff a b c).1 hm
    exact ⟨hth.2.2.2.1.symm, hth.2.2.2.2.1.symm, hth.2.2.2.2.2.symm⟩
  | _ + 4 => omega

/-- Periodic 3-move cycle satisfying forward-mex everywhere mod `p`. -/
structure PeriodicFwdCycle (g : Nat → Nat) (p s1 s2 s3 : Nat) : Prop where
  hp : 0 < p
  hper : ∀ x, g (x + p) = g x
  hmex : ∀ x, g x = mex3 (g (subMod x s1 p)) (g (subMod x s2 p)) (g (subMod x s3 p))

theorem periodic_eq_mod {g : Nat → Nat} {p : Nat} (_hp : 0 < p) (hper : ∀ x, g (x + p) = g x)
    (x : Nat) : g (x % p) = g x := by
  have hadd : ∀ q, g (x % p + q * p) = g (x % p) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : x % p + (q + 1) * p = (x % p + q * p) + p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, hper, ih]
  have hdiv := Nat.div_add_mod x p
  have hx : x = x % p + (x / p) * p := by rw [Nat.mul_comm]; omega
  calc
    g (x % p) = g (x % p + (x / p) * p) := (hadd (x / p)).symm
    _ = g x := by rw [← hx]

theorem cycle_lt_four {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x : Nat) : g x < 4 := by
  rw [hc.hmex x]
  exact mex3_lt_four _ _ _

theorem cycle_add_ne {g : Nat → Nat} {p s1 s2 s3 : Nat} (hc : PeriodicFwdCycle g p s1 s2 s3)
    (x : Nat) :
    g (x + s1) ≠ g x ∧ g (x + s2) ≠ g x ∧ g (x + s3) ≠ g x := by
  have h1 := (mex3_not_mem (g (subMod (x + s1) s1 p))
    (g (subMod (x + s1) s2 p)) (g (subMod (x + s1) s3 p))).1
  have h2 := (mex3_not_mem (g (subMod (x + s2) s1 p))
    (g (subMod (x + s2) s2 p)) (g (subMod (x + s2) s3 p))).2.1
  have h3 := (mex3_not_mem (g (subMod (x + s3) s1 p))
    (g (subMod (x + s3) s2 p)) (g (subMod (x + s3) s3 p))).2.2
  rw [← hc.hmex (x + s1), add_subMod_eq hc.hp (by omega : s1 ≤ x + s1),
      Nat.add_sub_cancel, periodic_eq_mod hc.hp hc.hper] at h1
  rw [← hc.hmex (x + s2), add_subMod_eq hc.hp (by omega : s2 ≤ x + s2),
      Nat.add_sub_cancel, periodic_eq_mod hc.hp hc.hper] at h2
  rw [← hc.hmex (x + s3), add_subMod_eq hc.hp (by omega : s3 ≤ x + s3),
      Nat.add_sub_cancel, periodic_eq_mod hc.hp hc.hper] at h3
  exact ⟨h1, h2, h3⟩

private theorem subMod_add_comm_mod {x a b p : Nat} (hp : 0 < p) :
    (subMod x b p + a) % p = subMod (x + a) b p := by
  unfold subMod
  have hb := Nat.mod_lt b hp
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

private theorem cycle_sub_add_ne_zero {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) {x a b : Nat}
    (ha : a = s1 ∨ a = s2 ∨ a = s3) (hb0 : g (subMod x b p) = 0) :
    g (subMod (x + a) b p) ≠ 0 := by
  have hsub := periodic_eq_mod hc.hp hc.hper (subMod x b p + a)
  rw [subMod_add_comm_mod hc.hp] at hsub
  rw [hsub]
  have hne := cycle_add_ne hc (subMod x b p)
  rw [hb0] at hne
  rcases ha with rfl | rfl | rfl
  · exact hne.1
  · exact hne.2.1
  · exact hne.2.2

theorem triple_inter_subset {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x : Nat)
    (hb1 : g (subMod x s1 p) = 0) (hb2 : g (subMod x s2 p) = 0)
    (hb3 : g (subMod x s3 p) = 0) :
    g (x + s1) = 0 ∧ g (x + s2) = 0 ∧ g (x + s3) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hc.hmex (x + s1), mex3_eq_zero_iff]
    exact ⟨cycle_sub_add_ne_zero hc (Or.inl rfl) hb1,
           cycle_sub_add_ne_zero hc (Or.inl rfl) hb2,
           cycle_sub_add_ne_zero hc (Or.inl rfl) hb3⟩
  · rw [hc.hmex (x + s2), mex3_eq_zero_iff]
    exact ⟨cycle_sub_add_ne_zero hc (Or.inr (Or.inl rfl)) hb1,
           cycle_sub_add_ne_zero hc (Or.inr (Or.inl rfl)) hb2,
           cycle_sub_add_ne_zero hc (Or.inr (Or.inl rfl)) hb3⟩
  · rw [hc.hmex (x + s3), mex3_eq_zero_iff]
    exact ⟨cycle_sub_add_ne_zero hc (Or.inr (Or.inr rfl)) hb1,
           cycle_sub_add_ne_zero hc (Or.inr (Or.inr rfl)) hb2,
           cycle_sub_add_ne_zero hc (Or.inr (Or.inr rfl)) hb3⟩

/-! ### `List.range p` counting and 3-set inclusion-exclusion -/

private theorem bool_mod_periodic {P : Nat → Bool} {p : Nat} (_hp : 0 < p)
    (hP : ∀ x, P (x + p) = P x) (x : Nat) : P (x % p) = P x := by
  have hadd : ∀ q, P (x % p + q * p) = P (x % p) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : x % p + (q + 1) * p = (x % p + q * p) + p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, hP, ih]
  have hdiv := Nat.div_add_mod x p
  have hx : x = x % p + (x / p) * p := by rw [Nat.mul_comm]; omega
  calc
    P (x % p) = P (x % p + (x / p) * p) := (hadd (x / p)).symm
    _ = P x := by rw [← hx]

private theorem countP_shift_one {P : Nat → Bool} {p : Nat} (hp : 0 < p)
    (hP : ∀ x, P (x + p) = P x) :
    (List.range p).countP (fun x => P (x + 1)) = (List.range p).countP P := by
  cases p with
  | zero => omega
  | succ k =>
    have h1 : (List.range (k + 1)).countP (fun x => P (x + 1)) =
        (List.range k).countP (fun x => P (x + 1)) + if P (k + 1) then 1 else 0 := by
      rw [List.range_succ, List.countP_append]
      simp [List.countP_singleton]
    have h2 : (List.range (k + 1)).countP P =
        (if P 0 then 1 else 0) + (List.range k).countP (fun x => P (x + 1)) := by
      rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
      rw [Nat.add_comm (if P 0 then 1 else 0) _]
      rfl
    have hpk : P (k + 1) = P 0 := by
      have := hP 0
      simpa using this
    rw [h1, h2, hpk, Nat.add_comm]

private theorem countP_shift_add {P : Nat → Bool} {p : Nat} (hp : 0 < p)
    (hP : ∀ x, P (x + p) = P x) (s : Nat) :
    (List.range p).countP (fun x => P (x + s)) = (List.range p).countP P := by
  induction s with
  | zero => simp
  | succ s ih =>
    let Q : Nat → Bool := fun x => P (x + s)
    have hQ : ∀ x, Q (x + p) = Q x := by
      intro x
      dsimp only [Q]
      have : x + p + s = (x + s) + p := by omega
      rw [this, hP]
    have heq : (fun x => P (x + (s + 1))) = (fun x => Q (x + 1)) := by
      funext x; dsimp only [Q]; congr 1; omega
    rw [heq, countP_shift_one hp hQ]
    exact ih

private theorem countP_shift_sub {P : Nat → Bool} {p : Nat} (hp : 0 < p)
    (hP : ∀ x, P (x + p) = P x) (s : Nat) :
    (List.range p).countP (fun x => P (subMod x s p)) = (List.range p).countP P := by
  let Q : Nat → Bool := fun x => P (subMod x s p)
  have hQ : ∀ x, Q (x + p) = Q x := by
    intro x
    dsimp only [Q]
    unfold subMod
    have hs := Nat.mod_lt s hp
    have heq : (x + p) + p - s % p = (x + p - s % p) + 1 * p := by omega
    rw [heq, Nat.add_mul_mod_self_right]
  rw [← countP_shift_add hp hQ s]
  congr 1
  funext x
  dsimp only [Q]
  rw [add_subMod_eq hp (by omega : s ≤ x + s), Nat.add_sub_cancel, bool_mod_periodic hp hP]

private theorem countP_pair_eq {P : Nat → Bool} {p : Nat} (hp : 0 < p)
    (hP : ∀ x, P (x + p) = P x) (a b : Nat) :
    (List.range p).countP (fun x => P (subMod x a p) && P (subMod x b p)) =
      (List.range p).countP (fun x => P (x + a) && P (x + b)) := by
  let Q : Nat → Bool := fun x => P (subMod x a p) && P (subMod x b p)
  have hQ : ∀ x, Q (x + p) = Q x := by
    intro x
    dsimp only [Q]
    unfold subMod
    have ha := Nat.mod_lt a hp
    have hb := Nat.mod_lt b hp
    have h1 : (x + p) + p - a % p = (x + p - a % p) + 1 * p := by omega
    have h2 : (x + p) + p - b % p = (x + p - b % p) + 1 * p := by omega
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  rw [← countP_shift_add hp hQ (a + b)]
  congr 1
  funext x
  dsimp only [Q]
  rw [add_subMod_eq hp (by omega : a ≤ x + (a + b)),
      add_subMod_eq hp (by omega : b ≤ x + (a + b))]
  have ha' : x + (a + b) - a = x + b := by omega
  have hb' : x + (a + b) - b = x + a := by omega
  rw [ha', hb', bool_mod_periodic hp hP, bool_mod_periodic hp hP, Bool.and_comm]

private theorem countP_ie3 (A B C : Nat → Bool) (l : List Nat) :
    l.countP (fun x => A x || B x || C x) +
      l.countP (fun x => A x && B x) +
      l.countP (fun x => A x && C x) +
      l.countP (fun x => B x && C x) =
    l.countP A + l.countP B + l.countP C +
      l.countP (fun x => A x && B x && C x) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.countP_cons]
    cases A hd <;> cases B hd <;> cases C hd <;> simp <;> omega

private theorem countP_le_of_imp {P Q : Nat → Bool} {l : List Nat}
    (himp : ∀ x, x ∈ l → P x = true → Q x = true) :
    l.countP P ≤ l.countP Q := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.countP_cons]
    have htl := ih (fun x hx => himp x (List.mem_cons_of_mem hd hx))
    have hhd : (if P hd then 1 else 0) ≤ if Q hd then 1 else 0 := by
      by_cases hp : P hd = true
      · have hq := himp hd (List.mem_cons_self ..) hp
        simp [hp, hq]
      · simp [hp]
    omega

private theorem eq_of_imp_of_countP_eq {P Q : Nat → Bool} {l : List Nat}
    (himp : ∀ x, x ∈ l → P x = true → Q x = true)
    (heq : l.countP P = l.countP Q) :
    ∀ x, x ∈ l → P x = Q x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons hd tl ih =>
    simp only [List.countP_cons] at heq
    have hle := countP_le_of_imp (fun x hx => himp x (List.mem_cons_of_mem hd hx))
    have hhd : (if P hd then 1 else 0) ≤ if Q hd then 1 else 0 := by
      by_cases hp : P hd = true
      · have hq := himp hd (List.mem_cons_self ..) hp
        simp [hp, hq]
      · simp [hp]
    have heq_tl : tl.countP P = tl.countP Q := by omega
    have hhd_eq : P hd = Q hd := by
      cases hP : P hd <;> cases hQ : Q hd
      · rfl
      · simp [hP, hQ] at heq; omega
      · have := himp hd (List.mem_cons_self ..) hP; simp [hQ] at this
      · rfl
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx_tl
    · exact hhd_eq
    · exact ih (fun y hy => himp y (List.mem_cons_of_mem hd hy)) heq_tl x hx_tl

theorem cycle_Tp_eq_Tm {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) :
    (List.range p).countP (fun x => decide (g (x + s1) = 0 ∧ g (x + s2) = 0 ∧ g (x + s3) = 0)) =
      (List.range p).countP (fun x => decide (g (subMod x s1 p) = 0 ∧ g (subMod x s2 p) = 0 ∧ g (subMod x s3 p) = 0)) ∧
    (∀ x, (g (x + s1) = 0 ∧ g (x + s2) = 0 ∧ g (x + s3) = 0) ↔
          (g (subMod x s1 p) = 0 ∧ g (subMod x s2 p) = 0 ∧ g (subMod x s3 p) = 0)) ∧
    (∀ x, g x = 0 ↔ revMex3 g s1 s2 s3 x = 0) := by
  let P0 : Nat → Bool := fun x => decide (g x = 0)
  have hP0 : ∀ x, P0 (x + p) = P0 x := fun x => by simp [P0, hc.hper]
  let Ap : Nat → Bool := fun x => P0 (x + s1)
  let Bp : Nat → Bool := fun x => P0 (x + s2)
  let Cp : Nat → Bool := fun x => P0 (x + s3)
  let Am : Nat → Bool := fun x => P0 (subMod x s1 p)
  let Bm : Nat → Bool := fun x => P0 (subMod x s2 p)
  let Cm : Nat → Bool := fun x => P0 (subMod x s3 p)
  have hie_p := countP_ie3 Ap Bp Cp (List.range p)
  have hie_m := countP_ie3 Am Bm Cm (List.range p)
  have hs1 : (List.range p).countP Ap = (List.range p).countP Am := by
    dsimp only [Ap, Am]
    rw [countP_shift_add hc.hp hP0 s1, countP_shift_sub hc.hp hP0 s1]
  have hs2 : (List.range p).countP Bp = (List.range p).countP Bm := by
    dsimp only [Bp, Bm]
    rw [countP_shift_add hc.hp hP0 s2, countP_shift_sub hc.hp hP0 s2]
  have hs3 : (List.range p).countP Cp = (List.range p).countP Cm := by
    dsimp only [Cp, Cm]
    rw [countP_shift_add hc.hp hP0 s3, countP_shift_sub hc.hp hP0 s3]
  have h12 : (List.range p).countP (fun x => Ap x && Bp x) =
      (List.range p).countP (fun x => Am x && Bm x) := by
    dsimp only [Ap, Bp, Am, Bm]
    exact (countP_pair_eq hc.hp hP0 s1 s2).symm
  have h13 : (List.range p).countP (fun x => Ap x && Cp x) =
      (List.range p).countP (fun x => Am x && Cm x) := by
    dsimp only [Ap, Cp, Am, Cm]
    exact (countP_pair_eq hc.hp hP0 s1 s3).symm
  have h23 : (List.range p).countP (fun x => Bp x && Cp x) =
      (List.range p).countP (fun x => Bm x && Cm x) := by
    dsimp only [Bp, Cp, Bm, Cm]
    exact (countP_pair_eq hc.hp hP0 s2 s3).symm
  have hbal : (List.range p).countP (fun x => Ap x || Bp x || Cp x) +
        (List.range p).countP (fun x => Am x && Bm x && Cm x) =
      (List.range p).countP (fun x => Am x || Bm x || Cm x) +
        (List.range p).countP (fun x => Ap x && Bp x && Cp x) := by
    omega
  have hunion_eq_m : (fun x => Am x || Bm x || Cm x) = (fun x => decide (g x ≠ 0)) := by
    funext x
    by_cases h0 : g x = 0
    · simp only [Am, Bm, Cm, P0, h0]
      have hmx : mex3 (g (subMod x s1 p)) (g (subMod x s2 p)) (g (subMod x s3 p)) = 0 := by
        rw [← hc.hmex x, h0]
      rw [mex3_eq_zero_iff] at hmx
      have hf1 : decide (g (subMod x s1 p) = 0) = false := decide_eq_false hmx.1
      have hf2 : decide (g (subMod x s2 p) = 0) = false := decide_eq_false hmx.2.1
      have hf3 : decide (g (subMod x s3 p) = 0) = false := decide_eq_false hmx.2.2
      simp [hf1, hf2, hf3]
    · have hmx : mex3 (g (subMod x s1 p)) (g (subMod x s2 p)) (g (subMod x s3 p)) ≠ 0 := by
        rw [← hc.hmex x]; exact h0
      rw [ne_eq, mex3_eq_zero_iff] at hmx
      have hor : g (subMod x s1 p) = 0 ∨ g (subMod x s2 p) = 0 ∨ g (subMod x s3 p) = 0 :=
        Classical.byContradiction fun hnone =>
          hmx ⟨fun h => hnone (Or.inl h),
               fun h => hnone (Or.inr (Or.inl h)),
               fun h => hnone (Or.inr (Or.inr h))⟩
      have hd : decide (g x ≠ 0) = true := decide_eq_true h0
      rw [hd]
      simp only [Am, Bm, Cm, P0, Bool.or_eq_true, decide_eq_true_eq]
      rcases hor with ha | hb | hc0
      · left; left; exact ha
      · left; right; exact hb
      · right; exact hc0
  have himp_union : ∀ x, x ∈ List.range p →
      (Ap x || Bp x || Cp x) = true → (Am x || Bm x || Cm x) = true := by
    intro x _ hx
    rw [congrFun hunion_eq_m x]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Ap, Bp, Cp, P0] at hx ⊢
    intro hg0
    have hadd := cycle_add_ne hc x
    rw [hg0] at hadd
    rcases hx with (h | h) | h
    · exact hadd.1 h
    · exact hadd.2.1 h
    · exact hadd.2.2 h
  have himp_tri : ∀ x, x ∈ List.range p →
      (Am x && Bm x && Cm x) = true → (Ap x && Bp x && Cp x) = true := by
    intro x _ hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Am, Bm, Cm, Ap, Bp, Cp, P0] at hx ⊢
    have ht := triple_inter_subset hc x hx.1.1 hx.1.2 hx.2
    exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩
  have hle_u := countP_le_of_imp himp_union
  have hle_t := countP_le_of_imp himp_tri
  have hcnt_u : (List.range p).countP (fun x => Ap x || Bp x || Cp x) =
      (List.range p).countP (fun x => Am x || Bm x || Cm x) := by omega
  have hcnt_t : (List.range p).countP (fun x => Am x && Bm x && Cm x) =
      (List.range p).countP (fun x => Ap x && Bp x && Cp x) := by omega
  have hpw_u := eq_of_imp_of_countP_eq himp_union hcnt_u
  have hpw_t := eq_of_imp_of_countP_eq himp_tri hcnt_t
  refine ⟨?_, ?_, ?_⟩
  · simpa [Ap, Bp, Cp, Am, Bm, Cm, P0, Bool.decide_and, Bool.and_assoc] using hcnt_t.symm
  · intro x
    have hxmem : x % p ∈ List.range p := List.mem_range.2 (Nat.mod_lt x hc.hp)
    have hpwx := hpw_t (x % p) hxmem
    have hshift : ∀ a, g (x % p + a) = g (x + a) := by
      intro a
      rw [← periodic_eq_mod hc.hp hc.hper (x % p + a),
          ← periodic_eq_mod hc.hp hc.hper (x + a)]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsub : ∀ a, subMod (x % p) a p = subMod x a p := by
      intro a
      unfold subMod
      have ha := Nat.mod_lt a hc.hp
      rw [Nat.add_sub_assoc (Nat.le_of_lt ha), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          ← Nat.add_sub_assoc (Nat.le_of_lt ha)]
    simp only [Ap, Bp, Cp, Am, Bm, Cm, P0] at hpwx
    rw [hshift s1, hshift s2, hshift s3, hsub s1, hsub s2, hsub s3] at hpwx
    have heq_b : ∀ b1 b2 : Bool, (b1 = b2) → (b1 = true ↔ b2 = true) := fun b1 b2 h => by
      rw [h]
    have hiff := heq_b _ _ hpwx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hiff
    constructor
    · intro ⟨h1, h2, h3⟩
      have hres := hiff.2 ⟨⟨h1, h2⟩, h3⟩
      exact ⟨hres.1.1, hres.1.2, hres.2⟩
    · intro ⟨h1, h2, h3⟩
      have hres := hiff.1 ⟨⟨h1, h2⟩, h3⟩
      exact ⟨hres.1.1, hres.1.2, hres.2⟩
  · intro x
    have hxmem : x % p ∈ List.range p := List.mem_range.2 (Nat.mod_lt x hc.hp)
    have hpwx := hpw_u (x % p) hxmem
    rw [congrFun hunion_eq_m (x % p)] at hpwx
    have hshift : ∀ a, g (x % p + a) = g (x + a) := by
      intro a
      rw [← periodic_eq_mod hc.hp hc.hper (x % p + a),
          ← periodic_eq_mod hc.hp hc.hper (x + a)]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp only [Ap, Bp, Cp, P0] at hpwx
    rw [hshift s1, hshift s2, hshift s3, periodic_eq_mod hc.hp hc.hper] at hpwx
    unfold revMex3
    rw [mex3_eq_zero_iff]
    constructor
    · intro hg0
      have hadd := cycle_add_ne hc x
      rw [hg0] at hadd
      exact ⟨hadd.1, hadd.2.1, hadd.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      exact Classical.byContradiction fun hne0 => by
        have hdec : decide (g x ≠ 0) = true := decide_eq_true hne0
        rw [← hpwx] at hdec
        simp [h1, h2, h3] at hdec

theorem cycle_rev_zero_iff {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x : Nat) :
    g x = 0 ↔ revMex3 g s1 s2 s3 x = 0 :=
  (cycle_Tp_eq_Tm hc).2.2 x

theorem cycle_rev_one_iff {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) (x : Nat) :
    g x = 1 ↔ revMex3 g s1 s2 s3 x = 1 := by
  have hferg_sub : ∀ y, g y = 1 ↔ g (subMod y s1 p) = 0 := by
    intro y
    have h1 := hferg (subMod y s1 p)
    have heq : g (subMod y s1 p + s1) = g y := by
      rw [← periodic_eq_mod hc.hp hc.hper (subMod y s1 p + s1),
          subMod_add_right hc.hp, periodic_eq_mod hc.hp hc.hper]
    rw [heq] at h1
    exact h1
  unfold revMex3
  rw [mex3_eq_one_iff]
  constructor
  · intro hg1
    have hadd := cycle_add_ne hc x
    rw [hg1] at hadd
    have hne0 : g x ≠ 0 := by omega
    have hrev : mex3 (g (x + s1)) (g (x + s2)) (g (x + s3)) ≠ 0 :=
      fun h => hne0 ((cycle_rev_zero_iff hc x).2 h)
    rw [ne_eq, mex3_eq_zero_iff] at hrev
    have hor : g (x + s1) = 0 ∨ g (x + s2) = 0 ∨ g (x + s3) = 0 :=
      Classical.byContradiction fun hnone =>
        hrev ⟨fun h => hnone (Or.inl h),
              fun h => hnone (Or.inr (Or.inl h)),
              fun h => hnone (Or.inr (Or.inr h))⟩
    exact ⟨hor, hadd.1, hadd.2.1, hadd.2.2⟩
  · rintro ⟨_, hne1, hne2, hne3⟩
    have hsub1 := hferg_sub (x + s1)
    have hsub2 := hferg_sub (x + s2)
    have hsub3 := hferg_sub (x + s3)
    have hs1 : g (subMod (x + s1) s1 p) ≠ 0 := fun h => hne1 (hsub1.2 h)
    have hs2 : g (subMod (x + s2) s1 p) ≠ 0 := fun h => hne2 (hsub2.2 h)
    have hs3 : g (subMod (x + s3) s1 p) ≠ 0 := fun h => hne3 (hsub3.2 h)
    have heq_sub : ∀ a, g (subMod (x + a) s1 p) = g (subMod x s1 p + a) := by
      intro a
      have h1 := periodic_eq_mod hc.hp hc.hper (subMod x s1 p + a)
      rw [subMod_add_comm_mod hc.hp] at h1
      exact h1
    rw [heq_sub s1] at hs1
    rw [heq_sub s2] at hs2
    rw [heq_sub s3] at hs3
    have hrev0 : revMex3 g s1 s2 s3 (subMod x s1 p) = 0 := by
      unfold revMex3
      rw [mex3_eq_zero_iff]
      exact ⟨hs1, hs2, hs3⟩
    exact (hferg_sub x).2 ((cycle_rev_zero_iff hc (subMod x s1 p)).2 hrev0)

theorem cycle_rev_two_of_eq_two {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) {x : Nat} (hg2 : g x = 2) :
    revMex3 g s1 s2 s3 x = 2 := by
  have hlt : revMex3 g s1 s2 s3 x < 4 := mex3_lt_four _ _ _
  have hne0 : revMex3 g s1 s2 s3 x ≠ 0 := by
    intro h0
    have := (cycle_rev_zero_iff hc x).2 h0
    omega
  have hne1 : revMex3 g s1 s2 s3 x ≠ 1 := by
    intro h1
    have := (cycle_rev_one_iff hc hferg x).2 h1
    omega
  have hne3 : revMex3 g s1 s2 s3 x ≠ 3 := by
    intro h3
    unfold revMex3 at h3
    have h2mem := ((mex3_eq_three_iff _ _ _).1 h3).2.2.1
    have hadd := cycle_add_ne hc x
    rw [hg2] at hadd
    rcases h2mem with h | h | h
    · exact hadd.1 h
    · exact hadd.2.1 h
    · exact hadd.2.2 h
  omega

theorem cycle_rev_mex_only_fails_at_3_before_0 {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) {x : Nat}
    (hfail : revMex3 g s1 s2 s3 x ≠ g x) :
    g x = 3 ∧ revMex3 g s1 s2 s3 x = 2 ∧ g (x + s1) = 0 := by
  have hg_lt : g x < 4 := cycle_lt_four hc x
  have hrm_lt : revMex3 g s1 s2 s3 x < 4 := mex3_lt_four _ _ _
  have hg0 : g x ≠ 0 := fun h => hfail (by rw [h]; exact (cycle_rev_zero_iff hc x).1 h)
  have hrm0 : revMex3 g s1 s2 s3 x ≠ 0 := fun h => hg0 ((cycle_rev_zero_iff hc x).2 h)
  have hg1 : g x ≠ 1 := fun h => hfail (by rw [h]; exact (cycle_rev_one_iff hc hferg x).1 h)
  have hrm1 : revMex3 g s1 s2 s3 x ≠ 1 := fun h => hg1 ((cycle_rev_one_iff hc hferg x).2 h)
  have hg2 : g x ≠ 2 := fun h => hfail (by rw [h]; exact cycle_rev_two_of_eq_two hc hferg h)
  have hg3 : g x = 3 := by omega
  have hrm2 : revMex3 g s1 s2 s3 x = 2 := by omega
  have hxs1_lt : g (x + s1) < 4 := cycle_lt_four hc (x + s1)
  have hadd := cycle_add_ne hc x
  have hxs1_ne3 : g (x + s1) ≠ 3 := by rw [← hg3]; exact hadd.1
  have hxs1_ne2 : g (x + s1) ≠ 2 := by
    unfold revMex3 at hrm2
    exact ((mex3_eq_two_iff _ _ _).1 hrm2).2.2.1
  have hxs1_ne1 : g (x + s1) ≠ 1 := by
    intro h1
    have h0 := (hferg x).1 h1
    omega
  exact ⟨hg3, hrm2, by omega⟩

/-! ## 3. Bottom-up DP Table & Global Conjecture 1 Counterexample `S = {1, 4, 10}` -/

def listAt : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, k + 1 => listAt xs k

theorem listAt_append_lt {xs : List Nat} {v k : Nat} (hk : k < xs.length) :
    listAt (xs ++ [v]) k = listAt xs k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, listAt]
      exact ih (by simp at hk; omega)

theorem listAt_append_eq {xs : List Nat} {v : Nat} :
    listAt (xs ++ [v]) xs.length = v := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
    simp only [List.cons_append, List.length_cons, listAt]
    exact ih

def vWall3Table (s1 s2 s3 : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let prev := vWall3Table s1 s2 s3 n
    let val :=
      if s1 = 0 ∨ s2 = 0 ∨ s3 = 0 then 0
      else
        mex
          (((if s1 ≤ n then [listAt prev (n - s1)] else []) ++
            (if s2 ≤ n then [listAt prev (n - s2)] else [])) ++
            (if s3 ≤ n then [listAt prev (n - s3)] else []))
    prev ++ [val]

theorem vWall3Table_length (s1 s2 s3 n : Nat) :
    (vWall3Table s1 s2 s3 n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vWall3Table, List.length_append, List.length_cons, List.length_nil]
    omega

theorem vWall3Table_listAt {s1 s2 s3 n : Nat} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) :
    ∀ k, k < n → listAt (vWall3Table s1 s2 s3 n) k = vWall3 s1 s2 s3 k := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    by_cases hlt : k < n
    · simp only [vWall3Table]
      rw [listAt_append_lt (by rw [vWall3Table_length]; exact hlt)]
      exact ih k hlt
    · have heq : k = n := by omega
      subst heq
      let prev := vWall3Table s1 s2 s3 k
      let val :=
        if s1 = 0 ∨ s2 = 0 ∨ s3 = 0 then 0
        else
          mex
            (((if s1 ≤ k then [listAt prev (k - s1)] else []) ++
              (if s2 ≤ k then [listAt prev (k - s2)] else [])) ++
              (if s3 ≤ k then [listAt prev (k - s3)] else []))
      have hlen : prev.length = k := vWall3Table_length s1 s2 s3 k
      have happ : listAt (prev ++ [val]) prev.length = val := listAt_append_eq
      rw [hlen] at happ
      change listAt (prev ++ [val]) k = vWall3 s1 s2 s3 k
      rw [happ]
      dsimp only [val]
      have hnot : ¬ (s1 = 0 ∨ s2 = 0 ∨ s3 = 0) := by omega
      simp only [hnot, ↓reduceIte]
      rw [vWall3_eq hs1 hs2 hs3 k]
      unfold wall3Opts
      have h1 : (if s1 ≤ k then [listAt (vWall3Table s1 s2 s3 k) (k - s1)] else []) =
          (if s1 ≤ k then [vWall3 s1 s2 s3 (k - s1)] else []) := by
        by_cases h : s1 ≤ k
        · simp [h, ih (k - s1) (by omega)]
        · simp [h]
      have h2 : (if s2 ≤ k then [listAt (vWall3Table s1 s2 s3 k) (k - s2)] else []) =
          (if s2 ≤ k then [vWall3 s1 s2 s3 (k - s2)] else []) := by
        by_cases h : s2 ≤ k
        · simp [h, ih (k - s2) (by omega)]
        · simp [h]
      have h3 : (if s3 ≤ k then [listAt (vWall3Table s1 s2 s3 k) (k - s3)] else []) =
          (if s3 ≤ k then [vWall3 s1 s2 s3 (k - s3)] else []) := by
        by_cases h : s3 ≤ k
        · simp [h, ih (k - s3) (by omega)]
        · simp [h]
      rw [h1, h2, h3]

private def tbl1410 : List Nat :=
  [0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 3, 0, 1, 0, 1,
   2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2]

private theorem tbl1410_spec : vWall3Table 1 4 10 38 = tbl1410 := by
  decide

private theorem tbl1410_eq {k : Nat} (hk : k < 38) :
    vWall3 1 4 10 k = listAt tbl1410 k := by
  rw [← tbl1410_spec]
  exact (vWall3Table_listAt (by decide) (by decide) (by decide) k hk).symm

theorem vWall3_1_4_10_periodic (x : Nat) (hx : 16 ≤ x) :
    vWall3 1 4 10 (x + 11) = vWall3 1 4 10 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hbase : x < 27
    · rw [tbl1410_eq (by omega), tbl1410_eq (by omega)]
      have hdec : ∀ y ∈ List.range 27, 16 ≤ y → listAt tbl1410 (y + 11) = listAt tbl1410 y := by
        decide
      exact hdec x (List.mem_range.2 hbase) hx
    · have hx27 : 27 ≤ x := by omega
      rw [vWall3_eq (by decide) (by decide) (by decide) (x + 11),
          vWall3_eq (by decide) (by decide) (by decide) x]
      unfold wall3Opts
      have ih1 := ih (x - 1) (by omega) (by omega)
      have ih4 := ih (x - 4) (by omega) (by omega)
      have ih10 := ih (x - 10) (by omega) (by omega)
      have heq1 : x + 11 - 1 = (x - 1) + 11 := by omega
      have heq4 : x + 11 - 4 = (x - 4) + 11 := by omega
      have heq10 : x + 11 - 10 = (x - 10) + 11 := by omega
      have hs1a : 1 ≤ x + 11 := by omega
      have hs2a : 4 ≤ x + 11 := by omega
      have hs3a : 10 ≤ x + 11 := by omega
      have hs1b : 1 ≤ x := by omega
      have hs2b : 4 ≤ x := by omega
      have hs3b : 10 ≤ x := by omega
      simp only [hs1a, hs2a, hs3a, hs1b, hs2b, hs3b, ↓reduceIte]
      rw [heq1, heq4, heq10, ih1, ih4, ih10]

theorem vWall3_1_4_10_mod (x : Nat) (hx : 16 ≤ x) :
    vWall3 1 4 10 x = vWall3 1 4 10 (16 + (x - 16) % 11) := by
  have hadd : ∀ q r, vWall3 1 4 10 (16 + r + q * 11) = vWall3 1 4 10 (16 + r) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : 16 + r + (q + 1) * 11 = (16 + r + q * 11) + 11 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, vWall3_1_4_10_periodic _ (by omega), ih]
  have hdiv := Nat.div_add_mod (x - 16) 11
  have hx_eq : x = 16 + (x - 16) % 11 + ((x - 16) / 11) * 11 := by
    rw [Nat.mul_comm]; omega
  calc
    vWall3 1 4 10 x = vWall3 1 4 10 (16 + (x - 16) % 11 + ((x - 16) / 11) * 11) := by
      rw [← hx_eq]
    _ = vWall3 1 4 10 (16 + (x - 16) % 11) := hadd _ _

/-- Counterexample to literal global Conjecture 1 (`S = {1, 4, 10}`, `q = 16, p = 11`):
    1. Condition (a) holds on the eventual cycle (`q = 16, p = 11`).
    2. Eventual reverse-mex holds for all `x >= 16`.
    3. Global reverse-mex FAILS at `x = 10` (`vWall3 = 3 != 0 = revMex3`). -/
theorem conj1_global_counterexample :
    SatisfiesCondA (vWall3 1 4 10) 16 11 1 10 ∧
    RevMexFrom (vWall3 1 4 10) 16 1 4 10 ∧
    vWall3 1 4 10 10 = 3 ∧
    revMex3 (vWall3 1 4 10) 1 4 10 10 = 0 ∧
    vWall3 1 4 10 10 ≠ revMex3 (vWall3 1 4 10) 1 4 10 10 := by
  refine ⟨⟨by decide, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w d hw h0 hd _ _ hmid
    exfalso
    have h1 := hmid 1 (by omega) (by omega)
    have h2 := hmid 2 (by omega) (by omega)
    have h3 := hmid 3 (by omega) (by omega)
    rw [tbl1410_eq (by omega)] at h0
    rw [tbl1410_eq (by have := subMod_lt (a := w) (b := 1 * 1) (p := 11) (by omega); omega)] at h1
    rw [tbl1410_eq (by have := subMod_lt (a := w) (b := 2 * 1) (p := 11) (by omega); omega)] at h2
    rw [tbl1410_eq (by have := subMod_lt (a := w) (b := 3 * 1) (p := 11) (by omega); omega)] at h3
    have hdec : ∀ u ∈ List.range 11,
        listAt tbl1410 (16 + u) = 0 →
        listAt tbl1410 (16 + subMod u 1 11) = 0 ∨
        listAt tbl1410 (16 + subMod u 2 11) = 0 ∨
        listAt tbl1410 (16 + subMod u 3 11) = 0 := by
      decide
    rcases hdec w (List.mem_range.2 hw) h0 with hs | hs | hs
    · exact h1 (by simpa using hs)
    · exact h2 (by simpa using hs)
    · exact h3 (by simpa using hs)
  · intro x hx
    rw [vWall3_1_4_10_mod x hx]
    unfold revMex3
    rw [vWall3_1_4_10_mod (x + 1) (by omega),
        vWall3_1_4_10_mod (x + 4) (by omega),
        vWall3_1_4_10_mod (x + 10) (by omega)]
    have hr1 : (x + 1 - 16) % 11 = ((x - 16) % 11 + 1) % 11 := by
      rw [show x + 1 - 16 = (x - 16) + 1 by omega, Nat.add_mod]
    have hr4 : (x + 4 - 16) % 11 = ((x - 16) % 11 + 4) % 11 := by
      rw [show x + 4 - 16 = (x - 16) + 4 by omega, Nat.add_mod]
    have hr10 : (x + 10 - 16) % 11 = ((x - 16) % 11 + 10) % 11 := by
      rw [show x + 10 - 16 = (x - 16) + 10 by omega, Nat.add_mod]
    rw [hr1, hr4, hr10]
    let r := (x - 16) % 11
    have hr_lt : r < 11 := Nat.mod_lt _ (by decide)
    change vWall3 1 4 10 (16 + r) =
      mex3 (vWall3 1 4 10 (16 + (r + 1) % 11))
           (vWall3 1 4 10 (16 + (r + 4) % 11))
           (vWall3 1 4 10 (16 + (r + 10) % 11))
    rw [tbl1410_eq (by omega),
        tbl1410_eq (by have := Nat.mod_lt (r + 1) (by decide : 0 < 11); omega),
        tbl1410_eq (by have := Nat.mod_lt (r + 4) (by decide : 0 < 11); omega),
        tbl1410_eq (by have := Nat.mod_lt (r + 10) (by decide : 0 < 11); omega)]
    have hdec : ∀ u ∈ List.range 11,
        listAt tbl1410 (16 + u) =
          mex3 (listAt tbl1410 (16 + (u + 1) % 11))
               (listAt tbl1410 (16 + (u + 4) % 11))
               (listAt tbl1410 (16 + (u + 10) % 11)) := by
      decide
    exact hdec r (List.mem_range.2 hr_lt)
  · rw [tbl1410_eq (by omega)]; decide
  · unfold revMex3
    rw [tbl1410_eq (by omega), tbl1410_eq (by omega), tbl1410_eq (by omega)]
    decide
  · unfold revMex3
    rw [tbl1410_eq (by omega), tbl1410_eq (by omega), tbl1410_eq (by omega), tbl1410_eq (by omega)]
    decide

/-! ## 4. Abstract Periodic Cycle Counterexample `p = 7, S = {3, 4, 6}` -/

def gCyc7 (x : Nat) : Nat :=
  listAt [0, 2, 0, 1, 3, 1, 2] (x % 7)

theorem gCyc7_mod (x : Nat) : gCyc7 (x % 7) = gCyc7 x := by
  unfold gCyc7
  rw [Nat.mod_mod]

/-- Counterexample showing Condition (a) is NOT necessary even for periodic
    3-move cycles satisfying forward-mex, Ferguson 0-1 pairing, AND reverse-mex everywhere:
    on `p = 7`, `S = {3, 4, 6}`, `gCyc7` fails Condition (a) at `w = 0, d = 4`. -/
theorem conj1_abstract_cycle_counterexample :
    PeriodicFwdCycle gCyc7 7 3 4 6 ∧
    (∀ x, gCyc7 (x + 3) = 1 ↔ gCyc7 x = 0) ∧
    (∀ x, gCyc7 x = revMex3 gCyc7 3 4 6 x) ∧
    ¬ SatisfiesCondA gCyc7 0 7 3 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_⟩
    · intro x; unfold gCyc7; rw [Nat.add_mod_right]
    · intro x
      rw [← gCyc7_mod x]
      have hsub : ∀ a, gCyc7 (subMod x a 7) = gCyc7 (subMod (x % 7) a 7) := by
        intro a; unfold gCyc7 subMod
        have ha : a % 7 < 7 := Nat.mod_lt a (by decide)
        have hdm := Nat.div_add_mod x 7
        have heq : x + 7 - a % 7 = (x % 7 + 7 - a % 7) + (x / 7) * 7 := by
          rw [Nat.mul_comm]; omega
        rw [heq, Nat.add_mul_mod_self_right]
      rw [hsub 3, hsub 4, hsub 6]
      have hdec : ∀ r ∈ List.range 7,
          gCyc7 r = mex3 (gCyc7 (subMod r 3 7)) (gCyc7 (subMod r 4 7)) (gCyc7 (subMod r 6 7)) := by
        decide
      exact hdec (x % 7) (List.mem_range.2 (Nat.mod_lt x (by decide)))
  · intro x
    rw [← gCyc7_mod x]
    have hs : gCyc7 (x + 3) = gCyc7 (x % 7 + 3) := by
      unfold gCyc7
      congr 1
      rw [Nat.add_mod x 3 7, Nat.add_mod (x % 7) 3 7, Nat.mod_mod]
    rw [hs]
    have hdec : ∀ r ∈ List.range 7, gCyc7 (r + 3) = 1 ↔ gCyc7 r = 0 := by decide
    exact hdec (x % 7) (List.mem_range.2 (Nat.mod_lt x (by decide)))
  · intro x
    rw [← gCyc7_mod x]
    unfold revMex3
    have hs : ∀ a, gCyc7 (x + a) = gCyc7 (x % 7 + a) := by
      intro a; unfold gCyc7
      congr 1
      rw [Nat.add_mod x a 7, Nat.add_mod (x % 7) a 7, Nat.mod_mod]
    rw [hs 3, hs 4, hs 6]
    have hdec : ∀ r ∈ List.range 7,
        gCyc7 r = mex3 (gCyc7 (r + 3)) (gCyc7 (r + 4)) (gCyc7 (r + 6)) := by decide
    exact hdec (x % 7) (List.mem_range.2 (Nat.mod_lt x (by decide)))
  · intro ⟨_, hcond⟩
    have hfail := hcond 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk1 hk4 => by
        have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk with rfl | rfl | rfl <;> decide)
    have hbad : gCyc7 (0 + subMod (0 + 6) (3 * 3) 7) = 3 := by decide
    rw [hfail.2] at hbad
    omega

/-! ## 5. Universal Sufficiency of Condition (a) on Periodic 3-Move Cycles -/

section CondASufficiency

private theorem g_sub_add {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x a : Nat) :
    g (subMod x a p + a) = g x := by
  rw [← periodic_eq_mod hc.hp hc.hper (subMod x a p + a),
      subMod_add_right hc.hp, periodic_eq_mod hc.hp hc.hper]

private theorem g_add_sub {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x a : Nat) :
    g (subMod (x + a) a p) = g x := by
  rw [add_subMod_eq hc.hp (by omega : a ≤ x + a), Nat.add_sub_cancel,
      periodic_eq_mod hc.hp hc.hper]

private theorem g_sub_add_comm {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x a b : Nat) :
    g (subMod x b p + a) = g (subMod (x + a) b p) := by
  rw [← periodic_eq_mod hc.hp hc.hper (subMod x b p + a),
      subMod_add_comm_mod hc.hp]

private theorem g_sub_sub_comm {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x a b : Nat) :
    g (subMod (subMod x a p) b p) = g (subMod (subMod x b p) a p) := by
  rw [subMod_subMod hc.hp, Nat.add_comm a b, ← subMod_subMod hc.hp]

private theorem g_sub_mul_succ {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x k a : Nat) :
    g (subMod x ((k + 1) * a) p) = g (subMod (subMod x (k * a) p) a p) := by
  rw [subMod_subMod hc.hp, Nat.add_mul, Nat.one_mul]

private theorem g_sub_mul_add {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x k a : Nat) :
    g (subMod x ((k + 1) * a) p + a) = g (subMod x (k * a) p) := by
  have heq : subMod x ((k + 1) * a) p = subMod (subMod x (k * a) p) a p := by
    rw [subMod_subMod hc.hp, Nat.add_mul, Nat.one_mul]
  rw [heq, g_sub_add hc]

private theorem g_sub_mul_period {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (w a : Nat) :
    g (subMod w (p * a) p) = g w := by
  have hsm : subMod w (p * a) p = w % p := by
    unfold subMod
    rw [Nat.mul_mod_right, Nat.sub_zero, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  rw [hsm, periodic_eq_mod hc.hp hc.hper]

private theorem hferg_sub {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) (y : Nat) :
    g y = 1 ↔ g (subMod y s1 p) = 0 := by
  have h1 := hferg (subMod y s1 p)
  rw [g_sub_add hc y s1] at h1
  exact h1

private theorem cycle_sub_ne {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) (x : Nat) :
    g (subMod x s1 p) ≠ g x ∧ g (subMod x s2 p) ≠ g x ∧ g (subMod x s3 p) ≠ g x := by
  have hmem := mex3_not_mem (g (subMod x s1 p)) (g (subMod x s2 p)) (g (subMod x s3 p))
  rw [← hc.hmex x] at hmem
  exact ⟨hmem.1.symm, hmem.2.1.symm, hmem.2.2.symm⟩

private theorem exists_min_pos_of_true (P : Nat → Prop) :
    ∀ n, 1 ≤ n → P n → ∃ d, 1 ≤ d ∧ d ≤ n ∧ P d ∧ ∀ k, 1 ≤ k → k < d → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 hPn
    by_cases hex : ∃ k, 1 ≤ k ∧ k < n ∧ P k
    · rcases hex with ⟨k, hk1, hkn, hPk⟩
      rcases ih k hkn hk1 hPk with ⟨d, hd1, hdk, hPd, hmin⟩
      exact ⟨d, hd1, by omega, hPd, hmin⟩
    · refine ⟨n, hn1, Nat.le_refl n, hPn, ?_⟩
      intro k hk1 hkn hPk
      exact hex ⟨k, hk1, hkn, hPk⟩

private theorem subMod_mod_left {a b p : Nat} (hp : 0 < p) :
    subMod (a % p) b p = subMod a b p := by
  unfold subMod
  have hb : b % p < p := Nat.mod_lt b hp
  rw [Nat.add_sub_assoc (Nat.le_of_lt hb), Nat.add_mod (a % p), Nat.mod_mod,
      ← Nat.add_mod a, ← Nat.add_sub_assoc (Nat.le_of_lt hb)]

private theorem subMod_add_mod_left {a b c p : Nat} (hp : 0 < p) :
    subMod (a % p + c) b p = subMod (a + c) b p := by
  unfold subMod
  have hb : b % p < p := Nat.mod_lt b hp
  rw [Nat.add_sub_assoc (Nat.le_of_lt hb), Nat.add_mod (a % p + c),
      Nat.add_mod (a % p) c p, Nat.mod_mod, ← Nat.add_mod a c p,
      ← Nat.add_mod (a + c), ← Nat.add_sub_assoc (Nat.le_of_lt hb)]

private theorem g_eq_of_mod_eq {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) {u v : Nat} (h : u % p = v % p) :
    g u = g v := by
  rw [← periodic_eq_mod hc.hp hc.hper u, h, periodic_eq_mod hc.hp hc.hper v]

/-- **Claim A**: An `RM_FAIL` vertex `x` (`g x = 3`, `revMex3 x = 2`) with `w = (x + s1) % p`
    cannot satisfy the Condition (a) witness `g (w + s3 - s1) ≠ 0 ∧ g (w + s3 - 3 * s1) = 0`. -/
private theorem cycle_rmFail_breaks_condA_at_w {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) {x : Nat}
    (hx3 : g x = 3) (hrm2 : revMex3 g s1 s2 s3 x = 2) :
    ¬ (g (0 + subMod ((x + s1) % p + s3) s1 p) ≠ 0 ∧
       g (0 + subMod ((x + s1) % p + s3) (3 * s1) p) = 0) := by
  rintro ⟨hne0, h3eq0⟩
  simp only [Nat.zero_add] at hne0 h3eq0
  rw [subMod_add_mod_left hc.hp,
      show x + s1 + s3 = x + s3 + s1 by omega] at hne0 h3eq0
  have heq_w : subMod (x + s3 + s1) s1 p = (x + s3) % p := by
    rw [add_subMod_eq hc.hp (by omega : s1 ≤ x + s3 + s1), Nat.add_sub_cancel]
  rw [heq_w, periodic_eq_mod hc.hp hc.hper] at hne0
  have h3_eq : subMod (x + s3 + s1) (3 * s1) p = subMod (subMod (x + s3) s1 p) s1 p := by
    rw [show 3 * s1 = s1 + 2 * s1 by omega, ← subMod_subMod hc.hp, heq_w,
        subMod_mod_left hc.hp, show 2 * s1 = s1 + s1 by omega, ← subMod_subMod hc.hp]
  rw [h3_eq] at h3eq0
  have h1 : g (subMod (x + s3) s1 p) = 1 := (hferg_sub hc hferg _).2 h3eq0
  have hne1 : g (x + s3) ≠ 1 := by
    have hne := (cycle_sub_ne hc (x + s3)).1
    rw [h1] at hne
    exact hne.symm
  have hne2 : g (x + s3) ≠ 2 := by
    unfold revMex3 at hrm2
    exact ((mex3_eq_two_iff _ _ _).1 hrm2).2.2.2.2
  have hne3 : g (x + s3) ≠ 3 := by
    have hadd := cycle_add_ne hc x
    rw [hx3] at hadd
    exact hadd.2.2
  have hlt := cycle_lt_four hc (x + s3)
  omega

/-- **Lemma 2 (`d(w) ≥ 4`)**: No vertex `y` satisfies `g y = 3 ∧ g (y + s1) = 0 ∧ g (subMod y s1 p) = 1`. -/
private theorem cycle_no_three_after_one_before_zero {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) {y : Nat}
    (hy3 : g y = 3) (hys0 : g (y + s1) = 0) (hys1 : g (subMod y s1 p) = 1) : False := by
  have hm3 := hc.hmex y
  rw [hy3] at hm3
  have h2mem := ((mex3_eq_three_iff _ _ _).1 hm3.symm).2.2.1
  rcases h2mem with h | h | h
  · omega
  · have hrm := cycle_rev_two_of_eq_two hc hferg h
    unfold revMex3 at hrm
    rw [g_sub_add hc y s2] at hrm
    rw [hy3] at hrm
    have ht := (mex3_eq_two_iff _ _ _).1 hrm
    have hne0 : g (subMod y s2 p + s1) ≠ 0 := by
      rw [g_sub_add_comm hc]
      have h0 := (cycle_sub_ne hc (y + s1)).2.1
      rw [hys0] at h0
      exact h0
    have hlt1 := cycle_lt_four hc (subMod y s2 p + s1)
    have hlt3 := cycle_lt_four hc (subMod y s2 p + s3)
    have hne1 : g (subMod y s2 p + s1) = 1 := by omega
    have h0 := (hferg (subMod y s2 p)).1 hne1
    omega
  · have hrm := cycle_rev_two_of_eq_two hc hferg h
    unfold revMex3 at hrm
    rw [g_sub_add hc y s3] at hrm
    rw [hy3] at hrm
    have ht := (mex3_eq_two_iff _ _ _).1 hrm
    have hne0 : g (subMod y s3 p + s1) ≠ 0 := by
      rw [g_sub_add_comm hc]
      have h0 := (cycle_sub_ne hc (y + s1)).2.2
      rw [hys0] at h0
      exact h0
    have hlt1 := cycle_lt_four hc (subMod y s3 p + s1)
    have hlt2 := cycle_lt_four hc (subMod y s3 p + s2)
    have hne1 : g (subMod y s3 p + s1) = 1 := by omega
    have h0 := (hferg (subMod y s3 p)).1 hne1
    omega

private theorem pair01_of_mex23 {u v : Nat} (hu : u < 4) (hv : v < 4)
    (hm : mex3 2 u v = 2 ∨ mex3 2 u v = 3 ∨ mex3 3 u v = 2 ∨ mex3 3 u v = 3) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rcases hm with h | h | h | h
  · have := (mex3_eq_two_iff 2 u v).1 h; omega
  · have := (mex3_eq_three_iff 2 u v).1 h; omega
  · have := (mex3_eq_two_iff 3 u v).1 h; omega
  · have := (mex3_eq_three_iff 3 u v).1 h; omega

private theorem pair01_of_sub_mex23 {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3) {z : Nat}
    (hz : g z = 2 ∨ g z = 3) (hzm1 : g (subMod z s1 p) = 2 ∨ g (subMod z s1 p) = 3) :
    (g (subMod z s2 p) = 0 ∧ g (subMod z s3 p) = 1) ∨
    (g (subMod z s2 p) = 1 ∧ g (subMod z s3 p) = 0) := by
  have hm := hc.hmex z
  have hu := cycle_lt_four hc (subMod z s2 p)
  have hv := cycle_lt_four hc (subMod z s3 p)
  apply pair01_of_mex23 hu hv
  rcases hz with hz2 | hz3 <;> rcases hzm1 with hm2 | hm3
  · exact Or.inl (by rw [hz2, hm2] at hm; exact hm.symm)
  · exact Or.inr (Or.inr (Or.inl (by rw [hz2, hm3] at hm; exact hm.symm)))
  · exact Or.inr (Or.inl (by rw [hz3, hm2] at hm; exact hm.symm))
  · exact Or.inr (Or.inr (Or.inr (by rw [hz3, hm3] at hm; exact hm.symm)))

private theorem pair01_of_add_rev23 {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) {z : Nat}
    (hz : g z = 2 ∨ g z = 3) (hzp1 : g (z + s1) = 2 ∨ g (z + s1) = 3) :
    (g (z + s2) = 0 ∧ g (z + s3) = 1) ∨
    (g (z + s2) = 1 ∧ g (z + s3) = 0) := by
  have hne0 : revMex3 g s1 s2 s3 z ≠ 0 := fun h0 => by
    have := (cycle_rev_zero_iff hc z).2 h0; omega
  have hne1 : revMex3 g s1 s2 s3 z ≠ 1 := fun h1 => by
    have := (cycle_rev_one_iff hc hferg z).2 h1; omega
  have hrm_lt : revMex3 g s1 s2 s3 z < 4 := mex3_lt_four _ _ _
  have h23 : revMex3 g s1 s2 s3 z = 2 ∨ revMex3 g s1 s2 s3 z = 3 := by
    rcases hz with hz2 | hz3
    · exact Or.inl (cycle_rev_two_of_eq_two hc hferg hz2)
    · omega
  have hu := cycle_lt_four hc (z + s2)
  have hv := cycle_lt_four hc (z + s3)
  apply pair01_of_mex23 hu hv
  unfold revMex3 at h23
  rcases h23 with hr2 | hr3 <;> rcases hzp1 with hp2 | hp3
  · exact Or.inl (by rw [hp2] at hr2; exact hr2)
  · exact Or.inr (Or.inr (Or.inl (by rw [hp3] at hr2; exact hr2)))
  · exact Or.inr (Or.inl (by rw [hp2] at hr3; exact hr3))
  · exact Or.inr (Or.inr (Or.inr (by rw [hp3] at hr3; exact hr3)))

private theorem strip_step_flip
    {g : Nat → Nat}
    {u0 u1 v0 v1 : Nat}
    (hu_step : g u0 = 1 ↔ g u1 = 0) (_hv_step : g v0 = 1 ↔ g v1 = 0)
    (h0 : (g u0 = 0 ∧ g v0 = 1) ∨ (g u0 = 1 ∧ g v0 = 0))
    (h1 : (g u1 = 0 ∧ g v1 = 1) ∨ (g u1 = 1 ∧ g v1 = 0)) :
    (g u1 = 0 ∧ g u0 = 1 ∧ g v1 = 1 ∧ g v0 = 0) ∨
    (g u1 = 1 ∧ g u0 = 0 ∧ g v1 = 0 ∧ g v0 = 1) := by
  rcases h0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ <;> rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
  · have := hu_step.1; omega
  · right; exact ⟨ha1, ha0, hb1, hb0⟩
  · left; exact ⟨ha1, ha0, hb1, hb0⟩
  · have := hu_step.2; omega

/-- **Claim B**: For any `RM_FAIL` vertex `x` (`g x = 3, revMex3 x = 2, g (x + s1) = 0`),
    the minimal `-s1`-zero gap `d` from `w = (x + s1) % p` is even (`4 ≤ d`, `d % 2 = 0`),
    and `g (w - k * s1) ≠ 0` for `1 ≤ k < d`, `g (w - d * s1) = 0`. -/
private theorem cycle_rmFail_even_gap {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) {x : Nat}
    (hx3 : g x = 3) (hrm2 : revMex3 g s1 s2 s3 x = 2) (hws0 : g (x + s1) = 0) :
    ∃ d : Nat, 4 ≤ d ∧ d % 2 = 0 ∧
      g (0 + subMod ((x + s1) % p) (d * s1) p) = 0 ∧
      (∀ k : Nat, 1 ≤ k → k < d → g (0 + subMod ((x + s1) % p) (k * s1) p) ≠ 0) := by
  let w := (x + s1) % p
  have hw0 : g w = 0 := by rw [periodic_eq_mod hc.hp hc.hper]; exact hws0
  have hwp : g (subMod w (p * s1) p) = 0 := by rw [g_sub_mul_period hc]; exact hw0
  obtain ⟨d, hd1, _hdp, hd0, hdmin⟩ :=
    exists_min_pos_of_true (fun k => g (subMod w (k * s1) p) = 0) p hc.hp hwp
  let a : Nat → Nat := fun m => subMod w (m * s1) p
  have ha0 : g (a 0) = 0 := by
    change g (subMod w (0 * s1) p) = 0
    rw [Nat.zero_mul, subMod_zero, periodic_eq_mod hc.hp hc.hper]
    exact hw0
  have ha1 : a 1 = x % p := by
    change subMod ((x + s1) % p) (1 * s1) p = x % p
    rw [Nat.one_mul, subMod_mod_left hc.hp, add_subMod_eq hc.hp (by omega : s1 ≤ x + s1),
        Nat.add_sub_cancel]
  have g_a1 : g (a 1) = 3 := by rw [ha1, periodic_eq_mod hc.hp hc.hper]; exact hx3
  have ha_step_add : ∀ m, g (a (m + 1) + s1) = g (a m) := fun m => g_sub_mul_add hc w m s1
  have ha_step_sub : ∀ m, g (subMod (a m) s1 p) = g (a (m + 1)) := fun m => by
    exact (g_sub_mul_succ hc w m s1).symm
  have hd_ne1 : d ≠ 1 := by
    intro h1
    subst h1
    change g (a 1) = 0 at hd0
    omega
  have ha2_eq : g (a 2) = 2 := by
    have ha2_ne0 : g (a 2) ≠ 0 := by
      by_cases h2d : 2 < d
      · exact hdmin 2 (by decide) h2d
      · have hd2 : d = 2 := by omega
        rw [hd2] at hd0
        intro h0
        have h1 := (hferg_sub hc hferg (a 1)).2 (by rw [ha_step_sub 1]; exact hd0)
        omega
    have ha2_ne3 : g (a 2) ≠ 3 := by
      have hne := (cycle_sub_ne hc (a 1)).1
      rw [ha_step_sub 1, g_a1] at hne
      exact hne
    have ha2_ne1 : g (a 2) ≠ 1 := by
      intro ha2_1
      apply cycle_no_three_after_one_before_zero hc hferg hx3 hws0
      have hsub : g (subMod x s1 p) = g (a 2) := by
        rw [← subMod_mod_left hc.hp, ← ha1]
        exact ha_step_sub 1
      omega
    have hlt := cycle_lt_four hc (a 2)
    omega
  have hd_ge4 : 4 ≤ d := Classical.byContradiction fun hlt => by
    have hd_cases : d = 2 ∨ d = 3 := by omega
    rcases hd_cases with rfl | rfl
    · change g (a 2) = 0 at hd0; omega
    · have ha3_0 : g (a 3) = 0 := hd0
      have ha2_1 : g (a 2) = 1 := (hferg_sub hc hferg (a 2)).2 (by rw [ha_step_sub 2]; exact ha3_0)
      omega
  -- Values of a m along the block 1 ≤ m < d - 1:
  have ha_val : ∀ m, 1 ≤ m → m + 1 < d → g (a m) = (if m % 2 = 1 then 3 else 2) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro hm1 hmd
      cases m with
      | zero => exact g_a1
      | succ m =>
        have hne0 : g (a (m + 2)) ≠ 0 := hdmin (m + 2) (by omega) (by omega)
        have hne1 : g (a (m + 2)) ≠ 1 := fun h1 => by
          have hs := (hferg_sub hc hferg (a (m + 2))).1 h1
          rw [ha_step_sub (m + 2)] at hs
          exact hdmin (m + 3) (by omega) (by omega) hs
        have hlt := cycle_lt_four hc (a (m + 2))
        have ih_prev := ih (by omega) (by omega)
        have hdiff : g (a (m + 2)) ≠ g (a (m + 1)) := by
          have hne := (cycle_sub_ne hc (a (m + 1))).1
          rw [ha_step_sub (m + 1)] at hne
          exact hne
        rw [show m + 1 + 1 = m + 2 by omega]
        by_cases hmod : (m + 1) % 2 = 1
        · have hmod2 : (m + 2) % 2 ≠ 1 := by omega
          simp only [hmod, hmod2, ↓reduceIte] at ih_prev ⊢
          omega
        · have hmod2 : (m + 2) % 2 = 1 := by omega
          simp only [hmod, hmod2, ↓reduceIte] at ih_prev ⊢
          omega
  have ha_23 : ∀ m, 1 ≤ m → m + 1 < d → g (a m) = 2 ∨ g (a m) = 3 := by
    intro m hm1 hmd
    have hv := ha_val m hm1 hmd
    by_cases hm : m % 2 = 1 <;> simp [hm] at hv <;> omega
  have ha_dm1 : g (a (d - 1)) = 1 := by
    apply (hferg_sub hc hferg (a (d - 1))).2
    rw [ha_step_sub (d - 1), show d - 1 + 1 = d by omega]
    exact hd0
  -- Proof that d % 2 = 0 by contradiction!
  refine ⟨d, hd_ge4, ?_, by simpa [Nat.zero_add] using hd0, by simpa [Nat.zero_add] using hdmin⟩
  refine Classical.byContradiction fun hodd => ?_
  have hmod1 : d % 2 = 1 := by omega
  let t := (d - 3) / 2
  have ht1 : 1 ≤ t := by omega
  have hd_eq : d = 2 * t + 3 := by omega
  have ha_mod_succ : ∀ m, (a (m + 1) + s1) % p = a m % p := fun m => by
    dsimp only [a]
    rw [show (m + 1) * s1 = m * s1 + s1 by rw [Nat.add_mul, Nat.one_mul],
        ← subMod_subMod hc.hp, subMod_add_right hc.hp]
  have g_add_shift_s1 : ∀ m c, g (a (m + 1) + c + s1) = g (a m + c) := by
    intro m c
    apply g_eq_of_mod_eq hc
    rw [show a (m + 1) + c + s1 = (a (m + 1) + s1) + c by omega,
        Nat.add_mod (a (m + 1) + s1), ha_mod_succ, ← Nat.add_mod]
  have g_shift_sub_s1 : ∀ m c, g (subMod (a (m + 1)) c p + s1) = g (subMod (a m) c p) := by
    intro m c
    rw [g_sub_add_comm hc]
    apply g_eq_of_mod_eq hc
    rw [← subMod_mod_left hc.hp, ha_mod_succ, subMod_mod_left hc.hp]
  -- Helper: top pair at a 1
  have htop_1 : (g (a 1 + s2) = 0 ∧ g (a 1 + s3) = 1) ∨ (g (a 1 + s2) = 1 ∧ g (a 1 + s3) = 0) := by
    have ha1_add : ∀ c, g (a 1 + c) = g (x + c) := fun c => by
      rw [ha1]
      apply g_eq_of_mod_eq hc
      rw [Nat.add_mod (x % p), Nat.mod_mod, ← Nat.add_mod]
    rw [ha1_add s2, ha1_add s3]
    have hadd1 := cycle_add_ne hc x
    rw [hx3] at hadd1
    have hrm := hrm2
    unfold revMex3 at hrm
    rw [hws0] at hrm
    have ht2 := (mex3_eq_two_iff _ _ _).1 hrm
    have hlt2 := cycle_lt_four hc (x + s2)
    have hlt3 := cycle_lt_four hc (x + s3)
    have hnot11 : ¬ (g (x + s2) = 1 ∧ g (x + s3) = 1) := by
      rintro ⟨h1s2, h1s3⟩
      have h0s2 : g (a 2 + s2) = 0 := by
        apply (hferg (a 2 + s2)).1
        rw [g_add_shift_s1 1 s2, ha1_add s2]
        exact h1s2
      have h0s3 : g (a 2 + s3) = 0 := by
        apply (hferg (a 2 + s3)).1
        rw [g_add_shift_s1 1 s3, ha1_add s3]
        exact h1s3
      have hrm_a2 := cycle_rev_two_of_eq_two hc hferg ha2_eq
      unfold revMex3 at hrm_a2
      rw [ha_step_add 1, g_a1, h0s2, h0s3] at hrm_a2
      have := (mex3_eq_two_iff 3 0 0).1 hrm_a2
      omega
    omega
  -- Top strip pair for all k ≤ 2 * t:
  have htop_pair : ∀ k, k ≤ 2 * t →
      (g (a (k + 1) + s2) = 0 ∧ g (a (k + 1) + s3) = 1) ∨
      (g (a (k + 1) + s2) = 1 ∧ g (a (k + 1) + s3) = 0) := by
    intro k hk
    cases k with
    | zero => exact htop_1
    | succ k =>
      rw [show k + 1 + 1 = k + 2 by omega]
      apply pair01_of_add_rev23 hc hferg
      · exact ha_23 (k + 2) (by omega) (by omega)
      · rw [ha_step_add (k + 1)]
        exact ha_23 (k + 1) (by omega) (by omega)
  have htop_even : ∀ k, k ≤ 2 * t →
      (k % 2 = 0 → g (a (k + 1) + s2) = g (a 1 + s2) ∧ g (a (k + 1) + s3) = g (a 1 + s3)) ∧
      (k % 2 = 1 → g (a (k + 1) + s2) = g (a 1 + s3) ∧ g (a (k + 1) + s3) = g (a 1 + s2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hp0 := htop_pair k (by omega)
      have hp1 := htop_pair (k + 1) hk
      have hu_step : g (a (k + 1) + s2) = 1 ↔ g (a (k + 2) + s2) = 0 := by
        have h1 := hferg (a (k + 2) + s2)
        rw [g_add_shift_s1 (k + 1) s2] at h1
        exact h1
      have hv_step : g (a (k + 1) + s3) = 1 ↔ g (a (k + 2) + s3) = 0 := by
        have h1 := hferg (a (k + 2) + s3)
        rw [g_add_shift_s1 (k + 1) s3] at h1
        exact h1
      have hfl := strip_step_flip hu_step hv_step hp0 hp1
      constructor <;> intro hm
      · have hm' : k % 2 = 1 := by omega
        rcases ihk.2 hm' with ⟨e2, e3⟩
        rw [show k + 1 + 1 = k + 2 by omega]
        rcases htop_1 with ⟨t2, t3⟩ | ⟨t2, t3⟩ <;> rcases hfl with ⟨_, b2, _, b3⟩ | ⟨_, b2, _, b3⟩ <;> omega
      · have hm' : k % 2 = 0 := by omega
        rcases ihk.1 hm' with ⟨e2, e3⟩
        rw [show k + 1 + 1 = k + 2 by omega]
        rcases htop_1 with ⟨t2, t3⟩ | ⟨t2, t3⟩ <;> rcases hfl with ⟨_, b2, _, b3⟩ | ⟨_, b2, _, b3⟩ <;> omega
  -- Bottom strip pair for all k ≤ 2 * t - 1:
  have hbot_pair : ∀ k, k ≤ 2 * t - 1 →
      (g (subMod (a (k + 1)) s2 p) = 0 ∧ g (subMod (a (k + 1)) s3 p) = 1) ∨
      (g (subMod (a (k + 1)) s2 p) = 1 ∧ g (subMod (a (k + 1)) s3 p) = 0) := by
    intro k hk
    apply pair01_of_sub_mex23 hc
    · exact ha_23 (k + 1) (by omega) (by omega)
    · rw [ha_step_sub (k + 1)]
      exact ha_23 (k + 2) (by omega) (by omega)
  have hbot_even : ∀ k, k ≤ 2 * t - 1 →
      (k % 2 = 0 → g (subMod (a (k + 1)) s2 p) = g (subMod (a 1) s2 p) ∧
                   g (subMod (a (k + 1)) s3 p) = g (subMod (a 1) s3 p)) ∧
      (k % 2 = 1 → g (subMod (a (k + 1)) s2 p) = g (subMod (a 1) s3 p) ∧
                   g (subMod (a (k + 1)) s3 p) = g (subMod (a 1) s2 p)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hp0 := hbot_pair k (by omega)
      have hp1 := hbot_pair (k + 1) hk
      have hu_step : g (subMod (a (k + 1)) s2 p) = 1 ↔ g (subMod (a (k + 1 + 1)) s2 p) = 0 := by
        have h1 := hferg (subMod (a (k + 1 + 1)) s2 p)
        rw [g_shift_sub_s1 (k + 1) s2] at h1
        exact h1
      have hv_step : g (subMod (a (k + 1)) s3 p) = 1 ↔ g (subMod (a (k + 1 + 1)) s3 p) = 0 := by
        have h1 := hferg (subMod (a (k + 1 + 1)) s3 p)
        rw [g_shift_sub_s1 (k + 1) s3] at h1
        exact h1
      have hfl := strip_step_flip hu_step hv_step hp0 hp1
      have hbot1 := hbot_pair 0 (by omega)
      constructor <;> intro hm
      · have hm' : k % 2 = 1 := by omega
        rcases ihk.2 hm' with ⟨e2, e3⟩
        rcases hbot1 with ⟨t2, t3⟩ | ⟨t2, t3⟩ <;> rcases hfl with ⟨_, b2, _, b3⟩ | ⟨_, b2, _, b3⟩ <;> omega
      · have hm' : k % 2 = 0 := by omega
        rcases ihk.1 hm' with ⟨e2, e3⟩
        rcases hbot1 with ⟨t2, t3⟩ | ⟨t2, t3⟩ <;> rcases hfl with ⟨_, b2, _, b3⟩ | ⟨_, b2, _, b3⟩ <;> omega
  -- Final symmetric contradiction at z := a (2 * t + 1)
  let z := a (2 * t + 1)
  have hz3 : g z = 3 := by
    have hv := ha_val (2 * t + 1) (by omega) (by omega)
    simp only [show (2 * t + 1) % 2 = 1 by omega, ↓reduceIte] at hv
    exact hv
  have hzm1 : g (subMod z s1 p) = 1 := by
    rw [ha_step_sub (2 * t + 1), show 2 * t + 1 + 1 = d - 1 by omega]
    exact ha_dm1
  rcases (htop_even (2 * t) (Nat.le_refl _)).1 (by omega) with ⟨htop_s2, htop_s3⟩
  have hbot_eq := (hbot_even (2 * t - 1) (Nat.le_refl _)).2 (by omega)
  rw [show 2 * t - 1 + 1 = 2 * t by omega] at hbot_eq
  rcases hbot_eq with ⟨hbot_s2, hbot_s3⟩
  -- Symmetric core contradiction for (u, v) in {(s2, s3), (s3, s2)}
  have htwo_case :
      ∀ (u v : Nat),
        ((u = s2 ∧ v = s3) ∨ (u = s3 ∧ v = s2)) →
        g (subMod z u p) = 0 →
        g (subMod z v p) = 2 →
        False := by
    intro u v huv hzu0 hzv2
    have hzs1_eq : (z + s1) % p = a (2 * t) % p := ha_mod_succ (2 * t)
    -- Step A: g (subMod (a (2 * t)) u p) = 1 and g (subMod (a (2 * t)) v p) = 0
    have ha2t_u_ne0 : g (subMod (a (2 * t)) u p) ≠ 0 := by
      have hrm0 := (cycle_rev_zero_iff hc (subMod z u p)).1 hzu0
      unfold revMex3 at hrm0
      have hnz := (mex3_not_mem (g (subMod z u p + s1)) (g (subMod z u p + s2))
        (g (subMod z u p + s3))).1
      rw [hrm0] at hnz
      have heq_a2t : g (subMod z u p + s1) = g (subMod (a (2 * t)) u p) := g_shift_sub_s1 (2 * t) u
      omega
    have hbp := hbot_pair (2 * t - 1) (Nat.le_refl _)
    rw [show 2 * t - 1 + 1 = 2 * t by omega] at hbp
    have ha2t_u1 : g (subMod (a (2 * t)) u p) = 1 := by
      rcases huv with ⟨hu2, _⟩ | ⟨hu3, _⟩
      · rw [hu2] at ha2t_u_ne0 ⊢; rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · rw [hu3] at ha2t_u_ne0 ⊢; rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have ha2t_v0 : g (subMod (a (2 * t)) v p) = 0 := by
      rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
      · rw [hv3]; rw [hu2] at ha2t_u1; rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · rw [hv2]; rw [hu3] at ha2t_u1; rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    -- Step B: pull back via bottom strip to g (subMod (a 1) u p) = 0, g (subMod (a 1) v p) = 1
    have ha1_v1 : g (subMod (a 1) v p) = 1 := by
      rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
      · rw [hv3]; rw [hu2] at ha2t_u1; rw [← hbot_s2]; exact ha2t_u1
      · rw [hv2]; rw [hu3] at ha2t_u1; rw [← hbot_s3]; exact ha2t_u1
    -- Step C: cycle_rev_one_iff at subMod (a 1) v p forces g (subMod (a 1) v p + u) = 0
    have hrm1 := (cycle_rev_one_iff hc hferg (subMod (a 1) v p)).1 ha1_v1
    unfold revMex3 at hrm1
    have h0in := ((mex3_eq_one_iff _ _ _).1 hrm1).1
    have h_a1vs1_ne0 : g (subMod (a 1) v p + s1) ≠ 0 := by
      rw [g_shift_sub_s1 0 v]
      have hsub := cycle_sub_ne hc (a 0)
      rw [ha0] at hsub
      rcases huv with ⟨_, hv3⟩ | ⟨_, hv2⟩
      · rw [hv3]; exact hsub.2.2
      · rw [hv2]; exact hsub.2.1
    have h_a1vv_eq : g (subMod (a 1) v p + v) = 3 := by
      rw [g_sub_add hc (a 1) v, g_a1]
    have h_a1vu_0 : g (subMod (a 1) v p + u) = 0 := by
      rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
      · subst hu2; subst hv3; rcases h0in with h | h | h
        · exact absurd h h_a1vs1_ne0
        · exact h
        · omega
      · subst hu3; subst hv2; rcases h0in with h | h | h
        · exact absurd h h_a1vs1_ne0
        · omega
        · exact h
    -- Hence hfwd at a 1 + u forces g (a 1 + u) ≠ 0, so by top strip g (a 1 + u) = 1!
    have h_a1u_ne0 : g (a 1 + u) ≠ 0 := by
      have hne := cycle_sub_ne hc (a 1 + u)
      have hcomm : g (subMod (a 1 + u) v p) = g (subMod (a 1) v p + u) := (g_sub_add_comm hc (a 1) u v).symm
      rcases huv with ⟨_, hv3⟩ | ⟨_, hv2⟩
      · intro h0; apply hne.2.2; rw [← hv3, hcomm, h_a1vu_0, h0]
      · intro h0; apply hne.2.1; rw [← hv2, hcomm, h_a1vu_0, h0]
    have htp1 := htop_1
    have h_a1u_1 : g (a 1 + u) = 1 := by
      rcases huv with ⟨hu2, _⟩ | ⟨hu3, _⟩
      · subst hu2; rcases htp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · subst hu3; rcases htp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    -- Step D: cycle_rev_two_of_eq_two at subMod z v p forces g (subMod z v p + u) = 1
    have hrm2z := cycle_rev_two_of_eq_two hc hferg hzv2
    unfold revMex3 at hrm2z
    have ht2 := (mex3_eq_two_iff _ _ _).1 hrm2z
    have h_zvs1_0 : g (subMod z v p + s1) = 0 := by
      rw [g_shift_sub_s1 (2 * t) v]; exact ha2t_v0
    have h_zvv_3 : g (subMod z v p + v) = 3 := by
      rw [g_sub_add hc z v, hz3]
    have h_zvu_1 : g (subMod z v p + u) = 1 := by
      have h1m := ht2.2.1
      rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
      · subst hu2; subst hv3; rcases h1m with h | h | h
        · omega
        · exact h
        · omega
      · subst hu3; subst hv2; rcases h1m with h | h | h
        · omega
        · omega
        · exact h
    -- Hence hfwd at z + u forbids 1, so by top strip g (z + u) = 0!
    have h_zu_ne1 : g (z + u) ≠ 1 := by
      have hne := cycle_sub_ne hc (z + u)
      have hcomm : g (subMod (z + u) v p) = g (subMod z v p + u) := (g_sub_add_comm hc z u v).symm
      rcases huv with ⟨_, hv3⟩ | ⟨_, hv2⟩
      · intro h1; apply hne.2.2; rw [← hv3, hcomm, h_zvu_1, h1]
      · intro h1; apply hne.2.1; rw [← hv2, hcomm, h_zvu_1, h1]
    -- Contradiction with htop_s2 / htop_s3!
    rcases huv with ⟨hu2, _⟩ | ⟨hu3, _⟩
    · rw [hu2] at h_a1u_1 h_zu_ne1
      have heq : g (z + s2) = g (a 1 + s2) := htop_s2
      omega
    · rw [hu3] at h_a1u_1 h_zu_ne1
      have heq : g (z + s3) = g (a 1 + s3) := htop_s3
      omega
  have hmz := hc.hmex z
  rw [hz3, hzm1] at hmz
  have h2mem := ((mex3_eq_three_iff _ _ _).1 hmz.symm).2.2.1
  have h0mem := ((mex3_eq_three_iff _ _ _).1 hmz.symm).1
  rcases h2mem with h | h | h
  · omega
  · refine htwo_case s3 s2 (Or.inr ⟨rfl, rfl⟩) ?_ h
    rcases h0mem with h0 | h0 | h0
    · omega
    · omega
    · exact h0
  · refine htwo_case s2 s3 (Or.inl ⟨rfl, rfl⟩) ?_ h
    rcases h0mem with h0 | h0 | h0
    · omega
    · exact h0
    · omega

/-- **Main Cycle Theorem (`Cond(a) -> RevMex`)**: On every periodic 3-move cycle satisfying
    forward-mex and Ferguson 0–1 pairing, Condition (a) implies reverse-mex everywhere. -/
theorem cycle_condA_implies_revMex {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0)
    (hcond : SatisfiesCondA g 0 p s1 s3) :
    ∀ x, g x = revMex3 g s1 s2 s3 x := by
  intro x
  exact Classical.byContradiction fun hne => by
    have hfail := cycle_rev_mex_only_fails_at_3_before_0 hc hferg (Ne.symm hne)
    obtain ⟨d, hd4, hdeven, hd0, hdmin⟩ :=
      cycle_rmFail_even_gap hc hferg hfail.1 hfail.2.1 hfail.2.2
    have hw_lt : (x + s1) % p < p := Nat.mod_lt _ hc.hp
    have hw0 : g (0 + (x + s1) % p) = 0 := by
      rw [Nat.zero_add, periodic_eq_mod hc.hp hc.hper]
      exact hfail.2.2
    have hca := hcond.2 ((x + s1) % p) d hw_lt hw0 hd4 hdeven hd0 hdmin
    exact cycle_rmFail_breaks_condA_at_w hc hferg hfail.1 hfail.2.1 hca

private theorem vWall3_shift_mul_p {s1 s2 s3 q p : Nat}
    (hper : ∀ x, q ≤ x → vWall3 s1 s2 s3 (x + p) = vWall3 s1 s2 s3 x) :
    ∀ k x, q ≤ x → vWall3 s1 s2 s3 (x + k * p) = vWall3 s1 s2 s3 x := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [show x + (k + 1) * p = (x + k * p) + p by rw [Nat.add_mul, Nat.one_mul]; omega]
    rw [hper _ (by omega), ih x hx]

private theorem vWall3_period_mod {s1 s2 s3 q p : Nat} (_hp : 0 < p)
    (hper : ∀ x, q ≤ x → vWall3 s1 s2 s3 (x + p) = vWall3 s1 s2 s3 x) :
    ∀ z, q ≤ z → vWall3 s1 s2 s3 z = vWall3 s1 s2 s3 (q + (z - q) % p) := by
  intro z hz
  have hdiv := Nat.div_add_mod (z - q) p
  have hz_eq : z = q + (z - q) % p + ((z - q) / p) * p := by rw [Nat.mul_comm]; omega
  calc
    vWall3 s1 s2 s3 z = vWall3 s1 s2 s3 (q + (z - q) % p + ((z - q) / p) * p) := by
      rw [← hz_eq]
    _ = vWall3 s1 s2 s3 (q + (z - q) % p) :=
      vWall3_shift_mul_p hper _ _ (by omega)

/-- **Anchored Eventual Sufficiency Theorem (`Cond(a) -> RevMexFrom`)**:
    For any anchored 3-move subtraction game `0 < s1 < s2 < s3` that is periodic from `q`
    with period `p > 0`, Condition (a) on `[q, q + p)` implies reverse-mex for all `x ≥ q`. -/
theorem vWall3_condA_implies_revMexFrom {s1 s2 s3 q p : Nat}
    (hs1 : 0 < s1) (hs12 : s1 < s2) (hs23 : s2 < s3) (hp : 0 < p)
    (hper : ∀ x, q ≤ x → vWall3 s1 s2 s3 (x + p) = vWall3 s1 s2 s3 x)
    (hcond : SatisfiesCondA (vWall3 s1 s2 s3) q p s1 s3) :
    RevMexFrom (vWall3 s1 s2 s3) q s1 s2 s3 := by
  have hs2 : 0 < s2 := by omega
  have hs3 : 0 < s3 := by omega
  let g : Nat → Nat := fun u => vWall3 s1 s2 s3 (q + u % p)
  have hcyc : PeriodicFwdCycle g p s1 s2 s3 := by
    refine ⟨hp, ?_, ?_⟩
    · intro u; dsimp only [g]; rw [Nat.add_mod_right]
    · intro u
      let M := q + u % p + (s3 + 1) * p
      have hs3_mul : s3 ≤ (s3 + 1) * p :=
        Nat.le_trans (by omega : s3 ≤ s3 + 1) (Nat.le_mul_of_pos_right (s3 + 1) hp)
      have hM_q : q ≤ M := by omega
      have hM_s3 : s3 ≤ M := by omega
      have hgu : g u = vWall3 s1 s2 s3 M := by
        dsimp only [g]
        rw [vWall3_shift_mul_p hper (s3 + 1) (q + u % p) (by omega)]
      have hg_sub : ∀ a, a ≤ s3 → g (subMod u a p) = vWall3 s1 s2 s3 (M - a) := by
        intro a ha
        have hMa_q : q ≤ M - a := by omega
        have hm := vWall3_period_mod hp hper (M - a) hMa_q
        have hrem : (M - a - q) % p = subMod u a p := by
          have hsub_q : M - a - q = u % p + ((s3 + 1) * p - a) := by
            have ha_mul : a ≤ (s3 + 1) * p := Nat.le_trans ha hs3_mul
            omega
          rw [hsub_q]
          unfold subMod
          have hle : a % p ≤ p := Nat.le_of_lt (Nat.mod_lt a hp)
          have hdm : (a / p) * p + a % p = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a p
          have heq : u % p + ((s3 + 1) * p - a) + (a / p + 1) * p = u % p + p - a % p + (s3 + 1) * p := by
            have ha_mul : a ≤ (s3 + 1) * p := Nat.le_trans ha hs3_mul
            have h3 : (a / p + 1) * p = a / p * p + p := by rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [← Nat.add_mul_mod_self_right (u % p + ((s3 + 1) * p - a)) (a / p + 1) p]
          rw [heq, Nat.add_mul_mod_self_right]
          exact subMod_mod_left (a := u) (b := a) hp
        have hg_sub_eq : g (subMod u a p) = vWall3 s1 s2 s3 (q + (M - a - q) % p) := by
          rw [hrem]; dsimp only [g]; rw [Nat.mod_eq_of_lt (subMod_lt hp)]
        rw [hm, hg_sub_eq]
      rw [hgu, hg_sub s1 (by omega), hg_sub s2 (by omega), hg_sub s3 (Nat.le_refl _)]
      rw [vWall3_eq hs1 hs2 hs3 M]
      unfold wall3Opts mex3
      simp only [show s1 ≤ M by omega, show s2 ≤ M by omega, show s3 ≤ M by omega, ↓reduceIte]
      rfl
  have hferg_g : ∀ u, g (u + s1) = 1 ↔ g u = 0 := by
    intro u
    let N := q + u % p + (s1 + 1) * p
    have hN_q : q ≤ N := by omega
    have hNs1_q : q ≤ N + s1 := by omega
    have hgu : g u = vWall3 s1 s2 s3 N := by
      dsimp only [g]; rw [vWall3_shift_mul_p hper (s1 + 1) (q + u % p) (by omega)]
    have hgu1 : g (u + s1) = vWall3 s1 s2 s3 (N + s1) := by
      rw [vWall3_period_mod hp hper (N + s1) hNs1_q]
      dsimp only [g]
      have heq : (N + s1 - q) % p = (u + s1) % p := by
        have hs : N + s1 - q = u % p + s1 + (s1 + 1) * p := by omega
        rw [hs, Nat.add_mul_mod_self_right, Nat.add_mod (u % p), Nat.mod_mod, ← Nat.add_mod]
      rw [heq]
    have hf := vWall3_eq_one_iff hs1 (by omega : s1 ≤ s2) (by omega : s1 ≤ s3) (N + s1)
    have hle : s1 ≤ N + s1 := by omega
    rw [hgu1, hgu]
    simp only [hle, Nat.add_sub_cancel, true_and] at hf
    exact hf
  have hcond_g : SatisfiesCondA g 0 p s1 s3 := by
    refine ⟨hp, ?_⟩
    intro w d hw hg0 hd4 hdeven hgd0 hmin
    have hg_eq : ∀ y, g y = vWall3 s1 s2 s3 (q + y % p) := fun _ => rfl
    have hca := hcond.2 w d hw
      (by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt hw] using hg0)
      hd4 hdeven
      (by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w) (b := d * s1) hp)] using hgd0)
      (fun k hk1 hkd => by
        have hk := hmin k hk1 hkd
        simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w) (b := k * s1) hp)] using hk)
    simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w + s3) (b := s1) hp),
           Nat.mod_eq_of_lt (subMod_lt (a := w + s3) (b := 3 * s1) hp)] using hca
  have hrev_g := cycle_condA_implies_revMex hcyc hferg_g hcond_g
  intro x hx
  have hx_eq : vWall3 s1 s2 s3 x = g (x - q) := by
    dsimp only [g]; exact vWall3_period_mod hp hper x hx
  have hx1_eq : vWall3 s1 s2 s3 (x + s1) = g ((x - q) + s1) := by
    rw [vWall3_period_mod hp hper (x + s1) (by omega)]
    dsimp only [g]
    have h : (x + s1 - q) % p = ((x - q) + s1) % p := by
      have : x + s1 - q = (x - q) + s1 := by omega
      rw [this]
    rw [h]
  have hx2_eq : vWall3 s1 s2 s3 (x + s2) = g ((x - q) + s2) := by
    rw [vWall3_period_mod hp hper (x + s2) (by omega)]
    dsimp only [g]
    have h : (x + s2 - q) % p = ((x - q) + s2) % p := by
      have : x + s2 - q = (x - q) + s2 := by omega
      rw [this]
    rw [h]
  have hx3_eq : vWall3 s1 s2 s3 (x + s3) = g ((x - q) + s3) := by
    rw [vWall3_period_mod hp hper (x + s3) (by omega)]
    dsimp only [g]
    have h : (x + s3 - q) % p = ((x - q) + s3) % p := by
      have : x + s3 - q = (x - q) + s3 := by omega
      rw [this]
    rw [h]
  unfold revMex3 at hrev_g ⊢
  rw [hx_eq, hx1_eq, hx2_eq, hx3_eq]
  exact hrev_g (x - q)

private theorem cycle_rmFail_breaks_condA_at_w_s2 {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) {x : Nat}
    (hx3 : g x = 3) (hrm2 : revMex3 g s1 s2 s3 x = 2) :
    ¬ (g (0 + subMod ((x + s1) % p + s2) s1 p) ≠ 0 ∧
       g (0 + subMod ((x + s1) % p + s2) (3 * s1) p) = 0) := by
  rintro ⟨hne0, h3eq0⟩
  simp only [Nat.zero_add] at hne0 h3eq0
  rw [subMod_add_mod_left hc.hp,
      show x + s1 + s2 = x + s2 + s1 by omega] at hne0 h3eq0
  have heq_w : subMod (x + s2 + s1) s1 p = (x + s2) % p := by
    rw [add_subMod_eq hc.hp (by omega : s1 ≤ x + s2 + s1), Nat.add_sub_cancel]
  rw [heq_w, periodic_eq_mod hc.hp hc.hper] at hne0
  have h3_eq : subMod (x + s2 + s1) (3 * s1) p = subMod (subMod (x + s2) s1 p) s1 p := by
    rw [show 3 * s1 = s1 + 2 * s1 by omega, ← subMod_subMod hc.hp, heq_w,
        subMod_mod_left hc.hp, show 2 * s1 = s1 + s1 by omega, ← subMod_subMod hc.hp]
  rw [h3_eq] at h3eq0
  have h1 : g (subMod (x + s2) s1 p) = 1 := (hferg_sub hc hferg _).2 h3eq0
  have hne1 : g (x + s2) ≠ 1 := by
    have hne := (cycle_sub_ne hc (x + s2)).1
    rw [h1] at hne
    exact hne.symm
  have hne2 : g (x + s2) ≠ 2 := by
    unfold revMex3 at hrm2
    exact ((mex3_eq_two_iff _ _ _).1 hrm2).2.2.2.1
  have hne3 : g (x + s2) ≠ 3 := by
    have hadd := cycle_add_ne hc x
    rw [hx3] at hadd
    exact hadd.2.1
  have hlt := cycle_lt_four hc (x + s2)
  omega

/-- Symmetrized Condition `(a)` is sufficient for reverse-mex everywhere on every
    periodic 3-move cycle satisfying forward-mex and Ferguson pairing. -/
theorem cycle_condASym_implies_revMex {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0)
    (hcond : SatisfiesCondASym g 0 p s1 s2 s3) :
    ∀ x, g x = revMex3 g s1 s2 s3 x := by
  intro x
  exact Classical.byContradiction fun hne => by
    have hfail := cycle_rev_mex_only_fails_at_3_before_0 hc hferg (Ne.symm hne)
    obtain ⟨d, hd4, hdeven, hd0, hdmin⟩ :=
      cycle_rmFail_even_gap hc hferg hfail.1 hfail.2.1 hfail.2.2
    have hw_lt : (x + s1) % p < p := Nat.mod_lt _ hc.hp
    have hw0 : g (0 + (x + s1) % p) = 0 := by
      rw [Nat.zero_add, periodic_eq_mod hc.hp hc.hper]
      exact hfail.2.2
    rcases hcond.2 ((x + s1) % p) d hw_lt hw0 hd4 hdeven hd0 hdmin with h3 | h2
    · exact cycle_rmFail_breaks_condA_at_w hc hferg hfail.1 hfail.2.1 h3
    · exact cycle_rmFail_breaks_condA_at_w_s2 hc hferg hfail.1 hfail.2.1 h2

/-- Reverse-mex everywhere implies pointwise symmetrized Condition `(a)` on every
    periodic 3-move cycle satisfying forward-mex and Ferguson pairing. -/
theorem cycle_revMex_implies_condASym {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0)
    (hrev : ∀ x, g x = revMex3 g s1 s2 s3 x) :
    SatisfiesCondASym g 0 p s1 s2 s3 := by
  refine ⟨hc.hp, ?_⟩
  intro w d hw hg0 hd4 hdeven hgd0 hmin
  let a : Nat → Nat := fun m => subMod w (m * s1) p
  have ha0 : g (a 0) = 0 := by
    simpa [a, Nat.zero_mul, subMod_zero, Nat.zero_add, Nat.mod_eq_of_lt hw] using hg0
  have ha_d : g (a d) = 0 := by
    simpa [a, Nat.zero_add] using hgd0
  have ha_step_add : ∀ m, g (a (m + 1) + s1) = g (a m) := fun m => g_sub_mul_add hc w m s1
  have ha_step_sub : ∀ m, g (subMod (a m) s1 p) = g (a (m + 1)) := fun m =>
    (g_sub_mul_succ hc w m s1).symm
  have ha_mod_succ : ∀ m, (a (m + 1) + s1) % p = a m % p := fun m => by
    dsimp only [a]
    rw [show (m + 1) * s1 = m * s1 + s1 by rw [Nat.add_mul, Nat.one_mul],
        ← subMod_subMod hc.hp, subMod_add_right hc.hp]
  have g_add_shift_s1 : ∀ m c, g (a (m + 1) + c + s1) = g (a m + c) := fun m c => by
    apply g_eq_of_mod_eq hc
    rw [show a (m + 1) + c + s1 = (a (m + 1) + s1) + c by omega,
        Nat.add_mod (a (m + 1) + s1), ha_mod_succ, ← Nat.add_mod]
  have g_shift_sub_s1 : ∀ m c, g (subMod (a (m + 1)) c p + s1) = g (subMod (a m) c p) := fun m c => by
    rw [g_sub_add_comm hc]
    apply g_eq_of_mod_eq hc
    rw [← subMod_mod_left hc.hp, ha_mod_succ, subMod_mod_left hc.hp]
  have ha_ne0 : ∀ m, 1 ≤ m → m < d → g (a m) ≠ 0 := fun m hm1 hmd => by
    simpa [a, Nat.zero_add] using hmin m hm1 hmd
  have ha_ne1 : ∀ m, 1 ≤ m → m + 1 < d → g (a m) ≠ 1 := fun m hm1 hmd h1 => by
    have h0 := (hferg_sub hc hferg (a m)).1 h1
    rw [ha_step_sub m] at h0
    exact ha_ne0 (m + 1) (by omega) (by omega) h0
  have ha1_23 : g (a 1) = 2 ∨ g (a 1) = 3 := by
    have hlt := cycle_lt_four hc (a 1)
    have hn0 := ha_ne0 1 (by omega) (by omega)
    have hn1 := ha_ne1 1 (by omega) (by omega)
    omega
  have ha2_23 : g (a 2) = 2 ∨ g (a 2) = 3 := by
    have hlt := cycle_lt_four hc (a 2)
    have hn0 := ha_ne0 2 (by omega) (by omega)
    have hn1 := ha_ne1 2 (by omega) (by omega)
    omega
  -- Witness builder: from g (a 1 + s') = 1 and g (a 1 + s) ≠ 0, derive Condition (a) along axis s
  have hbuild_axis : ∀ s s', ((s = s3 ∧ s' = s2) ∨ (s = s2 ∧ s' = s3)) →
      g (a 1 + s') = 1 → g (a 1 + s) ≠ 0 →
      g (0 + subMod (w + s) s1 p) ≠ 0 ∧ g (0 + subMod (w + s) (3 * s1) p) = 0 := by
    intro s s' hax ha1_sp ha1_s_ne0
    have ha2_sp0 : g (a 2 + s') = 0 := by
      apply (hferg (a 2 + s')).1
      rw [g_add_shift_s1 1 s']
      exact ha1_sp
    have hrm_a2 : revMex3 g s1 s2 s3 (a 2) = 2 ∨ revMex3 g s1 s2 s3 (a 2) = 3 := by
      rcases ha2_23 with h2 | h3
      · left; exact (hrev (a 2)).symm.trans h2
      · right; exact (hrev (a 2)).symm.trans h3
    have h1_mem_a2 : g (a 2 + s1) = 1 ∨ g (a 2 + s2) = 1 ∨ g (a 2 + s3) = 1 := by
      unfold revMex3 at hrm_a2
      rcases hrm_a2 with hr2 | hr3
      · exact ((mex3_eq_two_iff _ _ _).1 hr2).2.1
      · exact ((mex3_eq_three_iff _ _ _).1 hr3).2.1
    have ha2_s1_ne1 : g (a 2 + s1) ≠ 1 := by
      rw [ha_step_add 1]
      rcases ha1_23 with h | h <;> omega
    have ha2_s_1 : g (a 2 + s) = 1 := by
      rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h1_mem_a2 with h | h | h
        · exact absurd h ha2_s1_ne1
        · omega
        · exact h
      · rcases h1_mem_a2 with h | h | h
        · exact absurd h ha2_s1_ne1
        · exact h
        · omega
    constructor
    · have hz1_eq : g (0 + subMod (w + s) s1 p) = g (a 1 + s) := by
        simp only [Nat.zero_add]
        rw [← g_sub_add_comm hc w s s1]
        dsimp only [a]
        rw [Nat.one_mul]
      rw [hz1_eq]
      exact ha1_s_ne0
    · have hz2_eq : g (0 + subMod (w + s) (3 * s1) p) = g (subMod (a 2 + s) s1 p) := by
        simp only [Nat.zero_add, a]
        rw [← g_sub_add_comm hc w s (3 * s1), show 3 * s1 = 2 * s1 + s1 by omega,
            ← subMod_subMod hc.hp, g_sub_add_comm hc (subMod w (2 * s1) p) s s1]
      rw [hz2_eq, ← hferg_sub hc hferg (a 2 + s)]
      exact ha2_s_1
  rcases ha1_23 with ha1_2 | ha1_3
  · -- Case g (a 1) = 2:
    have hrm_a1 : revMex3 g s1 s2 s3 (a 1) = 2 := (hrev (a 1)).symm.trans ha1_2
    unfold revMex3 at hrm_a1
    have ht1 := (mex3_eq_two_iff _ _ _).1 hrm_a1
    have ha1_s1_0 : g (a 1 + s1) = 0 := by rw [ha_step_add 0]; exact ha0
    -- Choose s' with g (a 1 + s') = 1, s the other of {s2, s3}, and prove g (a 1 + s) ≠ 0
    have hpair1 : (g (a 1 + s2) = 1 ∧ g (a 1 + s3) ≠ 1) ∨ (g (a 1 + s3) = 1 ∧ g (a 1 + s2) ≠ 1) ∨ (g (a 1 + s2) = 1 ∧ g (a 1 + s3) = 1) := by
      rcases ht1.2.1 with h | h | h
      · omega
      · by_cases h3 : g (a 1 + s3) = 1
        · exact Or.inr (Or.inr ⟨h, h3⟩)
        · exact Or.inl ⟨h, h3⟩
      · by_cases h2 : g (a 1 + s2) = 1
        · exact Or.inr (Or.inr ⟨h2, h⟩)
        · exact Or.inr (Or.inl ⟨h, h2⟩)
    -- Contradiction lemma if g (a 1 + s) = 0 and g (a 1 + s') = 1 under ha1_2
    have hno_zero : ∀ s s', ((s = s3 ∧ s' = s2) ∨ (s = s2 ∧ s' = s3)) →
        g (a 1 + s') = 1 → g (a 1 + s) = 0 → False := by
      intro s s' hax ha1_sp1 ha1_s0
      have ha_val : ∀ m, 1 ≤ m → m + 1 < d → g (a m) = (if m % 2 = 1 then 2 else 3) := by
        intro m
        induction m with
        | zero => intro hm; omega
        | succ m ih =>
          intro hm1 hmd
          cases m with
          | zero => exact ha1_2
          | succ m =>
            have hn0 := ha_ne0 (m + 2) (by omega) (by omega)
            have hn1 := ha_ne1 (m + 2) (by omega) (by omega)
            have hlt := cycle_lt_four hc (a (m + 2))
            have ih_prev := ih (by omega) (by omega)
            have hdiff : g (a (m + 2)) ≠ g (a (m + 1)) := by
              have hne := (cycle_sub_ne hc (a (m + 1))).1
              rw [ha_step_sub (m + 1)] at hne
              exact hne
            rw [show m + 1 + 1 = m + 2 by omega]
            by_cases hmod : (m + 1) % 2 = 1
            · have hmod2 : (m + 2) % 2 ≠ 1 := by omega
              simp only [hmod, hmod2, ↓reduceIte] at ih_prev ⊢
              omega
            · have hmod2 : (m + 2) % 2 = 1 := by omega
              simp only [hmod, hmod2, ↓reduceIte] at ih_prev ⊢
              omega
      have ha_23 : ∀ m, 1 ≤ m → m + 1 < d → g (a m) = 2 ∨ g (a m) = 3 := fun m hm1 hmd => by
        have hv := ha_val m hm1 hmd
        by_cases hm : m % 2 = 1 <;> simp [hm] at hv <;> omega
      have ha_dm1 : g (a (d - 1)) = 1 := by
        apply (hferg_sub hc hferg (a (d - 1))).2
        rw [ha_step_sub (d - 1), show d - 1 + 1 = d by omega]
        exact ha_d
      let t := (d - 2) / 2
      have ht1_ : 1 ≤ t := by omega
      have hd_eq : d = 2 * t + 2 := by omega
      have htop_1 : (g (a 1 + s2) = 0 ∧ g (a 1 + s3) = 1) ∨ (g (a 1 + s2) = 1 ∧ g (a 1 + s3) = 0) := by
        rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨ha1_sp1, ha1_s0⟩
        · exact Or.inl ⟨ha1_s0, ha1_sp1⟩
      have htop_pair : ∀ k, k ≤ 2 * t - 1 →
          (g (a (k + 1) + s2) = 0 ∧ g (a (k + 1) + s3) = 1) ∨
          (g (a (k + 1) + s2) = 1 ∧ g (a (k + 1) + s3) = 0) := by
        intro k hk
        cases k with
        | zero => exact htop_1
        | succ k =>
          rw [show k + 1 + 1 = k + 2 by omega]
          apply pair01_of_add_rev23 hc hferg
          · exact ha_23 (k + 2) (by omega) (by omega)
          · rw [ha_step_add (k + 1)]
            exact ha_23 (k + 1) (by omega) (by omega)
      have htop_even : ∀ k, k ≤ 2 * t - 1 →
          (k % 2 = 0 → g (a (k + 1) + s2) = g (a 1 + s2) ∧ g (a (k + 1) + s3) = g (a 1 + s3)) ∧
          (k % 2 = 1 → g (a (k + 1) + s2) = g (a 1 + s3) ∧ g (a (k + 1) + s3) = g (a 1 + s2)) := by
        intro k
        induction k with
        | zero => intro _; refine ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        | succ k ih =>
          intro hk
          have ihk := ih (by omega)
          have hp0 := htop_pair k (by omega)
          have hp1 := htop_pair (k + 1) hk
          have hu_step : g (a (k + 1) + s2) = 1 ↔ g (a (k + 2) + s2) = 0 := by
            have h1 := hferg (a (k + 2) + s2); rw [g_add_shift_s1 (k + 1) s2] at h1; exact h1
          have hv_step : g (a (k + 1) + s3) = 1 ↔ g (a (k + 2) + s3) = 0 := by
            have h1 := hferg (a (k + 2) + s3); rw [g_add_shift_s1 (k + 1) s3] at h1; exact h1
          have hfl := strip_step_flip hu_step hv_step hp0 hp1
          constructor <;> intro hm
          · have hm' : k % 2 = 1 := by omega
            rcases ihk.2 hm' with ⟨e2, e3⟩
            rw [show k + 1 + 1 = k + 2 by omega]
            rcases htop_1 with ⟨t2, t3⟩ | ⟨t2, t3⟩ <;> rcases hfl with ⟨_, b2, _, b3⟩ | ⟨_, b2, _, b3⟩ <;> omega
          · have hm' : k % 2 = 0 := by omega
            rcases ihk.1 hm' with ⟨e2, e3⟩
            rw [show k + 1 + 1 = k + 2 by omega]
            rcases htop_1 with ⟨t2, t3⟩ | ⟨t2, t3⟩ <;> rcases hfl with ⟨_, b2, _, b3⟩ | ⟨_, b2, _, b3⟩ <;> omega
      have hbot_pair : ∀ k, k ≤ 2 * t - 2 →
          (g (subMod (a (k + 1)) s2 p) = 0 ∧ g (subMod (a (k + 1)) s3 p) = 1) ∨
          (g (subMod (a (k + 1)) s2 p) = 1 ∧ g (subMod (a (k + 1)) s3 p) = 0) := by
        intro k hk
        apply pair01_of_sub_mex23 hc
        · exact ha_23 (k + 1) (by omega) (by omega)
        · rw [ha_step_sub (k + 1)]
          exact ha_23 (k + 2) (by omega) (by omega)
      have hbot_even : ∀ k, k ≤ 2 * t - 2 →
          (k % 2 = 0 → g (subMod (a (k + 1)) s2 p) = g (subMod (a 1) s2 p) ∧
                       g (subMod (a (k + 1)) s3 p) = g (subMod (a 1) s3 p)) ∧
          (k % 2 = 1 → g (subMod (a (k + 1)) s2 p) = g (subMod (a 1) s3 p) ∧
                       g (subMod (a (k + 1)) s3 p) = g (subMod (a 1) s2 p)) := by
        intro k
        induction k with
        | zero => intro _; refine ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        | succ k ih =>
          intro hk
          have ihk := ih (by omega)
          have hp0 := hbot_pair k (by omega)
          have hp1 := hbot_pair (k + 1) hk
          have hu_step : g (subMod (a (k + 1)) s2 p) = 1 ↔ g (subMod (a (k + 1 + 1)) s2 p) = 0 := by
            have h1 := hferg (subMod (a (k + 1 + 1)) s2 p); rw [g_shift_sub_s1 (k + 1) s2] at h1; exact h1
          have hv_step : g (subMod (a (k + 1)) s3 p) = 1 ↔ g (subMod (a (k + 1 + 1)) s3 p) = 0 := by
            have h1 := hferg (subMod (a (k + 1 + 1)) s3 p); rw [g_shift_sub_s1 (k + 1) s3] at h1; exact h1
          have hfl := strip_step_flip hu_step hv_step hp0 hp1
          have hbot1 := hbot_pair 0 (by omega)
          constructor <;> intro hm
          · have hm' : k % 2 = 1 := by omega
            rcases ihk.2 hm' with ⟨e2, e3⟩
            rcases hbot1 with ⟨t2, t3⟩ | ⟨t2, t3⟩ <;> rcases hfl with ⟨_, b2, _, b3⟩ | ⟨_, b2, _, b3⟩ <;> omega
          · have hm' : k % 2 = 0 := by omega
            rcases ihk.1 hm' with ⟨e2, e3⟩
            rcases hbot1 with ⟨t2, t3⟩ | ⟨t2, t3⟩ <;> rcases hfl with ⟨_, b2, _, b3⟩ | ⟨_, b2, _, b3⟩ <;> omega
      let z := a (2 * t)
      have hz3 : g z = 3 := by
        have hv := ha_val (2 * t) (by omega) (by omega)
        have hne : (2 * t) % 2 ≠ 1 := by omega
        simp only [hne, ↓reduceIte] at hv
        exact hv
      have hzm1 : g (subMod z s1 p) = 1 := by
        rw [ha_step_sub (2 * t), show 2 * t + 1 = d - 1 by omega]
        exact ha_dm1
      have htop_eq_raw := (htop_even (2 * t - 1) (Nat.le_refl _)).2 (by omega)
      rw [show 2 * t - 1 + 1 = 2 * t by omega] at htop_eq_raw
      rcases htop_eq_raw with ⟨htop_s2, htop_s3⟩
      have hbot_eq_raw := (hbot_even (2 * t - 2) (Nat.le_refl _)).1 (by omega)
      rw [show 2 * t - 2 + 1 = 2 * t - 1 by omega] at hbot_eq_raw
      rcases hbot_eq_raw with ⟨hbot_s2, hbot_s3⟩
      have hcore : ∀ (u v : Nat),
          ((u = s2 ∧ v = s3) ∨ (u = s3 ∧ v = s2)) →
          g (subMod z u p) = 0 → g (subMod z v p) = 2 → False := by
        intro u v huv hzu0 hzv2
        have ha_u_ne0 : g (subMod (a (2 * t - 1)) u p) ≠ 0 := by
          have hrm0 := (cycle_rev_zero_iff hc (subMod z u p)).1 hzu0
          unfold revMex3 at hrm0
          have hnz := (mex3_not_mem (g (subMod z u p + s1)) (g (subMod z u p + s2))
            (g (subMod z u p + s3))).1
          rw [hrm0] at hnz
          have heq_p : g (subMod z u p + s1) = g (subMod (a (2 * t - 1)) u p) := by
            have := g_shift_sub_s1 (2 * t - 1) u
            rw [show 2 * t - 1 + 1 = 2 * t by omega] at this
            exact this
          omega
        have hbp := hbot_pair (2 * t - 2) (Nat.le_refl _)
        rw [show 2 * t - 2 + 1 = 2 * t - 1 by omega] at hbp
        have ha_p_u1 : g (subMod (a (2 * t - 1)) u p) = 1 := by
          rcases huv with ⟨hu2, _⟩ | ⟨hu3, _⟩
          · rw [hu2] at ha_u_ne0 ⊢; rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · rw [hu3] at ha_u_ne0 ⊢; rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have ha_p_v0 : g (subMod (a (2 * t - 1)) v p) = 0 := by
          rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
          · rw [hv3]; rw [hu2] at ha_p_u1; rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · rw [hv2]; rw [hu3] at ha_p_u1; rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have ha1_u1 : g (subMod (a 1) u p) = 1 := by
          rcases huv with ⟨hu2, _⟩ | ⟨hu3, _⟩
          · rw [hu2] at ha_p_u1 ⊢; rw [← hbot_s2]; exact ha_p_u1
          · rw [hu3] at ha_p_u1 ⊢; rw [← hbot_s3]; exact ha_p_u1
        have hrm1 := (cycle_rev_one_iff hc hferg (subMod (a 1) u p)).1 ha1_u1
        unfold revMex3 at hrm1
        have h0in := ((mex3_eq_one_iff _ _ _).1 hrm1).1
        have h_a1us1_ne0 : g (subMod (a 1) u p + s1) ≠ 0 := by
          rw [g_shift_sub_s1 0 u]
          have hsub := cycle_sub_ne hc (a 0)
          rw [ha0] at hsub
          rcases huv with ⟨hu2, _⟩ | ⟨hu3, _⟩
          · rw [hu2]; exact hsub.2.1
          · rw [hu3]; exact hsub.2.2
        have h_a1uu_eq : g (subMod (a 1) u p + u) = 2 := by
          rw [g_sub_add hc (a 1) u, ha1_2]
        have h_a1uv_0 : g (subMod (a 1) u p + v) = 0 := by
          rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
          · subst hu2; subst hv3; rcases h0in with h | h | h
            · exact absurd h h_a1us1_ne0
            · omega
            · exact h
          · subst hu3; subst hv2; rcases h0in with h | h | h
            · exact absurd h h_a1us1_ne0
            · exact h
            · omega
        have h_a1v_ne0 : g (a 1 + v) ≠ 0 := by
          have hne := cycle_sub_ne hc (a 1 + v)
          have hcomm : g (subMod (a 1 + v) u p) = g (subMod (a 1) u p + v) := (g_sub_add_comm hc (a 1) v u).symm
          rcases huv with ⟨hu2, _⟩ | ⟨hu3, _⟩
          · intro h0; apply hne.2.1; rw [← hu2, hcomm, h_a1uv_0, h0]
          · intro h0; apply hne.2.2; rw [← hu3, hcomm, h_a1uv_0, h0]
        have htp1 := htop_1
        have h_a1u_0 : g (a 1 + u) = 0 := by
          rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
          · subst hu2; subst hv3; rcases htp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · subst hu3; subst hv2; rcases htp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hrm2z := cycle_rev_two_of_eq_two hc hferg hzv2
        unfold revMex3 at hrm2z
        have ht2 := (mex3_eq_two_iff _ _ _).1 hrm2z
        have h_zvs1_0 : g (subMod z v p + s1) = 0 := by
          have hs := g_shift_sub_s1 (2 * t - 1) v
          rw [show 2 * t - 1 + 1 = 2 * t by omega] at hs
          rw [show z = a (2 * t) from rfl, hs]
          exact ha_p_v0
        have h_zvv_3 : g (subMod z v p + v) = 3 := by rw [g_sub_add hc z v, hz3]
        have h_zvu_1 : g (subMod z v p + u) = 1 := by
          have h1m := ht2.2.1
          rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
          · subst hu2; subst hv3; rcases h1m with h | h | h
            · omega
            · exact h
            · omega
          · subst hu3; subst hv2; rcases h1m with h | h | h
            · omega
            · omega
            · exact h
        have h_zu_ne1 : g (z + u) ≠ 1 := by
          have hne := cycle_sub_ne hc (z + u)
          have hcomm : g (subMod (z + u) v p) = g (subMod z v p + u) := (g_sub_add_comm hc z u v).symm
          rcases huv with ⟨_, hv3⟩ | ⟨_, hv2⟩
          · intro h1; apply hne.2.2; rw [← hv3, hcomm, h_zvu_1, h1]
          · intro h1; apply hne.2.1; rw [← hv2, hcomm, h_zvu_1, h1]
        have h_a1v_1 : g (a 1 + v) = 1 := by
          rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
          · subst hu2; subst hv3; rcases htp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · subst hu3; subst hv2; rcases htp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        rcases huv with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
        · rw [hu2] at h_zu_ne1; rw [hv3] at h_a1v_1
          have heq : g (z + s2) = g (a 1 + s3) := htop_s2
          omega
        · rw [hu3] at h_zu_ne1; rw [hv2] at h_a1v_1
          have heq : g (z + s3) = g (a 1 + s2) := htop_s3
          omega
      have hmz := hc.hmex z
      rw [hz3, hzm1] at hmz
      have h2mem := ((mex3_eq_three_iff _ _ _).1 hmz.symm).2.2.1
      have h0mem := ((mex3_eq_three_iff _ _ _).1 hmz.symm).1
      rcases h2mem with h | h | h
      · omega
      · refine hcore s3 s2 (Or.inr ⟨rfl, rfl⟩) ?_ h
        rcases h0mem with h0 | h0 | h0 <;> first | exact h0 | omega
      · refine hcore s2 s3 (Or.inl ⟨rfl, rfl⟩) ?_ h
        rcases h0mem with h0 | h0 | h0 <;> first | exact h0 | omega
    rcases hpair1 with ⟨h2_1, h3_ne1⟩ | ⟨h3_1, h2_ne1⟩ | ⟨h2_1, h3_1⟩
    · have h3_ne0 : g (a 1 + s3) ≠ 0 := fun h0 => hno_zero s3 s2 (Or.inl ⟨rfl, rfl⟩) h2_1 h0
      exact Or.inl (hbuild_axis s3 s2 (Or.inl ⟨rfl, rfl⟩) h2_1 h3_ne0)
    · have h2_ne0 : g (a 1 + s2) ≠ 0 := fun h0 => hno_zero s2 s3 (Or.inr ⟨rfl, rfl⟩) h3_1 h0
      exact Or.inr (hbuild_axis s2 s3 (Or.inr ⟨rfl, rfl⟩) h3_1 h2_ne0)
    · exact Or.inl (hbuild_axis s3 s2 (Or.inl ⟨rfl, rfl⟩) h2_1 (by omega))
  · -- Case g (a 1) = 3:
    have hrm_a1 : revMex3 g s1 s2 s3 (a 1) = 3 := (hrev (a 1)).symm.trans ha1_3
    unfold revMex3 at hrm_a1
    have ht3 := (mex3_eq_three_iff _ _ _).1 hrm_a1
    have ha1_s1_0 : g (a 1 + s1) = 0 := by rw [ha_step_add 0]; exact ha0
    have h1m := ht3.2.1
    have h2m := ht3.2.2.1
    rcases h1m with h | h | h
    · omega
    · have h3_2 : g (a 1 + s3) = 2 := by
        rcases h2m with h2 | h2 | h2 <;> first | exact h2 | omega
      exact Or.inl (hbuild_axis s3 s2 (Or.inl ⟨rfl, rfl⟩) h (by omega))
    · have h2_2 : g (a 1 + s2) = 2 := by
        rcases h2m with h2 | h2 | h2 <;> first | exact h2 | omega
      exact Or.inr (hbuild_axis s2 s3 (Or.inr ⟨rfl, rfl⟩) h (by omega))

/-- **Cycle Equivalence Theorem (`RevMex <-> Cond(a^{sym})`)**: On every periodic 3-move cycle
    satisfying forward-mex and Ferguson 0–1 pairing, reverse-mex everywhere is equivalent to
    pointwise symmetrized Condition `(a)`. -/
theorem cycle_revMex_iff_condASym {g : Nat → Nat} {p s1 s2 s3 : Nat}
    (hc : PeriodicFwdCycle g p s1 s2 s3)
    (hferg : ∀ x, g (x + s1) = 1 ↔ g x = 0) :
    (∀ x, g x = revMex3 g s1 s2 s3 x) ↔ SatisfiesCondASym g 0 p s1 s2 s3 :=
  ⟨cycle_revMex_implies_condASym hc hferg, cycle_condASym_implies_revMex hc hferg⟩

/-- **Anchored Eventual Equivalence Theorem (`RevMexFrom <-> Cond(a^{sym})`)**: For any
    anchored 3-move subtraction game `0 < s1 < s2 < s3` periodic from `q` with period `p > 0`,
    eventual reverse-mex (`x ≥ q`) is equivalent to pointwise symmetrized Condition `(a)`
    on `[q, q + p)`. -/
theorem vWall3_revMexFrom_iff_condASym {s1 s2 s3 q p : Nat}
    (hs1 : 0 < s1) (hs12 : s1 < s2) (hs23 : s2 < s3) (hp : 0 < p)
    (hper : ∀ x, q ≤ x → vWall3 s1 s2 s3 (x + p) = vWall3 s1 s2 s3 x) :
    RevMexFrom (vWall3 s1 s2 s3) q s1 s2 s3 ↔ SatisfiesCondASym (vWall3 s1 s2 s3) q p s1 s2 s3 := by
  have hs2 : 0 < s2 := by omega
  have hs3 : 0 < s3 := by omega
  let g : Nat → Nat := fun u => vWall3 s1 s2 s3 (q + u % p)
  have hcyc : PeriodicFwdCycle g p s1 s2 s3 := by
    refine ⟨hp, ?_, ?_⟩
    · intro u; dsimp only [g]; rw [Nat.add_mod_right]
    · intro u
      let M := q + u % p + (s3 + 1) * p
      have hs3_mul : s3 ≤ (s3 + 1) * p :=
        Nat.le_trans (by omega : s3 ≤ s3 + 1) (Nat.le_mul_of_pos_right (s3 + 1) hp)
      have hgu : g u = vWall3 s1 s2 s3 M := by
        dsimp only [g]; rw [vWall3_shift_mul_p hper (s3 + 1) (q + u % p) (by omega)]
      have hg_sub : ∀ a, a ≤ s3 → g (subMod u a p) = vWall3 s1 s2 s3 (M - a) := by
        intro a ha
        have hm := vWall3_period_mod hp hper (M - a) (by omega)
        have hrem : (M - a - q) % p = subMod u a p := by
          have hsub_q : M - a - q = u % p + ((s3 + 1) * p - a) := by
            have ha_mul : a ≤ (s3 + 1) * p := Nat.le_trans ha hs3_mul; omega
          rw [hsub_q]; unfold subMod
          have hle : a % p ≤ p := Nat.le_of_lt (Nat.mod_lt a hp)
          have hdm : (a / p) * p + a % p = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a p
          have heq : u % p + ((s3 + 1) * p - a) + (a / p + 1) * p = u % p + p - a % p + (s3 + 1) * p := by
            have ha_mul : a ≤ (s3 + 1) * p := Nat.le_trans ha hs3_mul
            have h3 : (a / p + 1) * p = a / p * p + p := by rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [← Nat.add_mul_mod_self_right (u % p + ((s3 + 1) * p - a)) (a / p + 1) p,
              heq, Nat.add_mul_mod_self_right]
          exact subMod_mod_left (a := u) (b := a) hp
        have hg_sub_eq : g (subMod u a p) = vWall3 s1 s2 s3 (q + (M - a - q) % p) := by
          rw [hrem]; dsimp only [g]; rw [Nat.mod_eq_of_lt (subMod_lt hp)]
        rw [hm, hg_sub_eq]
      rw [hgu, hg_sub s1 (by omega), hg_sub s2 (by omega), hg_sub s3 (Nat.le_refl _),
          vWall3_eq hs1 hs2 hs3 M]
      unfold wall3Opts mex3
      simp only [show s1 ≤ M by omega, show s2 ≤ M by omega, show s3 ≤ M by omega, ↓reduceIte]
      rfl
  have hferg_g : ∀ u, g (u + s1) = 1 ↔ g u = 0 := by
    intro u
    let N := q + u % p + (s1 + 1) * p
    have hgu : g u = vWall3 s1 s2 s3 N := by
      dsimp only [g]; rw [vWall3_shift_mul_p hper (s1 + 1) (q + u % p) (by omega)]
    have hgu1 : g (u + s1) = vWall3 s1 s2 s3 (N + s1) := by
      rw [vWall3_period_mod hp hper (N + s1) (by omega)]
      dsimp only [g]
      have heq : (N + s1 - q) % p = (u + s1) % p := by
        have hs : N + s1 - q = u % p + s1 + (s1 + 1) * p := by omega
        rw [hs, Nat.add_mul_mod_self_right, Nat.add_mod (u % p), Nat.mod_mod, ← Nat.add_mod]
      rw [heq]
    have hf := vWall3_eq_one_iff hs1 (by omega : s1 ≤ s2) (by omega : s1 ≤ s3) (N + s1)
    have hle : s1 ≤ N + s1 := by omega
    rw [hgu1, hgu]
    simp only [hle, Nat.add_sub_cancel, true_and] at hf
    exact hf
  have hiff_g := cycle_revMex_iff_condASym hcyc hferg_g
  have hrev_iff : RevMexFrom (vWall3 s1 s2 s3) q s1 s2 s3 ↔ ∀ u, g u = revMex3 g s1 s2 s3 u := by
    constructor
    · intro hrm u
      have hx := hrm (q + u % p) (by omega)
      have h0 : vWall3 s1 s2 s3 (q + u % p) = g u := rfl
      have hsh : ∀ c, vWall3 s1 s2 s3 (q + u % p + c) = g (u + c) := fun c => by
        rw [vWall3_period_mod hp hper (q + u % p + c) (by omega)]
        dsimp only [g]
        have hh : (q + u % p + c - q) % p = (u + c) % p := by
          have : q + u % p + c - q = u % p + c := by omega
          rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hh]
      unfold revMex3 at hx ⊢
      rw [h0, hsh s1, hsh s2, hsh s3] at hx
      exact hx
    · intro hrg x hx
      have hx_eq : vWall3 s1 s2 s3 x = g (x - q) := vWall3_period_mod hp hper x hx
      have hsh : ∀ c, vWall3 s1 s2 s3 (x + c) = g ((x - q) + c) := fun c => by
        rw [vWall3_period_mod hp hper (x + c) (by omega)]
        dsimp only [g]
        have hh : (x + c - q) % p = ((x - q) + c) % p := by
          have : x + c - q = (x - q) + c := by omega
          rw [this]
        rw [hh]
      unfold revMex3 at hrg ⊢
      rw [hx_eq, hsh s1, hsh s2, hsh s3]
      exact hrg (x - q)
  have hca_iff : SatisfiesCondASym (vWall3 s1 s2 s3) q p s1 s2 s3 ↔ SatisfiesCondASym g 0 p s1 s2 s3 := by
    constructor
    · intro ⟨_, hq⟩
      refine ⟨hp, fun w d hw hg0 hd4 hdeven hgd0 hmin => ?_⟩
      have hca := hq w d hw
        (by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt hw] using hg0)
        hd4 hdeven
        (by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w) (b := d * s1) hp)] using hgd0)
        (fun k hk1 hkd => by
          have hk := hmin k hk1 hkd
          simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w) (b := k * s1) hp)] using hk)
      rcases hca with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; exact ⟨by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w + s3) (b := s1) hp)] using ha,
                     by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w + s3) (b := 3 * s1) hp)] using hb⟩
      · right; exact ⟨by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w + s2) (b := s1) hp)] using ha,
                      by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w + s2) (b := 3 * s1) hp)] using hb⟩
    · intro ⟨_, h0⟩
      refine ⟨hp, fun w d hw hg0 hd4 hdeven hgd0 hmin => ?_⟩
      have hca := h0 w d hw
        (by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt hw] using hg0)
        hd4 hdeven
        (by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w) (b := d * s1) hp)] using hgd0)
        (fun k hk1 hkd => by
          have hk := hmin k hk1 hkd
          simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w) (b := k * s1) hp)] using hk)
      rcases hca with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; exact ⟨by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w + s3) (b := s1) hp)] using ha,
                     by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w + s3) (b := 3 * s1) hp)] using hb⟩
      · right; exact ⟨by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w + s2) (b := s1) hp)] using ha,
                      by simpa [g, Nat.zero_add, Nat.mod_eq_of_lt (subMod_lt (a := w + s2) (b := 3 * s1) hp)] using hb⟩
  exact hrev_iff.trans (hiff_g.trans hca_iff.symm)

end CondASufficiency

end PassSub
