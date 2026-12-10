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

end PassSub
