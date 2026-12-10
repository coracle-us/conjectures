/-
  PassSub.PassNim
  Complete resolution (proofs + disproofs) of Larsson-Manabe-Miyadera Conjecture 3
  (`arXiv:2605.14321`, Section 7) for Pass-Nim subtraction sets:
  1. Dilation / residue split theorem (`passNim_residue_split`): for ALL a >= 1,
     g1 (a*s1) (a*s2) (a*s3) x splits on `x % a = 0` into `g1 (x / a)` vs `h1 (x / a)`.
  2. Complete unconditional proofs for ALL a >= 1 of:
     - Family (b): {a, (2n+1)a, (2n+3)a} for all n >= 2 (`famB_conj3`),
     - Family (iii)/(c): {a, (2n+1)a, (2n+5)a} for all n >= 1, n != 2 (`famC_conj3`),
     - Family (a): {a, 2an, 2an+a} for all n >= 3 (`famA_conj3`).
  3. Complete infinite counterexample families for ALL a >= 1 refuting the
     conjectured equations at the omitted small-n cases:
     - Family (a) at n = 2 (`{a, 4a, 5a}`, x = 18*a, g1 = 4): violates Eq. (16), (17), and < 4,
     - Family (b) at n = 1 (`{a, 3a, 5a}`, x = 6*a, g1 = 1): violates Eq. (16),
     - Family (iii)/(c) at n = 2 (`{a, 5a, 9a}`, x = 10*a, g1 = 1): violates Eq. (16).
-/

import PassSub.GeneralReverseMex

namespace PassSub

open AdditiveSub

/-! ## 1. `mex4`, `g0`, `g1`, `h1`, and Equations (16)-(17) -/

def mex4 (xs : List Nat) : Nat :=
  if 0 ∉ xs then 0
  else if 1 ∉ xs then 1
  else if 2 ∉ xs then 2
  else if 3 ∉ xs then 3
  else 4

theorem mex4_lt_five (xs : List Nat) : mex4 xs < 5 := by
  unfold mex4
  by_cases h0 : 0 ∈ xs <;> by_cases h1 : 1 ∈ xs <;>
    by_cases h2 : 2 ∈ xs <;> by_cases h3 : 3 ∈ xs <;>
    simp [h0, h1, h2, h3]

theorem mex4_eq_of_mem {xs : List Nat} {v : Nat} (hv : v < 5)
    (hnot : v ∉ xs) (hmem : ∀ u, u < v → u ∈ xs) : mex4 xs = v := by
  unfold mex4
  match v with
  | 0 => simp [hnot]
  | 1 =>
    have h0 := hmem 0 (by omega)
    simp [h0, hnot]
  | 2 =>
    have h0 := hmem 0 (by omega)
    have h1 := hmem 1 (by omega)
    simp [h0, h1, hnot]
  | 3 =>
    have h0 := hmem 0 (by omega)
    have h1 := hmem 1 (by omega)
    have h2 := hmem 2 (by omega)
    simp [h0, h1, h2, hnot]
  | 4 =>
    have h0 := hmem 0 (by omega)
    have h1 := hmem 1 (by omega)
    have h2 := hmem 2 (by omega)
    have h3 := hmem 3 (by omega)
    simp [h0, h1, h2, h3]
  | _ + 5 => omega

def g0 (s1 s2 s3 x : Nat) : Nat := vWall3 s1 s2 s3 x

def g1 (s1 s2 s3 x : Nat) : Nat :=
  if _h : s1 = 0 ∨ s2 = 0 ∨ s3 = 0 ∨ x = 0 then 0
  else
    mex4
      ((((if _h1 : s1 ≤ x then [g1 s1 s2 s3 (x - s1)] else []) ++
         (if _h2 : s2 ≤ x then [g1 s1 s2 s3 (x - s2)] else [])) ++
         (if _h3 : s3 ≤ x then [g1 s1 s2 s3 (x - s3)] else [])) ++ [g0 s1 s2 s3 x])
termination_by x
decreasing_by
  all_goals omega

def h1 (s1 s2 s3 x : Nat) : Nat :=
  if _h : s1 = 0 ∨ s2 = 0 ∨ s3 = 0 then 0
  else if _hx : x = 0 then 1
  else
    mex4
      ((((if _h1 : s1 ≤ x then [h1 s1 s2 s3 (x - s1)] else []) ++
         (if _h2 : s2 ≤ x then [h1 s1 s2 s3 (x - s2)] else [])) ++
         (if _h3 : s3 ≤ x then [h1 s1 s2 s3 (x - s3)] else [])) ++ [g0 s1 s2 s3 x])
termination_by x
decreasing_by
  all_goals omega

theorem g1_zero (s1 s2 s3 : Nat) : g1 s1 s2 s3 0 = 0 := by
  rw [g1.eq_1]
  simp

theorem g1_pos {s1 s2 s3 x : Nat} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hx : 0 < x) :
    g1 s1 s2 s3 x = mex4 (wall3Opts s1 s2 s3 (g1 s1 s2 s3) x ++ [g0 s1 s2 s3 x]) := by
  rw [g1.eq_1]
  have hnot : ¬ (s1 = 0 ∨ s2 = 0 ∨ s3 = 0 ∨ x = 0) := by omega
  simp only [hnot, ↓reduceDIte]
  rfl

theorem h1_zero {s1 s2 s3 : Nat} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) :
    h1 s1 s2 s3 0 = 1 := by
  rw [h1.eq_1]
  have hnot : ¬ (s1 = 0 ∨ s2 = 0 ∨ s3 = 0) := by omega
  simp [hnot]

theorem h1_pos {s1 s2 s3 x : Nat} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hx : 0 < x) :
    h1 s1 s2 s3 x = mex4 (wall3Opts s1 s2 s3 (h1 s1 s2 s3) x ++ [g0 s1 s2 s3 x]) := by
  rw [h1.eq_1]
  have hnot : ¬ (s1 = 0 ∨ s2 = 0 ∨ s3 = 0) := by omega
  have hx0 : ¬ (x = 0) := by omega
  simp only [hnot, hx0, ↓reduceDIte]
  rfl

def fwdMex3 (g : Nat → Nat) (s1 s2 s3 x : Nat) : Nat :=
  mex4 [g (x - s1), g (x - s2), g (x - s3)]

def revMex4 (g : Nat → Nat) (s1 s2 s3 x : Nat) : Nat :=
  mex4 [g (x + s1), g (x + s2), g (x + s3)]

/-! ## 2. Dilation / Residue Split Theorem -/

private theorem mul_le_iff_le_div {a s x : Nat} (ha : 0 < a) : a * s ≤ x ↔ s ≤ x / a := by
  have hdm := Nat.div_add_mod x a
  have hm := Nat.mod_lt x ha
  constructor
  · intro h
    have hlt : a * s < a * (x / a + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  · intro h
    have hle := Nat.mul_le_mul_left a h
    omega

private theorem sub_mul_div {a s x : Nat} (ha : 0 < a) (hle : a * s ≤ x) :
    (x - a * s) / a = x / a - s := by
  have hs : s ≤ x / a := (mul_le_iff_le_div ha).1 hle
  have hdm := Nat.div_add_mod x a
  have hm := Nat.mod_lt x ha
  have hmul : a * s ≤ a * (x / a) := Nat.mul_le_mul_left a hs
  have heq : x - a * s = x % a + a * (x / a - s) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [heq, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hm, Nat.zero_add]

private theorem add_mul_div_eq {a s x : Nat} (ha : 0 < a) :
    (x + s * a) / a = x / a + s := by
  rw [Nat.mul_comm s a, Nat.add_mul_div_left _ _ ha]

private theorem add_mul_mod_eq (a s x : Nat) :
    (x + s * a) % a = x % a :=
  Nat.add_mul_mod_self_right x s a

private theorem sub_mul_mod {a s x : Nat} (hle : a * s ≤ x) :
    (x - a * s) % a = x % a := by
  have heq : x = (x - a * s) + s * a := by
    rw [Nat.mul_comm s a]
    omega
  calc
    (x - a * s) % a = ((x - a * s) + s * a) % a := (Nat.add_mul_mod_self_right _ _ _).symm
    _ = x % a := by rw [← heq]

theorem g0_dilation {a s1 s2 s3 : Nat} (ha : 0 < a) (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) :
    ∀ x : Nat, g0 (a * s1) (a * s2) (a * s3) x = g0 s1 s2 s3 (x / a) := by
  have has1 : 0 < a * s1 := Nat.mul_pos ha hs1
  have has2 : 0 < a * s2 := Nat.mul_pos ha hs2
  have has3 : 0 < a * s3 := Nat.mul_pos ha hs3
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    unfold g0 at ih ⊢
    rw [vWall3_eq has1 has2 has3, vWall3_eq hs1 hs2 hs3]
    unfold wall3Opts
    have h1 : (if a * s1 ≤ x then [vWall3 (a * s1) (a * s2) (a * s3) (x - a * s1)] else []) =
        (if s1 ≤ x / a then [vWall3 s1 s2 s3 (x / a - s1)] else []) := by
      by_cases hle : a * s1 ≤ x
      · have hd : s1 ≤ x / a := (mul_le_iff_le_div ha).1 hle
        have hsub := ih (x - a * s1) (by omega)
        rw [sub_mul_div ha hle] at hsub
        simp [hle, hd, hsub]
      · have hd : ¬ (s1 ≤ x / a) := fun h => hle ((mul_le_iff_le_div ha).2 h)
        simp [hle, hd]
    have h2 : (if a * s2 ≤ x then [vWall3 (a * s1) (a * s2) (a * s3) (x - a * s2)] else []) =
        (if s2 ≤ x / a then [vWall3 s1 s2 s3 (x / a - s2)] else []) := by
      by_cases hle : a * s2 ≤ x
      · have hd : s2 ≤ x / a := (mul_le_iff_le_div ha).1 hle
        have hsub := ih (x - a * s2) (by omega)
        rw [sub_mul_div ha hle] at hsub
        simp [hle, hd, hsub]
      · have hd : ¬ (s2 ≤ x / a) := fun h => hle ((mul_le_iff_le_div ha).2 h)
        simp [hle, hd]
    have h3 : (if a * s3 ≤ x then [vWall3 (a * s1) (a * s2) (a * s3) (x - a * s3)] else []) =
        (if s3 ≤ x / a then [vWall3 s1 s2 s3 (x / a - s3)] else []) := by
      by_cases hle : a * s3 ≤ x
      · have hd : s3 ≤ x / a := (mul_le_iff_le_div ha).1 hle
        have hsub := ih (x - a * s3) (by omega)
        rw [sub_mul_div ha hle] at hsub
        simp [hle, hd, hsub]
      · have hd : ¬ (s3 ≤ x / a) := fun h => hle ((mul_le_iff_le_div ha).2 h)
        simp [hle, hd]
    rw [h1, h2, h3]

theorem passNim_residue_split {a s1 s2 s3 : Nat}
    (ha : 0 < a) (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) :
    ∀ x : Nat,
      g1 (a * s1) (a * s2) (a * s3) x =
        if x % a = 0 then g1 s1 s2 s3 (x / a) else h1 s1 s2 s3 (x / a) := by
  have has1 : 0 < a * s1 := Nat.mul_pos ha hs1
  have has2 : 0 < a * s2 := Nat.mul_pos ha hs2
  have has3 : 0 < a * s3 := Nat.mul_pos ha hs3
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp [g1_zero]
    · have hx : 0 < x := by omega
      rw [g1_pos has1 has2 has3 hx, g0_dilation ha hs1 hs2 hs3 x]
      by_cases hdiv : x < a
      · have hq0 : x / a = 0 := Nat.div_eq_of_lt hdiv
        have hr : x % a ≠ 0 := by rw [Nat.mod_eq_of_lt hdiv]; omega
        have hn1 : ¬ (a * s1 ≤ x) := by
          have : a ≤ a * s1 := Nat.le_mul_of_pos_right a hs1; omega
        have hn2 : ¬ (a * s2 ≤ x) := by
          have : a ≤ a * s2 := Nat.le_mul_of_pos_right a hs2; omega
        have hn3 : ¬ (a * s3 ≤ x) := by
          have : a ≤ a * s3 := Nat.le_mul_of_pos_right a hs3; omega
        have hg0 : g0 s1 s2 s3 0 = 0 := by
          unfold g0
          rw [vWall3_eq hs1 hs2 hs3]
          unfold wall3Opts
          have h1n : ¬ (s1 ≤ 0) := by omega
          have h2n : ¬ (s2 ≤ 0) := by omega
          have h3n : ¬ (s3 ≤ 0) := by omega
          simp [h1n, h2n, h3n, mex_eq_zero_iff]
        rw [if_neg hr, hq0, h1_zero hs1 hs2 hs3]
        unfold wall3Opts
        simp only [hn1, hn2, hn3, ↓reduceIte, List.nil_append, List.append_nil, hg0]
        apply mex4_eq_of_mem (by omega)
        · simp
        · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp
      · have hxa : a ≤ x := by omega
        have hqpos : 0 < x / a := Nat.div_pos hxa ha
        by_cases hm : x % a = 0
        · rw [if_pos hm, g1_pos hs1 hs2 hs3 hqpos]
          congr 1
          congr 1
          unfold wall3Opts
          have h1e : (if a * s1 ≤ x then [g1 (a * s1) (a * s2) (a * s3) (x - a * s1)] else []) =
              (if s1 ≤ x / a then [g1 s1 s2 s3 (x / a - s1)] else []) := by
            by_cases hle : a * s1 ≤ x
            · have hd : s1 ≤ x / a := (mul_le_iff_le_div ha).1 hle
              have ih1 := ih (x - a * s1) (by omega)
              rw [sub_mul_mod hle, sub_mul_div ha hle, if_pos hm] at ih1
              simp [hle, hd, ih1]
            · have hd : ¬ (s1 ≤ x / a) := fun h => hle ((mul_le_iff_le_div ha).2 h)
              simp [hle, hd]
          have h2e : (if a * s2 ≤ x then [g1 (a * s1) (a * s2) (a * s3) (x - a * s2)] else []) =
              (if s2 ≤ x / a then [g1 s1 s2 s3 (x / a - s2)] else []) := by
            by_cases hle : a * s2 ≤ x
            · have hd : s2 ≤ x / a := (mul_le_iff_le_div ha).1 hle
              have ih2 := ih (x - a * s2) (by omega)
              rw [sub_mul_mod hle, sub_mul_div ha hle, if_pos hm] at ih2
              simp [hle, hd, ih2]
            · have hd : ¬ (s2 ≤ x / a) := fun h => hle ((mul_le_iff_le_div ha).2 h)
              simp [hle, hd]
          have h3e : (if a * s3 ≤ x then [g1 (a * s1) (a * s2) (a * s3) (x - a * s3)] else []) =
              (if s3 ≤ x / a then [g1 s1 s2 s3 (x / a - s3)] else []) := by
            by_cases hle : a * s3 ≤ x
            · have hd : s3 ≤ x / a := (mul_le_iff_le_div ha).1 hle
              have ih3 := ih (x - a * s3) (by omega)
              rw [sub_mul_mod hle, sub_mul_div ha hle, if_pos hm] at ih3
              simp [hle, hd, ih3]
            · have hd : ¬ (s3 ≤ x / a) := fun h => hle ((mul_le_iff_le_div ha).2 h)
              simp [hle, hd]
          rw [h1e, h2e, h3e]
        · rw [if_neg hm, h1_pos hs1 hs2 hs3 hqpos]
          congr 1
          congr 1
          unfold wall3Opts
          have h1e : (if a * s1 ≤ x then [g1 (a * s1) (a * s2) (a * s3) (x - a * s1)] else []) =
              (if s1 ≤ x / a then [h1 s1 s2 s3 (x / a - s1)] else []) := by
            by_cases hle : a * s1 ≤ x
            · have hd : s1 ≤ x / a := (mul_le_iff_le_div ha).1 hle
              have ih1 := ih (x - a * s1) (by omega)
              rw [sub_mul_mod hle, sub_mul_div ha hle, if_neg hm] at ih1
              simp [hle, hd, ih1]
            · have hd : ¬ (s1 ≤ x / a) := fun h => hle ((mul_le_iff_le_div ha).2 h)
              simp [hle, hd]
          have h2e : (if a * s2 ≤ x then [g1 (a * s1) (a * s2) (a * s3) (x - a * s2)] else []) =
              (if s2 ≤ x / a then [h1 s1 s2 s3 (x / a - s2)] else []) := by
            by_cases hle : a * s2 ≤ x
            · have hd : s2 ≤ x / a := (mul_le_iff_le_div ha).1 hle
              have ih2 := ih (x - a * s2) (by omega)
              rw [sub_mul_mod hle, sub_mul_div ha hle, if_neg hm] at ih2
              simp [hle, hd, ih2]
            · have hd : ¬ (s2 ≤ x / a) := fun h => hle ((mul_le_iff_le_div ha).2 h)
              simp [hle, hd]
          have h3e : (if a * s3 ≤ x then [g1 (a * s1) (a * s2) (a * s3) (x - a * s3)] else []) =
              (if s3 ≤ x / a then [h1 s1 s2 s3 (x / a - s3)] else []) := by
            by_cases hle : a * s3 ≤ x
            · have hd : s3 ≤ x / a := (mul_le_iff_le_div ha).1 hle
              have ih3 := ih (x - a * s3) (by omega)
              rw [sub_mul_mod hle, sub_mul_div ha hle, if_neg hm] at ih3
              simp [hle, hd, ih3]
            · have hd : ¬ (s3 ≤ x / a) := fun h => hle ((mul_le_iff_le_div ha).2 h)
              simp [hle, hd]
          rw [h1e, h2e, h3e]

/-! ## 3. Unified Odd-Moves Closed Forms: Families (b) and (iii)/(c) -/

theorem oddMoves_g0_closed {s2 s3 : Nat} (hs2 : 1 < s2) (hs3 : s2 < s3)
    (ho2 : s2 % 2 = 1) (ho3 : s3 % 2 = 1) :
    ∀ k : Nat, g0 1 s2 s3 k = k % 2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold g0 at ih ⊢
    rw [vWall3_eq (by omega) (by omega) (by omega)]
    by_cases hk0 : k = 0
    · subst hk0
      unfold wall3Opts
      have hn1 : ¬ (1 ≤ 0) := by omega
      have hn2 : ¬ (s2 ≤ 0) := by omega
      have hn3 : ¬ (s3 ≤ 0) := by omega
      simp [hn1, hn2, hn3, mex_eq_zero_iff]
    · have hk1 : 1 ≤ k := by omega
      have ih1 : vWall3 1 s2 s3 (k - 1) = (k - 1) % 2 := ih (k - 1) (by omega)
      by_cases hpar : k % 2 = 0
      · have hm1 : (k - 1) % 2 = 1 := by omega
        have hm2 : s2 ≤ k → vWall3 1 s2 s3 (k - s2) = 1 := fun h => by
          rw [ih (k - s2) (by omega)]; omega
        have hm3 : s3 ≤ k → vWall3 1 s2 s3 (k - s3) = 1 := fun h => by
          rw [ih (k - s3) (by omega)]; omega
        rw [hpar, mex_eq_zero_iff, mem_wall3Opts_iff]
        rintro (⟨_, h⟩ | ⟨hle, h⟩ | ⟨hle, h⟩)
        · rw [ih1, hm1] at h; omega
        · rw [hm2 hle] at h; omega
        · rw [hm3 hle] at h; omega
      · have hpar1 : k % 2 = 1 := by omega
        have hm1 : (k - 1) % 2 = 0 := by omega
        rw [hpar1, mex_eq_one_iff]
        refine ⟨mem_wall3Opts_iff.2 (Or.inl ⟨hk1, by rw [ih1, hm1]⟩), ?_⟩
        rw [mem_wall3Opts_iff]
        rintro (⟨_, h⟩ | ⟨hle, h⟩ | ⟨hle, h⟩)
        · rw [ih1, hm1] at h; omega
        · have := ih (k - s2) (by omega); omega
        · have := ih (k - s3) (by omega); omega

theorem oddMoves_h1_closed {s2 s3 : Nat} (hs2 : 1 < s2) (hs3 : s2 < s3)
    (ho2 : s2 % 2 = 1) (ho3 : s3 % 2 = 1) :
    ∀ k : Nat, h1 1 s2 s3 k = (k + 1) % 2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [h1_zero (by omega : 0 < 1) (by omega : 0 < s2) (by omega : 0 < s3)]
    · have hk : 0 < k := by omega
      rw [h1_pos (by omega) (by omega) (by omega) hk]
      rw [oddMoves_g0_closed hs2 hs3 ho2 ho3 k]
      unfold wall3Opts
      have ih1 : h1 1 s2 s3 (k - 1) = k % 2 := by
        rw [ih (k - 1) (by omega)]
        omega
      have ih2 : ∀ _ : s2 ≤ k, h1 1 s2 s3 (k - s2) = k % 2 := fun _ => by
        rw [ih (k - s2) (by omega)]
        omega
      have ih3 : ∀ _ : s3 ≤ k, h1 1 s2 s3 (k - s3) = k % 2 := fun _ => by
        rw [ih (k - s3) (by omega)]
        omega
      have hk1 : 1 ≤ k := by omega
      have hlist : ((((if 1 ≤ k then [h1 1 s2 s3 (k - 1)] else []) ++
          (if s2 ≤ k then [h1 1 s2 s3 (k - s2)] else [])) ++
          (if s3 ≤ k then [h1 1 s2 s3 (k - s3)] else [])) ++ [k % 2]) =
          ([k % 2] ++ (if s2 ≤ k then [k % 2] else [])) ++
          (if s3 ≤ k then [k % 2] else []) ++ [k % 2] := by
        simp only [hk1, ↓reduceIte, ih1]
        by_cases h2 : s2 ≤ k <;> by_cases h3 : s3 ≤ k <;> simp [h2, h3, ih2, ih3]
      rw [hlist]
      by_cases hpar : k % 2 = 0
      · have ho : (k + 1) % 2 = 1 := by omega
        rw [ho]
        apply mex4_eq_of_mem (by omega)
        · by_cases h2 : s2 ≤ k <;> by_cases h3 : s3 ≤ k <;> simp [h2, h3, hpar]
        · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]
          by_cases h2 : s2 ≤ k <;> by_cases h3 : s3 ≤ k <;> simp [h2, h3, hpar]
      · have hpar1 : k % 2 = 1 := by omega
        have he : (k + 1) % 2 = 0 := by omega
        rw [he]
        apply mex4_eq_of_mem (by omega)
        · by_cases h2 : s2 ≤ k <;> by_cases h3 : s3 ≤ k <;> simp [h2, h3, hpar1]
        · intro u hu; omega

def oddG1Closed (s2 s3 k : Nat) : Nat :=
  if k = 0 then 0
  else if k = 1 ∨ k = s2 ∨ k = s3 then 2
  else (k + 1) % 2

theorem oddMoves_g1_closed {s2 s3 : Nat} (hs2 : 1 < s2) (hs3 : s2 < s3)
    (ho2 : s2 % 2 = 1) (ho3 : s3 % 2 = 1) :
    ∀ k : Nat, g1 1 s2 s3 k = oddG1Closed s2 s3 k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [g1_zero, oddG1Closed]
    · have hk : 0 < k := by omega
      rw [g1_pos (by omega) (by omega) (by omega) hk]
      rw [oddMoves_g0_closed hs2 hs3 ho2 ho3 k]
      unfold wall3Opts
      have ih1 : g1 1 s2 s3 (k - 1) = oddG1Closed s2 s3 (k - 1) := ih (k - 1) (by omega)
      have hk1 : 1 ≤ k := by omega
      by_cases hsp : k = 1 ∨ k = s2 ∨ k = s3
      · have hres : oddG1Closed s2 s3 k = 2 := by
          unfold oddG1Closed; simp [hk0, hsp]
        rw [hres]
        rcases hsp with h1 | h2 | h3
        · subst h1
          have hn2 : ¬ (s2 ≤ 1) := by omega
          have hn3 : ¬ (s3 ≤ 1) := by omega
          simp [ih1, oddG1Closed, hn2, hn3]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp
        · rw [h2]
          have hs21 : 1 ≤ s2 := by omega
          have hn3 : ¬ (s3 ≤ s2) := by omega
          have h1' : oddG1Closed s2 s3 (s2 - 1) = 1 := by
            unfold oddG1Closed
            have ha : s2 - 1 ≠ 0 := by omega
            have hb : ¬ (s2 - 1 = 1 ∨ s2 - 1 = s2 ∨ s2 - 1 = s3) := by omega
            simp only [↓reduceIte, ha, hb]; omega
          have ih1s := ih (s2 - 1) (by omega)
          have ih0s := ih (s2 - s2) (by omega)
          rw [Nat.sub_self] at ih0s
          simp only [hs21, ↓reduceIte, Nat.le_refl, Nat.sub_self, hn3, ih1s, h1', ih0s,
            show oddG1Closed s2 s3 0 = 0 from rfl, ho2]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp
        · rw [h3]
          have hs31 : 1 ≤ s3 := by omega
          have hs2le : s2 ≤ s3 := by omega
          have h1' : oddG1Closed s2 s3 (s3 - 1) = 1 := by
            unfold oddG1Closed
            have ha : s3 - 1 ≠ 0 := by omega
            have hb : ¬ (s3 - 1 = 1 ∨ s3 - 1 = s2 ∨ s3 - 1 = s3) := by omega
            simp only [↓reduceIte, ha, hb]; omega
          have h2' : oddG1Closed s2 s3 (s3 - s2) = 1 := by
            unfold oddG1Closed
            have ha : s3 - s2 ≠ 0 := by omega
            have hb : ¬ (s3 - s2 = 1 ∨ s3 - s2 = s2 ∨ s3 - s2 = s3) := by omega
            simp only [↓reduceIte, ha, hb]; omega
          have ih1s := ih (s3 - 1) (by omega)
          have ih2s := ih (s3 - s2) (by omega)
          have ih0s := ih (s3 - s3) (by omega)
          rw [Nat.sub_self] at ih0s
          simp only [hs31, hs2le, Nat.le_refl, Nat.sub_self, ↓reduceIte, ih1s, h1', ih2s, h2',
            ih0s, show oddG1Closed s2 s3 0 = 0 from rfl, ho3]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp
      · have hres : oddG1Closed s2 s3 k = (k + 1) % 2 := by
          unfold oddG1Closed; simp [hk0, hsp]
        rw [hres]
        have heven_y : ∀ y, y < k → y ≠ 0 → y % 2 = 0 → oddG1Closed s2 s3 y = 1 := by
          intro y _ hy0 hyp
          unfold oddG1Closed
          have hns : ¬ (y = 1 ∨ y = s2 ∨ y = s3) := by omega
          simp [hy0, hns]; omega
        have hodd_y : ∀ y, y < k → y % 2 = 1 → oddG1Closed s2 s3 y ≠ 1 := by
          intro y _ hyp
          unfold oddG1Closed
          by_cases h0 : y = 0
          · omega
          · by_cases hs : y = 1 ∨ y = s2 ∨ y = s3
            · simp [h0, hs]
            · simp [h0, hs]; omega
        by_cases hpar : k % 2 = 0
        · have ho : (k + 1) % 2 = 1 := by omega
          rw [ho]
          apply mex4_eq_of_mem (by omega)
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rintro (((h | h) | h) | h)
            · simp only [hk1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
              rw [ih1] at h; exact hodd_y (k - 1) (by omega) (by omega) h.symm
            · by_cases h2 : s2 ≤ k
              · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
                rw [ih (k - s2) (by omega)] at h
                exact hodd_y (k - s2) (by omega) (by omega) h.symm
              · simp [h2] at h
            · by_cases h3 : s3 ≤ k
              · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
                rw [ih (k - s3) (by omega)] at h
                exact hodd_y (k - s3) (by omega) (by omega) h.symm
              · simp [h3] at h
            · omega
          · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp [hpar]
        · have hpar1 : k % 2 = 1 := by omega
          have he : (k + 1) % 2 = 0 := by omega
          rw [he]
          apply mex4_eq_of_mem (by omega)
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rintro (((h | h) | h) | h)
            · simp only [hk1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
              rw [ih1] at h
              have := heven_y (k - 1) (by omega) (by omega) (by omega)
              omega
            · by_cases h2 : s2 ≤ k
              · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
                rw [ih (k - s2) (by omega)] at h
                have := heven_y (k - s2) (by omega) (by omega) (by omega)
                omega
              · simp [h2] at h
            · by_cases h3 : s3 ≤ k
              · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
                rw [ih (k - s3) (by omega)] at h
                have := heven_y (k - s3) (by omega) (by omega) (by omega)
                omega
              · simp [h3] at h
            · omega
          · intro u hu; omega

private theorem oddG1Closed_gt {s2 s3 k : Nat} (hs2 : 1 < s2) (hs23 : s2 < s3) (hs3 : s3 < k) :
    oddG1Closed s2 s3 k = (k + 1) % 2 := by
  unfold oddG1Closed
  have h1 : k ≠ 0 := by omega
  have h2 : ¬ (k = 1 ∨ k = s2 ∨ k = s3) := by omega
  simp [h1, h2]

private theorem oddG1Closed_lt4 {s2 s3 k : Nat} : oddG1Closed s2 s3 k < 4 := by
  unfold oddG1Closed
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h1 : k = 1 ∨ k = s2 ∨ k = s3
    · simp [h0, h1]
    · simp [h0, h1]; omega

private theorem oddG1Closed_eq_val {s2 s3 k : Nat} (hk0 : k ≠ 0) (hsp : ¬ (k = 1 ∨ k = s2 ∨ k = s3)) :
    oddG1Closed s2 s3 k = (k + 1) % 2 := by
  unfold oddG1Closed; simp [hk0, hsp]

private theorem oddMoves_h1_conj3 {s2 s3 k : Nat} (hs2 : 1 < s2) (hs3 : s2 < s3)
    (ho2 : s2 % 2 = 1) (ho3 : s3 % 2 = 1) (hk : s3 ≤ k) :
    h1 1 s2 s3 k < 4 ∧
    h1 1 s2 s3 k = mex4 [h1 1 s2 s3 (k - 1), h1 1 s2 s3 (k - s2), h1 1 s2 s3 (k - s3)] ∧
    h1 1 s2 s3 k = mex4 [h1 1 s2 s3 (k + 1), h1 1 s2 s3 (k + s2), h1 1 s2 s3 (k + s3)] ∧
    h1 1 s2 s3 (k + 2) = h1 1 s2 s3 k := by
  have h1c := oddMoves_h1_closed hs2 hs3 ho2 ho3
  rw [h1c k, h1c (k - 1), h1c (k - s2), h1c (k - s3),
      h1c (k + 1), h1c (k + s2), h1c (k + s3), h1c (k + 2)]
  have he1 : (k - 1 + 1) % 2 = k % 2 := by omega
  have he2 : (k - s2 + 1) % 2 = k % 2 := by omega
  have he3 : (k - s3 + 1) % 2 = k % 2 := by omega
  have hp1 : (k + 1 + 1) % 2 = k % 2 := by omega
  have hp2 : (k + s2 + 1) % 2 = k % 2 := by omega
  have hp3 : (k + s3 + 1) % 2 = k % 2 := by omega
  rw [he1, he2, he3, hp1, hp2, hp3]
  refine ⟨by omega, ?_, ?_, by omega⟩
  · by_cases hpar : k % 2 = 0
    · rw [show (k + 1) % 2 = 1 by omega]; symm
      apply mex4_eq_of_mem (by omega)
      · simp [hpar]
      · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp [hpar]
    · rw [show (k + 1) % 2 = 0 by omega]; symm
      apply mex4_eq_of_mem (by omega)
      · simp [show k % 2 = 1 by omega]
      · intro u hu; omega
  · by_cases hpar : k % 2 = 0
    · rw [show (k + 1) % 2 = 1 by omega]; symm
      apply mex4_eq_of_mem (by omega)
      · simp [hpar]
      · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp [hpar]
    · rw [show (k + 1) % 2 = 0 by omega]; symm
      apply mex4_eq_of_mem (by omega)
      · simp [show k % 2 = 1 by omega]
      · intro u hu; omega

theorem oddMoves_conj3 {a s2 s3 : Nat} (ha : 0 < a) (hs2 : 1 < s2) (hs3 : s2 < s3)
    (ho2 : s2 % 2 = 1) (ho3 : s3 % 2 = 1) (hne : s3 + 1 - s2 ≠ s2) :
    (∀ x, g1 a (s2 * a) (s3 * a) x < 4) ∧
    (∀ x, a * s3 + 1 ≤ x →
      g1 a (s2 * a) (s3 * a) x = fwdMex3 (g1 a (s2 * a) (s3 * a)) a (s2 * a) (s3 * a) x ∧
      g1 a (s2 * a) (s3 * a) x = revMex4 (g1 a (s2 * a) (s3 * a)) a (s2 * a) (s3 * a) x ∧
      g1 a (s2 * a) (s3 * a) (x + 2 * a) = g1 a (s2 * a) (s3 * a) x) := by
  have hsplit : ∀ x, g1 a (s2 * a) (s3 * a) x =
      if x % a = 0 then g1 1 s2 s3 (x / a) else h1 1 s2 s3 (x / a) := by
    intro x
    have h := passNim_residue_split ha (by omega : 0 < 1) (by omega : 0 < s2) (by omega : 0 < s3) x
    rw [Nat.mul_one, Nat.mul_comm a s2, Nat.mul_comm a s3] at h
    exact h
  constructor
  · intro x
    rw [hsplit x]
    by_cases hm : x % a = 0
    · rw [if_pos hm, oddMoves_g1_closed hs2 hs3 ho2 ho3]
      exact oddG1Closed_lt4
    · rw [if_neg hm, oddMoves_h1_closed hs2 hs3 ho2 ho3]
      omega
  · intro x hx
    rw [hsplit x]
    by_cases hm : x % a = 0
    · have hkge : s3 + 1 ≤ x / a := by
        have hdm := Nat.div_add_mod x a
        have hmul_lt : a * s3 < a * (x / a) := by omega
        exact Nat.lt_of_mul_lt_mul_left hmul_lt
      have h1_le : a ≤ x := by
        have := Nat.mul_le_mul_left a (by omega : 1 ≤ s3); rw [Nat.mul_one] at this; omega
      have h2_le : s2 * a ≤ x := by
        rw [Nat.mul_comm s2 a]
        have := Nat.mul_le_mul_left a (by omega : s2 ≤ s3); omega
      have h3_le : s3 * a ≤ x := by rw [Nat.mul_comm s3 a]; omega
      have hm1m : (x - a) % a = 0 := by
        have h := sub_mul_mod (a := a) (s := 1) (x := x) (by omega)
        rw [Nat.mul_one] at h; rw [h, hm]
      have hm2m : (x - s2 * a) % a = 0 := by
        rw [Nat.mul_comm s2 a]
        rw [sub_mul_mod (a := a) (s := s2) (x := x) (by rw [← Nat.mul_comm s2 a]; exact h2_le), hm]
      have hm3m : (x - s3 * a) % a = 0 := by
        rw [Nat.mul_comm s3 a]
        rw [sub_mul_mod (a := a) (s := s3) (x := x) (by rw [← Nat.mul_comm s3 a]; exact h3_le), hm]
      have hm1p : (x + a) % a = 0 := by
        have h := add_mul_mod_eq a 1 x; rw [Nat.one_mul] at h; rw [h, hm]
      have hm2p : (x + s2 * a) % a = 0 := by rw [add_mul_mod_eq, hm]
      have hm3p : (x + s3 * a) % a = 0 := by rw [add_mul_mod_eq, hm]
      have hm22p : (x + 2 * a) % a = 0 := by rw [add_mul_mod_eq, hm]
      have hd1m : (x - a) / a = x / a - 1 := by
        have h := sub_mul_div ha (s := 1) (x := x) (by omega); rwa [Nat.mul_one] at h
      have hd2m : (x - s2 * a) / a = x / a - s2 := by
        rw [Nat.mul_comm s2 a]
        exact sub_mul_div ha (s := s2) (x := x) (by rw [← Nat.mul_comm s2 a]; exact h2_le)
      have hd3m : (x - s3 * a) / a = x / a - s3 := by
        rw [Nat.mul_comm s3 a]
        exact sub_mul_div ha (s := s3) (x := x) (by rw [← Nat.mul_comm s3 a]; exact h3_le)
      have hd1p : (x + a) / a = x / a + 1 := by
        have h := add_mul_div_eq (a := a) (s := 1) (x := x) ha; rwa [Nat.one_mul] at h
      have hd2p : (x + s2 * a) / a = x / a + s2 := add_mul_div_eq ha
      have hd3p : (x + s3 * a) / a = x / a + s3 := add_mul_div_eq ha
      have hd22p : (x + 2 * a) / a = x / a + 2 := add_mul_div_eq ha
      let k := x / a
      have hkge' : s3 + 1 ≤ k := hkge
      have hkgt : oddG1Closed s2 s3 k = (k + 1) % 2 := oddG1Closed_gt hs2 hs3 (by omega)
      rw [if_pos hm, oddMoves_g1_closed hs2 hs3 ho2 ho3]
      change oddG1Closed s2 s3 k = _ ∧ oddG1Closed s2 s3 k = _ ∧ _
      refine ⟨?_, ?_, ?_⟩
      · unfold fwdMex3
        rw [hsplit (x - a), hsplit (x - s2 * a), hsplit (x - s3 * a),
            if_pos hm1m, if_pos hm2m, if_pos hm3m, hd1m, hd2m, hd3m,
            oddMoves_g1_closed hs2 hs3 ho2 ho3, oddMoves_g1_closed hs2 hs3 ho2 ho3,
            oddMoves_g1_closed hs2 hs3 ho2 ho3, hkgt]
        change (k + 1) % 2 =
          mex4 [oddG1Closed s2 s3 (k - 1), oddG1Closed s2 s3 (k - s2), oddG1Closed s2 s3 (k - s3)]
        by_cases hpar : k % 2 = 0
        · have ho : (k + 1) % 2 = 1 := by omega
          rw [ho]; symm
          apply mex4_eq_of_mem (by omega)
          · have hodd_ne1 : ∀ y, y % 2 = 1 → oddG1Closed s2 s3 y ≠ 1 := by
              intro y hyp
              unfold oddG1Closed
              by_cases h0 : y = 0
              · omega
              · by_cases hs : y = 1 ∨ y = s2 ∨ y = s3
                · simp [h0, hs]
                · simp [h0, hs]; omega
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h | h)
            · exact hodd_ne1 (k - 1) (by omega) h.symm
            · exact hodd_ne1 (k - s2) (by omega) h.symm
            · exact hodd_ne1 (k - s3) (by omega) h.symm
          · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_cases hk_eq : k = s3 + 1
            · right; left
              rw [oddG1Closed_eq_val (by omega) (by omega)]
              omega
            · left
              rw [oddG1Closed_eq_val (by omega) (by omega)]
              omega
        · have hpar1 : k % 2 = 1 := by omega
          have he : (k + 1) % 2 = 0 := by omega
          rw [he]; symm
          apply mex4_eq_of_mem (by omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h | h)
            · rw [oddG1Closed_eq_val (by omega) (by omega)] at h; omega
            · rw [oddG1Closed_eq_val (by omega) (by omega)] at h; omega
            · rw [oddG1Closed_eq_val (by omega) (by omega)] at h; omega
          · intro u hu; omega
      · unfold revMex4
        rw [hsplit (x + a), hsplit (x + s2 * a), hsplit (x + s3 * a),
            if_pos hm1p, if_pos hm2p, if_pos hm3p, hd1p, hd2p, hd3p,
            oddMoves_g1_closed hs2 hs3 ho2 ho3, oddMoves_g1_closed hs2 hs3 ho2 ho3,
            oddMoves_g1_closed hs2 hs3 ho2 ho3,
            oddG1Closed_gt hs2 hs3 (by omega : s3 < k + 1),
            oddG1Closed_gt hs2 hs3 (by omega : s3 < k + s2),
            oddG1Closed_gt hs2 hs3 (by omega : s3 < k + s3), hkgt]
        have h1m : (k + 1 + 1) % 2 = k % 2 := by omega
        have h2m : (k + s2 + 1) % 2 = k % 2 := by omega
        have h3m : (k + s3 + 1) % 2 = k % 2 := by omega
        rw [h1m, h2m, h3m]
        by_cases hpar : k % 2 = 0
        · rw [show (k + 1) % 2 = 1 by omega]; symm
          apply mex4_eq_of_mem (by omega)
          · simp [hpar]
          · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp [hpar]
        · rw [show (k + 1) % 2 = 0 by omega]; symm
          apply mex4_eq_of_mem (by omega)
          · simp [show k % 2 = 1 by omega]
          · intro u hu; omega
      · rw [hsplit (x + 2 * a), if_pos hm22p, hd22p,
            oddMoves_g1_closed hs2 hs3 ho2 ho3,
            oddG1Closed_gt hs2 hs3 (by omega : s3 < k + 2), hkgt]
        omega
    · have hkge : s3 ≤ x / a := by
        have hdm := Nat.div_add_mod x a
        have hm_lt := Nat.mod_lt x ha
        have : a * s3 < a * (x / a + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have hlt := Nat.lt_of_mul_lt_mul_left this
        omega
      have h1_le : a ≤ x := by
        have := Nat.mul_le_mul_left a (by omega : 1 ≤ s3); rw [Nat.mul_one] at this; omega
      have h2_le : s2 * a ≤ x := by
        rw [Nat.mul_comm s2 a]
        have := Nat.mul_le_mul_left a (by omega : s2 ≤ s3); omega
      have h3_le : s3 * a ≤ x := by rw [Nat.mul_comm s3 a]; omega
      have hm1m : (x - a) % a ≠ 0 := by
        have h := sub_mul_mod (a := a) (s := 1) (x := x) (by omega)
        rw [Nat.mul_one] at h; rw [h]; exact hm
      have hm2m : (x - s2 * a) % a ≠ 0 := by
        rw [Nat.mul_comm s2 a, sub_mul_mod (a := a) (s := s2) (x := x)
          (by rw [← Nat.mul_comm s2 a]; exact h2_le)]; exact hm
      have hm3m : (x - s3 * a) % a ≠ 0 := by
        rw [Nat.mul_comm s3 a, sub_mul_mod (a := a) (s := s3) (x := x)
          (by rw [← Nat.mul_comm s3 a]; exact h3_le)]; exact hm
      have hm1p : (x + a) % a ≠ 0 := by
        have h := add_mul_mod_eq a 1 x; rw [Nat.one_mul] at h; rw [h]; exact hm
      have hm2p : (x + s2 * a) % a ≠ 0 := by rw [add_mul_mod_eq]; exact hm
      have hm3p : (x + s3 * a) % a ≠ 0 := by rw [add_mul_mod_eq]; exact hm
      have hm22p : (x + 2 * a) % a ≠ 0 := by rw [add_mul_mod_eq]; exact hm
      have hd1m : (x - a) / a = x / a - 1 := by
        have h := sub_mul_div ha (s := 1) (x := x) (by omega); rwa [Nat.mul_one] at h
      have hd2m : (x - s2 * a) / a = x / a - s2 := by
        rw [Nat.mul_comm s2 a]
        exact sub_mul_div ha (s := s2) (x := x) (by rw [← Nat.mul_comm s2 a]; exact h2_le)
      have hd3m : (x - s3 * a) / a = x / a - s3 := by
        rw [Nat.mul_comm s3 a]
        exact sub_mul_div ha (s := s3) (x := x) (by rw [← Nat.mul_comm s3 a]; exact h3_le)
      have hd1p : (x + a) / a = x / a + 1 := by
        have h := add_mul_div_eq (a := a) (s := 1) (x := x) ha; rwa [Nat.one_mul] at h
      have hd2p : (x + s2 * a) / a = x / a + s2 := add_mul_div_eq ha
      have hd3p : (x + s3 * a) / a = x / a + s3 := add_mul_div_eq ha
      have hd22p : (x + 2 * a) / a = x / a + 2 := add_mul_div_eq ha
      rw [if_neg hm]
      have hh := oddMoves_h1_conj3 hs2 hs3 ho2 ho3 hkge
      refine ⟨?_, ?_, ?_⟩
      · unfold fwdMex3
        rw [hsplit (x - a), hsplit (x - s2 * a), hsplit (x - s3 * a),
            if_neg hm1m, if_neg hm2m, if_neg hm3m, hd1m, hd2m, hd3m]
        exact hh.2.1
      · unfold revMex4
        rw [hsplit (x + a), hsplit (x + s2 * a), hsplit (x + s3 * a),
            if_neg hm1p, if_neg hm2p, if_neg hm3p, hd1p, hd2p, hd3p]
        exact hh.2.2.1
      · rw [hsplit (x + 2 * a), if_neg hm22p, hd22p]
        exact hh.2.2.2

/-! ### Family (b) and Family (iii)/(c) Conjecture 3 Theorems + Disproofs -/

theorem famB_g0_closed (n k : Nat) : g0 1 (2 * n + 1) (2 * n + 3) k = k % 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.mul_zero, Nat.zero_add]
    induction k using Nat.strongRecOn with
    | ind k ih =>
      unfold g0 at ih ⊢
      rw [vWall3_eq (by omega) (by omega) (by omega)]
      by_cases hk0 : k = 0
      · subst hk0
        unfold wall3Opts
        have hn1 : ¬ (1 ≤ 0) := by omega
        have hn3 : ¬ (3 ≤ 0) := by omega
        simp [hn1, hn3, mex_eq_zero_iff]
      · by_cases hpar : k % 2 = 0
        · rw [hpar, mex_eq_zero_iff, mem_wall3Opts_iff]
          rintro (⟨_, h⟩ | ⟨hle, h⟩ | ⟨hle, h⟩)
          · have := ih (k - 1) (by omega); omega
          · have := ih (k - 1) (by omega); omega
          · have := ih (k - 3) (by omega); omega
        · rw [show k % 2 = 1 by omega, mex_eq_one_iff]
          refine ⟨mem_wall3Opts_iff.2 (Or.inl ⟨by omega, by rw [ih (k - 1) (by omega)]; omega⟩), ?_⟩
          rw [mem_wall3Opts_iff]
          rintro (⟨_, h⟩ | ⟨hle, h⟩ | ⟨hle, h⟩)
          · have := ih (k - 1) (by omega); omega
          · have := ih (k - 1) (by omega); omega
          · have := ih (k - 3) (by omega); omega
  · exact oddMoves_g0_closed (by omega) (by omega) (by omega) (by omega) k

theorem famB_h1_closed {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    h1 1 (2 * n + 1) (2 * n + 3) k = (k + 1) % 2 :=
  oddMoves_h1_closed (by omega) (by omega) (by omega) (by omega) k

theorem famB_g1_closed {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    g1 1 (2 * n + 1) (2 * n + 3) k =
      if k = 0 then 0
      else if k = 1 ∨ k = 2 * n + 1 ∨ k = 2 * n + 3 then 2
      else (k + 1) % 2 :=
  oddMoves_g1_closed (by omega) (by omega) (by omega) (by omega) k

theorem famB_conj3 {a n : Nat} (ha : 0 < a) (hn : 2 ≤ n) :
    (∀ x, g1 a ((2 * n + 1) * a) ((2 * n + 3) * a) x < 4) ∧
    (∀ x, a * (2 * n + 3) + 1 ≤ x →
      g1 a ((2 * n + 1) * a) ((2 * n + 3) * a) x =
        fwdMex3 (g1 a ((2 * n + 1) * a) ((2 * n + 3) * a)) a ((2 * n + 1) * a) ((2 * n + 3) * a) x ∧
      g1 a ((2 * n + 1) * a) ((2 * n + 3) * a) x =
        revMex4 (g1 a ((2 * n + 1) * a) ((2 * n + 3) * a)) a ((2 * n + 1) * a) ((2 * n + 3) * a) x ∧
      g1 a ((2 * n + 1) * a) ((2 * n + 3) * a) (x + 2 * a) =
        g1 a ((2 * n + 1) * a) ((2 * n + 3) * a) x) :=
  oddMoves_conj3 ha (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Infinite counterexample family to Conjecture 3(b) at omitted case `n = 1` (`{a, 3a, 5a}`). -/
theorem famB_n1_counterexample {a : Nat} (ha : 0 < a) :
    a * 5 + 1 ≤ 6 * a ∧
    g1 a (3 * a) (5 * a) (6 * a) = 1 ∧
    fwdMex3 (g1 a (3 * a) (5 * a)) a (3 * a) (5 * a) (6 * a) = 0 ∧
    g1 a (3 * a) (5 * a) (6 * a) ≠ fwdMex3 (g1 a (3 * a) (5 * a)) a (3 * a) (5 * a) (6 * a) := by
  have hsplit : ∀ x, g1 a (3 * a) (5 * a) x =
      if x % a = 0 then g1 1 3 5 (x / a) else h1 1 3 5 (x / a) := by
    intro x
    have h := passNim_residue_split ha (by omega : 0 < 1) (by omega : 0 < 3) (by omega : 0 < 5) x
    rw [Nat.mul_one, Nat.mul_comm a 3, Nat.mul_comm a 5] at h
    exact h
  have h1s : g1 a (3 * a) (5 * a) (6 * a) = 1 := by
    rw [hsplit (6 * a), if_pos (Nat.mul_mod_left 6 a), Nat.mul_div_left 6 ha,
        famB_g1_closed (n := 1) (by omega) 6]
    decide
  have h5 : g1 a (3 * a) (5 * a) (6 * a - a) = 2 := by
    rw [show 6 * a - a = 5 * a by omega, hsplit (5 * a),
        if_pos (Nat.mul_mod_left 5 a), Nat.mul_div_left 5 ha,
        famB_g1_closed (n := 1) (by omega) 5]
    decide
  have h3 : g1 a (3 * a) (5 * a) (6 * a - 3 * a) = 2 := by
    rw [show 6 * a - 3 * a = 3 * a by omega, hsplit (3 * a),
        if_pos (Nat.mul_mod_left 3 a), Nat.mul_div_left 3 ha,
        famB_g1_closed (n := 1) (by omega) 3]
    decide
  have h1' : g1 a (3 * a) (5 * a) (6 * a - 5 * a) = 2 := by
    rw [show 6 * a - 5 * a = 1 * a by omega, hsplit (1 * a),
        if_pos (Nat.mul_mod_left 1 a), Nat.mul_div_left 1 ha,
        famB_g1_closed (n := 1) (by omega) 1]
    decide
  have hfwd : fwdMex3 (g1 a (3 * a) (5 * a)) a (3 * a) (5 * a) (6 * a) = 0 := by
    unfold fwdMex3
    rw [h5, h3, h1']
    decide
  refine ⟨by omega, h1s, hfwd, by rw [h1s, hfwd]; decide⟩

theorem famC_g0_closed {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    g0 1 (2 * n + 1) (2 * n + 5) k = k % 2 :=
  oddMoves_g0_closed (by omega) (by omega) (by omega) (by omega) k

theorem famC_h1_closed {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    h1 1 (2 * n + 1) (2 * n + 5) k = (k + 1) % 2 :=
  oddMoves_h1_closed (by omega) (by omega) (by omega) (by omega) k

theorem famC_g1_closed {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    g1 1 (2 * n + 1) (2 * n + 5) k =
      if k = 0 then 0
      else if k = 1 ∨ k = 2 * n + 1 ∨ k = 2 * n + 5 then 2
      else (k + 1) % 2 :=
  oddMoves_g1_closed (by omega) (by omega) (by omega) (by omega) k

theorem famC_conj3 {a n : Nat} (ha : 0 < a) (hn : 1 ≤ n) (hne : n ≠ 2) :
    (∀ x, g1 a ((2 * n + 1) * a) ((2 * n + 5) * a) x < 4) ∧
    (∀ x, a * (2 * n + 5) + 1 ≤ x →
      g1 a ((2 * n + 1) * a) ((2 * n + 5) * a) x =
        fwdMex3 (g1 a ((2 * n + 1) * a) ((2 * n + 5) * a)) a ((2 * n + 1) * a) ((2 * n + 5) * a) x ∧
      g1 a ((2 * n + 1) * a) ((2 * n + 5) * a) x =
        revMex4 (g1 a ((2 * n + 1) * a) ((2 * n + 5) * a)) a ((2 * n + 1) * a) ((2 * n + 5) * a) x ∧
      g1 a ((2 * n + 1) * a) ((2 * n + 5) * a) (x + 2 * a) =
        g1 a ((2 * n + 1) * a) ((2 * n + 5) * a) x) :=
  oddMoves_conj3 ha (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Infinite counterexample family to Conjecture 3(iii)/(c) at omitted case `n = 2` (`{a, 5a, 9a}`). -/
theorem famC_n2_counterexample {a : Nat} (ha : 0 < a) :
    a * 9 + 1 ≤ 10 * a ∧
    g1 a (5 * a) (9 * a) (10 * a) = 1 ∧
    fwdMex3 (g1 a (5 * a) (9 * a)) a (5 * a) (9 * a) (10 * a) = 0 ∧
    g1 a (5 * a) (9 * a) (10 * a) ≠ fwdMex3 (g1 a (5 * a) (9 * a)) a (5 * a) (9 * a) (10 * a) := by
  have hsplit : ∀ x, g1 a (5 * a) (9 * a) x =
      if x % a = 0 then g1 1 5 9 (x / a) else h1 1 5 9 (x / a) := by
    intro x
    have h := passNim_residue_split ha (by omega : 0 < 1) (by omega : 0 < 5) (by omega : 0 < 9) x
    rw [Nat.mul_one, Nat.mul_comm a 5, Nat.mul_comm a 9] at h
    exact h
  have h10 : g1 a (5 * a) (9 * a) (10 * a) = 1 := by
    rw [hsplit (10 * a), if_pos (Nat.mul_mod_left 10 a), Nat.mul_div_left 10 ha,
        famC_g1_closed (n := 2) (by omega) 10]
    decide
  have h9 : g1 a (5 * a) (9 * a) (10 * a - a) = 2 := by
    rw [show 10 * a - a = 9 * a by omega, hsplit (9 * a),
        if_pos (Nat.mul_mod_left 9 a), Nat.mul_div_left 9 ha,
        famC_g1_closed (n := 2) (by omega) 9]
    decide
  have h5 : g1 a (5 * a) (9 * a) (10 * a - 5 * a) = 2 := by
    rw [show 10 * a - 5 * a = 5 * a by omega, hsplit (5 * a),
        if_pos (Nat.mul_mod_left 5 a), Nat.mul_div_left 5 ha,
        famC_g1_closed (n := 2) (by omega) 5]
    decide
  have h1' : g1 a (5 * a) (9 * a) (10 * a - 9 * a) = 2 := by
    rw [show 10 * a - 9 * a = 1 * a by omega, hsplit (1 * a),
        if_pos (Nat.mul_mod_left 1 a), Nat.mul_div_left 1 ha,
        famC_g1_closed (n := 2) (by omega) 1]
    decide
  have hfwd : fwdMex3 (g1 a (5 * a) (9 * a)) a (5 * a) (9 * a) (10 * a) = 0 := by
    unfold fwdMex3
    rw [h9, h5, h1']
    decide
  refine ⟨by omega, h10, hfwd, by rw [h10, hfwd]; decide⟩

/-! ## 4. Family (a) `{a, 2an, 2an+a}`: Closed Forms, Conjecture 3 (`n >= 3`), and Disproof (`n = 2`) -/

private theorem even_of_dvd_even {k n : Nat} (hk : k % (2 * n) = 0) : k % 2 = 0 := by
  have hdm := Nat.div_add_mod k (2 * n)
  rw [hk, Nat.add_zero, Nat.mul_assoc] at hdm
  omega

private theorem ge_add1_of_mod_ne {k m : Nat} (_hm : 0 < m) (hle : m ≤ k) (hne : k % m ≠ 0) :
    m + 1 ≤ k := by
  by_cases heq : k = m
  · rw [heq, Nat.mod_self] at hne; contradiction
  · omega

private theorem famA_hqge1 {k m : Nat} (hodd : (k / m) % 2 = 1) : 1 ≤ k / m := by
  cases h : k / m with
  | zero => simp [h] at hodd
  | succ _ => omega

private theorem div_sub_one_eq {k m : Nat} (hm : 0 < m) (hk : 0 < k) :
    (k - 1) / m = if k % m = 0 then k / m - 1 else k / m := by
  have hdm := Nat.div_add_mod k m
  have hmod := Nat.mod_lt k hm
  by_cases hz : k % m = 0
  · rw [if_pos hz]
    have hq : 1 ≤ k / m := by
      cases h0 : k / m with
      | zero => rw [h0, Nat.mul_zero, hz, Nat.add_zero] at hdm; omega
      | succ _ => omega
    have hmul : m * (k / m - 1) = m * (k / m) - m := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have heq' : k - 1 = (m - 1) + (m * (k / m) - m) := by
      have hmle : m ≤ m * (k / m) := by
        have h1 := Nat.mul_le_mul_left m hq
        rwa [Nat.mul_one] at h1
      rw [hz, Nat.add_zero] at hdm
      omega
    have heq : k - 1 = (m - 1) + m * (k / m - 1) := by rw [hmul]; exact heq'
    rw [heq, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega : m - 1 < m), Nat.zero_add]
  · rw [if_neg hz]
    have heq : k - 1 = (k % m - 1) + m * (k / m) := by omega
    rw [heq, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega : k % m - 1 < m), Nat.zero_add]

private theorem div_sub_m_eq {k m : Nat} (hm : 0 < m) (hle : m ≤ k) :
    (k - m) / m = k / m - 1 := by
  have h1 := sub_mul_div hm (s := 1) (x := k) (by omega)
  rwa [Nat.mul_one] at h1

private theorem div_sub_mp1_eq {k m : Nat} (hm : 1 < m) (hle : m + 1 ≤ k) :
    (k - (m + 1)) / m = if k % m = 0 then k / m - 2 else k / m - 1 := by
  have hm0 : 0 < m := by omega
  have h1 := div_sub_m_eq hm0 (by omega : m ≤ k)
  have heq : k - (m + 1) = (k - m) - 1 := by omega
  rw [heq, div_sub_one_eq hm0 (by omega : 0 < k - m), h1]
  have hmod : (k - m) % m = k % m := by
    have := sub_mul_mod (a := m) (s := 1) (x := k) (by omega)
    rwa [Nat.mul_one] at this
  rw [hmod]
  by_cases hz : k % m = 0
  · simp [hz]; omega
  · simp [hz]

private theorem div_add_one_eq {k m : Nat} (hm : 1 < m) :
    (k + 1) / m = if (k + 1) % m = 0 then k / m + 1 else k / m := by
  have hm0 : 0 < m := by omega
  have hdm := Nat.div_add_mod k m
  have hmod := Nat.mod_lt k hm0
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt hm
  have hmod1 : (k + 1) % m = (k % m + 1) % m := by rw [Nat.add_mod, h1m]
  by_cases hlt : k % m + 1 < m
  · have hnz : (k + 1) % m ≠ 0 := by rw [hmod1, Nat.mod_eq_of_lt hlt]; omega
    rw [if_neg hnz]
    have heq : k + 1 = (k % m + 1) + m * (k / m) := by omega
    rw [heq, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · have hkm : k % m = m - 1 := by omega
    have hz : (k + 1) % m = 0 := by rw [hmod1, show k % m + 1 = m by omega, Nat.mod_self]
    rw [if_pos hz]
    have heq : k + 1 = m * (k / m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [heq, Nat.mul_div_cancel_left _ hm0]

private theorem div_add_m_eq {k m : Nat} (hm : 0 < m) : (k + m) / m = k / m + 1 := by
  have h1 := add_mul_div_eq (a := m) (s := 1) (x := k) hm
  rwa [Nat.one_mul] at h1

private theorem div_add_mp1_eq {k m : Nat} (hm : 1 < m) :
    (k + (m + 1)) / m = if (k + 1) % m = 0 then k / m + 2 else k / m + 1 := by
  have hm0 : 0 < m := by omega
  have heq : k + (m + 1) = (k + 1) + m := by omega
  rw [heq, div_add_m_eq hm0, div_add_one_eq hm]
  by_cases hz : (k + 1) % m = 0 <;> simp [hz]

theorem famA_g0_closed {n : Nat} (hn : 1 ≤ n) :
    ∀ k : Nat, g0 1 (2 * n) (2 * n + 1) k = k % 2 + 2 * ((k / (2 * n)) % 2) := by
  have hm : 1 < 2 * n := by omega
  have hm0 : 0 < 2 * n := by omega
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold g0 at ih ⊢
    rw [vWall3_eq (by omega) hm0 (by omega)]
    by_cases hk0 : k = 0
    · subst hk0
      unfold wall3Opts
      have hn1 : ¬ (1 ≤ 0) := by omega
      have hn2 : ¬ (2 * n ≤ 0) := by omega
      have hn3 : ¬ (2 * n + 1 ≤ 0) := by omega
      simp [hn1, hn2, hn3, mex_eq_zero_iff]
    · have hk1 : 1 ≤ k := by omega
      have ih1 : vWall3 1 (2 * n) (2 * n + 1) (k - 1) = (k - 1) % 2 + 2 * (((k - 1) / (2 * n)) % 2) :=
        ih (k - 1) (by omega)
      have hdiv1 := div_sub_one_eq hm0 hk1
      by_cases hq2 : (k / (2 * n)) % 2 = 0
      · by_cases hp2 : k % 2 = 0
        · rw [show k % 2 + 2 * ((k / (2 * n)) % 2) = 0 by omega, mex_eq_zero_iff, mem_wall3Opts_iff]
          rintro (⟨_, h⟩ | ⟨hle, h⟩ | ⟨hle, h⟩)
          · rw [ih1, hdiv1] at h
            by_cases hkm0 : k % (2 * n) = 0
            · simp [hkm0] at h; omega
            · simp [hkm0] at h; omega
          · have h2 := ih (k - 2 * n) (by omega)
            rw [div_sub_m_eq hm0 hle] at h2
            have hqpos : 1 ≤ k / (2 * n) := (mul_le_iff_le_div hm0).1 (by rw [Nat.mul_one]; exact hle)
            omega
          · have h3 := ih (k - (2 * n + 1)) (by omega)
            rw [div_sub_mp1_eq hm hle] at h3
            have hqpos : 1 ≤ k / (2 * n) := (mul_le_iff_le_div hm0).1 (by omega)
            by_cases hkm0 : k % (2 * n) = 0
            · simp [hkm0] at h3; omega
            · simp [hkm0] at h3; omega
        · rw [show k % 2 + 2 * ((k / (2 * n)) % 2) = 1 by omega, mex_eq_one_iff]
          have hkmod : k % (2 * n) ≠ 0 := fun h => by
            have := even_of_dvd_even h; omega
          refine ⟨mem_wall3Opts_iff.2 (Or.inl ⟨hk1, ?_⟩), ?_⟩
          · rw [ih1, hdiv1, if_neg hkmod]; omega
          · rw [mem_wall3Opts_iff]
            rintro (⟨_, h⟩ | ⟨hle, h⟩ | ⟨hle, h⟩)
            · rw [ih1, hdiv1, if_neg hkmod] at h; omega
            · have h2 := ih (k - 2 * n) (by omega)
              rw [div_sub_m_eq hm0 hle] at h2
              have hqpos : 1 ≤ k / (2 * n) := (mul_le_iff_le_div hm0).1 (by rw [Nat.mul_one]; exact hle)
              omega
            · have h3 := ih (k - (2 * n + 1)) (by omega)
              rw [div_sub_mp1_eq hm hle, if_neg hkmod] at h3
              have hqpos : 1 ≤ k / (2 * n) := (mul_le_iff_le_div hm0).1 (by omega)
              omega
      · have hqodd : (k / (2 * n)) % 2 = 1 := by omega
        have hqge1 : 1 ≤ k / (2 * n) := famA_hqge1 hqodd
        have hkm : 2 * n ≤ k := by
          have h := (mul_le_iff_le_div hm0).2 hqge1
          rwa [Nat.mul_one] at h
        by_cases hp2 : k % 2 = 0
        · rw [show k % 2 + 2 * ((k / (2 * n)) % 2) = 2 by omega, mex_eq_two_iff]
          have h2 : vWall3 1 (2 * n) (2 * n + 1) (k - 2 * n) = 0 := by
            rw [ih (k - 2 * n) (by omega), div_sub_m_eq hm0 hkm]; omega
          by_cases hkmod : k % (2 * n) = 0
          · have h1 : vWall3 1 (2 * n) (2 * n + 1) (k - 1) = 1 := by
              rw [ih1, hdiv1, if_pos hkmod]; omega
            refine ⟨mem_wall3Opts_iff.2 (Or.inr (Or.inl ⟨hkm, h2⟩)),
                    mem_wall3Opts_iff.2 (Or.inl ⟨hk1, h1⟩), ?_⟩
            rw [mem_wall3Opts_iff]
            rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨hle, h⟩)
            · rw [h1] at h; omega
            · rw [h2] at h; omega
            · have h3 := ih (k - (2 * n + 1)) (by omega)
              rw [div_sub_mp1_eq hm hle, if_pos hkmod] at h3
              have hqpos : 2 ≤ k / (2 * n) := by
                have hdm := Nat.div_add_mod k (2 * n)
                by_cases hq1 : k / (2 * n) = 1
                · rw [hq1, Nat.mul_one, hkmod, Nat.add_zero] at hdm; omega
                · omega
              omega
          · have hkmp1 : 2 * n + 1 ≤ k := ge_add1_of_mod_ne hm0 hkm hkmod
            have h3 : vWall3 1 (2 * n) (2 * n + 1) (k - (2 * n + 1)) = 1 := by
              rw [ih (k - (2 * n + 1)) (by omega), div_sub_mp1_eq hm hkmp1, if_neg hkmod]; omega
            have h1 : vWall3 1 (2 * n) (2 * n + 1) (k - 1) = 3 := by
              rw [ih1, hdiv1, if_neg hkmod]; omega
            refine ⟨mem_wall3Opts_iff.2 (Or.inr (Or.inl ⟨hkm, h2⟩)),
                    mem_wall3Opts_iff.2 (Or.inr (Or.inr ⟨hkmp1, h3⟩)), ?_⟩
            rw [mem_wall3Opts_iff]
            rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
            · rw [h1] at h; omega
            · rw [h2] at h; omega
            · rw [h3] at h; omega
        · have hodd : k % 2 = 1 := by omega
          have hkmod : k % (2 * n) ≠ 0 := fun h => by
            have := even_of_dvd_even h; omega
          have hkmp1 : 2 * n + 1 ≤ k := ge_add1_of_mod_ne hm0 hkm hkmod
          have h1 : vWall3 1 (2 * n) (2 * n + 1) (k - 1) = 2 := by
            rw [ih1, hdiv1, if_neg hkmod]; omega
          have h2 : vWall3 1 (2 * n) (2 * n + 1) (k - 2 * n) = 1 := by
            rw [ih (k - 2 * n) (by omega), div_sub_m_eq hm0 hkm]; omega
          have h3 : vWall3 1 (2 * n) (2 * n + 1) (k - (2 * n + 1)) = 0 := by
            rw [ih (k - (2 * n + 1)) (by omega), div_sub_mp1_eq hm hkmp1, if_neg hkmod]; omega
          rw [show k % 2 + 2 * ((k / (2 * n)) % 2) = 3 by omega,
              mex_eq_three_of_len_le_three (wall3Opts_length_le_three ..)]
          refine ⟨mem_wall3Opts_iff.2 (Or.inr (Or.inr ⟨hkmp1, h3⟩)),
                  mem_wall3Opts_iff.2 (Or.inr (Or.inl ⟨hkm, h2⟩)),
                  mem_wall3Opts_iff.2 (Or.inl ⟨hk1, h1⟩), ?_⟩
          rw [mem_wall3Opts_iff]
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
          · rw [h1] at h; omega
          · rw [h2] at h; omega
          · rw [h3] at h; omega

theorem famA_h1_closed {n : Nat} (hn : 1 ≤ n) :
    ∀ k : Nat, h1 1 (2 * n) (2 * n + 1) k = (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) := by
  have hm : 1 < 2 * n := by omega
  have hm0 : 0 < 2 * n := by omega
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [h1_zero (by omega : 0 < 1) hm0 (by omega : 0 < 2 * n + 1)]
    · have hk1 : 1 ≤ k := by omega
      rw [h1_pos (by omega) hm0 (by omega) hk1, famA_g0_closed hn k]
      unfold wall3Opts
      have ih1 := ih (k - 1) (by omega)
      have hdiv1 := div_sub_one_eq hm0 hk1
      by_cases hq2 : (k / (2 * n)) % 2 = 0
      · by_cases hp2 : k % 2 = 0
        · rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 1 by omega]
          apply mex4_eq_of_mem (by omega)
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rintro (((h | h) | h) | h)
            · simp only [hk1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
              rw [ih1, hdiv1] at h
              by_cases hkm0 : k % (2 * n) = 0
              · simp [hkm0] at h; omega
              · simp [hkm0] at h; omega
            · by_cases hle : 2 * n ≤ k
              · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
                have h2 := ih (k - 2 * n) (by omega)
                rw [div_sub_m_eq hm0 hle] at h2
                have hqpos : 1 ≤ k / (2 * n) := (mul_le_iff_le_div hm0).1 (by rw [Nat.mul_one]; exact hle)
                omega
              · simp [hle] at h
            · by_cases hle : 2 * n + 1 ≤ k
              · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
                have h3 := ih (k - (2 * n + 1)) (by omega)
                rw [div_sub_mp1_eq hm hle] at h3
                have hqpos : 1 ≤ k / (2 * n) := (mul_le_iff_le_div hm0).1 (by omega)
                by_cases hkm0 : k % (2 * n) = 0
                · simp [hkm0] at h3; omega
                · simp [hkm0] at h3; omega
              · simp [hle] at h
            · omega
          · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            right; omega
        · have hkmod : k % (2 * n) ≠ 0 := fun h => by
            have := even_of_dvd_even h; omega
          rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 0 by omega]
          apply mex4_eq_of_mem (by omega)
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rintro (((h | h) | h) | h)
            · simp only [hk1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
              rw [ih1, hdiv1, if_neg hkmod] at h; omega
            · by_cases hle : 2 * n ≤ k
              · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
                have h2 := ih (k - 2 * n) (by omega)
                rw [div_sub_m_eq hm0 hle] at h2
                have hqpos : 1 ≤ k / (2 * n) := (mul_le_iff_le_div hm0).1 (by rw [Nat.mul_one]; exact hle)
                omega
              · simp [hle] at h
            · by_cases hle : 2 * n + 1 ≤ k
              · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
                have h3 := ih (k - (2 * n + 1)) (by omega)
                rw [div_sub_mp1_eq hm hle, if_neg hkmod] at h3
                have hqpos : 1 ≤ k / (2 * n) := (mul_le_iff_le_div hm0).1 (by omega)
                omega
              · simp [hle] at h
            · omega
          · intro u hu; omega
      · have hqodd : (k / (2 * n)) % 2 = 1 := by omega
        have hqge1 : 1 ≤ k / (2 * n) := famA_hqge1 hqodd
        have hkm : 2 * n ≤ k := by
          have h := (mul_le_iff_le_div hm0).2 hqge1
          rwa [Nat.mul_one] at h
        by_cases hp2 : k % 2 = 0
        · rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 3 by omega]
          have h2 : h1 1 (2 * n) (2 * n + 1) (k - 2 * n) = 1 := by
            rw [ih (k - 2 * n) (by omega), div_sub_m_eq hm0 hkm]; omega
          by_cases hkmod : k % (2 * n) = 0
          · have h1v : h1 1 (2 * n) (2 * n + 1) (k - 1) = 0 := by
              rw [ih1, hdiv1, if_pos hkmod]; omega
            apply mex4_eq_of_mem (by omega)
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              rintro (((h | h) | h) | h)
              · simp [hk1] at h; rw [h1v] at h; omega
              · simp [hkm] at h; rw [h2] at h; omega
              · by_cases hle : 2 * n + 1 ≤ k
                · simp [hle] at h
                  have h3 := ih (k - (2 * n + 1)) (by omega)
                  rw [div_sub_mp1_eq hm hle, if_pos hkmod] at h3
                  have hqpos : 2 ≤ k / (2 * n) := by
                    have hdm := Nat.div_add_mod k (2 * n)
                    by_cases hq1 : k / (2 * n) = 1
                    · rw [hq1, Nat.mul_one, hkmod, Nat.add_zero] at hdm; omega
                    · omega
                  omega
                · simp [hle] at h
              · omega
            · intro u hu
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
              · left; left; left; simp [hk1, h1v]
              · left; left; right; simp [hkm, h2]
              · right; simp [hp2, hqodd]
          · have hkmp1 : 2 * n + 1 ≤ k := ge_add1_of_mod_ne hm0 hkm hkmod
            have h1v : h1 1 (2 * n) (2 * n + 1) (k - 1) = 2 := by
              rw [ih1, hdiv1, if_neg hkmod]; omega
            have h3v : h1 1 (2 * n) (2 * n + 1) (k - (2 * n + 1)) = 0 := by
              rw [ih (k - (2 * n + 1)) (by omega), div_sub_mp1_eq hm hkmp1, if_neg hkmod]; omega
            apply mex4_eq_of_mem (by omega)
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              rintro (((h | h) | h) | h)
              · simp [hk1] at h; rw [h1v] at h; omega
              · simp [hkm] at h; rw [h2] at h; omega
              · simp [hkmp1] at h; rw [h3v] at h; omega
              · omega
            · intro u hu
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
              · left; right; simp [hkmp1, h3v]
              · left; left; right; simp [hkm, h2]
              · left; left; left; simp [hk1, h1v]
        · have hkmod : k % (2 * n) ≠ 0 := fun h => by
            have := even_of_dvd_even h; omega
          have hkmp1 : 2 * n + 1 ≤ k := by
            have hdm := Nat.div_add_mod k (2 * n); omega
          have h1v : h1 1 (2 * n) (2 * n + 1) (k - 1) = 3 := by
            rw [ih1, hdiv1, if_neg hkmod]; omega
          have h2v : h1 1 (2 * n) (2 * n + 1) (k - 2 * n) = 0 := by
            rw [ih (k - 2 * n) (by omega), div_sub_m_eq hm0 hkm]; omega
          have h3v : h1 1 (2 * n) (2 * n + 1) (k - (2 * n + 1)) = 1 := by
            rw [ih (k - (2 * n + 1)) (by omega), div_sub_mp1_eq hm hkmp1, if_neg hkmod]; omega
          rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 2 by omega]
          apply mex4_eq_of_mem (by omega)
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rintro (((h | h) | h) | h)
            · simp [hk1] at h; rw [h1v] at h; omega
            · simp [hkm] at h; rw [h2v] at h; omega
            · simp [hkmp1] at h; rw [h3v] at h; omega
            · omega
          · intro u hu
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
            · left; left; right; simp [hkm, h2v]
            · left; right; simp [hkmp1, h3v]

private theorem famA_h1_conj3 {n k : Nat} (hn : 1 ≤ n) (hk : 2 * n + 1 ≤ k) :
    h1 1 (2 * n) (2 * n + 1) k < 4 ∧
    h1 1 (2 * n) (2 * n + 1) k = fwdMex3 (h1 1 (2 * n) (2 * n + 1)) 1 (2 * n) (2 * n + 1) k ∧
    h1 1 (2 * n) (2 * n + 1) k = revMex4 (h1 1 (2 * n) (2 * n + 1)) 1 (2 * n) (2 * n + 1) k ∧
    h1 1 (2 * n) (2 * n + 1) (k + 4 * n) = h1 1 (2 * n) (2 * n + 1) k := by
  have hm : 1 < 2 * n := by omega
  have hm0 : 0 < 2 * n := by omega
  have hqpos : 1 ≤ k / (2 * n) := (mul_le_iff_le_div hm0).1 (by omega)
  rw [famA_h1_closed hn k]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold fwdMex3
    rw [famA_h1_closed hn (k - 1), famA_h1_closed hn (k - 2 * n), famA_h1_closed hn (k - (2 * n + 1)),
        div_sub_one_eq hm0 (by omega), div_sub_m_eq hm0 (by omega), div_sub_mp1_eq hm hk]
    symm
    by_cases hq2 : (k / (2 * n)) % 2 = 0
    · by_cases hp2 : k % 2 = 0
      · rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 1 by omega]
        apply mex4_eq_of_mem (by omega)
        · by_cases hkm0 : k % (2 * n) = 0 <;> simp [hkm0] <;> omega
        · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hkm0 : k % (2 * n) = 0
          · have hq2ge : 2 ≤ k / (2 * n) := by
              have hdm := Nat.div_add_mod k (2 * n)
              by_cases hq0 : k / (2 * n) = 0
              · rw [hq0, Nat.mul_zero, hkm0] at hdm; omega
              · omega
            right; right; simp [hkm0]; omega
          · left; simp [hkm0]; omega
      · have hkmod : k % (2 * n) ≠ 0 := fun h => by have := even_of_dvd_even h; omega
        rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 0 by omega]
        apply mex4_eq_of_mem (by omega)
        · simp [hkmod]; omega
        · intro u hu; omega
    · have hqodd : (k / (2 * n)) % 2 = 1 := by omega
      by_cases hp2 : k % 2 = 0
      · rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 3 by omega]
        apply mex4_eq_of_mem (by omega)
        · by_cases hkm0 : k % (2 * n) = 0 <;> simp [hkm0] <;> omega
        · intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hkm0 : k % (2 * n) = 0
          · rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
            · left; simp [hkm0]; omega
            · right; left; omega
            · have hq2ge : 2 ≤ k / (2 * n) := by
                have hdm := Nat.div_add_mod k (2 * n)
                by_cases hq1 : k / (2 * n) = 1
                · rw [hq1, Nat.mul_one, hkm0] at hdm; omega
                · omega
              right; right; simp [hkm0]; omega
          · rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
            · right; right; simp [hkm0]; omega
            · right; left; omega
            · left; simp [hkm0]; omega
      · have hkmod : k % (2 * n) ≠ 0 := fun h => by have := even_of_dvd_even h; omega
        rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 2 by omega]
        apply mex4_eq_of_mem (by omega)
        · simp [hkmod]; omega
        · intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
          · right; left; omega
          · right; right; simp [hkmod]; omega
  · unfold revMex4
    rw [famA_h1_closed hn (k + 1), famA_h1_closed hn (k + 2 * n), famA_h1_closed hn (k + (2 * n + 1)),
        div_add_one_eq hm, div_add_m_eq hm0, div_add_mp1_eq hm]
    symm
    by_cases hq2 : (k / (2 * n)) % 2 = 0
    · by_cases hp2 : k % 2 = 0
      · have hkp1 : (k + 1) % (2 * n) ≠ 0 := fun h => by
          have := even_of_dvd_even h; omega
        rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 1 by omega]
        apply mex4_eq_of_mem (by omega)
        · simp [hkp1]; omega
        · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          left; simp [hkp1]; omega
      · rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 0 by omega]
        apply mex4_eq_of_mem (by omega)
        · by_cases hkp1 : (k + 1) % (2 * n) = 0 <;> simp [hkp1] <;> omega
        · intro u hu; omega
    · have hqodd : (k / (2 * n)) % 2 = 1 := by omega
      by_cases hp2 : k % 2 = 0
      · have hkp1 : (k + 1) % (2 * n) ≠ 0 := fun h => by
          have := even_of_dvd_even h; omega
        rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 3 by omega]
        apply mex4_eq_of_mem (by omega)
        · simp [hkp1]; omega
        · intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
          · right; right; simp [hkp1]; omega
          · right; left; omega
          · left; simp [hkp1]; omega
      · rw [show (k + 1) % 2 + 2 * ((k / (2 * n)) % 2) = 2 by omega]
        apply mex4_eq_of_mem (by omega)
        · by_cases hkp1 : (k + 1) % (2 * n) = 0 <;> simp [hkp1] <;> omega
        · intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hkp1 : (k + 1) % (2 * n) = 0
          · rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
            · right; left; omega
            · left; simp [hkp1]; omega
          · rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
            · right; left; omega
            · right; right; simp [hkp1]; omega
  · have h4n : k + 4 * n = k + 2 * (2 * n) := by omega
    rw [h4n, famA_h1_closed hn (k + 2 * (2 * n))]
    have hdm2 : (k + 2 * (2 * n)) / (2 * n) = k / (2 * n) + 2 := by
      exact add_mul_div_eq (s := 2) (x := k) hm0
    rw [hdm2]
    omega

private theorem famA_g0_of_bounds {n k q : Nat} (hn : 1 ≤ n)
    (hlo : q * (2 * n) ≤ k) (hhi : k < (q + 1) * (2 * n)) :
    g0 1 (2 * n) (2 * n + 1) k = k % 2 + 2 * (q % 2) := by
  rw [famA_g0_closed hn k]
  have hdiv : k / (2 * n) = q := by
    have hm : 0 < 2 * n := by omega
    have hdm := Nat.div_add_mod k (2 * n)
    have hlt := Nat.mod_lt k hm
    by_cases h : k / (2 * n) = q
    · exact h
    · have hc1 : k / (2 * n) < q ∨ q < k / (2 * n) := by omega
      rcases hc1 with hlt' | hgt'
      · have hle : (2 * n) * (k / (2 * n)) + 2 * n ≤ (2 * n) * q := by
          have hle1 : k / (2 * n) + 1 ≤ q := by omega
          have := Nat.mul_le_mul_left (2 * n) hle1
          rw [Nat.mul_add, Nat.mul_one] at this; exact this
        rw [Nat.mul_comm q (2 * n)] at hlo
        omega
      · have hle : (2 * n) * (q + 1) ≤ (2 * n) * (k / (2 * n)) :=
          Nat.mul_le_mul_left (2 * n) (by omega)
        rw [Nat.mul_comm (q + 1) (2 * n)] at hhi
        omega
  rw [hdiv]

def famAPer (n r : Nat) : Nat :=
  if r < 2 * n - 4 then 2 + r % 2
  else if r = 2 * n - 4 then 0
  else if r = 2 * n - 3 then 1
  else if r = 2 * n - 2 then 2
  else if r < 4 * n - 4 then r % 2
  else if r = 4 * n - 4 then 2
  else if r = 4 * n - 3 then 3
  else if r = 4 * n - 2 then 0
  else 3

def famAG1Closed (n k : Nat) : Nat :=
  if k = 0 then 0
  else if k = 1 then 2
  else if k < 2 * n + 1 then (k + 1) % 2
  else if k = 2 * n + 1 then 4
  else if k = 2 * n + 2 then 0
  else if k < 4 * n + 1 then 2 + (k + 1) % 2
  else if k = 4 * n + 1 then 0
  else if k = 4 * n + 2 then 1
  else if k = 4 * n + 3 then 3
  else if k < 6 * n + 1 then (k + 1) % 2
  else if k = 6 * n + 1 then 2
  else if k = 6 * n + 2 then 3
  else if k = 6 * n + 3 then 0
  else if k = 6 * n + 4 then 4
  else famAPer n ((k - (6 * n + 5)) % (4 * n))

private theorem famAG1Closed_per {n k : Nat} (hk : 6 * n + 5 ≤ k) :
    famAG1Closed n k = famAPer n ((k - (6 * n + 5)) % (4 * n)) := by
  unfold famAG1Closed
  have h1 : k ≠ 0 := by omega
  have h2 : k ≠ 1 := by omega
  have h3 : ¬ (k < 2 * n + 1) := by omega
  have h4 : k ≠ 2 * n + 1 := by omega
  have h5 : k ≠ 2 * n + 2 := by omega
  have h6 : ¬ (k < 4 * n + 1) := by omega
  have h7 : k ≠ 4 * n + 1 := by omega
  have h8 : k ≠ 4 * n + 2 := by omega
  have h9 : k ≠ 4 * n + 3 := by omega
  have h10 : ¬ (k < 6 * n + 1) := by omega
  have h11 : k ≠ 6 * n + 1 := by omega
  have h12 : k ≠ 6 * n + 2 := by omega
  have h13 : k ≠ 6 * n + 3 := by omega
  have h14 : k ≠ 6 * n + 4 := by omega
  simp only [↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem famA_step_blk1 {n k : Nat} (hn : 3 ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ 2 * n + 2)
    (ih : ∀ y, y < k → g1 1 (2 * n) (2 * n + 1) y = famAG1Closed n y) :
    g1 1 (2 * n) (2 * n + 1) k = famAG1Closed n k := by
  rw [g1_pos (by omega) (by omega) (by omega) hk]
  unfold wall3Opts
  have ih0 : famAG1Closed n 0 = 0 := rfl
  have ih1_spec : famAG1Closed n 1 = 2 := by unfold famAG1Closed; simp
  by_cases h1 : k = 1
  · subst h1
    have hn2 : ¬ (2 * n ≤ 1) := by omega
    have hn3 : ¬ (2 * n + 1 ≤ 1) := by omega
    have hg01 : g0 1 (2 * n) (2 * n + 1) 1 = 1 := by
      rw [famA_g0_of_bounds (n := n) (q := 0) (by omega) (by omega) (by omega)]
    simp [hn2, hn3, ih 0 (by omega), ih0, hg01, ih1_spec]
    apply mex4_eq_of_mem (by omega)
    · simp
    · intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp
  · by_cases hlt1 : k < 2 * n + 1
    · have h2le : 2 ≤ k := by omega
      have hres : famAG1Closed n k = (k + 1) % 2 := by
        unfold famAG1Closed
        have ha : k ≠ 0 := by omega
        simp [ha, h1, hlt1]
      rw [hres]
      have hg0k : g0 1 (2 * n) (2 * n + 1) k = if k = 2 * n then 2 else k % 2 := by
        by_cases hm : k < 2 * n
        · have hne : k ≠ 2 * n := by omega
          rw [if_neg hne, famA_g0_of_bounds (n := n) (q := 0) (by omega) (by omega) (by omega)]; omega
        · have heq : k = 2 * n := by omega
          rw [heq, if_pos rfl, famA_g0_of_bounds (n := n) (q := 1) (by omega) (by omega) (by omega)]; omega
      have ih1 : g1 1 (2 * n) (2 * n + 1) (k - 1) = famAG1Closed n (k - 1) := ih (k - 1) (by omega)
      by_cases hk2_eq : k = 2
      · subst hk2_eq
        have hn2 : ¬ (2 * n ≤ 2) := by omega
        have hn3 : ¬ (2 * n + 1 ≤ 2) := by omega
        have hne : (2 : Nat) ≠ 2 * n := by omega
        simp [hn2, hn3, hne, ih1, ih1_spec, hg0k]
        apply mex4_eq_of_mem (by omega)
        · simp
        · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp
      · have h3le : 3 ≤ k := by omega
        have hkm1 : famAG1Closed n (k - 1) = k % 2 := by
          unfold famAG1Closed
          have ha : k - 1 ≠ 0 := by omega
          have hb : k - 1 ≠ 1 := by omega
          have hc : k - 1 < 2 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc]; omega
        have hk1 : 1 ≤ k := by omega
        have hn3 : ¬ (2 * n + 1 ≤ k) := by omega
        by_cases hm : 2 * n ≤ k
        · have heq : k = 2 * n := by omega
          rw [heq] at hk1 hm hn3 ih1 hkm1 hg0k ⊢
          have hn21 : ¬ (2 * n + 1 ≤ 2 * n) := by omega
          have h0' := ih 0 (by omega)
          have hpar1 : (2 * n + 1) % 2 = 1 := by omega
          have hg02 : g0 1 (2 * n) (2 * n + 1) (2 * n) = 2 := by rw [hg0k]; simp
          rw [show 2 * n - 2 * n = 0 by omega, hg02]
          simp [hk1, hn21, ih1, hkm1, h0', ih0, hpar1]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp
        · have hne : k ≠ 2 * n := by omega
          simp only [hne, ↓reduceIte] at hg0k
          rw [hg0k]
          simp [hk1, hm, hn3, ih1, hkm1]
          by_cases hpar : k % 2 = 0
          · rw [show (k + 1) % 2 = 1 by omega]
            apply mex4_eq_of_mem (by omega)
            · simp [hpar]
            · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp [hpar]
          · rw [show (k + 1) % 2 = 0 by omega]
            apply mex4_eq_of_mem (by omega)
            · simp [show k % 2 = 1 by omega]
            · intro u hu; omega
    · by_cases h2np1 : k = 2 * n + 1
      · have heq : k = 2 * n + 1 := h2np1
        rw [heq] at ih ⊢
        have hres : famAG1Closed n (2 * n + 1) = 4 := by
          unfold famAG1Closed
          have ha : 2 * n + 1 ≠ 0 := by omega
          have hb : 2 * n + 1 ≠ 1 := by omega
          have hc : ¬ (2 * n + 1 < 2 * n + 1) := by omega
          simp only [↓reduceIte, ha, hb, hc]
        rw [hres]
        have hg0k : g0 1 (2 * n) (2 * n + 1) (2 * n + 1) = 3 := by
          rw [famA_g0_of_bounds (n := n) (q := 1) (by omega) (by omega) (by omega)]; omega
        have hkm1 : famAG1Closed n (2 * n) = 1 := by
          unfold famAG1Closed
          have ha : 2 * n ≠ 0 := by omega
          have hb : 2 * n ≠ 1 := by omega
          have hc : 2 * n < 2 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc]; omega
        have hm1 : 1 ≤ 2 * n + 1 := by omega
        have hm2 : 2 * n ≤ 2 * n + 1 := by omega
        have hm3 : 2 * n + 1 ≤ 2 * n + 1 := by omega
        simp only [hm1, hm2, hm3, ↓reduceIte,
          show 2 * n + 1 - 1 = 2 * n by omega,
          show 2 * n + 1 - 2 * n = 1 by omega,
          show 2 * n + 1 - (2 * n + 1) = 0 by omega,
          ih (2 * n) (by omega), hkm1, ih 1 (by omega), ih1_spec, ih 0 (by omega), ih0, hg0k]
        apply mex4_eq_of_mem (by omega)
        · simp
        · intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
      · have heq : k = 2 * n + 2 := by omega
        rw [heq] at ih ⊢
        have hres : famAG1Closed n (2 * n + 2) = 0 := by
          unfold famAG1Closed
          have ha : 2 * n + 2 ≠ 0 := by omega
          have hb : 2 * n + 2 ≠ 1 := by omega
          have hc : ¬ (2 * n + 2 < 2 * n + 1) := by omega
          have hd : 2 * n + 2 ≠ 2 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc, hd]
        rw [hres]
        have hg0k : g0 1 (2 * n) (2 * n + 1) (2 * n + 2) = 2 := by
          rw [famA_g0_of_bounds (n := n) (q := 1) (by omega) (by omega) (by omega)]; omega
        have hkm1 : famAG1Closed n (2 * n + 1) = 4 := by
          unfold famAG1Closed
          have ha : 2 * n + 1 ≠ 0 := by omega
          have hb : 2 * n + 1 ≠ 1 := by omega
          have hc : ¬ (2 * n + 1 < 2 * n + 1) := by omega
          simp only [↓reduceIte, ha, hb, hc]
        have h2v : famAG1Closed n 2 = 1 := by
          unfold famAG1Closed
          have hc : 2 < 2 * n + 1 := by omega
          simp [hc]
        have hm1 : 1 ≤ 2 * n + 2 := by omega
        have hm2 : 2 * n ≤ 2 * n + 2 := by omega
        have hm3 : 2 * n + 1 ≤ 2 * n + 2 := by omega
        simp only [hm1, hm2, hm3, ↓reduceIte,
          show 2 * n + 2 - 1 = 2 * n + 1 by omega,
          show 2 * n + 2 - 2 * n = 2 by omega,
          show 2 * n + 2 - (2 * n + 1) = 1 by omega,
          ih (2 * n + 1) (by omega), hkm1, ih 2 (by omega), h2v, ih 1 (by omega), ih1_spec, hg0k]
        apply mex4_eq_of_mem (by omega)
        · simp
        · intro u hu; omega

private theorem famA_step_blk2 {n k : Nat} (hn : 3 ≤ n) (hlo : 2 * n + 3 ≤ k) (hhi : k ≤ 4 * n + 3)
    (ih : ∀ y, y < k → g1 1 (2 * n) (2 * n + 1) y = famAG1Closed n y) :
    g1 1 (2 * n) (2 * n + 1) k = famAG1Closed n k := by
  rw [g1_pos (by omega) (by omega) (by omega) (by omega)]
  unfold wall3Opts
  have h1le : 1 ≤ k := by omega
  have h2le : 2 * n ≤ k := by omega
  have h3le : 2 * n + 1 ≤ k := by omega
  simp only [h1le, h2le, h3le, ↓reduceIte,
    ih (k - 1) (by omega), ih (k - 2 * n) (by omega), ih (k - (2 * n + 1)) (by omega)]
  by_cases hlt : k < 4 * n + 1
  · have hres : famAG1Closed n k = 2 + (k + 1) % 2 := by
      unfold famAG1Closed
      have h1 : k ≠ 0 := by omega
      have h2 : k ≠ 1 := by omega
      have h3 : ¬ (k < 2 * n + 1) := by omega
      have h4 : k ≠ 2 * n + 1 := by omega
      have h5 : k ≠ 2 * n + 2 := by omega
      simp [h1, h2, h3, h4, h5, hlt]
    rw [hres]
    have hg0 : g0 1 (2 * n) (2 * n + 1) k = if k = 4 * n then 0 else k % 2 + 2 := by
      by_cases h4n : k = 4 * n
      · rw [if_pos h4n, h4n, famA_g0_of_bounds (n := n) (q := 2) (by omega) (by omega) (by omega)]; omega
      · rw [if_neg h4n, famA_g0_of_bounds (n := n) (q := 1) (by omega) (by omega) (by omega)]
    rw [hg0]
    have hm1 : famAG1Closed n (k - 1) = if k = 2 * n + 3 then 0 else 2 + k % 2 := by
      by_cases h23 : k = 2 * n + 3
      · rw [if_pos h23, h23, show 2 * n + 3 - 1 = 2 * n + 2 by omega]
        unfold famAG1Closed
        have ha : 2 * n + 2 ≠ 0 := by omega
        have hb : 2 * n + 2 ≠ 1 := by omega
        have hc : ¬ (2 * n + 2 < 2 * n + 1) := by omega
        have hd : 2 * n + 2 ≠ 2 * n + 1 := by omega
        simp only [↓reduceIte, ha, hb, hc, hd]
      · rw [if_neg h23]
        unfold famAG1Closed
        have ha : k - 1 ≠ 0 := by omega
        have hb : k - 1 ≠ 1 := by omega
        have hc : ¬ (k - 1 < 2 * n + 1) := by omega
        have hd : k - 1 ≠ 2 * n + 1 := by omega
        have he : k - 1 ≠ 2 * n + 2 := by omega
        have hf : k - 1 < 4 * n + 1 := by omega
        simp only [↓reduceIte, ha, hb, hc, hd, he, hf]; omega
    have hm2 : famAG1Closed n (k - 2 * n) = (k + 1) % 2 := by
      unfold famAG1Closed
      have ha : k - 2 * n ≠ 0 := by omega
      have hb : k - 2 * n ≠ 1 := by omega
      have hc : k - 2 * n < 2 * n + 1 := by omega
      simp only [↓reduceIte, ha, hb, hc]; omega
    have hm3 : famAG1Closed n (k - (2 * n + 1)) = if k = 2 * n + 3 then 1 else k % 2 := by
      by_cases h23 : k = 2 * n + 3
      · rw [if_pos h23, h23, show 2 * n + 3 - (2 * n + 1) = 2 by omega]
        unfold famAG1Closed
        have ha : (2 : Nat) ≠ 0 := by omega
        have hb : (2 : Nat) ≠ 1 := by omega
        have hc : 2 < 2 * n + 1 := by omega
        simp only [↓reduceIte, ha, hb, hc]
      · rw [if_neg h23]
        unfold famAG1Closed
        have ha : k - (2 * n + 1) ≠ 0 := by omega
        have hb : k - (2 * n + 1) ≠ 1 := by omega
        have hc : k - (2 * n + 1) < 2 * n + 1 := by omega
        simp only [↓reduceIte, ha, hb, hc]; omega
    rw [hm1, hm2, hm3]
    by_cases hk23 : k = 2 * n + 3
    · have hne4n : ¬ (2 * n + 3 = 4 * n) := by omega
      have hpar : (2 * n + 3) % 2 = 1 := by omega
      have hpar1 : (2 * n + 3 + 1) % 2 = 0 := by omega
      rw [hk23]
      simp [hne4n, hpar, hpar1]
      apply mex4_eq_of_mem (by omega)
      · simp
      · intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp
    · by_cases hk4n : k = 4 * n
      · have hpar : (4 * n) % 2 = 0 := by omega
        have hpar1 : (4 * n + 1) % 2 = 1 := by omega
        rw [hk4n]
        simp [show ¬ (4 * n = 2 * n + 3) by omega, hpar, hpar1]
        apply mex4_eq_of_mem (by omega)
        · simp
        · intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> simp
      · by_cases hpar : k % 2 = 0
        · have hpar1 : (k + 1) % 2 = 1 := by omega
          simp [hk23, hk4n, hpar, hpar1]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> simp
        · have ho : k % 2 = 1 := by omega
          have ho1 : (k + 1) % 2 = 0 := by omega
          simp [hk23, hk4n, ho, ho1]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp
  · by_cases h1 : k = 4 * n + 1
    · rw [h1]
      have hres : famAG1Closed n (4 * n + 1) = 0 := by
        unfold famAG1Closed
        have ha : 4 * n + 1 ≠ 0 := by omega
        have hb : 4 * n + 1 ≠ 1 := by omega
        have hc : ¬ (4 * n + 1 < 2 * n + 1) := by omega
        have hd : 4 * n + 1 ≠ 2 * n + 1 := by omega
        have he : 4 * n + 1 ≠ 2 * n + 2 := by omega
        have hf : ¬ (4 * n + 1 < 4 * n + 1) := by omega
        simp only [↓reduceIte, ha, hb, hc, hd, he, hf]
      rw [hres]
      have hg0 : g0 1 (2 * n) (2 * n + 1) (4 * n + 1) = 1 := by
        rw [famA_g0_of_bounds (n := n) (q := 2) (by omega) (by omega) (by omega)]; omega
      have hm1 : famAG1Closed n (4 * n) = 3 := by
        unfold famAG1Closed
        have ha : 4 * n ≠ 0 := by omega
        have hb : 4 * n ≠ 1 := by omega
        have hc : ¬ (4 * n < 2 * n + 1) := by omega
        have hd : 4 * n ≠ 2 * n + 1 := by omega
        have he : 4 * n ≠ 2 * n + 2 := by omega
        have hf : 4 * n < 4 * n + 1 := by omega
        simp only [↓reduceIte, ha, hb, hc, hd, he, hf]; omega
      have hm2 : famAG1Closed n (2 * n + 1) = 4 := by
        unfold famAG1Closed
        have ha : 2 * n + 1 ≠ 0 := by omega
        have hb : 2 * n + 1 ≠ 1 := by omega
        have hc : ¬ (2 * n + 1 < 2 * n + 1) := by omega
        simp only [↓reduceIte, ha, hb, hc]
      have hm3 : famAG1Closed n (2 * n) = 1 := by
        unfold famAG1Closed
        have ha : 2 * n ≠ 0 := by omega
        have hb : 2 * n ≠ 1 := by omega
        have hc : 2 * n < 2 * n + 1 := by omega
        simp only [↓reduceIte, ha, hb, hc]; omega
      rw [show 4 * n + 1 - 1 = 4 * n by omega,
          show 4 * n + 1 - 2 * n = 2 * n + 1 by omega,
          show 4 * n + 1 - (2 * n + 1) = 2 * n by omega,
          hg0, hm1, hm2, hm3]
      apply mex4_eq_of_mem (by omega)
      · simp
      · intro u hu; omega
    · by_cases h2 : k = 4 * n + 2
      · rw [h2]
        have hres : famAG1Closed n (4 * n + 2) = 1 := by
          unfold famAG1Closed
          have ha : 4 * n + 2 ≠ 0 := by omega
          have hb : 4 * n + 2 ≠ 1 := by omega
          have hc : ¬ (4 * n + 2 < 2 * n + 1) := by omega
          have hd : 4 * n + 2 ≠ 2 * n + 1 := by omega
          have he : 4 * n + 2 ≠ 2 * n + 2 := by omega
          have hf : ¬ (4 * n + 2 < 4 * n + 1) := by omega
          have hg : 4 * n + 2 ≠ 4 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg]
        rw [hres]
        have hg0 : g0 1 (2 * n) (2 * n + 1) (4 * n + 2) = 0 := by
          rw [famA_g0_of_bounds (n := n) (q := 2) (by omega) (by omega) (by omega)]; omega
        have hm1 : famAG1Closed n (4 * n + 1) = 0 := by
          unfold famAG1Closed
          have ha : 4 * n + 1 ≠ 0 := by omega
          have hb : 4 * n + 1 ≠ 1 := by omega
          have hc : ¬ (4 * n + 1 < 2 * n + 1) := by omega
          have hd : 4 * n + 1 ≠ 2 * n + 1 := by omega
          have he : 4 * n + 1 ≠ 2 * n + 2 := by omega
          have hf : ¬ (4 * n + 1 < 4 * n + 1) := by omega
          simp only [↓reduceIte, ha, hb, hc, hd, he, hf]
        have hm2 : famAG1Closed n (2 * n + 2) = 0 := by
          unfold famAG1Closed
          have ha : 2 * n + 2 ≠ 0 := by omega
          have hb : 2 * n + 2 ≠ 1 := by omega
          have hc : ¬ (2 * n + 2 < 2 * n + 1) := by omega
          have hd : 2 * n + 2 ≠ 2 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc, hd]
        have hm3 : famAG1Closed n (2 * n + 1) = 4 := by
          unfold famAG1Closed
          have ha : 2 * n + 1 ≠ 0 := by omega
          have hb : 2 * n + 1 ≠ 1 := by omega
          have hc : ¬ (2 * n + 1 < 2 * n + 1) := by omega
          simp only [↓reduceIte, ha, hb, hc]
        rw [show 4 * n + 2 - 1 = 4 * n + 1 by omega,
            show 4 * n + 2 - 2 * n = 2 * n + 2 by omega,
            show 4 * n + 2 - (2 * n + 1) = 2 * n + 1 by omega,
            hg0, hm1, hm2, hm3]
        apply mex4_eq_of_mem (by omega)
        · simp
        · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp
      · have heq : k = 4 * n + 3 := by omega
        rw [heq]
        have hres : famAG1Closed n (4 * n + 3) = 3 := by
          unfold famAG1Closed
          have ha : 4 * n + 3 ≠ 0 := by omega
          have hb : 4 * n + 3 ≠ 1 := by omega
          have hc : ¬ (4 * n + 3 < 2 * n + 1) := by omega
          have hd : 4 * n + 3 ≠ 2 * n + 1 := by omega
          have he : 4 * n + 3 ≠ 2 * n + 2 := by omega
          have hf : ¬ (4 * n + 3 < 4 * n + 1) := by omega
          have hg : 4 * n + 3 ≠ 4 * n + 1 := by omega
          have hh : 4 * n + 3 ≠ 4 * n + 2 := by omega
          simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh]
        rw [hres]
        have hg0 : g0 1 (2 * n) (2 * n + 1) (4 * n + 3) = 1 := by
          rw [famA_g0_of_bounds (n := n) (q := 2) (by omega) (by omega) (by omega)]; omega
        have hm1 : famAG1Closed n (4 * n + 2) = 1 := by
          unfold famAG1Closed
          have ha : 4 * n + 2 ≠ 0 := by omega
          have hb : 4 * n + 2 ≠ 1 := by omega
          have hc : ¬ (4 * n + 2 < 2 * n + 1) := by omega
          have hd : 4 * n + 2 ≠ 2 * n + 1 := by omega
          have he : 4 * n + 2 ≠ 2 * n + 2 := by omega
          have hf : ¬ (4 * n + 2 < 4 * n + 1) := by omega
          have hg : 4 * n + 2 ≠ 4 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg]
        have hm2 : famAG1Closed n (2 * n + 3) = 2 := by
          unfold famAG1Closed
          have ha : 2 * n + 3 ≠ 0 := by omega
          have hb : 2 * n + 3 ≠ 1 := by omega
          have hc : ¬ (2 * n + 3 < 2 * n + 1) := by omega
          have hd : 2 * n + 3 ≠ 2 * n + 1 := by omega
          have he : 2 * n + 3 ≠ 2 * n + 2 := by omega
          have hf : 2 * n + 3 < 4 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc, hd, he, hf]; omega
        have hm3 : famAG1Closed n (2 * n + 2) = 0 := by
          unfold famAG1Closed
          have ha : 2 * n + 2 ≠ 0 := by omega
          have hb : 2 * n + 2 ≠ 1 := by omega
          have hc : ¬ (2 * n + 2 < 2 * n + 1) := by omega
          have hd : 2 * n + 2 ≠ 2 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc, hd]
        rw [show 4 * n + 3 - 1 = 4 * n + 2 by omega,
            show 4 * n + 3 - 2 * n = 2 * n + 3 by omega,
            show 4 * n + 3 - (2 * n + 1) = 2 * n + 2 by omega,
            hg0, hm1, hm2, hm3]
        apply mex4_eq_of_mem (by omega)
        · simp
        · intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> simp

private theorem famA_step_blk3 {n k : Nat} (hn : 3 ≤ n) (hlo : 4 * n + 4 ≤ k) (hhi : k ≤ 6 * n + 4)
    (ih : ∀ y, y < k → g1 1 (2 * n) (2 * n + 1) y = famAG1Closed n y) :
    g1 1 (2 * n) (2 * n + 1) k = famAG1Closed n k := by
  rw [g1_pos (by omega) (by omega) (by omega) (by omega)]
  unfold wall3Opts
  have h1le : 1 ≤ k := by omega
  have h2le : 2 * n ≤ k := by omega
  have h3le : 2 * n + 1 ≤ k := by omega
  simp only [h1le, h2le, h3le, ↓reduceIte,
    ih (k - 1) (by omega), ih (k - 2 * n) (by omega), ih (k - (2 * n + 1)) (by omega)]
  by_cases hlt : k < 6 * n + 1
  · have hres : famAG1Closed n k = (k + 1) % 2 := by
      unfold famAG1Closed
      have h1 : k ≠ 0 := by omega
      have h2 : k ≠ 1 := by omega
      have h3 : ¬ (k < 2 * n + 1) := by omega
      have h4 : k ≠ 2 * n + 1 := by omega
      have h5 : k ≠ 2 * n + 2 := by omega
      have h6 : ¬ (k < 4 * n + 1) := by omega
      have h7 : k ≠ 4 * n + 1 := by omega
      have h8 : k ≠ 4 * n + 2 := by omega
      have h9 : k ≠ 4 * n + 3 := by omega
      simp only [↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9, hlt]
    rw [hres]
    have hg0 : g0 1 (2 * n) (2 * n + 1) k = if k = 6 * n then 2 else k % 2 := by
      by_cases h6n : k = 6 * n
      · rw [if_pos h6n, h6n, famA_g0_of_bounds (n := n) (q := 3) (by omega) (by omega) (by omega)]; omega
      · rw [if_neg h6n, famA_g0_of_bounds (n := n) (q := 2) (by omega) (by omega) (by omega)]; omega
    rw [hg0]
    have hm1 : famAG1Closed n (k - 1) = if k = 4 * n + 4 then 3 else k % 2 := by
      by_cases h44 : k = 4 * n + 4
      · rw [if_pos h44, h44, show 4 * n + 4 - 1 = 4 * n + 3 by omega]
        unfold famAG1Closed
        have ha : 4 * n + 3 ≠ 0 := by omega
        have hb : 4 * n + 3 ≠ 1 := by omega
        have hc : ¬ (4 * n + 3 < 2 * n + 1) := by omega
        have hd : 4 * n + 3 ≠ 2 * n + 1 := by omega
        have he : 4 * n + 3 ≠ 2 * n + 2 := by omega
        have hf : ¬ (4 * n + 3 < 4 * n + 1) := by omega
        have hg : 4 * n + 3 ≠ 4 * n + 1 := by omega
        have hh : 4 * n + 3 ≠ 4 * n + 2 := by omega
        simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh]
      · rw [if_neg h44]
        unfold famAG1Closed
        have ha : k - 1 ≠ 0 := by omega
        have hb : k - 1 ≠ 1 := by omega
        have hc : ¬ (k - 1 < 2 * n + 1) := by omega
        have hd : k - 1 ≠ 2 * n + 1 := by omega
        have he : k - 1 ≠ 2 * n + 2 := by omega
        have hf : ¬ (k - 1 < 4 * n + 1) := by omega
        have hg : k - 1 ≠ 4 * n + 1 := by omega
        have hh : k - 1 ≠ 4 * n + 2 := by omega
        have hj : k - 1 ≠ 4 * n + 3 := by omega
        have hk' : k - 1 < 6 * n + 1 := by omega
        simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk']; omega
    have hm2 : famAG1Closed n (k - 2 * n) = 2 + (k + 1) % 2 := by
      unfold famAG1Closed
      have ha : k - 2 * n ≠ 0 := by omega
      have hb : k - 2 * n ≠ 1 := by omega
      have hc : ¬ (k - 2 * n < 2 * n + 1) := by omega
      have hd : k - 2 * n ≠ 2 * n + 1 := by omega
      have he : k - 2 * n ≠ 2 * n + 2 := by omega
      have hf : k - 2 * n < 4 * n + 1 := by omega
      simp only [↓reduceIte, ha, hb, hc, hd, he, hf]; omega
    have hm3 : famAG1Closed n (k - (2 * n + 1)) = 2 + k % 2 := by
      unfold famAG1Closed
      have ha : k - (2 * n + 1) ≠ 0 := by omega
      have hb : k - (2 * n + 1) ≠ 1 := by omega
      have hc : ¬ (k - (2 * n + 1) < 2 * n + 1) := by omega
      have hd : k - (2 * n + 1) ≠ 2 * n + 1 := by omega
      have he : k - (2 * n + 1) ≠ 2 * n + 2 := by omega
      have hf : k - (2 * n + 1) < 4 * n + 1 := by omega
      simp only [↓reduceIte, ha, hb, hc, hd, he, hf]; omega
    rw [hm1, hm2, hm3]
    by_cases hk44 : k = 4 * n + 4
    · have hne6n : ¬ (4 * n + 4 = 6 * n) := by omega
      have hpar : (4 * n + 4) % 2 = 0 := by omega
      have hpar1 : (4 * n + 4 + 1) % 2 = 1 := by omega
      rw [hk44]
      simp [hne6n, hpar, hpar1]
      apply mex4_eq_of_mem (by omega)
      · simp
      · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp
    · by_cases hk6n : k = 6 * n
      · have hpar : (6 * n) % 2 = 0 := by omega
        have hpar1 : (6 * n + 1) % 2 = 1 := by omega
        rw [hk6n]
        simp [show ¬ (6 * n = 4 * n + 4) by omega, hpar, hpar1]
        apply mex4_eq_of_mem (by omega)
        · simp
        · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp
      · by_cases hpar : k % 2 = 0
        · have hpar1 : (k + 1) % 2 = 1 := by omega
          simp [hk44, hk6n, hpar, hpar1]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp
        · have ho : k % 2 = 1 := by omega
          have ho1 : (k + 1) % 2 = 0 := by omega
          simp [hk44, hk6n, ho, ho1]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; omega
  · by_cases h1 : k = 6 * n + 1
    · rw [h1]
      have hres : famAG1Closed n (6 * n + 1) = 2 := by
        unfold famAG1Closed
        have ha : 6 * n + 1 ≠ 0 := by omega
        have hb : 6 * n + 1 ≠ 1 := by omega
        have hc : ¬ (6 * n + 1 < 2 * n + 1) := by omega
        have hd : 6 * n + 1 ≠ 2 * n + 1 := by omega
        have he : 6 * n + 1 ≠ 2 * n + 2 := by omega
        have hf : ¬ (6 * n + 1 < 4 * n + 1) := by omega
        have hg : 6 * n + 1 ≠ 4 * n + 1 := by omega
        have hh : 6 * n + 1 ≠ 4 * n + 2 := by omega
        have hj : 6 * n + 1 ≠ 4 * n + 3 := by omega
        have hk' : ¬ (6 * n + 1 < 6 * n + 1) := by omega
        simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk']
      rw [hres]
      have hg0 : g0 1 (2 * n) (2 * n + 1) (6 * n + 1) = 3 := by
        rw [famA_g0_of_bounds (n := n) (q := 3) (by omega) (by omega) (by omega)]; omega
      have hm1 : famAG1Closed n (6 * n) = 1 := by
        unfold famAG1Closed
        have ha : 6 * n ≠ 0 := by omega
        have hb : 6 * n ≠ 1 := by omega
        have hc : ¬ (6 * n < 2 * n + 1) := by omega
        have hd : 6 * n ≠ 2 * n + 1 := by omega
        have he : 6 * n ≠ 2 * n + 2 := by omega
        have hf : ¬ (6 * n < 4 * n + 1) := by omega
        have hg : 6 * n ≠ 4 * n + 1 := by omega
        have hh : 6 * n ≠ 4 * n + 2 := by omega
        have hj : 6 * n ≠ 4 * n + 3 := by omega
        have hk' : 6 * n < 6 * n + 1 := by omega
        simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk']; omega
      have hm2 : famAG1Closed n (4 * n + 1) = 0 := by
        unfold famAG1Closed
        have ha : 4 * n + 1 ≠ 0 := by omega
        have hb : 4 * n + 1 ≠ 1 := by omega
        have hc : ¬ (4 * n + 1 < 2 * n + 1) := by omega
        have hd : 4 * n + 1 ≠ 2 * n + 1 := by omega
        have he : 4 * n + 1 ≠ 2 * n + 2 := by omega
        have hf : ¬ (4 * n + 1 < 4 * n + 1) := by omega
        simp only [↓reduceIte, ha, hb, hc, hd, he, hf]
      have hm3 : famAG1Closed n (4 * n) = 3 := by
        unfold famAG1Closed
        have ha : 4 * n ≠ 0 := by omega
        have hb : 4 * n ≠ 1 := by omega
        have hc : ¬ (4 * n < 2 * n + 1) := by omega
        have hd : 4 * n ≠ 2 * n + 1 := by omega
        have he : 4 * n ≠ 2 * n + 2 := by omega
        have hf : 4 * n < 4 * n + 1 := by omega
        simp only [↓reduceIte, ha, hb, hc, hd, he, hf]; omega
      rw [show 6 * n + 1 - 1 = 6 * n by omega,
          show 6 * n + 1 - 2 * n = 4 * n + 1 by omega,
          show 6 * n + 1 - (2 * n + 1) = 4 * n by omega,
          hg0, hm1, hm2, hm3]
      apply mex4_eq_of_mem (by omega)
      · simp
      · intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp
    · by_cases h2 : k = 6 * n + 2
      · rw [h2]
        have hres : famAG1Closed n (6 * n + 2) = 3 := by
          unfold famAG1Closed
          have ha : 6 * n + 2 ≠ 0 := by omega
          have hb : 6 * n + 2 ≠ 1 := by omega
          have hc : ¬ (6 * n + 2 < 2 * n + 1) := by omega
          have hd : 6 * n + 2 ≠ 2 * n + 1 := by omega
          have he : 6 * n + 2 ≠ 2 * n + 2 := by omega
          have hf : ¬ (6 * n + 2 < 4 * n + 1) := by omega
          have hg : 6 * n + 2 ≠ 4 * n + 1 := by omega
          have hh : 6 * n + 2 ≠ 4 * n + 2 := by omega
          have hj : 6 * n + 2 ≠ 4 * n + 3 := by omega
          have hk' : ¬ (6 * n + 2 < 6 * n + 1) := by omega
          have hl : 6 * n + 2 ≠ 6 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk', hl]
        rw [hres]
        have hg0 : g0 1 (2 * n) (2 * n + 1) (6 * n + 2) = 2 := by
          rw [famA_g0_of_bounds (n := n) (q := 3) (by omega) (by omega) (by omega)]; omega
        have hm1 : famAG1Closed n (6 * n + 1) = 2 := by
          unfold famAG1Closed
          have ha : 6 * n + 1 ≠ 0 := by omega
          have hb : 6 * n + 1 ≠ 1 := by omega
          have hc : ¬ (6 * n + 1 < 2 * n + 1) := by omega
          have hd : 6 * n + 1 ≠ 2 * n + 1 := by omega
          have he : 6 * n + 1 ≠ 2 * n + 2 := by omega
          have hf : ¬ (6 * n + 1 < 4 * n + 1) := by omega
          have hg : 6 * n + 1 ≠ 4 * n + 1 := by omega
          have hh : 6 * n + 1 ≠ 4 * n + 2 := by omega
          have hj : 6 * n + 1 ≠ 4 * n + 3 := by omega
          have hk' : ¬ (6 * n + 1 < 6 * n + 1) := by omega
          simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk']
        have hm2 : famAG1Closed n (4 * n + 2) = 1 := by
          unfold famAG1Closed
          have ha : 4 * n + 2 ≠ 0 := by omega
          have hb : 4 * n + 2 ≠ 1 := by omega
          have hc : ¬ (4 * n + 2 < 2 * n + 1) := by omega
          have hd : 4 * n + 2 ≠ 2 * n + 1 := by omega
          have he : 4 * n + 2 ≠ 2 * n + 2 := by omega
          have hf : ¬ (4 * n + 2 < 4 * n + 1) := by omega
          have hg : 4 * n + 2 ≠ 4 * n + 1 := by omega
          simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg]
        have hm3 : famAG1Closed n (4 * n + 1) = 0 := by
          unfold famAG1Closed
          have ha : 4 * n + 1 ≠ 0 := by omega
          have hb : 4 * n + 1 ≠ 1 := by omega
          have hc : ¬ (4 * n + 1 < 2 * n + 1) := by omega
          have hd : 4 * n + 1 ≠ 2 * n + 1 := by omega
          have he : 4 * n + 1 ≠ 2 * n + 2 := by omega
          have hf : ¬ (4 * n + 1 < 4 * n + 1) := by omega
          simp only [↓reduceIte, ha, hb, hc, hd, he, hf]
        rw [show 6 * n + 2 - 1 = 6 * n + 1 by omega,
            show 6 * n + 2 - 2 * n = 4 * n + 2 by omega,
            show 6 * n + 2 - (2 * n + 1) = 4 * n + 1 by omega,
            hg0, hm1, hm2, hm3]
        apply mex4_eq_of_mem (by omega)
        · simp
        · intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> simp
      · by_cases h3 : k = 6 * n + 3
        · rw [h3]
          have hres : famAG1Closed n (6 * n + 3) = 0 := by
            unfold famAG1Closed
            have ha : 6 * n + 3 ≠ 0 := by omega
            have hb : 6 * n + 3 ≠ 1 := by omega
            have hc : ¬ (6 * n + 3 < 2 * n + 1) := by omega
            have hd : 6 * n + 3 ≠ 2 * n + 1 := by omega
            have he : 6 * n + 3 ≠ 2 * n + 2 := by omega
            have hf : ¬ (6 * n + 3 < 4 * n + 1) := by omega
            have hg : 6 * n + 3 ≠ 4 * n + 1 := by omega
            have hh : 6 * n + 3 ≠ 4 * n + 2 := by omega
            have hj : 6 * n + 3 ≠ 4 * n + 3 := by omega
            have hk' : ¬ (6 * n + 3 < 6 * n + 1) := by omega
            have hl : 6 * n + 3 ≠ 6 * n + 1 := by omega
            have hm' : 6 * n + 3 ≠ 6 * n + 2 := by omega
            simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk', hl, hm']
          rw [hres]
          have hg0 : g0 1 (2 * n) (2 * n + 1) (6 * n + 3) = 3 := by
            rw [famA_g0_of_bounds (n := n) (q := 3) (by omega) (by omega) (by omega)]; omega
          have hm1 : famAG1Closed n (6 * n + 2) = 3 := by
            unfold famAG1Closed
            have ha : 6 * n + 2 ≠ 0 := by omega
            have hb : 6 * n + 2 ≠ 1 := by omega
            have hc : ¬ (6 * n + 2 < 2 * n + 1) := by omega
            have hd : 6 * n + 2 ≠ 2 * n + 1 := by omega
            have he : 6 * n + 2 ≠ 2 * n + 2 := by omega
            have hf : ¬ (6 * n + 2 < 4 * n + 1) := by omega
            have hg : 6 * n + 2 ≠ 4 * n + 1 := by omega
            have hh : 6 * n + 2 ≠ 4 * n + 2 := by omega
            have hj : 6 * n + 2 ≠ 4 * n + 3 := by omega
            have hk' : ¬ (6 * n + 2 < 6 * n + 1) := by omega
            have hl : 6 * n + 2 ≠ 6 * n + 1 := by omega
            simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk', hl]
          have hm2 : famAG1Closed n (4 * n + 3) = 3 := by
            unfold famAG1Closed
            have ha : 4 * n + 3 ≠ 0 := by omega
            have hb : 4 * n + 3 ≠ 1 := by omega
            have hc : ¬ (4 * n + 3 < 2 * n + 1) := by omega
            have hd : 4 * n + 3 ≠ 2 * n + 1 := by omega
            have he : 4 * n + 3 ≠ 2 * n + 2 := by omega
            have hf : ¬ (4 * n + 3 < 4 * n + 1) := by omega
            have hg : 4 * n + 3 ≠ 4 * n + 1 := by omega
            have hh : 4 * n + 3 ≠ 4 * n + 2 := by omega
            simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh]
          have hm3 : famAG1Closed n (4 * n + 2) = 1 := by
            unfold famAG1Closed
            have ha : 4 * n + 2 ≠ 0 := by omega
            have hb : 4 * n + 2 ≠ 1 := by omega
            have hc : ¬ (4 * n + 2 < 2 * n + 1) := by omega
            have hd : 4 * n + 2 ≠ 2 * n + 1 := by omega
            have he : 4 * n + 2 ≠ 2 * n + 2 := by omega
            have hf : ¬ (4 * n + 2 < 4 * n + 1) := by omega
            have hg : 4 * n + 2 ≠ 4 * n + 1 := by omega
            simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg]
          rw [show 6 * n + 3 - 1 = 6 * n + 2 by omega,
              show 6 * n + 3 - 2 * n = 4 * n + 3 by omega,
              show 6 * n + 3 - (2 * n + 1) = 4 * n + 2 by omega,
              hg0, hm1, hm2, hm3]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; omega
        · have heq : k = 6 * n + 4 := by omega
          rw [heq]
          have hres : famAG1Closed n (6 * n + 4) = 4 := by
            unfold famAG1Closed
            have ha : 6 * n + 4 ≠ 0 := by omega
            have hb : 6 * n + 4 ≠ 1 := by omega
            have hc : ¬ (6 * n + 4 < 2 * n + 1) := by omega
            have hd : 6 * n + 4 ≠ 2 * n + 1 := by omega
            have he : 6 * n + 4 ≠ 2 * n + 2 := by omega
            have hf : ¬ (6 * n + 4 < 4 * n + 1) := by omega
            have hg : 6 * n + 4 ≠ 4 * n + 1 := by omega
            have hh : 6 * n + 4 ≠ 4 * n + 2 := by omega
            have hj : 6 * n + 4 ≠ 4 * n + 3 := by omega
            have hk' : ¬ (6 * n + 4 < 6 * n + 1) := by omega
            have hl : 6 * n + 4 ≠ 6 * n + 1 := by omega
            have hm' : 6 * n + 4 ≠ 6 * n + 2 := by omega
            have hn' : 6 * n + 4 ≠ 6 * n + 3 := by omega
            simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk', hl, hm', hn']
          rw [hres]
          have hg0 : g0 1 (2 * n) (2 * n + 1) (6 * n + 4) = 2 := by
            rw [famA_g0_of_bounds (n := n) (q := 3) (by omega) (by omega) (by omega)]; omega
          have hm1 : famAG1Closed n (6 * n + 3) = 0 := by
            unfold famAG1Closed
            have ha : 6 * n + 3 ≠ 0 := by omega
            have hb : 6 * n + 3 ≠ 1 := by omega
            have hc : ¬ (6 * n + 3 < 2 * n + 1) := by omega
            have hd : 6 * n + 3 ≠ 2 * n + 1 := by omega
            have he : 6 * n + 3 ≠ 2 * n + 2 := by omega
            have hf : ¬ (6 * n + 3 < 4 * n + 1) := by omega
            have hg : 6 * n + 3 ≠ 4 * n + 1 := by omega
            have hh : 6 * n + 3 ≠ 4 * n + 2 := by omega
            have hj : 6 * n + 3 ≠ 4 * n + 3 := by omega
            have hk' : ¬ (6 * n + 3 < 6 * n + 1) := by omega
            have hl : 6 * n + 3 ≠ 6 * n + 1 := by omega
            have hm' : 6 * n + 3 ≠ 6 * n + 2 := by omega
            simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk', hl, hm']
          have hm2 : famAG1Closed n (4 * n + 4) = 1 := by
            unfold famAG1Closed
            have ha : 4 * n + 4 ≠ 0 := by omega
            have hb : 4 * n + 4 ≠ 1 := by omega
            have hc : ¬ (4 * n + 4 < 2 * n + 1) := by omega
            have hd : 4 * n + 4 ≠ 2 * n + 1 := by omega
            have he : 4 * n + 4 ≠ 2 * n + 2 := by omega
            have hf : ¬ (4 * n + 4 < 4 * n + 1) := by omega
            have hg : 4 * n + 4 ≠ 4 * n + 1 := by omega
            have hh : 4 * n + 4 ≠ 4 * n + 2 := by omega
            have hj : 4 * n + 4 ≠ 4 * n + 3 := by omega
            have hk' : 4 * n + 4 < 6 * n + 1 := by omega
            simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh, hj, hk']; omega
          have hm3 : famAG1Closed n (4 * n + 3) = 3 := by
            unfold famAG1Closed
            have ha : 4 * n + 3 ≠ 0 := by omega
            have hb : 4 * n + 3 ≠ 1 := by omega
            have hc : ¬ (4 * n + 3 < 2 * n + 1) := by omega
            have hd : 4 * n + 3 ≠ 2 * n + 1 := by omega
            have he : 4 * n + 3 ≠ 2 * n + 2 := by omega
            have hf : ¬ (4 * n + 3 < 4 * n + 1) := by omega
            have hg : 4 * n + 3 ≠ 4 * n + 1 := by omega
            have hh : 4 * n + 3 ≠ 4 * n + 2 := by omega
            simp only [↓reduceIte, ha, hb, hc, hd, he, hf, hg, hh]
          rw [show 6 * n + 4 - 1 = 6 * n + 3 by omega,
              show 6 * n + 4 - 2 * n = 4 * n + 4 by omega,
              show 6 * n + 4 - (2 * n + 1) = 4 * n + 3 by omega,
              hg0, hm1, hm2, hm3]
          apply mex4_eq_of_mem (by omega)
          · simp
          · intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl <;> simp

private theorem famA_g0_per {n k : Nat} (hn : 3 ≤ n) (hk : 6 * n + 5 ≤ k) :
    let r := (k - (6 * n + 5)) % (4 * n)
    g0 1 (2 * n) (2 * n + 1) k =
      (r + 1) % 2 + 2 * (if r < 2 * n - 5 ∨ 4 * n - 5 ≤ r then 1 else 0) := by
  dsimp only
  have hm : 0 < 4 * n := by omega
  have hdm := Nat.div_add_mod (k - (6 * n + 5)) (4 * n)
  let q := (k - (6 * n + 5)) / (4 * n)
  let r := (k - (6 * n + 5)) % (4 * n)
  change g0 1 (2 * n) (2 * n + 1) k =
      (r + 1) % 2 + 2 * (if r < 2 * n - 5 ∨ 4 * n - 5 ≤ r then 1 else 0)
  have hr : r < 4 * n := Nat.mod_lt _ hm
  have hqmul : 4 * n * q = 2 * q * (2 * n) := by
    rw [Nat.mul_comm (4 * n) q, show 4 * n = 2 * (2 * n) by omega, ← Nat.mul_assoc, Nat.mul_comm q 2]
  have hk_eq : k = 6 * n + 5 + r + 2 * q * (2 * n) := by
    change 4 * n * q + r = k - (6 * n + 5) at hdm
    rw [← hqmul]; omega
  have hk2 : k % 2 = (r + 1) % 2 := by
    rw [hk_eq, Nat.mul_assoc 2 q (2 * n)]
    omega
  by_cases hc1 : r < 2 * n - 5
  · have hq0 := famA_g0_of_bounds (n := n) (k := k) (q := 3 + 2 * q) (by omega)
      (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega)
    rw [hq0]
    have hq2 : (3 + 2 * q) % 2 = 1 := by omega
    simp only [hc1, true_or, ↓reduceIte, hq2, hk2]
  · by_cases hc2 : r < 4 * n - 5
    · have hq0 := famA_g0_of_bounds (n := n) (k := k) (q := 4 + 2 * q) (by omega)
        (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega)
      rw [hq0]
      have hq2 : (4 + 2 * q) % 2 = 0 := by omega
      have hcond : ¬ (r < 2 * n - 5 ∨ 4 * n - 5 ≤ r) := by omega
      simp only [hcond, ↓reduceIte, hq2, hk2]
    · have hq0 := famA_g0_of_bounds (n := n) (k := k) (q := 5 + 2 * q) (by omega)
        (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega)
      rw [hq0]
      have hq2 : (5 + 2 * q) % 2 = 1 := by omega
      have hcond : 4 * n - 5 ≤ r := by omega
      simp only [hcond, or_true, ↓reduceIte, hq2, hk2]

private theorem famA_per_fwd1_calc {n r : Nat} (hn : 3 ≤ n) (hr : r < 4 * n)
    (v1 v2 v3 : Nat)
    (hv1 : v1 = if r = 0 then 4 else famAPer n (r - 1))
    (hv2 : v2 = if r < 2 * n then
        (if r + 5 < 2 * n + 1 then (r + 6) % 2
         else if r + 5 = 2 * n + 1 then 2
         else if r + 5 = 2 * n + 2 then 3
         else if r + 5 = 2 * n + 3 then 0
         else 4)
      else famAPer n (r - 2 * n))
    (hv3 : v3 = if r < 2 * n + 1 then
        (if r + 4 < 2 * n + 1 then (r + 5) % 2
         else if r + 4 = 2 * n + 1 then 2
         else if r + 4 = 2 * n + 2 then 3
         else if r + 4 = 2 * n + 3 then 0
         else 4)
      else famAPer n (r - (2 * n + 1))) :
    mex4 [v1, v2, v3, (r + 1) % 2 + 2 * (if r < 2 * n - 5 ∨ 4 * n - 5 ≤ r then 1 else 0)] =
      famAPer n r ∧
    mex4 [v1, v2, v3] = famAPer n r := by
  subst hv1; subst hv2; subst hv3
  by_cases h0 : r = 0
  · subst h0
    have h4 : 4 < 2 * n + 1 := by omega
    have h5 : 5 < 2 * n + 1 := by omega
    have h2n : 0 < 2 * n := by omega
    have hnot : ¬ (4 * n - 5 ≤ 0) := by omega
    have hlt24 : 0 < 2 * n - 4 := by omega
    have h2n5 : 0 < 2 * n - 5 := by omega
    simp only [famAPer, h4, h5, h2n, hnot, hlt24, h2n5, ↓reduceIte, or_false]
    simp
    constructor <;> apply mex4_eq_of_mem (by omega) <;>
      first | (simp; done) | (intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp)
  · by_cases h1 : r < 2 * n - 5
    · have ha1 : r < 2 * n - 4 := by omega
      have ha2 : r - 1 < 2 * n - 4 := by omega
      have hb2 : r < 2 * n := by omega
      have hb3 : r + 5 < 2 * n + 1 := by omega
      have hc2 : r < 2 * n + 1 := by omega
      have hc3 : r + 4 < 2 * n + 1 := by omega
      simp only [h0, h1, ha1, ha2, hb2, hb3, hc2, hc3, ↓reduceIte, famAPer]
      by_cases hp : r % 2 = 0
      · have hodd : (r - 1) % 2 = 1 := by omega
        have h1' : (r + 6) % 2 = 0 := by omega
        have h2' : (r + 5) % 2 = 1 := by omega
        have h3' : (r + 1) % 2 = 1 := by omega
        simp [hp, hodd, h1', h2', h3']
        constructor <;> apply mex4_eq_of_mem (by omega) <;>
          first | (simp; done) | (intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp)
      · have hro : r % 2 = 1 := by omega
        have hev : (r - 1) % 2 = 0 := by omega
        have h1' : (r + 6) % 2 = 1 := by omega
        have h2' : (r + 5) % 2 = 0 := by omega
        have h3' : (r + 1) % 2 = 0 := by omega
        simp [hro, hev, h1', h2', h3']
        constructor <;> apply mex4_eq_of_mem (by omega) <;>
          first | (simp; done) | (intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> simp)
    · by_cases h2 : r = 2 * n - 5
      · subst h2
        have hlt1 : 2 * n - 5 < 2 * n - 4 := by omega
        have hlt2 : 2 * n - 5 - 1 < 2 * n - 4 := by omega
        have hb1 : 2 * n - 5 < 2 * n := by omega
        have hb2 : 2 * n - 5 + 5 < 2 * n + 1 := by omega
        have hc1 : 2 * n - 5 < 2 * n + 1 := by omega
        have hc2 : 2 * n - 5 + 4 < 2 * n + 1 := by omega
        have hp : (2 * n - 5) % 2 = 1 := by omega
        have hpm : (2 * n - 5 - 1) % 2 = 0 := by omega
        have hpb : (2 * n - 5 + 6) % 2 = 1 := by omega
        have hpc : (2 * n - 5 + 5) % 2 = 0 := by omega
        have hp1 : (2 * n - 5 + 1) % 2 = 0 := by omega
        have hnot : ¬ (2 * n - 5 < 2 * n - 5 ∨ 4 * n - 5 ≤ 2 * n - 5) := by omega
        have hn0 : 2 * n - 5 ≠ 0 := by omega
        simp only [famAPer, hn0, hlt1, hlt2, hb1, hb2, hc1, hc2, hnot,
          ↓reduceIte, hp, hpm, hpb, hpc, hp1]
        constructor <;> apply mex4_eq_of_mem (by omega) <;>
          first | (simp; done) | (intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> simp)
      · by_cases h3 : r = 2 * n - 4
        · subst h3
          have hlt2 : 2 * n - 4 - 1 < 2 * n - 4 := by omega
          have hn24 : ¬ (2 * n - 4 < 2 * n - 4) := by omega
          have hb1 : 2 * n - 4 < 2 * n := by omega
          have heq1 : 2 * n - 4 + 5 = 2 * n + 1 := by omega
          have heq2 : 2 * n - 4 + 4 = 2 * n := by omega
          have hc1 : 2 * n - 4 < 2 * n + 1 := by omega
          have hnot : ¬ (2 * n - 4 < 2 * n - 5 ∨ 4 * n - 5 ≤ 2 * n - 4) := by omega
          have hn0 : 2 * n - 4 ≠ 0 := by omega
          have hpm : (2 * n - 4 - 1) % 2 = 1 := by omega
          have hp2 : (2 * n) % 2 = 0 := by omega
          have hp1 : (2 * n - 4 + 1) % 2 = 1 := by omega
          simp only [famAPer, hn0, hn24, hlt2, hb1, hc1, hnot, ↓reduceIte, hpm, heq1, heq2, hp1]
          have hc2 : ¬ (2 * n + 1 < 2 * n + 1) := by omega
          have hc3 : 2 * n < 2 * n + 1 := by omega
          simp only [hc2, hc3, ↓reduceIte]
          constructor <;> apply mex4_eq_of_mem (by omega) <;>
            first | (simp; done) | (intro u hu; omega)
        · by_cases h4 : r = 2 * n - 3
          · subst h4
            have hlt : ¬ (2 * n - 3 < 2 * n - 4) := by omega
            have hne24 : 2 * n - 3 ≠ 2 * n - 4 := by omega
            have hn24m : ¬ (2 * n - 4 < 2 * n - 4) := by omega
            have heqm : 2 * n - 3 - 1 = 2 * n - 4 := by omega
            have hb1 : 2 * n - 3 < 2 * n := by omega
            have heq1 : 2 * n - 3 + 5 = 2 * n + 2 := by omega
            have heq2 : 2 * n - 3 + 4 = 2 * n + 1 := by omega
            have hc1 : 2 * n - 3 < 2 * n + 1 := by omega
            have hnot : ¬ (2 * n - 3 < 2 * n - 5 ∨ 4 * n - 5 ≤ 2 * n - 3) := by omega
            have hn0 : 2 * n - 3 ≠ 0 := by omega
            have hn24_0 : 2 * n - 4 ≠ 0 := by omega
            have hp1 : (2 * n - 3 + 1) % 2 = 0 := by omega
            have hn21 : ¬ (2 * n + 2 < 2 * n + 1) := by omega
            have hn21' : 2 * n + 2 ≠ 2 * n + 1 := by omega
            have hn22 : ¬ (2 * n + 1 < 2 * n + 1) := by omega
            rw [heqm]
            simp only [famAPer, hn0, hlt, hne24, hn24m, hb1, hc1, hnot, ↓reduceIte,
              heq1, heq2, hp1, hn21, hn21', hn22]
            constructor <;> apply mex4_eq_of_mem (by omega) <;>
              first | (simp; done) | (intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp)
          · by_cases h5 : r = 2 * n - 2
            · subst h5
              have hlt : ¬ (2 * n - 2 < 2 * n - 4) := by omega
              have hltm : ¬ (2 * n - 2 - 1 < 2 * n - 4) := by omega
              have heqm : 2 * n - 2 - 1 = 2 * n - 3 := by omega
              have hb1 : 2 * n - 2 < 2 * n := by omega
              have heq1 : 2 * n - 2 + 5 = 2 * n + 3 := by omega
              have heq2 : 2 * n - 2 + 4 = 2 * n + 2 := by omega
              have hc1 : 2 * n - 2 < 2 * n + 1 := by omega
              have hnot : ¬ (2 * n - 2 < 2 * n - 5 ∨ 4 * n - 5 ≤ 2 * n - 2) := by omega
              have hn0 : 2 * n - 2 ≠ 0 := by omega
              have hp1 : (2 * n - 2 + 1) % 2 = 1 := by omega
              have hn3a : ¬ (2 * n + 3 < 2 * n + 1) := by omega
              have hn3b : 2 * n + 3 ≠ 2 * n + 1 := by omega
              have hn3c : 2 * n + 3 ≠ 2 * n + 2 := by omega
              have hn2a : ¬ (2 * n + 2 < 2 * n + 1) := by omega
              have hn2b : 2 * n + 2 ≠ 2 * n + 1 := by omega
              simp only [famAPer, hn0, hlt, heqm, hb1, hc1, hnot, ↓reduceIte,
                heq1, heq2, hp1, hn3a, hn3b, hn3c, hn2a, hn2b]
              have hne1 : 2 * n - 2 ≠ 2 * n - 4 := by omega
              have hne2 : 2 * n - 2 ≠ 2 * n - 3 := by omega
              have hne3 : ¬ (2 * n - 3 < 2 * n - 4) := by omega
              have hne4 : 2 * n - 3 ≠ 2 * n - 4 := by omega
              simp only [hne1, hne2, hne3, hne4, ↓reduceIte]
              constructor <;> apply mex4_eq_of_mem (by omega) <;>
                first | (simp; done) | (intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp)
            · by_cases h6 : r = 2 * n - 1
              · subst h6
                have hn0 : 2 * n - 1 ≠ 0 := by omega
                have hlt : ¬ (2 * n - 1 < 2 * n - 4) := by omega
                have hlt4 : 2 * n - 1 < 4 * n - 4 := by omega
                have hm : 2 * n - 1 - 1 = 2 * n - 2 := by omega
                have hb1 : 2 * n - 1 < 2 * n := by omega
                have hc1 : 2 * n - 1 < 2 * n + 1 := by omega
                have heq1 : 2 * n - 1 + 5 = 2 * n + 4 := by omega
                have heq2 : 2 * n - 1 + 4 = 2 * n + 3 := by omega
                have hnot : ¬ (2 * n - 1 < 2 * n - 5 ∨ 4 * n - 5 ≤ 2 * n - 1) := by omega
                have hp1 : (2 * n - 1 + 1) % 2 = 0 := by omega
                have hp : (2 * n - 1) % 2 = 1 := by omega
                have ha1 : ¬ (2 * n - 2 < 2 * n - 4) := by omega
                have ha2 : 2 * n - 2 ≠ 2 * n - 4 := by omega
                have ha3 : 2 * n - 2 ≠ 2 * n - 3 := by omega
                have hb2 : ¬ (2 * n + 4 < 2 * n + 1) := by omega
                have hb3 : 2 * n + 4 ≠ 2 * n + 1 := by omega
                have hb4 : 2 * n + 4 ≠ 2 * n + 2 := by omega
                have hb5 : 2 * n + 4 ≠ 2 * n + 3 := by omega
                have hc2 : ¬ (2 * n + 3 < 2 * n + 1) := by omega
                have hc3 : 2 * n + 3 ≠ 2 * n + 1 := by omega
                have hc4 : 2 * n + 3 ≠ 2 * n + 2 := by omega
                have hd1 : 2 * n - 1 ≠ 2 * n - 4 := by omega
                have hd2 : 2 * n - 1 ≠ 2 * n - 3 := by omega
                have hd3 : 2 * n - 1 ≠ 2 * n - 2 := by omega
                simp only [famAPer, hn0, hlt, hm, hb1, hc1, hnot, ↓reduceIte, heq1, heq2,
                  hp1, hp, ha1, ha2, ha3, hb2, hb3, hb4, hb5, hc2, hc3, hc4, hd1, hd2, hd3, hlt4]
                constructor <;> apply mex4_eq_of_mem (by omega) <;>
                  first | (simp; done) | (intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp)
              · by_cases h7 : r < 4 * n - 5
                · have hge2n : 2 * n ≤ r := by omega
                  have hlt44 : r < 4 * n - 4 := by omega
                  have hlt24 : ¬ (r < 2 * n - 4) := by omega
                  have hm_lt : r - 1 < 4 * n - 4 := by omega
                  have hm_n24 : ¬ (r - 1 < 2 * n - 4) := by omega
                  have hm_n1 : r - 1 ≠ 2 * n - 4 := by omega
                  have hm_n2 : r - 1 ≠ 2 * n - 3 := by omega
                  have hm_n3 : r - 1 ≠ 2 * n - 2 := by omega
                  have hr_n1 : r ≠ 2 * n - 4 := by omega
                  have hr_n2 : r ≠ 2 * n - 3 := by omega
                  have hr_n3 : r ≠ 2 * n - 2 := by omega
                  have hnot : ¬ (r < 2 * n - 5 ∨ 4 * n - 5 ≤ r) := by omega
                  by_cases h2n0 : r = 2 * n
                  · subst h2n0
                    have hc1 : 2 * n < 2 * n + 1 := by omega
                    have hn2n : ¬ (2 * n < 2 * n) := by omega
                    have h0_lt : 2 * n - 2 * n < 2 * n - 4 := by omega
                    have heq4 : ¬ (2 * n + 4 < 2 * n + 1) := by omega
                    have heq5 : 2 * n + 4 ≠ 2 * n + 1 := by omega
                    have heq6 : 2 * n + 4 ≠ 2 * n + 2 := by omega
                    have heq7 : 2 * n + 4 ≠ 2 * n + 3 := by omega
                    have hn0' : 2 * n ≠ 0 := by omega
                    have hp : (2 * n) % 2 = 0 := by omega
                    have hpm : (2 * n - 1) % 2 = 1 := by omega
                    have hp1 : (2 * n + 1) % 2 = 1 := by omega
                    have hp0 : (2 * n - 2 * n) % 2 = 0 := by omega
                    simp only [famAPer, hn0', hlt24, hlt44, hm_lt, hm_n24, hm_n1, hm_n2, hm_n3,
                      hr_n1, hr_n2, hr_n3, hc1, hn2n, h0_lt, heq4, heq5, heq6, heq7, hnot,
                      ↓reduceIte, hp, hpm, hp1, hp0]
                    constructor <;> apply mex4_eq_of_mem (by omega) <;>
                      first | (simp; done) | (intro u hu; omega)
                  · have hn2n : ¬ (r < 2 * n) := by omega
                    have hn2n1 : ¬ (r < 2 * n + 1) := by omega
                    have hb_lt : r - 2 * n < 2 * n - 4 := by omega
                    have hc_lt : r - (2 * n + 1) < 2 * n - 4 := by omega
                    simp only [famAPer, h0, hlt24, hlt44, hm_lt, hm_n24, hm_n1, hm_n2, hm_n3,
                      hr_n1, hr_n2, hr_n3, hn2n, hn2n1, hb_lt, hc_lt, hnot, ↓reduceIte]
                    by_cases hp : r % 2 = 0
                    · simp [hp, show (r - 1) % 2 = 1 by omega, show (r - 2 * n) % 2 = 0 by omega,
                            show (r - (2 * n + 1)) % 2 = 1 by omega, show (r + 1) % 2 = 1 by omega]
                      constructor <;> apply mex4_eq_of_mem (by omega) <;>
                        first | (simp; done) | (intro u hu; omega)
                    · simp [show r % 2 = 1 by omega, show (r - 1) % 2 = 0 by omega,
                            show (r - 2 * n) % 2 = 1 by omega, show (r - (2 * n + 1)) % 2 = 0 by omega,
                            show (r + 1) % 2 = 0 by omega]
                      constructor <;> apply mex4_eq_of_mem (by omega) <;>
                        first | (simp; done) | (intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp)
                · by_cases h8 : r = 4 * n - 5
                  · subst h8
                    have hn0' : 4 * n - 5 ≠ 0 := by omega
                    have hlt24 : ¬ (4 * n - 5 < 2 * n - 4) := by omega
                    have hlt44 : 4 * n - 5 < 4 * n - 4 := by omega
                    have hr1 : 4 * n - 5 ≠ 2 * n - 4 := by omega
                    have hr2 : 4 * n - 5 ≠ 2 * n - 3 := by omega
                    have hr3 : 4 * n - 5 ≠ 2 * n - 2 := by omega
                    have hm_lt : 4 * n - 5 - 1 < 4 * n - 4 := by omega
                    have hm1 : ¬ (4 * n - 5 - 1 < 2 * n - 4) := by omega
                    have hm2 : 4 * n - 5 - 1 ≠ 2 * n - 4 := by omega
                    have hm3 : 4 * n - 5 - 1 ≠ 2 * n - 3 := by omega
                    have hm4 : 4 * n - 5 - 1 ≠ 2 * n - 2 := by omega
                    have hn2n : ¬ (4 * n - 5 < 2 * n) := by omega
                    have hn2n1 : ¬ (4 * n - 5 < 2 * n + 1) := by omega
                    have hb_lt : 4 * n - 5 - 2 * n < 2 * n - 4 := by omega
                    have hc_lt : 4 * n - 5 - (2 * n + 1) < 2 * n - 4 := by omega
                    have hge45 : 4 * n - 5 ≤ 4 * n - 5 := Nat.le_refl _
                    have hp : (4 * n - 5) % 2 = 1 := by omega
                    have hpm : (4 * n - 5 - 1) % 2 = 0 := by omega
                    have hpb : (4 * n - 5 - 2 * n) % 2 = 1 := by omega
                    have hpc : (4 * n - 5 - (2 * n + 1)) % 2 = 0 := by omega
                    have hp1 : (4 * n - 5 + 1) % 2 = 0 := by omega
                    simp only [famAPer, hn0', hlt24, hlt44, hr1, hr2, hr3, hm_lt, hm1, hm2, hm3, hm4,
                      hn2n, hn2n1, hb_lt, hc_lt, hge45, or_true, ↓reduceIte, hp, hpm, hpb, hpc, hp1]
                    constructor <;> apply mex4_eq_of_mem (by omega) <;>
                      first | (simp; done) | (intro u hu; have hu0 : u = 0 := (by omega); rw [hu0]; simp)
                  · by_cases h9 : r = 4 * n - 4
                    · subst h9
                      have hn0' : 4 * n - 4 ≠ 0 := by omega
                      have hn2n : ¬ (4 * n - 4 < 2 * n) := by omega
                      have hn2n1 : ¬ (4 * n - 4 < 2 * n + 1) := by omega
                      have hb_eq : 4 * n - 4 - 2 * n = 2 * n - 4 := by omega
                      have hc_lt : 4 * n - 4 - (2 * n + 1) < 2 * n - 4 := by omega
                      have hpc : (4 * n - 4 - (2 * n + 1)) % 2 = 1 := by omega
                      have hpm : (4 * n - 4 - 1) % 2 = 1 := by omega
                      have hp1 : (4 * n - 4 + 1) % 2 = 1 := by omega
                      have hge45 : 4 * n - 5 ≤ 4 * n - 4 := by omega
                      have hr1 : ¬ (4 * n - 4 < 2 * n - 4) := by omega
                      have hr2 : 4 * n - 4 ≠ 2 * n - 4 := by omega
                      have hr3 : 4 * n - 4 ≠ 2 * n - 3 := by omega
                      have hr4 : 4 * n - 4 ≠ 2 * n - 2 := by omega
                      have hr5 : ¬ (4 * n - 4 < 4 * n - 4) := by omega
                      have hm1 : ¬ (4 * n - 4 - 1 < 2 * n - 4) := by omega
                      have hm2 : 4 * n - 4 - 1 ≠ 2 * n - 4 := by omega
                      have hm3 : 4 * n - 4 - 1 ≠ 2 * n - 3 := by omega
                      have hm4 : 4 * n - 4 - 1 ≠ 2 * n - 2 := by omega
                      have hm5 : 4 * n - 4 - 1 < 4 * n - 4 := by omega
                      have hb1 : ¬ (2 * n - 4 < 2 * n - 4) := by omega
                      simp only [famAPer, hn0', hn2n, hn2n1, hb_eq, hc_lt, hge45, or_true,
                        hr1, hr2, hr3, hr4, hr5, hm1, hm2, hm3, hm4, hm5, hb1,
                        ↓reduceIte, hpc, hpm, hp1]
                      constructor <;> apply mex4_eq_of_mem (by omega) <;>
                        first | (simp; done) | (intro u hu; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp)
                    · by_cases h10 : r = 4 * n - 3
                      · subst h10
                        have hn0' : 4 * n - 3 ≠ 0 := by omega
                        have hn2n : ¬ (4 * n - 3 < 2 * n) := by omega
                        have hn2n1 : ¬ (4 * n - 3 < 2 * n + 1) := by omega
                        have hb_eq : 4 * n - 3 - 2 * n = 2 * n - 3 := by omega
                        have hc_eq : 4 * n - 3 - (2 * n + 1) = 2 * n - 4 := by omega
                        have hp1 : (4 * n - 3 + 1) % 2 = 0 := by omega
                        have hge45 : 4 * n - 5 ≤ 4 * n - 3 := by omega
                        have hr1 : ¬ (4 * n - 3 < 2 * n - 4) := by omega
                        have hr2 : 4 * n - 3 ≠ 2 * n - 4 := by omega
                        have hr3 : 4 * n - 3 ≠ 2 * n - 3 := by omega
                        have hr4 : 4 * n - 3 ≠ 2 * n - 2 := by omega
                        have hr5 : ¬ (4 * n - 3 < 4 * n - 4) := by omega
                        have hr6 : 4 * n - 3 ≠ 4 * n - 4 := by omega
                        have hm_eq : 4 * n - 3 - 1 = 4 * n - 4 := by omega
                        have hm1 : ¬ (4 * n - 4 < 2 * n - 4) := by omega
                        have hm2 : 4 * n - 4 ≠ 2 * n - 4 := by omega
                        have hm3 : 4 * n - 4 ≠ 2 * n - 3 := by omega
                        have hm4 : 4 * n - 4 ≠ 2 * n - 2 := by omega
                        have hm5 : ¬ (4 * n - 4 < 4 * n - 4) := by omega
                        have hb1 : ¬ (2 * n - 3 < 2 * n - 4) := by omega
                        have hb2 : 2 * n - 3 ≠ 2 * n - 4 := by omega
                        have hc1 : ¬ (2 * n - 4 < 2 * n - 4) := by omega
                        simp only [famAPer, hn0', hn2n, hn2n1, hb_eq, hc_eq, hge45, or_true,
                          hr1, hr2, hr3, hr4, hr5, hr6, hm_eq, hm1, hm2, hm3, hm4, hm5, hb1, hb2, hc1,
                          ↓reduceIte, hp1]
                        constructor <;> apply mex4_eq_of_mem (by omega) <;>
                          first | (simp; done) | (intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> simp)
                      · by_cases h11 : r = 4 * n - 2
                        · subst h11
                          have hn0' : 4 * n - 2 ≠ 0 := by omega
                          have hn2n : ¬ (4 * n - 2 < 2 * n) := by omega
                          have hn2n1 : ¬ (4 * n - 2 < 2 * n + 1) := by omega
                          have hb_eq : 4 * n - 2 - 2 * n = 2 * n - 2 := by omega
                          have hc_eq : 4 * n - 2 - (2 * n + 1) = 2 * n - 3 := by omega
                          have hp1 : (4 * n - 2 + 1) % 2 = 1 := by omega
                          have hge45 : 4 * n - 5 ≤ 4 * n - 2 := by omega
                          have hr1 : ¬ (4 * n - 2 < 2 * n - 4) := by omega
                          have hr2 : 4 * n - 2 ≠ 2 * n - 4 := by omega
                          have hr3 : 4 * n - 2 ≠ 2 * n - 3 := by omega
                          have hr4 : 4 * n - 2 ≠ 2 * n - 2 := by omega
                          have hr5 : ¬ (4 * n - 2 < 4 * n - 4) := by omega
                          have hr6 : 4 * n - 2 ≠ 4 * n - 4 := by omega
                          have hr7 : 4 * n - 2 ≠ 4 * n - 3 := by omega
                          have hm_eq : 4 * n - 2 - 1 = 4 * n - 3 := by omega
                          have hm1 : ¬ (4 * n - 3 < 2 * n - 4) := by omega
                          have hm2 : 4 * n - 3 ≠ 2 * n - 4 := by omega
                          have hm3 : 4 * n - 3 ≠ 2 * n - 3 := by omega
                          have hm4 : 4 * n - 3 ≠ 2 * n - 2 := by omega
                          have hm5 : ¬ (4 * n - 3 < 4 * n - 4) := by omega
                          have hm6 : 4 * n - 3 ≠ 4 * n - 4 := by omega
                          have hb1 : ¬ (2 * n - 2 < 2 * n - 4) := by omega
                          have hb2 : 2 * n - 2 ≠ 2 * n - 4 := by omega
                          have hb3 : 2 * n - 2 ≠ 2 * n - 3 := by omega
                          have hc1 : ¬ (2 * n - 3 < 2 * n - 4) := by omega
                          have hc2 : 2 * n - 3 ≠ 2 * n - 4 := by omega
                          simp only [famAPer, hn0', hn2n, hn2n1, hb_eq, hc_eq, hge45, or_true,
                            hr1, hr2, hr3, hr4, hr5, hr6, hr7, hm_eq, hm1, hm2, hm3, hm4, hm5, hm6,
                            hb1, hb2, hb3, hc1, hc2, ↓reduceIte, hp1]
                          constructor <;> apply mex4_eq_of_mem (by omega) <;>
                            first | (simp; done) | (intro u hu; omega)
                        · have heq : r = 4 * n - 1 := by omega
                          subst heq
                          have hn0' : 4 * n - 1 ≠ 0 := by omega
                          have hn2n : ¬ (4 * n - 1 < 2 * n) := by omega
                          have hn2n1 : ¬ (4 * n - 1 < 2 * n + 1) := by omega
                          have hb_eq : 4 * n - 1 - 2 * n = 2 * n - 1 := by omega
                          have hc_eq : 4 * n - 1 - (2 * n + 1) = 2 * n - 2 := by omega
                          have hpb : (2 * n - 1) % 2 = 1 := by omega
                          have hp1 : (4 * n - 1 + 1) % 2 = 0 := by omega
                          have hge45 : 4 * n - 5 ≤ 4 * n - 1 := by omega
                          have hr1 : ¬ (4 * n - 1 < 2 * n - 4) := by omega
                          have hr2 : 4 * n - 1 ≠ 2 * n - 4 := by omega
                          have hr3 : 4 * n - 1 ≠ 2 * n - 3 := by omega
                          have hr4 : 4 * n - 1 ≠ 2 * n - 2 := by omega
                          have hr5 : ¬ (4 * n - 1 < 4 * n - 4) := by omega
                          have hr6 : 4 * n - 1 ≠ 4 * n - 4 := by omega
                          have hr7 : 4 * n - 1 ≠ 4 * n - 3 := by omega
                          have hr8 : 4 * n - 1 ≠ 4 * n - 2 := by omega
                          have hm_eq : 4 * n - 1 - 1 = 4 * n - 2 := by omega
                          have hm1 : ¬ (4 * n - 2 < 2 * n - 4) := by omega
                          have hm2 : 4 * n - 2 ≠ 2 * n - 4 := by omega
                          have hm3 : 4 * n - 2 ≠ 2 * n - 3 := by omega
                          have hm4 : 4 * n - 2 ≠ 2 * n - 2 := by omega
                          have hm5 : ¬ (4 * n - 2 < 4 * n - 4) := by omega
                          have hm6 : 4 * n - 2 ≠ 4 * n - 4 := by omega
                          have hm7 : 4 * n - 2 ≠ 4 * n - 3 := by omega
                          have hb1 : ¬ (2 * n - 1 < 2 * n - 4) := by omega
                          have hb2 : 2 * n - 1 ≠ 2 * n - 4 := by omega
                          have hb3 : 2 * n - 1 ≠ 2 * n - 3 := by omega
                          have hb4 : 2 * n - 1 ≠ 2 * n - 2 := by omega
                          have hb5 : 2 * n - 1 < 4 * n - 4 := by omega
                          have hc1 : ¬ (2 * n - 2 < 2 * n - 4) := by omega
                          have hc2 : 2 * n - 2 ≠ 2 * n - 4 := by omega
                          have hc3 : 2 * n - 2 ≠ 2 * n - 3 := by omega
                          simp only [famAPer, hn0', hn2n, hn2n1, hb_eq, hc_eq, hge45, or_true,
                            hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hm_eq, hm1, hm2, hm3, hm4, hm5, hm6, hm7,
                            hb1, hb2, hb3, hb4, hb5, hc1, hc2, hc3, ↓reduceIte, hpb, hp1]
                          constructor <;> apply mex4_eq_of_mem (by omega) <;>
                            first | (simp; done) | (intro u hu; rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> simp)

private theorem famA_blk3_val {n m : Nat} (_hn : 3 ≤ n) (hlo : 4 * n + 4 ≤ m) (hhi : m ≤ 6 * n + 4) :
    famAG1Closed n m =
      if m < 6 * n + 1 then (m + 1) % 2
      else if m = 6 * n + 1 then 2
      else if m = 6 * n + 2 then 3
      else if m = 6 * n + 3 then 0
      else 4 := by
  unfold famAG1Closed
  have h1 : m ≠ 0 := by omega
  have h2 : m ≠ 1 := by omega
  have h3 : ¬ (m < 2 * n + 1) := by omega
  have h4 : m ≠ 2 * n + 1 := by omega
  have h5 : m ≠ 2 * n + 2 := by omega
  have h6 : ¬ (m < 4 * n + 1) := by omega
  have h7 : m ≠ 4 * n + 1 := by omega
  have h8 : m ≠ 4 * n + 2 := by omega
  have h9 : m ≠ 4 * n + 3 := by omega
  have h10 : ¬ (6 * n + 4 < m) := by omega
  simp only [↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  by_cases hlt : m < 6 * n + 1
  · rw [if_pos hlt, if_pos hlt]
  · rw [if_neg hlt, if_neg hlt]
    by_cases h11 : m = 6 * n + 1
    · rw [if_pos h11, if_pos h11]
    · rw [if_neg h11, if_neg h11]
      by_cases h12 : m = 6 * n + 2
      · rw [if_pos h12, if_pos h12]
      · rw [if_neg h12, if_neg h12]
        by_cases h13 : m = 6 * n + 3
        · rw [if_pos h13, if_pos h13]
        · have h14 : m = 6 * n + 4 := by omega
          rw [if_neg h13, if_neg h13, if_pos h14]

private theorem famA_per1_preds {n k : Nat} (hn : 3 ≤ n) (hlo : 6 * n + 5 ≤ k) (hhi : k < 10 * n + 5) :
    let r := k - (6 * n + 5)
    mex4 [famAG1Closed n (k - 1), famAG1Closed n (k - 2 * n), famAG1Closed n (k - (2 * n + 1)),
          (r + 1) % 2 + 2 * (if r < 2 * n - 5 ∨ 4 * n - 5 ≤ r then 1 else 0)] =
      famAPer n r ∧
    mex4 [famAG1Closed n (k - 1), famAG1Closed n (k - 2 * n), famAG1Closed n (k - (2 * n + 1))] =
      famAPer n r := by
  let r := k - (6 * n + 5)
  have hr : r < 4 * n := by omega
  apply famA_per_fwd1_calc hn hr
  · by_cases h0 : r = 0
    · rw [if_pos h0, show k - 1 = 6 * n + 4 by omega, famA_blk3_val hn (by omega) (by omega)]
      simp
    · rw [if_neg h0, famAG1Closed_per (by omega)]
      rw [show k - 1 - (6 * n + 5) = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · by_cases hlt : r < 2 * n
    · rw [if_pos hlt, famA_blk3_val hn (by omega) (by omega)]
      have heq1 : k - 2 * n < 6 * n + 1 ↔ r + 5 < 2 * n + 1 := by omega
      have heq2 : k - 2 * n = 6 * n + 1 ↔ r + 5 = 2 * n + 1 := by omega
      have heq3 : k - 2 * n = 6 * n + 2 ↔ r + 5 = 2 * n + 2 := by omega
      have heq4 : k - 2 * n = 6 * n + 3 ↔ r + 5 = 2 * n + 3 := by omega
      have hmod : (k - 2 * n + 1) % 2 = (r + 6) % 2 := by omega
      simp only [heq1, heq2, heq3, heq4, hmod]
    · rw [if_neg hlt, famAG1Closed_per (by omega)]
      rw [show k - 2 * n - (6 * n + 5) = r - 2 * n by omega, Nat.mod_eq_of_lt (by omega)]
  · by_cases hlt : r < 2 * n + 1
    · rw [if_pos hlt, famA_blk3_val hn (by omega) (by omega)]
      have heq1 : k - (2 * n + 1) < 6 * n + 1 ↔ r + 4 < 2 * n + 1 := by omega
      have heq2 : k - (2 * n + 1) = 6 * n + 1 ↔ r + 4 = 2 * n + 1 := by omega
      have heq3 : k - (2 * n + 1) = 6 * n + 2 ↔ r + 4 = 2 * n + 2 := by omega
      have heq4 : k - (2 * n + 1) = 6 * n + 3 ↔ r + 4 = 2 * n + 3 := by omega
      have hmod : (k - (2 * n + 1) + 1) % 2 = (r + 5) % 2 := by omega
      simp only [heq1, heq2, heq3, heq4, hmod]
    · rw [if_neg hlt, famAG1Closed_per (by omega)]
      rw [show k - (2 * n + 1) - (6 * n + 5) = r - (2 * n + 1) by omega, Nat.mod_eq_of_lt (by omega)]

private theorem famA_step_per1 {n k : Nat} (hn : 3 ≤ n) (hlo : 6 * n + 5 ≤ k) (hhi : k < 10 * n + 5)
    (ih : ∀ y, y < k → g1 1 (2 * n) (2 * n + 1) y = famAG1Closed n y) :
    g1 1 (2 * n) (2 * n + 1) k = famAG1Closed n k := by
  rw [g1_pos (by omega) (by omega) (by omega) (by omega)]
  unfold wall3Opts
  have h1le : 1 ≤ k := by omega
  have h2le : 2 * n ≤ k := by omega
  have h3le : 2 * n + 1 ≤ k := by omega
  simp only [h1le, h2le, h3le, ↓reduceIte,
    ih (k - 1) (by omega), ih (k - 2 * n) (by omega), ih (k - (2 * n + 1)) (by omega)]
  rw [famA_g0_per hn hlo, famAG1Closed_per hlo]
  rw [Nat.mod_eq_of_lt (by omega : k - (6 * n + 5) < 4 * n)]
  exact (famA_per1_preds hn hlo hhi).1

private theorem famAPer_lt1 {n k : Nat} (hk : k < 2 * n - 4) : famAPer n k = 2 + k % 2 := by
  unfold famAPer; rw [if_pos hk]

private theorem famAPer_2nm4 {n : Nat} (_hn : 3 ≤ n) : famAPer n (2 * n - 4) = 0 := by
  unfold famAPer; split; omega; split; rfl; omega

private theorem famAPer_2nm3 {n : Nat} (hn : 3 ≤ n) : famAPer n (2 * n - 3) = 1 := by
  unfold famAPer; split; omega; split; omega; split; rfl; omega

private theorem famAPer_2nm2 {n : Nat} (hn : 3 ≤ n) : famAPer n (2 * n - 2) = 2 := by
  unfold famAPer; split; omega; split; omega; split; omega; split; rfl; omega

private theorem famAPer_mid {n k : Nat} (hlo : 2 * n - 2 < k) (_hhi : k < 4 * n - 4) :
    famAPer n k = k % 2 := by
  unfold famAPer
  split; omega; split; omega; split; omega; split; omega
  rfl

private theorem famAPer_4nm4 {n : Nat} (hn : 3 ≤ n) : famAPer n (4 * n - 4) = 2 := by
  unfold famAPer
  split; omega; split; omega; split; omega; split; omega; split; omega; split; rfl; omega

private theorem famAPer_4nm3 {n : Nat} (hn : 3 ≤ n) : famAPer n (4 * n - 3) = 3 := by
  unfold famAPer
  split; omega; split; omega; split; omega; split; omega; split; omega; split; omega; split; rfl; omega

private theorem famAPer_4nm2 {n : Nat} (hn : 3 ≤ n) : famAPer n (4 * n - 2) = 0 := by
  unfold famAPer
  split; omega; split; omega; split; omega; split; omega; split; omega; split; omega; split; omega; split; rfl; omega

private theorem famAPer_4nm1 {n : Nat} (hn : 3 ≤ n) : famAPer n (4 * n - 1) = 3 := by
  unfold famAPer
  split; omega; split; omega; split; omega; split; omega; split; omega; split; omega; split; omega; split <;> omega

private theorem famA_per_fwd2_calc {n r : Nat} (hn : 3 ≤ n) (hr : r < 4 * n) :
    let r1 := if r = 0 then 4 * n - 1 else r - 1
    let r2 := if r < 2 * n then r + 2 * n else r - 2 * n
    let r3 := if r < 2 * n + 1 then r + 2 * n - 1 else r - (2 * n + 1)
    mex4 [famAPer n r1, famAPer n r2, famAPer n r3,
          (r + 1) % 2 + 2 * (if r < 2 * n - 5 ∨ 4 * n - 5 ≤ r then 1 else 0)] =
      famAPer n r ∧
    mex4 [famAPer n r1, famAPer n r2, famAPer n r3] = famAPer n r := by
  dsimp only
  by_cases h0 : r = 0
  · subst h0
    have h2n : 0 < 2 * n := by omega
    have h2n1 : 0 < 2 * n + 1 := by omega
    have hcond : 0 < 2 * n - 5 ∨ 4 * n - 5 ≤ 0 := Or.inl (by omega)
    simp only [h2n, h2n1, hcond, ↓reduceIte, Nat.zero_add]
    rw [famAPer_4nm1 hn, famAPer_mid (k := 2 * n) (by omega) (by omega),
        famAPer_mid (k := 2 * n - 1) (by omega) (by omega), famAPer_lt1 (k := 0) (by omega)]
    rw [show (2 * n) % 2 = 0 by omega, show (2 * n - 1) % 2 = 1 by omega]
    decide
  · by_cases h2m1 : r = 2 * n - 1
    · subst h2m1
      have hn0 : 2 * n - 1 ≠ 0 := by omega
      have hb1 : 2 * n - 1 < 2 * n := by omega
      have hc1 : 2 * n - 1 < 2 * n + 1 := by omega
      have hcond : ¬ (2 * n - 1 < 2 * n - 5 ∨ 4 * n - 5 ≤ 2 * n - 1) := by omega
      simp only [hn0, hb1, hc1, hcond, ↓reduceIte]
      rw [show 2 * n - 1 + 2 * n - 1 = 4 * n - 2 by omega,
          show 2 * n - 1 + 2 * n = 4 * n - 1 by omega,
          show 2 * n - 1 - 1 = 2 * n - 2 by omega]
      rw [famAPer_2nm2 hn, famAPer_4nm1 hn, famAPer_4nm2 hn,
          famAPer_mid (k := 2 * n - 1) (by omega) (by omega)]
      rw [show (2 * n - 1) % 2 = 1 by omega, show (2 * n - 1 + 1) % 2 = 0 by omega]
      decide
    · by_cases h2n : r = 2 * n
      · subst h2n
        have hn0 : 2 * n ≠ 0 := by omega
        have hb1 : ¬ (2 * n < 2 * n) := by omega
        have hc1 : 2 * n < 2 * n + 1 := by omega
        have hcond : ¬ (2 * n < 2 * n - 5 ∨ 4 * n - 5 ≤ 2 * n) := by omega
        simp only [hn0, hb1, hc1, hcond, ↓reduceIte]
        rw [show 2 * n - 2 * n = 0 by omega,
            show 2 * n + 2 * n - 1 = 4 * n - 1 by omega]
        rw [famAPer_mid (k := 2 * n - 1) (by omega) (by omega), famAPer_lt1 (k := 0) (by omega),
            famAPer_4nm1 hn, famAPer_mid (k := 2 * n) (by omega) (by omega)]
        rw [show (2 * n - 1) % 2 = 1 by omega, show (2 * n) % 2 = 0 by omega,
            show (2 * n + 1) % 2 = 1 by omega]
        decide
      · apply famA_per_fwd1_calc hn hr
        · rw [if_neg h0, if_neg h0]
        · by_cases hlt : r < 2 * n
          · rw [if_pos hlt, if_pos hlt]
            unfold famAPer
            have hlt1 : ¬ (r + 2 * n < 2 * n - 4) := by omega
            have hne1 : r + 2 * n ≠ 2 * n - 4 := by omega
            have hne2 : r + 2 * n ≠ 2 * n - 3 := by omega
            have hne3 : r + 2 * n ≠ 2 * n - 2 := by omega
            have heq1 : r + 2 * n < 4 * n - 4 ↔ r + 5 < 2 * n + 1 := by omega
            have heq2 : r + 2 * n = 4 * n - 4 ↔ r + 5 = 2 * n + 1 := by omega
            have heq3 : r + 2 * n = 4 * n - 3 ↔ r + 5 = 2 * n + 2 := by omega
            have heq4 : r + 2 * n = 4 * n - 2 ↔ r + 5 = 2 * n + 3 := by omega
            have hmod : (r + 2 * n) % 2 = (r + 6) % 2 := by omega
            simp only [hlt1, hne1, hne2, hne3, heq1, heq2, heq3, heq4, hmod, ↓reduceIte]
            by_cases c1 : r + 5 < 2 * n + 1
            · rw [if_pos c1, if_pos c1]
            · rw [if_neg c1, if_neg c1]
              by_cases c2 : r + 5 = 2 * n + 1
              · rw [if_pos c2, if_pos c2]
              · rw [if_neg c2, if_neg c2]
                by_cases c3 : r + 5 = 2 * n + 2
                · rw [if_pos c3, if_pos c3]
                · rw [if_neg c3, if_neg c3]
                  by_cases c4 : r + 5 = 2 * n + 3
                  · rw [if_pos c4, if_pos c4]
                  · omega
          · rw [if_neg hlt, if_neg hlt]
        · by_cases hlt : r < 2 * n + 1
          · rw [if_pos hlt, if_pos hlt]
            unfold famAPer
            have hlt1 : ¬ (r + 2 * n - 1 < 2 * n - 4) := by omega
            have hne1 : r + 2 * n - 1 ≠ 2 * n - 4 := by omega
            have hne2 : r + 2 * n - 1 ≠ 2 * n - 3 := by omega
            have hne3 : r + 2 * n - 1 ≠ 2 * n - 2 := by omega
            have heq1 : r + 2 * n - 1 < 4 * n - 4 ↔ r + 4 < 2 * n + 1 := by omega
            have heq2 : r + 2 * n - 1 = 4 * n - 4 ↔ r + 4 = 2 * n + 1 := by omega
            have heq3 : r + 2 * n - 1 = 4 * n - 3 ↔ r + 4 = 2 * n + 2 := by omega
            have heq4 : r + 2 * n - 1 = 4 * n - 2 ↔ r + 4 = 2 * n + 3 := by omega
            have hmod : (r + 2 * n - 1) % 2 = (r + 5) % 2 := by omega
            simp only [hlt1, hne1, hne2, hne3, heq1, heq2, heq3, heq4, hmod, ↓reduceIte]
            by_cases c1 : r + 4 < 2 * n + 1
            · rw [if_pos c1, if_pos c1]
            · rw [if_neg c1, if_neg c1]
              by_cases c2 : r + 4 = 2 * n + 1
              · rw [if_pos c2, if_pos c2]
              · rw [if_neg c2, if_neg c2]
                by_cases c3 : r + 4 = 2 * n + 2
                · rw [if_pos c3, if_pos c3]
                · rw [if_neg c3, if_neg c3]
                  by_cases c4 : r + 4 = 2 * n + 3
                  · rw [if_pos c4, if_pos c4]
                  · omega
          · rw [if_neg hlt, if_neg hlt]

private theorem mod_sub_one_eq {m P : Nat} (hP : 0 < P) (hm : P ≤ m) :
    (m - 1) % P = if m % P = 0 then P - 1 else m % P - 1 := by
  have hdm := Nat.div_add_mod m P
  have hmod := Nat.mod_lt m hP
  have hq : 1 ≤ m / P := by
    have h := (mul_le_iff_le_div hP).1 (by rwa [Nat.mul_one])
    exact h
  by_cases hz : m % P = 0
  · rw [if_pos hz]
    have hmle : P ≤ P * (m / P) := by
      have h1 := Nat.mul_le_mul_left P hq
      rwa [Nat.mul_one] at h1
    have hmul : P * (m / P - 1) = P * (m / P) - P := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have heq' : m - 1 = (P - 1) + (P * (m / P) - P) := by
      rw [hz, Nat.add_zero] at hdm; omega
    have heq : m - 1 = (P - 1) + P * (m / P - 1) := by rw [hmul]; exact heq'
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : P - 1 < P)]
  · rw [if_neg hz]
    have heq : m - 1 = (m % P - 1) + P * (m / P) := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : m % P - 1 < P)]

private theorem mod_sub_half_eq {m n : Nat} (hn : 1 ≤ n) (hm : 4 * n ≤ m) :
    (m - 2 * n) % (4 * n) = if m % (4 * n) < 2 * n then m % (4 * n) + 2 * n else m % (4 * n) - 2 * n := by
  have hP : 0 < 4 * n := by omega
  have hdm := Nat.div_add_mod m (4 * n)
  have hmod := Nat.mod_lt m hP
  have hq : 1 ≤ m / (4 * n) := (mul_le_iff_le_div hP).1 (by rwa [Nat.mul_one])
  by_cases hlt : m % (4 * n) < 2 * n
  · rw [if_pos hlt]
    have hmle : 4 * n ≤ 4 * n * (m / (4 * n)) := by
      have h1 := Nat.mul_le_mul_left (4 * n) hq
      rwa [Nat.mul_one] at h1
    have hmul : 4 * n * (m / (4 * n) - 1) = 4 * n * (m / (4 * n)) - 4 * n := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have heq' : m - 2 * n = (m % (4 * n) + 2 * n) + (4 * n * (m / (4 * n)) - 4 * n) := by omega
    have heq : m - 2 * n = (m % (4 * n) + 2 * n) + 4 * n * (m / (4 * n) - 1) := by
      rw [hmul]; exact heq'
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg hlt]
    have heq : m - 2 * n = (m % (4 * n) - 2 * n) + 4 * n * (m / (4 * n)) := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem mod_sub_halfp1_eq {m n : Nat} (hn : 1 ≤ n) (hm : 4 * n ≤ m) :
    (m - (2 * n + 1)) % (4 * n) =
      if m % (4 * n) < 2 * n + 1 then m % (4 * n) + 2 * n - 1 else m % (4 * n) - (2 * n + 1) := by
  have hP : 0 < 4 * n := by omega
  have hdm := Nat.div_add_mod m (4 * n)
  have hmod := Nat.mod_lt m hP
  have hq : 1 ≤ m / (4 * n) := (mul_le_iff_le_div hP).1 (by rwa [Nat.mul_one])
  by_cases hlt : m % (4 * n) < 2 * n + 1
  · rw [if_pos hlt]
    have hmle : 4 * n ≤ 4 * n * (m / (4 * n)) := by
      have h1 := Nat.mul_le_mul_left (4 * n) hq
      rwa [Nat.mul_one] at h1
    have hmul : 4 * n * (m / (4 * n) - 1) = 4 * n * (m / (4 * n)) - 4 * n := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have heq' : m - (2 * n + 1) = (m % (4 * n) + 2 * n - 1) + (4 * n * (m / (4 * n)) - 4 * n) := by
      omega
    have heq : m - (2 * n + 1) = (m % (4 * n) + 2 * n - 1) + 4 * n * (m / (4 * n) - 1) := by
      rw [hmul]; exact heq'
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg hlt]
    have heq : m - (2 * n + 1) = (m % (4 * n) - (2 * n + 1)) + 4 * n * (m / (4 * n)) := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem famA_per2_preds {n k : Nat} (hn : 3 ≤ n) (hlo : 10 * n + 5 ≤ k) :
    let r := (k - (6 * n + 5)) % (4 * n)
    mex4 [famAG1Closed n (k - 1), famAG1Closed n (k - 2 * n), famAG1Closed n (k - (2 * n + 1)),
          (r + 1) % 2 + 2 * (if r < 2 * n - 5 ∨ 4 * n - 5 ≤ r then 1 else 0)] =
      famAPer n r ∧
    mex4 [famAG1Closed n (k - 1), famAG1Closed n (k - 2 * n), famAG1Closed n (k - (2 * n + 1))] =
      famAPer n r := by
  dsimp only
  have hhr : (k - (6 * n + 5)) % (4 * n) < 4 * n := Nat.mod_lt _ (by omega)
  have hm1 : 6 * n + 5 ≤ k - 1 := by omega
  have hm2 : 6 * n + 5 ≤ k - 2 * n := by omega
  have hm3 : 6 * n + 5 ≤ k - (2 * n + 1) := by omega
  rw [famAG1Closed_per hm1, famAG1Closed_per hm2, famAG1Closed_per hm3,
      show k - 1 - (6 * n + 5) = (k - (6 * n + 5)) - 1 by omega,
      show k - 2 * n - (6 * n + 5) = (k - (6 * n + 5)) - 2 * n by omega,
      show k - (2 * n + 1) - (6 * n + 5) = (k - (6 * n + 5)) - (2 * n + 1) by omega,
      mod_sub_one_eq (by omega) (by omega),
      mod_sub_half_eq (by omega) (by omega),
      mod_sub_halfp1_eq (by omega) (by omega)]
  exact famA_per_fwd2_calc hn hhr

private theorem famA_step_per2 {n k : Nat} (hn : 3 ≤ n) (hlo : 10 * n + 5 ≤ k)
    (ih : ∀ y, y < k → g1 1 (2 * n) (2 * n + 1) y = famAG1Closed n y) :
    g1 1 (2 * n) (2 * n + 1) k = famAG1Closed n k := by
  rw [g1_pos (by omega) (by omega) (by omega) (by omega)]
  unfold wall3Opts
  have h1le : 1 ≤ k := by omega
  have h2le : 2 * n ≤ k := by omega
  have h3le : 2 * n + 1 ≤ k := by omega
  simp only [h1le, h2le, h3le, ↓reduceIte,
    ih (k - 1) (by omega), ih (k - 2 * n) (by omega), ih (k - (2 * n + 1)) (by omega)]
  rw [famA_g0_per hn (by omega), famAG1Closed_per (k := k) (by omega)]
  simp only [List.cons_append, List.nil_append]
  exact (famA_per2_preds hn hlo).1

theorem famA_g1_closed {n : Nat} (hn : 3 ≤ n) :
    ∀ k : Nat, g1 1 (2 * n) (2 * n + 1) k = famAG1Closed n k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h0 : k = 0
    · subst h0; rw [g1_zero]; rfl
    · by_cases h1 : k ≤ 2 * n + 2
      · exact famA_step_blk1 hn (by omega) h1 ih
      · by_cases h2 : k ≤ 4 * n + 3
        · exact famA_step_blk2 hn (by omega) h2 ih
        · by_cases h3 : k ≤ 6 * n + 4
          · exact famA_step_blk3 hn (by omega) h3 ih
          · by_cases h4 : k < 10 * n + 5
            · exact famA_step_per1 hn (by omega) h4 ih
            · exact famA_step_per2 hn (by omega) ih

private theorem famAPer_lt_four {n r : Nat} : famAPer n r < 4 := by
  unfold famAPer
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split <;> omega

private theorem famA_per_rev_calc {n r : Nat} (hn : 3 ≤ n) (hr : r < 4 * n) :
    mex4 [famAPer n ((r + 1) % (4 * n)),
          famAPer n ((r + 2 * n) % (4 * n)),
          famAPer n ((r + 2 * n + 1) % (4 * n))] = famAPer n r := by
  by_cases h1 : r < 2 * n - 5
  · rw [Nat.mod_eq_of_lt (by omega : r + 1 < 4 * n),
        Nat.mod_eq_of_lt (by omega : r + 2 * n < 4 * n),
        Nat.mod_eq_of_lt (by omega : r + 2 * n + 1 < 4 * n)]
    rw [famAPer_lt1 (k := r) (by omega), famAPer_lt1 (k := r + 1) (by omega),
        famAPer_mid (k := r + 2 * n) (by omega) (by omega),
        famAPer_mid (k := r + 2 * n + 1) (by omega) (by omega)]
    by_cases hp : r % 2 = 0
    · rw [hp, show (r + 1) % 2 = 1 by omega, show (r + 2 * n) % 2 = 0 by omega,
          show (r + 2 * n + 1) % 2 = 1 by omega]
      decide
    · rw [show r % 2 = 1 by omega, show (r + 1) % 2 = 0 by omega,
          show (r + 2 * n) % 2 = 1 by omega, show (r + 2 * n + 1) % 2 = 0 by omega]
      decide
  · by_cases h2 : r = 2 * n - 5
    · subst h2
      rw [Nat.mod_eq_of_lt (by omega : 2 * n - 5 + 1 < 4 * n),
          Nat.mod_eq_of_lt (by omega : 2 * n - 5 + 2 * n < 4 * n),
          Nat.mod_eq_of_lt (by omega : 2 * n - 5 + 2 * n + 1 < 4 * n)]
      rw [show 2 * n - 5 + 1 = 2 * n - 4 by omega,
          show 2 * n - 5 + 2 * n + 1 = 4 * n - 4 by omega]
      rw [famAPer_lt1 (k := 2 * n - 5) (by omega), famAPer_2nm4 hn,
          famAPer_mid (k := 2 * n - 5 + 2 * n) (by omega) (by omega), famAPer_4nm4 hn]
      rw [show (2 * n - 5) % 2 = 1 by omega, show (2 * n - 5 + 2 * n) % 2 = 1 by omega]
      decide
    · by_cases h3 : r = 2 * n - 4
      · subst h3
        rw [Nat.mod_eq_of_lt (by omega : 2 * n - 4 + 1 < 4 * n),
            Nat.mod_eq_of_lt (by omega : 2 * n - 4 + 2 * n < 4 * n),
            Nat.mod_eq_of_lt (by omega : 2 * n - 4 + 2 * n + 1 < 4 * n)]
        rw [show 2 * n - 4 + 1 = 2 * n - 3 by omega,
            show 2 * n - 4 + 2 * n + 1 = 4 * n - 3 by omega,
            show 2 * n - 4 + 2 * n = 4 * n - 4 by omega]
        rw [famAPer_2nm4 hn, famAPer_2nm3 hn, famAPer_4nm4 hn, famAPer_4nm3 hn]
        decide
      · by_cases h4 : r = 2 * n - 3
        · subst h4
          rw [Nat.mod_eq_of_lt (by omega : 2 * n - 3 + 1 < 4 * n),
              Nat.mod_eq_of_lt (by omega : 2 * n - 3 + 2 * n < 4 * n),
              Nat.mod_eq_of_lt (by omega : 2 * n - 3 + 2 * n + 1 < 4 * n)]
          rw [show 2 * n - 3 + 1 = 2 * n - 2 by omega,
              show 2 * n - 3 + 2 * n + 1 = 4 * n - 2 by omega,
              show 2 * n - 3 + 2 * n = 4 * n - 3 by omega]
          rw [famAPer_2nm3 hn, famAPer_2nm2 hn, famAPer_4nm3 hn, famAPer_4nm2 hn]
          decide
        · by_cases h5 : r = 2 * n - 2
          · subst h5
            rw [Nat.mod_eq_of_lt (by omega : 2 * n - 2 + 1 < 4 * n),
                Nat.mod_eq_of_lt (by omega : 2 * n - 2 + 2 * n < 4 * n),
                Nat.mod_eq_of_lt (by omega : 2 * n - 2 + 2 * n + 1 < 4 * n)]
            rw [show 2 * n - 2 + 2 * n + 1 = 4 * n - 1 by omega,
                show 2 * n - 2 + 2 * n = 4 * n - 2 by omega]
            rw [famAPer_2nm2 hn, famAPer_mid (k := 2 * n - 2 + 1) (by omega) (by omega),
                famAPer_4nm2 hn, famAPer_4nm1 hn]
            rw [show (2 * n - 2 + 1) % 2 = 1 by omega]
            decide
          · by_cases h6 : r = 2 * n - 1
            · subst h6
              rw [Nat.mod_eq_of_lt (by omega : 2 * n - 1 + 1 < 4 * n),
                  Nat.mod_eq_of_lt (by omega : 2 * n - 1 + 2 * n < 4 * n),
                  show 2 * n - 1 + 2 * n + 1 = 0 + 4 * n * 1 by omega,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 0 < 4 * n)]
              rw [show 2 * n - 1 + 1 = 2 * n by omega,
                  show 2 * n - 1 + 2 * n = 4 * n - 1 by omega]
              rw [famAPer_mid (k := 2 * n - 1) (by omega) (by omega),
                  famAPer_mid (k := 2 * n) (by omega) (by omega),
                  famAPer_4nm1 hn, famAPer_lt1 (k := 0) (by omega)]
              rw [show (2 * n - 1) % 2 = 1 by omega, show (2 * n) % 2 = 0 by omega]
              decide
            · by_cases h7 : r < 4 * n - 5
              · rw [Nat.mod_eq_of_lt (by omega : r + 1 < 4 * n),
                    show r + 2 * n + 1 = (r - 2 * n + 1) + 4 * n * 1 by omega,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r - 2 * n + 1 < 4 * n),
                    show r + 2 * n = (r - 2 * n) + 4 * n * 1 by omega,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r - 2 * n < 4 * n)]
                rw [famAPer_mid (k := r) (by omega) (by omega),
                    famAPer_mid (k := r + 1) (by omega) (by omega),
                    famAPer_lt1 (k := r - 2 * n) (by omega),
                    famAPer_lt1 (k := r - 2 * n + 1) (by omega)]
                by_cases hp : r % 2 = 0
                · rw [hp, show (r + 1) % 2 = 1 by omega,
                      show (r - 2 * n) % 2 = 0 by omega, show (r - 2 * n + 1) % 2 = 1 by omega]
                  decide
                · rw [show r % 2 = 1 by omega, show (r + 1) % 2 = 0 by omega,
                      show (r - 2 * n) % 2 = 1 by omega, show (r - 2 * n + 1) % 2 = 0 by omega]
                  decide
              · by_cases h8 : r = 4 * n - 5
                · subst h8
                  rw [Nat.mod_eq_of_lt (by omega : 4 * n - 5 + 1 < 4 * n),
                      show 4 * n - 5 + 2 * n + 1 = (2 * n - 4) + 4 * n * 1 by omega,
                      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n - 4 < 4 * n),
                      show 4 * n - 5 + 2 * n = (2 * n - 5) + 4 * n * 1 by omega,
                      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n - 5 < 4 * n)]
                  rw [show 4 * n - 5 + 1 = 4 * n - 4 by omega]
                  rw [famAPer_mid (k := 4 * n - 5) (by omega) (by omega), famAPer_4nm4 hn,
                      famAPer_lt1 (k := 2 * n - 5) (by omega), famAPer_2nm4 hn]
                  rw [show (4 * n - 5) % 2 = 1 by omega, show (2 * n - 5) % 2 = 1 by omega]
                  decide
                · by_cases h9 : r = 4 * n - 4
                  · subst h9
                    rw [Nat.mod_eq_of_lt (by omega : 4 * n - 4 + 1 < 4 * n),
                        show 4 * n - 4 + 2 * n + 1 = (2 * n - 3) + 4 * n * 1 by omega,
                        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n - 3 < 4 * n),
                        show 4 * n - 4 + 2 * n = (2 * n - 4) + 4 * n * 1 by omega,
                        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n - 4 < 4 * n)]
                    rw [show 4 * n - 4 + 1 = 4 * n - 3 by omega]
                    rw [famAPer_4nm4 hn, famAPer_4nm3 hn, famAPer_2nm4 hn, famAPer_2nm3 hn]
                    decide
                  · by_cases h10 : r = 4 * n - 3
                    · subst h10
                      rw [Nat.mod_eq_of_lt (by omega : 4 * n - 3 + 1 < 4 * n),
                          show 4 * n - 3 + 2 * n + 1 = (2 * n - 2) + 4 * n * 1 by omega,
                          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n - 2 < 4 * n),
                          show 4 * n - 3 + 2 * n = (2 * n - 3) + 4 * n * 1 by omega,
                          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n - 3 < 4 * n)]
                      rw [show 4 * n - 3 + 1 = 4 * n - 2 by omega]
                      rw [famAPer_4nm3 hn, famAPer_4nm2 hn, famAPer_2nm3 hn, famAPer_2nm2 hn]
                      decide
                    · by_cases h11 : r = 4 * n - 2
                      · subst h11
                        rw [Nat.mod_eq_of_lt (by omega : 4 * n - 2 + 1 < 4 * n),
                            show 4 * n - 2 + 2 * n + 1 = (2 * n - 1) + 4 * n * 1 by omega,
                            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n - 1 < 4 * n),
                            show 4 * n - 2 + 2 * n = (2 * n - 2) + 4 * n * 1 by omega,
                            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n - 2 < 4 * n)]
                        rw [show 4 * n - 2 + 1 = 4 * n - 1 by omega]
                        rw [famAPer_4nm2 hn, famAPer_4nm1 hn, famAPer_2nm2 hn,
                            famAPer_mid (k := 2 * n - 1) (by omega) (by omega)]
                        rw [show (2 * n - 1) % 2 = 1 by omega]
                        decide
                      · have heq : r = 4 * n - 1 := by omega
                        subst heq
                        rw [show 4 * n - 1 + 1 = 0 + 4 * n * 1 by omega,
                            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 0 < 4 * n),
                            show 4 * n - 1 + 2 * n + 1 = 2 * n + 4 * n * 1 by omega,
                            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n < 4 * n),
                            show 4 * n - 1 + 2 * n = (2 * n - 1) + 4 * n * 1 by omega,
                            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * n - 1 < 4 * n)]
                        rw [famAPer_4nm1 hn, famAPer_lt1 (k := 0) (by omega),
                            famAPer_mid (k := 2 * n - 1) (by omega) (by omega),
                            famAPer_mid (k := 2 * n) (by omega) (by omega)]
                        rw [show (2 * n - 1) % 2 = 1 by omega, show (2 * n) % 2 = 0 by omega]
                        decide

private theorem mod_add_shift_eq {m s P : Nat} :
    (m + s) % P = (m % P + s) % P := by
  have hdm := Nat.div_add_mod m P
  have heq : m + s = (m % P + s) + P * (m / P) := by omega
  rw [heq, Nat.add_mul_mod_self_left]

theorem famA_conj3 {a n : Nat} (ha : 0 < a) (hn : 3 ≤ n) :
    (∀ x, a * (6 * n + 4) + 1 ≤ x →
      g1 a (2 * n * a) ((2 * n + 1) * a) x < 4) ∧
    (∀ x, a * (6 * n + 4) + 1 ≤ x →
      g1 a (2 * n * a) ((2 * n + 1) * a) x =
        fwdMex3 (g1 a (2 * n * a) ((2 * n + 1) * a)) a (2 * n * a) ((2 * n + 1) * a) x ∧
      g1 a (2 * n * a) ((2 * n + 1) * a) x =
        revMex4 (g1 a (2 * n * a) ((2 * n + 1) * a)) a (2 * n * a) ((2 * n + 1) * a) x ∧
      g1 a (2 * n * a) ((2 * n + 1) * a) (x + 4 * n * a) =
        g1 a (2 * n * a) ((2 * n + 1) * a) x) := by
  have hsplit : ∀ x, g1 a (2 * n * a) ((2 * n + 1) * a) x =
      if x % a = 0 then g1 1 (2 * n) (2 * n + 1) (x / a) else h1 1 (2 * n) (2 * n + 1) (x / a) := by
    intro x
    have h := passNim_residue_split ha (by omega : 0 < 1) (by omega : 0 < 2 * n) (by omega : 0 < 2 * n + 1) x
    rw [Nat.mul_one, Nat.mul_comm a (2 * n), Nat.mul_comm a (2 * n + 1)] at h
    exact h
  have htail : ∀ x, a * (6 * n + 4) + 1 ≤ x →
      g1 a (2 * n * a) ((2 * n + 1) * a) x < 4 ∧
      g1 a (2 * n * a) ((2 * n + 1) * a) x =
        fwdMex3 (g1 a (2 * n * a) ((2 * n + 1) * a)) a (2 * n * a) ((2 * n + 1) * a) x ∧
      g1 a (2 * n * a) ((2 * n + 1) * a) x =
        revMex4 (g1 a (2 * n * a) ((2 * n + 1) * a)) a (2 * n * a) ((2 * n + 1) * a) x ∧
      g1 a (2 * n * a) ((2 * n + 1) * a) (x + 4 * n * a) =
        g1 a (2 * n * a) ((2 * n + 1) * a) x := by
    intro x hx
    rw [hsplit x]
    by_cases hm : x % a = 0
    · have hkge : 6 * n + 5 ≤ x / a := by
        have hdm := Nat.div_add_mod x a
        have hmul_lt : a * (6 * n + 4) < a * (x / a) := by omega
        exact Nat.lt_of_mul_lt_mul_left hmul_lt
      have h1_le : a ≤ x := by
        have := Nat.mul_le_mul_left a (by omega : 1 ≤ 6 * n + 4); rw [Nat.mul_one] at this; omega
      have h2_le : 2 * n * a ≤ x := by
        rw [Nat.mul_comm (2 * n) a]
        have := Nat.mul_le_mul_left a (by omega : 2 * n ≤ 6 * n + 4); omega
      have h3_le : (2 * n + 1) * a ≤ x := by
        rw [Nat.mul_comm (2 * n + 1) a]
        have := Nat.mul_le_mul_left a (by omega : 2 * n + 1 ≤ 6 * n + 4); omega
      have hm1m : (x - a) % a = 0 := by
        have h := sub_mul_mod (a := a) (s := 1) (x := x) (by omega)
        rw [Nat.mul_one] at h; rw [h, hm]
      have hm2m : (x - 2 * n * a) % a = 0 := by
        rw [Nat.mul_comm (2 * n) a]
        rw [sub_mul_mod (a := a) (s := 2 * n) (x := x) (by rw [← Nat.mul_comm (2 * n) a]; exact h2_le), hm]
      have hm3m : (x - (2 * n + 1) * a) % a = 0 := by
        rw [Nat.mul_comm (2 * n + 1) a]
        rw [sub_mul_mod (a := a) (s := 2 * n + 1) (x := x) (by rw [← Nat.mul_comm (2 * n + 1) a]; exact h3_le), hm]
      have hm1p : (x + a) % a = 0 := by
        have h := add_mul_mod_eq a 1 x; rw [Nat.one_mul] at h; rw [h, hm]
      have hm2p : (x + 2 * n * a) % a = 0 := by rw [add_mul_mod_eq, hm]
      have hm3p : (x + (2 * n + 1) * a) % a = 0 := by rw [add_mul_mod_eq, hm]
      have hm4p : (x + 4 * n * a) % a = 0 := by rw [add_mul_mod_eq, hm]
      have hd1m : (x - a) / a = x / a - 1 := by
        have h := sub_mul_div ha (s := 1) (x := x) (by omega); rwa [Nat.mul_one] at h
      have hd2m : (x - 2 * n * a) / a = x / a - 2 * n := by
        rw [Nat.mul_comm (2 * n) a]
        exact sub_mul_div ha (s := 2 * n) (x := x) (by rw [← Nat.mul_comm (2 * n) a]; exact h2_le)
      have hd3m : (x - (2 * n + 1) * a) / a = x / a - (2 * n + 1) := by
        rw [Nat.mul_comm (2 * n + 1) a]
        exact sub_mul_div ha (s := 2 * n + 1) (x := x) (by rw [← Nat.mul_comm (2 * n + 1) a]; exact h3_le)
      have hd1p : (x + a) / a = x / a + 1 := by
        have h := add_mul_div_eq (a := a) (s := 1) (x := x) ha; rwa [Nat.one_mul] at h
      have hd2p : (x + 2 * n * a) / a = x / a + 2 * n := add_mul_div_eq ha
      have hd3p : (x + (2 * n + 1) * a) / a = x / a + (2 * n + 1) := add_mul_div_eq ha
      have hd4p : (x + 4 * n * a) / a = x / a + 4 * n := add_mul_div_eq ha
      rw [if_pos hm, famA_g1_closed hn]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [famAG1Closed_per hkge]; exact famAPer_lt_four
      · unfold fwdMex3
        rw [hsplit (x - a), hsplit (x - 2 * n * a), hsplit (x - (2 * n + 1) * a),
            if_pos hm1m, if_pos hm2m, if_pos hm3m, hd1m, hd2m, hd3m,
            famA_g1_closed hn, famA_g1_closed hn, famA_g1_closed hn, famAG1Closed_per hkge]
        by_cases hlt : x / a < 10 * n + 5
        · have hres := (famA_per1_preds hn hkge hlt).2
          rw [Nat.mod_eq_of_lt (by omega : x / a - (6 * n + 5) < 4 * n)]
          exact hres.symm
        · exact ((famA_per2_preds hn (by omega : 10 * n + 5 ≤ x / a)).2).symm
      · unfold revMex4
        rw [hsplit (x + a), hsplit (x + 2 * n * a), hsplit (x + (2 * n + 1) * a),
            if_pos hm1p, if_pos hm2p, if_pos hm3p, hd1p, hd2p, hd3p,
            famA_g1_closed hn, famA_g1_closed hn, famA_g1_closed hn,
            famAG1Closed_per hkge,
            famAG1Closed_per (by omega : 6 * n + 5 ≤ x / a + 1),
            famAG1Closed_per (by omega : 6 * n + 5 ≤ x / a + 2 * n),
            famAG1Closed_per (by omega : 6 * n + 5 ≤ x / a + (2 * n + 1)),
            show x / a + 1 - (6 * n + 5) = (x / a - (6 * n + 5)) + 1 by omega,
            show x / a + 2 * n - (6 * n + 5) = (x / a - (6 * n + 5)) + 2 * n by omega,
            show x / a + (2 * n + 1) - (6 * n + 5) = (x / a - (6 * n + 5)) + (2 * n + 1) by omega,
            mod_add_shift_eq (m := x / a - (6 * n + 5)) (s := 1) (P := 4 * n),
            mod_add_shift_eq (m := x / a - (6 * n + 5)) (s := 2 * n) (P := 4 * n),
            mod_add_shift_eq (m := x / a - (6 * n + 5)) (s := 2 * n + 1) (P := 4 * n),
            ← Nat.add_assoc ((x / a - (6 * n + 5)) % (4 * n)) (2 * n) 1]
        exact (famA_per_rev_calc hn (Nat.mod_lt _ (by omega))).symm
      · rw [hsplit (x + 4 * n * a), if_pos hm4p, hd4p, famA_g1_closed hn,
            famAG1Closed_per hkge, famAG1Closed_per (by omega : 6 * n + 5 ≤ x / a + 4 * n),
            show x / a + 4 * n - (6 * n + 5) = (x / a - (6 * n + 5)) + 4 * n * 1 by omega,
            Nat.add_mul_mod_self_left]
    · have hkge : 2 * n + 1 ≤ x / a := by
        have hdm := Nat.div_add_mod x a
        have hm_lt := Nat.mod_lt x ha
        have hmul_lt : a * (2 * n + 1) < a * (x / a + 1) := by
          have hle1 : a * (2 * n + 1) ≤ a * (6 * n + 4) := Nat.mul_le_mul_left a (by omega)
          rw [Nat.mul_add a (x / a) 1, Nat.mul_one]
          omega
        have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
        omega
      have h1_le : a ≤ x := by
        have := Nat.mul_le_mul_left a (by omega : 1 ≤ 6 * n + 4); rw [Nat.mul_one] at this; omega
      have h2_le : 2 * n * a ≤ x := by
        rw [Nat.mul_comm (2 * n) a]
        have := Nat.mul_le_mul_left a (by omega : 2 * n ≤ 6 * n + 4); omega
      have h3_le : (2 * n + 1) * a ≤ x := by
        rw [Nat.mul_comm (2 * n + 1) a]
        have := Nat.mul_le_mul_left a (by omega : 2 * n + 1 ≤ 6 * n + 4); omega
      have hm1m : (x - a) % a ≠ 0 := by
        have h := sub_mul_mod (a := a) (s := 1) (x := x) (by omega)
        rw [Nat.mul_one] at h; rw [h]; exact hm
      have hm2m : (x - 2 * n * a) % a ≠ 0 := by
        rw [Nat.mul_comm (2 * n) a, sub_mul_mod (a := a) (s := 2 * n) (x := x)
          (by rw [← Nat.mul_comm (2 * n) a]; exact h2_le)]; exact hm
      have hm3m : (x - (2 * n + 1) * a) % a ≠ 0 := by
        rw [Nat.mul_comm (2 * n + 1) a, sub_mul_mod (a := a) (s := 2 * n + 1) (x := x)
          (by rw [← Nat.mul_comm (2 * n + 1) a]; exact h3_le)]; exact hm
      have hm1p : (x + a) % a ≠ 0 := by
        have h := add_mul_mod_eq a 1 x; rw [Nat.one_mul] at h; rw [h]; exact hm
      have hm2p : (x + 2 * n * a) % a ≠ 0 := by rw [add_mul_mod_eq]; exact hm
      have hm3p : (x + (2 * n + 1) * a) % a ≠ 0 := by rw [add_mul_mod_eq]; exact hm
      have hm4p : (x + 4 * n * a) % a ≠ 0 := by rw [add_mul_mod_eq]; exact hm
      have hd1m : (x - a) / a = x / a - 1 := by
        have h := sub_mul_div ha (s := 1) (x := x) (by omega); rwa [Nat.mul_one] at h
      have hd2m : (x - 2 * n * a) / a = x / a - 2 * n := by
        rw [Nat.mul_comm (2 * n) a]
        exact sub_mul_div ha (s := 2 * n) (x := x) (by rw [← Nat.mul_comm (2 * n) a]; exact h2_le)
      have hd3m : (x - (2 * n + 1) * a) / a = x / a - (2 * n + 1) := by
        rw [Nat.mul_comm (2 * n + 1) a]
        exact sub_mul_div ha (s := 2 * n + 1) (x := x) (by rw [← Nat.mul_comm (2 * n + 1) a]; exact h3_le)
      have hd1p : (x + a) / a = x / a + 1 := by
        have h := add_mul_div_eq (a := a) (s := 1) (x := x) ha; rwa [Nat.one_mul] at h
      have hd2p : (x + 2 * n * a) / a = x / a + 2 * n := add_mul_div_eq ha
      have hd3p : (x + (2 * n + 1) * a) / a = x / a + (2 * n + 1) := add_mul_div_eq ha
      have hd4p : (x + 4 * n * a) / a = x / a + 4 * n := add_mul_div_eq ha
      rw [if_neg hm]
      have hh := famA_h1_conj3 (by omega : 1 ≤ n) hkge
      refine ⟨hh.1, ?_, ?_, ?_⟩
      · unfold fwdMex3
        rw [hsplit (x - a), hsplit (x - 2 * n * a), hsplit (x - (2 * n + 1) * a),
            if_neg hm1m, if_neg hm2m, if_neg hm3m, hd1m, hd2m, hd3m]
        exact hh.2.1
      · unfold revMex4
        rw [hsplit (x + a), hsplit (x + 2 * n * a), hsplit (x + (2 * n + 1) * a),
            if_neg hm1p, if_neg hm2p, if_neg hm3p, hd1p, hd2p, hd3p]
        exact hh.2.2.1
      · rw [hsplit (x + 4 * n * a), if_neg hm4p, hd4p]
        exact hh.2.2.2
  exact ⟨fun x hx => (htail x hx).1, fun x hx => (htail x hx).2⟩

private def g1Step145 (acc : List Nat) (k : Nat) : Nat :=
  if k = 0 then 0
  else
    mex4
      ((((if 1 ≤ k then [listAt acc (k - 1)] else []) ++
         (if 4 ≤ k then [listAt acc (k - 4)] else [])) ++
         (if 5 ≤ k then [listAt acc (k - 5)] else [])) ++
        [k % 2 + 2 * ((k / 4) % 2)])

private def g1Table145 (N : Nat) : List Nat :=
  match N with
  | 0 => []
  | m + 1 =>
    let acc := g1Table145 m
    acc ++ [g1Step145 acc m]

private theorem g1Table145_length (N : Nat) : (g1Table145 N).length = N := by
  induction N with
  | zero => rfl
  | succ m ih =>
    unfold g1Table145
    rw [List.length_append, ih]
    rfl

private theorem g1Table145_listAt (k : Nat) :
    ∀ N, k < N → listAt (g1Table145 N) k = g1 1 4 5 k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro N hkN
    induction N generalizing k with
    | zero => omega
    | succ m ihN =>
      unfold g1Table145
      dsimp only
      have hlen : (g1Table145 m).length = m := g1Table145_length m
      by_cases hlt : k < m
      · rw [listAt_append_lt (by rw [hlen]; exact hlt)]
        exact ihN k ih hlt
      · have hkm : k = m := by omega
        subst hkm
        have happ : listAt (g1Table145 k ++ [g1Step145 (g1Table145 k) k]) (g1Table145 k).length =
            g1Step145 (g1Table145 k) k := listAt_append_eq
        rw [hlen] at happ
        rw [happ]
        unfold g1Step145
        by_cases hk0 : k = 0
        · subst hk0; simp [g1_zero]
        · have hkpos : 0 < k := by omega
          simp only [hk0, ↓reduceIte]
          rw [g1_pos (by omega) (by omega) (by omega) hkpos]
          unfold wall3Opts
          have h1 : (if 1 ≤ k then [listAt (g1Table145 k) (k - 1)] else []) =
              (if 1 ≤ k then [g1 1 4 5 (k - 1)] else []) := by
            by_cases h : 1 ≤ k
            · simp [h, ih (k - 1) (by omega) k (by omega)]
            · simp [h]
          have h4 : (if 4 ≤ k then [listAt (g1Table145 k) (k - 4)] else []) =
              (if 4 ≤ k then [g1 1 4 5 (k - 4)] else []) := by
            by_cases h : 4 ≤ k
            · simp [h, ih (k - 4) (by omega) k (by omega)]
            · simp [h]
          have h5 : (if 5 ≤ k then [listAt (g1Table145 k) (k - 5)] else []) =
              (if 5 ≤ k then [g1 1 4 5 (k - 5)] else []) := by
            by_cases h : 5 ≤ k
            · simp [h, ih (k - 5) (by omega) k (by omega)]
            · simp [h]
          have hg0 := famA_g0_closed (n := 2) (by omega) k
          simp only [show 2 * 2 = 4 by rfl, show 2 * 2 + 1 = 5 by rfl] at hg0
          rw [h1, h4, h5, hg0]

private def tbl145 : List Nat :=
  [0, 2, 1, 0, 1, 4, 0, 2, 3, 0, 1, 3, 0, 1, 3, 0, 1, 2, 4, 2, 3, 0, 1, 0]

private theorem tbl145_spec : g1Table145 24 = tbl145 := by
  decide

private theorem tbl145_eq {k : Nat} (hk : k < 24) :
    g1 1 4 5 k = listAt tbl145 k := by
  rw [← tbl145_spec]
  exact (g1Table145_listAt k 24 hk).symm

/-- Infinite counterexample family to Conjecture 3(a) at omitted case `n = 2` (`{a, 4a, 5a}`,
    evaluated at `x = 18*a > a * (6 * 2 + 4)`):
    `g1 = 4`, violating `< 4`, Eq. (16) (`fwdMex3 = 0`), and Eq. (17) (`revMex4 = 3`). -/
theorem famA_n2_counterexample {a : Nat} (ha : 0 < a) :
    a * 16 + 1 ≤ 18 * a ∧
    g1 a (4 * a) (5 * a) (18 * a) = 4 ∧
    fwdMex3 (g1 a (4 * a) (5 * a)) a (4 * a) (5 * a) (18 * a) = 0 ∧
    revMex4 (g1 a (4 * a) (5 * a)) a (4 * a) (5 * a) (18 * a) = 3 ∧
    ¬ (g1 a (4 * a) (5 * a) (18 * a) < 4) ∧
    g1 a (4 * a) (5 * a) (18 * a) ≠ fwdMex3 (g1 a (4 * a) (5 * a)) a (4 * a) (5 * a) (18 * a) ∧
    g1 a (4 * a) (5 * a) (18 * a) ≠ revMex4 (g1 a (4 * a) (5 * a)) a (4 * a) (5 * a) (18 * a) := by
  have hsplit : ∀ x, g1 a (4 * a) (5 * a) x =
      if x % a = 0 then g1 1 4 5 (x / a) else h1 1 4 5 (x / a) := by
    intro x
    have h := passNim_residue_split ha (by omega : 0 < 1) (by omega : 0 < 4) (by omega : 0 < 5) x
    rw [Nat.mul_one, Nat.mul_comm a 4, Nat.mul_comm a 5] at h
    exact h
  have hval : ∀ m, m < 24 → g1 a (4 * a) (5 * a) (m * a) = listAt tbl145 m := by
    intro m hm
    rw [hsplit (m * a), if_pos (Nat.mul_mod_left m a), Nat.mul_div_left m ha, tbl145_eq hm]
  have h18 : g1 a (4 * a) (5 * a) (18 * a) = 4 := by
    rw [hval 18 (by decide)]; decide
  have h17 : g1 a (4 * a) (5 * a) (18 * a - a) = 2 := by
    rw [show 18 * a - a = 17 * a by omega, hval 17 (by decide)]; decide
  have h14 : g1 a (4 * a) (5 * a) (18 * a - 4 * a) = 3 := by
    rw [show 18 * a - 4 * a = 14 * a by omega, hval 14 (by decide)]; decide
  have h13 : g1 a (4 * a) (5 * a) (18 * a - 5 * a) = 1 := by
    rw [show 18 * a - 5 * a = 13 * a by omega, hval 13 (by decide)]; decide
  have h19 : g1 a (4 * a) (5 * a) (18 * a + a) = 2 := by
    rw [show 18 * a + a = 19 * a by omega, hval 19 (by decide)]; decide
  have h22 : g1 a (4 * a) (5 * a) (18 * a + 4 * a) = 1 := by
    rw [show 18 * a + 4 * a = 22 * a by omega, hval 22 (by decide)]; decide
  have h23 : g1 a (4 * a) (5 * a) (18 * a + 5 * a) = 0 := by
    rw [show 18 * a + 5 * a = 23 * a by omega, hval 23 (by decide)]; decide
  have hfwd : fwdMex3 (g1 a (4 * a) (5 * a)) a (4 * a) (5 * a) (18 * a) = 0 := by
    unfold fwdMex3
    rw [h17, h14, h13]
    decide
  have hrev : revMex4 (g1 a (4 * a) (5 * a)) a (4 * a) (5 * a) (18 * a) = 3 := by
    unfold revMex4
    rw [h19, h22, h23]
    decide
  refine ⟨by omega, h18, hfwd, hrev, ?_, ?_, ?_⟩
  · omega
  · rw [h18, hfwd]; decide
  · rw [h18, hrev]; decide

/-- Global reverse-mex for `g0` on odd-scaled triples `{a, s2*a, s3*a}` (`arXiv:2605.14321`, Eq. (i)). -/
theorem oddMoves_g0_revMex3 {a s2 s3 : Nat} (ha : 0 < a) (hs2 : 1 < s2) (hs3 : s2 < s3)
    (ho2 : s2 % 2 = 1) (ho3 : s3 % 2 = 1) :
    ∀ x : Nat,
      g0 a (s2 * a) (s3 * a) x =
        revMex3 (g0 a (s2 * a) (s3 * a)) a (s2 * a) (s3 * a) x := by
  intro x
  have hd : ∀ y, g0 a (s2 * a) (s3 * a) y = g0 1 s2 s3 (y / a) := by
    intro y
    have h := g0_dilation ha (by omega : 0 < 1) (by omega : 0 < s2) (by omega : 0 < s3) y
    rwa [Nat.mul_one, Nat.mul_comm a s2, Nat.mul_comm a s3] at h
  have h1 : (x + a) / a = x / a + 1 := by
    have h := add_mul_div_eq (a := a) (s := 1) (x := x) ha; rwa [Nat.one_mul] at h
  have h2 : (x + s2 * a) / a = x / a + s2 := add_mul_div_eq ha
  have h3 : (x + s3 * a) / a = x / a + s3 := add_mul_div_eq ha
  unfold revMex3 mex3
  rw [hd x, hd (x + a), hd (x + s2 * a), hd (x + s3 * a), h1, h2, h3,
      oddMoves_g0_closed hs2 hs3 ho2 ho3, oddMoves_g0_closed hs2 hs3 ho2 ho3,
      oddMoves_g0_closed hs2 hs3 ho2 ho3, oddMoves_g0_closed hs2 hs3 ho2 ho3]
  by_cases hp : (x / a) % 2 = 0
  · have hp1 : (x / a + 1) % 2 = 1 := by omega
    have hp2 : (x / a + s2) % 2 = 1 := by omega
    have hp3 : (x / a + s3) % 2 = 1 := by omega
    rw [hp, hp1, hp2, hp3]; decide
  · have ho : (x / a) % 2 = 1 := by omega
    have hp1 : (x / a + 1) % 2 = 0 := by omega
    have hp2 : (x / a + s2) % 2 = 0 := by omega
    have hp3 : (x / a + s3) % 2 = 0 := by omega
    rw [ho, hp1, hp2, hp3]; decide

/-- Exact closed form for `g1` in Family (a) at `n = 1` (`{1, 2, 3}`). -/
theorem famA_n1_g1_closed :
    ∀ k : Nat, g1 1 2 3 k =
      if k = 0 then 0
      else if k = 1 then 2
      else if k = 2 then 1
      else if k = 3 then 4
      else (k + 3) % 4 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [g1_zero]
    | 1 =>
      rw [g1_pos (by omega) (by omega) (by omega) (by omega)]
      unfold wall3Opts
      have h0 := ih 0 (by omega)
      have hg0 := famA_g0_closed (n := 1) (by omega) 1
      simp only [Nat.mul_one] at hg0
      simp only [h0, hg0]
      decide
    | 2 =>
      rw [g1_pos (by omega) (by omega) (by omega) (by omega)]
      unfold wall3Opts
      have h1 := ih 1 (by omega)
      have h0 := ih 0 (by omega)
      have hg0 := famA_g0_closed (n := 1) (by omega) 2
      simp only [Nat.mul_one] at hg0
      simp only [h1, h0, hg0]
      decide
    | 3 =>
      rw [g1_pos (by omega) (by omega) (by omega) (by omega)]
      unfold wall3Opts
      have h2 := ih 2 (by omega)
      have h1 := ih 1 (by omega)
      have h0 := ih 0 (by omega)
      have hg0 := famA_g0_closed (n := 1) (by omega) 3
      simp only [Nat.mul_one] at hg0
      simp only [h2, h1, h0, hg0]
      decide
    | m + 4 =>
      have hkpos : 0 < m + 4 := by omega
      rw [g1_pos (by omega) (by omega) (by omega) hkpos]
      unfold wall3Opts
      have hle1 : 1 ≤ m + 4 := by omega
      have hle2 : 2 ≤ m + 4 := by omega
      have hle3 : 3 ≤ m + 4 := by omega
      have ih1 := ih (m + 3) (by omega)
      have ih2 := ih (m + 2) (by omega)
      have ih3 := ih (m + 1) (by omega)
      have hg0 := famA_g0_closed (n := 1) (by omega) (m + 4)
      simp only [Nat.mul_one] at hg0
      simp only [hle1, hle2, hle3, ↓reduceIte,
        show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, ih1, ih2, ih3, hg0]
      by_cases hm0 : m = 0
      · subst hm0; decide
      · by_cases hm1 : m = 1
        · subst hm1; decide
        · by_cases hm2 : m = 2
          · subst hm2; decide
          · by_cases hm3 : m = 3
            · subst hm3; decide
            · have hm4 : 4 ≤ m := by omega
              have hn0 : m + 4 ≠ 0 := by omega
              have ha1 : m + 3 ≠ 0 ∧ m + 3 ≠ 1 ∧ m + 3 ≠ 2 ∧ m + 3 ≠ 3 := by omega
              have ha2 : m + 2 ≠ 0 ∧ m + 2 ≠ 1 ∧ m + 2 ≠ 2 ∧ m + 2 ≠ 3 := by omega
              have ha3 : m + 1 ≠ 0 ∧ m + 1 ≠ 1 ∧ m + 1 ≠ 2 ∧ m + 1 ≠ 3 := by omega
              have hn1 : m + 4 ≠ 1 := by omega
              have hn2 : m + 4 ≠ 2 := by omega
              have hn3 : m + 4 ≠ 3 := by omega
              simp only [hn0, hn1, hn2, hn3, ha1.1, ha1.2.1, ha1.2.2.1, ha1.2.2.2,
                ha2.1, ha2.2.1, ha2.2.2.1, ha2.2.2.2,
                ha3.1, ha3.2.1, ha3.2.2.1, ha3.2.2.2, ↓reduceIte]
              have hr0 : (m + 3 + 3) % 4 = (m % 4 + 2) % 4 := by omega
              have hr1 : (m + 2 + 3) % 4 = (m % 4 + 1) % 4 := by omega
              have hr2 : (m + 1 + 3) % 4 = m % 4 := by omega
              have hr3 : (m + 4 + 3) % 4 = (m % 4 + 3) % 4 := by omega
              have hmod2 : (m + 4) % 2 = m % 2 := by omega
              rw [hr0, hr1, hr2, hr3, hmod2]
              by_cases hq : ((m + 4) / 2) % 2 = 0
              · rw [hq]
                rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with
                  hmr | hmr | hmr | hmr
                · rw [hmr, show m % 2 = 0 by omega]; decide
                · rw [hmr, show m % 2 = 1 by omega]; decide
                · rw [hmr, show m % 2 = 0 by omega]; decide
                · rw [hmr, show m % 2 = 1 by omega]; decide
              · have hq1 : ((m + 4) / 2) % 2 = 1 := by omega
                rw [hq1]
                rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with
                  hmr | hmr | hmr | hmr
                · rw [hmr, show m % 2 = 0 by omega]; decide
                · rw [hmr, show m % 2 = 1 by omega]; decide
                · rw [hmr, show m % 2 = 0 by omega]; decide
                · rw [hmr, show m % 2 = 1 by omega]; decide

/-- Complete resolution of Conjecture 3(a) at `n = 1` (`{a, 2a, 3a}`) for all `a >= 1`. -/
theorem famA_n1_conj3 {a : Nat} (ha : 0 < a) :
    (∀ x, a * 10 + 1 ≤ x → g1 a (2 * a) (3 * a) x < 4) ∧
    (∀ x, a * 10 + 1 ≤ x →
      g1 a (2 * a) (3 * a) x = fwdMex3 (g1 a (2 * a) (3 * a)) a (2 * a) (3 * a) x ∧
      g1 a (2 * a) (3 * a) x = revMex4 (g1 a (2 * a) (3 * a)) a (2 * a) (3 * a) x ∧
      g1 a (2 * a) (3 * a) (x + 4 * a) = g1 a (2 * a) (3 * a) x) := by
  have hsplit : ∀ x, g1 a (2 * a) (3 * a) x =
      if x % a = 0 then g1 1 2 3 (x / a) else h1 1 2 3 (x / a) := by
    intro x
    have h := passNim_residue_split ha (by omega : 0 < 1) (by omega : 0 < 2) (by omega : 0 < 3) x
    rw [Nat.mul_one, Nat.mul_comm a 2, Nat.mul_comm a 3] at h
    exact h
  have htail : ∀ x, a * 10 + 1 ≤ x →
      g1 a (2 * a) (3 * a) x < 4 ∧
      (g1 a (2 * a) (3 * a) x = fwdMex3 (g1 a (2 * a) (3 * a)) a (2 * a) (3 * a) x ∧
       g1 a (2 * a) (3 * a) x = revMex4 (g1 a (2 * a) (3 * a)) a (2 * a) (3 * a) x ∧
       g1 a (2 * a) (3 * a) (x + 4 * a) = g1 a (2 * a) (3 * a) x) := by
    intro x hx
    rw [hsplit x]
    by_cases hm : x % a = 0
    · have hkge : 11 ≤ x / a := by
        have hdm := Nat.div_add_mod x a
        rw [hm, Nat.add_zero] at hdm
        by_cases hk11 : 11 ≤ x / a
        · exact hk11
        · have hle10 : x / a ≤ 10 := by omega
          have hmul : a * (x / a) ≤ a * 10 := Nat.mul_le_mul_left a hle10
          omega
      have h2_le : 2 * a ≤ x := by
        rw [Nat.mul_comm 2 a]; have := Nat.mul_le_mul_left a (by omega : 2 ≤ 10); omega
      have h3_le : 3 * a ≤ x := by
        rw [Nat.mul_comm 3 a]; have := Nat.mul_le_mul_left a (by omega : 3 ≤ 10); omega
      have hm1m : (x - a) % a = 0 := by
        have h := sub_mul_mod (a := a) (s := 1) (x := x) (by omega)
        rw [Nat.mul_one] at h; rw [h, hm]
      have hm2m : (x - 2 * a) % a = 0 := by
        rw [Nat.mul_comm 2 a, sub_mul_mod (a := a) (s := 2) (x := x) (by rw [← Nat.mul_comm 2 a]; exact h2_le), hm]
      have hm3m : (x - 3 * a) % a = 0 := by
        rw [Nat.mul_comm 3 a, sub_mul_mod (a := a) (s := 3) (x := x) (by rw [← Nat.mul_comm 3 a]; exact h3_le), hm]
      have hm1p : (x + a) % a = 0 := by
        have h := add_mul_mod_eq a 1 x; rw [Nat.one_mul] at h; rw [h, hm]
      have hm2p : (x + 2 * a) % a = 0 := by rw [add_mul_mod_eq, hm]
      have hm3p : (x + 3 * a) % a = 0 := by rw [add_mul_mod_eq, hm]
      have hm4p : (x + 4 * a) % a = 0 := by rw [add_mul_mod_eq, hm]
      have hd1m : (x - a) / a = x / a - 1 := by
        have h := sub_mul_div ha (s := 1) (x := x) (by omega); rwa [Nat.mul_one] at h
      have hd2m : (x - 2 * a) / a = x / a - 2 := by
        rw [Nat.mul_comm 2 a]; exact sub_mul_div ha (s := 2) (x := x) (by rw [← Nat.mul_comm 2 a]; exact h2_le)
      have hd3m : (x - 3 * a) / a = x / a - 3 := by
        rw [Nat.mul_comm 3 a]; exact sub_mul_div ha (s := 3) (x := x) (by rw [← Nat.mul_comm 3 a]; exact h3_le)
      have hd1p : (x + a) / a = x / a + 1 := by
        have h := add_mul_div_eq (a := a) (s := 1) (x := x) ha; rwa [Nat.one_mul] at h
      have hd2p : (x + 2 * a) / a = x / a + 2 := add_mul_div_eq ha
      have hd3p : (x + 3 * a) / a = x / a + 3 := add_mul_div_eq ha
      have hd4p : (x + 4 * a) / a = x / a + 4 := add_mul_div_eq ha
      have hclosed : ∀ y, 4 ≤ y → g1 1 2 3 y = (y + 3) % 4 := by
        intro y hy
        rw [famA_n1_g1_closed]
        have h0 : y ≠ 0 := by omega
        have h1 : y ≠ 1 := by omega
        have h2 : y ≠ 2 := by omega
        have h3 : y ≠ 3 := by omega
        simp only [h0, h1, h2, h3, ↓reduceIte]
      rw [if_pos hm, hclosed (x / a) (by omega)]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · unfold fwdMex3
        rw [hsplit (x - a), hsplit (x - 2 * a), hsplit (x - 3 * a),
            if_pos hm1m, if_pos hm2m, if_pos hm3m, hd1m, hd2m, hd3m,
            hclosed (x / a - 1) (by omega), hclosed (x / a - 2) (by omega), hclosed (x / a - 3) (by omega)]
        rw [show (x / a - 1 + 3) % 4 = ((x / a + 3) % 4 + 3) % 4 by omega,
            show (x / a - 2 + 3) % 4 = ((x / a + 3) % 4 + 2) % 4 by omega,
            show (x / a - 3 + 3) % 4 = ((x / a + 3) % 4 + 1) % 4 by omega]
        rcases (show (x / a + 3) % 4 = 0 ∨ (x / a + 3) % 4 = 1 ∨ (x / a + 3) % 4 = 2 ∨ (x / a + 3) % 4 = 3 by omega) with
          hr | hr | hr | hr <;> rw [hr] <;> decide
      · unfold revMex4
        rw [hsplit (x + a), hsplit (x + 2 * a), hsplit (x + 3 * a),
            if_pos hm1p, if_pos hm2p, if_pos hm3p, hd1p, hd2p, hd3p,
            hclosed (x / a + 1) (by omega), hclosed (x / a + 2) (by omega), hclosed (x / a + 3) (by omega)]
        rw [show (x / a + 1 + 3) % 4 = ((x / a + 3) % 4 + 1) % 4 by omega,
            show (x / a + 2 + 3) % 4 = ((x / a + 3) % 4 + 2) % 4 by omega,
            show (x / a + 3 + 3) % 4 = ((x / a + 3) % 4 + 3) % 4 by omega]
        rcases (show (x / a + 3) % 4 = 0 ∨ (x / a + 3) % 4 = 1 ∨ (x / a + 3) % 4 = 2 ∨ (x / a + 3) % 4 = 3 by omega) with
          hr | hr | hr | hr <;> rw [hr] <;> decide
      · rw [hsplit (x + 4 * a), if_pos hm4p, hd4p, hclosed (x / a + 4) (by omega)]
        omega
    · have hkge : 3 ≤ x / a := by
        have hdm := Nat.div_add_mod x a
        have hm_lt := Nat.mod_lt x ha
        have hmul_lt : a * 3 < a * (x / a + 1) := by
          have hle1 : a * 3 ≤ a * 10 := Nat.mul_le_mul_left a (by omega)
          rw [Nat.mul_add a (x / a) 1, Nat.mul_one]
          omega
        have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
        omega
      have h2_le : 2 * a ≤ x := by
        rw [Nat.mul_comm 2 a]; have := Nat.mul_le_mul_left a (by omega : 2 ≤ 10); omega
      have h3_le : 3 * a ≤ x := by
        rw [Nat.mul_comm 3 a]; have := Nat.mul_le_mul_left a (by omega : 3 ≤ 10); omega
      have hm1m : (x - a) % a ≠ 0 := by
        have h := sub_mul_mod (a := a) (s := 1) (x := x) (by omega)
        rw [Nat.mul_one] at h; rw [h]; exact hm
      have hm2m : (x - 2 * a) % a ≠ 0 := by
        rw [Nat.mul_comm 2 a, sub_mul_mod (a := a) (s := 2) (x := x) (by rw [← Nat.mul_comm 2 a]; exact h2_le)]; exact hm
      have hm3m : (x - 3 * a) % a ≠ 0 := by
        rw [Nat.mul_comm 3 a, sub_mul_mod (a := a) (s := 3) (x := x) (by rw [← Nat.mul_comm 3 a]; exact h3_le)]; exact hm
      have hm1p : (x + a) % a ≠ 0 := by
        have h := add_mul_mod_eq a 1 x; rw [Nat.one_mul] at h; rw [h]; exact hm
      have hm2p : (x + 2 * a) % a ≠ 0 := by rw [add_mul_mod_eq]; exact hm
      have hm3p : (x + 3 * a) % a ≠ 0 := by rw [add_mul_mod_eq]; exact hm
      have hm4p : (x + 4 * a) % a ≠ 0 := by rw [add_mul_mod_eq]; exact hm
      have hd1m : (x - a) / a = x / a - 1 := by
        have h := sub_mul_div ha (s := 1) (x := x) (by omega); rwa [Nat.mul_one] at h
      have hd2m : (x - 2 * a) / a = x / a - 2 := by
        rw [Nat.mul_comm 2 a]; exact sub_mul_div ha (s := 2) (x := x) (by rw [← Nat.mul_comm 2 a]; exact h2_le)
      have hd3m : (x - 3 * a) / a = x / a - 3 := by
        rw [Nat.mul_comm 3 a]; exact sub_mul_div ha (s := 3) (x := x) (by rw [← Nat.mul_comm 3 a]; exact h3_le)
      have hd1p : (x + a) / a = x / a + 1 := by
        have h := add_mul_div_eq (a := a) (s := 1) (x := x) ha; rwa [Nat.one_mul] at h
      have hd2p : (x + 2 * a) / a = x / a + 2 := add_mul_div_eq ha
      have hd3p : (x + 3 * a) / a = x / a + 3 := add_mul_div_eq ha
      have hd4p : (x + 4 * a) / a = x / a + 4 := add_mul_div_eq ha
      rw [if_neg hm]
      have hh := famA_h1_conj3 (n := 1) (by omega) (by omega)
      simp only [Nat.mul_one] at hh
      refine ⟨hh.1, ?_, ?_, ?_⟩
      · unfold fwdMex3
        rw [hsplit (x - a), hsplit (x - 2 * a), hsplit (x - 3 * a),
            if_neg hm1m, if_neg hm2m, if_neg hm3m, hd1m, hd2m, hd3m]
        exact hh.2.1
      · unfold revMex4
        rw [hsplit (x + a), hsplit (x + 2 * a), hsplit (x + 3 * a),
            if_neg hm1p, if_neg hm2p, if_neg hm3p, hd1p, hd2p, hd3p]
        exact hh.2.2.1
      · rw [hsplit (x + 4 * a), if_neg hm4p, hd4p]
        exact hh.2.2.2
  exact ⟨fun x hx => (htail x hx).1, fun x hx => (htail x hx).2⟩

end PassSub
