import Conjectures.LiebOrder7.Defs7

/-!
# Lieb's Permanental Dominance Conjecture (Order 7): Transitive Subgroup Classification

Proves `transitive_subgroup_S7_classify`: EVERY transitive subgroup `H : Subgroup (Equiv.Perm (Fin 7))`
is `S_7`-conjugate to one of the 7 canonical transitive subgroups `canonTrans7 0 .. 6`:
- `0`: `canonC7` (`C_7`, order 7)
- `1`: `canonD7` (`D_7`, order 14)
- `2`: `canonF21` (`F_21`, order 21)
- `3`: `canonAGL17` (`AGL(1,7)`, order 42)
- `4`: `canonPSL27` (`PSL(2,7)`, order 168)
- `5`: `canonA7 = alternatingGroup (Fin 7)` (`A_7`, order 2520)
- `6`: `canonS7 = ⊤` (`S_7`, order 5040)

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

/-! ## 1. Canonical Generators and Transitive Subgroups of `S_7` -/

/-- Standard 7-cycle `x ↦ x + 1 mod 7`. -/
def t7 : Equiv.Perm (Fin 7) := perm7OfFin ⟨(P7.mk 1 2 3 4 5 6 0).lehmer % 5040, by decide⟩

/-- Inversion `x ↦ -x mod 7` (order 2). -/
def m_neg7 : Equiv.Perm (Fin 7) := perm7OfFin ⟨(P7.mk 0 6 5 4 3 2 1).lehmer % 5040, by decide⟩

/-- Scaling `x ↦ 2x mod 7` (order 3). -/
def m_27 : Equiv.Perm (Fin 7) := perm7OfFin ⟨(P7.mk 0 2 4 6 1 3 5).lehmer % 5040, by decide⟩

/-- Scaling `x ↦ 3x mod 7` (order 6). -/
def m_37 : Equiv.Perm (Fin 7) := perm7OfFin ⟨(P7.mk 0 3 6 2 5 1 4).lehmer % 5040, by decide⟩

/-- Fano plane involution `(2 4)(5 6)` generating `PSL(2,7)` with `t7`. -/
def psl_s7 : Equiv.Perm (Fin 7) := perm7OfFin ⟨(P7.mk 0 1 4 3 2 6 5).lehmer % 5040, by decide⟩

/-- Conjugate Fano involution `m_37 * psl_s7 * m_37⁻¹` for the second `PSL(2,7)` containing `t7`. -/
def psl2_s7 : Equiv.Perm (Fin 7) := m_37 * psl_s7 * m_37⁻¹

/-- Standard 3-cycle `(0 1 2)`. -/
def c012_7 : Equiv.Perm (Fin 7) := perm7OfFin ⟨(P7.mk 1 2 0 3 4 5 6).lehmer % 5040, by decide⟩

def canonC7 : Subgroup (Equiv.Perm (Fin 7)) := Subgroup.closure {t7}
def canonD7 : Subgroup (Equiv.Perm (Fin 7)) := Subgroup.closure {t7, m_neg7}
def canonF21 : Subgroup (Equiv.Perm (Fin 7)) := Subgroup.closure {t7, m_27}
def canonAGL17 : Subgroup (Equiv.Perm (Fin 7)) := Subgroup.closure {t7, m_37}
def canonPSL27 : Subgroup (Equiv.Perm (Fin 7)) := Subgroup.closure {t7, psl_s7}
def canonA7 : Subgroup (Equiv.Perm (Fin 7)) := alternatingGroup (Fin 7)
def canonS7 : Subgroup (Equiv.Perm (Fin 7)) := ⊤

/-- The 7 canonical transitive subgroups of `S_7`. -/
def canonTrans7 : Fin 7 → Subgroup (Equiv.Perm (Fin 7))
  | ⟨0, _⟩ => canonC7
  | ⟨1, _⟩ => canonD7
  | ⟨2, _⟩ => canonF21
  | ⟨3, _⟩ => canonAGL17
  | ⟨4, _⟩ => canonPSL27
  | ⟨5, _⟩ => canonA7
  | ⟨6, _⟩ => canonS7

private def t7P7 : P7 := ⟨1, 2, 3, 4, 5, 6, 0⟩
private def m37P7 : P7 := ⟨0, 3, 6, 2, 5, 1, 4⟩
private def pslSP7 : P7 := ⟨0, 1, 4, 3, 2, 6, 5⟩
private def psl2SP7 : P7 := (m37P7.comp pslSP7).comp m37P7.inv
private def c012P7 : P7 := ⟨1, 2, 0, 3, 4, 5, 6⟩

private def p7Pow (p : P7) : ℕ → P7
  | 0 => ⟨0, 1, 2, 3, 4, 5, 6⟩
  | n + 1 => (p7Pow p n).comp p

private lemma p7_t7 : P7.ofPerm t7 = t7P7 := by decide
private lemma p7_t7_inv : P7.ofPerm t7⁻¹ = t7P7.inv := by rw [p7_ofPerm_inv, p7_t7]
private lemma p7_m37 : P7.ofPerm m_37 = m37P7 := by decide
private lemma p7_psl_s7 : P7.ofPerm psl_s7 = pslSP7 := by decide
private lemma p7_psl2_s7 : P7.ofPerm psl2_s7 = psl2SP7 := by
  dsimp only [psl2_s7]
  rw [P7.ofPerm_mul, P7.ofPerm_mul, p7_ofPerm_inv, p7_m37, p7_psl_s7]; rfl
private lemma p7_c012 : P7.ofPerm c012_7 = c012P7 := by decide

private lemma perm_eq_of_p7_eq {σ₁ σ₂ : Equiv.Perm (Fin 7)}
    (h : P7.ofPerm σ₁ = P7.ofPerm σ₂) : σ₁ = σ₂ := by
  apply Equiv.ext; intro i; apply Fin.ext
  rw [← P7.get_ofPerm σ₁ i, ← P7.get_ofPerm σ₂ i, h]

private lemma p7_ofPerm_one : P7.ofPerm (1 : Equiv.Perm (Fin 7)) = ⟨0, 1, 2, 3, 4, 5, 6⟩ := by
  decide

private lemma p7_pow_comp (σ : Equiv.Perm (Fin 7)) : ∀ n : ℕ,
    P7.ofPerm (σ ^ n) = p7Pow (P7.ofPerm σ) n
  | 0 => by rw [pow_zero, p7_ofPerm_one]; rfl
  | n + 1 => by
    rw [pow_succ, P7.ofPerm_mul, p7_pow_comp σ n]; rfl

private lemma conjSubgroup_conjSubgroup (π₁ π₂ : Equiv.Perm (Fin 7))
    (H : Subgroup (Equiv.Perm (Fin 7))) :
    conjSubgroup π₁ (conjSubgroup π₂ H) = conjSubgroup (π₁ * π₂) H := by
  ext x
  simp only [conjSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, by group⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨π₂ * h * π₂⁻¹, ⟨h, hh, rfl⟩, by group⟩

private lemma conjSubgroup_one (H : Subgroup (Equiv.Perm (Fin 7))) :
    conjSubgroup 1 H = H := by
  ext x; simp [conjSubgroup]

/-! ## 2. Conjugating Any 7-Cycle to `t7` -/

private lemma t7_pow7 : t7 ^ 7 = 1 := by decide
private lemma m37_pow6 : m_37 ^ 6 = 1 := by decide

private lemma conj_seven_cycle_to_t7 {g : Equiv.Perm (Fin 7)} (hg : orderOf g = 7) :
    ∃ π : Equiv.Perm (Fin 7), π * g * π⁻¹ = t7 := by
  have hg7 : g ^ 7 = 1 := by simpa [hg] using pow_orderOf_eq_one g
  have hnofix : ∀ x : Fin 7, g x ≠ x := by
    intro x hx
    let S := {y : Fin 7 // y ≠ x}
    have hS : Fintype.card S = 6 := by rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    let τ : Equiv.Perm S :=
      { toFun := fun y => ⟨g y.1, fun h => y.2 (g.injective (h.trans hx.symm))⟩
        invFun := fun y => ⟨g⁻¹ y.1, fun h => y.2 (by
          have h1 := congr_arg g h; simpa [hx] using h1)⟩
        left_inv := fun y => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    have hτ720 : τ ^ 720 = 1 := by
      have hc : Fintype.card (Equiv.Perm S) = 720 := by rw [Fintype.card_perm, hS]; decide
      rw [← hc]; exact pow_card_eq_one (x := τ)
    have hpow_S : ∀ n : ℕ, ∀ y : S, ((τ ^ n) y).1 = (g ^ n) y.1 := by
      intro n
      induction n with
      | zero => intro y; rfl
      | succ n ih =>
        intro y
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        exact congr_arg g (ih y)
    have hg720 : g ^ 720 = 1 := by
      apply Equiv.ext; intro y
      by_cases hy : y = x
      · subst hy
        have hfix : ∀ n : ℕ, (g ^ n) y = y := by
          intro n; induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
        exact hfix 720
      · have h1 := hpow_S 720 ⟨y, hy⟩
        rw [hτ720] at h1
        exact h1.symm
    have hdvd : 7 ∣ 720 := by rw [← hg]; exact orderOf_dvd_of_pow_eq_one hg720
    omega
  have hinj : Function.Injective (fun i : Fin 7 => (g ^ i.1) 0) := by
    intro i j hij
    dsimp only at hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exfalso
      let d := j.1 - i.1
      have hd_pos : 0 < d := by omega
      have hd_lt : d < 7 := by omega
      have hj_eq : j.1 = i.1 + d := by omega
      rw [hj_eq, pow_add, Equiv.Perm.mul_apply] at hij
      have hgd : (g ^ d) 0 = 0 := (g ^ i.1).injective hij.symm
      have hpow_fix : ∀ m : ℕ, ((g ^ d) ^ m) 0 = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hgd]
      have hg0 : g 0 = 0 := by
        interval_cases d
        · exact hgd
        · have h8 : (g ^ 2) ^ 4 = g := by
            rw [← pow_mul, show 2 * 4 = 7 + 1 by norm_num, pow_add, hg7, one_mul, pow_one]
          simpa [h8] using hpow_fix 4
        · have h15 : (g ^ 3) ^ 5 = g := by
            rw [← pow_mul, show 3 * 5 = 7 + 7 + 1 by norm_num, pow_add, pow_add, hg7, one_mul, one_mul, pow_one]
          simpa [h15] using hpow_fix 5
        · have h8 : (g ^ 4) ^ 2 = g := by
            rw [← pow_mul, show 4 * 2 = 7 + 1 by norm_num, pow_add, hg7, one_mul, pow_one]
          simpa [h8] using hpow_fix 2
        · have h15 : (g ^ 5) ^ 3 = g := by
            rw [← pow_mul, show 5 * 3 = 7 + 7 + 1 by norm_num, pow_add, pow_add, hg7, one_mul, one_mul, pow_one]
          simpa [h15] using hpow_fix 3
        · have h36 : (g ^ 6) ^ 6 = g := by
            rw [← pow_mul, show 6 * 6 = 7 * 5 + 1 by norm_num, pow_add, pow_mul, hg7, one_pow, one_mul, pow_one]
          simpa [h36] using hpow_fix 6
      exact hnofix 0 hg0
    · exact Fin.ext heq
    · exfalso
      let d := i.1 - j.1
      have hd_pos : 0 < d := by omega
      have hd_lt : d < 7 := by omega
      have hi_eq : i.1 = j.1 + d := by omega
      rw [hi_eq, pow_add, Equiv.Perm.mul_apply] at hij
      have hgd : (g ^ d) 0 = 0 := (g ^ j.1).injective hij
      have hpow_fix : ∀ m : ℕ, ((g ^ d) ^ m) 0 = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hgd]
      have hg0 : g 0 = 0 := by
        interval_cases d
        · exact hgd
        · have h8 : (g ^ 2) ^ 4 = g := by
            rw [← pow_mul, show 2 * 4 = 7 + 1 by norm_num, pow_add, hg7, one_mul, pow_one]
          simpa [h8] using hpow_fix 4
        · have h15 : (g ^ 3) ^ 5 = g := by
            rw [← pow_mul, show 3 * 5 = 7 + 7 + 1 by norm_num, pow_add, pow_add, hg7, one_mul, one_mul, pow_one]
          simpa [h15] using hpow_fix 5
        · have h8 : (g ^ 4) ^ 2 = g := by
            rw [← pow_mul, show 4 * 2 = 7 + 1 by norm_num, pow_add, hg7, one_mul, pow_one]
          simpa [h8] using hpow_fix 2
        · have h15 : (g ^ 5) ^ 3 = g := by
            rw [← pow_mul, show 5 * 3 = 7 + 7 + 1 by norm_num, pow_add, pow_add, hg7, one_mul, one_mul, pow_one]
          simpa [h15] using hpow_fix 3
        · have h36 : (g ^ 6) ^ 6 = g := by
            rw [← pow_mul, show 6 * 6 = 7 * 5 + 1 by norm_num, pow_add, pow_mul, hg7, one_pow, one_mul, pow_one]
          simpa [h36] using hpow_fix 6
      exact hnofix 0 hg0
  let σ : Equiv.Perm (Fin 7) :=
    Equiv.ofBijective (fun i : Fin 7 => (g ^ i.1) 0) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  refine ⟨σ⁻¹, Equiv.ext fun i => ?_⟩
  change σ.symm (g (σ i)) = t7 i
  have hσi : σ i = (g ^ i.1) 0 := rfl
  have hnxt : g ((g ^ i.1) 0) = (g ^ (i.1 + 1)) 0 := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  rw [hσi, hnxt]
  have ht7_spec : ∀ i : Fin 7, t7 i = ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ := by decide
  rw [ht7_spec i]
  by_cases hi6 : i.1 < 6
  · have hmod : (i.1 + 1) % 7 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hσn : σ ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ = (g ^ (i.1 + 1)) 0 := by
      dsimp [σ]; rw [hmod]
    rw [← hσn, Equiv.symm_apply_apply]
  · have hi6' : i.1 = 6 := by omega
    have h7 : (g ^ (i.1 + 1)) 0 = 0 := by rw [hi6', show 6 + 1 = 7 by rfl, hg7]; rfl
    have h0 : σ ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ = 0 := by
      dsimp [σ]; rw [hi6']; rfl
    rw [h7, ← h0, Equiv.symm_apply_apply]

/-! ## 3. Classification of Subgroups Containing `t7` inside `canonAGL17` -/

private def aglElem (b : Fin 7) (a : Fin 6) : Equiv.Perm (Fin 7) := t7 ^ b.1 * m_37 ^ a.1

private def aglElemP7 (b : Fin 7) (a : Fin 6) : P7 :=
  (p7Pow t7P7 b.1).comp (p7Pow m37P7 a.1)

private lemma p7_aglElem (b : Fin 7) (a : Fin 6) : P7.ofPerm (aglElem b a) = aglElemP7 b a := by
  dsimp only [aglElem, aglElemP7]
  rw [P7.ofPerm_mul, p7_pow_comp, p7_pow_comp, p7_t7, p7_m37]

private lemma t7_pow_mod (n : ℕ) : t7 ^ (n % 7) = t7 ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 7, pow_add, pow_mul, t7_pow7, one_pow, one_mul]

private lemma m37_pow_mod (n : ℕ) : m_37 ^ (n % 6) = m_37 ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, m37_pow6, one_pow, one_mul]

private lemma m37_mul_t7_pow (b : ℕ) : m_37 * t7 ^ b = t7 ^ (3 * b) * m_37 := by
  have h1 : m_37 * t7 = t7 ^ 3 * m_37 := by decide
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, h1, ← mul_assoc, ← pow_add,
      show 3 * b + 3 = 3 * (b + 1) by ring]

private lemma m37_pow_mul_t7_pow (a b : ℕ) : m_37 ^ a * t7 ^ b = t7 ^ (3 ^ a * b) * m_37 ^ a := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_assoc, m37_mul_t7_pow, ← mul_assoc, ih, mul_assoc,
      show m_37 ^ a * m_37 = m_37 ^ (a + 1) by rw [pow_succ],
      show 3 ^ a * (3 * b) = 3 ^ (a + 1) * b by ring]

private lemma agl_mul_closed : ∀ p q : Fin 7 × Fin 6,
    ∃ r : Fin 7 × Fin 6, aglElem p.1 p.2 * aglElem q.1 q.2 = aglElem r.1 r.2 := by
  intro ⟨b1, a1⟩ ⟨b2, a2⟩
  refine ⟨(⟨(b1.1 + 3 ^ a1.1 * b2.1) % 7, Nat.mod_lt _ (by decide)⟩,
           ⟨(a1.1 + a2.1) % 6, Nat.mod_lt _ (by decide)⟩), ?_⟩
  dsimp only [aglElem]
  rw [t7_pow_mod, m37_pow_mod]
  calc t7 ^ b1.1 * m_37 ^ a1.1 * (t7 ^ b2.1 * m_37 ^ a2.1)
      = t7 ^ b1.1 * (m_37 ^ a1.1 * t7 ^ b2.1) * m_37 ^ a2.1 := by group
    _ = t7 ^ b1.1 * (t7 ^ (3 ^ a1.1 * b2.1) * m_37 ^ a1.1) * m_37 ^ a2.1 := by rw [m37_pow_mul_t7_pow]
    _ = (t7 ^ b1.1 * t7 ^ (3 ^ a1.1 * b2.1)) * (m_37 ^ a1.1 * m_37 ^ a2.1) := by group
    _ = t7 ^ (b1.1 + 3 ^ a1.1 * b2.1) * m_37 ^ (a1.1 + a2.1) := by rw [← pow_add, ← pow_add]

private lemma agl_inv_closed : ∀ p : Fin 7 × Fin 6,
    ∃ r : Fin 7 × Fin 6, (aglElem p.1 p.2)⁻¹ = aglElem r.1 r.2 := by
  intro ⟨b, a⟩
  let a0 : ℕ := 6 - a.1
  let b0 : ℕ := 7 - b.1
  let a' : ℕ := a0 % 6
  let b' : ℕ := (3 ^ a0 * b0) % 7
  refine ⟨(⟨b', Nat.mod_lt _ (by decide)⟩, ⟨a', Nat.mod_lt _ (by decide)⟩), ?_⟩
  rw [inv_eq_iff_mul_eq_one]
  dsimp only [aglElem]
  have ha : (m_37 ^ a.1)⁻¹ = m_37 ^ a0 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, show a.1 + a0 = 6 by dsimp [a0]; omega, m37_pow6]
  have hb : (t7 ^ b.1)⁻¹ = t7 ^ b0 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, show b.1 + b0 = 7 by dsimp [b0]; omega, t7_pow7]
  calc (t7 ^ b.1 * m_37 ^ a.1) * (t7 ^ b' * m_37 ^ a')
      = (t7 ^ b.1 * m_37 ^ a.1) * (t7 ^ (3 ^ a0 * b0) * m_37 ^ a0) := by
          dsimp [b', a']; rw [t7_pow_mod, m37_pow_mod]
    _ = (t7 ^ b.1 * m_37 ^ a.1) * (m_37 ^ a0 * t7 ^ b0) := by
          congr 1; exact (m37_pow_mul_t7_pow a0 b0).symm
    _ = (t7 ^ b.1 * m_37 ^ a.1) * (t7 ^ b.1 * m_37 ^ a.1)⁻¹ := by
          rw [mul_inv_rev, ha, hb]
    _ = 1 := mul_inv_cancel _

private lemma mem_canonAGL17_iff (σ : Equiv.Perm (Fin 7)) :
    σ ∈ canonAGL17 ↔ ∃ (b : Fin 7) (a : Fin 6), aglElem b a = σ := by
  let H_agl : Subgroup (Equiv.Perm (Fin 7)) :=
    { carrier := {σ | ∃ (b : Fin 7) (a : Fin 6), aglElem b a = σ}
      one_mem' := ⟨0, 0, by simp [aglElem]⟩
      mul_mem' := by
        rintro _ _ ⟨b1, a1, rfl⟩ ⟨b2, a2, rfl⟩
        rcases agl_mul_closed (b1, a1) (b2, a2) with ⟨⟨b3, a3⟩, h3⟩
        exact ⟨b3, a3, h3.symm⟩
      inv_mem' := by
        rintro _ ⟨b, a, rfl⟩
        rcases agl_inv_closed (b, a) with ⟨⟨b3, a3⟩, h3⟩
        exact ⟨b3, a3, h3.symm⟩ }
  have hle : canonAGL17 ≤ H_agl := by
    rw [canonAGL17, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨1, 0, by simp [aglElem]⟩
    · exact ⟨0, 1, by simp [aglElem]⟩
  constructor
  · intro hσ; exact hle hσ
  · rintro ⟨b, a, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

private lemma classify_le_AGL17 {H : Subgroup (Equiv.Perm (Fin 7))}
    (ht7 : t7 ∈ H) (hle : H ≤ canonAGL17) :
    H = canonC7 ∨ H = canonD7 ∨ H = canonF21 ∨ H = canonAGL17 := by
  have hm3_rels : m_neg7 = m_37 ^ 3 ∧ m_27 = m_37 ^ 2 ∧ m_37 ^ 4 = m_27 ^ 2 ∧
      m_37 ^ 5 = m_neg7 * m_27 ∧ (m_37 ^ 4) ^ 2 = m_37 ^ 2 ∧ (m_37 ^ 5) ^ 5 = m_37 ∧
      m_37 = m_37 ^ 3 * (m_37 ^ 2)⁻¹ := by decide
  by_cases h1 : m_37 ∈ H
  · right; right; right
    refine le_antisymm hle ?_
    rw [canonAGL17, Subgroup.closure_le]
    intro x hx; rcases hx with rfl | rfl <;> assumption
  · by_cases h2 : m_37 ^ 2 ∈ H
    · have h3 : m_37 ^ 3 ∉ H := fun h3 => h1 (by
        rw [hm3_rels.2.2.2.2.2.2]
        exact H.mul_mem h3 (H.inv_mem h2))
      right; right; left
      apply le_antisymm
      · intro σ hσ
        rcases (mem_canonAGL17_iff σ).mp (hle hσ) with ⟨b, a, rfl⟩
        have ha : m_37 ^ a.1 ∈ H := by
          have hb : (t7 ^ b.1)⁻¹ ∈ H := H.inv_mem (H.pow_mem ht7 b.1)
          have hm := H.mul_mem hb hσ
          simpa [aglElem, mul_assoc] using hm
        have hm2 : m_27 ∈ canonF21 := Subgroup.subset_closure (by simp)
        have hma : m_37 ^ a.1 ∈ canonF21 := by
          fin_cases a
          · exact canonF21.one_mem
          · exact absurd ha h1
          · rw [← hm3_rels.2.1]; exact hm2
          · exact absurd ha h3
          · rw [hm3_rels.2.2.1]; exact canonF21.pow_mem hm2 2
          · exfalso
            have hm3 : m_37 ^ 3 ∈ H := by
              have h52 : m_37 ^ 5 * (m_37 ^ 2)⁻¹ = m_37 ^ 3 := by decide
              rw [← h52]; exact H.mul_mem ha (H.inv_mem h2)
            exact h3 hm3
        exact canonF21.mul_mem (canonF21.pow_mem (Subgroup.subset_closure (by simp)) b.1) hma
      · rw [canonF21, Subgroup.closure_le]
        intro x hx; rcases hx with rfl | rfl
        · exact ht7
        · rw [hm3_rels.2.1]; exact h2
    · by_cases h3 : m_37 ^ 3 ∈ H
      · right; left
        apply le_antisymm
        · intro σ hσ
          rcases (mem_canonAGL17_iff σ).mp (hle hσ) with ⟨b, a, rfl⟩
          have ha : m_37 ^ a.1 ∈ H := by
            have hb : (t7 ^ b.1)⁻¹ ∈ H := H.inv_mem (H.pow_mem ht7 b.1)
            have hm := H.mul_mem hb hσ
            simpa [aglElem, mul_assoc] using hm
          have hmn : m_neg7 ∈ canonD7 := Subgroup.subset_closure (by simp)
          have hma : m_37 ^ a.1 ∈ canonD7 := by
            fin_cases a
            · exact canonD7.one_mem
            · exact absurd ha h1
            · exact absurd ha h2
            · rw [← hm3_rels.1]; exact hmn
            · exfalso
              have hm1 : m_37 ∈ H := by
                have h43 : m_37 ^ 4 * (m_37 ^ 3)⁻¹ = m_37 := by decide
                rw [← h43]; exact H.mul_mem ha (H.inv_mem h3)
              exact h1 hm1
            · exfalso
              have hm2 : m_37 ^ 2 ∈ H := by
                have h53 : m_37 ^ 5 * (m_37 ^ 3)⁻¹ = m_37 ^ 2 := by decide
                rw [← h53]; exact H.mul_mem ha (H.inv_mem h3)
              exact h2 hm2
          exact canonD7.mul_mem (canonD7.pow_mem (Subgroup.subset_closure (by simp)) b.1) hma
        · rw [canonD7, Subgroup.closure_le]
          intro x hx; rcases hx with rfl | rfl
          · exact ht7
          · rw [hm3_rels.1]; exact h3
      · left
        apply le_antisymm
        · intro σ hσ
          rcases (mem_canonAGL17_iff σ).mp (hle hσ) with ⟨b, a, rfl⟩
          have ha : m_37 ^ a.1 ∈ H := by
            have hb : (t7 ^ b.1)⁻¹ ∈ H := H.inv_mem (H.pow_mem ht7 b.1)
            have hm := H.mul_mem hb hσ
            simpa [aglElem, mul_assoc] using hm
          have hma : m_37 ^ a.1 ∈ canonC7 := by
            fin_cases a
            · exact canonC7.one_mem
            · exact absurd ha h1
            · exact absurd ha h2
            · exact absurd ha h3
            · exfalso; apply h2; rw [← hm3_rels.2.2.2.2.1]; exact H.pow_mem ha 2
            · exfalso; apply h1; rw [← hm3_rels.2.2.2.2.2.1]; exact H.pow_mem ha 5
          exact canonC7.mul_mem (canonC7.pow_mem (Subgroup.subset_closure (by simp)) b.1) hma
        · rw [canonC7, Subgroup.closure_le]
          intro x hx; rcases hx with rfl; exact ht7

/-! ## 4. Word Evaluators & Proof that `⟨t7, c012_7⟩ = alternatingGroup (Fin 7)` -/

private def evalWord4 (s : Equiv.Perm (Fin 7)) (w : List ℕ) : Equiv.Perm (Fin 7) :=
  w.foldl (fun acc c => acc * (match c with
    | 0 => t7
    | 1 => t7⁻¹
    | 2 => s
    | _ => s⁻¹)) 1

private def evalWord4P7 (sP siP : P7) (w : List ℕ) : P7 :=
  w.foldl (fun acc c => acc.comp (match c with
    | 0 => t7P7
    | 1 => t7P7.inv
    | 2 => sP
    | _ => siP)) ⟨0, 1, 2, 3, 4, 5, 6⟩

private lemma p7_evalWord4 (s : Equiv.Perm (Fin 7)) (w : List ℕ) :
    P7.ofPerm (evalWord4 s w) = evalWord4P7 (P7.ofPerm s) (P7.ofPerm s⁻¹) w := by
  have hgen : ∀ (acc : Equiv.Perm (Fin 7)) (l : List ℕ),
      P7.ofPerm (l.foldl (fun a c => a * (match c with | 0 => t7 | 1 => t7⁻¹ | 2 => s | _ => s⁻¹)) acc) =
      l.foldl (fun a c => a.comp (match c with | 0 => t7P7 | 1 => t7P7.inv | 2 => P7.ofPerm s | _ => P7.ofPerm s⁻¹))
        (P7.ofPerm acc) := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons c tl ih =>
      simp only [List.foldl_cons]
      rw [ih]
      congr 2
      rw [P7.ofPerm_mul]
      congr 1
      rcases c with _ | _ | _ | c
      · exact p7_t7
      · exact p7_t7_inv
      · rfl
      · rfl
  exact hgen 1 w

private lemma evalWord4_mem {H : Subgroup (Equiv.Perm (Fin 7))}
    (ht7 : t7 ∈ H) {s : Equiv.Perm (Fin 7)} (hs : s ∈ H) (w : List ℕ) :
    evalWord4 s w ∈ H := by
  have hgen : ∀ (acc : Equiv.Perm (Fin 7)) (l : List ℕ), acc ∈ H →
      l.foldl (fun a c => a * (match c with | 0 => t7 | 1 => t7⁻¹ | 2 => s | _ => s⁻¹)) acc ∈ H := by
    intro acc l hacc
    induction l generalizing acc with
    | nil => exact hacc
    | cons c tl ih =>
      simp only [List.foldl_cons]
      refine ih _ (H.mul_mem hacc ?_)
      rcases c with _ | _ | _ | c
      · exact ht7
      · exact H.inv_mem ht7
      · exact hs
      · exact H.inv_mem hs
  exact hgen 1 w H.one_mem

/-- Explicit 3-cycle `(a b c)` in `Equiv.Perm (Fin 7)`. -/
private def cyc3 (a b c : Fin 7) : Equiv.Perm (Fin 7) :=
  Equiv.swap a b * Equiv.swap b c

private lemma cyc3_apply_fst {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) :
    cyc3 a b c a = b := by
  simp [cyc3, Equiv.swap_apply_of_ne_of_ne hab hac]

private lemma cyc3_apply_snd {a b c : Fin 7} (_hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 a b c b = c := by
  simp [cyc3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma cyc3_apply_trd {a b c : Fin 7} :
    cyc3 a b c c = a := by
  simp [cyc3]

private lemma cyc3_apply_other {a b c x : Fin 7} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    cyc3 a b c x = x := by
  simp [cyc3, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb hxc]

private lemma cyc3_inv_eq {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 a c b = (cyc3 a b c)⁻¹ := by
  apply Equiv.ext; intro x
  rw [eq_comm, Equiv.Perm.inv_eq_iff_eq]
  change x = (cyc3 a b c) ((cyc3 a c b) x)
  symm
  rcases eq_or_ne x a with rfl | hxa
  · rw [cyc3_apply_fst hac hab, cyc3_apply_trd]
  · rcases eq_or_ne x b with rfl | hxb
    · rw [cyc3_apply_trd, cyc3_apply_fst hab hac]
    · rcases eq_or_ne x c with rfl | hxc
      · rw [cyc3_apply_snd hac hab hbc.symm, cyc3_apply_snd hab hac hbc]
      · rw [cyc3_apply_other hxa hxc hxb, cyc3_apply_other hxa hxb hxc]

private lemma cyc3_zero_jk_mem {H : Subgroup (Equiv.Perm (Fin 7))}
    (ht7 : t7 ∈ H) (hc012 : c012_7 ∈ H) :
    ∀ j k : Fin 7, j ≠ 0 → k ≠ 0 → j ≠ k → cyc3 0 j k ∈ H := by
  have h012 : cyc3 0 1 2 ∈ H := by
    have heq : cyc3 0 1 2 = evalWord4 c012_7 [2] := by decide
    rw [heq]; exact evalWord4_mem ht7 hc012 _
  have h013 : cyc3 0 1 3 ∈ H := by
    have heq : cyc3 0 1 3 = evalWord4 c012_7 [2, 0, 3, 1] := by decide
    rw [heq]; exact evalWord4_mem ht7 hc012 _
  have h014 : cyc3 0 1 4 ∈ H := by
    have heq : cyc3 0 1 4 = evalWord4 c012_7 [2, 0, 0, 2, 1, 3, 1] := by decide
    rw [heq]; exact evalWord4_mem ht7 hc012 _
  have h015 : cyc3 0 1 5 ∈ H := by
    have heq : cyc3 0 1 5 = evalWord4 c012_7 [1, 1, 3, 0, 2, 0] := by decide
    rw [heq]; exact evalWord4_mem ht7 hc012 _
  have h016 : cyc3 0 1 6 ∈ H := by
    have heq : cyc3 0 1 6 = evalWord4 c012_7 [1, 2, 0] := by decide
    rw [heq]; exact evalWord4_mem ht7 hc012 _
  have h01 : ∀ x : Fin 7, x ≠ 0 → x ≠ 1 → cyc3 0 1 x ∈ H := fun x hx0 hx1 => by
    fin_cases x
    · exact absurd rfl hx0
    · exact absurd rfl hx1
    · exact h012
    · exact h013
    · exact h014
    · exact h015
    · exact h016
  intro j k hj0 hk0 hjk
  by_cases hj1 : j = 1
  · subst hj1; exact h01 k hk0 (Ne.symm hjk)
  · by_cases hk1 : k = 1
    · subst hk1
      rw [cyc3_inv_eq (by decide) hj0.symm (Ne.symm hj1)]
      exact H.inv_mem (h01 j hj0 hj1)
    · have hinv0 : (cyc3 0 1 j)⁻¹ 0 = j := by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact cyc3_apply_trd.symm
      have hinv1 : (cyc3 0 1 j)⁻¹ 1 = 0 := by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact (cyc3_apply_fst (by decide) (Ne.symm hj0)).symm
      have hinvj : (cyc3 0 1 j)⁻¹ j = 1 := by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact (cyc3_apply_snd (by decide) (Ne.symm hj0) (Ne.symm hj1)).symm
      have hinvk : (cyc3 0 1 j)⁻¹ k = k := by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact (cyc3_apply_other hk0 hk1 (Ne.symm hjk)).symm
      have hprod : cyc3 0 j k = cyc3 0 1 k * (cyc3 0 1 j)⁻¹ := by
        apply Equiv.ext; intro x
        rcases eq_or_ne x 0 with rfl | hx0
        · rw [cyc3_apply_fst (Ne.symm hj0) (Ne.symm hk0), Equiv.Perm.mul_apply, hinv0,
            cyc3_apply_other hj0 hj1 hjk]
        · rcases eq_or_ne x 1 with rfl | hx1
          · rw [cyc3_apply_other (by decide) (Ne.symm hj1) (Ne.symm hk1), Equiv.Perm.mul_apply, hinv1,
              cyc3_apply_fst (by decide) (Ne.symm hk0)]
          · rcases eq_or_ne x j with rfl | hxj
            · rw [cyc3_apply_snd (Ne.symm hj0) (Ne.symm hk0) hjk, Equiv.Perm.mul_apply, hinvj,
                cyc3_apply_snd (by decide) (Ne.symm hk0) (Ne.symm hk1)]
            · rcases eq_or_ne x k with rfl | hxk
              · rw [cyc3_apply_trd, Equiv.Perm.mul_apply, hinvk, cyc3_apply_trd]
              · rw [cyc3_apply_other hx0 hxj hxk, Equiv.Perm.mul_apply,
                  show (cyc3 0 1 j)⁻¹ x = x from by
                    rw [Equiv.Perm.inv_eq_iff_eq]; exact (cyc3_apply_other hx0 hx1 hxj).symm,
                  cyc3_apply_other hx0 hx1 hxk]
      rw [hprod]; exact H.mul_mem (h01 k hk0 hk1) (H.inv_mem (h01 j hj0 hj1))

private lemma alternating_le_of_t7_c012 {H : Subgroup (Equiv.Perm (Fin 7))}
    (ht7 : t7 ∈ H) (hc012 : c012_7 ∈ H) :
    alternatingGroup (Fin 7) ≤ H := by
  have hfix : ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      ∀ σ ∈ alternatingGroup (Fin 7), (∀ x : Fin 7, k < x.1 → σ x = x) → σ ∈ H := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hle σ hσ hfixk
      by_cases hk0 : k = 0
      · subst hk0
        have heq1 : σ = 1 := by
          have hfix0 : σ 0 = 0 ∧ σ 1 = 1 := by
            have h01 : σ 0 = 0 ∨ σ 0 = 1 := by
              have hlt : (σ 0).1 < 2 := by
                by_contra hgt; push Not at hgt
                have hfx := hfixk (σ 0) (by omega)
                have : σ 0 = 0 := σ.injective hfx
                rw [this] at hgt; revert hgt; decide
              have h0_lt : (σ 0).1 < 2 := hlt
              rcases Nat.lt_succ_iff_lt_or_eq.mp h0_lt with h0v | h1v
              · left; exact Fin.ext (by omega)
              · right; exact Fin.ext h1v
            rcases h01 with h0 | h0
            · refine ⟨h0, ?_⟩
              have hlt1 : (σ 1).1 < 2 := by
                by_contra hgt; push Not at hgt
                have hfx := hfixk (σ 1) (by omega)
                have : σ 1 = 1 := σ.injective hfx
                rw [this] at hgt; revert hgt; decide
              have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
              rw [h0] at hne
              have hval : (σ 1).1 = 1 := by
                have hne_v : (σ 1).1 ≠ 0 := fun h => hne (Fin.ext h)
                omega
              exact Fin.ext hval
            · exfalso
              have hlt1 : (σ 1).1 < 2 := by
                by_contra hgt; push Not at hgt
                have hfx := hfixk (σ 1) (by omega)
                have : σ 1 = 1 := σ.injective hfx
                rw [this] at hgt; revert hgt; decide
              have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
              rw [h0] at hne
              have h1 : σ 1 = 0 := by
                have hne_v : (σ 1).1 ≠ 1 := fun h => hne (Fin.ext h)
                exact Fin.ext (by omega)
              have hsw : σ = Equiv.swap (0 : Fin 7) 1 := by
                apply Equiv.ext; intro x
                by_cases hx0 : x = 0
                · subst hx0; exact h0
                · by_cases hx1 : x = 1
                  · subst hx1; exact h1
                  · have hx0v : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
                    have hx1v : x.1 ≠ 1 := fun h => hx1 (Fin.ext h)
                    rw [hfixk x (by omega), Equiv.swap_apply_of_ne_of_ne hx0 hx1]
              have hsgn := Equiv.Perm.mem_alternatingGroup.mp hσ
              rw [hsw] at hsgn
              exact absurd hsgn (by decide)
          apply Equiv.ext; intro x
          by_cases hx0 : x = 0
          · subst hx0; exact hfix0.1
          · by_cases hx1 : x = 1
            · subst hx1; exact hfix0.2
            · have hx0v : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
              have hx1v : x.1 ≠ 1 := fun h => hx1 (Fin.ext h)
              exact hfixk x (by omega)
        rw [heq1]; exact H.one_mem
      · have hk1 : 1 ≤ k := by omega
        let kF : Fin 7 := ⟨k + 1, by omega⟩
        by_cases hfk : σ kF = kF
        · refine ih hk1 (by omega) σ hσ fun x hx => ?_
          by_cases hxk : x = kF
          · subst hxk; exact hfk
          · have hxv : x.1 ≠ k + 1 := fun h => hxk (Fin.ext h)
            exact hfixk x (by omega)
        · let j : Fin 7 := σ kF
          have hj_lt : j.1 < k + 1 := by
            by_contra hge; push Not at hge
            have hj_ne_v : j.1 ≠ k + 1 := fun h => hfk (Fin.ext h)
            have hfx := hfixk j (by omega)
            exact hfk (σ.injective hfx)
          have hkF_ne0 : kF ≠ 0 := fun h => by
            have := congr_arg Fin.val h; dsimp [kF] at this; omega
          have hkF_ne1 : (1 : Fin 7) ≠ kF := fun h => by
            have := congr_arg Fin.val h; dsimp [kF] at this; omega
          have hτ_mem : (if j = 0 then (cyc3 0 1 kF)⁻¹ else cyc3 0 j kF) ∈ H := by
            split_ifs with hj0
            · exact H.inv_mem (cyc3_zero_jk_mem ht7 hc012 1 kF (by decide) hkF_ne0 hkF_ne1)
            · exact cyc3_zero_jk_mem ht7 hc012 j kF hj0 hkF_ne0 (Fin.ne_of_lt hj_lt)
          let τ := if j = 0 then (cyc3 0 1 kF)⁻¹ else cyc3 0 j kF
          have hτ_j : τ j = kF := by
            dsimp only [τ]
            split_ifs with hj0
            · rw [hj0, Equiv.Perm.inv_eq_iff_eq]
              exact cyc3_apply_trd.symm
            · exact cyc3_apply_snd (Ne.symm hj0) hkF_ne0.symm (Fin.ne_of_lt hj_lt)
          have hτ_gt : ∀ x : Fin 7, k + 1 < x.1 → τ x = x := fun x hx => by
            have hxk : x ≠ kF := Fin.ne_of_gt hx
            have hx0 : x ≠ 0 := Fin.ne_of_gt (by omega)
            have hx1 : x ≠ (1 : Fin 7) := Fin.ne_of_gt (by show (1 : ℕ) < x.1; omega)
            have hxj : x ≠ j := Fin.ne_of_gt (by omega)
            dsimp only [τ]
            split_ifs with hj0
            · rw [Equiv.Perm.inv_eq_iff_eq]
              exact (cyc3_apply_other hx0 hx1 hxk).symm
            · exact cyc3_apply_other hx0 hxj hxk
          have hτ_even : τ ∈ alternatingGroup (Fin 7) := by
            rw [Equiv.Perm.mem_alternatingGroup]
            dsimp only [τ]
            split_ifs with hj0
            · simp [cyc3, hkF_ne1]
            · simp [cyc3, Fin.ne_of_lt (show j < kF from hj_lt), Ne.symm hj0]
          have hprod_mem : τ * σ ∈ H := by
            refine ih hk1 (by omega) (τ * σ) ((alternatingGroup (Fin 7)).mul_mem hτ_even hσ) fun x hx => ?_
            rw [Equiv.Perm.mul_apply]
            by_cases hxk : x = kF
            · subst hxk; exact hτ_j
            · have hxv : x.1 ≠ k + 1 := fun h => hxk (Fin.ext h)
              rw [hfixk x (by omega)]; exact hτ_gt x (by omega)
          have hσ_eq : σ = τ⁻¹ * (τ * σ) := by group
          rw [hσ_eq]; exact H.mul_mem (H.inv_mem hτ_mem) hprod_mem
  intro σ hσ
  exact hfix 6 (by decide) le_rfl σ hσ fun x hx => absurd x.2 (by omega)

/-! ## 5. 720-Entry Point-Stabilizer Table Verification (`Fin 720`) -/

private def lift6to7Fun (τ : Equiv.Perm (Fin 6)) (x : Fin 7) : Fin 7 :=
  if _ : x.1 = 0 then 0 else ⟨(τ ⟨x.1 - 1, by omega⟩).1 + 1, by have := (τ ⟨x.1 - 1, by omega⟩).2; omega⟩

private def lift6to7Inv (τ : Equiv.Perm (Fin 6)) (x : Fin 7) : Fin 7 :=
  if _ : x.1 = 0 then 0 else ⟨(τ⁻¹ ⟨x.1 - 1, by omega⟩).1 + 1, by have := (τ⁻¹ ⟨x.1 - 1, by omega⟩).2; omega⟩

private def lift6to7 (τ : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 7) where
  toFun := lift6to7Fun τ
  invFun := lift6to7Inv τ
  left_inv x := by fin_cases x <;> simp [lift6to7Fun, lift6to7Inv]
  right_inv x := by fin_cases x <;> simp [lift6to7Fun, lift6to7Inv]

private def lift6to7P7 (p : P6) : P7 :=
  ⟨0, p.p0 + 1, p.p1 + 1, p.p2 + 1, p.p3 + 1, p.p4 + 1, p.p5 + 1⟩

private lemma p7_lift6to7 (k : Fin 720) :
    P7.ofPerm (lift6to7 (perm6OfFin k)) = lift6to7P7 (p6OfNat k.1) := by
  apply P7.ext_fin7
  intro i
  rw [P7.get_ofPerm]
  fin_cases i <;> rfl

private lemma exists_lift6to7_of_fix0 {s : Equiv.Perm (Fin 7)} (hs0 : s 0 = 0) :
    ∃ k : Fin 720, lift6to7 (perm6OfFin k) = s := by
  have hs_nz : ∀ i : Fin 6, s ⟨i.1 + 1, by omega⟩ ≠ 0 := fun i h => by
    have := s.injective (h.trans hs0.symm)
    exact absurd (congr_arg Fin.val this) (by dsimp; omega)
  have hsi_nz : ∀ i : Fin 6, s⁻¹ ⟨i.1 + 1, by omega⟩ ≠ 0 := fun i h => by
    have h1 := congr_arg s h
    rw [show s (s⁻¹ ⟨i.1 + 1, by omega⟩) = ⟨i.1 + 1, by omega⟩ from s.apply_symm_apply _, hs0] at h1
    exact absurd (congr_arg Fin.val h1) (by dsimp; omega)
  let τ : Equiv.Perm (Fin 6) :=
    { toFun := fun i => ⟨(s ⟨i.1 + 1, by omega⟩).1 - 1, by
        have hlt := (s ⟨i.1 + 1, by omega⟩).2
        have hne : (s ⟨i.1 + 1, by omega⟩).1 ≠ 0 := fun h0 => hs_nz i (Fin.ext h0)
        omega⟩
      invFun := fun i => ⟨(s⁻¹ ⟨i.1 + 1, by omega⟩).1 - 1, by
        have hlt := (s⁻¹ ⟨i.1 + 1, by omega⟩).2
        have hne : (s⁻¹ ⟨i.1 + 1, by omega⟩).1 ≠ 0 := fun h0 => hsi_nz i (Fin.ext h0)
        omega⟩
      left_inv := fun i => Fin.ext (by
        have hpos : 0 < (s ⟨i.1 + 1, by omega⟩).1 :=
          Nat.pos_of_ne_zero fun h0 => hs_nz i (Fin.ext h0)
        have ha : (⟨(s ⟨i.1 + 1, by omega⟩).1 - 1 + 1, by have := (s ⟨i.1 + 1, by omega⟩).2; omega⟩ : Fin 7) =
            s ⟨i.1 + 1, by omega⟩ := Fin.ext (Nat.sub_add_cancel hpos)
        change (s⁻¹ ⟨(s ⟨i.1 + 1, by omega⟩).1 - 1 + 1, _⟩).1 - 1 = i.1
        rw [ha, show s⁻¹ (s ⟨i.1 + 1, by omega⟩) = ⟨i.1 + 1, by omega⟩ from s.symm_apply_apply _]
        simp)
      right_inv := fun i => Fin.ext (by
        have hpos : 0 < (s⁻¹ ⟨i.1 + 1, by omega⟩).1 :=
          Nat.pos_of_ne_zero fun h0 => hsi_nz i (Fin.ext h0)
        have ha : (⟨(s⁻¹ ⟨i.1 + 1, by omega⟩).1 - 1 + 1, by have := (s⁻¹ ⟨i.1 + 1, by omega⟩).2; omega⟩ : Fin 7) =
            s⁻¹ ⟨i.1 + 1, by omega⟩ := Fin.ext (Nat.sub_add_cancel hpos)
        change (s ⟨(s⁻¹ ⟨i.1 + 1, by omega⟩).1 - 1 + 1, _⟩).1 - 1 = i.1
        rw [ha, show s (s⁻¹ ⟨i.1 + 1, by omega⟩) = ⟨i.1 + 1, by omega⟩ from s.apply_symm_apply _]
        simp) }
  refine ⟨finOfPerm6 τ, Equiv.ext fun x => ?_⟩
  rw [perm6OfFin_finOfPerm6]
  by_cases hx0 : x = 0
  · subst hx0; exact hs0.symm
  · apply Fin.ext
    have hne : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
    have hpos : 0 < (s x).1 :=
      Nat.pos_of_ne_zero fun h0 => hx0 (s.injective ((Fin.ext h0).trans hs0.symm))
    have hx_eq : (⟨x.1 - 1 + 1, by have := x.2; omega⟩ : Fin 7) = x :=
      Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne))
    dsimp [lift6to7, lift6to7Fun]
    rw [if_neg hne]
    change (τ ⟨x.1 - 1, _⟩).1 + 1 = (s x).1
    dsimp [τ]; rw [hx_eq]; exact Nat.sub_add_cancel hpos

private def tbl720Rows : List (List (ℕ × ℕ × List ℕ × List ℕ)) := [
  [
    (0, 0, [], []), (3, 5, [2, 0, 2, 1], []), (3, 3, [1, 2, 0, 2], []), (3, 4, [2], []), (3, 4, [3], []), (3, 3, [2, 0, 2, 0, 2, 0, 2, 0, 0], []),
    (3, 3, [2, 0, 2, 1], []), (3, 0, [0, 0, 2, 0, 0, 0, 2, 0, 0, 2], []), (3, 3, [2], []), (3, 2, [2, 2, 1, 3, 0, 3], []), (3, 6, [2, 1, 3, 0, 0], []), (3, 5, [2, 0, 3, 1, 3], []),
    (3, 3, [3], []), (3, 6, [3, 1, 2, 0, 0], []), (3, 3, [0, 2, 0, 2, 0, 2, 0, 2, 0], []), (3, 2, [3, 1, 3, 0, 2], []), (3, 5, [0, 0, 0, 2, 0, 0, 2], []), (3, 5, [0, 0, 0, 2, 0, 0, 2], []),
    (3, 5, [2, 0, 2, 1, 2, 2], []), (3, 5, [3, 0, 2, 1, 2], []), (3, 2, [2, 1, 2, 0, 3], []), (3, 4, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 5, [0, 0, 0, 3, 0, 0, 3], []), (3, 6, [2, 1, 2, 0, 2, 1, 2, 0, 0], [])
  ],
  [
    (3, 1, [1, 2, 0, 2], []), (3, 1, [0, 0, 0, 2, 1, 1, 1, 2], []), (3, 6, [0, 0, 2, 0, 0, 0, 2, 0, 0, 2], []), (3, 4, [3, 3], []), (3, 4, [2, 2], []), (2, 0, [1, 1, 2, 0, 0, 0, 2], [0, 0, 0, 2, 1, 1, 1, 2, 0]),
    (3, 2, [2], []), (3, 2, [3, 3], []), (3, 1, [2, 2, 1, 3, 0, 3], []), (3, 0, [0, 3], []), (3, 3, [3, 1, 1, 1, 2, 0, 0], []), (3, 6, [1, 2, 1, 2], []),
    (3, 6, [0, 2, 1, 3, 0], []), (3, 6, [1, 2, 2, 1, 2, 2], []), (3, 4, [2, 0, 3, 1, 3], []), (3, 6, [1, 2, 1, 2], []), (3, 5, [1, 2, 1, 1, 1, 3], []), (3, 6, [0, 2, 1, 3, 1, 2, 1, 3], []),
    (3, 6, [0, 3, 3, 1, 2, 0, 2], []), (3, 4, [0, 3, 1, 2, 0, 2, 1, 2], []), (3, 6, [1, 2, 2, 1, 2, 2], []), (3, 5, [3, 0, 0, 2, 0, 0, 3], []), (3, 1, [0, 3, 1, 3, 0, 0, 2], []), (3, 6, [1, 2, 1, 2], [])
  ],
  [
    (3, 2, [3], []), (3, 2, [2, 2], []), (3, 6, [0, 3, 1, 2, 0], []), (3, 6, [0, 2, 2, 1, 3, 0, 3], []), (3, 6, [1, 3, 3, 1, 3, 3], []), (3, 4, [0, 2, 1, 3, 0, 3, 1, 3], []),
    (3, 3, [0, 0, 2, 0, 2, 0, 2, 0, 2], []), (1, 0, [2], [2]), (3, 1, [3, 1, 3, 0, 2], []), (3, 6, [1, 2, 1, 2], []), (3, 3, [0, 3, 1, 3, 0, 3, 1, 2], []), (3, 6, [1, 2, 1, 2], []),
    (3, 4, [0, 0, 0, 2, 0, 0, 2], []), (3, 0, [1, 3, 1, 1, 1, 2], []), (3, 4, [0, 0, 0, 2, 0, 0, 2], []), (3, 1, [0, 3, 1, 2, 1, 3, 1, 2], []), (3, 6, [2, 2, 0], []), (3, 6, [1, 3, 3, 1, 3, 3], []),
    (3, 0, [1, 2, 1, 1, 1, 3], []), (2, 0, [0, 2, 0, 0, 2, 0], [0, 2, 1, 1, 2, 0, 0, 2, 1]), (3, 6, [0, 2, 2, 1, 2, 0, 2], []), (3, 0, [0, 3, 0, 3, 0, 3, 0, 3], []), (3, 2, [0, 3, 0, 3, 3, 1, 1, 3], []), (3, 6, [2, 0, 0, 2, 0, 2, 1], [])
  ],
  [
    (3, 4, [2, 0, 2, 1, 2, 2], []), (3, 3, [2, 1, 1, 1, 3, 0, 0], []), (3, 4, [3, 0, 2, 1, 2], []), (3, 6, [1, 2, 2, 1, 2, 2], []), (3, 5, [1, 3, 1, 1, 1, 2], []), (3, 1, [0, 2, 0, 2, 1, 2, 2], []),
    (3, 1, [2, 1, 2, 0, 3], []), (3, 3, [0, 2, 1, 2, 0, 2, 1, 3], []), (3, 3, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 1, [3, 0, 0, 2, 0, 0, 3], []), (1, 0, [0, 2, 0, 2, 0, 0, 0], [1, 2, 0, 2, 1, 2, 0]), (3, 0, [0, 3, 0, 3, 0, 3, 0, 3], []),
    (3, 4, [0, 0, 0, 3, 0, 0, 3], []), (3, 6, [0, 3, 3, 1, 3, 0, 3], []), (3, 6, [0, 2, 1, 2, 0, 2, 1, 2, 0], []), (3, 6, [1, 2, 1, 2], []), (3, 6, [0, 3, 0, 2, 0, 2, 1, 3], []), (3, 1, [2, 0, 2, 0, 0, 2, 1], []),
    (3, 6, [3, 3, 0], []), (3, 2, [0, 2, 0, 2, 2, 1, 1, 2], []), (3, 6, [0, 2, 0, 3, 0, 3, 1, 2], []), (3, 6, [1, 2, 1, 2], []), (3, 4, [0, 0, 2, 0, 0, 2], []), (3, 6, [3, 0, 3, 0, 3, 0, 3, 0], [])
  ],
  [
    (3, 0, [0, 2], []), (3, 6, [1, 3, 1, 3], []), (3, 6, [1, 3, 1, 3], []), (3, 5, [2, 0, 0, 3, 0, 0, 2], []), (3, 6, [0, 3, 1, 2, 1, 3, 1, 2], []), (3, 6, [1, 3, 1, 3], []),
    (3, 6, [1, 3, 1, 3], []), (3, 6, [1, 3, 1, 3], []), (3, 1, [2, 0, 0, 3, 0, 0, 2], []), (3, 0, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 0, [0, 2, 0, 2, 0, 2, 0, 2], []), (1, 0, [0, 0, 2, 0, 0, 0, 2, 0], [1, 2, 0, 2, 1, 2, 0, 2]),
    (3, 1, [0, 2, 1, 3, 1, 2, 1, 3], []), (3, 0, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 6, [1, 3, 1, 3], []), (2, 0, [0, 0, 2, 1, 1], [1, 1, 2, 0, 0]), (3, 6, [1, 3, 1, 3], []), (3, 3, [3, 3], []),
    (3, 6, [1, 2, 2, 1, 2, 2], []), (3, 6, [3, 0, 0, 3, 0, 3, 1], []), (3, 1, [3, 0, 3, 0, 0, 3, 1], []), (3, 3, [2, 2], []), (3, 6, [2, 0, 2, 0, 2, 0, 2, 0], []), (3, 6, [1, 2, 1, 2], [])
  ],
  [
    (3, 1, [2, 0, 2, 1], []), (3, 4, [0, 0, 0, 2, 1, 1, 1, 2], []), (3, 0, [0, 0, 0, 2, 1, 1, 1, 2], []), (3, 4, [3, 3], []), (3, 4, [2, 2], []), (3, 1, [0, 2, 1, 2, 0, 2, 1, 2], []),
    (3, 5, [0, 0, 2, 0, 0, 0, 2, 0, 0, 2], []), (3, 0, [0, 0, 2, 1, 1, 2], []), (3, 3, [3, 3], []), (3, 1, [3, 0, 2, 1, 1, 2], []), (3, 6, [1, 3, 1, 3, 0, 2, 2], []), (3, 5, [2, 0, 2, 2, 1, 3], []),
    (3, 3, [2, 2], []), (3, 6, [1, 2, 1, 2, 0, 2, 2], []), (2, 0, [0, 2, 1, 1, 1, 2, 0], [0, 0, 2, 1, 1, 1, 2, 0, 0]), (3, 2, [0, 3, 0, 2, 1, 3, 0, 2], []), (3, 4, [1, 2, 1, 2, 0, 0, 0, 2, 0, 2], []), (3, 6, [2, 2, 1, 1, 3, 1, 1, 2], []),
    (3, 1, [2, 0, 3, 1, 1, 3], []), (3, 5, [3, 0, 3, 3, 1, 2], []), (3, 2, [0, 2, 0, 3, 1, 2, 0, 3], []), (1, 0, [0, 0, 2, 1, 1, 1, 2, 0, 0], [0, 2, 1, 1, 1, 2, 0]), (3, 6, [2, 2, 1, 1, 2, 1, 1, 3], []), (3, 2, [2, 1, 2, 0, 2, 0, 0, 2], [])
  ],
  [
    (3, 1, [2], []), (3, 1, [3, 3], []), (3, 1, [3, 3], []), (3, 0, [0, 0, 3, 1, 3, 1, 3], []), (3, 3, [0, 2, 1, 3, 1, 2, 1, 3], []), (3, 1, [3, 3], []),
    (3, 0, [2, 2, 1, 3, 0, 3], []), (3, 4, [2, 1, 1, 2, 0, 3], []), (3, 6, [0, 3], []), (3, 5, [1, 1, 2, 2], []), (3, 3, [0, 0, 2, 1, 3], []), (3, 1, [0, 2, 0, 0, 2, 0, 2], []),
    (3, 6, [3, 0, 3, 1, 2, 2, 0], []), (3, 1, [3, 0, 3, 3, 0, 3], []), (3, 5, [1, 2, 1, 2], []), (3, 2, [0, 0, 2, 0, 0, 0, 2], []), (3, 6, [3, 1, 2, 1, 3, 1, 1], []), (3, 4, [0, 3, 0, 3], []),
    (3, 2, [1, 2, 1, 1, 1, 3], []), (3, 6, [3, 3, 0, 2, 0, 3, 3], []), (3, 1, [3, 0, 3, 3, 0, 3], []), (3, 3, [1, 2, 1, 2], []), (3, 3, [0, 0, 2, 0, 3, 1, 3, 3], []), (1, 0, [1, 3, 0, 0], [0, 0, 2, 1])
  ],
  [
    (3, 6, [0, 0, 2, 1, 3], []), (3, 6, [2, 2, 0, 2, 1, 2, 1], []), (3, 5, [1, 2, 2, 1, 2, 2], []), (3, 4, [3, 0, 3, 3, 0, 3], []), (3, 3, [3, 0, 0, 2, 1], []), (3, 4, [3, 0, 3, 3, 0, 3], []),
    (3, 3, [2, 0, 3, 1, 3], []), (3, 4, [0, 2, 0, 3, 1, 2, 0, 3], []), (3, 5, [1, 2, 1, 2], []), (3, 5, [0, 0, 2, 0, 0, 0, 2], []), (3, 6, [3, 0, 2, 2, 0, 2, 1], []), (3, 6, [3, 1, 1, 2, 0, 0], []),
    (3, 4, [1, 2, 1, 1, 1, 3], []), (3, 3, [0, 2, 0, 3, 0, 2], []), (3, 5, [0, 2, 1, 3, 1, 2, 1, 3], []), (3, 3, [0, 3, 0, 3], []), (3, 3, [2, 1, 3, 0, 0], []), (3, 6, [2, 1, 1, 1, 2, 0, 3], []),
    (0, 2, [], []), (3, 5, [3, 0, 0, 2, 1], []), (3, 3, [1, 3, 0, 0, 2], []), (3, 3, [0, 2, 0, 0, 0, 2, 2], []), (3, 5, [2, 2, 1, 3, 1, 2], []), (3, 5, [0, 2, 0, 2, 1, 2, 2], [])
  ],
  [
    (3, 5, [0, 3, 3, 1, 2, 0, 2], []), (3, 6, [2, 0, 0, 0, 2], []), (3, 3, [0, 3, 1, 2, 0, 2, 1, 2], []), (3, 6, [2, 1, 1, 3, 1], []), (2, 0, [3, 0, 2, 0, 3, 0], [2, 0, 0, 2, 1]), (3, 0, [0, 2, 0, 3, 3, 0, 3], []),
    (3, 5, [1, 2, 2, 1, 2, 2], []), (3, 6, [1, 3, 1, 1, 2], []), (3, 4, [3, 0, 0, 2, 0, 0, 3], []), (3, 2, [1, 2, 1, 2], []), (3, 3, [1, 1, 2, 0, 2], []), (3, 6, [2, 1, 3, 0, 3, 0, 2], []),
    (3, 6, [3, 1, 3, 0, 0, 2, 0], []), (3, 5, [1, 1, 3, 3], []), (3, 5, [1, 2, 1, 2], []), (3, 0, [0, 0, 2, 2, 0, 0, 2, 2], []), (3, 6, [2, 0, 0, 2, 1, 2], []), (3, 1, [3, 1, 2, 1, 2, 2], []),
    (3, 3, [1, 2, 1, 1, 1, 3], []), (3, 6, [2, 2, 1, 2, 2, 1], []), (1, 0, [0, 0, 3, 1, 2, 0], [0, 0, 2, 1, 2]), (3, 3, [2, 2, 0, 0, 2, 1, 3, 1], []), (3, 6, [1, 1, 2, 2, 2, 1, 2], []), (3, 5, [3, 0, 2, 0, 2, 2], [])
  ],
  [
    (3, 3, [0, 2, 1, 3, 0], []), (3, 1, [0, 3, 3, 0, 0, 0, 3], []), (3, 6, [3, 3, 0, 2, 2, 0, 0], []), (3, 4, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 6, [1, 3, 3, 0, 3, 0, 3], []), (3, 3, [3, 0, 2, 0, 0], []),
    (3, 4, [2, 0, 2, 2, 0, 2], []), (3, 6, [1, 1, 1, 2, 1, 2], []), (3, 2, [1, 2, 2, 1, 2, 2], []), (3, 5, [3, 1, 3, 0, 2], []), (3, 1, [1, 2, 1, 1, 3], []), (3, 5, [0, 3, 0, 2, 1, 3, 0, 2], []),
    (3, 1, [1, 3, 0, 0, 2], []), (3, 5, [3, 1, 1, 3], []), (3, 2, [1, 2, 2, 1, 2, 2], []), (3, 5, [3, 1, 2, 2, 0, 2], []), (3, 0, [2, 1, 2, 0, 0, 2, 2], []), (2, 0, [1, 3, 0, 0], [0, 0, 2, 1]),
    (3, 1, [3, 0, 2, 2, 0, 3], []), (3, 6, [2, 0, 0, 0, 3, 0, 0], []), (3, 3, [2, 2, 2, 1, 1, 2, 0], []), (3, 4, [2, 0, 0, 2, 0, 0, 0, 2], []), (3, 3, [0, 0, 3, 0, 2], []), (3, 5, [2, 0, 2, 2, 1, 3], [])
  ],
  [
    (3, 1, [3], []), (3, 1, [2, 2], []), (3, 1, [2, 2], []), (3, 3, [0, 3, 1, 2, 1, 3, 1, 2], []), (3, 0, [0, 0, 2, 1, 2, 1, 2], []), (3, 1, [2, 2], []),
    (3, 6, [0, 0, 3, 1, 2], []), (3, 6, [2, 2, 0, 3, 1, 3, 1], []), (3, 5, [0, 2, 2, 1, 3, 0, 3], []), (3, 3, [0, 3, 1, 2, 0], []), (3, 6, [3, 0, 0, 0, 3], []), (3, 1, [0, 2, 2, 0, 0, 0, 2], []),
    (3, 5, [1, 3, 3, 1, 3, 3], []), (3, 3, [2, 0, 0, 3, 1], []), (3, 3, [0, 2, 1, 3, 0, 3, 1, 3], []), (3, 6, [2, 2, 0, 3, 3, 0, 0], []), (2, 0, [2, 0, 3, 0, 2, 0], [0, 2, 1, 1, 2]), (3, 6, [1, 2, 2, 0, 2, 0, 2], []),
    (3, 4, [2, 0, 2, 2, 0, 2], []), (3, 4, [2, 0, 2, 2, 0, 2], []), (3, 6, [3, 1, 1, 2, 1], []), (3, 4, [0, 3, 0, 3, 0, 3, 0, 3], []), (3, 0, [0, 3, 0, 2, 2, 0, 2], []), (3, 3, [2, 0, 3, 0, 0], [])
  ],
  [
    (3, 1, [0, 2, 0, 2, 0, 2, 0, 2, 0], []), (3, 5, [0, 2, 1, 2, 0, 2, 1, 2], []), (1, 0, [0, 2, 1], [1, 2, 0]), (3, 4, [3, 3], []), (3, 4, [2, 2], []), (3, 6, [0, 2, 0, 2, 1, 2, 1, 2, 0, 2, 0], []),
    (3, 0, [3, 1, 3, 0, 2], []), (3, 0, [3, 1, 2, 2, 0, 2], []), (3, 5, [1, 2, 1, 2], []), (3, 3, [0, 2, 0, 0, 2, 0, 2], []), (3, 5, [0, 2, 0, 0, 0, 2, 2], []), (3, 3, [0, 0, 3, 1, 3, 0], []),
    (3, 2, [0, 3, 1, 3, 0, 3, 1, 2], []), (3, 1, [3, 0, 3, 3, 0, 3], []), (3, 5, [1, 2, 1, 2], []), (3, 6, [0, 0, 0, 3, 1, 3], []), (3, 5, [1, 3, 3, 1, 3, 3], []), (3, 4, [0, 3, 0, 3], []),
    (3, 6, [2, 2, 0, 3, 0, 2, 2], []), (3, 6, [0, 2, 0, 0, 0, 3, 0], []), (3, 3, [1, 1, 1, 3, 1, 3], []), (3, 3, [1, 2, 1, 2], []), (3, 1, [1, 3, 0, 0, 0, 2], []), (3, 3, [1, 1, 3, 1, 3, 1], [])
  ],
  [
    (3, 3, [0, 0, 0, 2, 0, 0, 2], []), (3, 0, [1, 2, 0, 2, 0, 0, 0, 2, 1, 2], []), (3, 6, [1, 3, 1, 1, 1, 2], []), (3, 6, [2, 1, 1, 1, 3, 0, 0], []), (1, 0, [0, 2, 1, 3, 0, 0], [2, 1, 2, 0]), (3, 6, [1, 3, 3, 1, 3, 3], []),
    (3, 3, [0, 0, 0, 2, 0, 0, 2], []), (3, 6, [2, 1, 1, 3, 1, 1, 2, 2], []), (3, 0, [0, 3, 1, 2, 1, 3, 1, 2], []), (3, 2, [0, 3, 0, 3], []), (3, 5, [1, 2, 0, 2, 0, 2, 2], []), (3, 2, [0, 3, 0, 3], []),
    (3, 6, [0, 2, 2], []), (3, 1, [0, 3, 1, 2, 0], []), (3, 5, [1, 3, 3, 1, 3, 3], []), (3, 6, [3, 0, 2, 1, 1, 1, 2], []), (3, 6, [1, 2, 1], []), (3, 6, [2, 0, 0, 3, 1, 2, 2], []),
    (3, 1, [1, 2, 1, 1, 1, 3], []), (3, 2, [0, 2, 0, 2, 1, 3], []), (3, 4, [2, 0, 2, 2, 0, 2], []), (3, 3, [1, 3, 3, 1, 3, 3], []), (3, 0, [0, 0, 3, 0, 0, 3], []), (2, 0, [0, 0, 2, 0, 2, 0], [1, 2, 1, 1, 1, 2])
  ],
  [
    (3, 6, [1, 2, 1, 1, 1, 3], []), (1, 0, [0, 3, 1, 2, 0, 0], [1, 2, 0, 2]), (2, 0, [2, 1, 1, 2, 1, 1], [2, 1, 1, 2, 0, 0, 2]), (3, 1, [1, 2, 0, 2, 1], []), (3, 3, [0, 0, 2, 1, 2, 0], []), (3, 0, [1, 3, 1, 1, 2], []),
    (3, 5, [0, 2, 2, 1, 2, 0, 2], []), (3, 6, [0, 3, 0, 3, 3, 0, 2], []), (3, 6, [0, 3, 0, 3, 0, 3, 0, 3], []), (3, 6, [2, 2, 1, 2, 1, 1, 2], []), (3, 4, [1, 2, 1, 1, 3], []), (3, 0, [2, 2, 0, 2, 0, 3], []),
    (3, 1, [0, 3, 0, 3, 3, 1, 1, 3], []), (3, 6, [2, 1, 2, 0, 0, 2], []), (3, 5, [2, 0, 0, 2, 0, 2, 1], []), (3, 4, [2, 2, 1, 2, 1, 3], []), (3, 0, [0, 0, 3, 0, 0, 3], []), (3, 3, [0, 0, 2, 2, 0, 2, 2, 0], []),
    (3, 5, [2, 1, 3, 1, 2], []), (3, 6, [0, 0, 2, 0, 2, 1, 2, 2], []), (3, 5, [2, 1, 2, 2, 0, 2, 1], []), (3, 4, [2, 0, 3, 0, 2], []), (3, 6, [2, 0, 2, 1, 1, 3, 0, 0], []), (3, 4, [0, 0, 3, 0, 0, 3], [])
  ],
  [
    (3, 6, [3, 1, 1, 1, 2, 0, 0], []), (3, 6, [1, 2, 2, 1, 2, 2], []), (3, 1, [1, 3, 0, 3, 1], []), (1, 0, [2, 1, 2, 0, 0, 0], [2, 1, 2, 0, 2]), (3, 0, [1, 2, 1, 1, 3], []), (3, 6, [2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0], []),
    (3, 4, [0, 0, 2, 2, 1, 2, 0, 3], []), (3, 3, [1, 3, 0, 0, 0, 2], []), (3, 3, [1, 2, 1, 1, 3], []), (3, 0, [0, 3, 1, 3, 0, 3, 1, 2], []), (0, 1, [], []), (3, 4, [1, 3, 0, 0, 0, 2], []),
    (2, 0, [2, 0, 0, 3, 0, 0], [1, 1, 2, 0, 0, 2]), (3, 6, [2, 0, 0, 3, 1], []), (3, 5, [0, 2, 0, 3, 1, 3, 3], []), (3, 6, [3, 0, 3, 3, 0, 3], []), (3, 3, [1, 1, 2, 2, 0, 0, 2], []), (3, 2, [1, 1, 2, 1, 1, 2], []),
    (3, 1, [3, 0, 3, 3, 1, 3, 1], []), (3, 6, [3, 1, 3, 0, 3], []), (3, 3, [3, 0, 0, 0, 2, 1], []), (3, 3, [0, 0, 2, 0, 0, 0, 3], []), (3, 0, [0, 0, 3, 0, 0, 3], []), (3, 5, [0, 3, 1, 3, 3, 1, 3], [])
  ],
  [
    (3, 3, [2, 0, 2, 1, 2, 2], []), (3, 4, [3, 1, 1, 3, 0, 2], []), (3, 6, [2, 0, 2, 1, 3, 3, 0], []), (3, 2, [1, 3, 1, 1, 1, 2], []), (3, 1, [2, 0, 2, 2, 0, 2], []), (3, 6, [2, 2, 0, 3, 0, 2, 2], []),
    (3, 3, [3, 0, 2, 1, 2], []), (3, 4, [0, 3, 0, 2, 1, 3, 0, 2], []), (3, 5, [1, 2, 2, 1, 2, 2], []), (3, 4, [3, 0, 3, 3, 0, 3], []), (3, 6, [1, 2, 1, 1, 3], []), (3, 6, [1, 1, 1, 3, 1, 3], []),
    (3, 4, [1, 3, 1, 1, 1, 2], []), (0, 4, [], []), (3, 6, [2, 0, 2, 1, 2, 2, 0], []), (3, 1, [1, 2, 0, 0, 3], []), (3, 3, [1, 3, 1, 1, 1, 2], []), (3, 1, [2, 0, 2, 2, 0, 2], []),
    (3, 3, [0, 3, 0, 2, 0, 3], []), (3, 5, [2, 0, 0, 3, 1], []), (3, 5, [1, 1, 2, 2], []), (3, 5, [2, 1, 1, 2], []), (3, 6, [2, 0, 3, 0, 2, 1], []), (3, 6, [3, 0, 0, 0, 2, 0, 0], [])
  ],
  [
    (3, 0, [2, 1, 2, 0, 3], []), (3, 0, [2, 1, 3, 3, 0, 3], []), (3, 2, [0, 2, 1, 2, 0, 2, 1, 3], []), (3, 6, [3, 3, 0, 2, 0, 3, 3], []), (3, 1, [2, 0, 2, 2, 0, 2], []), (3, 6, [0, 3, 0, 0, 0, 2, 0], []),
    (3, 2, [0, 2, 0, 2, 0, 2, 0, 2], []), (2, 0, [2], [2]), (3, 0, [3, 0, 0, 2, 0, 0, 3], []), (3, 1, [1, 2, 1, 2], []), (3, 2, [0, 3, 0, 3, 0, 3, 0, 3], []), (3, 1, [1, 2, 1, 2], []),
    (1, 0, [0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 2, 1, 2, 0, 0, 0]), (3, 1, [2, 0, 0, 3, 1], []), (3, 6, [0, 3, 0, 3, 0, 3, 0, 3], []), (3, 3, [0, 2, 2, 0, 0, 0, 2], []), (3, 4, [0, 2, 0, 2, 1, 3], []), (3, 1, [1, 3, 3, 1, 3, 3], []),
    (3, 1, [3, 0, 0, 2, 1], []), (3, 3, [0, 0, 2, 0, 2, 0], []), (3, 0, [2, 1, 1, 2], []), (3, 1, [1, 1, 1, 3, 1, 3], []), (3, 4, [0, 2, 0, 0, 0, 2], []), (3, 5, [1, 2, 0, 0, 0, 3], [])
  ],
  [
    (3, 3, [0, 0, 0, 3, 0, 0, 3], []), (3, 6, [3, 1, 1, 2, 1, 1, 2, 2], []), (3, 5, [0, 3, 3, 1, 3, 0, 3], []), (3, 4, [0, 0, 3, 3, 1, 3, 0, 2], []), (3, 6, [0, 2, 0, 2, 2, 0, 3], []), (3, 3, [1, 2, 0, 0, 0, 3], []),
    (3, 6, [0, 0, 2, 1, 2, 0, 2, 1, 2], []), (3, 3, [2, 0, 0, 2, 0, 2, 1, 2], []), (3, 5, [1, 2, 1, 2], []), (2, 0, [0, 0, 0, 3, 1, 1, 3], [1, 1, 1, 2, 0, 0, 0, 2]), (3, 1, [0, 3, 0, 2, 0], []), (3, 3, [3, 1, 3, 1, 1, 1], []),
    (3, 6, [2, 1, 2, 0, 2, 1, 3, 1], []), (3, 0, [2, 1, 3, 1, 2, 2], []), (3, 6, [1, 2, 0, 2, 0, 0, 2], []), (3, 3, [1, 3, 0, 3, 3, 1, 3], []), (3, 0, [0, 0, 3, 0, 0, 3], []), (1, 0, [0, 0, 2, 0, 0, 0], [2, 0, 0, 2, 1]),
    (3, 6, [1, 2, 0, 3, 0, 2], []), (3, 2, [0, 2, 0, 0, 0, 2], []), (3, 6, [0, 0, 2, 0, 0, 0, 3], []), (3, 6, [1, 3, 0, 0, 0, 2], []), (3, 6, [3, 1, 1, 1, 3], []), (3, 5, [1, 1, 3, 3], [])
  ],
  [
    (3, 6, [0, 3, 3], []), (3, 1, [1, 3, 1, 1, 1, 2], []), (3, 1, [0, 2, 0, 2, 2, 1, 1, 2], []), (2, 0, [3, 0, 0, 2, 0, 0], [2, 1, 1, 2, 0, 0]), (3, 5, [3, 1, 2, 1, 3], []), (3, 1, [2, 0, 2, 2, 1, 2, 1], []),
    (3, 6, [3, 1, 3, 0, 3, 1, 2, 1], []), (3, 6, [1, 2, 2, 1, 2, 2], []), (3, 5, [1, 2, 1, 2], []), (3, 3, [3, 1, 2, 0, 0, 2, 2, 1], []), (3, 6, [2, 2, 1, 2, 0, 2, 0, 0], []), (3, 1, [2, 0, 3, 0, 2], []),
    (3, 3, [0, 0, 2, 0, 0, 2], []), (3, 6, [2, 1, 2, 2, 2, 1, 1], []), (3, 6, [0, 3, 0, 3, 0, 3, 0, 3], []), (3, 0, [2, 2, 0, 2, 0, 3], []), (3, 6, [0, 0, 3, 1, 1, 2, 0, 2], []), (3, 3, [0, 0, 3, 0, 0, 3], []),
    (3, 6, [2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2], []), (3, 2, [2, 0, 3, 0, 0, 3], []), (3, 3, [2, 1, 2, 1, 1, 3], []), (3, 6, [2, 1, 2], []), (3, 5, [2, 1, 3, 1, 2, 2], []), (3, 6, [3, 0, 2, 2, 0, 3], [])
  ],
  [
    (3, 1, [0, 2, 1, 3, 0], []), (3, 2, [0, 2, 1, 2, 1, 2], []), (3, 6, [3, 1, 3, 0, 0, 3], []), (3, 6, [3, 0, 0, 2, 1], []), (3, 6, [0, 2, 0, 3, 1, 2, 0, 2], []), (3, 6, [2, 1, 2, 0, 2], []),
    (3, 0, [3, 1, 2, 1, 2, 2], []), (3, 2, [0, 3, 0, 0, 0, 3], []), (3, 5, [3, 3, 0, 0, 3, 1, 3], []), (3, 6, [1, 1, 1, 2, 0, 3, 3], []), (3, 2, [1, 2, 1, 1, 3], []), (3, 3, [2, 2, 0, 2, 0, 0, 2], []),
    (3, 6, [3, 1, 2, 2, 2, 1, 1], []), (3, 6, [2, 0, 2, 0, 0, 0], []), (3, 3, [0, 3, 0, 2, 0], []), (3, 3, [2, 0, 0, 0, 3, 0, 0], []), (3, 3, [1, 2, 2, 2, 1, 2, 1], []), (3, 6, [0, 0, 3, 0, 2], []),
    (3, 0, [2, 1, 1, 1, 2, 2], []), (3, 6, [0, 2, 1, 2, 0, 2, 0, 2, 0], []), (3, 3, [0, 3, 0, 2, 1, 3, 0, 2], []), (3, 3, [2, 2, 1, 3, 1, 1, 1], []), (1, 0, [0, 2, 2, 1], [2, 0, 0, 2, 1, 2]), (3, 2, [2, 2, 1, 1, 3, 1, 2], [])
  ],
  [
    (3, 6, [0, 2], []), (3, 3, [0, 0, 3, 1, 2], []), (3, 5, [1, 3, 1, 3], []), (3, 1, [2, 0, 2, 2, 0, 2], []), (3, 6, [2, 1, 3, 1, 2, 1, 1], []), (3, 3, [0, 0, 3, 0, 2, 1, 2, 2], []),
    (3, 5, [1, 3, 1, 3], []), (3, 6, [2, 0, 3, 3, 0, 3, 1], []), (3, 4, [2, 0, 0, 3, 0, 0, 2], []), (3, 2, [1, 2, 2, 1, 2, 2], []), (3, 3, [1, 1, 3, 0, 3], []), (3, 1, [1, 3, 1, 1, 2], []),
    (3, 5, [0, 3, 1, 2, 1, 3, 1, 2], []), (3, 3, [1, 2, 0, 0, 3], []), (3, 5, [1, 3, 1, 3], []), (3, 2, [1, 2, 2, 1, 2, 2], []), (1, 0, [0, 0, 2, 1, 3, 0], [2, 0, 2, 1, 1]), (3, 3, [2, 2, 2, 1, 1, 3, 0], []),
    (3, 3, [3, 1, 2, 0, 0], []), (3, 5, [2, 2, 1, 2, 1, 3], []), (3, 6, [3, 0, 0, 3, 1, 3], []), (3, 0, [3, 1, 3, 0, 0, 3, 3], []), (3, 6, [1, 1, 2, 2, 2, 1, 3], []), (3, 3, [0, 0, 2, 0, 3], [])
  ],
  [
    (3, 5, [1, 3, 1, 3], []), (3, 5, [0, 3, 0, 0, 0, 3, 3], []), (3, 5, [1, 3, 1, 3], []), (3, 3, [1, 1, 1, 2, 1, 2], []), (3, 5, [1, 2, 2, 1, 2, 2], []), (3, 1, [1, 2, 0, 0, 0, 3], []),
    (3, 0, [2, 0, 0, 3, 0, 0, 2], []), (3, 2, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 6, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 0, [2, 0, 3, 1, 3], []), (2, 0, [1, 2, 0, 0, 2, 0, 0, 0], [1, 1, 2, 1, 1, 2, 0]), (3, 6, [0, 2, 1, 3, 0, 3, 1, 3], []),
    (3, 6, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 0, [3, 1, 1, 3], []), (1, 0, [2, 1, 1, 1, 2, 1, 1, 1], [0, 0, 0, 2, 1, 1, 1, 2, 1]), (3, 0, [2, 0, 2, 2, 1, 3], []), (3, 6, [1, 3, 0, 0, 2], []), (3, 6, [3, 0, 3, 3, 0, 3], []),
    (3, 4, [0, 2, 1, 2, 1, 2], []), (3, 4, [0, 3, 0, 0, 0, 3], []), (3, 6, [1, 2, 0, 0, 3], []), (3, 6, [3, 3, 0, 2, 1, 1, 1], []), (3, 6, [0, 0, 0, 2, 0, 2], []), (3, 1, [0, 3, 0, 0, 0, 2, 0], [])
  ],
  [
    (3, 0, [0, 2, 1, 3, 1, 2, 1, 3], []), (3, 5, [1, 3, 0, 3, 0, 3, 3], []), (3, 6, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 3, [1, 3, 1, 1, 2], []), (3, 4, [1, 3, 1, 1, 2], []), (0, 5, [], []),
    (3, 5, [1, 3, 1, 3], []), (3, 1, [0, 2, 0, 3, 0], []), (2, 0, [0, 0, 0, 2, 1, 1, 1], [1, 1, 1, 2, 0, 0, 0]), (3, 1, [0, 2, 0, 3, 1, 2, 0, 3], []), (3, 6, [0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 2], []), (3, 0, [1, 2, 0, 0, 0, 3], []),
    (3, 5, [1, 3, 1, 3], []), (3, 5, [2, 2, 0, 0, 2, 1, 2], []), (3, 2, [3, 3], []), (1, 0, [1, 2, 0, 0, 2, 0, 0, 0], [1, 1, 2, 0, 0, 0, 2, 0]), (3, 5, [3, 1, 1, 2, 0, 0, 3], []), (3, 1, [1, 1, 2, 1, 1, 2], []),
    (3, 6, [2, 2, 0, 3, 1, 2, 0, 0], []), (3, 2, [1, 3, 1, 1, 2], []), (3, 6, [2, 0, 2, 1, 2], []), (3, 2, [2, 0, 0, 2, 0, 2, 2], []), (3, 3, [2, 1, 2, 2, 2, 1, 1], []), (3, 6, [2, 0, 3, 0, 0], [])
  ],
  [
    (3, 5, [1, 2, 2, 1, 2, 2], []), (3, 4, [3, 0, 2, 2, 0, 3], []), (3, 5, [3, 0, 0, 3, 0, 3, 1], []), (3, 5, [0, 3, 0, 2, 1, 2, 2], []), (3, 5, [3, 1, 3, 3, 0, 3, 1], []), (3, 3, [2, 0, 0, 0, 3, 1], []),
    (3, 6, [1, 3, 0, 3, 0, 0, 3], []), (3, 6, [0, 0, 3, 0, 0, 0, 2], []), (3, 2, [2, 2], []), (3, 1, [2, 0, 0, 0, 2, 0, 0, 2], []), (3, 6, [3, 0, 3, 1, 3], []), (3, 3, [0, 3, 0, 0, 0, 2, 0], []),
    (3, 6, [0, 2, 0, 2, 0, 2, 0, 2], []), (3, 3, [0, 2, 0, 3, 0], []), (3, 6, [2, 1, 2, 1], []), (3, 0, [3, 1, 2, 2, 0, 2], []), (3, 0, [0, 0, 3, 0, 0, 3], []), (3, 1, [0, 3, 1, 3, 3, 1, 3], []),
    (3, 3, [2, 0, 0, 2, 0, 3], []), (3, 3, [0, 2, 0, 3, 1, 2, 0, 3], []), (3, 6, [0, 2, 0, 2, 0, 2, 1, 2, 0], []), (3, 3, [1, 1, 3, 1, 2, 2, 1], []), (2, 0, [0, 0, 2, 0, 3], [1, 2, 1, 1, 1]), (3, 3, [2, 1, 3, 1, 1, 2, 2], [])
  ],
  [
    (3, 6, [1, 3, 1], []), (3, 0, [0, 0, 2, 0, 0, 2], []), (3, 0, [0, 0, 2, 0, 0, 2], []), (3, 3, [1, 1, 2, 2, 0, 0, 3], []), (3, 6, [2, 1, 2, 1, 1, 2, 0, 0], []), (3, 0, [0, 0, 2, 0, 0, 2], []),
    (3, 0, [0, 0, 2, 0, 0, 2], []), (3, 6, [2, 1, 1, 1, 2], []), (3, 5, [2, 1, 1, 3, 0, 0, 2], []), (3, 6, [0, 3, 0, 3, 0], []), (3, 3, [3, 1, 2, 2, 2, 1, 1], []), (3, 4, [3, 3, 0, 3, 0, 2], []),
    (3, 6, [1, 1, 1, 2, 0, 2, 0, 2], []), (3, 3, [1, 2, 2, 2, 1, 3, 1], []), (3, 0, [0, 0, 2, 0, 0, 2], []), (3, 1, [2, 0, 3, 0, 3, 3], []), (3, 0, [0, 0, 2, 0, 0, 2], []), (3, 3, [0, 2, 0, 2, 0, 2, 0, 2], []),
    (3, 5, [3, 1, 2, 1, 3, 3], []), (1, 0, [0, 2, 2, 1], [2, 0, 2, 1, 1, 2]), (2, 0, [0, 0, 3, 0, 2], [0, 0, 0, 2, 0]), (3, 6, [0, 2, 0, 0, 2, 0], []), (3, 4, [0, 0, 0, 2, 0, 0, 0, 2], []), (3, 4, [1, 2, 1, 3], [])
  ],
  [
    (3, 5, [1, 1, 3, 3], []), (3, 1, [0, 3, 0, 0, 3, 0, 3], []), (3, 2, [0, 0, 3, 0, 0, 0, 3], []), (3, 3, [1, 3, 1, 3], []), (3, 4, [0, 2, 0, 2], []), (1, 0, [1, 2, 0, 0], [0, 2, 1, 1]),
    (3, 5, [0, 0, 3, 0, 0, 0, 3], []), (3, 6, [2, 1, 1, 3, 0, 0], []), (3, 2, [1, 3, 1, 3], []), (3, 5, [2, 1, 2, 0, 3], []), (3, 6, [3, 3, 1, 1, 2, 0, 2], []), (3, 5, [0, 2, 0, 3, 1, 2, 0, 3], []),
    (3, 3, [0, 2, 0, 2], []), (3, 3, [0, 3, 0, 0, 0, 3, 3], []), (3, 0, [0, 0, 2, 1, 2, 2, 1, 2], []), (3, 5, [2, 1, 3, 3, 0, 3], []), (3, 3, [3, 3, 0, 0, 3, 1, 2, 1], []), (3, 4, [3, 0, 0, 3, 0, 0, 0, 3], []),
    (3, 6, [3, 1, 1, 1, 3, 0, 2], []), (3, 5, [0, 3, 0, 3, 1, 3, 3], []), (3, 1, [2, 1, 3, 1, 3, 3], []), (2, 0, [1, 2, 0, 0], [0, 2, 1, 1]), (3, 5, [2, 0, 3, 0, 3, 3], []), (3, 5, [3, 0, 3, 3, 1, 2], [])
  ],
  [
    (3, 3, [0, 3, 0, 0, 3, 0, 3], []), (3, 3, [0, 0, 2, 1, 2, 0], []), (3, 6, [0, 0, 0, 2, 1, 2], []), (3, 3, [1, 3, 1, 3], []), (3, 4, [0, 2, 0, 2], []), (3, 3, [1, 1, 2, 1, 2, 1], []),
    (3, 1, [1, 3, 1, 3], []), (3, 1, [1, 3, 1, 3], []), (3, 0, [3, 0, 2, 1, 2], []), (3, 6, [0, 2, 0, 2, 0, 2, 0, 2, 0], []), (3, 6, [0, 3, 1, 2, 0, 2, 1, 2], []), (2, 0, [2, 0, 2, 1, 2, 0, 2, 1], [0, 2, 0, 0, 0, 2, 0, 0]),
    (3, 3, [0, 3, 3, 0, 0, 0, 3], []), (3, 1, [1, 1, 1, 2, 1, 2], []), (3, 0, [3, 0, 3, 3, 1, 2], []), (3, 3, [0, 2, 1, 2, 0, 2, 1, 2], []), (3, 6, [2, 2, 0, 3, 1, 1, 1], []), (3, 3, [3, 3], []),
    (3, 1, [1, 2, 2, 1, 2, 2], []), (3, 5, [1, 3, 0, 0, 0, 2], []), (3, 6, [2, 0, 2, 2, 0, 2], []), (3, 3, [2, 2], []), (3, 1, [0, 2, 0, 0, 0, 3, 0], []), (3, 1, [0, 2, 0, 2, 1, 2, 1, 2, 0, 2, 0], [])
  ],
  [
    (3, 2, [0, 2, 0, 2], []), (3, 2, [0, 2, 0, 2], []), (3, 6, [3, 3, 1, 3, 1, 1, 3], []), (3, 0, [0, 2, 1, 2, 0, 2, 1, 3], []), (3, 5, [2, 0, 3, 0, 3, 3], []), (3, 4, [1, 2, 0, 0, 0, 3], []),
    (2, 0, [0, 0, 0, 2, 1, 1, 2], [2, 1, 1, 1, 2, 0, 0, 0]), (3, 3, [2, 1, 2, 1, 1, 1], []), (3, 1, [0, 3, 0, 2, 1, 3, 0, 2], []), (1, 0, [0, 0, 0, 2, 1, 1, 1], [0, 0, 2, 1, 1, 2, 0]), (3, 0, [1, 3, 0, 0, 0, 2], []), (3, 4, [0, 0, 0, 2, 1, 1, 2], []),
    (3, 3, [2, 1, 3, 0, 0, 3, 3, 1], []), (3, 6, [1, 1, 1, 3, 0, 2, 2], []), (3, 1, [3, 0, 0, 0, 3, 0, 0, 3], []), (3, 2, [3, 3], []), (3, 6, [0, 2, 0, 2, 0], []), (3, 3, [0, 0, 2, 2, 0, 0, 2, 2, 0], []),
    (3, 1, [3, 0, 2, 0, 3], []), (3, 3, [3, 3, 0, 3, 0, 0, 3], []), (3, 3, [0, 2, 0, 0, 0, 3, 0], []), (3, 6, [0, 3, 0, 2, 0], []), (3, 4, [2, 2, 0, 2, 0, 3], []), (3, 4, [3, 1, 2, 2, 0, 2], [])
  ],
  [
    (3, 6, [2, 0, 3, 1, 1, 1, 3], []), (3, 3, [1, 2, 2, 1, 2, 2], []), (3, 4, [3, 3, 1, 3, 1, 2], []), (3, 6, [2, 0, 2, 2, 0, 2], []), (3, 4, [3, 0, 2, 0, 3], []), (3, 3, [0, 0, 3, 0, 0, 0, 2], []),
    (3, 3, [1, 2, 0, 2, 2, 1, 2], []), (3, 6, [1, 2, 0, 0, 0, 3], []), (1, 0, [1, 3, 0, 0, 3, 0, 0, 0], [0, 0, 2, 1, 1, 2, 0, 2]), (3, 2, [2, 2], []), (3, 2, [3, 0, 0, 3, 0, 3, 3], []), (3, 6, [0, 2, 0, 3, 0], []),
    (3, 0, [3, 3, 0, 3, 0, 2], []), (3, 3, [3, 0, 0, 0, 2, 0, 0], []), (3, 0, [2, 1, 3, 3, 0, 3], []), (3, 3, [2, 0, 2, 1, 2, 1, 2, 0, 2, 0, 0], []), (3, 1, [3, 0, 2, 0, 2, 2], []), (3, 1, [2, 0, 2, 2, 1, 3], []),
    (3, 6, [3, 1, 3], []), (3, 3, [2, 2, 1, 2, 1, 1, 1], []), (3, 3, [1, 1, 2, 1, 2, 2, 1], []), (3, 6, [1, 2, 0, 0, 2, 1, 2, 0, 0, 2, 1], []), (3, 6, [0, 3, 0, 0, 3, 0], []), (3, 3, [0, 3, 0, 3], [])
  ],
  [
    (3, 6, [3, 0, 0, 2, 1, 3, 3], []), (2, 0, [0, 0, 3, 0, 3, 0], [2, 0, 0, 0, 2, 0]), (3, 3, [0, 3, 1, 2, 2, 1, 2, 0], []), (3, 2, [1, 1, 3, 1, 1, 3], []), (3, 4, [0, 0, 2, 0, 0, 2], []), (3, 5, [0, 2, 1, 2, 2, 1, 2], []),
    (1, 0, [0, 0, 3, 0, 0, 0], [0, 2, 1, 1, 2]), (3, 5, [1, 1, 2, 2], []), (3, 1, [1, 1, 3, 1, 1, 3], []), (3, 3, [0, 0, 2, 1, 2, 2, 1, 2, 0], []), (3, 6, [3, 0, 2, 0, 0], []), (3, 4, [2, 1, 3, 3, 0, 3], []),
    (3, 3, [0, 0, 2, 0, 0, 2], []), (3, 6, [0, 0, 2, 0, 3], []), (3, 1, [0, 2, 1, 2, 2, 1, 2], []), (3, 1, [3, 0, 3, 3, 1, 2], []), (3, 3, [0, 3, 0, 3, 0, 3, 0, 3], []), (3, 3, [2, 1, 2, 1], []),
    (3, 6, [2, 0, 2, 2, 0, 2], []), (3, 2, [3, 3, 1, 1, 2, 1, 3], []), (3, 3, [3, 1, 2, 1, 1, 3, 3], []), (3, 3, [0, 2, 0, 2], []), (3, 0, [1, 2, 1, 3], []), (0, 3, [], [])
  ]
]

private def checkTbl720Pair (k : ℕ) (entry : ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  let sP := lift6to7P7 (p6OfNat k)
  let siP := sP.inv
  let tag := entry.1
  let ex := entry.2.1
  let w := entry.2.2.1
  let wm := entry.2.2.2
  if tag == 0 then
    (ex < 6) && (sP == aglElemP7 0 ⟨ex % 6, Nat.mod_lt _ (by decide)⟩)
  else if tag == 1 then
    (evalWord4P7 sP siP w == pslSP7) && (evalWord4P7 pslSP7 pslSP7.inv wm == sP)
  else if tag == 2 then
    (evalWord4P7 sP siP w == psl2SP7) && (evalWord4P7 psl2SP7 psl2SP7.inv wm == sP)
  else
    let tr := p7Pow t7P7 ex
    evalWord4P7 sP siP w == (tr.comp c012P7).comp tr.inv

private lemma tbl720Rows_shape :
    tbl720Rows.length = 30 ∧ (tbl720Rows.all fun row => row.length == 24) = true := by
  decide +kernel

private lemma checkTbl720Rows_all :
    (tbl720Rows.zipIdx.all fun ⟨row, q⟩ =>
      row.zipIdx.all fun ⟨e, r⟩ => checkTbl720Pair (24 * q + r) e) = true := by
  decide +kernel

private def getTbl720Entry (k : Fin 720) : ℕ × ℕ × List ℕ × List ℕ :=
  let row := tbl720Rows[k.1 / 24]'(by rw [tbl720Rows_shape.1]; omega)
  have hrow_len : row.length = 24 := by
    have hmem := List.getElem_mem (l := tbl720Rows) (n := k.1 / 24) (by rw [tbl720Rows_shape.1]; omega)
    exact beq_iff_eq.mp ((List.all_eq_true.mp tbl720Rows_shape.2) _ hmem)
  row[k.1 % 24]'(by rw [hrow_len]; exact Nat.mod_lt _ (by decide))

private lemma checkTbl720_all (k : Fin 720) :
    checkTbl720Pair k.1 (getTbl720Entry k) = true := by
  have hq : k.1 / 24 < tbl720Rows.length := by rw [tbl720Rows_shape.1]; omega
  let row := tbl720Rows[k.1 / 24]'hq
  have hrow_mem : row ∈ tbl720Rows := List.getElem_mem hq
  have hrow_len : row.length = 24 := beq_iff_eq.mp ((List.all_eq_true.mp tbl720Rows_shape.2) _ hrow_mem)
  have hr : k.1 % 24 < row.length := by rw [hrow_len]; exact Nat.mod_lt _ (by decide)
  have hmem_row : (row, k.1 / 24) ∈ tbl720Rows.zipIdx := by
    have hidx : k.1 / 24 < tbl720Rows.zipIdx.length := by simp [hq]
    have hget : tbl720Rows.zipIdx[k.1 / 24]'hidx = (row, k.1 / 24) := by simp [row]
    rw [← hget]; exact List.getElem_mem hidx
  have hrow_ok := (List.all_eq_true.mp checkTbl720Rows_all) _ hmem_row
  have hmem_e : (row[k.1 % 24]'hr, k.1 % 24) ∈ row.zipIdx := by
    have hidx : k.1 % 24 < row.zipIdx.length := by simp [hr]
    have hget : row.zipIdx[k.1 % 24]'hidx = (row[k.1 % 24]'hr, k.1 % 24) := by simp
    rw [← hget]; exact List.getElem_mem hidx
  have he_ok := (List.all_eq_true.mp hrow_ok) _ hmem_e
  have hk_eq : 24 * (k.1 / 24) + k.1 % 24 = k.1 := by omega
  dsimp only at he_ok
  rw [hk_eq] at he_ok
  exact he_ok

/-! ## 6. Complete `S_7` Transitive Subgroup Classification Theorem -/

/-- **Complete Classification of Transitive Subgroups of `S_7`:**
Every transitive subgroup `H ≤ S_7` is conjugate in `S_7` to one of the 7 canonical
transitive subgroups `canonTrans7 0 .. 6` (`C_7`, `D_7`, `F_21`, `AGL(1,7)`, `PSL(2,7)`, `A_7`, `S_7`). -/
theorem transitive_subgroup_S7_classify (H : Subgroup (Equiv.Perm (Fin 7)))
    (htrans : MulAction.IsPretransitive H (Fin 7)) :
    ∃ (i : Fin 7) (π : Equiv.Perm (Fin 7)), conjSubgroup π H = canonTrans7 i := by
  classical
  have h7_dvd : 7 ∣ Fintype.card H := by
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (0 : Fin 7)
    have hfull : Fintype.card (MulAction.orbit H (0 : Fin 7)) = 7 := by
      have hset : MulAction.orbit H (0 : Fin 7) = Set.univ := by
        ext y; simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
        exact htrans.exists_smul_eq 0 y
      rw [hset]; simp
    rw [hfull] at horb
    exact ⟨Fintype.card (MulAction.stabilizer H (0 : Fin 7)), horb.symm⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card 7 h7_dvd
  have hg1_ord : orderOf (g : Equiv.Perm (Fin 7)) = 7 := by simpa [Subgroup.orderOf_coe] using hg_ord
  obtain ⟨π₀, hπ₀⟩ := conj_seven_cycle_to_t7 hg1_ord
  let H' := conjSubgroup π₀ H
  have ht7 : t7 ∈ H' := ⟨g.1, g.2, hπ₀⟩
  suffices hsub : ∃ (i : Fin 7) (π₁ : Equiv.Perm (Fin 7)), conjSubgroup π₁ H' = canonTrans7 i by
    rcases hsub with ⟨i, π₁, hi⟩
    refine ⟨i, π₁ * π₀, ?_⟩
    rw [← conjSubgroup_conjSubgroup]; exact hi
  by_cases hle : H' ≤ canonAGL17
  · rcases classify_le_AGL17 ht7 hle with hC7 | hD7 | hF21 | hAGL
    · exact ⟨0, 1, by rw [conjSubgroup_one]; exact hC7⟩
    · exact ⟨1, 1, by rw [conjSubgroup_one]; exact hD7⟩
    · exact ⟨2, 1, by rw [conjSubgroup_one]; exact hF21⟩
    · exact ⟨3, 1, by rw [conjSubgroup_one]; exact hAGL⟩
  · obtain ⟨σ, hσ_H, hσ_not⟩ := SetLike.not_le_iff_exists.mp hle
    let s := (t7 ^ (σ 0).1)⁻¹ * σ
    have hs_H : s ∈ H' := H'.mul_mem (H'.inv_mem (H'.pow_mem ht7 _)) hσ_H
    have hs_not : s ∉ canonAGL17 := fun hs_in => hσ_not (by
      have heq : σ = t7 ^ (σ 0).1 * s := by simp [s]
      rw [heq]; exact canonAGL17.mul_mem (canonAGL17.pow_mem (Subgroup.subset_closure (by simp)) _) hs_in)
    have hs0 : s 0 = 0 := by
      have ht7_k : ∀ k : Fin 7, (t7 ^ k.1) 0 = k := by decide
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, ht7_k (σ 0)]
    obtain ⟨k, hk_eq⟩ := exists_lift6to7_of_fix0 hs0
    have hchk := checkTbl720_all k
    dsimp only [checkTbl720Pair] at hchk
    let entry := getTbl720Entry k
    have h_a7_or_s7 : ∀ {K : Subgroup (Equiv.Perm (Fin 7))}, alternatingGroup (Fin 7) ≤ K →
        K = canonA7 ∨ K = canonS7 := fun {K} hA7_le => by
      by_cases heven : ∀ τ ∈ K, Equiv.Perm.sign τ = 1
      · left; exact le_antisymm (fun τ hτ => Equiv.Perm.mem_alternatingGroup.mpr (heven τ hτ)) hA7_le
      · right; rw [canonS7, eq_top_iff]; intro τ _
        by_cases hst : Equiv.Perm.sign τ = 1
        · exact hA7_le (Equiv.Perm.mem_alternatingGroup.mpr hst)
        · push Not at heven; rcases heven with ⟨g0, hg0, hg0_odd⟩
          have hprod : τ * g0⁻¹ ∈ alternatingGroup (Fin 7) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv]
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
            · exact absurd h hst
            · rcases Int.units_eq_one_or (Equiv.Perm.sign g0) with h2 | h2
              · exact absurd h2 hg0_odd
              · simp [h, h2]
          have hm := K.mul_mem (hA7_le hprod) hg0
          simpa using hm
    have handle_psl : ∀ {K : Subgroup (Equiv.Perm (Fin 7))},
        t7 ∈ K → psl_s7 ∈ K → (∃ π₂ : Equiv.Perm (Fin 7), conjSubgroup π₂ K = canonPSL27) ∨
          K = canonA7 ∨ K = canonS7 := fun {K} htK hpslK => by
      have hPSL_le : canonPSL27 ≤ K := by
        rw [canonPSL27, Subgroup.closure_le]
        intro x hx; rcases hx with rfl | rfl <;> assumption
      by_cases hK_eq : K = canonPSL27
      · exact Or.inl ⟨1, by rw [conjSubgroup_one]; exact hK_eq⟩
      · right
        have hnot_le : ¬ (K ≤ canonPSL27) := fun h => hK_eq (le_antisymm h hPSL_le)
        obtain ⟨σ', hσ'_K, hσ'_not⟩ := SetLike.not_le_iff_exists.mp hnot_le
        let s' := (t7 ^ (σ' 0).1)⁻¹ * σ'
        have hs'_K : s' ∈ K := K.mul_mem (K.inv_mem (K.pow_mem htK _)) hσ'_K
        have hs'_not : s' ∉ canonPSL27 := fun hs'_in => hσ'_not (by
          have heq : σ' = t7 ^ (σ' 0).1 * s' := by simp [s']
          rw [heq]; exact canonPSL27.mul_mem (canonPSL27.pow_mem (Subgroup.subset_closure (by simp)) _) hs'_in)
        have hs'0 : s' 0 = 0 := by
          have ht7_k : ∀ k : Fin 7, (t7 ^ k.1) 0 = k := by decide
          rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, ht7_k (σ' 0)]
        have hc012_in : c012_7 ∈ K := by
          by_cases hs'_agl : s' ∈ canonAGL17
          · rcases (mem_canonAGL17_iff s').mp hs'_agl with ⟨b, a, hba⟩
            have hb0 : b = 0 := by
              have h0 := congr_arg (fun f : Equiv.Perm (Fin 7) => f 0) hba
              have ht7_k : ∀ k : Fin 7, (t7 ^ k.1) 0 = k := by decide
              have hm3_0 : ∀ n : ℕ, (m_37 ^ n) 0 = 0 := fun n => by
                induction n with | zero => rfl | succ n ih =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ih]; decide
              rw [hs'0] at h0; dsimp [aglElem] at h0
              change (t7 ^ b.1) ((m_37 ^ a.1) 0) = 0 at h0
              rw [hm3_0 a.1, ht7_k b] at h0
              exact h0
            rw [hb0] at hba; dsimp [aglElem] at hba; rw [pow_zero, one_mul] at hba
            have hm2_in : m_27 ∈ canonPSL27 := by
              have heq : m_27 = evalWord4 psl_s7 [0, 2, 1, 1, 1, 2, 0, 2] := by decide
              rw [heq]; exact evalWord4_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) _
            have ha_odd : m_neg7 ∈ K := by
              have hm3_rels : m_27 = m_37 ^ 2 ∧ m_neg7 = m_37 ^ 3 ∧ m_37 ^ 4 = m_27 ^ 2 ∧
                  m_37 ^ 5 = m_neg7 * m_27 := by decide
              fin_cases a
              · exact absurd (by rw [← hba]; exact canonPSL27.one_mem) hs'_not
              · rw [← hba, pow_one] at hs'_K; rw [hm3_rels.2.1]; exact K.pow_mem hs'_K 3
              · exfalso; apply hs'_not; rw [← hba, ← hm3_rels.1]; exact hm2_in
              · rw [← hba, ← hm3_rels.2.1] at hs'_K; exact hs'_K
              · exfalso; apply hs'_not; rw [← hba, hm3_rels.2.2.1]; exact canonPSL27.pow_mem hm2_in 2
              · have hm_eq : m_neg7 = m_37 ^ 5 * m_27⁻¹ := by decide
                rw [hm_eq, hba]; exact K.mul_mem hs'_K (K.inv_mem (hPSL_le hm2_in))
            have hword : c012_7 = m_neg7 * t7⁻¹ * t7⁻¹ * psl_s7 * m_neg7 * t7⁻¹ * psl_s7 := by decide
            rw [hword]
            exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem ha_odd (K.inv_mem htK)) (K.inv_mem htK)) hpslK) ha_odd) (K.inv_mem htK)) hpslK
          · obtain ⟨k', hk'_eq⟩ := exists_lift6to7_of_fix0 hs'0
            have hchk' := checkTbl720_all k'
            dsimp only [checkTbl720Pair] at hchk'
            let entry' := getTbl720Entry k'
            rcases Nat.lt_trichotomy entry'.1 1 with h0' | h1' | hgt1'
            · have ht0 : entry'.1 = 0 := by omega
              change (if entry'.1 == 0 then _ else _) = true at hchk'
              rw [ht0] at hchk'; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk'
              exfalso; apply hs'_agl
              rw [← hk'_eq, mem_canonAGL17_iff]
              exact ⟨0, ⟨entry'.2.1 % 6, Nat.mod_lt _ (by decide)⟩, perm_eq_of_p7_eq (by
                rw [p7_aglElem, p7_lift6to7]; exact (beq_iff_eq.mp hchk'.2).symm)⟩
            · change (if entry'.1 == 0 then _ else _) = true at hchk'
              rw [h1'] at hchk'
              simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
                beq_self_eq_true, Bool.and_eq_true] at hchk'
              exfalso; apply hs'_not
              have hmem_s' : evalWord4 psl_s7 entry'.2.2.2 = s' := perm_eq_of_p7_eq (by
                rw [p7_evalWord4, p7_psl_s7, p7_ofPerm_inv, p7_psl_s7, ← hk'_eq, p7_lift6to7]
                exact beq_iff_eq.mp hchk'.2)
              rw [← hmem_s']
              exact evalWord4_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) _
            · by_cases h2' : entry'.1 = 2
              · change (if entry'.1 == 0 then _ else _) = true at hchk'
                rw [h2'] at hchk'
                simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide,
                  Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_eq_true] at hchk'
                have hpsl2 : psl2_s7 ∈ K := by
                  have heq : evalWord4 s' entry'.2.2.1 = psl2_s7 := perm_eq_of_p7_eq (by
                    rw [p7_evalWord4, ← hk'_eq, p7_lift6to7, p7_ofPerm_inv, p7_lift6to7, p7_psl2_s7]
                    exact beq_iff_eq.mp hchk'.1)
                  rw [← heq]; exact evalWord4_mem htK hs'_K _
                have hword : c012_7 = psl2_s7 * psl_s7 * t7 * psl2_s7 * t7⁻¹ * t7⁻¹ * psl2_s7 * t7⁻¹ * t7⁻¹ := by decide
                rw [hword]
                exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hpsl2 hpslK) htK) hpsl2) (K.inv_mem htK)) (K.inv_mem htK)) hpsl2) (K.inv_mem htK)) (K.inv_mem htK)
              · rw [show getTbl720Entry k' = entry' from rfl] at hchk'
                change (if entry'.1 == 0 then _ else _) = true at hchk'
                have hne0' : (entry'.1 == 0) = false := Bool.eq_false_iff.mpr (fun h => by rw [beq_iff_eq] at h; omega)
                have hne1' : (entry'.1 == 1) = false := Bool.eq_false_iff.mpr (fun h => by rw [beq_iff_eq] at h; omega)
                have hne2' : (entry'.1 == 2) = false := Bool.eq_false_iff.mpr (fun h => by rw [beq_iff_eq] at h; exact h2' h)
                simp only [hne0', hne1', hne2', Bool.false_eq_true, ↓reduceIte] at hchk'
                have hc_conj : evalWord4 s' entry'.2.2.1 =
                    t7 ^ entry'.2.1 * c012_7 * (t7 ^ entry'.2.1)⁻¹ := by
                  apply perm_eq_of_p7_eq
                  rw [p7_evalWord4, ← hk'_eq, p7_lift6to7, p7_ofPerm_inv, p7_lift6to7,
                    P7.ofPerm_mul, P7.ofPerm_mul, p7_ofPerm_inv, p7_pow_comp, p7_t7, p7_c012]
                  exact beq_iff_eq.mp hchk'
                have hmem_conj : t7 ^ entry'.2.1 * c012_7 * (t7 ^ entry'.2.1)⁻¹ ∈ K := by
                  rw [← hc_conj]; exact evalWord4_mem htK hs'_K _
                have hmem : (t7 ^ entry'.2.1)⁻¹ *
                    (t7 ^ entry'.2.1 * c012_7 * (t7 ^ entry'.2.1)⁻¹) *
                    (t7 ^ entry'.2.1) ∈ K :=
                  K.mul_mem (K.mul_mem (K.inv_mem (K.pow_mem htK _)) hmem_conj) (K.pow_mem htK _)
                simpa [mul_assoc] using hmem
        exact h_a7_or_s7 (alternating_le_of_t7_c012 htK hc012_in)
    rcases Nat.lt_trichotomy entry.1 1 with h0 | h1 | hgt1
    · have ht0 : entry.1 = 0 := by omega
      change (if entry.1 == 0 then _ else _) = true at hchk
      rw [ht0] at hchk; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      exfalso; apply hs_not
      rw [← hk_eq, mem_canonAGL17_iff]
      exact ⟨0, ⟨entry.2.1 % 6, Nat.mod_lt _ (by decide)⟩, perm_eq_of_p7_eq (by
        rw [p7_aglElem, p7_lift6to7]; exact (beq_iff_eq.mp hchk.2).symm)⟩
    · change (if entry.1 == 0 then _ else _) = true at hchk
      rw [h1] at hchk
      simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.and_eq_true] at hchk
      have hpsl : psl_s7 ∈ H' := by
        have heq : evalWord4 s entry.2.2.1 = psl_s7 := perm_eq_of_p7_eq (by
          rw [p7_evalWord4, ← hk_eq, p7_lift6to7, p7_ofPerm_inv, p7_lift6to7, p7_psl_s7]
          exact beq_iff_eq.mp hchk.1)
        rw [← heq]; exact evalWord4_mem ht7 hs_H _
      rcases handle_psl ht7 hpsl with ⟨π₂, hπ₂⟩ | hA7 | hS7
      · exact ⟨4, π₂, hπ₂⟩
      · exact ⟨5, 1, by rw [conjSubgroup_one]; exact hA7⟩
      · exact ⟨6, 1, by rw [conjSubgroup_one]; exact hS7⟩
    · by_cases h2 : entry.1 = 2
      · change (if entry.1 == 0 then _ else _) = true at hchk
        rw [h2] at hchk
        simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_eq_true] at hchk
        have hpsl2 : psl2_s7 ∈ H' := by
          have heq : evalWord4 s entry.2.2.1 = psl2_s7 := perm_eq_of_p7_eq (by
            rw [p7_evalWord4, ← hk_eq, p7_lift6to7, p7_ofPerm_inv, p7_lift6to7, p7_psl2_s7]
            exact beq_iff_eq.mp hchk.1)
          rw [← heq]; exact evalWord4_mem ht7 hs_H _
        let H'' := conjSubgroup m_37⁻¹ H'
        have ht7'' : t7 ∈ H'' := by
          have hm : m_37⁻¹ * t7 * (m_37⁻¹)⁻¹ = t7 ^ 5 := by decide
          have ht7_3 : t7 = (t7 ^ 5) ^ 3 := by decide
          have ht5_mem : t7 ^ 5 ∈ H'' := ⟨t7, ht7, hm⟩
          rw [ht7_3]; exact H''.pow_mem ht5_mem 3
        have hpsl'' : psl_s7 ∈ H'' := ⟨psl2_s7, hpsl2, by
          simp [psl2_s7, mul_assoc]⟩
        rcases handle_psl ht7'' hpsl'' with ⟨π₂, hπ₂⟩ | hA7 | hS7
        · exact ⟨4, π₂ * m_37⁻¹, by rw [← conjSubgroup_conjSubgroup]; exact hπ₂⟩
        · exact ⟨5, m_37⁻¹, hA7⟩
        · exact ⟨6, m_37⁻¹, hS7⟩
      · rw [show getTbl720Entry k = entry from rfl] at hchk
        change (if entry.1 == 0 then _ else _) = true at hchk
        have hne0 : (entry.1 == 0) = false := Bool.eq_false_iff.mpr (fun h => by rw [beq_iff_eq] at h; omega)
        have hne1 : (entry.1 == 1) = false := Bool.eq_false_iff.mpr (fun h => by rw [beq_iff_eq] at h; omega)
        have hne2 : (entry.1 == 2) = false := Bool.eq_false_iff.mpr (fun h => by rw [beq_iff_eq] at h; exact h2 h)
        simp only [hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hchk
        have hc_conj : evalWord4 s entry.2.2.1 =
            t7 ^ entry.2.1 * c012_7 * (t7 ^ entry.2.1)⁻¹ := by
          apply perm_eq_of_p7_eq
          rw [p7_evalWord4, ← hk_eq, p7_lift6to7, p7_ofPerm_inv, p7_lift6to7,
            P7.ofPerm_mul, P7.ofPerm_mul, p7_ofPerm_inv, p7_pow_comp, p7_t7, p7_c012]
          exact beq_iff_eq.mp hchk
        have hmem_conj : t7 ^ entry.2.1 * c012_7 * (t7 ^ entry.2.1)⁻¹ ∈ H' := by
          rw [← hc_conj]; exact evalWord4_mem ht7 hs_H _
        have hc012 : c012_7 ∈ H' := by
          have hmem : (t7 ^ entry.2.1)⁻¹ *
              (t7 ^ entry.2.1 * c012_7 * (t7 ^ entry.2.1)⁻¹) *
              (t7 ^ entry.2.1) ∈ H' :=
            H'.mul_mem (H'.mul_mem (H'.inv_mem (H'.pow_mem ht7 _)) hmem_conj) (H'.pow_mem ht7 _)
          simpa [mul_assoc] using hmem
        rcases h_a7_or_s7 (alternating_le_of_t7_c012 ht7 hc012) with hA7 | hS7
        · exact ⟨5, 1, by rw [conjSubgroup_one]; exact hA7⟩
        · exact ⟨6, 1, by rw [conjSubgroup_one]; exact hS7⟩

end LiebOrder7
