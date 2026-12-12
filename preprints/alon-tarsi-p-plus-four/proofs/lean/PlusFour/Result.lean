import PlusFour.Exact

/-!
# The five orders

AT uses row and column signs of unipotent Latin squares whose first
row is in order. Its diagonal symbol is automatically 0. The nonzero
congruences below are modulo the square of the indicated prime.
-/
set_option autoImplicit false
namespace PlusFour

theorem B_computable (n : ℕ) : B 3 n = fastB n := by
  rw [B_small,← rows,fastB_correct]

theorem plus_four_criterion {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    96 * AT (p+4) ≡ (-1:ℤ)^((p+4)*(p+3)/2) * fastB (p+4) [ZMOD (p:ℤ)^2] := by
  rw [← B_computable]
  exact four_digit hp h5

private theorem use_exact {p : ℕ} {b u c : ℤ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hb : run rows (p+4) vacuum = b)
    (hu : u * 96 ≡ 1 [ZMOD (p:ℤ)^2])
    (hc : u * ((-1:ℤ)^((p+4)*(p+3)/2) * b) ≡ c [ZMOD (p:ℤ)^2]) :
    AT (p+4) ≡ c [ZMOD (p:ℤ)^2] := by
  have h := (four_digit hp h5).mul_left u
  rw [B_small, ← rows, hb, ← mul_assoc] at h
  have hh := (hu.mul_right (AT (p+4))).symm.trans (h.trans hc)
  rw [one_mul] at hh
  exact hh

theorem residue9 : AT 9 ≡ 20 [ZMOD (5:ℤ)^2] :=
  use_exact (p := 5) (u := 6) (by decide) (by decide) exact9
    (by decide +kernel) (by decide +kernel)

theorem residue11 : AT 11 ≡ 0 [ZMOD (7:ℤ)^2] :=
  use_exact (p := 7) (u := 24) (by decide) (by decide) exact11
    (by decide +kernel) (by decide +kernel)

theorem residue15 : AT 15 ≡ 22 [ZMOD (11:ℤ)^2] :=
  use_exact (p := 11) (u := 29) (by decide) (by decide) exact15
    (by decide +kernel) (by decide +kernel)

theorem residue51 : AT 51 ≡ 940 [ZMOD (47:ℤ)^2] :=
  use_exact (p := 47) (u := 2186) (by decide) (by decide) exact51
    (by decide +kernel) (by decide +kernel)

theorem nonzero51 : AT 51 ≠ 0 := by
  intro h
  have hh := residue51
  rw [h] at hh
  exact (by decide : ¬ (0 : ℤ) ≡ 940 [ZMOD (47:ℤ)^2]) hh

theorem residue57 : AT 57 ≡ 2332 [ZMOD (53:ℤ)^2] :=
  use_exact (p := 53) (u := 673) (by decide) (by decide) exact57
    (by decide +kernel) (by decide +kernel)

theorem nonzero57 : AT 57 ≠ 0 := by
  intro h
  have hh := residue57
  rw [h] at hh
  exact (by decide : ¬ (0 : ℤ) ≡ 2332 [ZMOD (53:ℤ)^2]) hh

theorem residue65 : AT 65 ≡ 732 [ZMOD (61:ℤ)^2] :=
  use_exact (p := 61) (u := 2752) (by decide) (by decide) exact65
    (by decide +kernel) (by decide +kernel)

theorem nonzero65 : AT 65 ≠ 0 := by
  intro h
  have hh := residue65
  rw [h] at hh
  exact (by decide : ¬ (0 : ℤ) ≡ 732 [ZMOD (61:ℤ)^2]) hh

theorem residue77 : AT 77 ≡ 3723 [ZMOD (73:ℤ)^2] :=
  use_exact (p := 73) (u := 2609) (by decide) (by decide) exact77
    (by decide +kernel) (by decide +kernel)

theorem nonzero77 : AT 77 ≠ 0 := by
  intro h
  have hh := residue77
  rw [h] at hh
  exact (by decide : ¬ (0 : ℤ) ≡ 3723 [ZMOD (73:ℤ)^2]) hh

theorem residue93 : AT 93 ≡ 1780 [ZMOD (89:ℤ)^2] :=
  use_exact (p := 89) (u := 3878) (by decide) (by decide) exact93
    (by decide +kernel) (by decide +kernel)

theorem nonzero93 : AT 93 ≠ 0 := by
  intro h
  have hh := residue93
  rw [h] at hh
  exact (by decide : ¬ (0 : ℤ) ≡ 1780 [ZMOD (89:ℤ)^2]) hh

theorem five_orders :
    AT 51 ≠ 0 ∧ AT 57 ≠ 0 ∧ AT 65 ≠ 0 ∧ AT 77 ≠ 0 ∧ AT 93 ≠ 0 :=
  ⟨nonzero51,nonzero57,nonzero65,nonzero77,nonzero93⟩

end PlusFour
