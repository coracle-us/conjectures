import RationalMatrix

/-! # Exact arithmetic for the line, noise level and witness coefficients -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment WBBoundary.Marginals
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Rational
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}

variable {r : ℕ} {C t s : ℝ}

theorem maximum_rational (D : Data ι r) : Q D.C := by
  rw [D.maximum,limit]
  obtain ⟨⟨U,_|i⟩,_,h⟩ := exists_mem_eq_sup' univ_nonempty (score r D.circuits.coeff)
  · rw [h,score,Complex.ofReal_one]
    exact Q.one
  rw [h,score]
  split
  · rename_i hi
    obtain ⟨n,he⟩ := D.integer_circuits _ hi.1 _ hi.2
    rw [he,Complex.norm_intCast,← Int.cast_abs,Complex.ofReal_intCast]
    exact Q.int _
  rw [Complex.ofReal_one]
  exact Q.one

theorem signal_rational (D : Data ι r) : Q (signal D.columns) := by
  rw [← gram_trace,trace]
  exact Q.sum (fun i _ => Entries.gram D i i)

theorem slope_rational (D : Data ι r) : Q (massSlope D.columns) := by
  rw [massSlope,H]
  push_cast
  exact (((Q.nat _).sub Q.one).div (Q.nat _)).mul (signal_rational D)

theorem target_rational (D : Data ι r) (ht : Q t) : Q (target D.columns t) := by
  rw [target]
  push_cast
  exact (ht.mul (signal_rational D)).div (Q.one.add (ht.mul (slope_rational D)))

theorem quadratic_rational (ι : Type) [Fintype ι] (r : ℕ) (h : Q C) : Q (bstar ι r C) := by
  rw [bstar,B,WBBoundary.factor,H]
  push_cast
  exact (((Q.nat _).pow 2).mul (Q.nat _)).mul
    (((Q.one.add ((Q.nat _).mul h)).add ((Q.nat _).mul (h.pow 2))).pow 2)

theorem cap_rational (ι : Type) [Fintype ι] (r : ℕ) (h : Q C) : Q (cap ι r C) := by
  rw [cap,Kmax,H]
  push_cast
  exact (((Q.one.add (Q.nat _)).mul (Q.nat _)).mul (h.pow 2)).mul (Q.nat _)

theorem fraction_rational (ι : Type) [Fintype ι] (r : ℕ) (hc : Q C) (hs : Q s) :
    Q (fraction ι r C s) := by
  rw [fraction,delta]
  push_cast
  exact (hs.pow 2).div (((quadratic_rational ι r hc).mul (cap_rational ι r hc)).add
    (Q.three.mul (hs.pow 2)))

omit [Nonempty β] in
theorem section_rational (D : Data ι r) (hd : Fintype.card ι - 1 ≤ Fintype.card β) :
    Entries (E β (gramOf D.columns)) := by
  apply rational_invariant (E_werner _)
  intro σ
  rw [inverse_moments hd (gram_centered D.design.center),prescription,sgn,
    WBDispersion.Permutations.factor,factorial,picked]
  exact ((((Q.nat _).sub Q.one).div (Q.nat _)).mul (Q.int _)).mul
    (Q.sum (fun _ _ => Entries.gram D _ _))

omit [Nonempty α] in
theorem line_rational (D : Data ι r) (ha : Aᴴ * A = 1)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (ht : Q t) :
    Entries (line (base ι A) D.columns t) := by
  rw [line,ray]
  apply Entries.smul _ ((Entries.reference ha).add (Entries.smul ht (section_rational D hd)))
  push_cast
  exact (Q.one.add (ht.mul (slope_rational D))).inv

omit [Nonempty α] in
theorem noisy_rational (D : Data ι r) (ha : Aᴴ * A = 1)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (ht : Q t) :
    Entries (noisy D.circuits (base ι A) D.columns t) := by
  have hz := fraction_rational ι r (maximum_rational D) (target_rational D ht)
  rw [noisy,mix]
  apply Entries.add _ (Entries.smul hz Entries.uniform)
  apply Entries.smul _ (line_rational D ha hd ht)
  rw [Complex.ofReal_sub,Complex.ofReal_one]
  exact Q.one.sub hz

end WBBoundary.Rational
