import CutFour.Basis

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour


/-- A moment symbol on the lattice. Only finitely many values are constrained. -/
def HasSymbol {ι : Type} (b : ι → Freq) (T : Matrix ι ι ℂ) : Prop :=
  ∃ y : Freq → ℂ, y 0 = 1 ∧ (∀ k, y (-k) = conj (y k)) ∧
    ∀ i j, T i j = y (b i - b j)

theorem moment_iff_symbol {ι : Type} [Nonempty ι] {b : ι → Freq} {T : Matrix ι ι ℂ}
    (h : T.IsHermitian) : Moment b T ↔ HasSymbol b T := by
  classical
  constructor
  · intro ht
    let Hits (k : Freq) (p : ι × ι) : Prop := b p.1 - b p.2 = k
    let y := fun k : Freq => if h' : ∃ p, Hits k p then T h'.choose.1 h'.choose.2 else 0
    have he (i j : ι) : T i j = y (b i - b j) := by
      have hh : ∃ p, Hits (b i - b j) p := ⟨(i,j),rfl⟩
      rw [show y (b i - b j) = _ from dif_pos hh]
      exact ht.2 _ _ _ _ hh.choose_spec.symm
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨y,?_,?_,he⟩
    · simpa [ht.1] using (he i i).symm
    intro k
    by_cases hk : ∃ p, Hits k p
    · obtain ⟨⟨u,v⟩,rfl⟩ := hk
      change y (-(b u - b v)) = conj (y (b u - b v))
      rw [neg_sub,← he,← he]
      exact (h.apply v u).symm
    have hk' : ¬ ∃ p, Hits (-k) p := by
      rintro ⟨⟨u,v⟩,hu⟩
      change b u - b v = -k at hu
      exact hk ⟨(v,u),by show b v - b u = k; rw [← neg_sub,hu,neg_neg]⟩
    simp only [y,dif_neg hk,dif_neg hk',map_zero]
  · rintro ⟨y,h₀,_,he⟩
    exact ⟨fun i => by rw [he,sub_self,h₀], fun i j k l e => by rw [he,e,← he]⟩

/-- Exact membership with the exponent list of equation (38) and a Hermitian
moment symbol on ℤ³. -/
theorem lift_iff (X : Out) :
    (∃ y : Freq → ℂ, y 0 = 1 ∧ (∀ k, y (-k) = conj (y k)) ∧
      (Matrix.of (fun i j => y (B₁ i - B₁ j))).PosSemidef ∧
      ∀ i j, X i j = y (B₁ (front i) - B₁ (front j))) ↔
        X ∈ convexHull ℝ (ordinaryAtoms 4) := by
  change _ ↔ X ∈ cut
  rw [← conjecture_one]
  constructor
  · rintro ⟨y,h₀,hm,hp,hx⟩
    exact ⟨_,hp,(moment_iff_symbol hp.isHermitian).2 ⟨y,h₀,hm,fun _ _ => rfl⟩,
      Matrix.ext hx⟩
  · rintro ⟨T,hp,ht,rfl⟩
    obtain ⟨y,h₀,hm,he⟩ := (moment_iff_symbol hp.isHermitian).1 ht
    have hT : Matrix.of (fun i j => y (B₁ i - B₁ j)) = T :=
      Matrix.ext fun _ _ => (he _ _).symm
    exact ⟨y,h₀,hm,hT.symm ▸ hp,fun i j => he _ _⟩

end CutFour
