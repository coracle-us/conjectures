import Pencils.InverseTerms

/-!
# Positive Toeplitz and Hankel matrices have the same ranks and atom lengths

No lower rank bound, positivity of degrees, or positive representability is
assumed in the equivalence. A real sharpness witness therefore yields a
complex one at the same rank.
-/
noncomputable section
namespace Pencils
open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
  {R : Matrix (Grid m) (Grid m) ℝ} {T : Matrix (Grid m) (Grid m) ℂ}

namespace Cayley

theorem forward_pos_iff : (forward R).PosSemidef ↔ R.PosSemidef := by
  refine ⟨fun hp ↦ ?_,forward_pos⟩
  obtain ⟨P,hP⟩ := inverse m
  have h := push_pos P hp
  rw [forward,push_inverse hP] at h
  exact real_psd R h

theorem forward_toeplitz_iff : MatrixToeplitz m (forward R) ↔ MatrixHankel m R := by
  refine ⟨fun ht ↦ ?_,forward_toeplitz⟩
  obtain ⟨M,hh,hM⟩ := preimage ht
  obtain ⟨P,hP⟩ := inverse m
  have he := congrArg (push P) hM
  rw [forward,push_inverse hP,push_inverse hP] at he
  rw [he] at hh
  exact fun x y z w h ↦ Complex.ofReal_injective (hh x y z w h)

def equivalence (m : ι → ℕ) :
    {R : Matrix (Grid m) (Grid m) ℝ // R.PosSemidef ∧ MatrixHankel m R} ≃
    {T : Matrix (Grid m) (Grid m) ℂ // T.PosSemidef ∧ MatrixToeplitz m T} :=
  Equiv.ofBijective
    (fun R ↦ ⟨forward R.val,forward_pos R.property.1,forward_toeplitz R.property.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (forward_injective (congrArg Subtype.val h)),by
      rintro ⟨T,hp,ht⟩
      obtain ⟨R,hp',hh,_,he⟩ := pullback ht hp
      exact ⟨⟨R,hp',hh⟩,Subtype.ext he⟩⟩

end Cayley

theorem toeplitz_sharp (hp : R.PosSemidef) (hh : MatrixHankel m R) (hn : ¬ RealSum m R) :
    ∃ T : Matrix (Grid m) (Grid m) ℂ,
      T.PosSemidef ∧ MatrixToeplitz m T ∧ T.rank = R.rank ∧ ¬ CircleSum m T :=
  ⟨Cayley.forward R,Cayley.forward_pos hp,Cayley.forward_toeplitz hh,Cayley.forward_rank R,
    fun h ↦ hn (Cayley.forward_sum_iff.mp h)⟩

theorem toeplitz_sharp_rank (hp : R.PosSemidef) (hh : MatrixHankel m R) (hn : ¬ RealAtoms m R) :
    ∃ T : Matrix (Grid m) (Grid m) ℂ,
      T.PosSemidef ∧ MatrixToeplitz m T ∧ T.rank = R.rank ∧ ¬ CircleAtoms m T :=
  ⟨Cayley.forward R,Cayley.forward_pos hp,Cayley.forward_toeplitz hh,Cayley.forward_rank R,
    fun h ↦ hn (Cayley.forward_atoms_iff.mp h)⟩

theorem toeplitz_at_rank {r : ℕ} (h : ∃ R : Matrix (Grid m) (Grid m) ℝ,
    R.PosSemidef ∧ MatrixHankel m R ∧ R.rank = r ∧ ¬ RealSum m R) :
    ∃ T : Matrix (Grid m) (Grid m) ℂ,
      T.PosSemidef ∧ MatrixToeplitz m T ∧ T.rank = r ∧ ¬ CircleSum m T := by
  obtain ⟨R,hp,hh,rfl,hn⟩ := h
  exact toeplitz_sharp hp hh hn

theorem real_at_rank {r : ℕ} (h : ∃ T : Matrix (Grid m) (Grid m) ℂ,
    T.PosSemidef ∧ MatrixToeplitz m T ∧ T.rank = r ∧ ¬ CircleSum m T) :
    ∃ R : Matrix (Grid m) (Grid m) ℝ,
      R.PosSemidef ∧ MatrixHankel m R ∧ R.rank = r ∧ ¬ RealSum m R := by
  obtain ⟨T,hp,ht,rfl,hn⟩ := h
  obtain ⟨R,hp',hh,hr,he⟩ := Cayley.pullback ht hp
  exact ⟨R,hp',hh,hr,fun h ↦ hn (he ▸ Cayley.forward_sum_iff.mpr h)⟩

end Pencils
