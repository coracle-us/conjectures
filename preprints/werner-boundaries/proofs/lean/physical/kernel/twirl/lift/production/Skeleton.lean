import Layout

/-! # Invertibility of the fixed normalizing cofactors -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

variable {S : Finset ι} {P : Mat S} {k : ι} {e : Others q ≃ Levels S}

def rowVector {δ : Type} (P : Mat δ) (i : δ) : Local δ := WithLp.toLp 2 (P i)

def skeleton (P : Mat S) (k i : ι) : Local (Levels S) :=
  if h : i ∈ S then coordinate S (rowVector P ⟨i,h⟩) else
    if i = k then spike S else extra S i

theorem skeleton_on (P : Mat S) (k : ι) (i : S) :
    skeleton P k i.val = coordinate S (rowVector P i) := by
  rw [skeleton,dif_pos i.property]

omit [DecidableEq ι] in
theorem rowVector_dot (P : Mat S) (i : S) (x : Levels S → ℂ) :
    (coordinate S (rowVector P i)).ofLp ⬝ᵥ x = (P *ᵥ (x ∘ Sum.inl)) i := by
  rw [coord_dot]; rfl

theorem reference_ne (e : Others q ≃ Levels S) (hj : j ∉ S) (hk : k ∉ S) (hjk : j ≠ k) :
    cofactor e j (skeleton (1 : Mat S) k) ≠ 0 := by
  apply cofactor_ne
  intro x hx
  have ha : ∀ a : S, x (.inl a) = 0 := by
    intro a
    have h := hx a.val (fun he => hj (he ▸ a.property))
    rw [skeleton_on,rowVector_dot,Matrix.one_mulVec] at h
    exact h
  have hb : x (.inr none) = 0 := by
    have h := hx k hjk.symm
    rwa [skeleton,dif_neg hk,if_pos rfl,spike_dot] at h
  let T := (Sᶜ.erase j).erase k
  have hT : T.card = rest S := by
    have h1 : j ∈ Sᶜ := mem_compl.mpr hj
    have h2 : k ∈ Sᶜ.erase j := mem_erase.mpr ⟨hjk.symm,mem_compl.mpr hk⟩
    rw [show T = (Sᶜ.erase j).erase k from rfl,card_erase_of_mem h2,card_erase_of_mem h1,
      card_compl,rest]
    omega
  have hc : ∀ a : Fin (rest S), x (.inr (some a)) = 0 := by
    apply auxiliary_zero T hT
    intro i hi
    obtain ⟨hik,hij,hiS⟩ := (show i ≠ k ∧ i ≠ j ∧ i ∉ S by
      simpa [T] using hi)
    have h := hx i hij
    rwa [skeleton,dif_neg hiS,if_neg hik] at h
  funext a
  rcases a with a|(_|a)
  · exact ha a
  · exact hb
  exact hc a

def extend (P : Mat S) : Mat (Levels S) :=
  Matrix.fromBlocks P 0 0 (1 : Mat (Aux S))

theorem extend_det (P : Mat S) : (extend P).det = P.det := by
  rw [extend,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

omit [DecidableEq ι] in
theorem transform_aux (P : Mat S) (x : Local (Levels S)) (hx : ∀ s : S, x (.inl s) = 0) :
    transform (extend P) x = x := by
  have hz : x.ofLp ∘ Sum.inl = 0 := funext hx
  ext (s|a) <;> simp [transform,extend,Matrix.vecMul_fromBlocks,hz,hx]

theorem transform_unit (P : Mat S) (s : S) :
    transform (extend P) (coordinate S (rowVector 1 s)) = coordinate S (rowVector P s) := by
  ext (u|a) <;>
    simp [transform,extend,Matrix.vecMul_fromBlocks,coordinate,rowVector,Matrix.vecMul,dotProduct,
      Matrix.one_apply]

theorem skeleton_transform (P : Mat S) (k : ι) :
    transform (extend P) ∘ skeleton (1 : Mat S) k = skeleton P k := by
  funext i
  rw [Function.comp_apply,skeleton,skeleton]
  split
  · exact transform_unit _ _
  split
  · exact transform_aux P _ (fun _ => rfl)
  exact transform_aux P _ (fun _ => rfl)

theorem skeleton_cofactor (e : Others q ≃ Levels S) (P : Mat S) (j k : ι) :
    cofactor e j (skeleton P k) = cofactor e j (skeleton (1 : Mat S) k) * P.det := by
  rw [← skeleton_transform P k,cofactor_transform,extend_det]

end WBBoundary.Production
