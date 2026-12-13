import Schmidt

/-! Rectangular factorization with both inverses and the rank of a tensor ket. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix WithLp
open scoped Kronecker

abbrev Ket (A B : Type) := Matrix A B ℂ

variable {A B K L : Type} [Fintype A] [Fintype B] [Fintype K] [Fintype L]

/-- Extend the frozen square image-frame argument to arbitrary rectangular kets.
The column preimages provide the other inverse. -/
theorem split (E : Ket A B) :
    ∃ U : Ket A (Fin E.rank), ∃ V : Ket (Fin E.rank) B,
    ∃ R : Ket B (Fin E.rank), U * V = E ∧ Uᴴ * U = 1 ∧ V * R = 1 := by
  classical
  let W := LinearMap.range (toLpLin 2 2 E)
  have hW : Module.finrank ℂ W = E.rank := by
    unfold W
    rw [toLpLin_eq_toLin,←rank_eq_finrank_range_toLin]
  let D := (stdOrthonormalBasis ℂ W).reindex (finCongr hW)
  let U : Ket A (Fin E.rank) := Matrix.of fun i t => (D t).val i
  have hcol (j : B) : toLp 2 (E.col j) ∈ W := by
    refine ⟨toLp 2 (Pi.single j (1:ℂ)),?_⟩
    rw [toLpLin_toLp,toLin'_apply,mulVec_single_one]
  let v (j : B) : W := ⟨toLp 2 (E.col j),hcol j⟩
  have hcoord (t : Fin E.rank) (j : B) :
      (D.repr (v j)) t = (Uᴴ * E) t j := by
    rw [D.repr_apply_apply,Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
    rfl
  have hU : Uᴴ * U = 1 := by
    ext s t
    have h := orthonormal_iff_ite.mp D.orthonormal s t
    rw [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
    rw [Matrix.one_apply]
    exact h
  have hf (t : Fin E.rank) : ∃ x : B → ℂ, E *ᵥ x = (D t).val.ofLp := by
    obtain ⟨x,hx⟩ := (D t).property
    exact ⟨x.ofLp,congrArg ofLp hx⟩
  choose x hx using hf
  let R : Ket B (Fin E.rank) := Matrix.of fun i j => x j i
  have hR : E * R = U := by
    ext i j
    exact congrFun (hx j) i
  refine ⟨U,Uᴴ * E,R,?_,hU,?_⟩
  · ext i j
    have h := congrArg (fun w : W => w.val i) (D.sum_repr (v j))
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,ofLp_sum,ofLp_smul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hcoord] at h
    rw [mul_apply]
    apply Eq.trans _ (show (∑ t, (Uᴴ * E) t j * U i t) = E i j from h)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [Matrix.mul_assoc,hR,hU]

omit [Fintype A] in theorem rank_through (U : Ket A K) (V : Ket K B) : (U * V).rank ≤ Fintype.card K :=
  (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem rank_kronecker (M : Ket A B) (N : Ket K L) :
    (M ⊗ₖ N).rank = M.rank * N.rank := by
  obtain ⟨U,V,R,hM,hU,hR⟩ := split M
  obtain ⟨X,Y,S,hN,hX,hS⟩ := split N
  apply Nat.le_antisymm
  · have h := rank_through (U ⊗ₖ X) (V ⊗ₖ Y)
    rw [←mul_kronecker_mul,hM,hN,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    exact h
  · have h := (rank_mul_le_left ((Uᴴ ⊗ₖ Xᴴ) * (M ⊗ₖ N)) (R ⊗ₖ S)).trans
      (rank_mul_le_right _ _)
    have hi : (Uᴴ ⊗ₖ Xᴴ) * (M ⊗ₖ N) * (R ⊗ₖ S) = 1 := by
      rw [←mul_kronecker_mul,←mul_kronecker_mul]
      have h1 : Uᴴ * M * R = 1 := by
        calc
          _ = Uᴴ * (U * V) * R := by rw [hM]
          _ = 1 := by rw [←Matrix.mul_assoc,hU,Matrix.one_mul,hR]
      have h2 : Xᴴ * N * S = 1 := by
        calc
          _ = Xᴴ * (X * Y) * S := by rw [hN]
          _ = 1 := by rw [←Matrix.mul_assoc,hX,Matrix.one_mul,hS]
      rw [h1,h2,one_kronecker_one]
    rw [hi,rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    exact h

theorem factor {M : Ket A B} (h : M.rank ≤ Fintype.card K) :
    ∃ U : Ket A K, ∃ V : Ket K B, U * V = M := by
  classical
  obtain ⟨U,V,R,hM,_,_⟩ := split M
  let e (i : Fin M.rank) : K := (Fintype.equivFin K).symm (Fin.castLE h i)
  have he : Function.Injective e := fun _ _ h' =>
    Fin.ext (congrArg (@Fin.val (Fintype.card K)) ((Fintype.equivFin K).symm.injective h'))
  let J : Ket K (Fin M.rank) := Matrix.of fun i j => if i = e j then 1 else 0
  have hJ : Jᴴ * J = 1 := by
    ext i j
    simp [mul_apply,J,Matrix.one_apply,he.eq_iff,eq_comm]
  exact ⟨U * Jᴴ,J * V,by rw [Matrix.mul_assoc,←Matrix.mul_assoc Jᴴ,hJ,Matrix.one_mul,hM]⟩

theorem factor_fin {M : Ket A B} {r : ℕ} (h : M.rank ≤ r) :
    ∃ U : Ket A (Fin r), ∃ V : Ket (Fin r) B, U * V = M :=
  factor (by simpa using h)

end Multiplier
