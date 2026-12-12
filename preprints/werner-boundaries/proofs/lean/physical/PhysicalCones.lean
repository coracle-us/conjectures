import BlockFactor

/-! # Unnormalized list tests on the physical tensor space -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder MatrixOrder
namespace WBBoundary.Physical
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
  {a r k : ℕ} {C : ℝ} {L : Set (Setoid α)} {X : Operator α β}

def atoms (β : Type*) (L : Set (Setoid α)) : Set (Operator α β) :=
  {X | ∃ π ∈ L, ∃ x : Ket α β, BlockProduct π x ∧ proj x = X}

def tested (β : Type*) (L : Set (Setoid α)) : PointedCone ℝ (Operator α β) :=
  PointedCone.hull ℝ (atoms β L)

def AtLeast (k : ℕ) (L : Set (Setoid α)) : Prop :=
  ∀ π ∈ L, k ≤ (singles π).card

theorem generated (c : Circuits α r C) (hL : AtLeast k L) (hn : 0 < Fintype.card α) :
    (observables β c).Generated c k (H α) (Local β) (Ket α β) (atoms β L) := by
  rintro _ ⟨π,hπ,x,hx,rfl⟩
  obtain ⟨U,hU,hk⟩ := exists_subset_card_eq (hL π hπ)
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨v,hv⟩ := (hx.extract hU).model q
  refine ⟨U,v,_,_,hk,hv,?_,R_proj c q x,K_proj c q x⟩
  rw [mass_proj,mul_pow,Real.sq_sqrt (H_pos _).le]

theorem quadratic (c : Circuits α r C) (hL : AtLeast (r+1) L)
    (hn : r+1 < Fintype.card α) (hx : X ∈ tested β L) :
    (observables β c).R X ^ 2 ≤
      B (Fintype.card α) r C (H α) * X.trace.re * (observables β c).K X := by
  have he := ((generated c hL (by omega)).quadratic hn hx).le
  rw [mass_apply,pow_one] at he
  exact he

theorem power (c : Circuits α r C) (hL : AtLeast (r+a) L)
    (hn : r+a < Fintype.card α) (hx : X ∈ tested β L) :
    (observables β c).R X ^ (a+1) ≤
      D (Fintype.card α) r a C (H α) * X.trace.re * (observables β c).K X ^ a :=
  ((generated c hL (by omega)).power hn hx).le

omit [Nonempty β] in
theorem positive_decomposition (hx : X.PosSemidef) :
    ∃ v : Word α β → Ket α β, X = ∑ w, proj (v w) := by
  obtain ⟨A,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  refine ⟨fun w => WithLp.toLp 2 (fun u => conj (A w u)),?_⟩
  ext u v
  simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.sum_apply,proj]

omit [Nonempty β] in
theorem positive_bounds (c : Circuits α r C) (q : α) (hx : X.PosSemidef) :
    0 ≤ (observables β c).R X ∧ (observables β c).R X ≤ H α * X.trace.re ∧
      0 ≤ (observables β c).K X ∧ (observables β c).K X ≤
        Kmax (Fintype.card α) r C (H α) * X.trace.re := by
  obtain ⟨v,hv⟩ := positive_decomposition hx
  have hm : X ∈ PointedCone.hull ℝ (Set.range (proj (α:=α) (β:=β))) := by
    rw [hv]
    exact Submodule.sum_mem _ (fun w _ => PointedCone.subset_hull ⟨v w,rfl⟩)
  apply Readings.noise_bounds (L := observables β c) (Y := Ket α β) c _ hm
  rintro _ ⟨x,rfl⟩
  refine ⟨_,R_proj c q x,K_proj c q x,?_⟩
  rw [mass_proj]
  exact energy q x

omit [Nonempty β] in
theorem Y_positive (q : α) (hx : X.PosSemidef) : (Y X).PosSemidef := by
  obtain ⟨v,rfl⟩ := positive_decomposition hx
  rw [← Matrix.nonneg_iff_posSemidef]
  change 0 ≤ Ymap α β (∑ w, proj (v w))
  rw [map_sum]
  refine sum_nonneg (fun w _ => Matrix.PosSemidef.nonneg ?_)
  change (Y (proj (v w))).PosSemidef
  rw [Y_proj q]
  let M : Matrix (Word α β) α ℂ := Matrix.of fun u i => output q i (v w) u
  have he : gramOf (fun i => output q i (v w)) = Mᴴ * M := by
    ext i j
    simp only [gramOf,Matrix.of_apply,PiLp.inner_apply,RCLike.inner_apply,
      Matrix.mul_apply,Matrix.conjTranspose_apply,M,Complex.star_def]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he]
  exact posSemidef_conjTranspose_mul_self M

end WBBoundary.Physical
