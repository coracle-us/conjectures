import WBAttainment

/-! # Tracing out the complement of an arbitrary set of sites -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Marginals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}

abbrev Outside (S : Finset ι) := {i : ι // i ∉ S}

def splitWord (S : Finset ι) (β : Type) :
    Word ι β ≃ Word ↥S β × Word (Outside S) β :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => β)

def glue (S : Finset ι) (u : Word ↥S β) (z : Word (Outside S) β) : Word ι β :=
  (splitWord S β).symm (u,z)

omit [Fintype ι] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem glue_left (u : Word ↥S β) (z : Word (Outside S) β) (i : S) :
    glue S u z i.val = u i := by
  unfold glue splitWord
  rw [Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos i.property]

omit [Fintype ι] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem glue_right (u : Word ↥S β) (z : Word (Outside S) β) (i : Outside S) :
    glue S u z i.val = z i := by
  unfold glue splitWord
  rw [Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg i.property]

omit [DecidableEq β] [Nonempty β] in
theorem sum_split (S : Finset ι) (g : Word ι β → ℂ) :
    ∑ u, g u = ∑ u, ∑ z, g (glue S u z) := by
  rw [← Equiv.sum_comp (splitWord S β).symm g,Fintype.sum_prod_type]
  rfl

def marginal (S : Finset ι) : Operator ι β →ₗ[ℝ] Operator ↥S β where
  toFun X := Matrix.of fun u v => ∑ z, X (glue S u z) (glue S v z)
  map_add' X Y := by ext; simp [sum_add_distrib]
  map_smul' a X := by ext; simp [Finset.smul_sum]

omit [DecidableEq β] [Nonempty β] in
theorem marginal_entry (S : Finset ι) (X : Operator ι β) (u v : Word ↥S β) :
    marginal S X u v = ∑ z, X (glue S u z) (glue S v z) := rfl

omit [DecidableEq β] [Nonempty β] in
theorem marginal_trace (S : Finset ι) (X : Operator ι β) :
    (marginal S X).trace = X.trace :=
  (sum_split S (fun w => X w w)).symm

omit [DecidableEq β] [Nonempty β] in
theorem marginal_hermitian (S : Finset ι) (hx : X.IsHermitian) :
    (marginal S X).IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply,marginal_entry,marginal_entry,star_sum]
  exact sum_congr rfl (fun _ _ => hx.apply _ _)

omit [Nonempty β] in
theorem marginal_one (S : Finset ι) :
    marginal S (1 : Operator ι β) =
      (Fintype.card (Word (Outside S) β):ℝ) • (1 : Operator ↥S β) := by
  ext u v
  simp [marginal_entry,Matrix.one_apply,glue,Complex.real_smul]

theorem marginal_white (S : Finset ι) :
    marginal S (white ι β) = white ↥S β := by
  have he : Fintype.card (Word ι β) =
      Fintype.card (Word ↥S β) * Fintype.card (Word (Outside S) β) :=
    (Fintype.card_congr (splitWord S β)).trans (Fintype.card_prod _ _)
  have hn : (Fintype.card (Word (Outside S) β):ℝ) ≠ 0 := by positivity
  rw [white,white,map_smul,marginal_one,smul_smul,he,Nat.cast_mul,mul_inv,
    mul_assoc,inv_mul_cancel₀ hn,mul_one]

omit [Nonempty β] in
theorem read_entries (X : Operator ι β) (σ : Perm ι) :
    readings X σ = ∑ u, X u (move σ u) := by
  simp [readings,trace,Matrix.mul_apply,P,mul_ite]

omit [Fintype ι] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem move_glue (σ : Perm ↥S) (u : Word ↥S β) (z : Word (Outside S) β) :
    move (Perm.ofSubtype σ) (glue S u z) = glue S (move σ u) z := by
  funext i
  change glue S u z (Perm.ofSubtype σ i) = _
  by_cases hi : i ∈ S
  · let a : S := ⟨i,hi⟩
    change glue S u z (Perm.ofSubtype σ a.val) = glue S (move σ u) z a.val
    rw [Perm.ofSubtype_apply_coe,glue_left,glue_left]
    rfl
  let a : Outside S := ⟨i,hi⟩
  rw [Perm.ofSubtype_apply_of_not_mem _ hi]
  exact (glue_right _ _ a).trans (glue_right _ _ a).symm

omit [Nonempty β] in
theorem marginal_read (S : Finset ι) (X : Operator ι β) (σ : Perm ↥S) :
    readings (marginal S X) σ = readings X (Perm.ofSubtype σ) := by
  rw [read_entries,read_entries,sum_split S (fun u => X u (move (Perm.ofSubtype σ) u))]
  simp only [marginal_entry,move_glue]

end WBBoundary.Marginals
