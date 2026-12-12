import GramIdentity

/-! # Signed maximal minors for simple tensors -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

def simple (v : ι → Local β) : Ket ι β :=
  WithLp.toLp 2 (fun u => ∏ k, v k (u k))

omit [DecidableEq ι] [Fintype β] [DecidableEq β] in
theorem simple_apply (v : ι → Local β) (u : Word ι β) :
    simple v u = ∏ k, v k (u k) := rfl

omit [DecidableEq ι] [Fintype β] [DecidableEq β] in
theorem simple_blocks (π : Setoid ι) (v : ι → Local β) : BlockProduct π (simple v) :=
  Polar.simple π (fun i => (v i).ofLp)

omit [DecidableEq ι] [Fintype β] [DecidableEq β] in
theorem simple_act (σ : Perm ι) (v : ι → Local β) : act σ (simple v) = simple (v ∘ σ) := by
  ext u
  rw [act_apply,simple_apply,simple_apply]
  symm
  apply Fintype.prod_equiv σ
  intro k
  simp [move]

def evaluation (u : Word ι β) : Ket ι β →ₗ[ℂ] ℂ where
  toFun x := x u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype β] [DecidableEq β] in
theorem average_values (q i : ι) (x : Ket ι β) (u : Word ι β) :
    average q i x u = ∑ σ ∈ fiber q i, sgn σ * act σ x u := by
  change evaluation u (average q i x) = _
  rw [average_apply,map_sum]
  exact sum_congr rfl fun _ _ => rfl

theorem fixed_sum (q : ι) (f : Perm ι → ℂ) :
    ∑ σ ∈ fiber q q, f σ = ∑ τ : Perm (Others q), f (Perm.ofSubtype τ) := by
  symm
  apply sum_bij (fun τ _ => Perm.ofSubtype τ)
  · intro τ _
    exact mem_fiber.mpr (Perm.ofSubtype_apply_of_not_mem _ (by simp))
  · exact fun _ _ _ _ he => Perm.ofSubtype_injective he
  · intro σ hσ
    have hs := mem_fiber.mp hσ
    have hh : ∀ i, σ i ≠ q ↔ i ≠ q := fun i => not_congr
      (show σ i = q ↔ i = q by rw [← hs,σ.injective.eq_iff,hs])
    exact ⟨σ.subtypePerm hh,mem_univ _,Perm.ofSubtype_subtypePerm hh
      (fun i hi g => hi (by rw [g,hs]))⟩
  exact fun _ _ => rfl

def square (e : Others q ≃ β) (v : ι → Local β) : Mat (Others q) :=
  Matrix.of fun i k => v i.val (e k)

omit [Fintype β] [DecidableEq β] in
theorem simple_anchor (e : Others q ≃ β) (v : ι → Local β) :
    amplitude e q (simple v) = (square e v).det • v q := by
  ext a
  rw [amplitude_apply,average_values,fixed_sum,PiLp.smul_apply,smul_eq_mul,
    Matrix.det_apply',Finset.sum_mul]
  apply sum_congr rfl
  intro τ _
  have ht : Perm.ofSubtype τ q = q := Perm.ofSubtype_apply_of_not_mem _ (by simp)
  rw [simple_act,simple_apply,Fintype.prod_eq_mul_prod_subtype_ne _ q]
  have he : ∏ i : Others q, (v ∘ Perm.ofSubtype τ) i.val (fill q e.toEmbedding a i.val) =
      ∏ i, square e v (τ i) i := by
    apply prod_congr rfl
    intro i _
    rw [Function.comp_apply,Perm.ofSubtype_apply_coe,fill,dif_neg i.property]
    rfl
  rw [he,Function.comp_apply,ht,fill,dif_pos rfl,sgn,Perm.sign_ofSubtype]
  ring

def cofactor (e : Others q ≃ β) (i : ι) (v : ι → Local β) : ℂ :=
  sgn (swap q i) * (square e (v ∘ swap q i)).det

omit [Fintype β] [DecidableEq β] in
theorem simple_amplitude (e : Others q ≃ β) (i : ι) (v : ι → Local β) :
    amplitude e i (simple v) = cofactor e i v • v i := by
  have he := amplitude_act e q (swap q i) (simple v)
  rw [simple_act,simple_anchor,Function.comp_apply,swap_apply_left] at he
  rw [cofactor,← smul_smul,he,smul_smul,sgn_sq,one_smul]

end WBBoundary.Production
