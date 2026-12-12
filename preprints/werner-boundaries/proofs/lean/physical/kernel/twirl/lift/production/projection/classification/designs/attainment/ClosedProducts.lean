import WBDesigns

/-! # Polynomial identities characterizing block products -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Attainment
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {L : Set (Setoid ι)} {π : Setoid ι} {x : Ket ι β} {X : Operator ι β}

def patch (b : Quotient π) (u z : Word ι β) : Word ι β :=
  fun i => if Quotient.mk π i = b then u i else z i

omit [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem product_identity (hx : BlockProduct π x) (u z : Word ι β) :
    x z * (∏ b : Quotient π, x (patch b u z)) = x u * (x z)^Fintype.card (Quotient π) := by
  obtain ⟨a,ha,h⟩ := hx
  have he (b : Quotient π) : a b z * x (patch b u z) = a b u * x z := by
    have hb : a b (patch b u z) = a b u := ha _ _ _ (fun i hi => by simp [patch,hi])
    have ho : ∏ k ∈ univ.erase b, a k (patch b u z) = ∏ k ∈ univ.erase b, a k z := by
      apply prod_congr rfl
      intro k hk
      exact ha _ _ _ (fun i hi => by simp [patch,hi,(mem_erase.mp hk).1])
    rw [h,h,← mul_prod_erase _ (fun k => a k (patch b u z)) (mem_univ b),
      ← mul_prod_erase _ (fun k => a k z) (mem_univ b),hb,ho,mul_left_comm]
  have hm := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun b _ => he b)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,← h,← h] at hm
  exact hm

omit [DecidableEq β] [Nonempty β] in
theorem product_of_identity (q : ι)
    (h : ∀ u z : Word ι β,
      x z * (∏ b : Quotient π, x (patch b u z)) = x u * (x z)^Fintype.card (Quotient π)) :
    BlockProduct π x := by
  by_cases hz : ∃ z, x z ≠ 0
  · obtain ⟨z,hz⟩ := hz
    let a := fun (b : Quotient π) (u : Word ι β) => x (patch b u z) / x z
    let y : Ket ι β := WithLp.toLp 2 (fun u => ∏ b, a b u)
    have hy : BlockProduct π y := by
      refine ⟨a,?_,fun _ => rfl⟩
      intro b u v huv
      have he : patch b u z = patch b v z := by
        funext i
        by_cases hi : Quotient.mk π i = b
        · simp [patch,hi,huv i hi]
        simp [patch,hi]
      exact congrArg (fun w => x w / x z) he
    have he : x = (x z) • y := by
      ext u
      change x u = x z * ∏ b : Quotient π, x (patch b u z) / x z
      rw [prod_div_distrib,prod_const,card_univ,← mul_div_assoc,h,mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
    rw [he]
    exact scaled_block q _ hy
  push Not at hz
  have hx : x = 0 := by ext u; exact hz u
  have he := scaled_block q (0:ℂ) (simple_blocks π (0 : ι → Local β))
  rwa [zero_smul,← hx] at he

omit [DecidableEq β] [Nonempty β] in
theorem closed_products (q : ι) (π : Setoid ι) :
    IsClosed {x : Ket ι β | BlockProduct π x} := by
  have he : {x : Ket ι β | BlockProduct π x} =
      ⋂ u : Word ι β, ⋂ z : Word ι β,
        {x : Ket ι β | x z * (∏ b : Quotient π, x (patch b u z)) = x u * (x z)^Fintype.card (Quotient π)} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨product_identity,product_of_identity q⟩
  rw [he]
  apply isClosed_iInter
  intro u
  apply isClosed_iInter
  intro z
  exact isClosed_eq (by fun_prop) (by fun_prop)

omit [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem continuous_proj : Continuous (proj (α:=ι) (β:=β)) := by
  apply continuous_matrix
  intro u z
  simp only [proj,Matrix.of_apply]
  fun_prop

def units (β : Type) [Fintype β] (L : Set (Setoid ι)) : Set (Operator ι β) :=
  {X | ∃ π ∈ L, ∃ x : Ket ι β, BlockProduct π x ∧ ‖x‖ = 1 ∧ proj x = X}

omit [DecidableEq β] [Nonempty β] in
theorem compact_units (q : ι) (L : Set (Setoid ι)) : IsCompact (units β L) := by
  have he : units β L = ⋃ π ∈ L, proj '' (Metric.sphere (0 : Ket ι β) 1 ∩
      {x : Ket ι β | BlockProduct π x}) := by
    ext X
    simp only [units,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_image,Set.mem_inter_iff,
      Metric.mem_sphere,dist_zero_right]
    constructor
    · rintro ⟨π,hπ,x,hx,hn,hX⟩
      exact ⟨π,hπ,x,⟨hn,hx⟩,hX⟩
    rintro ⟨π,hπ,x,⟨hn,hx⟩,hX⟩
    exact ⟨π,hπ,x,hx,hn,hX⟩
  let : Finite (Setoid ι) := Finite.of_injective (@Setoid.r ι)
    (fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun (congrFun h i) j))
  rw [he]
  exact (Set.toFinite L).isCompact_biUnion (fun π _ =>
    ((isCompact_sphere _ _).inter_right (closed_products q π)).image continuous_proj)

end WBBoundary.Attainment
