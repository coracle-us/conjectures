import Twirl

/-! # Local rectangular maps preserve partition products -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
open scoped ComplexConjugate ComplexOrder
namespace WBBoundary.Collective
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Nonempty α] [Fintype β] [DecidableEq β]

def parallel (ι : Type) [Fintype ι] (A : Matrix β α ℂ) :
    Matrix (Word ι β) (Word ι α) ℂ := Matrix.of fun u v => ∏ i, A (u i) (v i)

def transport (A : Matrix β α ℂ) (X : Operator ι α) : Operator ι β :=
  parallel ι A * X * (parallel ι A)ᴴ

def transform (A : Matrix β α ℂ) (x : Ket ι α) : Ket ι β :=
  WithLp.toLp 2 (parallel ι A *ᵥ x.ofLp)

def splitWord (π : Setoid ι) (α : Type) :
    Word ι α ≃ ∀ b : Quotient π, {i // Quotient.mk π i = b} → α where
  toFun w _ i := w i.val
  invFun v i := v (Quotient.mk π i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv v := by
    funext b i
    obtain ⟨i,rfl⟩ := i
    rfl

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem transform_product {π : Setoid ι} {x : Ket ι α} (hx : BlockProduct π x)
    (A : Matrix β α ℂ) : BlockProduct π (transform A x) := by
  classical
  obtain ⟨a,ha,hx'⟩ := hx
  obtain ⟨b₀⟩ := ‹Nonempty α›
  let pad (b : Quotient π) (z : {i // Quotient.mk π i = b} → α) (i : ι) :=
    if h : Quotient.mk π i = b then z ⟨i,h⟩ else b₀
  let g (u : Word ι β) (b : Quotient π) (z : {i // Quotient.mk π i = b} → α) :=
    (∏ i : {i // Quotient.mk π i = b}, A (u i.val) (z i)) * a b (pad b z)
  refine ⟨fun b u => ∑ z, g u b z, ?_,?_⟩
  · intro b u v huv
    apply sum_congr rfl
    intro z _
    unfold g
    exact congrArg (· * a b (pad b z)) (prod_congr rfl (fun i _ => by rw [huv i.val i.property]))
  intro u
  rw [Fintype.prod_sum (g u)]
  change (∑ w, (parallel ι A u w) * x w) = _
  apply Fintype.sum_equiv (splitWord π α)
  intro w
  have he (b : Quotient π) : a b (pad b (splitWord π α w b)) = a b w := by
    apply ha
    intro i hi
    simp [pad,hi,splitWord]
  unfold g
  rw [prod_mul_distrib]
  simp only [he,← hx']
  exact congrArg (· * x w) (Fintype.prod_fiberwise (Quotient.mk π) (fun i => A (u i) (w i))).symm

omit [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] in
theorem transport_proj (A : Matrix β α ℂ) (x : Ket ι α) :
    transport A (proj x) = proj (transform A x) := by
  change parallel ι A * vecMulVec x.ofLp (star x.ofLp) * (parallel ι A)ᴴ =
    vecMulVec (parallel ι A *ᵥ x.ofLp) (star (parallel ι A *ᵥ x.ofLp))
  rw [mul_vecMulVec,vecMulVec_mul,star_mulVec]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem transport_tested (A : Matrix β α ℂ) {L : Set (Setoid ι)}
    {X : Operator ι α} (hx : X ∈ tested α L) : transport A X ∈ tested β L := by
  induction hx using Submodule.span_induction with
  | mem X h =>
    obtain ⟨π,hπ,x,hx,rfl⟩ := h
    rw [transport_proj]
    exact PointedCone.subset_hull ⟨π,hπ,_,transform_product hx A,rfl⟩
  | zero =>
    rw [transport,Matrix.mul_zero,Matrix.zero_mul]
    exact Submodule.zero_mem _
  | add X Y _ _ hX hY =>
    rw [transport,Matrix.mul_add,Matrix.add_mul]
    exact Submodule.add_mem _ hX hY
  | smul c X _ hX =>
    change transport A (c.val • X) ∈ _
    rw [transport,Matrix.mul_smul,Matrix.smul_mul]
    exact PointedCone.smul_mem _ c.property hX

theorem twirl_tested {L : Set (Setoid ι)} {X : Operator ι α} (hx : X ∈ tested α L) :
    twirl X ∈ tested α L := by
  obtain ⟨γ,fg,w,z,hw,_,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp (in_orbit_hull X)
  rw [← he]
  refine Submodule.sum_mem _ (fun j _ => PointedCone.smul_mem _ (hw j) ?_)
  obtain ⟨U,_,hU⟩ := hz j
  rw [← hU]
  exact transport_tested U hx

omit [DecidableEq ι] [DecidableEq α] [Nonempty α] in
theorem tested_positive {L : Set (Setoid ι)} {X : Operator ι α} (hx : X ∈ tested α L) :
    X.PosSemidef := by
  induction hx using Submodule.span_induction with
  | mem X h =>
    obtain ⟨_,_,x,_,rfl⟩ := h
    exact proj_psd x
  | zero => exact Matrix.PosSemidef.zero
  | add X Y _ _ hX hY => exact hX.add hY
  | smul c X _ hX => exact hX.smul c.property

end WBBoundary.Collective
