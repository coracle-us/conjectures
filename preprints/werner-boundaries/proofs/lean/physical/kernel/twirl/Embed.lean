import LocalActions

/-! # Isometric embedding into a larger local dimension -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
open scoped ComplexConjugate
namespace WBBoundary.Collective
variable {ι α β γ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {A : Matrix β α ℂ}

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem parallel_mul (A : Matrix γ β ℂ) (B : Matrix β α ℂ) :
    parallel ι A * parallel ι B = parallel ι (A * B) := by
  ext x y
  simp only [parallel,Matrix.of_apply,Matrix.mul_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : ι) (k : β) => A (x i) k * B k (y i))).symm

omit [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem parallel_star (A : Matrix β α ℂ) : (parallel ι A)ᴴ = parallel ι Aᴴ := by
  ext x y
  simp [parallel]

omit [Fintype α] [DecidableEq β] in
theorem parallel_isometry (ha : Aᴴ * A = 1) :
    (parallel ι A)ᴴ * parallel ι A = 1 := by
  rw [parallel_star,parallel_mul,ha]
  exact collective_one

theorem parallel_commute (A : Matrix β α ℂ) (σ : Perm ι) :
    parallel ι A * P α σ = P β σ * parallel ι A := by
  ext x y
  simp only [Matrix.mul_apply,P,Matrix.of_apply]
  conv_rhs => simp only [move_eq σ x]
  simp only [ite_mul,mul_ite,mul_one,one_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,parallel,Matrix.of_apply]
  apply Fintype.prod_equiv σ
  intro i
  change A (x i) (y (σ i)) = A (x (σ⁻¹ (σ i))) (y (σ i))
  rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]

theorem transport_read (ha : Aᴴ * A = 1) (X : Operator ι α) :
    readings (transport A X) = readings X := by
  funext σ
  rw [readings,readings,transport,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,← parallel_commute,
    ← Matrix.mul_assoc (parallel ι A)ᴴ,parallel_isometry ha,Matrix.one_mul]

theorem transport_Y (ha : Aᴴ * A = 1) (X : Operator ι α) : Y (transport A X) = Y X := by
  rw [Y,Y,transport_read ha]

omit [DecidableEq β] in
theorem transport_trace (ha : Aᴴ * A = 1) (X : Operator ι α) :
    trace (transport A X) = trace X := by
  rw [transport,Matrix.trace_mul_comm,← Matrix.mul_assoc,parallel_isometry ha,Matrix.one_mul]

def embedding (e : α ↪ β) : Matrix β α ℂ := Matrix.of fun b a => if b = e a then 1 else 0

omit [Fintype α] in
theorem embedding_isometry (e : α ↪ β) : (embedding e)ᴴ * embedding e = 1 := by
  ext i j
  simp [embedding,Matrix.mul_apply,Matrix.one_apply,eq_comm]

variable [Nonempty β]

def liftMap (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix β α ℂ) :
    Operator ι α →ₗ[ℝ] Operator ι β where
  toFun X := twirl (transport A X)
  map_add' X Y := by rw [transport,Matrix.mul_add,Matrix.add_mul,twirl_add]; rfl
  map_smul' s X := by rw [transport,Matrix.mul_smul,Matrix.smul_mul,twirl_smul]; rfl

theorem lift_read (ha : Aᴴ * A = 1) (X : Operator ι α) :
    readings (liftMap ι A X) = readings X := (twirl_read _).trans (transport_read ha X)

theorem lift_Y (ha : Aᴴ * A = 1) (X : Operator ι α) :
    Y (liftMap ι A X) = Y X := (twirl_Y _).trans (transport_Y ha X)

theorem lift_trace (ha : Aᴴ * A = 1) (X : Operator ι α) :
    trace (liftMap ι A X) = trace X := (twirl_trace _).trans (transport_trace ha X)

omit [DecidableEq α] in
theorem lift_tested [Nonempty α] {L : Set (Setoid ι)} {X : Operator ι α}
    (hx : X ∈ tested α L) (A : Matrix β α ℂ) : liftMap ι A X ∈ tested β L :=
  twirl_tested (transport_tested A hx)

omit [DecidableEq α] in
theorem lift_hermitian {X : Operator ι α} (hx : X.IsHermitian) (A : Matrix β α ℂ) :
    (liftMap ι A X).IsHermitian := by
  apply twirl_hermitian
  change (parallel ι A * X * (parallel ι A)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hx.eq,← Matrix.mul_assoc]
  rfl

end WBBoundary.Collective
