import TraceActions

/-! # Distinct words in sufficiently many levels -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Marginals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}


omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α] in
theorem move_injective (e : ι ↪ α) :
    Function.Injective (fun σ : Perm ι => move σ (e : Word ι α)) := by
  intro σ τ h
  ext i
  exact e.injective (congrFun h i)

def interpolant (e : ι ↪ α) (f : Perm ι → ℂ) : Operator ι α :=
  Matrix.of fun u v => if u = (e : Word ι α) then
    ∑ τ : Perm ι, if v = move τ (e : Word ι α) then f τ else 0 else 0

omit [Nonempty α] in
theorem interpolant_read (e : ι ↪ α) (f : Perm ι → ℂ) :
    readings (interpolant e f) = f := by
  funext σ
  rw [read_entries]
  have hinj : ∀ τ, move σ (e : Word ι α) = move τ (e : Word ι α) ↔ σ = τ :=
    fun _ => (move_injective e).eq_iff
  simp [interpolant,hinj]

omit [Nonempty α] in
theorem recover_small (ha : Aᴴ * A = 1) (h : Fintype.card ι ≤ Fintype.card α)
    (hx : Werner X) (hh : X.IsHermitian) :
    ∃ R : Operator ι α, R.IsHermitian ∧ liftMap ι A R = X := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨_,Kernel.sym_hermitian _,recover ha hx (Kernel.sym_preserves hh
    (interpolant_read e _))⟩

def basisWord (u : Word ι β) : Ket ι β :=
  WithLp.toLp 2 (fun v => if v = u then 1 else 0)

omit [DecidableEq ι] [Fintype β] [Nonempty β] in
theorem basis_entry (u v : Word ι β) : basisWord u v = if v = u then 1 else 0 := rfl

omit [DecidableEq ι] [Fintype β] [Nonempty β] in
theorem basis_product (u : Word ι β) (π : Setoid ι) : BlockProduct π (basisWord u) := by
  have he : basisWord u = (WithLp.toLp 2 (fun v : Word ι β =>
      ∏ i, if v i = u i then (1:ℂ) else 0) : Ket ι β) := by
    ext v
    simp [basis_entry,Fintype.prod_ite_zero,funext_iff]
  rw [he]
  exact Polar.simple π (fun i b => if b = u i then 1 else 0)

omit [Nonempty β] in
theorem basis_read (e : ι ↪ β) (σ : Perm ι) :
    readings (proj (basisWord (e : Word ι β))) σ = if σ = 1 then 1 else 0 := by
  have he : move σ (e : Word ι β) = (e : Word ι β) ↔ σ = 1 :=
    (move_injective e).eq_iff (b:=1)
  rw [read_entries]
  rw [sum_eq_single (e : Word ι β)]
  · simp [proj,basis_entry,he]
  · intro v _ h
    simp [proj,basis_entry,h]
  · simp

def independent (e : ι ↪ β) : Operator ι β := twirl (proj (basisWord (e : Word ι β)))

theorem independent_tested (e : ι ↪ β) {L : Set (Setoid ι)} (hL : L.Nonempty) :
    independent e ∈ tested β L := by
  obtain ⟨π,hπ⟩ := hL
  exact twirl_tested (PointedCone.subset_hull ⟨π,hπ,_,basis_product _ π,rfl⟩)

theorem independent_anti (e : ι ↪ β) : Kernel.anti (independent e) = 1 := by
  simp [Kernel.anti,independent,twirl_read,basis_read,mul_ite,sgn_one]

end WBBoundary.Marginals
