import Interpolation

/-!
# The commutant of the site permutations

The (u,v) entry of a collective tensor power depends only on the
multiplicities of each letter pair in (u,v). One matrix with an entry
changed from one to two detects each such multiplicity. Matching them
produces a single site permutation from equivalences of the fibers.
The finite interpolation lemma now identifies the commutant.
-/

set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace WBBoundary.Collective

open WBDispersion WBDispersion.Permutations

abbrev WordPair (ι α : Type) := Word ι α × Word ι α

variable {ι α : Type} [Fintype ι]

def powerOp (A : Square α) : Operator ι α := collective ι A

def permOp [DecidableEq α] (π : Equiv.Perm ι) : Operator ι α := P α π⁻¹

def permSpace (ι α : Type) [Fintype ι] [DecidableEq α] : Submodule ℂ (Operator ι α) :=
  Submodule.span ℂ (Set.range (@permOp ι α _ _))

theorem permOp_one [DecidableEq α] : permOp (1:Equiv.Perm ι) = (1 : Operator ι α) := by
  rw [permOp,inv_one,P_one]

theorem permOp_product [DecidableEq α] [Fintype α] [DecidableEq ι] (π σ : Equiv.Perm ι) :
    (permOp π : Operator ι α) * permOp (α:=α) σ = permOp (α:=α) (π*σ) := by
  rw [permOp,permOp,permOp,P_mul,_root_.mul_inv_rev]

def table (X : Square α) (p : WordPair ι α) : ℂ := powerOp X p.1 p.2

def asOperator (f : WordPair ι α → ℂ) : Operator ι α := Matrix.of fun u v => f (u,v)

def tableSpace (ι α : Type) [Fintype ι] : Submodule ℂ (WordPair ι α → ℂ) :=
  Submodule.span ℂ (Set.range (table (ι:=ι) (α := α)))

theorem table_one : 1 ∈ tableSpace ι α := by
  apply Submodule.subset_span
  refine ⟨Matrix.of fun _ _ => 1,?_⟩
  funext p
  simp [table,powerOp,collective]

theorem table_product (A B : Square α) : ∃ C, table (ι:=ι) C = table A * table B := by
  refine ⟨Matrix.of fun i j => A i j * B i j,?_⟩
  funext p
  simp only [table, powerOp,collective, Matrix.of_apply, Pi.mul_apply, prod_mul_distrib]

theorem table_closed (f : WordPair ι α → ℂ) (hf : f ∈ tableSpace ι α)
    (g : WordPair ι α → ℂ) (hg : g ∈ tableSpace ι α) : f*g ∈ tableSpace ι α :=
  span_pointwise_closed (table (ι:=ι)) table_product f hf g hg

def pairedLetter (p : WordPair ι α) (i : ι) : α × α := (p.1 i,p.2 i)

variable [DecidableEq α]

def mark (c : α × α) : Square α :=
  Matrix.of fun i j => if (i,j) = c then 2 else 1

theorem marked_entry (c : α × α) (p : WordPair ι α) :
    table (mark c) p = (2:ℂ) ^ Fintype.card {i : ι // pairedLetter p i = c} := by
  rw [Fintype.card_subtype]
  change (∏ i, if pairedLetter p i = c then (2:ℂ) else 1) = _
  rw [prod_ite]
  simp

theorem same_fibers {p q : WordPair ι α} (h : ∀ X : Square α, table X p = table X q)
    (c : α × α) : Fintype.card {i : ι // pairedLetter p i = c} =
      Fintype.card {i : ι // pairedLetter q i = c} := by
  have he := h (mark c)
  rw [marked_entry,marked_entry] at he
  apply (pow_right_strictMono₀ (show 1 < (2:ℕ) by decide)).injective
  exact_mod_cast he

theorem common_permutation {p q : WordPair ι α} (h : ∀ X : Square α, table X p = table X q) :
    ∃ π : Equiv.Perm ι, q.1 ∘ π = p.1 ∧ q.2 ∘ π = p.2 := by
  let e (c : α × α) := Fintype.equivOfCardEq (same_fibers h c)
  refine ⟨Equiv.ofFiberEquiv e,?_,?_⟩
  · exact funext fun i => congrArg Prod.fst (Equiv.ofFiberEquiv_map e i)
  · exact funext fun i => congrArg Prod.snd (Equiv.ofFiberEquiv_map e i)

variable [Fintype α] [DecidableEq ι]

theorem common_entries {Y : Operator ι α} (h : ∀ π : Equiv.Perm ι, permOp π * Y = Y * permOp π)
    (u v : Word ι α) (π : Equiv.Perm ι) : Y (u ∘ π) (v ∘ π) = Y u v := by
  have he := congrFun (congrFun (h π) u) (v ∘ π)
  simp only [permOp,P,Matrix.mul_apply,Matrix.of_apply] at he
  have heq : move π⁻¹ (v ∘ π) = v := by funext k; simp [move]
  simp only [move_eq π⁻¹ u,inv_inv,heq,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,
    Finset.sum_ite_eq',mem_univ,if_true] at he
  exact he

theorem commutant_table {Y : Operator ι α} (h : ∀ π : Equiv.Perm ι, permOp π * Y = Y * permOp π) :
    (fun p : WordPair ι α => Y p.1 p.2) ∈ tableSpace ι α := by
  apply finite_interpolation _ table_one table_closed
  intro p q he
  have htab (X : Square α) := he (table X) (Submodule.subset_span ⟨X,rfl⟩)
  obtain ⟨π,h₁,h₂⟩ := common_permutation htab
  rw [← h₁,← h₂,common_entries h]

omit [DecidableEq α] in
theorem commute_table {X : Operator ι α} (h : ∀ A : Square α, X * powerOp A = powerOp A * X)
    {f : WordPair ι α → ℂ} (hf : f ∈ tableSpace ι α) :
    X * asOperator f = asOperator f * X := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨A,rfl⟩ := hf
    exact h A
  | zero => change X * 0 = 0 * X; simp
  | add f g _ _ ih ik =>
    change X * (asOperator f + asOperator g) = (asOperator f + asOperator g) * X
    rw [Matrix.mul_add,Matrix.add_mul,ih,ik]
  | smul t f _ ih =>
    change X * (t • asOperator f) = (t • asOperator f) * X
    rw [mul_smul_comm,smul_mul_assoc,ih]

theorem tensor_commutant {X : Operator ι α}
    (h : ∀ A : Square α, X * powerOp A = powerOp A * X) : X ∈ permSpace ι α := by
  apply finite_bicommutant (V := permOp) permOp_one permOp_product
  intro Y hy
  exact commute_table h (commutant_table hy)

end WBBoundary.Collective
