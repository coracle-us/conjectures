import Forcing

/-! # Expanding the local change on each block independently -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

variable {S : Finset ι} {P : Mat S} {k : ι} {e : Others q ≃ Levels S}

open scoped Classical
variable {π : Setoid ι} {f : ι → ι} {y : ι → Local S}

def Partners (π : Setoid ι) (S : Finset ι) (f : ι → ι) : Prop :=
  ∀ j, j ∉ S → f j ∉ S ∧ j ≠ f j ∧ Quotient.mk π (f j) = Quotient.mk π j

abbrev Choice (π : Setoid ι) := Quotient π → Option ι

def template (f : ι → ι) (P : Mat S) (y : ι → Local S) (o : Option ι) (i : ι) :
    Local (Levels S) :=
  if h : i ∈ S then coordinate S (rowVector P ⟨i,h⟩) else
    match o with
    | none => extra S i
    | some j => if i = j then coordinate S (y i) else if i = f j then spike S else extra S i

def price (e : Others q ≃ Levels S) (f : ι → ι) (b : Quotient π) : Option ι → ℂ
  | none => 1
  | some j => if j ∉ S ∧ Quotient.mk π j = b then
      (cofactor e j (skeleton (1 : Mat S) (f j)))⁻¹ else 0

def cost (e : Others q ≃ Levels S) (f : ι → ι) (m : Choice π) : ℂ :=
  ∏ b : Quotient π, price e f b (m b)

def pieces (f : ι → ι) (P : Mat S) (y : ι → Local S) (m : Choice π) (i : ι) : Local (Levels S) :=
  template f P y (m (Quotient.mk π i)) i

def built (π : Setoid ι) (e : Others q ≃ Levels S) (f : ι → ι) (P : Mat S)
    (y : ι → Local S) : Ket ι (Levels S) :=
  ∑ m : Choice π, cost e f m • simple (pieces f P y m)

theorem built_blocks (π : Setoid ι) (e : Others q ≃ Levels S) (f : ι → ι)
    (P : Mat S) (y : ι → Local S) : BlockProduct π (built π e f P y) := by
  let a (b : Quotient π) (o : Option ι) (u : Word ι (Levels S)) : ℂ :=
    price e f b o * ∏ i : {i // Quotient.mk π i = b}, template f P y o i.val (u i.val)
  refine ⟨fun b u => ∑ o : Option ι, a b o u,?_,?_⟩
  · intro b u v h
    apply sum_congr rfl
    intro o _
    unfold a
    apply congrArg (_ * ·)
    exact prod_congr rfl (fun i _ => by rw [h i.val i.property])
  intro u
  change evaluation u (built π e f P y) = _
  rw [built,map_sum,Fintype.prod_sum]
  apply sum_congr rfl
  intro m _
  rw [map_smul,smul_eq_mul]
  change cost e f m * simple (pieces f P y m) u = ∏ b : Quotient π, a b (m b) u
  simp only [a,prod_mul_distrib,cost,simple_apply]
  apply congrArg (_ * ·)
  rw [← Fintype.prod_fiberwise (Quotient.mk π)
    (fun i => pieces f P y m i (u i))]
  apply prod_congr rfl
  intro b _
  apply prod_congr rfl
  intro i _
  rw [pieces,i.property]

theorem pieces_on (f : ι → ι) (P : Mat S) (y : ι → Local S) (m : Choice π) (a : S) :
    pieces f P y m a = coordinate S (rowVector P a) := by
  rw [pieces,template.eq_def,dif_pos a.property]

def single (π : Setoid ι) (j : ι) : Choice π :=
  Function.update (fun _ => none) (Quotient.mk π j) (some j)

omit [Fintype ι] [DecidableEq ι] in
theorem single_at (π : Setoid ι) (j : ι) : single π j (Quotient.mk π j) = some j :=
  Function.update_self _ _ _

theorem single_price (π : Setoid ι) (e : Others q ≃ Levels S) (f : ι → ι) (hj : j ∉ S) :
    cost e f (single π j) = (cofactor e j (skeleton (1 : Mat S) (f j)))⁻¹ := by
  rw [cost,prod_eq_single (Quotient.mk π j),single_at,price,if_pos ⟨hj,rfl⟩]
  · intro b _ hb
    rw [single,Function.update_of_ne hb,price]
  simp

theorem single_piece (hf : Partners π S f) (P : Mat S) (y : ι → Local S)
    (hj : j ∉ S) (hne : i ≠ j) :
    pieces f P y (single π j) i = skeleton P (f j) i := by
  rw [pieces,template.eq_def,skeleton]
  split
  · rfl
  by_cases h : Quotient.mk π i = Quotient.mk π j
  · rw [h,single_at]
    simp [hne]
  have hi : i ≠ f j := fun he => h (he.symm ▸ (hf _ hj).2.2)
  rw [single,Function.update_of_ne h]
  simp [hi]

end WBBoundary.Production
