import Multiplier.Compose

/-! Local basis permutations, reassociation and dimension splitting. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

variable {A B K : Type}
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem OneWay.relabel (e : B ≃ A) {X : Op A A} {Y : Op B B}
    (he : ∀ i j k l, Y (i,j) (k,l) = X (e i,e j) (e k,e l)) :
    OneWay X Y := by
  let U : Ket B A := Matrix.of fun i j => if e i = j then 1 else 0
  refine .single U U ?_ ?_ ?_
  · ext i j
    simp [U,Matrix.mul_apply,apply_ite,Matrix.one_apply,←e.eq_symm_apply,eq_comm]
  · ext i j
    simp [U,Matrix.mul_apply,apply_ite,Matrix.one_apply,e.injective.eq_iff,eq_comm]
  · ext ⟨i,j⟩ ⟨k,l⟩
    simp [act_apply,U,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,apply_ite,he]

theorem OneWay.assoc [Fintype K] [DecidableEq K] (X : Op A A) (Y : Op B B) (Z : Op K K) :
    OneWay (par (par X Y) Z) (par X (par Y Z)) := by
  apply OneWay.relabel (Equiv.prodAssoc A B K).symm
  rintro ⟨i,j,k⟩ ⟨l,m,n⟩ ⟨r,s,t⟩ ⟨u,v,w⟩
  simp [par_apply,mul_assoc]

variable {a b c : ℕ}

theorem P_split (a b : ℕ) : OneWay (P (a*b)) (par (P a) (P b)) := by
  apply OneWay.relabel finProdFinEquiv
  intro i j k l
  rw [P,P,P,par_scale_left,par_scale_right,smul_smul,Nat.cast_mul,mul_inv]
  simp only [bell,par_pure,one_kronecker_one]
  simp only [Matrix.smul_apply,pure_apply,Matrix.one_apply,finProdFinEquiv.injective.eq_iff]

theorem P_join (a b : ℕ) : OneWay (par (P a) (P b)) (P (a*b)) := by
  apply OneWay.relabel finProdFinEquiv.symm
  intro i j k l
  rw [P,P,P,par_scale_left,par_scale_right,smul_smul,Nat.cast_mul,mul_inv]
  simp only [bell,par_pure,one_kronecker_one]
  simp only [Matrix.smul_apply,pure_apply,Matrix.one_apply,finProdFinEquiv.symm.injective.eq_iff]

theorem P_cast (he : a = b) : OneWay (P a) (P b) := by
  subst b
  exact .refl _

theorem enlarge_seed {a b l s : ℕ} {X : Op A A} {p : ℝ} (hl : a ∣ l)
    (hb : b = a*s) (h : OneWay (par (P a) X) (p • P b)) :
    OneWay (par (P l) X) (p • P (l*s)) := by
  obtain ⟨k,hk⟩ := hl
  rw [Nat.mul_comm] at hk
  subst l
  have h' := ((P_split k a).right X).trans (OneWay.assoc (P k) (P a) X)
  have h'' := h'.trans (h.left (P k))
  rw [par_scale_right] at h''
  exact h''.trans (((P_join k b).trans (P_cast (by rw [hb,Nat.mul_assoc]))).scale p)

end Multiplier
