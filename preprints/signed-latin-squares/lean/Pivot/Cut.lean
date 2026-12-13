import Pivot.Types
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}

variable (u v : Perm (Fin N)) (w : Cut N)
def slide (u v : Perm (Fin N)) : Perm (Cut N) := (shift u v).prodCongr (u.prodCongr v)

omit [NeZero N] in
@[simp] lemma cr_shift (t : Packet N) (i j : Fin N) :
    crossing (shift u v t) (u i) (v j) = crossing t i j := by
  simp only [crossing,shift_D,shift_P,v.apply_eq_iff_eq]

lemma allowed_shift (t : Packet N) (hu : u 0=0) (hv : v 0=0) :
    allowed (p-2) (shift u v t) ↔ allowed (p-2) t := by
  rw [← form,← form]
  simpa only [hu,hv] using shift_fixed (p:=p) u v 0 0 t

lemma good_shift (hu : u 0=0) (hv : v 0=0) :
    good p a z (slide u v w) ↔ good p a z w := by
  obtain ⟨t,i,j⟩ := w
  have hx : (0,0) ∈ (shift u v t).2 ↔ (0,0) ∈ t.2 := by
    simpa only [hu,hv] using shift_D u v t 0 0
  have hi : (u i,0) ∈ (shift u v t).2 ↔ (i,0) ∈ t.2 := by
    simpa only [hv] using shift_D u v t i 0
  have hj : (0,v j) ∈ (shift u v t).2 ↔ (0,j) ∈ t.2 := by
    simpa only [hu] using shift_D u v t 0 j
  have eu : u i = 0 ↔ i=0 := by simpa only [hu] using u.apply_eq_iff_eq (x:=i) (y:=0)
  have ev : v j = 0 ↔ j=0 := by simpa only [hv] using v.apply_eq_iff_eq (x:=j) (y:=0)
  change good p a z (shift u v t,u i,v j) ↔ _
  simp only [good,allowed_shift u v t hu hv,PivotSheet.bit,hx,marked,hi,hj,ne_eq,eu,ev,cr_shift]

lemma ordering (hu : u 0=0) (hv : v 0=0) :
    ordered (slide u v w).1 (slide u v w).2.1 (slide u v w).2.2 ↔
      Monotone (rows w ∘ u.symm) ∧ Monotone (cols w ∘ v.symm) := by
  obtain ⟨t,i,j⟩ := w
  have er : tags (u i) (fun x => crossing (shift u v t) x (v j)) =
       tags i (fun x => crossing t x j) ∘ u.symm := by
    funext y
    obtain ⟨x,rfl⟩ := u.surjective y
    have eu : u x = 0 ↔ x=0 := by simpa only [hu] using u.apply_eq_iff_eq (x:=x) (y:=0)
    simp only [tags,Function.comp_apply,u.symm_apply_apply,u.apply_eq_iff_eq,eu,cr_shift]
  have ec : tags (v j) (fun x => crossing (shift u v t) (u i) x) =
       tags j (fun x => crossing t i x) ∘ v.symm := by
    funext y
    obtain ⟨x,rfl⟩ := v.surjective y
    have ev : v x = 0 ↔ x=0 := by simpa only [hv] using v.apply_eq_iff_eq (x:=x) (y:=0)
    simp only [tags,Function.comp_apply,v.symm_apply_apply,v.apply_eq_iff_eq,ev,cr_shift]
  change ordered (shift u v t) (u i) (v j) ↔ _
  rw [ordered,er,ec]
  rfl

def raw (p : ℕ) (a : Fin 2) (z : Fin 3) (w : Cut N) :=
  sgn w.1 * br (good p a z w)
def sub (p : ℕ) (a : Fin 2) (z : Fin 3) (w : Cut N) :=
  raw p a z w * br (ordered w.1 w.2.1 w.2.2)
def crossSum (p : ℕ) (a : Fin 2) (z : Fin 3) := ∑ w : Cut (2*p+1), raw p a z w

lemma sub_sum (p : ℕ) (a : Fin 2) (z : Fin 3) :
    (∑ w : Cut (2*p+1), sub p a z w) = D p a z := by
  classical
  rw [Fintype.sum_prod_type,D]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sub,raw,mul_assoc,←br_and]
  have one (P : Prop) [Decidable P] : sgn t * br P = if P then sgn t else 0 := by
    by_cases h : P <;> simp [h]
  exact one ((allowed (p-2) t ∧ PivotSheet.bit t = a ∧ marked t i j ∧ crossing t i j=z) ∧ ordered t i j)

end Pivot
