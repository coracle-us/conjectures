import Rotation.Compatible
/-!
# Order of the fixed polynomial of a rotation
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Rotation
open Equiv Finset Polynomial AlonTarsiOrders
variable {p : ℕ} [Fact p.Prime] {A M : Type}
  [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]

open Classical in
lemma term_shift (π : Perm (Base p A M)) (d : Base p A M → ZMod p) (τ : Perm (Arc M)) :
    term ((points p A M).permCongr (encode π d τ)) =
    if d = disps (recover d) then signed (quotientEnds p A M) d π * term τ else 0 := by
  simp only [term,numCycles_permCongr,encode,numCycles_sumCongr,pow_add]
  have h := valid_iff π d τ
  unfold encode at h
  rw [if_congr h rfl rfl]
  simp only [signed,tour_eq]
  split_ifs <;> (try simp only [zero_mul,mul_zero]) <;> tauto

lemma sum_disp (f : (Base p A M → ZMod p) → ℤ[X]) :
    (∑ d, if d = disps (recover d) then f d else 0) = ∑ a, f (disps a) := by
  rw [← Finset.sum_filter]
  symm
  refine sum_bij (fun a _ => disps a) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun a _ => mem_filter.mpr ⟨mem_univ _,by rw [recover_disps]⟩
  · intro a _ b _ h
    simpa only [recover_disps] using congrArg recover h
  · intro d hd
    exact ⟨recover d,mem_univ _,(mem_filter.mp hd).2.symm⟩

lemma fixed_spin_eq :
    fixed (spin p A M) =
     (∑ s, weight (cross (A:=A) M) (remaining (p:=p)) step choice s) * poly M := by
  classical
  rw [fixed,sum_spin _ (points p A M) arc_spin,Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro π _
  simp only [term_shift]
  have hh (d : Base p A M → ZMod p) :
      (∑ τ : Perm (Arc M), if d = disps (recover d)
        then signed (quotientEnds p A M) d π * term τ else 0) =
        if d = disps (recover d) then signed (quotientEnds p A M) d π * poly M else 0 := by
    rw [← Finset.ite_sum_zero]
    rw [poly,mul_sum]
  simp_rw [hh]
  rw [sum_disp (fun d => signed (quotientEnds p A M) d π * poly M),Finset.sum_mul]
  rfl

theorem fixed_spin :
    fixed (spin p A M) ∈ jet p ^ (Fintype.card A *
      (Fintype.card A - 1 + Fintype.card M)) := by
  rw [fixed_spin_eq,Nat.mul_add,← arc_card,← Fintype.card_prod]
  apply Ideal.mul_mem_right
  exact bundles _ _ _ _

end Rotation
