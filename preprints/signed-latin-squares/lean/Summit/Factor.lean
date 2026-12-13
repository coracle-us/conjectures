import Summit.Spec
/-! The fixed polynomial as a product over two different ranges of lengths. -/
set_option synthInstance.maxSize 4096
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Delta Space Arc arcs encode fixed valid term Forms ends routes)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]
variable {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]
variable {σ : Perm M}

open Classical in
lemma term_shift (hs : σ^(H p)=1) (π : Perm (Base p A M)) (d : Base p A M → Big p) (τ : Perm (Arc M)) :
    term ((points p A σ).permCongr (encode π d τ)) =
    if d = disps (recover d) then signed (endsOf σ (recover d)) d π * term τ else 0 := by
  simp only [term,numCycles_permCongr,encode,numCycles_sumCongr,pow_add]
  have h := valid_iff hs π d τ
  unfold encode at h
  rw [if_congr h rfl rfl]
  simp only [signed,tour_eq]
  split_ifs <;> (try simp only [zero_mul,mul_zero]) <;> tauto

lemma sum_disp (f : (Base p A M → Big p) → ℤ[X]) :
    (∑ d, if d = disps (recover d) then f d else 0) = ∑ a, f (disps a) := by
  rw [← Finset.sum_filter]
  symm
  refine sum_bij (fun a _ => disps a) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun a _ => mem_filter.mpr ⟨mem_univ _,by rw [recover_disps]⟩
  · intro a _ b _ h
    simpa only [recover_disps] using congrArg recover h
  · intro d hd
    exact ⟨recover d,mem_univ _,(mem_filter.mp hd).2.symm⟩


def high (p : ℕ) [Fact p.Prime] [Stage p] (A : Type) [Fintype A] [DecidableEq A]
    (σ : Perm M) : ℤ[X] :=
  ∑ π : Perm (Base p A M), ∑ a : A × M → Big p, signed (endsOf σ a) (disps a) π

lemma proper (p : ℕ) [hp : Fact p.Prime] [Stage p] : (H p:Big p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos _) (by
    simpa using Nat.mul_lt_mul_of_pos_left hp.out.one_lt (NeZero.pos (H p)))

lemma fixed_turn (hs : σ^(H p)=1) :
    fixed (turn (H p*p) A σ) = high p A σ * fixed σ := by
  classical
  have ht : (arcs σ)^(H p)=1 := by rw [arc_power,hs];rfl
  rw [fixed,sum_turn (proper p) ht _ (points p A σ) (arc_turn hs),high,Finset.sum_mul]
  apply sum_congr rfl
  intro π _
  simp only [term_shift hs]
  have hh (d : Base p A M → Big p) :
      (∑ τ : Perm (Arc M), if Commute (arcs σ) τ then
        (if d = disps (recover d) then signed (endsOf σ (recover d)) d π * term τ else 0)
          else 0) =
      if d = disps (recover d) then signed (endsOf σ (recover d)) d π * fixed σ else 0 := by
    by_cases hd : d = disps (recover d)
    · simp only [ite_eq_left hd,fixed,mul_sum,mul_ite,mul_zero]
    · simp only [ite_eq_right hd,ite_self,sum_const_zero]
  simp_rw [hh]
  rw [sum_disp (fun d => signed (endsOf σ (recover d)) d π * fixed σ),Finset.sum_mul]
  rfl

end Summit
