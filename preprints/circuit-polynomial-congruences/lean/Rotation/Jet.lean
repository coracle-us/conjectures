import Rotation.Spin
/-!
# A simultaneous congruence at every residue
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Rotation
open Equiv Finset Polynomial AlonTarsiOrders

def order (p a m : ℕ) := min ((a-1)*p+m) (a*(a-1+m))

lemma lower (p x y m : ℕ) (hx : 1 ≤ x) :
    order p (x+y) m ≤ x * (x-1+(p*y+m)) := by
  unfold order
  cases y with
  | zero => simp
  | succ y =>
    apply le_trans (min_le_left _ _)
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show 1 + z + (y+1) - 1 = z+y+1 by omega,show 1+z-1=z by omega]
    exact le_trans (Nat.le_add_right _ _) (show (z+y+1)*p+m+(z+z*z+z*p*y+z*m) ≤
        (1+z)*(z+(p*(y+1)+m)) by apply le_of_eq; ring)

variable {p : ℕ} [Fact p.Prime] {A M : Type}
  [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]

lemma fixed_move {d : A → ZMod p} (h : d ≠ 0) :
    fixed (move (R:=M) d) ∈ jet p ^ order p (Fintype.card A) (Fintype.card M) := by
  rw [fixed_congr (parts M d) _ _ (parts_comm d)]
  have hx : 1 ≤ Fintype.card (Live d) := by
    obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! hj
      exact h (funext hj)
    exact Fintype.card_pos_iff.mpr ⟨i,hi⟩
  have he : Fintype.card A = Fintype.card (Live d) + Fintype.card (Stay d) := by
    unfold Live Stay
    rw [Fintype.card_subtype_compl (fun i => d i≠0),Nat.add_sub_of_le (Fintype.card_subtype_le _)]
  apply Ideal.pow_le_pow_right _ (fixed_spin (p:=p) (A:=Live d) (M:=Space p (Stay d) M))
  rw [he]
  simp only [Space,Fintype.card_sum,Fintype.card_prod,ZMod.card]
  exact lower _ _ _ _ hx

abbrev shift (d : A → ZMod p) : Perm (Perm (Arc (Space p A M))) :=
  (arcs (move d)).permCongr

lemma norm_dvd :
    (p:ℤ[X]) ^ Fintype.card A ∣ ∑ d : A → ZMod p, fixed (move (R:=M) d) := by
  classical
  have law (d f : A → ZMod p) (x : Perm (Arc (Space p A M))) :
      shift (d+f) x = shift d (shift f x) := by
    simp only [shift,move_add,arcs_mul,Equiv.permCongr_eq_mul,mul_inv_rev,mul_assoc]
  have unit (x : Perm (Arc (Space p A M))) : shift (0:A → ZMod p) x = x := by
    simp [shift,move_zero,Equiv.permCongr_eq_mul]
  let I := Ideal.span ({(p:ℤ[X]) ^ Fintype.card A} : Set ℤ[X])
  have v (x : Perm (Arc (Space p A M))) : ∑ d, term (shift d x) ∈ I := by
    simp only [shift,term_congr,sum_const,card_univ,Fintype.card_fun,
      ZMod.card,nsmul_eq_mul,Nat.cast_pow]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have ht := total_fixed univ (fun d x => shift d x) law unit (fun _ _ _ => mem_univ _)
    term I (fun x _ => v x)
  have eq (d : A → ZMod p) :
      fixedSum univ (fun g x => shift (M:=M) g x) term d = fixed (move (R:=M) d) := by
    unfold fixedSum fixed
    refine sum_congr rfl fun x _ => ?_
    have e : shift d x = x ↔ Commute (arcs (move d)) x := by
      rw [shift,Equiv.permCongr_eq_mul,mul_inv_eq_iff_eq_mul]
      rfl
    split_ifs with h h' h'
    · rfl
    · exact (h' (e.mp h)).elim
    · exact (h (e.mpr h')).elim
    · rfl
  simp_rw [eq] at ht
  exact Ideal.mem_span_singleton.mp ht

lemma approximate (p : ℕ) [Fact p.Prime] (A M : Type)
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] :
    ∃ R : ℤ[X], poly (Space p A M) - (p:ℤ[X]) ^ Fintype.card A * R ∈
      jet p ^ order p (Fintype.card A) (Fintype.card M) := by
  obtain ⟨R,hr⟩ := norm_dvd (p:=p) (A:=A) (M:=M)
  refine ⟨R,?_⟩
  have e : fixed (move (R:=M) (0:A → ZMod p)) = poly (Space p A M) := by
    simp [poly, fixed,move_zero,Commute,SemiconjBy]
  rw [← hr,← e,← neg_sub,← sum_erase_eq_sub (mem_univ _)]
  apply Submodule.neg_mem
  exact Ideal.sum_mem _ fun d hd => fixed_move (mem_erase.mp hd).1

theorem circuit_jet (p a m : ℕ) [Fact p.Prime] :
    ∃ R : ℤ[X], circuitPolyStar (a*p+m) - (p:ℤ[X])^a * R ∈ jet p ^ order p a m := by
  have e : Fintype.card (Space p (Fin a) (Fin m)) = a*p+m := by
    simp [Space,ZMod.card,mul_comm]
  rw [← poly_fin, poly_congr (Fintype.equivFinOfCardEq e)]
  simpa using approximate p (Fin a) (Fin m)

end Rotation
