import Terraces.Spend
/-! The double average on one moved circuit, in integral polynomials. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)


open Rotation (wt)
variable {p : ℕ} [Fact p.Prime]

lemma defect (p : ℕ) [Fact p.Prime] :
    ((X:ℤ[X])^p)^p - X^p ∈ packet p := by
  let d : ℤ[X] := X^p-X
  let f (i : ℕ) : ℤ[X] := d^i * X^(p-i) * (p.choose i:ℤ[X])
  have hp := (Fact.out : p.Prime).pos
  have h : ((X:ℤ[X])^p)^p = ∑ i ∈ range (p+1), f i := by
    rw [show (X:ℤ[X])^p = d+X by simp [d],add_pow]
  have g := Finset.sum_range_succ' f (p-1)
  rw [Nat.sub_add_cancel hp] at g
  rw [h,sum_range_succ,g,show f 0 = X^p by simp [f],
    show f p = d^p by simp [f],add_right_comm,add_sub_cancel_right]
  apply Ideal.add_mem
  · apply Ideal.sum_mem
    intro i hi
    have hl := mem_range.mp hi
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).dvd_choose_self
      (Nat.succ_ne_zero i) (by omega : i+1 < p)
    have hd : d^(i+1) ∈ jet p := by
      rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Rotation.fermat_mem _)
    unfold f
    rw [hk,Nat.cast_mul,mul_comm]
    exact (le_sup_left : prime p * jet p ≤ packet p) <| Ideal.mul_mem_mul
      (Ideal.mul_mem_right _ _ (p_mem _)) (Ideal.mul_mem_right _ _ hd)
  · exact (le_sup_right : jet p ^ p ≤ packet p) (Ideal.pow_mem_pow (Rotation.fermat_mem _) _)

lemma equal_sum (p : ℕ) [Fact p.Prime] :
    (p:ℤ[X])*((p:ℤ[X])-1)*wt (0:ZMod p) + ∑ s : ZMod p, (wt s)^p ∈ packet p := by
  rw [← Finset.add_sum_erase _ _ (mem_univ 0)]
  have H : ∑ s ∈ (univ : Finset (ZMod p)).erase 0, (wt s)^p =
      ∑ _s ∈ (univ : Finset (ZMod p)).erase 0, (X:ℤ[X])^p :=
    sum_congr rfl (fun _ hs => by simp [wt,(mem_erase.mp hs).1])
  rw [H,sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
    nsmul_eq_mul,Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one,
    show wt (0:ZMod p) = X^p by simp [wt]]
  have hh : (p:ℤ[X])*(p:ℤ[X])*X^p ∈ packet p :=
    (le_sup_left : prime p * jet p ≤ packet p)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (p_mem _) (Rotation.prime_mem _)))
  convert Ideal.add_mem _ hh (defect p) using 1
  ring

lemma unequal_sum (p : ℕ) [Fact p.Prime] :
    (p:ℤ[X])*(((p:ℤ[X])-1)*wt (0:ZMod p) + X^p * X^(p-1)) ∈ packet p := by
  apply (le_sup_left : prime p * jet p ≤ packet p)
  apply Ideal.mul_mem_mul (p_mem p)
  have h : (X:ℤ[X])^p * X^(p-1) - X^p ∈ jet p := by
    convert Ideal.mul_mem_right (X^(p-1)) _ (Rotation.fermat_mem p) using 1
    rw [sub_mul, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  rw [show wt (0:ZMod p) = X^p by simp [wt]]
  convert Ideal.add_mem _ (Ideal.mul_mem_right (X^p) _ (Rotation.prime_mem p)) h using 1
  ring

lemma local_sum (a : ZMod p) :
    ∑ t : ZMod p × ZMod p, localWt wt a t.2 t.1 ∈ packet p := by
  rw [Fintype.sum_prod_type]
  by_cases ha : a = 0
  · simp only [ha,localWt_sum,zero_mul,add_zero,prod_const,card_univ,ZMod.card,
      sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc]
    exact equal_sum _
  · have same (b : ZMod p) : ∏ u, wt (b+a*u) = X^p * X^(p-1) := Rotation.lifted_ne ha b
    simp only [localWt_sum,same,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    exact unequal_sum _

end Terraces
