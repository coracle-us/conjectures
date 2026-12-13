import Voltage.Circuits
import Voltage.Packet
/-! The two coordinates on each orbit of moved bundles.
The fibre bijection is adapted from Rotation.Fibers. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Voltage
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (routes)
variable {p : ℕ} [Fact p.Prime]

open Rotation (lift_fiber sumForm pathForm sumForm_apply skew_zero_sum skew_ne_sum reach reach_spec)
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [CommRing A]
variable (π : Perm Q)

lemma sum_zmod (hp : 3 ≤ p) : ∑ i : ZMod p, i = 0 := by
  have h : ∑ i : ZMod p, -i = ∑ i : ZMod p, i := Equiv.sum_comp (Equiv.neg _) id
  have ht : (2:ZMod p) ≠ 0 := by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using hh
  rw [sum_neg_distrib] at h
  apply (mul_eq_zero.mp (show (2 : ZMod p) * ∑ i : ZMod p, i = 0 by rw [two_mul]; nth_rw 1 [← h]; exact neg_add_cancel _)).resolve_left ht

lemma oneFiber (hp : 3 ≤ p) (W : ZMod p → A) (q : Q) (d b : Q → ZMod p) :
    (∏ C ∈ cycleSets (skew π b) with C.image Prod.snd = cycleSet π q,
      W (∑ i ∈ C, d i.2 * i.1)) =
      localWt W (∑ i ∈ cycleSet π q, d i) (sumForm (cycleSet π q) b) (pathForm π q d b) := by
  rw [lift_fiber,localWt,sumForm_apply]
  split_ifs with h
  · rw [prod_image]
    · exact prod_congr rfl (fun u _ => by rw [skew_zero_sum π q d b h])
    · intro x _ y _ e
      exact eq_of_sameCycle_skew π b q h (cycleSet_eq_iff.mp e)
  · have e : univ.image (fun u => cycleSet (skew π b) (u,q)) =
        {cycleSet (skew π b) (0,q)} := by
      ext C
      simp only [mem_image,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨u,rfl⟩
        exact cycleSet_eq_iff.mpr (sameCycle_skew_of_ne π b q h u 0)
      · rintro rfl
        exact ⟨0,rfl⟩
    rw [e,prod_singleton,skew_ne_sum π q d b h,sum_zmod hp,mul_zero]


def delta (x : Q → ZMod p) (i : Q) : ZMod p := x (π i) - x i

def path (d b : Q → ZMod p) (C : Rings π) : ZMod p :=
  pathForm π (mark π C) d b

lemma path_shift (d b x : Q → ZMod p) (C : Rings π) :
    path π d (b+delta π x) C = path π d b C + wire π d x C -
      (∑ i ∈ C.val, d i) * x (mark π C) := by
  have ht (q : Q) (k : ℕ) :
      ∑ j ∈ range k, delta π x ((π^j) q) = x ((π^k) q) - x q := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,delta,pow_succ',Perm.mul_apply]; abel
  rw [path,path,map_add,add_sub_assoc,add_right_inj,wire_eval,sum_mul,← sum_sub_distrib]
  simp only [pathForm,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,ht]
  have he : cycleSet π (mark π C) = C.val := (eq_cycleSet_of_mem C.2 (mark_mem π C)).symm
  rw [he]
  refine sum_congr rfl fun i hi => ?_
  rw [reach_spec π (mark π C) (by rw [he]; exact hi),mul_sub]

def liftedBoard (d : Q → ZMod p) (W : ZMod p → A) (b : Q → ZMod p) : A :=
  circles W (skew π b) (fun y => d y.2 * y.1)

lemma lifted_product (hp : 3 ≤ p) (d : Q → ZMod p) (W : ZMod p → A) (b : Q → ZMod p) :
    liftedBoard π d W b =
       ∏ C : Rings π, localWt W (∑ i ∈ C.val, d i) (wire π (fun _ => 1) b C)
          (path π d b C) := by
  let f (S : Finset Q) :=
    ∏ C ∈ cycleSets (skew π b) with C.image Prod.snd = S, W (∑ i ∈ C, d i.2 * i.1)
  have maps : ∀ C ∈ cycleSets (skew π b), C.image Prod.snd ∈ cycleSets π := by
    intro C hc
    obtain ⟨⟨u,q⟩,rfl⟩ := mem_cycleSets.mp hc
    rw [image_snd_cycleSet_skew]
    exact cycleSet_mem_cycleSets ..
  have e : liftedBoard π d W b = ∏ S ∈ cycleSets π, f S :=
    (Finset.prod_fiberwise_of_maps_to (g:=fun C => C.image Prod.snd)
      maps (fun C => W (∑ i ∈ C, d i.2 * i.1))).symm
  rw [e,← prod_coe_sort]
  refine prod_congr rfl fun C _ => ?_
  have he : C.val = cycleSet π (mark π C) := eq_cycleSet_of_mem C.property (mark_mem _ _)
  rw [wire_eval,he,path]
  simp only [one_mul]
  simpa only [sumForm_apply] using oneFiber π hp W (mark π C) d b

lemma lifted_shift (hp : 3 ≤ p) (d : Q → ZMod p) (W : ZMod p → A) (b x : Q → ZMod p) :
    liftedBoard π d W (b+delta π x) =
       ∏ C : Rings π, localWt W (∑ i ∈ C.val, d i) (wire π (fun _ => 1) b C)
          (path π d b C + wire π d x C) := by
  rw [lifted_product π hp]
  refine prod_congr rfl fun C _ => ?_
  have hs : wire π (fun _ => 1) (delta π x) C = 0 := by
    simp only [wire_eval,one_mul,delta,sum_sub_distrib,sum_next,sub_self]
  rw [map_add,Pi.add_apply,hs,add_zero,path_shift]
  by_cases h : ∑ i ∈ C.val, d i = 0
  · rw [h,zero_mul,sub_zero]
  · rw [localWt_change W h,localWt_change W h]

end Voltage
