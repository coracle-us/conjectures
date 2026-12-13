import Voltage.Lead
/-! Leading sum on one translated cycle of bundles. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Voltage
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (routes)
variable {p : ℕ} [Fact p.Prime]

variable {A : Type} [CommRing A]

def w (blank : Bool) (f : ZMod p → A) (s : ZMod p) : A :=
  (if blank then 0 else 1) + (p:A)*f s

def atSum (blank : Bool) (f : ZMod p → A) : A :=
  if blank then 0 else ∑ s, f s

def basic (blank : Bool) (v : ℤ) : ℤ[X] :=
  (if blank then 0 else 1) + X - C v

def rv (f : ZMod p → A) (v : ℤ) : Prop := (p:A) ∣ f 0 - (v:A)

lemma split_packet (hp : 3 ≤ p) (blank : Bool) (f : ZMod p → A)
    (v : ℤ) (hv : rv f v) :
    Lead p 1 (((p:A)-1)*w blank f 0 + ∏ s, w blank f s)
      (aeval (atSum blank f) (basic blank v)) := by
  obtain ⟨t,ht⟩ := hv
  cases blank
  · obtain ⟨z,hz⟩ := first_order (p:=p) univ f
    simp only [w,Bool.false_eq_true,ite_false,basic,map_add,map_one,aeval_X,map_sub,
      eq_intCast,map_intCast,atSum]
    refine ⟨f 0 + z - t,?_⟩
    rw [hz,pow_one,sub_eq_iff_eq_add.mp ht]
    ring
  · simp only [w,ite_true,zero_add,prod_mul_distrib,prod_const,card_univ,ZMod.card,
      basic,map_sub,aeval_X,eq_intCast,map_intCast,atSum]
    refine ⟨f 0 + (p:A)^(p-2)*(∏ s, f s) - t,?_⟩
    have hh : (p:A)^p = (p:A)^2 * (p:A)^(p-2) := by rw [← pow_add]; congr 1; omega
    rw [hh,pow_one,sub_eq_iff_eq_add.mp ht]
    ring

lemma joined_packet (hp : 3 ≤ p) (blank : Bool) (f : ZMod p → A)
    (v : ℤ) (hv : rv f v) :
    Lead p 2 ((p:A)*((p:A)-1)*w blank f 0 + ∑ s, (w blank f s)^p)
      (aeval (atSum blank f) (basic blank v)) := by
  obtain ⟨t,ht⟩ := hv
  cases blank
  · choose z hz using fun s => lift_power hp (f s)
    simp only [w,Bool.false_eq_true,ite_false,basic,map_add,map_one,aeval_X,map_sub,
      eq_intCast,map_intCast,atSum,hz,Finset.sum_add_distrib,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,mul_one,← mul_sum]
    refine ⟨f 0 + (∑ s, z s) - t,?_⟩
    rw [sub_eq_iff_eq_add.mp ht]
    ring
  · simp only [w,ite_true,zero_add,mul_pow,← mul_sum,
      basic,map_sub,aeval_X,eq_intCast,map_intCast,atSum]
    refine ⟨f 0 + (p:A)^(p-3)*(∑ s, f s ^ p) - t,?_⟩
    have hh : (p:A)^p = (p:A)^3 * (p:A)^(p-3) := by rw [← pow_add]; congr 1; omega
    rw [hh,sub_eq_iff_eq_add.mp ht]
    ring

def localWt (W : ZMod p → A) (a s b : ZMod p) : A :=
  if s = 0 then ∏ u : ZMod p, W (b+a*u) else W 0

lemma localWt_change (W : ZMod p → A) {a : ZMod p} (ha : a ≠ 0) (s b : ZMod p) :
    localWt W a s b = if s = 0 then ∏ u, W u else W 0 := by
  apply if_congr Iff.rfl _ rfl
  exact Equiv.prod_comp ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft b)) W

lemma localWt_sum (W : ZMod p → A) (a b : ZMod p) :
    ∑ s, localWt W a s b = ((p:A)-1)*W 0 + ∏ u, W (b+a*u) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ 0)]
  have eq : ∑ s ∈ (univ : Finset (ZMod p)).erase 0, localWt W a s b =
      ∑ _s ∈ (univ : Finset (ZMod p)).erase 0, W 0 := by
    exact sum_congr rfl fun s hs => by simp [localWt,(mem_erase.mp hs).1]
  have h : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [eq,sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,
    Nat.cast_sub h,Nat.cast_one,add_comm]
  simp only [localWt,ite_true]

lemma localWt_lead (hp : 3 ≤ p) (blank : Bool) (f : ZMod p → A)
    (v : ℤ) (hv : rv f v) (a : ZMod p) :
    Lead p 2 (∑ t : ZMod p × ZMod p, localWt (w blank f) a t.2 t.1)
      (aeval (atSum blank f) (basic blank v)) := by
  rw [Fintype.sum_prod_type]
  by_cases ha : a = 0
  · simp only [ha,localWt_sum,zero_mul,add_zero,prod_const,card_univ,ZMod.card,
      sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc]
    exact joined_packet hp blank f v hv
  · have same (b : ZMod p) : ∏ u, w blank f (b+a*u) = ∏ u, w blank f u :=
      Equiv.prod_comp ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft b)) _
    simp only [localWt_sum,same,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    simpa using (split_packet hp blank f v hv).shift 1

end Voltage
