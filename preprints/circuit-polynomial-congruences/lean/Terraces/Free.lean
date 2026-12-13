import Terraces.Cycles
/-! Entire free sums in two simultaneous filtrations. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)

open Module
open Rotation (tour wt)
variable {p : ℕ} [Fact p.Prime] {E U : Type} [Fintype E] [DecidableEq E]
  [AddCommGroup U] [Module (ZMod p) U]

def displacement (π : Perm E) (l : E → U →ₗ[ZMod p] ZMod p) :
    U →ₗ[ZMod p] (Rings π → ZMod p) :=
  LinearMap.pi fun C => ∑ i ∈ C.val, l i

lemma displacement_apply (π : Perm E) (l : E → U →ₗ[ZMod p] ZMod p)
    (z : U) (C : Rings π) :
    displacement π l z C = ∑ i ∈ C.val, l i z := by
  simp [displacement,LinearMap.sum_apply]

variable [Fintype U]

lemma affine (π : Perm E) (l : E → U →ₗ[ZMod p] ZMod p) (b : E → ZMod p) (t : ℕ)
    (ht : t ≤ finrank (ZMod p) (displacement π l).ker) :
    ∑ z, tour π (fun i => b i + l i z) ∈ term p t (finrank (ZMod p) U - t) := by
  classical
  let L := displacement π l
  let e := L.rangeRestrict
  have hs : Function.Surjective e := by
    rintro ⟨v,u,rfl⟩
    exact ⟨u,rfl⟩
  let f (z : L.range) : ℤ[X] := ∏ C : Rings π, wt ((∑ i ∈ C.val, b i) + z.val C)
  have he : e.ker = L.ker := by ext; simp [e]
  have hh (z : U) : tour π (fun i => b i + l i z) = f (e z) := by
    unfold tour
    rw [← Finset.prod_coe_sort]
    apply prod_congr rfl
    intro C _
    rw [Finset.sum_add_distrib]
    change wt (_ + _) = wt (_ + displacement π l z C)
    rw [displacement_apply]
  have hm : Rotation.Acts p f := by
    refine Rotation.acts_prod (f:=fun (C : Rings π) (z : L.range) =>
      wt ((∑ i ∈ C.val, b i) + z.val C)) univ ?_
    intro C _
    exact Rotation.acts_wt ((LinearMap.proj C).comp L.range.subtype) _
  simp_rw [hh]
  rw [equal_fibres e hs f, he]
  have hl := L.finrank_range_add_finrank_ker
  change t ≤ finrank (ZMod p) L.ker at ht
  apply term_le (p:=p) (v:=finrank (ZMod p) L.range) ht (by omega)
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (p_mem p) _) hm.total

end Terraces
