import Pencils.ToeplitzModel

/-!
Each binary Cayley evaluation is a linear combination of monomials of
the prescribed total degree. The endpoints p = 0 and p = d are included.
-/
noncomputable section
namespace Pencils.Cayley
open Complex Finset

abbrev Binary := ℂ × ℂ → ℂ

def monomial (d : ℕ) (p : Fin (d+1)) : Binary :=
  fun z ↦ z.1 ^ (d-p.val) * z.2 ^ p.val

def forms (d : ℕ) : Submodule ℂ Binary := Submodule.span ℂ (Set.range (monomial d))

theorem multiply {d e : ℕ} {f g : Binary} (hf : f ∈ forms d) (hg : g ∈ forms e) :
    f*g ∈ forms (d+e) := by
  have hs (i : Fin (d+1)) (j : Fin (e+1)) : monomial d i * monomial e j ∈ forms (d+e) := by
    apply Submodule.subset_span
    refine ⟨⟨i.val+j.val,by omega⟩,?_⟩
    funext z
    simp only [monomial,Pi.mul_apply]
    rw [show d+e-(i.val+j.val)=d-i.val+(e-j.val) by omega,pow_add,pow_add]
    ring
  have hl (i : Fin (d+1)) : monomial d i * g ∈ forms (d+e) := by
    induction hg using Submodule.span_induction with
    | mem x h => obtain ⟨j,rfl⟩ := h; exact hs i j
    | zero => rw [mul_zero]; exact (forms _).zero_mem
    | add _ _ _ _ ha hb => rw [mul_add]; exact (forms _).add_mem ha hb
    | smul c x _ h => rw [mul_smul_comm]; exact (forms _).smul_mem c h
  induction hf using Submodule.span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact hl i
  | zero => rw [zero_mul]; exact (forms _).zero_mem
  | add _ _ _ _ ha hb => rw [add_mul]; exact (forms _).add_mem ha hb
  | smul c x _ h => rw [smul_mul_assoc]; exact (forms _).smul_mem c h

theorem power {f : Binary} (hf : f ∈ forms 1) (d : ℕ) : f^d ∈ forms d := by
  induction d with
  | zero =>
    rw [pow_zero]
    apply Submodule.subset_span
    exact ⟨0,by funext z; simp [monomial]⟩
  | succ d h =>
    rw [pow_succ]
    exact multiply h hf

def linear (c : ℂ) : Binary := fun z ↦ z.1 + c * z.2

theorem linear_mem (c : ℂ) : linear c ∈ forms 1 := by
  have he : linear c = monomial 1 0 + c • monomial 1 1 := by
    funext z
    norm_num [linear,monomial]
  rw [he]
  exact (forms 1).add_mem (Submodule.subset_span ⟨0,rfl⟩)
    ((forms 1).smul_mem c (Submodule.subset_span ⟨1,rfl⟩))

theorem binary_mem (d : ℕ) (p : Fin (d+1)) :
    linear (-I) ^ (d-p.val) * linear I ^ p.val ∈ forms d := by
  have h := multiply (power (linear_mem (-I)) (d-p.val)) (power (linear_mem I) p.val)
  rwa [Nat.sub_add_cancel (show p.val ≤ d by omega)] at h

theorem coefficients (d : ℕ) (p : Fin (d+1)) :
    ∃ c : Fin (d+1) → ℂ, ∀ u v : ℂ,
      ∑ q, c q * (u ^ (d-q.val) * v ^ q.val) =
        (u - v*I) ^ (d-p.val) * (u + v*I) ^ p.val := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (binary_mem d p)
  refine ⟨c,fun u v ↦ ?_⟩
  have he := congrFun hc (u,v)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,monomial,Pi.mul_apply,Pi.pow_apply,
    linear,neg_mul,← sub_eq_add_neg,mul_comm I v] using he

end Pencils.Cayley
