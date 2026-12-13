import Crest.Statement
import Crest.First
/-! Theorems on consecutive Taylor coefficients. -/
set_option autoImplicit false
noncomputable section
namespace Crest
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open Summit
open scoped Nat

open CrestSheet

lemma same (p n t : ℕ) : R p n t = readout p n t := by
  simp only [R,readout,block,slice,scale]
  rfl

lemma ok {p n t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hv : valid p n t) : works p n t := by
  rcases hv with ⟨_,⟨hn,h|⟨h,h'⟩⟩|ha⟩
  · exact window hp5 ⟨hn,Or.inl h⟩
  · have hd : p≠5 ∨ n≠25 := by
      by_cases e : p=5
      · exact Or.inr (fun he => h' (Prod.ext e he))
      · exact Or.inl e
    exact window hp5 ⟨hn,Or.inr ⟨h.le,hd⟩⟩
  · have h : fac p n+t+(n-1-1)/(p-1)+fac p ((n-1-1)/(p-1)) ≤ n := ha.1
    refine ⟨?_,?_⟩
    · simp only [room]
      omega
    · intro k q x hq hx
      rw [add_zero]
      exact ha.2 k q x hq hx

theorem interval : Window := by
  intro p n t hp hp5 hv j hj
  let _ : Fact p.Prime := ⟨hp⟩
  exact Taylor hp5 (ok hp5 hv) hj

theorem polynomial : PolynomialDigits := by
  intro p n t hp hp5 hv
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Universal.same,same]
  have h := recover hp5 (ok hp5 hv)
  rw [Ideal.mem_inf,Ideal.mem_span_singleton] at h
  exact h.1

theorem digits : LatinDigits := by
  intro p n t _ hp hp5 hv
  let _ : Fact p.Prime := ⟨hp⟩
  rw [same]
  exact decoded hp5 (ok hp5 hv)

theorem test : Test := by
  intro p n t _ hp hp5 hv
  let _ : Fact p.Prime := ⟨hp⟩
  rw [same]
  exact iff_more hp5 (ok hp5 hv)

theorem first : First := by
  intro p n _ hp hp5 hn hh
  let _ : Fact p.Prime := ⟨hp⟩
  have hv : valid p n 1 := ⟨one_pos,Or.inl ⟨hn,Or.inr ⟨rfl,hh⟩⟩⟩
  exact exact_iff hp5 (ok hp5 hv)

end Crest
