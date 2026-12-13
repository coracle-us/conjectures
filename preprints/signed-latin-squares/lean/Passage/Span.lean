import Passage.Extension
import Ladder.Character
/-! A separating functional would survive on a transformed flag. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Passage
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open scoped Polynomial
open Insertion (weigh model)
open Flags (Grid)
open Socle (value area)
open Ladder (Ex)

variable {K : Type} [Field K] [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem monomial_span (hp : 5 ≤ p) (hm : 0 < m) (A : Grid m) (hd : area A=m*(m-1)) :
    value (Ladder.vars m K) A ∈ base K p m := by
  by_contra hf
  obtain ⟨F,hF,hker⟩ := Submodule.exists_le_ker_of_notMem hf
  obtain ⟨D,hb,ha,_⟩ := Ladder.getMax p hF
  have hv := Ladder.Mass.value K p (Ladder.vars m K) (Ladder.high p D)
  have ht := hb.1
  rw [Ladder.value_split p,mul_comm] at ht
  obtain ⟨U,V,B,hB,hne⟩ := Ladder.one_layer hb hv ht
  have hdeg := (Ladder.area_split p D).symm.trans (ha.trans hd)
  have hh := model_mem hp hm (Ladder.high p D) B hdeg hB U V
  rw [model,show Insertion.stack K m p (Ladder.width (area (Ladder.low p D)) m) =
        Ladder.flag (Ladder.vars m K) (Ladder.load m (p-1) (area (Ladder.low p D))) from rfl,
      Ladder.change_flag] at hh
  exact hne (hker hh)

theorem all_span (hp : 5 ≤ p) (hm : 0 < m) {P : RingX m K}
    (hh : IsHomogeneous P (m*(m-1))) : P ∈ base K p m := by
  rw [as_sum P]
  apply Submodule.sum_mem
  intro D hD
  let A : Grid m := fun i j => D (i,j)
  have he : Ladder.tab A = D := by ext ⟨i,j⟩; rfl
  have ht : Finsupp.degree D=m*(m-1) := by
    by_contra hx
    exact (mem_support_iff.mp hD) (hh.coeff_eq_zero hx)
  have ha : area A=m*(m-1) := by
    change D.sum (fun _ a => a) = _ at ht
    rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type] at ht
    exact ht
  have hv := monomial_span (K:=K) hp hm A ha
  rw [Ladder.grid_form,he] at hv
  have hx := (base K p m).smul_mem (P.coeff D) hv
  rwa [smul_eq_C_mul,C_mul_monomial,mul_one] at hx

end Passage
