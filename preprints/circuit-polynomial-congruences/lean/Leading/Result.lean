import Leading.Sharp
import Leading.Statement
/-! Bridges to the literal routing sum. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Polynomial AlonTarsiOrders
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] {φ : ℤ[X] →+* R} {n i : ℕ}

lemma literal (p m u v : ℕ) : SharpSheet.rectangle p m u v = E p m u v := by
  simp only [SharpSheet.rectangle,E,Rotation.same_j]

theorem exact_test : SharpSheet.ExactContent := by
  intro p m u v k _ hu hv
  rw [literal]
  exact content hu hv m k

theorem location_test : SharpSheet.Location := by
  intro p m u v _ hu hv
  rw [literal]
  refine ⟨depth_le hu hv _,E_degree ..,?_,?_,exact_coeff hu hv m⟩
  · intro i hi
    have hh : i < depth p := hi
    have he := first_coeff hu hv (pow_padicValNat_dvd (p:=p) (n:=p*u*v)) m hh.le
    rw [ite_eq_right (ne_of_lt hh),add_zero] at he
    exact he
  · have he := first_coeff hu hv (pow_padicValNat_dvd (p:=p) (n:=p*u*v)) m (le_refl (depth p))
    rw [ite_eq_left rfl] at he
    exact he

lemma rev_literal : SharpSheet.reverseAt = P := by
  funext n
  rw [SharpSheet.reverseAt,P,Rotation.same_j]

lemma mult_eq (g : ℕ → R) (k m : ℕ) : SharpSheet.multDelta g k m = H g k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [SharpSheet.multDelta,H,Cumulants.mDiff,ih]

theorem locality_test : SharpSheet.Locality := by
  intro S _ ψ hx k b
  rw [rev_literal,mult_eq]
  have h := profile hx
  refine ⟨h.units _ _,?_⟩
  rcases le_total 1 (k-2) with he|he
  · rw [max_eq_right he]
    exact h.order _ _
  · rw [max_eq_left he,pow_one]
    exact h.near _ _

end Leading
