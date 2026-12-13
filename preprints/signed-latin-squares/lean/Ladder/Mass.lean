import Ladder.Fee
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open scoped Nat
variable {F : R →ₗ[K] K} {S T : Rates m}
variable [Fact p.Prime]

def Mass (K : Type) [Field K] [Algebra K R] (p d a : ℕ) (Y : Mat m R) (w : R) : Prop :=
  ∀ F : R →ₗ[K] K, F w ≠ 0 → ∃ A : Grid m, area A = d ∧ a ≤ fee p A ∧ F (value Y A) ≠ 0

omit [Fact p.Prime] in
lemma Mass.mono (h : Mass K p d a Y w) (he : b ≤ a) : Mass K p d b Y w := by
  intro F hf
  obtain ⟨A,ha,hb,hg⟩ := h F hf
  exact ⟨A,ha,he.trans hb,hg⟩

omit [Fact p.Prime] in
lemma Mass.value (K : Type) [Field K] [Algebra K R] (p : ℕ) (Y : Mat m R) (A : Grid m) :
    Mass K p (area A) (fee p A) Y (value Y A) :=
  fun _ h => ⟨A,rfl,le_rfl,h⟩

omit [Fact p.Prime] in
lemma Mass.one (K : Type) [Field K] [Algebra K R] (p : ℕ) (Y : Mat m R) :
    Mass K p 0 0 Y 1 := by
  simpa [area,Socle.value] using (Mass.value K p Y 0).mono (Nat.zero_le _)

lemma Mass.mul {u : R} (hw : Mass K p d a Y w) (hu : Mass K p n b Y u) :
    Mass K p (d+n) (a+b) Y (w*u) := by
  intro F h
  obtain ⟨A,ha,hb,hA⟩ := hw (mulF F u) (by rwa [mulF_apply,mul_comm])
  obtain ⟨B,hc,hd,hB⟩ := hu (mulF F (Socle.value Y A)) (by rwa [mulF_apply,mul_comm,←mulF_apply])
  exact ⟨A+B,by rw [area_add,ha,hc],(Nat.add_le_add hb hd).trans (fee_add _ _ _),
    by rwa [value_add,←mulF_apply]⟩

omit [Fact p.Prime] in
lemma Mass.shift (c : K) (hw : Mass K p d a Y w) :
    Mass K p d a Y (algebraMap K R c * w) := by
  intro F h
  rw [←Algebra.smul_def,map_smul,smul_eq_mul] at h
  exact hw F (right_ne_zero_of_mul h)

omit [Fact p.Prime] in
lemma Mass.sum {ι : Type} (S : Finset ι) {Z : ι → R}
    (h : ∀ i, Mass K p d a Y (Z i)) : Mass K p d a Y (∑ i ∈ S, Z i) := by
  intro F hF
  rw [map_sum] at hF
  obtain ⟨i,_,hh⟩ := exists_ne_zero_of_sum_ne_zero hF
  exact h i F hh

lemma Mass.prod {ι : Type} (S : Finset ι) {Z : ι → R} {D A : ι → ℕ}
    (h : ∀ i, Mass K p (D i) (A i) Y (Z i)) :
    Mass K p (∑ i ∈ S, D i) (∑ i ∈ S, A i) Y (∏ i ∈ S, Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Mass.one K p Y)
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    exact (h i).mul ih

variable [CharP R p] [CharP K p] [PerfectRing K p]

def rootF (p : ℕ) [Fact p.Prime] [CharP R p] [CharP K p] [PerfectRing K p]
    (F : R →ₗ[K] K) : R →ₗ[K] K where
  toFun x := (frobeniusEquiv K p).symm (F (x^p))
  map_add' x y := by rw [add_pow_char,map_add,map_add]
  map_smul' c x := by
    change (frobeniusEquiv K p).symm (F ((c • x)^p)) =
      c * (frobeniusEquiv K p).symm (F (x^p))
    rw [Algebra.smul_def,mul_pow,←map_pow,←Algebra.smul_def,map_smul,smul_eq_mul,
      map_mul,frobeniusEquiv_symm_pow]

lemma root_iff (F : R →ₗ[K] K) (x : R) :
    rootF p F x ≠ 0 ↔ F (x^p) ≠ 0 := by
  change (frobeniusEquiv K p).symm (F (x^p)) ≠ 0 ↔ _
  simp

lemma Mass.frob (h : Mass K p d a Y w) :
    Mass K p (p*d) (a+d) Y (w^p) := by
  intro F hh
  obtain ⟨A,hA,ht,ha⟩ := h (rootF p F) ((root_iff _ _).mpr hh)
  rw [root_iff] at ha
  exact ⟨p • A,by rw [area_smul,hA],by rw [fee_smul,hA];omega,by rw [value_scale];exact ha⟩

end Ladder
