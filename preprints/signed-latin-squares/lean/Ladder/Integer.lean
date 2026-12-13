import Ladder.Numerical
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
open MvPolynomial AlonTarsiConstants
open scoped Nat
variable {K R J : Type} [Field K] [CommRing R] [CommRing J]
variable {A B : Grid m} {S T : Rates m}
variable {c : ℤ} {D : Ex m}
open Rect

def exam (R : Type) [CommRing R] (A : Grid m) (T : Rates m) :=
  value (vars m R) A * flag (vars m R) T

lemma exam_map (f : R →+* J) (A : Grid m) (T : Rates m) :
    MvPolynomial.map f (exam R A T) = exam J A T := by
  rw [exam,map_mul,grid_form,map_monomial,map_one,flag_map,vars_map,←grid_form]
  rfl

lemma exam_lift (r : ℕ) (c : ℤ) (A : Grid m) (T : Rates m) (R : Type) [CommRing R] :
    ((signal ℤ m r c (exam ℤ A T) : ℤ) : R) = signal R m r c (exam R A T) := by
  have he := signal_map (Int.castRingHom R) r c (exam ℤ A T)
  rwa [exam_map] at he

lemma integral_tail (n : ℕ → ℕ) (l m : ℕ) :
    ∃ P : RingX m ℤ, residue m l n = MvPolynomial.map (Int.castRingHom ℂ) P := by
  refine ⟨∏ j ∈ range l, ((vars m ℤ).submatrix (shift m j) (shift m j)).det ^ n j,?_⟩
  rw [residue,map_prod]
  apply prod_congr rfl
  intro j _
  rw [map_pow,tailDet,subdet_map]
  rfl

lemma int_factor (h : ∀ D : Ex m, c ∣ Rect.signed r D) (ht : slots T = r) (A : Grid m) :
    ((content (bins T) m * mfact (tab A) : ℕ) : ℤ) ∣ c * signal ℤ m r c (exam ℤ A T) := by
  obtain ⟨P,hP⟩ := integral_tail (bins T) (m+1) m
  refine ⟨P.coeff (tab A),?_⟩
  apply Int.cast_injective (α:=ℂ)
  have hf := stack_fis (bins T) m le_rfl (monomial (tab A) 1)
    (Q:=1) (by intro i _; exact pderiv_one)
  rw [mul_one,mul_one,bins_slot,ht,bins_stack,hP,fis_monomial,coeff_map,mul_one] at hf
  rw [Int.cast_mul,exam_lift,scaled h,exam,grid_form,Int.cast_mul,
    Int.cast_natCast,Nat.cast_mul]
  change fis _ (detC m ^ r) = _
  rw [hf,Int.coe_castRingHom]
  ring

lemma next_div [Fact p.Prime] (hw : (p:ℤ)^z.succ ∣ (witness m m (bins T) : ℤ))
    (hb : tailCost p T ≤ fee p A) :
    (p:ℤ)^z.succ ∣ ((content (bins T) m * mfact (tab A) : ℕ) : ℤ) := by
  have ht : p^z.succ ∣ witness m m (bins T) := by exact_mod_cast hw
  rw [padicValNat_dvd_iff_le (witness_ne _ _ _),witness,
    padicValNat.mul (content_ne _ _) (fees_ne _ _ _),bins_fee] at ht
  suffices p^z.succ ∣ content (bins T) m * mfact (tab A) by exact_mod_cast this
  rw [padicValNat_dvd_iff_le (mul_ne_zero (content_ne _ _) (mfact_pos _).ne'),
    padicValNat.mul (content_ne _ _) (mfact_pos _).ne',fact_fee]
  omega

theorem obstruction [Fact p.Prime] [CharP K p]
    (h : ∀ D : Ex m, (p:ℤ)^z ∣ Rect.signed r D) (ht : slots T = r)
    (hb : tailCost p T ≤ fee p A)
    (hf : signal K m r ((p:ℤ)^z) (exam K A T) ≠ 0) :
    ¬ (p:ℤ)^z.succ ∣ (witness m m (bins T) : ℤ) := by
  intro hw
  have hh := (next_div hw hb).trans (int_factor h ht A)
  have h0 : (p:ℤ)^z ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [pow_succ,mul_dvd_mul_iff_left h0] at hh
  exact hf (by rw [←exam_lift,CharP.intCast_eq_zero_iff K p];exact hh)

end Ladder
