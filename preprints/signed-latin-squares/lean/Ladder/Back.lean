import Ladder.Character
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

lemma reset (h : ∀ D : Ex m, c ∣ Rect.signed r D) (hc : c ≠ 0)
    (U V : Mat m K) (hu : U.det ≠ 0) (hv : V.det ≠ 0) (A : Grid m) (T : Rates m)
    (hf : signal K m r c (value (vars m K) A * flag (act U (vars m K) V) T) ≠ 0) :
    signal K m r c (value (act U⁻¹ (vars m K) V⁻¹) A * flag (vars m K) T) ≠ 0 := by
  have h1 := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hu)
  have h2 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hv)
  have hn : (U⁻¹.det*V⁻¹.det)^r ≠ 0 := pow_ne_zero _
    (mul_ne_zero (Matrix.det_ne_zero_of_left_inverse h1)
      (Matrix.det_ne_zero_of_right_inverse h2))
  have he := mul_ne_zero hn hf
  rw [←signal_change h hc,map_mul,←change_flag,change_inv _ _ _ _ h1 h2,change_value] at he
  exact he

theorem strip [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (h : ∀ D : Ex m, c ∣ Rect.signed r D) (hc : c ≠ 0)
    (hs : survives p (signal K m r c) (vars m K) d e) :
    ∃ (B : Grid m) (T : Rates m), d ≤ m*slots T ∧ regular p T ∧
      (d = m*slots T → tailCost p T ≤ fee p B) ∧
      signal K m r c (value (vars m K) B * flag (vars m K) T) ≠ 0 := by
  obtain ⟨U,V,A,T,hu,hv,hl,hf⟩ := hs
  have hh := reset h hc U V hu hv A T hf
  rw [mul_comm] at hh
  obtain ⟨B,_,hb,hB⟩ := mass_act (p:=p) (vars m K) U⁻¹ V⁻¹ A
    (mulF (signal K m r c) (flag (vars m K) T)) hh
  exact ⟨B,T,hl.enough,hl.order,fun he => (hl.endgame he).trans hb,by
    rw [mul_comm]; exact hB⟩

def scale (m : ℕ) (x : K) := diagonal (fun i : Fin m => if i.val = 0 then x else 1)

lemma first_prod (hm : 0 < m) (x : R) :
    (∏ i : Fin m, if i.val = 0 then x else 1) = x := by
  rw [prod_eq_single_of_mem (⟨0,hm⟩ : Fin m) (mem_univ _)]
  · exact ite_eq_left rfl
  intro i _ hi
  exact ite_eq_right (fun he => hi (Fin.ext he))

lemma scale_entry (x : K) (i j : Fin m) :
    act (scale m x) (vars m K) 1 i j =
      (if i.val=0 then C x else 1) * vars m K i j := by
  have he : liftM (RingX m K) (scale m x) =
      diagonal (fun i : Fin m => if i.val=0 then C x else 1) := by
    apply Matrix.ext
    intro a b
    by_cases hg : a=b
    · subst b
      simp [liftM,scale,algebraMap_eq,apply_ite C]
    · simp [liftM,scale,hg]
  rw [act,he]
  simp only [liftM,Matrix.map_one _ (map_zero _) (map_one _),mul_one,diagonal_mul]

lemma head_scale (x : K) (k : Fin m) :
    head (act (scale m x) (vars m K) 1) k = C x * head (vars m K) k := by
  let q := Fin.castLE k.isLt
  let u (i : Fin (k.val+1)) : RingX m K := if i.val=0 then C x else 1
  have he : (act (scale m x) (vars m K) 1).submatrix q q =
      of fun i j => u i * ((vars m K).submatrix q q) i j := by
    apply Matrix.ext
    intro i j
    exact scale_entry _ _ _
  rw [head,he,Matrix.det_mul_column]
  exact congrArg (· * head (vars m K) k) (first_prod (Nat.succ_pos _) _)

end Ladder
