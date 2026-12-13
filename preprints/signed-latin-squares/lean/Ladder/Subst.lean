import Ladder.Functional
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

def coord (U V : Mat m R) (s t : Cell m) : R := U s.1 t.1 * V t.2 s.2
def changeM (U V : Mat m R) := lsubst (coord U V)

lemma changeM_X (U V : Mat m R) (i j : Fin m) :
    changeM U V (X (i,j)) =
      ((U.map (C : R →+* RingX m R) * vars m R) * V.map (C : R →+* RingX m R)) i j := by
  rw [changeM,lsubst_X,Fintype.sum_prod_type,Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_congr rfl
  intro l _
  rw [Matrix.mul_apply,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [coord,Matrix.map_apply,map_mul,vars,of_apply]
  ring

lemma changeM_C (U V : Mat m R) (c : R) : changeM U V (C c) = C c := by
  exact (changeM U V).commutes c

lemma changeM_vars (U V : Mat m R) :
    (vars m R).map (changeM U V) = (U.map (C : R →+* RingX m R) * vars m R) * V.map (C : R →+* RingX m R) := by
  apply Matrix.ext
  exact changeM_X U V

lemma changeM_det (U V : Mat m R) :
    changeM U V ((vars m R).det) = C (U.det * V.det) * (vars m R).det := by
  have he : changeM U V (vars m R).det = ((vars m R).map (changeM U V)).det :=
    RingHom.map_det (changeM U V).toRingHom _
  rw [he,changeM_vars,det_mul,det_mul,map_mul,det_map,det_map]
  ring

lemma fis_change (U V : Mat m R) (P : RingX m R) (r : ℕ) :
    fis (changeM U V P) ((vars m R).det ^ r) =
      (U.det*V.det)^r * fis P ((vars m R).det ^ r) := by
  rw [changeM,fis_lsubst]
  change fis P (changeM Uᵀ Vᵀ ((vars m R).det ^ r)) = _
  rw [map_pow,changeM_det,det_transpose,det_transpose,mul_pow,←map_pow,fis_C_mul_right]

lemma signal_change_dom [IsDomain R] [CharZero R] (h : ∀ D : Ex m, c ∣ Rect.signed r D)
    (hc : c ≠ 0) (U V : Mat m R) (P : RingX m R) :
    signal R m r c (changeM U V P) = (U.det*V.det)^r * signal R m r c P := by
  apply mul_left_cancel₀ (show (c:R) ≠ 0 by exact_mod_cast hc)
  rw [scaled h,fis_change,mul_left_comm (c:R),scaled h]

lemma change_map (f : R →+* J) (U V : Mat m R) (P : RingX m R) :
    MvPolynomial.map f (changeM U V P) =
      changeM (U.map f) (V.map f) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C x => rw [map_C,changeM_C,changeM_C,map_C]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P w hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X]
    simp only [changeM,lsubst_X,map_sum,map_mul,map_X,coord,map_C,Matrix.map_apply]

set_option maxHeartbeats 600000 in
lemma change_inv (U V W L : Mat m R) (hu : U*W=1) (hv : L*V=1) (P : RingX m R) :
    changeM W L (changeM U V P) = P := by
  induction P using MvPolynomial.induction_on with
  | C x => rw [changeM_C,changeM_C]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P w hp =>
    obtain ⟨i,j⟩ := w
    rw [map_mul,map_mul,hp,changeM_X]
    have hm (Z : Mat m R) :
        (Z.map (C : R →+* RingX m R)).map (changeM W L) = Z.map (C : R →+* RingX m R) := by
      apply Matrix.ext
      intro i j
      exact changeM_C W L _
    have he : ((U.map (C : R →+* RingX m R) * vars m R * V.map (C : R →+* RingX m R)).map (changeM W L)) = vars m R := by
      rw [Matrix.map_mul (f:=changeM W L),Matrix.map_mul (f:=changeM W L),
        hm,hm,changeM_vars,←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.map_mul,
        hu,Matrix.map_one _ (map_zero _) (map_one _),one_mul,Matrix.mul_assoc,
        ←Matrix.map_mul,hv,Matrix.map_one _ (map_zero _) (map_one _),mul_one]
    have hp' := congrArg (fun Z : Mat m (RingX m R) => Z i j) he
    simp only [Matrix.map_apply,show vars m R i j = X (i,j) from rfl] at hp'
    rw [hp']

end Ladder
