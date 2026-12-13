import Ladder.Subst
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

lemma lift_character (h : ∀ D : Ex m, c ∣ Rect.signed r D)
    (hc : c ≠ 0) (U V : Mat m R) (D : Ex m) :
    signal R m r c (changeM U V (monomial D 1)) =
      (U.det*V.det)^r * signal R m r c (monomial D 1) := by
  let J := MvPolynomial (Cell m ⊕ Cell m) ℤ
  let G : Mat m J := of fun i j => X (Sum.inl (i,j))
  let H : Mat m J := of fun i j => X (Sum.inr (i,j))
  let f : J →+* R := eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun x : Cell m => U x.1 x.2) (fun x : Cell m => V x.1 x.2))
  have hu : G.map f = U := by
    apply Matrix.ext
    intro i j
    exact eval₂Hom_X' (Int.castRingHom R)
      (Sum.elim (fun x : Cell m => U x.1 x.2) (fun x : Cell m => V x.1 x.2)) (Sum.inl (i,j))
  have hv : H.map f = V := by
    apply Matrix.ext
    intro i j
    exact eval₂Hom_X' (Int.castRingHom R)
      (Sum.elim (fun x : Cell m => U x.1 x.2) (fun x : Cell m => V x.1 x.2)) (Sum.inr (i,j))
  have hh := congrArg f (signal_change_dom h hc G H (monomial D 1))
  rwa [signal_map,change_map,map_mul,map_pow,map_mul,det_map,det_map,hu,hv,
    signal_map,map_monomial,map_one] at hh

lemma signal_change (h : ∀ D : Ex m, c ∣ Rect.signed r D)
    (hc : c ≠ 0) (U V : Mat m R) (P : RingX m R) :
    signal R m r c (changeM U V P) = (U.det*V.det)^r * signal R m r c P := by
  induction P using MvPolynomial.induction_on' with
  | monomial D x =>
    have he : monomial D x = x • (monomial D 1 : RingX m R) := by
      rw [smul_eq_C_mul,C_mul_monomial,mul_one]
    rw [he,map_smul,map_smul,map_smul,lift_character h hc,smul_eq_mul,smul_eq_mul,
      mul_left_comm]
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq,mul_add]

lemma change_value (U V : Mat m K) (A : Grid m) :
    changeM U V (value (vars m K) A) = value (act U (vars m K) V) A := by
  simp only [value,map_prod,map_pow]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  exact congrArg (fun x => x ^ A i j) (changeM_X U V i j)

lemma change_flag (U V : Mat m K) (T : Rates m) :
    changeM U V (flag (vars m K) T) = flag (act U (vars m K) V) T := by
  have he := flag_map (changeM U V).toRingHom (vars m K) T
  rw [show (vars m K).map (changeM U V).toRingHom = _ from changeM_vars U V] at he
  exact he

end Ladder
