import Terraces.Taylor
/-! Known mod-p endpoint. Deduce this instance from Juenemann's Lucas theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)


variable {p : ℕ} [Fact p.Prime]

def modJ (p n : ℕ) : (ZMod p)[X] := (circuitPolyStar n).map (Int.castRingHom _)
def limit (p a m : ℕ) := p*a.choose 2+a*m

lemma lucas (p : ℕ) [Fact p.Prime] (m : ℕ) :
    modJ p (p+m) = (modJ p p).comp (X+C (m:ZMod p)) * modJ p m * (X^p-X)^m := by
  have h := circuitPolyLoops_add_modEq p m
  have hp : (p:(ZMod p)[X]) = 0 := by rw [← C_eq_natCast,ZMod.natCast_self,map_zero]
  simp only [circuitPolyLoops_eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_add,Polynomial.map_X,Polynomial.map_natCast,
    Nat.cast_add,hp,zero_add,add_zero,mul_comp,pow_comp,sub_comp,X_comp,one_comp] at h
  have hn : X+(m:(ZMod p)[X])-1 ≠ 0 := by
    rw [← C_eq_natCast,show (1:(ZMod p)[X]) = C 1 from (_root_.map_one C).symm,
      add_sub_assoc,← _root_.map_sub]
    exact (monic_X_add_C _).ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (p+m) hn)
  unfold modJ
  rw [h,C_eq_natCast,pow_add]
  ring

lemma iterated (p : ℕ) [Fact p.Prime] (a m : ℕ) :
    modJ p (a*p+m) = ((modJ p p).comp (X+C (m:ZMod p)))^a * modJ p m * (X^p-X)^limit p a m := by
  induction a with
  | zero => simp [limit]
  | succ a ih =>
    have he : limit p (a+1) m = limit p a m + (a*p+m) := by
      unfold limit
      rw [Nat.choose_succ_succ a 1,Nat.choose_one_right]
      ring
    rw [show (a+1)*p+m=p+(a*p+m) by ring,lucas,ih,he,pow_add,pow_succ]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
    ring

lemma endpoint (hp : 3 ≤ p) (a m : ℕ) :
    (((taylor (1-(m:ℤ)) (circuitPolyStar (a*p+m))).coeff (limit p a m) : ℤ) : ZMod p) =
      (-1:ZMod p)^(a+limit p a m) * (((circuitPolyStar m).eval (1-(m:ℤ)) : ℤ) : ZMod p) := by
  let h := Int.castRingHom (ZMod p)
  let z := 1-(m:ℤ)
  let i := limit p a m
  have hd : taylor (h z) (X^p-X) = (X^(p-1)-1)*X := by
    rw [_root_.map_sub,taylor_pow,taylor_X,add_pow_char _ _ p]
    rw [← _root_.map_pow,ZMod.pow_card]
    rw [sub_mul,one_mul,← pow_succ, Nat.sub_add_cancel (by omega)]
    ring
  have hv : eval (1:ZMod p) (modJ p p) = -1 := by
    rw [modJ,show (1:ZMod p)= h 1 by simp,Polynomial.eval_map_apply,circuitPolyStar_eval_one,
      _root_.map_pow,_root_.map_natCast,ZMod.wilsons_lemma,ZMod.pow_card,_root_.map_one]
  have hc : h z + (m:ZMod p) = 1 := by simp [h,z]
  have he : eval (h z) (modJ p m) = h ((circuitPolyStar m).eval z) := by
    rw [modJ,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  change h ((taylor z _).coeff i) = _ * h (_)
  rw [← Polynomial.coeff_map,Polynomial.map_taylor]
  change (taylor (h z) (modJ p (a*p+m))).coeff i = _
  rw [iterated,taylor_mul,taylor_mul,taylor_pow,taylor_pow,hd,mul_pow,← mul_assoc]
  change (_ * X^i).coeff i = _
  have hc0 (F : (ZMod p)[X]) : (F * X^i).coeff i = F.coeff 0 := by
    simpa only [zero_add] using coeff_mul_X_pow F i 0
  rw [hc0,coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_pow,taylor_eval,taylor_eval,
    zero_add,eval_comp,eval_add,eval_X,eval_C,hc,hv,he,eval_pow,eval_sub,eval_pow,eval_X,
    zero_pow (by omega : p-1 ≠ 0),eval_one,zero_sub,pow_add]
  unfold z
  ring

end Terraces
