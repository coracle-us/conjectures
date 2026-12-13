import Insertion.Iterate
/-! Each packet of p identical arcs kills every input modulo p. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)

variable [IsDomain R]

theorem commute_X (v w : Cell m) (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (T : R) (P : RingX m R) :
    (push T v ^ p) (X w*P) = X w*(push T v ^ p) P := by
  let A := Module.End R (RingX m R)
  let _ : CharP (Module.End R A) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap R (Module.End R A)) p hp.out.ne_zero
  have he := ad_induct T v (X w) p
  rw [adj_frob,kill_cell p] at he
  have hu := DFunLike.congr_fun he P
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.mulLeft_apply,
    zero_mul,sub_eq_zero] at hu
  exact hu

theorem frobenius (p : ℕ) [Fact p.Prime] [CharP R p] (v : Cell m) (r : ℕ) (P : RingX m R) :
    (push (-(r:R)) v ^ p) P = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show (C a:RingX m R)=a • (1:RingX m R) by rw [smul_eq_C_mul,mul_one],
      map_smul,kill_one,smul_zero]
  | add P Q hp hq => rw [map_add,hp,hq,add_zero]
  | mul_X P w ih => rw [mul_comm,commute_X,ih,mul_zero]

end Insertion
