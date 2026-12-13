import Schmidt.Moments

/-!
# The two-sector line

The maximally entangled projector P is the projector of the identity
matrix divided by d. Q is its normalized orthogonal complement.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset

def P (d : ℕ) : Op (Fin d) := (d:ℂ)⁻¹ • pureOp (1 : Sq (Fin d))
def Q (d : ℕ) : Op (Fin d) := ((d:ℂ)^2-1)⁻¹ • (1 - P d)

def line (a b : ℕ) (p : ℝ) : Op (Site a b) :=
  (1-p) • box (Q a) (Q b) + p • box (P a) (P b)

def limitP (a b : ℕ) : ℝ := ((a:ℝ)*b+b-a)⁻¹

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem PairInv.scaled {A : Op I} (h : PairInv A) (z : ℂ) : PairInv (z • A) := by
  intro U hu
  rw [Matrix.smul_mul,Matrix.mul_smul,h U hu]

theorem PairInv.sub {A B : Op I} (h : PairInv A) (g : PairInv B) : PairInv (A-B) := by
  intro U hu
  rw [mul_sub,sub_mul,h U hu,g U hu]

theorem moments_box {A : Op I} {B : Op J} {u v : ℝ}
    (ha : A.trace = 1) (hb : B.trace = 1)
    (hu : (flipOp I * A).trace = u) (hv : (flipOp J * B).trace = v) :
    Moments (box A B) 1 u v (u*v) := by
  constructor <;> simp only [swapA,swapB,swapAB,box_mul,box_trace,one_mul,
    ha,hb,hu,hv,Complex.ofReal_one,Complex.ofReal_mul,mul_one]

theorem pt_P (d : ℕ) : pt (P d) = (d:ℂ)⁻¹ • flipOp (Fin d) := by
  rw [P,pt_smul]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [pt_apply,pure_apply,Matrix.one_apply,Matrix.one_apply,flip_apply]
  split_ifs <;> simp_all

theorem pt_Q (d : ℕ) : pt (Q d) = ((d:ℂ)^2-1)⁻¹ • (1 - pt (P d)) := by
  have h : pt (1 : Op (Fin d)) = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [pt_apply,Matrix.one_apply,Matrix.one_apply]
    simp [eq_comm]
  rw [Q,pt_smul,map_sub,h]

theorem P_inv (d : ℕ) : PairInv (pt (P d)) := by
  rw [pt_P]
  exact pair_flip.scaled _

theorem Q_inv (d : ℕ) : PairInv (pt (Q d)) := by
  rw [pt_Q]
  exact (pair_one.sub (P_inv d)).scaled _

theorem line_pt (a b : ℕ) (p : ℝ) : pt (line a b p) =
    (1-p) • box (pt (Q a)) (pt (Q b)) + p • box (pt (P a)) (pt (P b)) := by
  rw [line,map_add,map_smul,map_smul,pt_box,pt_box]

theorem line_werner (a b : ℕ) (p : ℝ) : Werner (pt (line a b p)) := by
  rw [line_pt]
  exact (((Q_inv a).box (Q_inv b)).scale _).add (((P_inv a).box (P_inv b)).scale _)

variable {a b d : ℕ}

theorem trace_flip (d : ℕ) : (flipOp (Fin d)).trace = d := by
  simp [Matrix.trace,Fintype.sum_prod_type,flip_apply,eq_comm]

theorem P_trace (hd : 2 ≤ d) : (pt (P d)).trace = 1 := by
  rw [pt_P,trace_smul,trace_flip,smul_eq_mul,inv_mul_cancel₀]
  exact_mod_cast (show d ≠ 0 by omega)

theorem P_swap (hd : 2 ≤ d) : (flipOp (Fin d) * pt (P d)).trace = (d:ℝ) := by
  have h : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [pt_P,Matrix.mul_smul,flip_square,trace_smul,trace_one,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ h,one_mul,
    Complex.ofReal_natCast]

theorem Q_trace (hd : 2 ≤ d) : (pt (Q d)).trace = 1 := by
  have h : (d:ℂ)^2 - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show d^2 ≠ 1 from by nlinarith)
  rw [pt_Q,trace_smul,trace_sub,P_trace hd,trace_one,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,←pow_two,smul_eq_mul,inv_mul_cancel₀ h]

theorem Q_swap (hd : 2 ≤ d) : (flipOp (Fin d) * pt (Q d)).trace = (0:ℝ) := by
  rw [pt_Q,Matrix.mul_smul,mul_sub,mul_one,trace_smul,trace_sub,P_swap hd,trace_flip,
    Complex.ofReal_natCast,sub_self,smul_zero,Complex.ofReal_zero]

theorem line_moments (ha : 2 ≤ a) (hb : 2 ≤ b) (p : ℝ) :
    Moments (pt (line a b p)) 1 (p*a) (p*b) (p*a*b) := by
  rw [line_pt]
  have hQ := moments_box (Q_trace ha) (Q_trace hb) (Q_swap ha) (Q_swap hb)
  have hP := moments_box (P_trace ha) (P_trace hb) (P_swap ha) (P_swap hb)
  exact ((hQ.scale (1-p)).add (hP.scale p)).congr (by ring) (by ring) (by ring) (by ring)

theorem line_trace (ha : 2 ≤ a) (hb : 2 ≤ b) (p : ℝ) : (line a b p).trace = 1 := by
  simpa only [pt_trace,Complex.ofReal_one] using (line_moments ha hb p).tr

end Schmidt
