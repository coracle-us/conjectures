import Cumulants.Difference
/-! The integral moment-cumulant recurrence, without factorial divisions. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
variable {R : Type} [CommRing R]

def Law (A H : ℕ → R) : Prop :=
  A 0 = 1 ∧ ∀ n, A (n+1) = cut n fun i j => H i * A j

def bell (H : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => ∑ j ∈ (range (n+1)).attach,
      (n.choose j.val:R) * (H (n-j.val) * bell H j.val)
termination_by n => n
decreasing_by exact mem_range.mp j.property

def logD (A : ℕ → R) (n : ℕ) : R :=
  A (n+1) - ∑ i ∈ (range n).attach, (n.choose i.val:R) * (logD A i.val * A (n-i.val))
termination_by n
decreasing_by exact mem_range.mp i.property

lemma bell_law (H : ℕ → R) : Law (bell H) H := by
  constructor
  · rw [bell]
  · intro n
    rw [bell,cut_flip,cut]
    exact sum_attach (range (n+1)) (fun j => (n.choose j:R) * (H (n-j) * bell H j))

lemma logD_eq (A : ℕ → R) (n : ℕ) :
    logD A n = A (n+1) - ∑ i ∈ range n, (n.choose i:R) * (logD A i * A (n-i)) := by
  rw [logD]
  exact congrArg (A (n+1) - ·) (sum_attach (range n) (fun i => (n.choose i:R) * (logD A i * A (n-i))))

lemma logD_law {A : ℕ → R} (h : A 0 = 1) : Law A (logD A) := by
  refine ⟨h,fun n => ?_⟩
  rw [cut,sum_range_succ,Nat.choose_self,Nat.cast_one,Nat.sub_self,h,mul_one,one_mul,logD_eq A n]
  abel

variable {A H B K : ℕ → R}

lemma Law.bell (h : Law A H) : A = Cumulants.bell H := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h' := bell_law H
    cases n with
    | zero => rw [h.1,h'.1]
    | succ n =>
      rw [h.2,h'.2]
      exact cut_congr fun i j he => by rw [ih j (by omega)]

lemma Law.logD (h : Law A H) : Cumulants.logD A = H := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [logD_eq,h.2,cut,sum_range_succ,Nat.choose_self,Nat.cast_one,Nat.sub_self,h.1,
      mul_one,one_mul]
    have e : ∑ i ∈ range n, (n.choose i:R) * (Cumulants.logD A i * A (n-i)) =
         ∑ i ∈ range n, (n.choose i:R) * (H i * A (n-i)) := by
      exact sum_congr rfl fun i hi => by rw [ih _ (mem_range.mp hi)]
    rw [e,add_sub_cancel_left]

def conv (A B : ℕ → R) (n : ℕ) : R := cut n fun i j => A i * B j

lemma Law.conv (ha : Law A H) (hb : Law B K) :
    Law (Cumulants.conv A B) (fun i => H i + K i) := by
  constructor
  · simp [Cumulants.conv,ha.1,hb.1]
  intro n
  unfold Cumulants.conv
  rw [cut_succ]
  simp only [ha.2,hb.2,cut_mul,mul_cut,add_mul,cut_add]
  rw [reassoc n (fun i j k => H i * A j * B k),switch n (fun i j k => A i * (K j * B k))]
  simp only [mul_assoc,mul_left_comm (K _)]

lemma Law.scale (ha : Law A H) (x : R) :
    Law (fun i => A i * x^i) (fun i => H i * x^(i+1)) := by
  refine ⟨by simp [ha.1],?_⟩
  intro n
  dsimp only
  rw [ha.2,cut_mul]
  apply cut_congr
  intro i j he
  rw [show n+1=i+1+j by omega,pow_add]
  ring

lemma ratio (ha : Law A H) (hb : Law B K) (n : ℕ) :
    B n = cut n fun i j => A i * bell (fun k => K k - H k) j := by
  let G := fun k => K k - H k
  have hx := ha.conv (bell_law G)
  have h : (fun i => H i + G i) = K := by funext i;unfold G;ring
  rw [h] at hx
  exact congrFun (hb.bell.trans hx.bell.symm) n

lemma bell_smooth (p : R) (H : ℕ → ℕ → R)
    (h : ∀ i, Smooth p (i+1) (fun b => H b i)) (n : ℕ) :
    Smooth p n (fun b => bell (H b) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [(bell_law _).1]
      exact Smooth.const _
    | succ n =>
      simp only [(bell_law _).2]
      apply smooth_cut
      intro i j he
      rw [show n+1=i+1+j by omega]
      exact (h i).mul (ih j (by omega))

end Cumulants
