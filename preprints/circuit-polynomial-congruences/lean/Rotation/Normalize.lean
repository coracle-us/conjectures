import Rotation.Leading
/-!
# Cancel the predictable factorial in the first digit
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open AlonTarsiOrders
open scoped Nat
variable {p a m : ℕ} [hp : Fact p.Prime]

def unit (a b : ℕ) : ℤ := (-1:ℤ)^a * (a ! : ℤ) * (b ! : ℤ)

lemma split_factorial (p a b : ℕ) [Fact p.Prime] :
    ∃ u : ℕ, (a*p+b)! = p^a*u ∧ (u:ZMod p) = ((unit a b:ℤ):ZMod p) := by
  induction a generalizing b with
  | zero => exact ⟨b !,by simp,by simp [unit]⟩
  | succ a ih =>
    induction b with
    | zero =>
      obtain ⟨u,e,v⟩ := ih (p-1)
      have pp : p ≠ 0 := (Fact.out (p:=Nat.Prime p)).ne_zero
      refine ⟨(a+1)*u,?_,?_⟩
      · rw [add_zero,← Nat.mul_factorial_pred (mul_ne_zero (Nat.succ_ne_zero a) pp),
          show (a+1)*p-1 = a*p+(p-1) by rw [add_mul,one_mul];omega,e,Nat.succ_eq_add_one]
        ring
      · rw [Nat.cast_mul,v,unit,unit,Nat.factorial_succ]
        push_cast
        rw [ZMod.wilsons_lemma]
        simp only [Nat.factorial_zero,Nat.cast_one]
        ring
    | succ b ih' =>
      obtain ⟨u,e,v⟩ := ih'
      refine ⟨((a+1)*p+b+1)*u,?_,?_⟩
      · rw [← add_assoc,Nat.factorial_succ,e]
        ring
      · rw [Nat.cast_mul,v,unit,unit,Nat.factorial_succ b]
        push_cast
        rw [ZMod.natCast_self]
        ring

lemma unit_ne (ha : a < p) (hm : m ≤ p) :
    ((unit a (m-1):ℤ):ZMod p) ≠ 0 := by
  have f (b : ℕ) (h : b < p) : (b !:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,hp.out.dvd_factorial]
    exact h.not_ge
  have := hp.out.pos
  unfold unit
  push_cast
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (f a ha))
    (f _ (by omega))

variable [NeZero (a*p+m)]

omit [Fact p.Prime] [NeZero (a*p+m)] in
lemma enough (ha : a < p) (hm : 1 ≤ m) : a+tri a+1 ≤ a*p+m := by
  unfold tri
  have h := Nat.mul_le_mul_left a (show a+1 ≤ p from ha)
  rw [mul_add,mul_one] at h
  rw [add_mul,one_mul]
  have h' : a ≤ a*a := Nat.le_self_pow (by decide : 2 ≠ 0) a |>.trans_eq (sq a)
  omega

theorem triangular (ha : a < p) (hl : 1 ≤ m) (hm : m ≤ p)
    (ho : a+tri a ≤ order p a m) :
    (p:ℤ)^(tri a) ∣ unipotentSignedCount (a*p+m) := by
  have d := factorial_dvd ha.le hl (by have := enough ha hl;omega) ho le_rfl
  obtain ⟨u,e,v⟩ := split_factorial p a (m-1)
  rw [Nat.add_sub_assoc hl,e,Nat.cast_mul,Nat.cast_pow,pow_add,mul_assoc] at d
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu : p.Coprime u := hp.out.coprime_iff_not_dvd.mpr (by
    rw [← ZMod.natCast_eq_zero_iff,v]
    exact unit_ne ha hm)
  exact hu.isCoprime.pow_left.dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp d)

theorem normalized (ha : a < p) (hl : 1 ≤ m) (hm : m ≤ p)
    (ho : a+tri a+1 ≤ order p a m) :
    unit a (m-1) * unipotentSignedCount (a*p+m) ≡
       (p:ℤ)^(tri a) * (moment p a m / (p:ℤ)^a) * factor a [ZMOD (p:ℤ)^(tri a+1)] := by
  have d := leading ha.le hl (enough ha hl) ho le_rfl
  have hv := triangular ha hl hm (by omega)
  have hd : (p:ℤ)^a ∣ moment p a m := moment_dvd (by omega)
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨u,e,v⟩ := split_factorial p a (m-1)
  have hu : unit a (m-1) ≡ (u:ℤ) [ZMOD (p:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,v]
  have hl' : unit a (m-1) * unipotentSignedCount (a*p+m) ≡
      (u:ℤ) * unipotentSignedCount (a*p+m) [ZMOD (p:ℤ)^(tri a+1)] := by
    rw [Int.modEq_iff_dvd,← sub_mul,pow_succ']
    exact mul_dvd_mul (Int.modEq_iff_dvd.mp hu) hv
  apply hl'.trans
  apply (Int.ModEq.mul_left_cancel_iff' (pow_ne_zero a hn)).mp
  rw [← pow_add,← add_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_comm ((p:ℤ)^a) ((p:ℤ)^(tri a)),mul_assoc ((p:ℤ)^(tri a)),Int.mul_ediv_cancel' hd]
  rw [Nat.add_sub_assoc hl,e,Nat.cast_mul,Nat.cast_pow] at d
  exact d

end Rotation
