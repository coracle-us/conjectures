import Crest.Result
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace CrestSample
open Universal CrestSheet
lemma h5 : H 5 124=378 := by decide +kernel
lemma b5 : B 5 124=99 := by decide +kernel
lemma v5 : V 5 124=28 := by decide +kernel
lemma at5 : (5:ℤ)^477 ∣ SpinSheet.AT 124 := by
  have h := Universal.beyond 5 124 (by decide) (by decide) (by decide)
  rw [Summit.energy] at h
  change (5:ℤ)^(H 5 124 + B 5 124 + padicValNat 5 124) ∣ SpinSheet.AT 124 at h
  rw [h5,b5,show padicValNat 5 124=0 by decide +kernel] at h
  exact h
lemma vnat : padicValNat 5 124=0 := by decide +kernel

lemma leading : (5:ℤ)^478 ∣ SpinSheet.AT 124 ↔ (5:ℤ)^29 ∣ c 124 378 := by
  have h := Crest.first 5 124 (by decide) (by decide) (by decide) (by decide)
  rw [h5,b5,vnat,v5] at h
  exact h

def task (k q x : ℕ) :=
  let a := 5^k*q
  let b := (k+1)*q+V 5 q+V 5 x
  H 5 124+59+b+(5^k-1)*(b-1) ≤ a*(a-1+x)+H 5 x

lemma finite0 : ∀ i : Fin 24, task 0 (i.val+1) (124-5*(i.val+1)) := by
  unfold task
  decide +kernel

lemma finite1 : ∀ i : Fin 4, task 1 (i.val+1) (124-25*(i.val+1)) := by
  unfold task
  decide +kernel

lemma ok59 : valid 5 124 59 := by
  refine ⟨by decide,Or.inr ⟨by decide +kernel,?_⟩⟩
  intro k q x hq hn
  change task k q x
  have hk : k ≤ 1 := by
    by_contra he
    have h1 : 5^2 ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 := Nat.le_mul_of_pos_right (5^k) hq
    omega
  interval_cases k
  · simp only [pow_zero,one_mul] at hn
    simpa only [Nat.sub_add_cancel hq,show 124-5*q=x by omega] using
      finite0 ⟨q-1,by omega⟩
  · simp only [pow_one] at hn
    simpa only [Nat.sub_add_cancel hq,show 124-25*q=x by omega] using
      finite1 ⟨q-1,by omega⟩

lemma many : (5:ℤ)^536 ∣ SpinSheet.AT 124 ↔ (5:ℤ)^465 ∣ (R 5 124 59).eval 0 := by
  have h := Crest.test 5 124 59 (by decide) (by decide) ok59
  rw [h5,b5,vnat,v5] at h
  exact h

lemma read59 :
    (Nat.factorial 123:ℤ) * SpinSheet.AT 124 ≡
    (rootProduct 5 124).eval 0 * (R 5 124 59).eval 0 [ZMOD (5:ℤ)^564] := by
  have h := Crest.digits 5 124 59 (by decide) (by decide) ok59
  rw [h5,b5,v5,show (-1:ℤ)^(124*(124-1)/2)=1 by decide +kernel,one_mul] at h
  exact h

lemma at7 : (7:ℤ)^201 ∣ SpinSheet.AT 124 := by
  have h := Universal.beyond 7 124 (by decide) (by decide) (by decide)
  rw [show Bridge.profile 7 (124-1)+padicValNat 7 124=201 by decide +kernel] at h
  exact h

lemma at61 : (61:ℤ)^3 ∣ SpinSheet.AT 124 := by
  have h := Universal.orders 61 124 (by decide) (by decide)
  rw [show Bridge.profile 61 (124-1)+padicValNat 61 124-losses 61 124=3 by decide +kernel] at h
  exact h

lemma at61extra : (61:ℤ)^4 ∣ SpinSheet.AT 124 ↔ (61:ℤ)^3 ∣ c 124 3 := by
  have h := Crest.test 61 124 1 (by decide) (by decide) (by
    refine ⟨by decide,Or.inr ⟨by decide +kernel,?_⟩⟩
    intro k q x hq hn
    have h1 : k=0 := by
      by_contra he
      have h2 := Nat.le_self_pow he 61
      have h3 := Nat.le_mul_of_pos_right (61^k) hq
      omega
    subst k
    simp only [pow_zero,one_mul] at *
    have h2 : q ≤ 2 := by omega
    interval_cases q
    · rw [show x=63 by omega]
      decide +kernel
    · rw [show x=2 by omega]
      decide +kernel)
  have e : R 61 124 1=Crest.readout 61 124 1 := Crest.same _ _ _
  rw [e,Crest.read_one,Polynomial.eval_C,
    show H 61 124=3 by decide +kernel,show B 61 124=0 by decide +kernel,
    show Summit.power 61 124=3 by decide +kernel,show V 61 124=2 by decide +kernel,
    show padicValNat 61 124=0 by decide +kernel,
    show ((61:ℕ):ℤ)^(2+3+1) = 61^3 * 61^3 by norm_num] at h
  change (61:ℤ)^4 ∣ SpinSheet.AT 124 ↔ (61:ℤ)^3 * 61^3 ∣ 61^3 * c 124 3 at h
  rw [mul_dvd_mul_iff_left (by norm_num : (61:ℤ)^3 ≠ 0)] at h
  exact h

end CrestSample
