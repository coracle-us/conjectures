import Rotation.Spin
/-! Leading residues without cancellation in the coefficient ring. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Voltage
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (routes)
variable {p : ℕ} [Fact p.Prime]

variable {A : Type} [CommRing A]

def Lead (p n : ℕ) (z x : A) : Prop :=
  ∃ u : A, z = (p:A)^n * (x + (p:A)*u)

namespace Lead
variable {n m : ℕ} {x y z w : A}
omit [Fact p.Prime] in
lemma exact' (n : ℕ) (x : A) : Lead p n ((p:A)^n*x) x := ⟨0,by simp⟩
omit [Fact p.Prime] in
lemma zero : Lead p n (0:A) 0 := ⟨0,by simp⟩
omit [Fact p.Prime] in
lemma one : Lead p 0 (1:A) 1 := ⟨0,by simp⟩
omit [Fact p.Prime] in
lemma of_dvd (h : (p:A)^(n+1) ∣ z) : Lead p n z 0 := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,by rw [hu,pow_succ]; ring⟩
omit [Fact p.Prime] in
lemma of_sub (h : (p:A)^(n+1) ∣ z - (p:A)^n*x) : Lead p n z x := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,?_⟩
  rw [sub_eq_iff_eq_add.mp hu,pow_succ]
  ring
omit [Fact p.Prime] in
lemma dvd (h : Lead p n z x) : (p:A)^(n+1) ∣ z - (p:A)^n*x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,by rw [pow_succ]; ring⟩
omit [Fact p.Prime] in
lemma change (h : Lead p n z x) (e : (p:A) ∣ x-y) : Lead p n z y := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,hv⟩ := e
  exact ⟨u+v,by rw [sub_eq_iff_eq_add.mp hv]; ring⟩
omit [Fact p.Prime] in
lemma add (a : Lead p n z x) (b : Lead p n w y) : Lead p n (z+w) (x+y) := by
  obtain ⟨u,rfl⟩ := a; obtain ⟨v,rfl⟩ := b
  exact ⟨u+v,by ring⟩
omit [Fact p.Prime] in
lemma sub (a : Lead p n z x) (b : Lead p n w y) : Lead p n (z-w) (x-y) := by
  obtain ⟨u,rfl⟩ := a; obtain ⟨v,rfl⟩ := b
  exact ⟨u-v,by ring⟩
omit [Fact p.Prime] in
lemma mul (a : Lead p n z x) (b : Lead p m w y) : Lead p (n+m) (z*w) (x*y) := by
  obtain ⟨u,rfl⟩ := a; obtain ⟨v,rfl⟩ := b
  exact ⟨u*y+x*v+p*u*v,by rw [pow_add]; ring⟩
omit [Fact p.Prime] in
lemma shift (m : ℕ) (h : Lead p n z x) : Lead p (m+n) ((p:A)^m*z) x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,by rw [pow_add,mul_assoc]⟩
omit [Fact p.Prime] in
lemma sum {ι : Type} {s : Finset ι} {f g : ι → A}
    (h : ∀ i ∈ s, Lead p n (f i) (g i)) : Lead p n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  apply of_sub
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i hi => (h i hi).dvd
omit [Fact p.Prime] in
lemma prod {ι : Type} {s : Finset ι} {f g : ι → A}
    (h : ∀ i ∈ s, Lead p n (f i) (g i)) :
    Lead p (s.card*n) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (p:=p) (A:=A))
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx,add_mul,one_mul,add_comm,prod_insert hx,prod_insert hx]
    exact (h x (mem_insert_self ..)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))
end Lead

omit [Fact p.Prime] in
lemma first_order {ι : Type} (S : Finset ι) (f : ι → A) :
    ∃ z, ∏ i ∈ S, (1+(p:A)*f i) = 1+(p:A)*(∑ i ∈ S, f i) + (p:A)^2*z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz⟩ := ih
    rw [prod_insert hi,sum_insert hi,hz]
    exact ⟨z + f i * ((∑ j ∈ S, f j) + (p:A)*z),by ring⟩

lemma lift_power (hp : 3 ≤ p) (x : A) :
    ∃ z, (1+(p:A)*x)^p = 1+(p:A)^2*x + (p:A)^3*z := by
  have hh : (p:A)^3 ∣ ∑ i ∈ range (p-2),
      ((p:A)*x)^(i+2) * (1:A)^(p-(i+2)) * p.choose (i+2) := by
    apply dvd_sum
    intro i hi
    have lt := mem_range.mp hi
    rw [mul_pow,one_pow,mul_one]
    have h : (p:A) ∣ (p.choose (i+2):A) := by
      exact map_dvd (Nat.castRingHom A) ((Fact.out : p.Prime).dvd_choose_self (by omega : i+2 ≠ 0) (by omega))
    exact (show (p:A)^3 = (p:A)^2 * p by ring) ▸
      mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2 ≤ i+2)) _) h
  obtain ⟨z,hz⟩ := hh
  rw [add_comm,add_pow,sum_range_succ]
  have hsum : ∀ f : ℕ → A, ∑ i ∈ range p, f i = f 0 + f 1 +
      ∑ i ∈ range (p-2), f (i+2) := by
    intro f
    have h := sum_range_add f 2 (p-2)
    rw [show 2+(p-2)=p by omega] at h
    rw [h,sum_range_succ,sum_range_succ]
    simp [add_comm 2]
  rw [hsum,hz]
  simp only [one_pow,mul_one,pow_zero,pow_one,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.choose_self,Nat.cast_one]
  refine ⟨z+(p:A)^(p-3)*x^p,?_⟩
  rw [mul_pow, mul_add ((p:A)^3), ← mul_assoc ((p:A)^3), ← pow_add, show 3+(p-3) = p by omega]
  ring

end Voltage
