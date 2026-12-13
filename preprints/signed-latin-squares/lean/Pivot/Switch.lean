import Trail.Tables
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}

abbrev K := Fin 4
abbrev Pack (V : Type) := K → Perm V
abbrev Word (V : Type) := K → V
def br (P : Prop) : ℤ := by classical exact if P then 1 else 0

@[simp] lemma brT {P : Prop} (h : P) : br P = 1 := by simp [br,h]
@[simp] lemma brF {P : Prop} (h : ¬P) : br P = 0 := by simp [br,h]

lemma br_and (P Q : Prop) : br (P ∧ Q) = br P * br Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [br,hp,hq]

lemma br_all {A : Type} [Fintype A] (P : A → Prop) :
    br (∀ x, P x) = ∏ x, br (P x) := by
  classical
  by_cases h : ∀ x, P x
  · rw [brT h]
    exact (prod_eq_one fun x _ => brT (h x)).symm
  · rw [brF h]
    push Not at h
    obtain ⟨x,h⟩ := h
    exact (prod_eq_zero (mem_univ x) (brF h)).symm

def signP (P : Pack V) : ℤ := ∏ k, (Perm.sign (P k) : ℤ)
@[simp] lemma signP_mul (P Q : Pack V) :
    signP (P*Q) = signP P * signP Q := by
  simp only [signP,Pi.mul_apply,Perm.sign_mul,Units.val_mul,prod_mul_distrib]

def arm (P : Pack V) (x : V) : Word V := fun k => P k x
def allow (z : V) (f g : Word V) := ∀ k, f k = z ∨ f k = g k
def hit (z : V) (P : Pack V) (g : V → Word V) := ∀ i, allow z (arm P i) (g i)

lemma oneColumn (z : V) (g : V → V) :
    (∑ s : Perm V, (Perm.sign s : ℤ) * br (∀ i, s i = z ∨ s i = g i))
    = ∑ s : Perm V, (Perm.sign s : ℤ) * br (∀ i, s i = g i) := by
  classical
  by_cases hg : Function.Injective g
  · refine sum_congr rfl fun s _ => congrArg (fun c => (Perm.sign s : ℤ)*br c) (propext ?_)
    constructor
    · intro h i
      obtain ⟨j,hj⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,rfl⟩).2 z
      have hs : s j = z := (h j).elim id (fun e => e.trans hj)
      rcases h i with e|e
      · rw [s.injective (e.trans hs.symm),hs,hj]
      · exact e
    · exact fun h i => Or.inr (h i)
  · have h0 : ∀ s : Perm V, ¬ ∀ i, s i = g i := by
      intro s h
      apply hg
      rw [← funext h]
      exact s.injective
    rw [sum_eq_zero (s:=univ) (f:=fun s : Perm V =>
      (Perm.sign s : ℤ) * br (∀ i, s i = g i)) (by intro s _; rw [brF (h0 s),mul_zero])]
    unfold Function.Injective at hg
    push Not at hg
    obtain ⟨a,b,he,hn⟩ := hg
    have fix (x : V) : g (swap a b x) = g x := by
      rw [swap_apply_def]; split_ifs <;> grind
    apply sum_involution (fun s _ => s * swap a b)
    · intro s _
      have ht : (∀ i, (s * swap a b) i = z ∨ (s * swap a b) i = g i) ↔
          (∀ i, s i = z ∨ s i = g i) := by
        constructor
        · intro h x
          simpa only [Perm.mul_apply,swap_apply_self,fix] using h (swap a b x)
        · intro h x
          simpa only [Perm.mul_apply,fix] using h (swap a b x)
      rw [ht,Perm.sign_mul,Perm.sign_swap hn]
      simp
    · intro s _ _ e
      have : s b = s a := by simpa using congrArg (fun t : Perm V => t a) e
      exact hn (s.injective this.symm)
    · exact fun _ _ => mem_univ _
    · intro s _
      simp [mul_assoc]

end Pivot
