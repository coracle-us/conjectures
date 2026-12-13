import Ladder.Span
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open scoped Nat
variable {F : R →ₗ[K] K} {S T : Rates m}
variable [Fact p.Prime]

def tailCost (p : ℕ) (T : Rates m) := ∑ k, (m-(k.val+1)) * padicValNat p (T k)!

def regular (p : ℕ) (T : Rates m) := ∀ (i j : Fin m), i < j → ∀ a : ℕ,
    T j / p^a % p ≠ 0 → T i / p^a % p = p-1

structure Ledger (p D E : ℕ) (B : Grid m) (T : Rates m) : Prop where
  deg : area B + size T = D
  enough : D ≤ m*slots T
  work : E ≤ fee p B + paid p T
  endgame : D = m*slots T → tailCost p T ≤ fee p B
  order : regular p T

lemma load_small (i : Fin m) (d : ℕ) : load m (p-1) d i < p := by
  have hp := (Fact.out : p.Prime).pos
  unfold load
  omega

lemma regular_blend (d : ℕ) (ht : regular p T) :
    regular p (blend p (load m (p-1) d) T) := by
  intro i j hij a h
  have hp := (Fact.out : p.Prime).pos
  cases a with
  | zero =>
    simp only [blend,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (load_small _ _)] at h ⊢
    have he := Nat.mul_le_mul_right (p-1) (show i.val + 1 ≤ j.val from hij)
    rw [add_mul,one_mul] at he
    unfold load at h ⊢
    omega
  | succ a =>
    simp only [blend,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt (load_small _ _),zero_add] at h ⊢
    exact ht i j hij a h

lemma sizes (S T : Rates m) (p : ℕ) :
    slots (blend p S T) = slots S + p*slots T ∧
    size (blend p S T) = size S + p*size T := by
  simp only [slots,size,blend,mul_add,mul_left_comm (_+1) p,sum_add_distrib,mul_sum]
  exact ⟨trivial,trivial⟩

lemma payments (h : ∀ k, S k < p) (T : Rates m) :
    paid p (blend p S T) = paid p T + size T ∧
    tailCost p (blend p S T) + size T = tailCost p T + m*slots T := by
  have he (k : Fin m) : padicValNat p (blend p S T k)! =
      padicValNat p (T k)! + T k := by
    rw [blend,add_comm,padicValNat_factorial_mul_add _ (h k),padicValNat_factorial_mul]
  constructor
  · simp only [paid,he,mul_add,sum_add_distrib,size]
  simp only [tailCost,size,slots,he,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_add,add_assoc,←add_mul,Nat.sub_add_cancel i.isLt]

lemma Ledger.step {D E : ℕ} (ht : Ledger p D E B T) {C : Grid m} {d : ℕ}
    (hs : S = load m (p-1) d) (hd : area C + size S = d) (he : d ≤ m*slots S) :
    Ledger p (d+p*D) (E+D) (C+p • B) (blend p S T) := by
  obtain ⟨h1,h2⟩ := sizes S T p
  obtain ⟨h3,h4⟩ := payments (p:=p) (S:=S) (fun i => by rw [hs]; apply load_small) T
  have hg := ht.deg
  have hu := Nat.add_le_add he (Nat.mul_le_mul_left p ht.enough)
  rw [mul_left_comm p m,←mul_add,←h1] at hu
  have hc : fee p B + area B ≤ fee p (C+p • B) := by
    have hh := fee_add p C (p • B)
    rw [fee_smul] at hh
    omega
  refine ⟨?_,hu,?_,?_,hs ▸ regular_blend d ht.order⟩
  · rw [area_add,area_smul,h2,←hd,←hg,mul_add]
    omega
  · have hw := ht.work
    omega
  intro hk
  rw [h1,mul_add,mul_left_comm m p] at hk
  have hx := Nat.mul_le_mul_left p ht.enough
  have hy : D = m*slots T := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (by omega)
  have hz := ht.endgame hy
  omega

end Ladder
