import Pivot.Local
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


lemma count {A : Type} [Fintype A] (P : A → Prop) [Fintype {x // P x}] :
   (∑ x, br (P x)) = (Fintype.card {x // P x} : ℤ) := by
  classical
  rw [Fintype.card_subtype P]
  simp [br]

lemma line_factor (hp : 5 ≤ p) (hv : Fintype.card V = 2*p+1)
    (z : V) (B : Finset V) (hb : #B = p-2) (f : Word V) :
    (∑ g : Word V, br (ok B g) * br (allow z f g)) =
    br (clear z B f) * (p.ascFactorial #(marks z f) : ℤ) := by
  classical
  simp_rw [← br_and]
  by_cases h : clear z B f
  · rw [brT h,one_mul,count]
    change (Fintype.card (Completion z B f) : ℤ) = _
    rw [Fintype.card_congr (bij h),Fintype.card_embedding_eq,Fintype.card_coe,
        Fintype.card_coe,card_avail h,hv,hb]
    have ht := card_taken z f
    rw [show 2*p+1-(p-2+#(taken z f)) = (p-1)+#(marks z f) by omega,
      Nat.add_descFactorial_eq_ascFactorial,show p-1+1=p by omega]
  · rw [brF h,zero_mul]
    exact sum_eq_zero fun g _ => brF fun h' => h (is_clear h'.1 h'.2)

abbrev Box (V : Type) := Pack V × Edges V
def regular (d : ℕ) (D : Edges V) := ∀ i, row D i = d ∧ col D i = d
def valid (d : ℕ) (t : Box V) :=
  regular d t.2 ∧ ∀ i, ok (line t.2 i) (arm t.1 i)
def openBox (p : ℕ) (z : V) (t : Box V) :=
  regular (p-2) t.2 ∧ ∀ i, clear z (line t.2 i) (arm t.1 i)
def weight (p : ℕ) (z : V) (t : Box V) : ℤ :=
  signP t.1 * ∏ i, (p.ascFactorial #(marks z (arm t.1 i)) : ℤ)
def total (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) :=
  ∑ t : Box V, signP t.1 * br (valid d t)

lemma change_col (hp : 5 ≤ p) (hv : Fintype.card V = 2*p+1)
    (z : V) :
   total V (p-2) = ∑ t : Box V, weight p z t * br (openBox p z t) := by
  unfold total
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s:=univ) (t:=univ) (f:=fun P D => weight p z (P,D) * br (openBox p z (P,D)))]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : regular (p-2) D
  · let M (i : V) (g : Word V) := br (ok (line D i) g)
    have hi : ∀ P : Pack V, br (valid (p-2) (P,D)) = ∏ i, M i (arm P i) := by
      intro P
      rw [valid,br_and,brT h,one_mul,br_all]
    simp_rw [hi]
    rw [← replace z M]
    refine sum_congr rfl fun P _ => ?_
    have loc (i : V) := line_factor hp hv z (line D i) (h i).1 (arm P i)
    change signP P * (∏ i, ∑ g, br (ok (line D i) g) * br (allow z (arm P i) g)) =
      weight p z (P,D) * br (openBox p z (P,D))
    simp_rw [loc]
    rw [weight,openBox,br_and,brT h,one_mul,br_all,prod_mul_distrib]
    dsimp only
    ring
  · apply Eq.trans (b:=0)
    · exact sum_eq_zero fun P _ => mul_eq_zero_of_right _ (brF fun hv => h hv.1)
    · exact (sum_eq_zero fun P _ => mul_eq_zero_of_right _ (brF fun hv => h hv.1)).symm

end Pivot
