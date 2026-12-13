import CutFour.Body

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

abbrev Freq := N → ℤ
def e (i : N) : Freq := Pi.single i 1
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- Rows in paired order have exponents eᵢ followed by eᵢ−e₀. -/
def exponent (p : J) : Freq := e p.2 - bit p.1 • e 0

def Moment {ι : Type} (b : ι → Freq) (T : Matrix ι ι ℂ) : Prop :=
  (∀ i, T i i = 1) ∧ ∀ i j k l, b i - b j = b k - b l → T i j = T k l

theorem total (p : J) : ∑ j, exponent p j = 1 - bit p.1 := by
  simp [exponent,e, Pi.single_apply,Finset.sum_sub_distrib, mul_ite]

theorem unit_difference {i j k l : N} (h : e i - e j = e k - e l) :
    i = j ∧ k = l ∨ i = k ∧ j = l := by
  by_cases he : i = j
  · subst j
    left
    refine ⟨rfl,?_⟩
    by_contra hn
    have a := congrFun h k
    simp [e,Pi.single_apply,hn] at a
  right
  have hik : i = k := by
    by_contra hh
    have a := congrFun h i
    simp [e,Pi.single_apply,he,hh] at a
    split at a <;> omega
  subst k
  refine ⟨rfl,?_⟩
  have a := congrFun (sub_right_inj.mp h) j
  by_contra hh
  simp [e,hh] at a

theorem moment_of_paired (T : Big) (hp : T.IsHermitian) (ht : Paired T) : Moment exponent T := by
  refine ⟨ht.1,?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,k⟩ ⟨d,l⟩ hd
  have hh := congrArg (fun x : Freq => ∑ t, x t) hd
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,total] at hh
  have he : bit a - bit b = bit c - bit d := by omega
  have hu : e i - e j = e k - e l := by
    have hl (a b : Bool) (i j : N) :
        exponent (a,i) - exponent (b,j) = e i - e j - (bit a - bit b) • e 0 := by
      simp only [exponent,sub_smul]
      abel
    rwa [hl,hl,he,sub_left_inj] at hd
  rcases unit_difference hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases a <;> cases b <;> cases c <;> cases d <;> simp [bit] at he
    all_goals first | rw [ht.1,ht.1] | exact ht.2.2 _ _ |
      rw [← hp.apply (true,_) (false,_), ← hp.apply (true,_) (false,_),ht.2.2 _ k]
  · cases a <;> cases b <;> cases c <;> cases d <;> simp [bit] at he
    all_goals first | rfl | exact ht.2.1 _ _ | exact (ht.2.1 _ _).symm

theorem paired_of_moment (T : Big) (hm : Moment exponent T) : Paired T := by
  refine ⟨hm.1,fun i j => hm.2 _ _ _ _ ?_,fun i j => hm.2 _ _ _ _ ?_⟩
  · simp only [exponent,bit,Bool.false_eq_true,if_false,if_true,zero_smul,one_smul]
    abel
  · simp only [exponent,bit,Bool.false_eq_true,if_false,if_true,zero_smul,one_smul]
    abel

end CutFour

