import Ladder.Result
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N : List ℕ}

def f (p i : ℕ) := padicValNat p (i !)
def T (p i : ℕ) := i + f p i
def F (p r : ℕ) := ∑ i ∈ range r, f p i
def V (p r : ℕ) := ∑ i ∈ range r, T p (i/(p-1))
def J (p r : ℕ) := ∑ i ∈ range r, T p i

def total (p : ℕ) : List ℕ → ℕ
 | [] => 0
 | h :: L => h + p * total p L

def Fits (p m : ℕ) (L : List ℕ) : Prop := ∀ a ∈ L, a ≤ m*(p-1)

def nextC (p j h c : ℕ) := min j ((h+c)/p)

def score (p j : ℕ) : List ℕ → ℕ → ℕ
 | [], c => f p c
 | h :: L, c => nextC p j h c + score p j L (nextC p j h c)

def gain (p m : ℕ) (L : List ℕ) := ∑ j ∈ range m, score p j L j

def base (p m u : ℕ) := ∑ j ∈ range m, f p (u+j)

def drop (p j u x : ℕ) := f p (u+j) - T p (x+j)

def pay (p j : ℕ) : List ℕ → ℕ
 | [] => 0
 | h :: L => drop p j (total p (h::L)) (total p L) + total p L + pay p j L

def energy (p m : ℕ) (L : List ℕ) := ∑ j ∈ range m, pay p j L

def Cross (k : ℕ) (L : List ℕ) : Prop :=
  ∃ A h B, L = A ++ h :: B ∧ h < k ∧ ∃ b ∈ B, k < b

def Tame (p : ℕ) (L : List ℕ) : Prop := ∀ j : ℕ, ¬ Cross (j*(p-1)) L

lemma cross_cons (k a : ℕ) (L : List ℕ) :
    Cross k (a::L) ↔ (a < k ∧ ∃ b ∈ L, k < b) ∨ Cross k L := by
  constructor
  · rintro ⟨_|⟨d,D⟩,h,B,he,hl,hb⟩
    · simp at he
      exact Or.inl ⟨he.1.symm ▸ hl, he.2.symm ▸ hb⟩
    · simp only [List.cons_append,List.cons.injEq] at he
      exact Or.inr ⟨D,h,B,he.2,hl,hb⟩
  rintro (⟨h,w⟩|⟨D,h,B,he,hl,hb⟩)
  · exact ⟨[],a,L,rfl,h,w⟩
  exact ⟨a::D,h,B,congrArg (List.cons a) he,hl,hb⟩

lemma tail_tame (ha : Tame p (a::L)) : Tame p L :=
  fun j he => ha j ((cross_cons ..).mpr (Or.inr he))

lemma all_small (ha : Tame p (a::L)) (hx : a < j*(p-1)) :
    ∀ b ∈ L, b ≤ j*(p-1) :=
  fun b hb => le_of_not_gt fun he => ha j ((cross_cons ..).mpr
    (Or.inl ⟨hx,b,hb,he⟩))

variable [Fact p.Prime]

lemma pp (p : ℕ) [Fact p.Prime] : 0 < p := (Fact.out : p.Prime).pos
lemma pt (p : ℕ) [Fact p.Prime] : 0 < p-1 := by
  have := (Fact.out : p.Prime).one_lt
  omega

lemma f_mono (p : ℕ) [Fact p.Prime] : Monotone (f p) :=
  fun _ _ h => Rect.fac_mono _ h

lemma T_mono (p : ℕ) [Fact p.Prime] : Monotone (T p) :=
  fun _ _ h => Nat.add_le_add h (f_mono _ h)

lemma ft (p i : ℕ) [Fact p.Prime] : f p i = T p (i/p) := by
  rw [f,←padicValNat_mul_div_factorial (p:=p) i,padicValNat_factorial_mul,
    T,f,add_comm]

lemma f_split (p x h c : ℕ) [Fact p.Prime] :
    f p (h+p*x+c) = T p (x + (h+c)/p) := by
  rw [ft, show h+p*x+c=p*x+(h+c) by omega,Nat.mul_add_div (pp p)]

lemma normal (p j : ℕ) [Fact p.Prime] : j*(p-1)+j=j*p := by
  rw [Nat.mul_sub,Nat.mul_one]
  have : j ≤ j*p := Nat.le_mul_of_pos_right _ (pp p)
  omega

lemma next_full (hh : j*(p-1) ≤ h) : nextC p j h j = j := by
  rw [nextC,min_eq_left]
  rw [Nat.le_div_iff_mul_le (pp p),←normal]
  omega

lemma next_small (hh : h ≤ j*(p-1)) (hc : c ≤ j) :
    nextC p j h c = (h+c)/p := by
  rw [nextC,min_eq_right]
  have he := normal p j
  have hp := pp p
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
  omega

lemma next_mono (p j h : ℕ) (hc : c ≤ d) : nextC p j h c ≤ nextC p j h d :=
  min_le_min le_rfl (Nat.div_le_div_right (by omega))

lemma next_le (p j h c : ℕ) : nextC p j h c ≤ j := min_le_left _ _

lemma score_mono (p j : ℕ) [Fact p.Prime] (L : List ℕ) (hc : c ≤ d) :
    score p j L c ≤ score p j L d := by
  induction L generalizing c d with
  | nil => exact f_mono p hc
  | cons h L ih => exact Nat.add_le_add (next_mono _ _ _ hc) (ih (next_mono _ _ _ hc))

lemma score_le (p j : ℕ) [Fact p.Prime] (L : List ℕ) (c : ℕ) :
    score p j L c ≤ f p (total p L+c) := by
  induction L generalizing c with
  | nil => simp [score,total]
  | cons h L ih =>
    rw [score,total,f_split,T]
    have hd : nextC p j h c ≤ (h+c)/p := min_le_right _ _
    exact Nat.add_le_add (by omega) ((ih _).trans (f_mono p (by omega)))

lemma gain_le (p m : ℕ) [Fact p.Prime] (L : List ℕ) :
    gain p m L ≤ base p m (total p L) := sum_le_sum fun _ _ => score_le _ _ _ _

end Carry
