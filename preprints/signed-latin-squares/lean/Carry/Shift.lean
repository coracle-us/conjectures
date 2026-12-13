import Carry.Shape
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

lemma prefix_wide (p k : ℕ) (A : List ℕ)
    (he : ∀ c ≤ k, score p k M c ≤ score p k N c) (hc : c ≤ k) :
    score p k (A++M) c ≤ score p k (A++N) c := by
  induction A generalizing c with
  | nil => exact he c hc
  | cons x A ih =>
    simp only [List.cons_append,score]
    exact Nat.add_le_add_left (ih (next_le _ _ _ _)) _

lemma prefix_full (hA : ∀ x ∈ A, k*(p-1) ≤ x) (s : ℕ)
    (he : score p k M k+s ≤ score p k N k) :
    score p k (A++M) k+s ≤ score p k (A++N) k := by
  induction A with
  | nil => exact he
  | cons x A ih =>
    obtain ⟨hx,hA⟩ := List.forall_mem_cons.mp hA
    simp only [List.cons_append,score,next_full hx,add_assoc]
    exact Nat.add_le_add_left (ih hA) _

lemma short (hh : h < k*(p-1)) (hc : c ≤ k) :
    nextC p k h c < k := by
  rw [next_small hh.le hc,Nat.div_lt_iff_lt_mul (pp p),←normal]
  omega

lemma increase (hh : h < k*(p-1)) (hc : c ≤ k) :
    nextC p k (h+p) c = nextC p k h c + 1 := by
  have := short hh hc
  rw [nextC,show h+p+c=h+c+p by omega,Nat.add_div_right _ (pp p)]
  rw [next_small hh.le hc] at this ⊢
  omega

lemma run_wide (hb : 0 < b) (hM : ∀ x ∈ M, x < k*(p-1)) (hc : c ≤ k) (N : List ℕ) :
    score p k (M++b::N) c ≤ score p k (liftRun p M ++ (b-1)::N) (c+1) := by
  induction M generalizing c with
  | nil =>
    simp only [liftRun,List.map_nil,List.nil_append,score,nextC,
      show b-1+(c+1)=b+c by omega]
    exact le_rfl
  | cons x M ih =>
    obtain ⟨hx,hm⟩ := List.forall_mem_cons.mp hM
    have eq : nextC p k (x+(p-1)) (c+1) = nextC p k x c + 1 := by
      rw [←increase hx hc]
      have := pp p
      simp only [nextC, show x+(p-1)+(c+1)=x+p+c by omega]
    simp only [List.cons_append,lift_cons,score,eq]
    exact Nat.add_le_add (Nat.le_succ _) (ih hm (next_le ..))

lemma run_narrow (hb : j*(p-1) < b) (hk : k ≤ j)
    (hM : ∀ x ∈ M, (j-1)*(p-1) ≤ x ∧ x ≤ j*(p-1)) (hc : c ≤ k) (N : List ℕ) :
    score p k (M++b::N) c ≤ score p k (liftRun p M ++ (b-1)::N) k := by
  induction M generalizing c with
  | nil =>
    have hh : k*(p-1) ≤ b-1 :=
      (Nat.mul_le_mul_right _ hk).trans (by omega)
    simp only [liftRun,List.map_nil,List.nil_append,score,next_full hh]
    exact Nat.add_le_add (next_le ..) (score_mono _ _ _ (next_le ..))
  | cons x M ih =>
    obtain ⟨hx,hm⟩ := List.forall_mem_cons.mp hM
    have hl : k*(p-1) ≤ x+(p-1) := by
      apply (Nat.mul_le_mul_right _ (hk.trans (show j ≤ j-1+1 by omega))).trans
      rw [Nat.succ_mul]
      omega
    simp only [lift_cons,List.cons_append,score,next_full hl]
    exact Nat.add_le_add (next_le ..) (ih hm (next_le ..))

lemma improved (he : Pinch p j a b A M) (hp : 0 < p) (N : List ℕ) (k : ℕ) :
    score p k (A++a::(M++b::N)) k + (if j=k then 1 else 0) ≤
      score p k (A++(a+p)::(liftRun p M ++ (b-1)::N)) k := by
  obtain ⟨ha,hb,hA,hl,hM⟩ := he
  rcases le_or_gt k j with hk|hk
  · apply prefix_full (fun x hx => (Nat.mul_le_mul_right _ hk).trans (hA x hx))
    have hh : k*(p-1) ≤ a+p := by
      apply (Nat.mul_le_mul_right _ (hk.trans (show j ≤ j-1+1 by omega))).trans
      rw [Nat.succ_mul]
      omega
    rw [score,score,next_full hh]
    have ht := run_narrow hb hk hM (next_le p k a k) N
    split
    · subst k
      have := short ha (le_refl j)
      omega
    have := next_le p k a k
    omega
  · rw [ite_eq_right (by omega : j ≠ k),add_zero]
    apply prefix_wide _ _ _ _ le_rfl
    intro c hc
    have hj := Nat.mul_lt_mul_of_pos_right hk (pt p)
    rw [score,score,increase (ha.trans hj) hc]
    exact Nat.add_le_add (Nat.le_succ _)
      (run_wide (by omega) (fun x hx => lt_of_le_of_lt (hM x hx).2 hj) (next_le ..) _)

theorem smooth (hf : Fits p m L) (he : ¬ Tame p L) :
    ∃ B, Fits p m B ∧ total p B = total p L ∧ gain p m L < gain p m B := by
  obtain ⟨j,A,a,M,b,N,rfl,hd⟩ := bad_shape he
  obtain ⟨hj,hf⟩ := edit_fits hd hf
  refine ⟨_,hf,(edit_total _ A M N a (Nat.zero_lt_of_lt hd.2.1)).symm,?_⟩
  have hi := sum_le_sum (s:=range m) (fun k _ => improved hd (pp p) N k)
  rw [sum_add_distrib] at hi
  simpa [gain,hj] using hi

end Carry
