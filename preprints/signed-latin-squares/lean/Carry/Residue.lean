import Carry.Basic
import Carry.Statement
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]
variable {S D : Finset ℤ} {u' v' y' x' : ℤ}

def node (p i : ℕ) (x' : ℤ) : ℤ := (i : ℤ)+p*x'
def res (p : ℕ) (x' : ℤ) := (x' % ↑p).toNat

def part (p : ℕ) (S : Finset ℤ) (i : ℕ) :=
  (S.filter fun x => res p x = i).image (fun x => x / (p:ℤ))

def glue (p : ℕ) (X : ℕ → Finset ℤ) :=
  (range p).biUnion fun i => (X i).image (node p i)

lemma ip (p : ℕ) [Fact p.Prime] : (0:ℤ) < p := by exact_mod_cast pp p
lemma ip_ne (p : ℕ) [Fact p.Prime] : (p:ℤ) ≠ 0 := (ip p).ne'

lemma res_pow (p : ℕ) [Fact p.Prime] (x' : ℤ) : (res p x' : ℤ) = x' % ↑p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (ip_ne p))

lemma res_lt (p : ℕ) [Fact p.Prime] (x' : ℤ) : res p x' < p := by
  unfold res
  have := Int.emod_lt_of_pos x' (ip p)
  have := ip p
  omega

lemma join_res (p : ℕ) [Fact p.Prime] (x' : ℤ) :
    node p (res p x') (x'/p) = x' := by
  rw [node,res_pow,Int.emod_add_mul_ediv]

omit [Fact p.Prime] in
lemma res_node (hi : i < p) (x' : ℤ) :
    res p (node p i x') = i := by
  rw [res,node,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast _

lemma quo_node (hi : i < p) (x' : ℤ) :
    node p i x' / p = x' := by
  rw [node,Int.add_mul_ediv_left _ _ (ip_ne p),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

lemma part_iff (hi : i < p) : x' ∈ part p S i ↔ node p i x' ∈ S := by
  rw [part,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hs,rfl⟩ := mem_filter.mp hy
    rwa [join_res]
  intro h
  exact ⟨_,mem_filter.mpr ⟨h,res_node hi _⟩,quo_node hi _⟩

lemma part_glue (p : ℕ) [Fact p.Prime] (X : ℕ → Finset ℤ) (hi : i < p) :
    part p (glue p X) i = X i := by
  ext z
  rw [part_iff hi,glue,mem_biUnion]
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨w,hw,he⟩ := mem_image.mp h
    have hr := congrArg (res p) he
    rw [res_node hi,res_node (mem_range.mp hk)] at hr
    subst k
    have hx := congrArg (fun a : ℤ => a / (p:ℤ)) he
    rw [quo_node hi,quo_node hi] at hx
    rwa [←hx]
  exact fun h => ⟨i,mem_range.mpr hi,mem_image_of_mem _ h⟩

lemma part_zero (p : ℕ) [Fact p.Prime] (S : Finset ℤ) :
    0 ∈ part p S 0 ↔ 0 ∈ S := by simp [part_iff (pp p),node]

lemma class_sum (p : ℕ) [Fact p.Prime] (S : Finset ℤ) (g : ℤ → ℕ) :
    ∑ x ∈ S, g x =
      ∑ i ∈ range p, ∑ x ∈ part p S i, g (node p i x) := by
  have hl (x : ℤ) (_ : x ∈ S) := mem_range.mpr (res_lt p x)
  rw [←sum_fiberwise_of_maps_to (g:=res p) hl g]
  refine sum_congr rfl fun i hi => ?_
  have hd := mem_range.mp hi
  symm
  refine sum_bij' (fun a _ => node p i a) (fun a _ => a/p)
    (fun a ha => mem_filter.mpr ⟨(part_iff hd).mp ha,res_node hd a⟩) ?_
    (fun a _ => quo_node hd a) ?_ (fun _ _ => rfl)
  · intro a ha
    exact mem_image_of_mem _ ha
  intro a ha
  rw [←(mem_filter.mp ha).2,join_res]

lemma class_card (p : ℕ) [Fact p.Prime] (S : Finset ℤ) :
    S.card = ∑ i ∈ range p, (part p S i).card := by
  simpa using class_sum p S (fun _ => 1)

omit [Fact p.Prime] in
lemma unit_res (h : res p x' ≠ 0) : padicValInt p x' = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro he
  exact h (by simp [res,Int.dvd_iff_emod_eq_zero.mp he])

omit [Fact p.Prime] in
lemma disj_res (h : res p x' ≠ res p y') : padicValInt p (x'-y') = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro he
  obtain ⟨z,hz⟩ := he
  rw [show x'=y'+p*z by omega,res,Int.add_mul_emod_self_left] at h
  exact h rfl

lemma node_lt (p i : ℕ) [Fact p.Prime] (x' y' : ℤ) :
    node p i x' < node p i y' ↔ x' < y' := by
  rw [node,node,add_lt_add_iff_left,mul_lt_mul_iff_right₀ (ip p)]

lemma node_diff (p i : ℕ) [Fact p.Prime] (h : y' < x') :
    padicValInt p (node p i x'-node p i y') = 1 + padicValInt p (x'-y') := by
  rw [show node p i x' - node p i y' = (x'-y')*(p:ℤ) by unfold node;ring,
    padicValInt_mul_eq_succ _ (by omega),add_comm]
end Carry
