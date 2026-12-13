import Carry.Plain
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]
variable {S D : Finset ℤ} {u' v' y' x' : ℤ}

def branch (p n : ℕ) (S : Finset ℤ) : ℕ → Finset ℤ
 | 0 => S
 | i+1 => consecutive (even (p-1) n i)

lemma add_units (p m n : ℕ) [Fact p.Prime] (hS : 0 ∉ S) :
    ∃ D : Finset ℤ, 0 ∉ D ∧ D.card = n+S.card ∧
      ptcost p m D = V p n + m*S.card + S.card.choose 2 + ptcost p m S := by
  let D := glue p (branch p n S)
  have he : part p D 0 = S := part_glue p _ (pp p)
  have hz : 0 ∉ D := by rw [←part_zero p D,he]; exact hS
  have ht (i : ℕ) (hi : i ∈ range (p-1)) :
      part p D (i+1) = consecutive (even (p-1) n i) :=
    part_glue p (branch p n S) (by have := mem_range.mp hi;omega)
  refine ⟨D,hz,?_,?_⟩
  · rw [←part_size p D,he,←even_sum n (pt p)]
    exact congrArg (· + S.card)
      (sum_congr rfl (fun i hi => by rw [ht i hi,consecutive_card]))
  rw [pt_split p m hz,he]
  have hv : V p n = layer p (p-1) n := rfl
  rw [hv,←even_J p n (pt p)]
  congr 3
  apply sum_congr rfl
  intro i hi
  rw [ht i hi,pair_seq,consecutive_card,J_eq]

lemma has_set (r : ℕ) : ∃ S : Finset ℤ, S.card = r ∧ 0 ∉ S := by
  obtain ⟨D,hz,hc,_⟩ := add_units 2 1 r (S:=∅) (by simp)
  exact ⟨D,by simpa using hc,hz⟩

lemma pt_exists (p m r : ℕ) :
    ∃ n : ℕ, ∃ S : Finset ℤ, S.card = r ∧ 0 ∉ S ∧ ptcost p m S = n := by
  obtain ⟨S,hs,hz⟩ := has_set r
  exact ⟨_,S,hs,hz,rfl⟩

open scoped Classical in
def opt (p m r : ℕ) := Nat.find (pt_exists p m r)

lemma optimal (p m r : ℕ) :
    ∃ S : Finset ℤ, S.card = r ∧ 0 ∉ S ∧ ptcost p m S = opt p m r := by
  classical
  exact Nat.find_spec (pt_exists p m r)

lemma opt_le (p m : ℕ) (hs : S.card = r) (hz : 0 ∉ S) :
    opt p m r ≤ ptcost p m S := by
  classical
  exact Nat.find_min' (pt_exists p m r) ⟨S,hs,hz,rfl⟩

lemma opt_zero (p m : ℕ) : opt p m 0 = 0 := by
  have he := opt_le p m (S:=∅) rfl (by simp)
  simpa [ptcost,ppair] using he

def price (p m n x : ℕ) := V p n + m*x + x.choose 2 + opt p m x

lemma opt_add (p m n x : ℕ) [Fact p.Prime] :
    opt p m (n+x) ≤ price p m n x := by
  obtain ⟨S,hc,hz,ho⟩ := optimal p m x
  obtain ⟨D,hd,hs,hq⟩ := add_units p m n hz
  rw [hc] at hs hq
  rw [ho] at hq
  exact (opt_le p m hs hd).trans_eq hq

lemma opt_min (p m r : ℕ) [Fact p.Prime] :
    ∃ n x, n+x=r ∧ opt p m r = price p m n x := by
  obtain ⟨S,hc,hz,ho⟩ := optimal p m r
  let x := (part p S 0).card
  have hx : x ≤ r := (part_le p S).trans_eq hc
  have hl := pt_lower p m hz
  have hd := opt_le p m (S:=part p S 0) rfl (by rwa [part_zero])
  rw [hc,ho] at hl
  have he := opt_add p m (r-x) x
  rw [Nat.sub_add_cancel hx] at he
  refine ⟨r-x,x,Nat.sub_add_cancel hx,le_antisymm he ?_⟩
  exact (Nat.add_le_add_left hd _).trans hl
end Carry
