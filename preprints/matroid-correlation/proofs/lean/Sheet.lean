import Orbit

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {r : ℕ}

abbrev U (K : Type) (r : ℕ) := K × (Fin r → K)
abbrev W (K : Type) (r : ℕ) := U K r × K
abbrev Pt (K : Type) [Field K] (r : ℕ) := Form K (W K r)
abbrev Deck (K : Type) [Field K] (r : ℕ) := Finset (Pt K r)
abbrev Worlds (K : Type) [Field K] (r : ℕ) := Finset (Deck K r)
def high (_ : W K r) := True
def t : Pt K r := LinearMap.snd K _ _
def a : Pt K r := (LinearMap.fst K K _).comp (LinearMap.fst K _ _)
def ab (z : K) : Pt K r := a + z • t

@[simp] lemma time (x : W K r) : (t (K := K) (r := r)) x = x.2 := rfl
@[simp] lemma pivot (x : W K r) : (a (K := K) (r := r)) x = x.1.1 := rfl
@[simp] lemma slash (z : K) (x : W K r) : ab z x = x.1.1 + z * x.2 := rfl

def flat (x : W K r) := meet high t x
def upper (K : Type) [Field K] [Fintype K] (r : ℕ) : Worlds K r := tests K (r+2) high
def mid (K : Type) [Field K] [Fintype K] (r : ℕ) : Worlds K r := tests K (r+1) flat
def low (K : Type) [Field K] [Fintype K] (r : ℕ) : Worlds K r := tests K r (meet flat a)
def alt (r : ℕ) (z : K) : Worlds K r := tests K (r+1) (meet high (ab z))

lemma high_min : ExactSize K (r+2) (high (K := K) (r := r)) := by
  intro A h
  have hf := rank_ineq A fun x => h x trivial
  simpa [W,U,finrank_prod, Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hf

lemma flat_min : ExactSize K (r+1) (flat (K := K) (r := r)) := by
  intro A h
  have hu := high_min (insert t A) (by
    intro x _ hx
    rw [z_insert] at hx
    exact h x ⟨trivial,hx.1⟩ hx.2)
  have := card_insert_le (t (K := K) (r := r)) A
  omega

lemma low_min : ExactSize K r (meet (flat (K := K) (r := r)) a) := by
  intro A h
  have hu := flat_min (insert a A) (by
    intro x hp hx
    rw [z_insert] at hx
    exact h x ⟨hp,hx.1⟩ hx.2)
  have := card_insert_le (a (K := K) (r := r)) A
  omega

lemma high_eq (g : Pt K r) (hg : g ≠ 0) :
    (tests K (r+1) (meet high g)).card = (mid K r).card := by
  refine transitive high (by intros; trivial) (fun _ _ _ _ _ => Iff.rfl) _ g t ?_
    ⟨(0,1),trivial,by simp⟩
  by_contra! h
  exact hg (LinearMap.ext fun x => h x trivial)

lemma alt_eq (z : K) : (alt r z).card = (mid K r).card := by
  refine high_eq _ ?_
  intro h
  have := LinearMap.congr_fun h ((1,0),0)
  simp at this

lemma flat_le (g : Pt K r) :
    (tests K r (meet flat g)).card ≤ (low K r).card := by
  by_cases h : ∀ x, flat x → g x = 0
  · rw [meet_empty flat_min g h]
    exact Nat.zero_le _
  push Not at h
  refine le_of_eq (transitive flat ?_ ?_ r g a h ⟨((1,0),0),⟨trivial,rfl⟩,by simp⟩)
  · exact fun x y hx hy => ⟨trivial,by rw [map_add,hx.2,hy.2,add_zero]⟩
  intro v hv L hd x
  exact and_congr Iff.rfl (by rw [hd t hv.2 x])

lemma upper_count : (upper K r).card * (r+2) =
    ((univ : Finset (Pt K r)).erase 0).card * (mid K r).card := by
  unfold upper
  rw [← double_count high_min]
  rw [← add_sum_erase _ _ (mem_univ 0),meet_empty high_min 0 (by simp), zero_add]
  exact (sum_congr rfl (fun x hx => high_eq _ (mem_erase.mp hx).1)).trans
    (by simp)

lemma low_count : (mid K r).card * (r+1) ≤
    ((univ : Finset (Pt K r)).erase 0).card * (low K r).card := by
  unfold mid
  rw [← double_count flat_min]
  rw [← add_sum_erase _ _ (mem_univ 0),meet_empty flat_min 0 (by simp), zero_add]
  exact (sum_le_sum (fun x _ => flat_le x)).trans (by simp)

lemma exchange : (mid K r).card^2 * (r+1) ≤ (upper K r).card * (low K r).card * (r+2) := by
  calc
    _ = (mid K r).card * ((mid K r).card * (r+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low_count
    _ = ((univ : Finset (Pt K r)).erase 0).card * (mid K r).card * (low K r).card := by ring
    _ = _ := by rw [← upper_count]; ring

end Twin
