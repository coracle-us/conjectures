import Constants

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

abbrev Form (K V : Type) [Field K] [AddCommGroup V] [Module K V] := V →ₗ[K] K

instance fieldDual (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V] :
    Fintype (Form K V) :=
  Fintype.ofInjective (fun g => ⇑g) (fun _ _ h => LinearMap.ext fun x => congrFun h x)

def Z (A : Finset (Form K V)) (x : V) := ∀ l ∈ A, l x = 0

def tests (K : Type) [Field K] [Fintype K] [Module K V] (n : ℕ) (P : V → Prop) :
    Finset (Finset (Form K V)) :=
  univ.filter fun A => A.card = n ∧ ∀ x, P x → Z A x → x = 0

lemma mem_tests {A : Finset (Form K V)} {n : ℕ} {P : V → Prop} :
    A ∈ tests K n P ↔ A.card = n ∧ ∀ x, P x → Z A x → x = 0 := by simp [tests]

lemma z_insert (g : Form K V) (A : Finset (Form K V)) (x : V) :
    Z (insert g A) x ↔ g x = 0 ∧ Z A x := by simp [Z]

lemma rank_ineq (A : Finset (Form K V)) (h : ∀ x, Z A x → x=0) :
    finrank K V ≤ A.card := by
  have hi : Function.Injective (Corr.eval (fun f : Form K V => f) (A : Set (Form K V))) :=
    Corr.eval_inj.mpr h
  simpa using LinearMap.finrank_le_finrank_of_injective hi

def meet (P : V → Prop) (g : Form K V) (x : V) := P x ∧ g x = 0

def ExactSize (K : Type) [Field K] [Module K V] (n : ℕ) (P : V → Prop) :=
  ∀ A : Finset (Form K V), (∀ x, P x → Z A x → x = 0) → n ≤ A.card

lemma slice_count {n : ℕ} {P : V → Prop} (hr : ExactSize K (n+1) P) (g : Form K V) :
    (tests K n (meet P g)).card = ((tests K (n+1) P).filter fun A => g ∈ A).card := by
  have hn (A : Finset (Form K V)) (ha : A ∈ tests K n (meet P g)) : g ∉ A := by
    intro h
    have ht := hr A (fun x hp hx => (mem_tests.mp ha).2 _ ⟨hp,hx _ h⟩ hx)
    have := (mem_tests.mp ha).1
    omega
  apply card_bij fun A _ => insert g A
  · intro A ha
    obtain ⟨hh,hp⟩ := mem_tests.mp ha
    refine mem_filter.mpr ⟨mem_tests.mpr ⟨by rw [card_insert_of_notMem (hn _ ha),hh],?_⟩,
      mem_insert_self _ _⟩
    intro x hx hz
    rw [z_insert] at hz
    exact hp x ⟨hx,hz.1⟩ hz.2
  · intro A ha B hb he
    simpa [hn _ ha,hn _ hb] using congrArg (fun s => s.erase g) he
  intro B hb
  obtain ⟨h,hg⟩ := mem_filter.mp hb
  refine ⟨B.erase g, mem_tests.mpr ⟨?_,?_⟩,insert_erase hg⟩
  · rw [card_erase_of_mem hg,(mem_tests.mp h).1]
    omega
  intro x hx hz
  apply (mem_tests.mp h).2 x hx.1
  rw [← insert_erase hg,z_insert]
  exact ⟨hx.2,hz⟩

lemma double_count {n : ℕ} {P : V → Prop} (hr : ExactSize K (n+1) P) :
    ∑ g : Form K V, (tests K n (meet P g)).card =
      (tests K (n+1) P).card * (n+1) := by
  simp_rw [slice_count hr,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _A ∈ tests K (n+1) P, (n+1) := by
      apply sum_congr rfl
      intro A ha
      simpa [← card_filter] using (mem_tests.mp ha).1
    _ = _ := by simp

lemma meet_empty {n : ℕ} {P : V → Prop} (hr : ExactSize K (n+1) P)
    (g : Form K V) (h : ∀ x, P x → g x = 0) : (tests K n (meet P g)).card = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_of_forall_notMem ?_
  intro A ha
  obtain ⟨hn,hx⟩ := mem_tests.mp ha
  have := hr A fun x hp hz => hx _ ⟨hp,h _ hp⟩ hz
  omega
end Twin
