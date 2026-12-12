import Shift

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {r : ℕ}

abbrev Space (K : Type) (r : ℕ) := (U K r × U K r) × K
abbrev Ground (K : Type) [Field K] (r : ℕ) := (Pt K r ⊕ Pt K r) ⊕ Bool
def pack (A B : Deck K r) (T : Finset Bool) := (A.disjSum B).disjSum T
def e (K : Type) [Field K] (r : ℕ) : Ground K r := .inr true
def f (K : Type) [Field K] (r : ℕ) : Ground K r := .inr false

def left : Space K r →ₗ[K] W K r :=
  ((LinearMap.fst K _ _).comp (LinearMap.fst K _ _)).prod (LinearMap.snd K _ _)

def right : Space K r →ₗ[K] W K r :=
  ((LinearMap.snd K _ _).comp (LinearMap.fst K _ _)).prod (LinearMap.snd K _ _)

def cols : Ground K r → Form K (Space K r)
  | .inl (.inl p) => p.comp left
  | .inl (.inr p) => p.comp right
  | .inr true => a.comp left + a.comp right
  | .inr false => LinearMap.snd K _ _

def Works (A B : Deck K r) (T : Finset Bool) :=
  A.card + B.card + T.card = 2*r+3 ∧ ∀ (x y : U K r) (z : K), Z A (x,z) → Z B (y,z) →
    (true ∈ T → x.1 + y.1 = 0) → (false ∈ T → z = 0) → x=0 ∧ y=0 ∧ z=0

lemma works_flip {A B : Deck K r} {T : Finset Bool} (h : Works A B T) : Works B A T := by
  refine ⟨by rw [add_comm B.card]; exact h.1,?_⟩
  intro x y z hx hy he hf
  obtain ⟨h1,h2,h3⟩ := h.2 y x z hy hx (fun hh => by rw [add_comm]; exact he hh) hf
  exact ⟨h2,h1,h3⟩

lemma zero_iff (A B : Deck K r) (T : Finset Bool) (x y : U K r) (z : K) :
    (∀ j ∈ pack A B T, cols j ((x,y),z) = 0) ↔
    Z A (x,z) ∧ Z B (y,z) ∧ (true ∈ T → x.1+y.1=0) ∧ (false ∈ T → z=0) := by
  constructor
  · intro h
    exact ⟨fun p hp => h (.inl (.inl p)) (by simp [pack,hp]),
      fun p hp => h (.inl (.inr p)) (by simp [pack,hp]),
      fun hp => h (.inr true) (by simp [pack,hp]),fun hp => h (.inr false) (by simp [pack,hp])⟩
  rintro ⟨ha,hb,he,hf⟩ ((p|p)|(_|_)) hj
  · exact ha p (by simpa [pack] using hj)
  · exact hb p (by simpa [pack] using hj)
  · exact hf (by simpa [pack] using hj)
  exact he (by simpa [pack] using hj)

lemma model (A B : Deck K r) (T : Finset Bool) :
    Function.Bijective (Corr.eval (cols (K := K) (r := r)) (pack A B T : Set (Ground K r))) ↔ Works A B T := by
  have hr : finrank K (Space K r) = 2*r+3 := by
    simp [Space,U,finrank_prod]
    omega
  rw [Corr.eval_iff,Set.ncard_coe_finset,hr]
  have hs : (pack A B T).card = A.card+B.card+T.card := by simp [pack]
  rw [hs]
  apply and_congr_right
  intro _
  constructor
  · intro h x y z hx hy he hf
    have hh := h ((x,y),z) ((zero_iff A B T x y z).mpr ⟨hx,hy,he,hf⟩)
    exact ⟨congrArg (fun w : Space K r => w.1.1) hh,
      congrArg (fun w : Space K r => w.1.2) hh,congrArg Prod.snd hh⟩
  rintro h ⟨⟨x,y⟩,z⟩ hz
  obtain ⟨hx,hy,he,hf⟩ := (zero_iff A B T x y z).mp hz
  obtain ⟨rfl,rfl,rfl⟩ := h x y z hx hy he hf
  rfl

lemma z_zero (A : Deck K r) : Z A (0,0) := fun l _ => map_zero l

lemma bound {A B : Deck K r} {T : Finset Bool} (h : Works A B T) :
    r ≤ A.card ∧ (A.card=r → A ∈ low K r) := by
  have hp : ∀ x, meet flat a x → Z A x → x=0 := by
    rintro ⟨x,z⟩ hx hz
    have he : z = 0 := hx.1.2
    subst z
    exact Prod.ext (h.2 x 0 0 hz (z_zero _) (fun _ => by rw [Prod.fst_zero,add_zero]; exact hx.2)
      (fun _ => rfl)).1 rfl
  exact ⟨low_min A hp,fun he => mem_tests.mpr ⟨he,hp⟩⟩

lemma bigger {A B : Deck K r} {T : Finset Bool} (h : Works A B T) (he : true ∉ T) :
    r+1 ≤ A.card ∧ (A.card=r+1 → A ∈ mid K r) := by
  have hp : ∀ x, flat x → Z A x → x=0 := by
    rintro ⟨x,z⟩ hx hz
    have ht : z=0 := hx.2
    subst z
    exact Prod.ext (h.2 x 0 0 hz (z_zero _) (fun h' => (he h').elim) (fun _ => rfl)).1 rfl
  exact ⟨flat_min A hp,fun hc => mem_tests.mpr ⟨hc,hp⟩⟩

end Twin
