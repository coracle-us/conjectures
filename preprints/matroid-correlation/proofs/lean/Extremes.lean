import PairSpace

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {r : ℕ}

lemma wide_low {A : Deck K r} (h : A ∈ low K r) (z : K) : ∃ x : U K r, Z A (x,0) ∧ x.1=z := by
  have hu : ∃ v, flat v ∧ Z A v ∧ v ≠ 0 := by
    by_contra! hn
    have := flat_min A hn
    have hc := ((low_iff _).mp h).1
    omega
  obtain ⟨⟨x,t'⟩,hx,hz,hn⟩ := hu
  have ht : t' = 0 := hx.2
  subst t'
  have hx0 : x.1 ≠ 0 := fun he => hn (Prod.ext (((low_iff _).mp h).2 x hz he) rfl)
  refine ⟨(z/x.1) • x,?_,by simp [hx0]⟩
  intro l hl
  have := congrArg (fun w => z/x.1 * w) (hz l hl)
  rw [show ((z/x.1) • x, (0:K)) = (z/x.1) • (x,(0:K)) by simp,map_smul]
  change (z/x.1) * l (x,0) = 0
  simpa using this

lemma wide_mid {A : Deck K r} (h : A ∈ mid K r) (z : K) :
    ∃ x : U K r, Z A (x,z) ∧ x.1=slope A * z := by
  obtain ⟨v,hv,h1,_⟩ := line h
  have hz : Z A (z • v) := fun l hl => by simp [hv l hl]
  have hh : (z • v).2 = z := by simp [h1]
  have hs := slope_spec h _ hz
  rw [hh] at hs
  exact ⟨(z • v).1, by
    have hp : ((z • v).1,z) = z • v := Prod.ext rfl hh.symm
    rw [hp]
    exact hz, hs⟩

lemma with_both (A B : Deck K r) : Works A B {true,false} ↔
    (A ∈ low K r ∧ B ∈ mid K r) ∨ (B ∈ low K r ∧ A ∈ mid K r) := by
  have hk {A B : Deck K r} (h : Works A B {true,false}) (ha : A.card=r) (hb : B.card=r+1) :
      A ∈ low K r ∧ B ∈ mid K r := by
    have hl := (bound h).2 ha
    refine ⟨hl,(mid_iff _).mpr ⟨hb,?_⟩⟩
    intro y hy
    obtain ⟨x,hx,he⟩ := wide_low hl (-y.1)
    exact (h.2 x y 0 hx hy (by simp [he]) (by simp)).2.1
  have hw {A B : Deck K r} (ha : A ∈ low K r) (hb : B ∈ mid K r) : Works A B {true,false} := by
    obtain ⟨ca,hx⟩ := (low_iff _).mp ha
    obtain ⟨cb,hy⟩ := (mid_iff _).mp hb
    refine ⟨by simp [ca,cb]; omega,?_⟩
    intro x y z hz hw he hf
    obtain rfl := hf (by simp)
    obtain rfl := hy _ hw
    exact ⟨hx _ hz (by simpa using he (by simp)),rfl,rfl⟩
  constructor
  · intro h
    have hc := h.1
    simp at hc
    have := (bound h).1
    have := (bound (works_flip h)).1
    by_cases h₁ : A.card=r
    · exact .inl (hk h h₁ (by omega))
    exact .inr (hk (works_flip h) (by omega) (by omega))
  rintro (⟨ha,hb⟩|⟨hb,ha⟩)
  · exact hw ha hb
  exact works_flip (hw hb ha)

lemma with_f (A B : Deck K r) : Works A B {false} ↔ A ∈ mid K r ∧ B ∈ mid K r := by
  constructor
  · intro h
    have hc := h.1
    simp at hc
    obtain ⟨ha,ha'⟩ := bigger h (by simp)
    obtain ⟨hb,hb'⟩ := bigger (works_flip h) (by simp)
    exact ⟨ha' (by omega),hb' (by omega)⟩
  rintro ⟨ha,hb⟩
  obtain ⟨ca,hx⟩ := (mid_iff _).mp ha
  obtain ⟨cb,hy⟩ := (mid_iff _).mp hb
  refine ⟨by simp [ca,cb]; omega,?_⟩
  intro x y z hz hw _ hf
  obtain rfl := hf (by simp)
  exact ⟨hx _ hz,hy _ hw,rfl⟩

lemma with_neither (A B : Deck K r) : Works A B ∅ ↔
    (A ∈ mid K r ∧ B ∈ upper K r) ∨ (B ∈ mid K r ∧ A ∈ upper K r) := by
  have hk {A B : Deck K r} (h : Works A B ∅) (ha : A.card=r+1) (hb : B.card=r+2) :
      A ∈ mid K r ∧ B ∈ upper K r := by
    have hl := (bigger h (by simp)).2 ha
    refine ⟨hl,(upper_iff _).mpr ⟨hb,?_⟩⟩
    rintro ⟨y,z⟩ hy
    obtain ⟨x,hx,_⟩ := wide_mid hl z
    obtain ⟨_,h₁,h₂⟩ := h.2 x y z hx hy (by simp) (by simp)
    exact Prod.ext h₁ h₂
  have hw {A B : Deck K r} (ha : A ∈ mid K r) (hb : B ∈ upper K r) : Works A B ∅ := by
    obtain ⟨ca,hx⟩ := (mid_iff _).mp ha
    obtain ⟨cb,hy⟩ := (upper_iff _).mp hb
    refine ⟨by simp [ca,cb]; omega,?_⟩
    intro x y z hz hw _ _
    have hh := hy _ hw
    have ht : z=0 := congrArg Prod.snd hh
    subst z
    exact ⟨hx _ hz,congrArg Prod.fst hh,rfl⟩
  constructor
  · intro h
    have hc := h.1
    simp at hc
    have := (bigger h (by simp)).1
    have := (bigger (works_flip h) (by simp)).1
    by_cases ha : A.card=r+1
    · exact .inl (hk h ha (by omega))
    exact .inr (hk (works_flip h) (by omega) (by omega))
  rintro (⟨ha,hb⟩|⟨hb,ha⟩)
  · exact hw ha hb
  exact works_flip (hw hb ha)

end Twin
