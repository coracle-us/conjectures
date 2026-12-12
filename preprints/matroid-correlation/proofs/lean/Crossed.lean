import Extremes

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {r : ℕ}

lemma imbalance {A B : Deck K r} (h : Works A B {true}) (ha : A.card=r) (hb : B.card=r+2) :
    A ∈ low K r ∧ B ∈ upper K r := by
  have hl := (bound h).2 ha
  refine ⟨hl,(upper_iff _).mpr ⟨hb,?_⟩⟩
  rintro ⟨y,z⟩ hy
  have ht : ∃ v : W K r, Z A v ∧ v.2=z ∧ v.1.1= -y.1 := by
    let l : W K r →ₗ[K] (A → K) × K × K :=
      (LinearMap.pi (fun i : A => (i.val : Pt K r))).prod (t.prod a)
    have hm : finrank K (W K r) = finrank K ((A → K) × K × K) := by
      simp [W,U,finrank_prod,ha]; omega
    have hi : Function.Injective l := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hx1 := congrArg Prod.fst hx
      have hx2 := congrArg Prod.snd hx
      exact (mem_tests.mp hl).2 x
        ⟨⟨trivial,congrArg Prod.fst hx2⟩,congrArg Prod.snd hx2⟩
        (fun p hp => congrFun hx1 ⟨p,hp⟩)
    obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hm).mp hi (0,z,-y.1)
    have hv1 := congrArg Prod.fst hv
    have hv2 := congrArg Prod.snd hv
    exact ⟨v,fun p hp => congrFun hv1 ⟨p,hp⟩,congrArg Prod.fst hv2,congrArg Prod.snd hv2⟩
  obtain ⟨⟨x,w⟩,hx,hw,he⟩ := ht
  change w=z at hw
  subst w
  change x.1= -y.1 at he
  obtain ⟨_,h₁,h₂⟩ := h.2 x y z hx hy (by simp [he]) (by simp)
  exact Prod.ext h₁ h₂

lemma side {A B : Deck K r} (ha : A ∈ low K r) (hb : B ∈ upper K r) : Works A B {true} := by
  obtain ⟨ca,hx⟩ := (low_iff _).mp ha
  obtain ⟨cb,hy⟩ := (upper_iff _).mp hb
  refine ⟨by simp [ca,cb]; omega,?_⟩
  intro x y z hz hw he _
  have hh := hy _ hw
  have ht : z=0 := congrArg Prod.snd hh
  have hu : y=0 := congrArg Prod.fst hh
  subst z y
  exact ⟨hx _ hz (by simpa using he (by simp)),rfl,rfl⟩

lemma alt_card {A B : Deck K r} (ha : A ∈ mid K r) :
    Works A B {true} ↔ B ∈ alt r (slope A) := by
  obtain ⟨ca,hx⟩ := (mid_iff _).mp ha
  rw [alt_iff]
  constructor
  · intro h
    have hc := h.1
    simp at hc
    refine ⟨by omega,?_⟩
    rintro ⟨y,z⟩ hy hh
    obtain ⟨x,hz,he⟩ := wide_mid ha z
    change y.1 + slope A * z = 0 at hh
    obtain ⟨_,h₁,h₂⟩ := h.2 x y z hz hy (fun _ => by rw [he,add_comm]; exact hh) (by simp)
    exact Prod.ext h₁ h₂
  rintro ⟨cb,hy⟩
  refine ⟨by simp [ca,cb]; omega,?_⟩
  intro x y z hz hw he _
  have hn : x.1 = slope A * z := slope_spec ha _ hz
  have hh := hy _ hw (by change y.1 + slope A * z=0; rw [← hn,add_comm]; exact he (by simp))
  have ht : z=0 := congrArg Prod.snd hh
  subst z
  exact ⟨hx _ hz,congrArg Prod.fst hh,rfl⟩

lemma shift_aux {A : Deck K r} (hn : A ∉ mid K r) (u : K) (hu : A ∈ alt r u) (v : K) :
    A ∈ alt r v := by
  obtain ⟨hc,hf⟩ := (alt_iff _ _).mp hu
  rw [mid_iff,not_and] at hn
  have hp := hn hc
  push Not at hp
  obtain ⟨x,hx,hne⟩ := hp
  have h₀ : x.1 ≠ 0 := fun h => hne (congrArg Prod.fst (hf _ hx (by simp [h])))
  refine (alt_iff _ _).mpr ⟨hc,?_⟩
  intro y hy he
  let c := (y.1.1+u*y.2)/x.1
  have hh := hf _ (z_sub A _ _ c hy hx) (by
    simp [c]
    field_simp
    ring)
  have ht : y.2=0 := by simpa using congrArg Prod.snd hh
  exact hf _ hy (by simpa [ht] using he)

lemma cross (A B : Deck K r) : Works A B {true} ↔
    (A ∈ low K r ∧ B ∈ upper K r) ∨ (B ∈ low K r ∧ A ∈ upper K r) ∨
    (A ∈ mid K r ∧ B ∈ alt r (slope A)) ∨ (A ∈ extra K r ∧ B ∈ mid K r) := by
  constructor
  · intro h
    have hc := h.1
    simp at hc
    have := (bound h).1
    have := (bound (works_flip h)).1
    by_cases hA : A.card=r
    · exact .inl (imbalance h hA (by omega))
    by_cases hB : B.card=r
    · exact .inr (.inl (imbalance (works_flip h) hB (by omega)))
    right; right
    by_cases ha : A ∈ mid K r
    · exact .inl ⟨ha,(alt_card ha).mp h⟩
    have hb : B ∈ mid K r := by
      have ca : A.card=r+1 := by omega
      rw [mid_iff,not_and] at ha
      have hg := ha ca
      push Not at hg
      obtain ⟨x,hx,hn⟩ := hg
      have h₀ : x.1 ≠ 0 := fun h₁ =>
        hn (h.2 x 0 0 hx (z_zero _) (by simp [h₁]) (by simp)).1
      refine (mid_iff _).mpr ⟨by omega,?_⟩
      intro y hy
      let c := -y.1/x.1
      have hz : Z A (c • x,0) := by
        rw [show ((c • x),(0:K)) = c • (x,0) by simp]
        exact fun l hl => by rw [map_smul,hx _ hl,smul_zero]
      exact (h.2 _ _ 0 hz hy (fun _ => by simp [c,h₀]) (by simp)).2.1
    exact .inr ⟨mem_sdiff.mpr ⟨shift_aux ha _ ((alt_card hb).mp (works_flip h)) 0,ha⟩,hb⟩
  rintro (⟨ha,hb⟩|⟨hb,ha⟩|⟨ha,hb⟩|⟨ha,hb⟩)
  · exact side ha hb
  · exact works_flip (side hb ha)
  · exact (alt_card ha).mpr hb
  obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
  exact works_flip ((alt_card hb).mpr (shift_aux h2 _ h1 _))

end Twin
