import Through

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

def act (L : V ≃ₗ[K] V) : Form K V ≃ Form K V where
  toFun g := g.comp L.toLinearMap
  invFun g := g.comp L.symm.toLinearMap
  left_inv g := LinearMap.ext fun x => by simp
  right_inv g := LinearMap.ext fun x => by simp

lemma z_act (L : V ≃ₗ[K] V) (A : Finset (Form K V)) (x : V) :
    Z (A.map (act L).toEmbedding) x ↔ Z A (L x) := by
  constructor
  · intro h g hg
    exact h _ (mem_map_of_mem (act L).toEmbedding hg)
  intro h z hz
  obtain ⟨g,hg,rfl⟩ := mem_map.mp hz
  exact h _ hg

lemma in_act {P Q : V → Prop} (L : V ≃ₗ[K] V) (hp : ∀ x, P (L x) ↔ Q x)
    (n : ℕ) (A : Finset (Form K V)) :
    A.map (act L).toEmbedding ∈ tests K n Q ↔ A ∈ tests K n P := by
  rw [mem_tests,mem_tests,card_map]
  apply and_congr_right
  intro _
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := L.surjective x
    intro h1 h2
    rw [h y ((hp y).mp h1) ((z_act L A y).mpr h2), map_zero]
  intro h x h1 h2
  exact L.map_eq_zero_iff.mp (h _ ((hp x).mpr h1) ((z_act L A x).mp h2))

lemma transfer {P Q : V → Prop} (L : V ≃ₗ[K] V) (hp : ∀ x, P (L x) ↔ Q x) (n : ℕ) :
    (tests K n P).card = (tests K n Q).card := by
  apply card_bij fun A _ => A.map (act L).toEmbedding
  · exact fun A h => (in_act L hp n A).mpr h
  · exact fun _ _ _ _ he => map_injective _ he
  intro B hb
  let A := B.map (act L).symm.toEmbedding
  have he : A.map (act L).toEmbedding = B := by ext x; simp [A]
  exact ⟨A,(in_act L hp n A).mp (by rw [he]; exact hb),he⟩

variable [FiniteDimensional K V]

lemma tilt (f g : Form K V) (v : V) (hf : f v ≠ 0) (hg : g v ≠ 0) :
    ∃ L : V ≃ₗ[K] V, (∀ x, f (L x) = g x) ∧
      ∀ h : Form K V, h v = 0 → ∀ x, h (L x) = h x := by
  let d := (f v)⁻¹ • (g - f)
  let l : V →ₗ[K] V := LinearMap.id + d.smulRight v
  have ht (x : V) : f (l x) = g x := by
    simp [l,d]
    field_simp
    ring
  have hi : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h := congrArg g hx
    have hgx : g x = 0 := by rw [← ht, hx, map_zero]
    simp [l,hgx,hg] at h
    simpa [l,h] using hx
  exact ⟨LinearEquiv.ofInjectiveEndo l hi,ht,fun h hh x => by change h (l x) = _; simp [l,hh]⟩

lemma transitive (P : V → Prop) (hP : ∀ x y, P x → P y → P (x+y))
    (hD : ∀ v, P v → ∀ L : V ≃ₗ[K] V,
      (∀ h : Form K V, h v = 0 → ∀ x, h (L x) = h x) → ∀ x, P (L x) ↔ P x)
    (n : ℕ) (f g : Form K V) (hf : ∃ v, P v ∧ f v ≠ 0)
    (hg : ∃ v, P v ∧ g v ≠ 0) :
    (tests K n (meet P f)).card = (tests K n (meet P g)).card := by
  have hv : ∃ v, P v ∧ f v ≠ 0 ∧ g v ≠ 0 := by
    obtain ⟨x,hx,hfx⟩ := hf
    obtain ⟨y,hy,hgy⟩ := hg
    by_cases a : g x = 0
    · by_cases b : f y = 0
      · exact ⟨x+y,hP x y hx hy,by simp [b,hfx],by simp [a,hgy]⟩
      exact ⟨y,hy,b,hgy⟩
    exact ⟨x,hx,hfx,a⟩
  obtain ⟨v,hv,hf',hg'⟩ := hv
  obtain ⟨L,hl,hd⟩ := tilt f g v hf' hg'
  exact transfer L (fun x => by simp [meet,hD v hv L hd,hl]) n
end Twin
