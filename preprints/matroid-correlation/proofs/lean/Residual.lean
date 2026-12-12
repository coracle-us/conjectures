import Sheet

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {r : ℕ}

lemma mid_pos (K : Type) [Field K] [Fintype K] (r : ℕ) : 0 < (mid K r).card := by
  let b := finBasis K (U K r)
  let j (i : Fin (finrank K (U K r))) : Pt K r := (b.coord i).comp (LinearMap.fst K _ K)
  let A := univ.image j
  have hp : ∀ x, flat x → Z A x → x = 0 := by
    intro x hx hz
    have hh : b.repr x.1 = 0 := by
      ext i
      exact hz _ (mem_image_of_mem j (mem_univ i))
    exact Prod.ext (b.repr.map_eq_zero_iff.mp hh) hx.2
  have hu : A.card ≤ r+1 := by
    apply card_image_le.trans
    simp [U,finrank_prod, Nat.add_comm]
  exact card_pos.mpr ⟨A,mem_tests.mpr ⟨le_antisymm hu (flat_min A hp),hp⟩⟩

lemma mid_iff (A : Deck K r) :
    A ∈ mid K r ↔ A.card = r+1 ∧ ∀ x, Z A (x,0) → x=0 := by
  rw [mid,mem_tests]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    exact congrArg Prod.fst (h _ ⟨trivial,rfl⟩ hx)
  rintro h ⟨x,z⟩ hz hx
  have h0 : z = 0 := hz.2
  subst z
  exact Prod.ext (h _ hx) rfl

lemma upper_iff (A : Deck K r) :
    A ∈ upper K r ↔ A.card = r+2 ∧ ∀ x, Z A x → x=0 := by
  simp [upper,mem_tests,high]

lemma low_iff (A : Deck K r) :
    A ∈ low K r ↔ A.card = r ∧ ∀ x : U K r, Z A (x,0) → x.1=0 → x=0 := by
  rw [low,mem_tests]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx ht
    exact congrArg Prod.fst (h (x,0) ⟨⟨trivial,rfl⟩,ht⟩ hx)
  rintro h ⟨x,z⟩ hz hx
  have h0 : z = 0 := hz.1.2
  subst z
  exact Prod.ext (h _ hx hz.2) rfl

lemma alt_iff (A : Deck K r) (z : K) :
    A ∈ alt r z ↔ A.card = r+1 ∧ ∀ x : W K r, Z A x → x.1.1 + z*x.2=0 → x=0 := by
  simp only [alt,mem_tests,meet,high,true_and,slash]
  exact and_congr Iff.rfl (by grind)

lemma z_sub (A : Deck K r) (x y : W K r) (z : K) (hx : Z A x) (hy : Z A y) :
    Z A (x-z • y) := fun l hl => by simp [hx _ hl,hy _ hl]

lemma under (A : Deck K r) (h : A.card ≤ r+1) :
    ∃ x, Z A x ∧ x ≠ 0 := by
  by_contra! hg
  have := high_min A fun x _ => hg x
  omega

lemma line {A : Deck K r} (h : A ∈ mid K r) :
    ∃ v : W K r, Z A v ∧ v.2 = 1 ∧ ∀ x, Z A x → x = x.2 • v := by
  obtain ⟨hc,h0⟩ := mem_tests.mp h
  obtain ⟨x,hx,hn⟩ := under A hc.le
  have ht : x.2 ≠ 0 := fun he => hn (h0 _ ⟨trivial,he⟩ hx)
  let v := x.2⁻¹ • x
  have hv : v.2=1 := by simp [v,ht]
  have hz : Z A v := fun l hl => by simp [v,hx _ hl]
  refine ⟨v,hz,hv,fun y hy => sub_eq_zero.mp (h0 _ ⟨trivial,?_⟩ (z_sub A _ _ _ hy hz))⟩
  simp [hv]

def slope (A : Deck K r) := if h : A ∈ mid K r then (line h).choose.1.1 else 0

lemma slope_spec {A : Deck K r} (h : A ∈ mid K r) (x : W K r) (hx : Z A x) :
    x.1.1 = slope A * x.2 := by
  have he := (line h).choose_spec.2.2 x hx
  have ht : x.1.1 = x.2 * (line h).choose.1.1 := congrArg (fun v : W K r => v.1.1) he
  rw [slope,dif_pos h,mul_comm]
  exact ht

end Twin
