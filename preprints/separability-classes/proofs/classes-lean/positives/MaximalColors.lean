import ColorWords

/-!
# Maximal partitions and disjoint color orbits

A palette fits an ideal when every maximal partition admits an
injective coloring of its blocks. At a tight fit some maximal partition
uses every color. The cyclic translates give disjoint lists of words.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Finset

variable {α : Type} {q : ℕ}

abbrev Peak (H : Ideal α) := {P : Setoid α // P ∈ maxima H}

def width (H : Ideal α) := (maxima H).ncard

def Fits (H : Ideal α) (q : ℕ) := ∀ σ : Peak H, blocks σ.val ≤ q

def Tight (H : Ideal α) (q : ℕ) := Fits H q ∧ ∃ σ : Peak H, blocks σ.val = q

variable [Fintype α] {H : Ideal α}

scoped instance peakFintype (H : Ideal α) : Fintype (Peak H) := Fintype.ofFinite _

theorem peak_card (H : Ideal α) : Fintype.card (Peak H) = width H := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_coe_set_eq _

theorem peak_above {P : Setoid α} (h : P ∈ H.val) : ∃ σ : Peak H, P ≤ σ.val := by
  obtain ⟨Q, hle, hq⟩ := Finite.exists_le_maximal (p := (· ∈ H.val)) h
  exact ⟨⟨Q, hq⟩, hle⟩

theorem peak_exists (H : Ideal α) : Nonempty (Peak H) := by
  obtain ⟨P, hp⟩ := H.property
  obtain ⟨σ, _⟩ := peak_above hp
  exact ⟨σ⟩

theorem width_pos (H : Ideal α) : 0 < width H := by
  rw [← peak_card]
  exact Fintype.card_pos_iff.mpr (peak_exists H)

theorem peak_two (h : Proper H) (σ : Peak H) : 2 ≤ blocks σ.val := by
  classical
  have ht : σ.val ≠ ⊤ := fun he => h (he ▸ σ.property.1)
  rw [ne_eq, Setoid.eq_top_iff] at ht
  push Not at ht
  obtain ⟨i, j, hij⟩ := ht
  rw [blocks, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨Quotient.mk σ.val i, Quotient.mk σ.val j, fun he => hij (Quotient.eq.mp he)⟩

theorem Fits.two (f : Fits H q) (h : Proper H) : 2 ≤ q := by
  obtain ⟨σ⟩ := peak_exists H
  exact (peak_two h σ).trans (f σ)

theorem tight_exists (H : Ideal α) : ∃ q, Tight H q := by
  have hn : (univ : Finset (Peak H)).Nonempty := univ_nonempty_iff.mpr (peak_exists H)
  obtain ⟨σ, _, hs⟩ := exists_max_image univ (fun σ : Peak H => blocks σ.val) hn
  exact ⟨_, fun τ => hs τ (mem_univ _), σ, rfl⟩

theorem coloring_exists (f : Fits H q) (σ : Peak H) :
    ∃ w : Color α q, Setoid.ker w = σ.val := by
  classical
  have hc := f σ
  rw [blocks, Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Quotient σ.val) ≤ Fintype.card (Fin q) by simpa using hc)
  exact ⟨_, ((coloringFiber σ.val q) e).property⟩

def base (f : Fits H q) (σ : Peak H) : Color α q := Classical.choose (coloring_exists f σ)

theorem base_ker (f : Fits H q) (σ : Peak H) : Setoid.ker (base f σ) = σ.val :=
  Classical.choose_spec (coloring_exists f σ)


def orbit (f : Fits H q) (σ : Peak H) (a : Fin q) : Color α q :=
  fun i => base f σ i + a

theorem orbit_ker (f : Fits H q) (σ : Peak H) (a : Fin q) :
    Setoid.ker (orbit f σ a) = σ.val := by
  refine Eq.trans ?_ (base_ker f σ)
  exact Setoid.ext fun i j => add_left_inj _

theorem orbit_injective [Nonempty α] (f : Fits H q) :
    Function.Injective (fun p : Peak H × Fin q => orbit f p.1 p.2) := by
  obtain ⟨i⟩ := ‹Nonempty α›
  rintro ⟨σ, a⟩ ⟨τ, b⟩ he
  change orbit f σ a = orbit f τ b at he
  have hστ : σ = τ := Subtype.ext (by rw [← orbit_ker f σ a, he, orbit_ker])
  subst τ
  have hab : a = b := add_left_cancel (congrFun he i)
  rw [hab]

theorem orbit_forbidden (f : Fits H q) (σ : Peak H) (a : Fin q) :
    Setoid.ker (orbit f σ a) ∈ H.val := by
  rw [orbit_ker]
  exact σ.property.1

theorem orbit_nonmono (h : Proper H) (f : Fits H q) (σ : Peak H) (a : Fin q) :
    ¬monoColor (orbit f σ a) :=
  fun hw => h.mono_outside hw (orbit_forbidden f σ a)

end
end PartitionClasses.Labels
