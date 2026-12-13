import Connected.Extract
import Cumulants.Local
/-! The full-graph reduction is sufficient for the unit checks on every subgraph. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Polynomial AlonTarsiOrders Cumulants
variable {A : Type} [Fintype A] [DecidableEq A]
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable {G H : Pile A} {W w : Pile A → ℤ[X]}

structure Input (p m : ℕ) (W w : Pile A → ℤ[X]) : Prop where
  empty : W ∅ = 1
  full : ∀ S, onSet W (types A) S = circuitPolyStar (p*#S+m)
  split : ∀ G ⊆ types A, ∀ t ∈ types A, t ∉ G →
    W (insert t G) = ∑ H ∈ G.powerset, w (insert t H) * W (G \ H)
  cost : ∀ H ⊆ types A, 2 ≤ #H → (p:ℤ[X])^(#(area H)-1) ∣ w H
  core : ∀ H ⊆ types A, 2 ≤ #H → ∅ ∈ H → (p:ℤ[X])^#(area H) ∣ w H

abbrev red (p : ℕ) : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom _)

lemma red_prime (p : ℕ) [Fact p.Prime] (f : ℤ[X]) : red p f = 0 ↔ (p:ℤ[X]) ∣ f := by
  change f.map (Int.castRingHom (ZMod p)) = 0 ↔ _
  rw [← C_eq_natCast,C_dvd_iff_dvd_coeff]
  constructor
  · intro e k
    have hk := congrArg (fun g : (ZMod p)[X] => g.coeff k) e
    rw [coeff_map,coeff_zero] at hk
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hk
  · intro h
    ext k
    rw [coeff_map,coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h k)

lemma Input.vanish (h : Input p m W w) (hH : H ⊆ types A) (hh : 2 ≤ #H) :
    red p (w H) = 0 := by
  rw [red_prime]
  by_cases he : (∅ : Finset A) ∈ H
  · have hx : 0 < #(area H) := by
      obtain ⟨u,hu,hn⟩ := exists_mem_notMem_of_card_lt_card
        (show #({∅} : Pile A) < #H by rw [card_singleton];omega)
      have hne : u ≠ ∅ := by simpa using hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
      exact card_pos.mpr ⟨_,subset_area hu hi⟩
    exact (dvd_pow_self _ (by omega : #(area H) ≠ 0)).trans (h.core _ hH hh he)
  · have hx : 2 ≤ #(area H) := by
      by_contra! hx
      have all (u) (hu : u ∈ H) : u = area H := by
        apply eq_of_subset_of_card_le (subset_area hu)
        have hne : u ≠ ∅ := fun e => he (e ▸ hu)
        have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
        omega
      have : #H ≤ 1 := card_le_one.mpr (fun _ hi _ hj => (all _ hi).trans (all _ hj).symm)
      omega
    exact (dvd_pow_self _ (by omega : #(area H)-1 ≠ 0)).trans (h.cost _ hH hh)

lemma Input.prod (h : Input p m W w) (hG : G ⊆ types A) :
    red p (W G) = ∏ t ∈ G, red p (w {t}) := by
  induction G using Finset.induction_on with
  | empty => rw [h.empty,_root_.map_one,prod_empty]
  | @insert t G ht ih =>
    have hs := (subset_insert ..).trans hG
    rw [h.split G hs _ (hG (mem_insert_self ..)) ht,_root_.map_sum,prod_insert ht]
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset G))]
    · rw [sdiff_empty,_root_.map_mul,ih hs]
      rfl
    · intro H hH hn
      have hh := mem_powerset.mp hH
      have hq : 2 ≤ #(insert t H) := by
        rw [card_insert_of_notMem (fun e => ht (hh e))]
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
        omega
      rw [_root_.map_mul,h.vanish (insert_subset_insert t hh |>.trans hG) hq,zero_mul]

lemma Input.unit (h : Input p m W w) (hG : G ⊆ types A) :
    IsUnit (loc p (W G)) := by
  have he := h.full univ
  have hu : present (types A) univ = types A := by ext; simp [present]
  unfold onSet at he
  rw [hu] at he
  have hx : red p (W (types A)) ≠ 0 := by rw [he];exact star_nonzero p _
  rw [h.prod Subset.rfl,prod_ne_zero_iff] at hx
  apply unit_map
  change red p (W G) ≠ 0
  rw [h.prod hG,prod_ne_zero_iff]
  exact fun t ht => hx _ (hG ht)

lemma Input.model (h : Input p m W w) :
    Model (p:Loc p) (types A) (loc p ∘ W) (loc p ∘ w) where
  unit _ hG := h.unit hG
  split G hG t ht hn := by
    simp only [Function.comp_apply,h.split G hG _ ht hn,_root_.map_sum,_root_.map_mul]
  cost H hH hh := by
    simpa only [Function.comp_apply,_root_.map_natCast,_root_.map_pow] using
      _root_.map_dvd (loc p) (h.cost H hH hh)
  core H hH hh he := by
    simpa only [Function.comp_apply,_root_.map_natCast,_root_.map_pow] using
      _root_.map_dvd (loc p) (h.core H hH hh he)

end Connected
