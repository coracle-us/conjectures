import Moves
/-!
All components of the active exchange graph have the same number of vertices and
the same number of cliques of either kind. Double counting proves compatibility.
-/
noncomputable section
open Finset
namespace Corr.Pair
variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α}
  {X Y Z i j : Finset α} {x y : α}

lemma Qexchange (h : X ∈ d.Q) (h' : Y ∈ d.Q) (hx : x ∈ X) (hx' : x ∉ Y) :
    ∃ y ∈ Y, y ∉ X ∧ move x y X ∈ d.Q := by
  obtain ⟨⟨xe,xf⟩,xb⟩ := memQ.mp h
  obtain ⟨⟨ye,yf⟩,yb⟩ := memQ.mp h'
  have hne : d.f ≠ x := by grind
  obtain ⟨y,hy,hy',he⟩ := xb.exchange yb (show x ∈ insert d.f X by grind) (by grind)
  rw [erase_insert_of_ne hne,insert_comm] at he
  exact ⟨y,by grind,by grind,memQ.mpr ⟨by unfold Clean move; grind,he⟩⟩

lemma chain {X : Finset α} {g : Finset α → ℕ}
    (hw : ∀ {A B}, d.Walk A B → g A = g B)
    (hb : ∀ {A x y}, d.Bridge x y A → g A ≤ g (move x y A))
    (hx : X ∈ d.Q) (hy : Y ∈ d.Q) : g X = g Y := by
  by_cases e : X = Y
  · exact congrArg g e
  have hn : ¬ X ⊆ Y := fun h => e (eq_of_subset_of_card_le h (qq hx hy).ge)
  obtain ⟨x,hx1,hx2⟩ := not_subset.mp hn
  obtain ⟨y,hy1,hy2,hz⟩ := Qexchange hx hy hx1 hx2
  have he : move x y X \ Y = (X \ Y).erase x := by
    ext u
    simp only [move,mem_insert,mem_sdiff,mem_erase]
    grind
  have hlt : (move x y X \ Y).card < (X \ Y).card := by
    rw [he]
    exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hx1,hx2⟩)
  apply Eq.trans _ (chain hw hb hz hy)
  by_cases w : d.Walk X (move x y X)
  · exact hw w
  have b : d.Bridge x y X := ⟨hx,hx1,hy2,hz,w⟩
  exact le_antisymm (hb b) (by simpa only [move_back hx1 hy2] using hb b.rev)
termination_by (X \ Y).card

open scoped Classical in
def comp (d : Pair α) (X : Finset α) := d.Q.filter (fun Z => d.Walk X Z)

lemma incomp : Z ∈ d.comp X ↔ Z ∈ d.Q ∧ d.Walk X Z := by
  classical
  exact mem_filter

lemma Walk.same (w : d.Walk X Y) (Z) : d.Walk X Z ↔ d.Walk Y Z :=
  ⟨fun u => w.symm.trans u, fun u => w.trans u⟩

lemma comp_size (hx : X ∈ d.Q) (hy : Y ∈ d.Q) :
    (d.comp X).card = (d.comp Y).card := by
  refine chain (g := fun Z => (d.comp Z).card) ?_ ?_ hx hy
  · intro A B w
    exact congrArg Finset.card (by ext Z; rw [incomp,incomp,w.same])
  intro A x y hb
  apply card_le_card_of_injOn (move x y)
  · intro Z hZ
    obtain ⟨h,w⟩ := (incomp.mp hZ).2.transport hb
    exact incomp.mpr ⟨h.arrive,w⟩
  intro B hB Z hZ he
  have b := ((incomp.mp hB).2.transport hb).1
  have c := ((incomp.mp hZ).2.transport hb).1
  simpa only [move_back b.leave b.enter, move_back c.leave c.enter] using congrArg (move y x) he

variable {U : Finset (Finset α)} {K : Finset α → Finset (Finset α)}

structure Layer (d : Pair α) (U : Finset (Finset α)) (K : Finset α → Finset (Finset α)) : Prop where
  ne : ∀ i ∈ U, (K i).Nonempty
  sub : ∀ i ∈ U, K i ⊆ d.Q
  connected : ∀ i ∈ U, ∀ A ∈ K i, ∀ B ∈ K i, d.Walk A B
  carry : ∀ i ∈ U, ∀ A ∈ K i, ∀ x y, d.Bridge x y A →
    x ∈ i ∧ y ∉ i ∧ move x y i ∈ U ∧ move x y A ∈ K (move x y i)

open scoped Classical in
def seen (d : Pair α) (U : Finset (Finset α)) (K : Finset α → Finset (Finset α))
    (X : Finset α) := U.filter fun i => ∃ Z ∈ K i, d.Walk X Z

lemma inseen : i ∈ d.seen U K X ↔ i ∈ U ∧ ∃ Z ∈ K i, d.Walk X Z := by
  classical
  exact mem_filter

lemma Layer.size (h : d.Layer U K) (hx : X ∈ d.Q) (hy : Y ∈ d.Q) :
    (d.seen U K X).card = (d.seen U K Y).card := by
  refine chain (g := fun Z => (d.seen U K Z).card) ?_ ?_ hx hy
  · intro A B w
    exact congrArg Finset.card (by
      ext i
      simp only [inseen,w.same])
  intro A x y hb
  have ha (i) (hi : i ∈ d.seen U K A) :
      x ∈ i ∧ y ∉ i ∧ move x y i ∈ d.seen U K (move x y A) := by
    obtain ⟨hu,Z,hz,w⟩ := inseen.mp hi
    obtain ⟨b,w'⟩ := w.transport hb
    obtain ⟨hi1,hi2,h1,h2⟩ := h.carry _ hu _ hz x y b
    exact ⟨hi1,hi2,inseen.mpr ⟨h1,_,h2,w'⟩⟩
  apply card_le_card_of_injOn (move x y)
  · exact fun i hi => (ha i hi).2.2
  intro i hi j hj he
  obtain ⟨hi1,hi2,_⟩ := ha i hi
  obtain ⟨hj1,hj2,_⟩ := ha j hj
  simpa only [move_back hi1 hi2, move_back hj1 hj2] using congrArg (move y x) he

lemma Walk.flat {k : Finset α → ℝ} (w : d.Walk X Y)
    (hl : Flat d.I d.C k) (hu : Flat d.S d.D k) : k X = k Y := by
  induction w with
  | refl _ => rfl
  | low hi hx hy => exact hl _ hi _ hx _ hy
  | high hj hx hy => exact hu _ hj _ hx _ hy
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma Layer.count (h : d.Layer U K) (hx : X ∈ d.Q) (k : Finset α → ℝ)
    (hk : ∀ i ∈ U, ∀ A ∈ K i, ∀ Y, d.Walk A Y → k Y = av (K i) k) :
    ((d.seen U K X).card:ℝ) * ∑ Y ∈ d.Q, k Y =
    (d.comp X).card * ∑ i ∈ U, av (K i) k := by
  classical
  let g (i Y : Finset α) : ℝ := if i ∈ d.seen U K Y then k Y else 0
  have row (Y) (hy : Y ∈ d.Q) :
      ((d.seen U K X).card:ℝ)*k Y = ∑ i ∈ U, g i Y := by
    have hs : d.seen U K Y ⊆ U := filter_subset _ _
    simp only [g,sum_ite_mem,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,h.size hx hy]
  have col (i) (hi : i ∈ U) :
      ∑ Y ∈ d.Q, g i Y = (d.comp X).card * av (K i) k := by
    obtain ⟨A,ha⟩ := h.ne i hi
    have hs : d.comp A ⊆ d.Q := filter_subset _ _
    have h1 (Y) (hy : Y ∈ d.Q) : g i Y = if Y ∈ d.comp A then av (K i) k else 0 := by
      have he : i ∈ d.seen U K Y ↔ Y ∈ d.comp A := by
        rw [inseen, incomp]
        refine ⟨?_, fun t => ⟨hi,A,ha,t.2.symm⟩⟩
        rintro ⟨_,Z,hz,w⟩
        exact ⟨hy,(h.connected i hi A ha Z hz).trans w.symm⟩
      unfold g
      simp only [he]
      split
      · next hh => exact hk i hi A ha Y (incomp.mp hh).2
      · rfl
    rw [sum_congr rfl h1, sum_ite_mem,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,
      comp_size hx (h.sub i hi ha)]
  rw [mul_sum, sum_congr rfl row, sum_comm, sum_congr rfl col, mul_sum]

end Corr.Pair
namespace Corr.Pair
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α}
  {X : Finset α} {U : Finset (Finset α)} {K : Finset α → Finset (Finset α)}

lemma Layer.average (h : d.Layer U K) (hx : X ∈ d.Q) (k : Finset α → ℝ)
    (hl : Flat d.I d.C k) (hu : Flat d.S d.D k) :
    (d.Q.card:ℝ) * (∑ i ∈ U, av (K i) k) = U.card * ∑ Y ∈ d.Q, k Y := by
  have ht (i) (hi : i ∈ U) (A) (ha : A ∈ K i) Y (w : d.Walk A Y) : k Y = av (K i) k := by
    have ho := (h.ne i hi).card_pos
    have he : (∑ Z ∈ K i, k Z) = (K i).card * k Y := by
      rw [sum_congr rfl (show ∀ Z ∈ K i, k Z = k Y from fun Z hz =>
        ((h.connected i hi Z hz A ha).trans w).flat hl hu),sum_const,nsmul_eq_mul]
    apply mul_left_cancel₀ (show ((K i).card:ℝ) ≠ 0 by exact_mod_cast ho.ne')
    rw [av_mul _ _ (h.ne i hi),he]
  have h1 := h.count hx k ht
  have hc (i) (hi : i ∈ U) : av (K i) (fun _ => 1) = 1 := by
    apply mul_left_cancel₀ (show ((K i).card:ℝ) ≠ 0 by exact_mod_cast (h.ne i hi).card_pos.ne')
    rw [av_mul _ _ (h.ne i hi), sum_const, nsmul_eq_mul]
  have h2 := h.count hx (fun _ => 1) (fun i hi _ _ _ _ => (hc i hi).symm)
  rw [sum_congr rfl hc, sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at h2
  have hne : (d.comp X).Nonempty := ⟨X,incomp.mpr ⟨hx,.refl _⟩⟩
  apply mul_left_cancel₀ (show ((d.comp X).card:ℝ) ≠ 0 by exact_mod_cast hne.card_pos.ne')
  linear_combination (∑ Y ∈ d.Q, k Y)*h2 - (d.Q.card:ℝ)*h1

lemma compatible (hi : d.I.Nonempty) (hs : d.S.Nonempty) (hq : d.Q.Nonempty) :
    Compatible d.I d.S d.C d.D := by
  have g : Layer d d.I d.C := by
    refine ⟨Cne hs,fun _ _ => filter_subset _ _,fun _ ha _ hx _ hy => .low ha hx hy,?_⟩
    intro i hu A ha x y b
    obtain ⟨h1,h2,h3,h4,_⟩ := b.lower hu ha
    exact ⟨h1,h2,h3,h4⟩
  have g' : Layer d d.S d.D := by
    refine ⟨Dne hi,fun _ _ => filter_subset _ _,fun _ ha _ hx _ hy => .high ha hx hy,?_⟩
    intro j hu A ha x y b
    obtain ⟨h1,h2,h3,h4,_⟩ := b.upper hu ha
    exact ⟨h1,h2,h3,h4⟩
  intro k hl hu
  apply mul_left_cancel₀ (show (d.Q.card:ℝ) ≠ 0 by exact_mod_cast hq.card_pos.ne')
  obtain ⟨X,hx⟩ := hq
  linear_combination (d.S.card:ℝ)*g.average hx k hl hu - (d.I.card:ℝ)*g'.average hx k hl hu

end Corr.Pair
