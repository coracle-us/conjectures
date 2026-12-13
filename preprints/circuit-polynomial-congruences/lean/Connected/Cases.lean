import Connected.Motion
/-! Separate regular orbits from the maximal stabilizer. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Equiv Polynomial AlonTarsiOrders
open Rotation (Arc Space move)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable {A : Type} [DecidableEq A] {G H : Pile A}

def large (π : Route p m G) := #(fixes (spin m) π) = p^2

def pairs (G : Pile A) : Prop := ∀ t ∈ G, #t = 2

lemma large_stable (π e : Route p m G)
    (he : ∀ d : Turns p G, Commute e (spin m d)) :
    large (e.permCongr π) ↔ large π := by
  suffices fixes (spin m) (e.permCongr π) = fixes (spin m) π by
    unfold large; rw [this]
  ext d
  rw [mem_fixes,mem_fixes,← conj_iff,← conj_iff]
  have eq : (spin m d).permCongr (e.permCongr π) = e.permCongr ((spin m d).permCongr π) := by
    change ((spin m d)*e).permCongr π = (e*spin m d).permCongr π
    rw [(he d).eq]
  rw [eq,e.permCongr.injective.eq_iff]

lemma large_spin (π : Route p m G) (d : Turns p G) :
    large ((spin m d).permCongr π) ↔ large π := by
  apply large_stable
  intro z
  unfold Commute SemiconjBy
  rw [← spin_add,← spin_add,add_comm]

lemma large_size {π : Route p m G} (h : joined π) (hl : large π)
    {t : Finset A} (ht : t ∈ G) : 2 ≤ #t := by
  have he := (show #(fixes (spin m) π) = p^2 from hl)
  exact (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp
    (he ▸ control π h ht)

variable [Fintype A]

open Classical in
def base (p m : ℕ) [Fact p.Prime] (G : Pile A) := univ.filter
  (fun π : Route p m G => Whole (colour p m A) G π ∧ Valid (colour p m A) (ends p m A) G π)

open Classical in
def high (p m : ℕ) [Fact p.Prime] (G : Pile A) := (base p m G).filter large

lemma mem_base {π : Route p m G} : π ∈ base p m G ↔ joined π ∧ legal π := by
  classical
  simp [base,joined,legal]

lemma mem_high {π : Route p m G} : π ∈ high p m G ↔ (joined π ∧ legal π) ∧ large π := by
  classical
  simp only [high,mem_filter,mem_base]

omit [Fintype A] in
lemma turn_card (p : ℕ) [Fact p.Prime] (G : Pile A) : Fintype.card (Turns p G) = p^#(area G) := by
  simp [Turns,ZMod.card]

lemma core_cost (p m : ℕ) [Fact p.Prime] (h₀ : ∅ ∈ G) :
    (p:ℤ[X])^#(area G) ∣ part p m G := by
  classical
  rw [part,atom_eq]
  refine orbit_cost (B:=Turns p G) (E:=Wire p m G) (spin m) (spin_zero (m:=m) (p:=p) (G:=G)) (spin_add (m:=m)) (turn_card p G) (base p m G) ?_ ?_
  · intro π hπ z
    obtain ⟨hj,hl⟩ := mem_base.mp hπ
    exact mem_base.mpr ⟨spin_join π z hj,spin_legal π z hl⟩
  · intro π hπ d _ hd
    have hc := control π (mem_base.mp hπ).1 h₀
    rw [hd,card_empty] at hc
    have hq := (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp hc
    omega

lemma reduce_cost (p m : ℕ) [Fact p.Prime] (hg : G ⊆ types A) (hn : 2 ≤ #G)
    (big : pairs G → (p:ℤ[X])^(#(area G)-1) ∣ ∑ π ∈ high p m G, (X:ℤ[X])^numCycles π) :
    (p:ℤ[X])^(#(area G)-1) ∣ part p m G := by
  classical
  rw [part,atom_eq]
  change _ ∣ ∑ π ∈ base p m G, (X:ℤ[X])^numCycles π
  rw [← sum_filter_add_sum_filter_not (base p m G) large]
  apply dvd_add
  · by_cases hne : (high p m G).Nonempty
    · obtain ⟨π,hπ⟩ := hne
      obtain ⟨⟨hj,_⟩,hl⟩ := mem_high.mp hπ
      exact big (fun t ht => le_antisymm (mem_types.mp (hg ht)) (large_size hj hl ht))
    · change _ ∣ ∑ π ∈ high p m G, (X:ℤ[X])^numCycles π
      rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
      exact dvd_zero _
  · refine orbit_cost (B:=Turns p G) (E:=Wire p m G) (spin m) (spin_zero (m:=m) (p:=p) (G:=G)) (spin_add (m:=m)) (turn_card p G) _ ?_ ?_
    · intro π hπ z
      obtain ⟨hb,hl⟩ := mem_filter.mp hπ
      obtain ⟨hj,hv⟩ := mem_base.mp hb
      exact mem_filter.mpr ⟨mem_base.mpr ⟨spin_join π z hj,spin_legal π z hv⟩,
        fun he => hl ((large_spin ..).mp he)⟩
    · intro π hπ d hd he
      obtain ⟨hb,hl⟩ := mem_filter.mp hπ
      obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #G by omega)
      have hc := control π (mem_base.mp hb).1 ht
      rw [he] at hc
      have ha := (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp hc
      have hx := mem_types.mp (hg ht)
      have hh : d ≠ 2 := fun e => hl (he.trans (congrArg (p^·) e))
      omega

end Connected
