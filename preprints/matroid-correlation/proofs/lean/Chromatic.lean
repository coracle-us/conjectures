import Constants

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Corr Corr.Pair
variable {α K V : Type*} [DecidableEq α] [Fintype α] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d : Pair α} {v : α → V →ₗ[K] K} {i j X Y : Finset α}

def Normal (d : Pair α) (v : α → V →ₗ[K] K) (w : Finset α → V) :=
  ∀ X ∈ d.Q, v d.f (w X) = 1 ∧ ∀ x ∈ X, v x (w X) = 0

lemma normal (h : Represents d.M v) : ∃ w, Normal d v w := by
  classical
  have h' (X : Finset α) : ∃ w : V, X ∈ d.Q → v d.f w = 1 ∧ ∀ i ∈ X, v i w = 0 := by
    by_cases hX : X ∈ d.Q
    · obtain ⟨⟨_,hf⟩,hb⟩ := memQ.mp hX
      obtain ⟨w,hw⟩ := ((h _).mp hb).2 (fun i => if i.val = d.f then 1 else 0)
      refine ⟨w,fun _ => ⟨?_,?_⟩⟩
      · simpa [Corr.eval] using congrFun hw ⟨d.f,mem_insert_self _ _⟩
      intro i hi
      have hn : i ≠ d.f := fun he => hf (he ▸ hi)
      simpa [Corr.eval,hn] using congrFun hw ⟨i,mem_insert_of_mem hi⟩
    exact ⟨0,fun hx => (hX hx).elim⟩
  choose w hw using h'
  exact ⟨w,hw⟩

variable {w : Finset α → V}

lemma differ (h : Represents d.M v) (hn : Normal d v w) (hi : i ∈ d.I) (hj : j ∈ d.S)
    (hx : X ∈ d.C i) (hx' : X ∈ d.D j) (hy : Y ∈ d.C i) (hy' : Y ∈ d.D j)
    (hne : X ≠ Y) : v d.e (w X) ≠ v d.e (w Y) := by
  intro he
  obtain ⟨hxf,hxz⟩ := hn X (memC.mp hx).1
  obtain ⟨hyf,hyz⟩ := hn Y (memC.mp hy).1
  have heq : w X = w Y := by
    apply h.code.unique (A := insert d.e (insert d.f i)) (memI.mp hi).2
    intro k hk
    simp only [mem_insert] at hk
    rcases hk with rfl|rfl|hk
    · exact he
    · exact hxf.trans hyf.symm
    exact (hxz _ ((memC.mp hx).2 hk)).trans (hyz _ ((memC.mp hy).2 hk)).symm
  have hx0 : w X = 0 := by
    apply h.code.unique (A := j) (memS.mp hj).2
    intro k hk
    simp only [map_zero]
    rw [← (cap_cup hi hj hx hx' hy hy' hne).2] at hk
    rcases mem_union.mp hk with h'|h'
    · exact hxz _ h'
    · rw [heq]; exact hyz _ h'
  simp [hx0] at hxf

lemma shift_base (h : Represents d.M v) (X : Finset α) (hx : d.Base X) {x y : α}
    (hm : x ∈ X) (hn : y ∉ X) (u : V) (hu : ∀ z ∈ X, z ≠ x → v z u = 0)
    (he : v y u ≠ 0) : d.Base (insert y (X.erase x)) := by
  obtain ⟨hr,hf⟩ := (h.basis_iff X).mp hx
  refine (h.basis_iff _).mpr ⟨?_,?_⟩
  · rw [card_insert_of_notMem (fun h => hn (mem_erase.mp h).2),card_erase_of_mem hm]
    have := card_pos.mpr (show X.Nonempty from ⟨x,hm⟩)
    omega
  have hx0 : v x u ≠ 0 := by
    intro hu0
    have hh := hf u (fun z hz => if h : z=x then h.symm ▸ hu0 else hu z hz h)
    exact he (by rw [hh,map_zero])
  intro k hk
  let c := v x k / v x u
  have hw : k-c • u=0 := by
    apply hf
    intro z hz
    rw [map_sub,map_smul,smul_eq_mul]
    by_cases hz' : z=x
    · rw [hz']; simp [c,hx0]
    rw [hu _ hz hz',hk z (mem_insert_of_mem (mem_erase.mpr ⟨hz',hz⟩)),mul_zero,sub_zero]
  have hy := hk y (mem_insert_self _ _)
  rw [sub_eq_zero.mp hw,map_smul,smul_eq_mul] at hy
  rw [sub_eq_zero.mp hw,(mul_eq_zero.mp hy).resolve_right he,zero_smul]

lemma lower_iff (h : Represents d.M v) (hn : Normal d v w) (hi : i ∈ d.I)
    (hx : X ∈ d.C i) (hy : Y ∈ d.C i) :
    v d.e (w X) ≠ v d.e (w Y) ↔ Joinable d.S d.D X Y := by
  constructor
  · intro hne
    obtain ⟨hX,hiX⟩ := memC.mp hx
    obtain ⟨hY,_⟩ := memC.mp hy
    obtain ⟨hyf,hyz⟩ := hn Y hY
    have he : ∃ x ∈ X, v x (w Y) ≠ 0 := by
      by_contra! hk
      have heq : w X = w Y := by
        apply h.code.unique (A := insert d.f X) (memQ.mp hX).2
        intro k hm
        rcases mem_insert.mp hm with rfl|hm
        · exact (hn _ hX).1.trans hyf.symm
        exact ((hn _ hX).2 _ hm).trans (hk _ hm).symm
      exact hne (by rw [heq])
    obtain ⟨x,hx',hz⟩ := he
    have hy' : x ∉ Y := fun h => hz (hyz _ h)
    obtain ⟨⟨_,hf⟩,hb⟩ := memQ.mp hY
    apply lower_hit hi hx hy hx' hy'
    have hp : x ∉ insert d.f Y := by
      have := (memQ.mp hX).1.2
      grind
    have hh := shift_base h _ hb (mem_insert_self _ _) hp (w Y)
      (fun z hm hne => hyz _ ((mem_insert.mp hm).resolve_left hne)) hz
    rwa [erase_insert hf] at hh
  rintro ⟨hne,j,hj,hx',hy'⟩
  exact differ h hn hi hj hx hx' hy hy' hne


lemma upper_join (h : Represents d.M v) (hn : Normal d v w) (hj : j ∈ d.S)
    (hx : X ∈ d.D j) (hy : Y ∈ d.D j) :
    v d.e (w X) ≠ v d.e (w Y) ↔ Joinable d.I d.C X Y := by
  constructor
  · intro hne
    obtain ⟨hX,hXj⟩ := memD.mp hx
    obtain ⟨hY,hYj⟩ := memD.mp hy
    have hh : ¬Y ⊆ X := fun hs =>
      hne (by rw [eq_of_subset_of_card_le hs (qq hX hY).le])
    obtain ⟨y,hy',hx'⟩ := not_subset.mp hh
    have he : insert y X = j := eq_of_subset_of_card_le (insert_subset (hYj hy') hXj) (by
      rw [card_insert_of_notMem hx',qs hX hj])
    apply upper_hit hj hx hy hx' hy'
    obtain ⟨⟨heY,hfY⟩,hb⟩ := memQ.mp hY
    have hye : y ≠ d.f := by grind
    have hu : ∀ z ∈ insert d.f Y, z ≠ y → v z (w X-w Y) = 0 := by
      intro z hz hne'
      rw [map_sub,sub_eq_zero]
      rcases mem_insert.mp hz with rfl|hz
      · exact (hn _ hX).1.trans (hn _ hY).1.symm
      have hz' : z ∈ X := (mem_insert.mp (he.symm ▸ hYj hz : z ∈ insert y X)).resolve_left hne'
      exact ((hn _ hX).2 _ hz').trans ((hn _ hY).2 _ hz).symm
    have h' : d.e ∉ insert d.f Y := by simp [d.ne,heY]
    have hs := shift_base h _ hb (mem_insert_of_mem hy') h' _ hu (by rw [map_sub]; exact sub_ne_zero.mpr hne)
    rwa [erase_insert_of_ne hye.symm] at hs
  rintro ⟨hne,i,hi,hx',hy'⟩
  exact differ h hn hi hj hx' hx hy' hy hne

end Twin
