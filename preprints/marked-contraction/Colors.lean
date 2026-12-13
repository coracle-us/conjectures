import Tiles
/-! Complete multipartite swap graphs, directly from exchange in the ambient matroid. -/
open Finset
namespace Corr

variable {ι : Type*} [DecidableEq ι]

def Joinable (S : Finset ι) (D : ι → Finset ι) (x y : ι) :=
  x ≠ y ∧ ∃ j ∈ S, x ∈ D j ∧ y ∈ D j

omit [DecidableEq ι] in
lemma Joinable.rev {S : Finset ι} {D : ι → Finset ι} {x y : ι}
    (h : Joinable S D x y) : Joinable S D y x := by
  obtain ⟨hne,j,hj,hx,hy⟩ := h
  exact ⟨hne.symm,j,hj,hy,hx⟩

lemma colored_of {X L S : Finset ι} {D : ι → Finset ι}
    (split : ∀ x ∈ X, ∀ y ∈ X, Joinable S D x y → ∀ z ∈ X,
      Joinable S D x z ∨ Joinable S D z y)
    (bad : ∀ x ∈ X, x ∈ L → ∀ y ∈ X, Joinable S D x y ↔ y ∉ L)
    (uniq : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ j ∈ S, x ∈ D j → y ∈ D j →
           ∀ k ∈ S, x ∈ D k → y ∈ D k → k = j) :
    Colored X L S D := by
  classical
  let c (x : ι) := X.filter fun z => ¬ Joinable S D x z
  have mem (x : ι) (hx : x ∈ X) : x ∈ c x :=
    mem_filter.mpr ⟨hx,fun h => h.1 rfl⟩
  refine ⟨c,X ∩ L,?_,?_,uniq⟩
  · intro x hx
    refine ⟨fun h => (mem_inter.mp (h ▸ mem x hx : x ∈ X ∩ L)).2,fun h => ?_⟩
    ext y
    simp only [c,mem_filter,mem_inter]
    exact and_congr_right fun hy => by simp [bad x hx h y hy]
  intro x hx y hy
  change c x ≠ c y ↔ Joinable S D x y
  refine ⟨fun hn => ?_,fun h e => (mem_filter.mp (e.symm ▸ mem y hy : y ∈ c x)).2 h⟩
  by_contra h
  apply hn
  ext z
  simp only [c, mem_filter]
  apply and_congr_right
  intro hz
  constructor
  · intro nx yz
    exact (split y hy z hz yz x hx).elim (fun yx => h yx.rev) nx
  · intro ny xz
    exact (split x hx z hz xz y hy).elim h ny

namespace Pair
variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α} {i j X Y Z : Finset α}

lemma cap_cup (hi : i ∈ d.I) (hj : j ∈ d.S)
    (hx : X ∈ d.C i) (hx' : X ∈ d.D j) (hy : Y ∈ d.C i) (hy' : Y ∈ d.D j)
    (hn : X ≠ Y) : X ∩ Y = i ∧ X ∪ Y = j := by
  obtain ⟨x,h1⟩ := memC.mp hx
  obtain ⟨y,h2⟩ := memC.mp hy
  have h3 := (memD.mp hx').2
  have h4 := (memD.mp hy').2
  have he := two_mid h2 h4 (iq hi y) (qs y hj) h1 h3 (iq hi x) hn
  exact ⟨by rw [he, other_cap h2],by rw [he, other_cup h2 h4]⟩

lemma lower_hit (hi : i ∈ d.I) (hx : X ∈ d.C i) (hz : Z ∈ d.C i)
    {y : α} (hy : y ∈ X) (hy' : y ∉ Z) (hb : d.Base (insert y Z)) :
    Joinable d.S d.D X Z := by
  obtain ⟨x,hiX⟩ := memC.mp hx
  obtain ⟨z,hiZ⟩ := memC.mp hz
  have he : insert y i = X :=
    eq_of_subset_of_card_le (insert_subset hy hiX) (by
      rw [card_insert_of_notMem (by grind),iq hi x])
  have hc := (memQ.mp x).1
  have hc' := (memQ.mp z).1
  have hs : insert y Z ∈ d.S := memS.mpr ⟨by unfold Clean at *; grind,hb⟩
  exact ⟨by grind,insert y Z,hs,memD.mpr ⟨x,by grind⟩,memD.mpr ⟨z,subset_insert _ _⟩⟩

lemma upper_hit (hj : j ∈ d.S) (hx : X ∈ d.D j) (hz : Z ∈ d.D j)
    {y : α} (hy : y ∉ X) (hy' : y ∈ Z) (hb : d.Base (insert d.e (insert d.f (Z.erase y)))) :
    Joinable d.I d.C X Z := by
  obtain ⟨x,hX⟩ := memD.mp hx
  obtain ⟨z,hZ⟩ := memD.mp hz
  have he : insert y X = j :=
    eq_of_subset_of_card_le (insert_subset (hZ hy') hX) (by
      rw [card_insert_of_notMem hy,qs x hj])
  have hc := (memQ.mp z).1
  have hi : Z.erase y ∈ d.I := memI.mpr ⟨by unfold Clean at *; grind,hb⟩
  exact ⟨by grind,Z.erase y,hi,memC.mpr ⟨x,by grind⟩,memC.mpr ⟨z,erase_subset _ _⟩⟩

lemma split_lower (hi : i ∈ d.I) (hx : X ∈ d.C i) (hy : Y ∈ d.C i)
    (h : Joinable d.S d.D X Y) (hz : Z ∈ d.C i) :
    Joinable d.S d.D X Z ∨ Joinable d.S d.D Z Y := by
  obtain ⟨hne,j,hj,hx',hy'⟩ := h
  have he := (cap_cup hi hj hx hx' hy hy' hne).2
  obtain ⟨⟨_,hf⟩,hb⟩ := memQ.mp (memC.mp hz).1
  obtain ⟨a,ha,ha',ha''⟩ := hb.exchange (memS.mp hj).2 (mem_insert_self _ _) (memS.mp hj).1.2
  rw [erase_insert hf] at ha''
  rcases mem_union.mp (he.symm ▸ ha : a ∈ X ∪ Y) with hu|hu
  · exact Or.inl (lower_hit hi hx hz hu (by grind) ha'')
  · exact Or.inr (lower_hit hi hy hz hu (by grind) ha'').rev

lemma split_upper (hj : j ∈ d.S) (hx : X ∈ d.D j) (hy : Y ∈ d.D j)
    (h : Joinable d.I d.C X Y) (hz : Z ∈ d.D j) :
    Joinable d.I d.C X Z ∨ Joinable d.I d.C Z Y := by
  obtain ⟨hne,i,hi,hx',hy'⟩ := h
  have he := (cap_cup hi hj hx' hx hy' hy hne).1
  obtain ⟨⟨he',_⟩,hb⟩ := memQ.mp (memD.mp hz).1
  obtain ⟨a,ha,ha',ha''⟩ := hb.into (memI.mp hi).2 (mem_insert_self _ _) (by simp [d.ne,he'])
  have hne' : d.f ≠ a := by grind
  rw [erase_insert_of_ne hne'] at ha''
  by_cases hu : a ∈ X
  · exact Or.inr (upper_hit hj hy hz (y := a) (by grind) (by grind) ha'').rev
  · exact Or.inl (upper_hit hj hx hz hu (by grind) ha'')

end Pair
end Corr

namespace Corr.Pair
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α} {i j X Y : Finset α}

/-- At most one intermediate can be in the exclusive class. -/
lemma exclusive (hi : i ∈ d.I) (hj : j ∈ d.S)
    (hx : X ∈ d.C i) (hx' : X ∈ d.D j) (hy : Y ∈ d.C i) (hy' : Y ∈ d.D j)
    (hne : X ≠ Y) (hL : X ∈ d.Q \ d.P) : Y ∉ d.Q \ d.P := by
  obtain ⟨h1,h2⟩ := cap_cup hi hj hx hx' hy hy' hne
  obtain ⟨⟨_,hf⟩,hb⟩ := memI.mp hi
  obtain ⟨a,ha,ha',h⟩ :=
    hb.exchange (memS.mp hj).2 (show d.f ∈ insert d.e (insert d.f i) by simp) (memS.mp hj).1.2
  rw [erase_insert_of_ne d.ne,erase_insert hf,insert_comm] at h
  have x := (memC.mp hx).1
  have y := (memC.mp hy).1
  have hu : ∀ Z ∈ d.C i, a ∈ Z → Z ∈ d.P := by
    intro Z hz haz
    obtain ⟨hq,hiz⟩ := memC.mp hz
    have eq : insert a i = Z := eq_of_subset_of_card_le (insert_subset haz hiz)
      (by rw [card_insert_of_notMem (by grind), iq hi hq])
    exact memP.mpr ⟨(memQ.mp hq).1,eq ▸ h⟩
  have hn : a ∉ X := fun haX => (mem_sdiff.mp hL).2 (hu _ hx haX)
  exact fun hY => (mem_sdiff.mp hY).2 (hu _ hy (by grind))

lemma lower_L (hi : i ∈ d.I) (hx : X ∈ d.C i) (hl : X ∈ d.Q \ d.P)
    (hy : Y ∈ d.C i) : Joinable d.S d.D X Y ↔ Y ∉ d.Q \ d.P := by
  constructor
  · rintro ⟨hn,j,hj,hx',hy'⟩
    exact exclusive hi hj hx hx' hy hy' hn hl
  intro ho
  have hpy : Y ∈ d.P := by
    by_contra hn
    exact ho (mem_sdiff.mpr ⟨(memC.mp hy).1,hn⟩)
  obtain ⟨⟨he,hf⟩,hb⟩ := memQ.mp (memC.mp hx).1
  obtain ⟨a,ha,ha',h⟩ := hb.exchange (memP.mp hpy).2 (mem_insert_self _ _)
    (by simp [d.ne.symm,(memP.mp hpy).1.2])
  rw [erase_insert hf] at h
  have hn : a ≠ d.e := fun eq => (mem_sdiff.mp hl).2
    (memP.mpr ⟨⟨he,hf⟩,eq ▸ h⟩)
  exact (lower_hit hi hy hx (y := a) (by grind) (by grind) h).rev

lemma upper_L (hj : j ∈ d.S) (hx : X ∈ d.D j) (hl : X ∈ d.Q \ d.P)
    (hy : Y ∈ d.D j) : Joinable d.I d.C X Y ↔ Y ∉ d.Q \ d.P := by
  constructor
  · rintro ⟨hn,i,hi,hx',hy'⟩
    exact exclusive hi hj hx' hx hy' hy hn hl
  intro ho
  have hpy : Y ∈ d.P := by
    by_contra hn
    exact ho (mem_sdiff.mpr ⟨(memD.mp hy).1,hn⟩)
  obtain ⟨⟨he,hf⟩,hb⟩ := memQ.mp (memD.mp hx).1
  obtain ⟨a,ha,ha',h⟩ := hb.into (memP.mp hpy).2 (mem_insert_self _ _) (by simp [d.ne,he])
  have hn : d.f ≠ a := by
    intro eq
    rw [← eq,erase_insert hf] at h
    exact (mem_sdiff.mp hl).2 (memP.mpr ⟨⟨he,hf⟩,h⟩)
  rw [erase_insert_of_ne hn] at h
  exact (upper_hit hj hy hx (y := a) (by grind) (by grind) h).rev

lemma lower_colors (d : Pair α) (i) (hi : i ∈ d.I) :
    Colored (d.C i) (d.Q \ d.P) d.S d.D := by
  apply colored_of (fun _ hx _ hy h _ hz => split_lower hi hx hy h hz)
    (fun _ hx hl _ hy => lower_L hi hx hl hy)
  intro x hx y hy hn j hj hx' hy' k hk hx'' hy''
  exact (cap_cup hi hk hx hx'' hy hy'' hn).2.symm.trans (cap_cup hi hj hx hx' hy hy' hn).2

lemma upper_colors (d : Pair α) (j) (hj : j ∈ d.S) :
    Colored (d.D j) (d.Q \ d.P) d.I d.C := by
  apply colored_of (fun _ hx _ hy h _ hz => split_upper hj hx hy h hz)
    (fun _ hx hl _ hy => upper_L hj hx hl hy)
  intro x hx y hy hn i hi hx' hy' k hk hx'' hy''
  exact (cap_cup hk hj hx'' hx hy'' hy hn).1.symm.trans (cap_cup hi hj hx' hx hy' hy hn).1

end Corr.Pair
