import CutFour.PolygonLocal

/-! # A separation would disconnect every fiber

The two compact projections cover the base. Their overlap is closed and nonempty.
Local persistence on each side makes that overlap open relative to the base.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped Matrix
noncomputable section

variable {f : Vec → Vec} {A B : Set (Vec × Vec)}

private theorem projection_mem {x : Vec} (hx : x ∈ Prod.fst '' A) : ∃ y, (x,y) ∈ A := by
  obtain ⟨⟨u,v⟩,h,he⟩ := hx
  change u = x at he
  subst u
  exact ⟨v,h⟩

private theorem proj_nonempty (hn : A.Nonempty) (ha : A ⊆ pairs f) :
    (torus ∩ Prod.fst '' A).Nonempty := by
  obtain ⟨z,hz⟩ := hn
  exact ⟨z.1,(ha hz).1,⟨z,hz,rfl⟩⟩

private theorem disconnected {x : Vec} (hx : x ∈ torus) (ha : IsCompact A) (hb : IsCompact B)
    (he : pairs f = A ∪ B) (hd : Disjoint A B)
    (hp : x ∈ Prod.fst '' A ∩ Prod.fst '' B) : ¬ IsPreconnected (fiber (f x)) := by
  obtain ⟨y,hy⟩ := projection_mem hp.1
  obtain ⟨z,hz⟩ := projection_mem hp.2
  have hy' : (x,y) ∈ pairs f := he.symm ▸ (show (x,y) ∈ A ∪ B from Or.inl hy)
  have hz' : (x,z) ∈ pairs f := he.symm ▸ (show (x,z) ∈ A ∪ B from Or.inr hz)
  let j (w : Vec) := (x,w)
  have hj : Continuous j := by unfold j; fun_prop
  have hcov : fiber (f x) ⊆ j ⁻¹' A ∪ j ⁻¹' B := by
    intro w hw
    exact show (x,w) ∈ A ∪ B from he ▸ (show (x,w) ∈ pairs f from ⟨hx,hw⟩)
  intro hc
  obtain ⟨w,_,hw₁,hw₂⟩ := isPreconnected_closed_iff.mp hc _ _ (ha.isClosed.preimage hj)
    (hb.isClosed.preimage hj) hcov ⟨y,hy'.2,hy⟩ ⟨z,hz'.2,hz⟩
  exact Set.disjoint_left.mp hd hw₁ hw₂

private theorem overlap_all (hf : Continuous f)
    (hn : ∀ x ∈ torus, (fiber (f x)).Nonempty)
    (ha : IsCompact A) (hb : IsCompact B) (he : pairs f = A ∪ B)
    (hna : A.Nonempty) (hnb : B.Nonempty) (hd : Disjoint A B) :
    torus ⊆ Prod.fst '' A ∩ Prod.fst '' B := by
  have ha' : A ⊆ pairs f := by rw [he]; exact Set.subset_union_left
  have hb' : B ⊆ pairs f := by rw [he]; exact Set.subset_union_right
  have hpa := (ha.image continuous_fst).isClosed
  have hpb := (hb.image continuous_fst).isClosed
  have hcov : torus ⊆ Prod.fst '' A ∪ Prod.fst '' B := by
    intro x hx
    obtain ⟨y,hy⟩ := hn x hx
    have hxy : (x,y) ∈ pairs f := ⟨hx,hy⟩
    rw [he] at hxy
    rcases hxy with h | h
    · exact Or.inl ⟨(x,y),h,rfl⟩
    · exact Or.inr ⟨(x,y),h,rfl⟩
  have hne := isPreconnected_closed_iff.mp torus_preconnected _ _ hpa hpb hcov
    (proj_nonempty hna ha') (proj_nonempty hnb hb')
  apply spread torus_preconnected (hpa.inter hpb) hne
  intro x hx hp
  have hdisc := disconnected hx ha hb he hd hp
  obtain ⟨y,hy⟩ := projection_mem hp.1
  obtain ⟨z,hz⟩ := projection_mem hp.2
  obtain ⟨U,hu,hxu,hU⟩ :=
    local_avoid hf hdisc (ha' hy).2 hb hb' (Set.disjoint_left.mp hd hy)
  obtain ⟨V,hv,hxv,hV⟩ :=
    local_avoid hf hdisc (hb' hz).2 ha ha' (Set.disjoint_left.mp hd.symm hz)
  refine ⟨U ∩ V, hu.inter hv, ⟨hxu,hxv⟩, ?_⟩
  rintro w ⟨hw,hwu,hwv⟩
  obtain ⟨p,hp,hpb⟩ := hU w hwu
  obtain ⟨q,hq,hqa⟩ := hV w hwv
  have hwp : (w,p) ∈ pairs f := ⟨hw,hp⟩
  have hwq : (w,q) ∈ pairs f := ⟨hw,hq⟩
  rw [he] at hwp hwq
  exact ⟨⟨(w,p),Or.resolve_right hwp hpb,rfl⟩,⟨(w,q),Or.resolve_left hwq hqa,rfl⟩⟩

theorem connected_of_one_fiber (hf : Continuous f)
    (hn : ∀ x ∈ torus, (fiber (f x)).Nonempty)
    (hc : ∃ x ∈ torus, IsPreconnected (fiber (f x))) : IsConnected (pairs f) := by
  obtain ⟨x,hx,hc⟩ := hc
  obtain ⟨y,hy⟩ := hn x hx
  refine ⟨⟨(x,y), hx,hy⟩, ?_⟩
  rw [isPreconnected_closed_iff]
  intro U V hU hV hcov hu hv
  have ha := (pairs_compact hf).inter_right hU
  have hb := (pairs_compact hf).inter_right hV
  have he : pairs f = (pairs f ∩ U) ∪ (pairs f ∩ V) := by
    rw [← Set.inter_union_distrib_left]
    exact (Set.inter_eq_self_of_subset_left hcov).symm
  by_contra h
  have hd : Disjoint (pairs f ∩ U) (pairs f ∩ V) := by
    rw [Set.disjoint_left]
    exact fun z hzu hzv ↦ h ⟨z,hzu.1,hzu.2,hzv.2⟩
  exact disconnected hx ha hb he hd (overlap_all hf hn ha hb he hu hv hd hx) hc

end
end CutPolygon
