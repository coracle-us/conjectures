import Trail.Tables
/-! # The marked expansion, in coordinates -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {n : ℕ}

abbrev bare (n : ℕ) : StarArc n ↪ Fin n × Fin n := Function.Embedding.subtype _

lemma outside_side (P : Pair (Fin n)) (D : Finset (StarArc n)) :
    fits P (D.map (bare n)) ↔ Disjoint (tupleArcs P) D := by
  rw [disjoint_left]
  constructor
  · intro h e h1 h2
    obtain ⟨k,hk⟩ := mem_tupleArcs.mp h1
    exact (h _ _ (mem_map_of_mem (bare n) h2)).2 k hk
  · intro h i j he
    obtain ⟨e,he',heq⟩ := mem_map.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (e.val.1,e.val.2) = (i,j) from heq)
    exact ⟨e.property,fun k hk => h (mem_tupleArcs.mpr ⟨k,hk⟩) he'⟩

lemma erase_proof (P : Pair (Fin n)) : (tupleArcs P).map (bare n) = side P := by
  ext ⟨i,j⟩
  simp only [side,mem_filter,mem_univ,true_and,mem_map,mem_tupleArcs]
  constructor
  · rintro ⟨⟨⟨a,b⟩,hab⟩,ha,e⟩
    change (a,b) = (i,j) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨hab,ha⟩
  · rintro ⟨h,he⟩
    exact ⟨⟨(i,j),h⟩,he,rfl⟩

lemma arc_erase (D : Finset (StarArc n)) :
    eulerCircuitCount D = (net (D.map (bare n))).numEulerianCircuits := by
  have e : (net (D.map (bare n))).circuitPoly = (subStar n D).circuitPoly :=
    circuitPoly_congr Function.injective_id (equivMap (bare n) D) (fun _ => rfl) (fun _ => rfl)
  apply Nat.cast_injective (R:=ℤ)
  rw [numEulerianCircuits_eq_coeff,e]
  exact numEulerianCircuits_eq_coeff (G:=subStar n D)

lemma deg_erase (D : Finset (StarArc n)) (v : Fin n) :
    (subStar n D).outDeg v = row (D.map (bare n)) v := by
  rw [← net_out,outDeg,outDeg,card_filter,card_filter]
  exact Fintype.sum_equiv (equivMap (bare n) D) _ _ (fun _ => rfl)

lemma erase_white (P : Pair (Fin n)) (D : Finset (StarArc n))
    (h : IsArcDisjoint P) (hd : Disjoint (tupleArcs P) D) :
    white (tupleArcs P ∪ D) =
      ∏ v, (n - (occ P v + row (D.map (bare n)) v))! := by
  refine prod_congr rfl fun v _ => ?_
  rw [deg_erase,map_union,erase_proof]
  have a : Disjoint (side P) (D.map (bare n)) := by
    rw [← erase_proof]
    exact (disjoint_map _).mpr hd
  have q : row (side P ∪ D.map (bare n)) v = row (side P) v + row (D.map (bare n)) v := by
    unfold row
    simp_rw [mem_union]
    rw [filter_or,card_union_of_disjoint]
    exact disjoint_left.mpr fun w h1 h2 =>
      disjoint_left.mp a (mem_filter.mp h1).2 (mem_filter.mp h2).2
  rw [q,show row (side P) v = occ P v from card_out_tupleArcSet h v]

lemma marked_formula (n : ℕ) : (derivative (ladderPoly (n+1))).eval (-1) =
    total (Fin n) := by
  classical
  rw [arc_formula,sum_tables]
  refine sum_congr (filter_congr fun _ _ => Iff.rfl) fun P hp => ?_
  refine sum_nbij (fun D => D.map (bare n)) ?_ ?_ ?_ ?_
  · intro D hD
    exact mem_filter.mpr ⟨mem_univ _,(outside_side P D).mpr (mem_filter.mp hD).2⟩
  · exact (map_injective _).injOn
  · intro Y hY
    have hf := (mem_filter.mp hY).2
    have a : Y ⊆ univ.map (bare n) :=
      fun e he => mem_map.mpr ⟨⟨e,(hf e.1 e.2 he).1⟩,mem_univ _,rfl⟩
    obtain ⟨D,_,rfl⟩ := subset_map_iff.mp a
    exact ⟨D,mem_filter.mpr ⟨mem_univ _,(outside_side P D).mp hf⟩,rfl⟩
  · intro D hD
    rw [arc_erase,erase_white P D (mem_filter.mp hp).2 (mem_filter.mp hD).2]
    simp [mass,← erase_proof]

end Trail
