import Trail.Mass

/-! # Removing the first vertex of the complete loopless digraph -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {n : ℕ}

def ins (n : ℕ) : StarArc n ↪ StarArc (n+1) where
  toFun e := ⟨(e.val.1.succ,e.val.2.succ),fun h => e.property (Fin.succ_inj.mp h)⟩
  inj' _ _ h := Subtype.ext (Prod.ext (Fin.succ_inj.mp (congrArg (fun e => e.val.1) h))
    (Fin.succ_inj.mp (congrArg (fun e => e.val.2) h)))

lemma avoids_map (S : Finset (StarArc n)) :
    avoids (completeStar (n+1)) 0 (S.map (ins n)) := by
  intro e he
  obtain ⟨x,_,rfl⟩ := mem_map.mp he
  exact Fin.succ_ne_zero _

lemma internal {A : Finset (StarArc (n+1))} (ha : avoids (completeStar (n+1)) 0 A)
    (h : (take (completeStar (n+1)) A).IsEulerian) :
    A ⊆ univ.map (ins n) := by
  have h0 : (take (completeStar (n+1)) A).outDeg 0 = 0 := by
    rw [← h 0,inDeg,card_eq_zero,filter_eq_empty_iff]
    exact fun e _ => ha _ e.property
  rw [outDeg,card_eq_zero,filter_eq_empty_iff] at h0
  intro e he
  have ha0 : e.val.1 ≠ 0 := @h0 (⟨e,he⟩ : {e // e ∈ A}) (mem_univ _)
  have hb0 : e.val.2 ≠ 0 := ha _ he
  let x := e.val.1.pred ha0
  let y := e.val.2.pred hb0
  have hx : x.succ = e.val.1 := Fin.succ_pred _ _
  have hy : y.succ = e.val.2 := Fin.succ_pred _ _
  have hxy : x ≠ y := fun k => e.property (hx.symm.trans ((congrArg Fin.succ k).trans hy))
  exact mem_map.mpr ⟨⟨(x,y),hxy⟩,mem_univ _,Subtype.ext (Prod.ext hx hy)⟩

lemma take_poly (S : Finset (StarArc n)) :
    (take (completeStar (n+1)) (S.map (ins n))).circuitPoly = (subStar n S).circuitPoly :=
  circuitPoly_congr (Fin.succ_injective n) (Finset.equivMap (ins n) S)
    (fun _ => rfl) (fun _ => rfl)

lemma take_out (S : Finset (StarArc n)) (v : Fin n) :
    (take (completeStar (n+1)) (S.map (ins n))).outDeg v.succ = (subStar n S).outDeg v := by
  rw [outDeg,outDeg,card_filter,card_filter]
  symm
  refine Fintype.sum_equiv (Finset.equivMap (ins n) S) _ _ fun e => ?_
  change (if e.val.val.1 = v then 1 else 0) =
    (if e.val.val.1.succ = v.succ then 1 else 0)
  simp

def white (S : Finset (StarArc n)) := ∏ i, (n - (subStar n S).outDeg i)!

lemma rest_product (S : Finset (StarArc n))
    (h : (take (completeStar (n+1)) (S.map (ins n))).IsEulerian) :
    ∏ u, ((rest (completeStar (n+1)) (S.map (ins n))).inDeg u)! =
      ((completeStar (n+1)).inDeg 0)! * white S := by
  let G := completeStar (n+1)
  let A := S.map (ins n)
  have hi (v) : (take G A).inDeg v + (rest G A).inDeg v = G.inDeg v :=
    filter_pair (fun e => G.head e = v) A
  have h0 : (take G A).inDeg 0 = 0 := by
    rw [inDeg,card_eq_zero,filter_eq_empty_iff]
    exact fun e _ => avoids_map S _ e.property
  have hz := hi 0
  rw [h0,zero_add] at hz
  rw [Fin.prod_univ_succ, hz,white]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have u := hi i.succ
  rw [h,take_out,completeStar_inDeg,Nat.add_sub_cancel] at u
  exact congrArg Nat.factorial (show (rest G A).inDeg i.succ = n-(subStar n S).outDeg i by omega)

theorem cut_ladder (n : ℕ) : ladderPoly (n+1) =
    ∑ S : Finset (StarArc n), (subStar n S).circuitPoly.comp (X-1) * white S := by
  classical
  have hne : ascPochhammer ℤ n ≠ 0 := by
    intro h
    have hs := ascPochhammer_eval_one ℤ n
    rw [h,eval_zero] at hs
    exact Nat.factorial_ne_zero n (by exact_mod_cast hs.symm)
  apply mul_left_cancel₀ hne
  rw [← show circuitPolyStar (n+1) = ascPochhammer ℤ n * ladderPoly (n+1) by
    simpa using circuitPolyStar_eq_mul_ladderPoly (n+1), mul_sum]
  unfold circuitPolyStar
  rw [split_crossing _ (0:Fin (n+1))]
  let f : Finset (StarArc n) ↪ Finset (StarArc (n+1)) := (mapEmbedding (ins n)).toEmbedding
  have hi : univ.map f ⊆ univ.filter (avoids (completeStar (n+1)) 0) := by
    intro A h
    obtain ⟨S,_,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_univ _,avoids_map S⟩
  rw [← sum_subset hi]
  · rw [sum_map]
    refine sum_congr rfl fun S _ => ?_
    have e := mul_crossing (completeStar_isEulerian (n+1)) (S.map (ins n)) 0
      (avoids_map S) (rest_product S)
    rw [completeStar_inDeg,Nat.add_sub_cancel,take_poly] at e
    rw [show f S = S.map (ins n) by rfl,take_poly]
    exact e
  · intro A hA hn
    have hn0 : ¬(take (completeStar (n+1)) A).IsEulerian := by
      intro h
      obtain ⟨S,hs,hS⟩ := subset_map_iff.mp (internal (mem_filter.mp hA).2 h)
      exact hn (mem_map.mpr ⟨S,mem_univ _,hS.symm⟩)
    rw [zero_of_no_flow hn0,zero_comp,zero_mul]

end Trail
