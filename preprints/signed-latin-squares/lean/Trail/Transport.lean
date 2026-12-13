import Trail.Tables

/-! # Transporting the marked counts along bijections -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def move (e : V ≃ W) : Table V ≃ Table W :=
  (Equiv.piCongrRight fun _ : Fin 2 => e.permCongr).prodCongr (e.prodCongr e).finsetCongr

variable (e : V ≃ W)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
@[simp] lemma pair_move (a : Table V) (k : Fin 2) (x : V) :
    (move e a).1 k (e x) = e (a.1 k x) := by
  change e (a.1 k (e.symm (e x))) = _
  rw [e.symm_apply_apply]

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
@[simp] lemma mem_move (a : Table V) (x y : V) :
    (e x,e y) ∈ (move e a).2 ↔ (x,y) ∈ a.2 :=
  by
    change (e.prodCongr e).toEmbedding (x,y) ∈ a.2.map (e.prodCongr e).toEmbedding ↔ _
    rw [mem_map']

omit [Fintype V] [Fintype W] in
@[simp] lemma occ_move (a : Table V) (x : V) : occ (move e a).1 (e x) = occ a.1 x := by
  simp [occ]

@[simp] lemma row_move (a : Table V) (x : V) : row (move e a).2 (e x) = row a.2 x := by
  rw [row,row,card_filter,card_filter]
  exact (Fintype.sum_equiv e _ _ fun _ => by simp).symm

@[simp] lemma col_move (a : Table V) (x : V) : col (move e a).2 (e x) = col a.2 x := by
  rw [col,col,card_filter,card_filter]
  exact (Fintype.sum_equiv e _ _ fun _ => by simp).symm

@[simp] lemma side_move (a : Table V) :
    side (move e a).1 = (e.prodCongr e).finsetCongr (side a.1) := by
  ext ⟨u,v⟩
  obtain ⟨i,rfl⟩ := e.surjective u
  obtain ⟨j,rfl⟩ := e.surjective v
  rw [finsetCongr_apply, show (e i,e j) = (e.prodCongr e).toEmbedding (i,j) by rfl,
    mem_map']
  simp [side]

@[simp] lemma good_move (a : Table V) : good (move e a) ↔ good a := by
  have f : separate (move e a).1 ↔ separate a.1 := by
    unfold separate
    simp only [← e.forall_congr_right, pair_move,ne_eq,e.apply_eq_iff_eq]
  have g : fits (move e a).1 (move e a).2 ↔ fits a.1 a.2 := by
    unfold fits
    simp only [← e.forall_congr_right,pair_move,mem_move,ne_eq,e.apply_eq_iff_eq]
  have h : IsEulerianArcSet (move e a).2 ↔ IsEulerianArcSet a.2 := by
    change (∀ v, row (move e a).2 v = col (move e a).2 v) ↔ ∀ v, row a.2 v = col a.2 v
    rw [← e.forall_congr_right]
    simp
  exact and_congr f (and_congr g h)

@[simp] lemma sign_move (a : Table V) : pairSign (move e a).1 = pairSign a.1 :=
  prod_congr rfl fun i _ => congrArg (fun u : ℤˣ => (u:ℤ)) (Perm.sign_permCongr e (a.1 i))

omit [Fintype V] [Fintype W] in
lemma circuit_move (a : Table V) :
    (net (move e a).2).numEulerianCircuits = (net a.2).numEulerianCircuits := by
  have h : (net (move e a).2).circuitPoly = (net a.2).circuitPoly :=
    circuitPoly_congr e.injective (equivMap (e.prodCongr e).toEmbedding a.2)
      (fun _ => rfl) (fun _ => rfl)
  apply Nat.cast_injective (R:=ℤ)
  rw [numEulerianCircuits_eq_coeff,numEulerianCircuits_eq_coeff,h]

@[simp] lemma mass_move (a : Table V) : mass (move e a) = mass a := by
  unfold mass
  rw [side_move,finsetCongr_apply,card_map,sign_move,circuit_move,
    Fintype.card_congr e]
  congr 1
  exact (Fintype.prod_equiv e _ _ fun _ => by simp).symm

lemma total_move (e : V ≃ W) : total V = total W := by
  classical
  unfold total
  rw [sum_filter,sum_filter]
  exact Fintype.sum_equiv (move e) _ _ fun a => by rw [good_move,mass_move]

end Trail
