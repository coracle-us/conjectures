import Trail.Tables
/-! # BEST and the matrix-tree theorem with isolated vertices removed -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

open Matrix

lemma det_active {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (q : ι → Prop) [DecidablePred q] (M : Matrix ι ι R)
    (u : ∀ i, ¬ q i → ∀ j, M i j = if i = j then 1 else 0) :
    M.det = (M.submatrix (fun i : {i // q i} => i.val) (fun j : {j // q j} => j.val)).det := by
  let e := Equiv.sumCompl q
  let N := M.submatrix e e
  have h : N.toBlocks₂₁ = 0 := by
    ext i j
    change M i.val j.val = 0
    exact (u i.val i.property j.val).trans (ite_eq_right fun h : i.val = j.val => i.property (h.symm ▸ j.property))
  have g : N.toBlocks₂₂ = 1 := by
    ext i j
    simp only [one_apply,Subtype.ext_iff]
    exact u i.val i.property j.val
  rw [← det_submatrix_equiv_self e]
  change N.det = _
  rw [← fromBlocks_toBlocks N,h,g,det_fromBlocks_zero₂₁,det_one,mul_one]
  rfl

variable {V : Type} [Fintype V] [DecidableEq V] {D : Edges V}

lemma row_pos {i j : V} (h : (i,j) ∈ D) : 0 < row D i :=
  card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma col_pos {i j : V} (h : (i,j) ∈ D) : 0 < col D j :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

abbrev Live (D : Edges V) := {i // 0 < row D i}

variable (h : IsEulerianArcSet D)
def coreGraph (h : IsEulerianArcSet D) : Multidigraph (Live D) D where
  tail e := ⟨e.val.1,row_pos e.property⟩
  head e := ⟨e.val.2,by
    have b : row D e.val.2 = col D e.val.2 := h e.val.2
    rw [b]
    exact col_pos e.property⟩

lemma core_deg (i : Live D) : (coreGraph h).outDeg i = row D i.val := by
  rw [← net_out]
  unfold outDeg
  exact congrArg card (filter_congr (fun _ _ => Subtype.ext_iff))

lemma core_balance : (coreGraph h).IsEulerian := by
  intro i
  have e : (coreGraph h).inDeg i = (net D).inDeg i.val :=
    congrArg card (filter_congr (fun _ _ => Subtype.ext_iff))
  exact e.trans (((flow_net _).mpr h i.val).trans ((net_out _ _).trans (core_deg h i).symm))

lemma core_adj (i j : Live D) :
    #(univ.filter fun a => (coreGraph h).outHead i a = j) =
      if (i.val,j.val) ∈ D then 1 else 0 := by
  have em (a : (coreGraph h).OutArc i) (ha : (coreGraph h).outHead i a = j) :
      a.val.val = (i.val,j.val) :=
    Prod.ext (congrArg Subtype.val a.property) (congrArg Subtype.val ha)
  split
  next h' =>
    let a : (coreGraph h).OutArc i := ⟨⟨(i.val,j.val),h'⟩,rfl⟩
    refine card_eq_one.mpr ⟨a,?_⟩
    ext b
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun u => Subtype.ext (Subtype.ext (em b u)), fun u => by rw [u]; rfl⟩
  next h' =>
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun b hb =>
      h' ((em b (mem_filter.mp hb).2) ▸ b.val.property)

variable (R : Type) [CommRing R]
def mat (D : Edges V) := Matrix.of fun i j => if (i,j) ∈ D then (1:R) else 0
def pad (D : Edges V) := Matrix.of fun i j =>
  (if i = j then (if row D i = 0 then 1 else (row D i:R)) else 0) - mat R D i j

lemma pad_sub :
    (pad R D).submatrix (fun i : Live D => i.val) (fun j : Live D => j.val) =
      outLaplacian R (coreGraph h).outHead := by
  ext i j
  simp only [submatrix_apply,pad,mat,of_apply,outLaplacian,Matrix.sub_apply,diagonal_apply,
    adjMatrix,card_outArc,core_deg,core_adj,ite_eq_right (Nat.ne_of_gt i.property),
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp only [Subtype.ext_iff]

lemma pad_inactive (i : V) (hi : ¬ 0 < row D i) (j : V) :
    pad R D i j = if i=j then 1 else 0 := by
  have hn : (i,j) ∉ D := fun h => hi (row_pos h)
  simp [pad,mat,hn,Nat.eq_zero_of_not_pos hi]

lemma trees (hn : ∀ v, (v,v) ∉ D) (r : Live D) :
    (pad R D).adjugate r.val r.val = ((coreGraph h).numArborescences r:R) := by
  have hloop (i : Live D) (a : (coreGraph h).OutArc i) : (coreGraph h).outHead i a ≠ i := by
    intro e
    have eq : a.val.val = (i.val,i.val) :=
      Prod.ext (congrArg Subtype.val a.property) (congrArg Subtype.val e)
    exact hn _ (eq ▸ a.val.property)
  have eq : ((pad R D).updateRow r.val (Pi.single r.val 1)).submatrix
      (fun i : Live D => i.val) (fun j : Live D => j.val) =
      (outLaplacian R (coreGraph h).outHead).updateRow r (Pi.single r 1) := by
    rw [← pad_sub]
    ext i j
    simp only [submatrix_apply,updateRow_apply,Pi.single_apply,Subtype.ext_iff]
  rw [adjugate_apply,det_active (fun i => 0 < row D i) _ _,eq,← adjugate_apply,
    adjugate_outLaplacian_apply_self _ _ hloop]
  · rfl
  intro i hi j
  have e : i ≠ r.val := fun g => hi (g.symm ▸ r.property)
  simp [updateRow_apply,e,pad_inactive R i hi]

theorem walk_count (D : Edges V) (he : IsEulerianArcSet D) (hn : ∀ i, (i,i) ∉ D)
    {v : V} (hv : 0 < row D v) :
    ((net D).numEulerianCircuits : R) = (pad R D).adjugate v v *
      ∏ u, ((row D u-1)!:R) := by
  let r : Live D := ⟨v,hv⟩
  have e : (net D).numEulerianCircuits = (coreGraph he).numEulerianCircuits := by
    apply Nat.cast_injective (R:=ℤ)
    rw [numEulerianCircuits_eq_coeff,numEulerianCircuits_eq_coeff]
    exact congrArg (fun P : ℤ[X] => P.coeff 1)
      (circuitPoly_congr (G:=coreGraph he) (G':=net D) Subtype.val_injective
        (Equiv.refl _) (fun _ => rfl) (fun _ => rfl))
  have hh (i : Live D) : 1 ≤ (coreGraph he).outDeg i := (core_deg he i).symm ▸ i.property
  rw [e,numEulerianCircuits_eq (core_balance he) hh r,Nat.cast_mul,Nat.cast_prod,
    show (pad R D).adjugate v v = _ from trees he R hn r]
  congr 1
  symm
  rw [← prod_filter_of_ne (p:=fun i => 0 < row D i)]
  · rw [prod_subtype _ (fun i => by simp : ∀ i, i ∈ univ.filter (fun v => 0 < row D v) ↔ 0 < row D i)]
    exact prod_congr rfl fun i _ => by rw [core_deg]
  · intro i _ h
    by_contra! hl
    exact h (by simp [Nat.eq_zero_of_le_zero hl])

end Trail
