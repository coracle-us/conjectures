import Trail.Fibre
/-! # Twisting all four layers -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}

def edgePerm (t : ZMod p) : Perm (Nodes p × Nodes p) where
  toFun := fun x => (x.1,fibre t x.1 x.2)
  invFun := fun x => (x.1,(fibre t x.1).symm x.2)
  left_inv := by intro v; simp
  right_inv := by intro v; simp

def twist (t : ZMod p) (a : Table (Nodes p)) : Table (Nodes p) :=
  (fun k => bend t (a.1 k),(edgePerm t).finsetCongr a.2)

@[simp] lemma mem_twist (t : ZMod p) (a : Table (Nodes p)) (v w : Nodes p) :
    (v,fibre t v w) ∈ (twist t a).2 ↔ (v,w) ∈ a.2 := by
  change (edgePerm t).toEmbedding (v,w) ∈ a.2.map (edgePerm t).toEmbedding ↔ _
  rw [mem_map']

@[simp] lemma twist_zero (a : Table (Nodes p)) : twist 0 a = a := by
  refine table_ext (fun k x => congrArg (fun q : Perm (Nodes p) => q x) (bend_zero (a.1 k)))
    (fun x y => ?_)
  simpa only [fibre_zero,Perm.one_apply] using mem_twist 0 a x y

lemma twist_add (t u : ZMod p) (a : Table (Nodes p)) :
    twist (t+u) a = twist t (twist u a) := by
  refine table_ext (fun k x => congrArg (fun q : Perm (Nodes p) => q x) (bend_add t u (a.1 k)))
    (fun x y => ?_)
  obtain ⟨v,rfl⟩ := (fibre (t+u) x).surjective y
  rw [mem_twist,fibre_add,Perm.mul_apply,mem_twist,mem_twist]

lemma twist_turn (t : ZMod p) (g : Trans p) (a : Table (Nodes p)) :
    twist t (turn g a) = turn g (twist t a) := by
  refine table_ext (fun k x => congrArg (fun q : Perm (Nodes p) => q x) (bend_rot g t (a.1 k)))
    (fun x y => ?_)
  obtain ⟨v,rfl⟩ := (rot g).surjective x
  obtain ⟨w,rfl⟩ := (rot g).surjective y
  obtain ⟨w,rfl⟩ := (fibre t v).surjective w
  rw [← fibre_rot,mem_twist,turn,mem_move,fibre_rot,turn,mem_move,mem_twist]

lemma t_twist (h : turn g a = a) (t : ZMod p) : turn g (twist t a) = twist t a := by
  rw [← twist_turn,h]

lemma P_twist (hg : both g) (h : turn g a = a) (t : ZMod p) (k : Fin 2) (v : Nodes p) :
    (twist t a).1 k v = fibre t v (a.1 k v) := bend_at hg (t_pair h k) _ _

@[simp] lemma row_twist (t : ZMod p) (v : Nodes p) :
    row (twist t a).2 v = row a.2 v := by
  rw [row,row,card_filter,card_filter]
  exact (Fintype.sum_equiv (fibre t v) _ _ fun _ => by simp).symm

lemma col_perm (hg : both g) (h : turn g a = a) (t : ZMod p) (v : Nodes p) :
    ∃ e : Perm (Nodes p), ∀ w, (e w,v) ∈ (twist t a).2 ↔ (w,v) ∈ a.2 := by
  by_cases hv : v ∈ blk p false
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    let u := (-t)/g false
    refine ⟨rot (axis true (u*g true)),?_⟩
    rintro (_|⟨b,y⟩)
    · simpa using mem_twist t a none (pt false x)
    change (rot _ (pt b y),pt false x) ∈ _ ↔ (pt b y,pt false x) ∈ _
    cases b
    · simpa [axis] using mem_twist t a (pt false y) (pt false x)
    · have e := t_mem (turn_scale h u) (pt true y) (pt false x)
      rw [rot_pt,rot_pt,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        show u*g false = -t from div_mul_cancel₀ _ (hg false)] at e
      have he := (mem_twist t a (pt true (y+u*g true)) (pt false (x+ -t))).trans e
      simpa [axis] using he
  · refine ⟨1,fun w => ?_⟩
    have he : fibre t w v = v := by
      unfold fibre; split
      · rcases v with _|⟨b,x⟩
        · rfl
        change pt b x ∉ blk p false at hv
        change rot _ (pt b x) = pt b x
        cases b <;> simp [axis] at hv ⊢
      · rfl
    simpa only [he,Perm.one_apply] using mem_twist t a w v

lemma col_twist (hg : both g) (h : turn g a = a) (t : ZMod p) (v : Nodes p) :
    col (twist t a).2 v = col a.2 v := by
  obtain ⟨e,he⟩ := col_perm hg h t v
  rw [col,col,card_filter,card_filter]
  exact (Fintype.sum_equiv e _ _ fun w => by simp only [he]).symm

lemma neq_fibre (t : ZMod p) (v w : Nodes p) : fibre t v w ≠ v ↔ w ≠ v := by
  conv_lhs => rhs; rw [← fibre_fix t v]
  exact (fibre t v).injective.ne_iff

lemma occ_twist (hg : both g) (h : turn g a = a) (t : ZMod p) (v : Nodes p) :
    occ (twist t a).1 v = occ a.1 v := by
  simp [occ,P_twist hg h,neq_fibre]

lemma good_twist (hg : both g) (h : turn g a = a) (ha : good a) (t : ZMod p) :
    good (twist t a) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij v hi
    rw [P_twist hg h,neq_fibre] at hi
    rw [P_twist hg h,P_twist hg h]
    exact (fibre t v).injective.ne (ha.1 i j hij v hi)
  · intro v w hw
    obtain ⟨z,rfl⟩ := (fibre t v).surjective w
    obtain ⟨h1,h2⟩ := ha.2.1 v z ((mem_twist _ _ _ _).mp hw)
    refine ⟨((neq_fibre t v z).mpr h1.symm).symm,fun k => ?_⟩
    rw [P_twist hg h]
    exact (fibre t v).injective.ne (h2 k)
  · intro v
    change row (twist t a).2 v = col (twist t a).2 v
    rw [row_twist,col_twist hg h]
    exact ha.2.2 v

lemma unit_twist (hp : 3 ≤ p) (hg : both g) (h : turn g a = a) (t : ZMod p) :
    unit (twist t a) = unit a := by
  have he : side (twist t a).1 = (edgePerm t).finsetCongr (side a.1) := by
    ext ⟨v,w⟩
    obtain ⟨u,rfl⟩ := (fibre t v).surjective w
    rw [finsetCongr_apply,show (v,fibre t v u) = (edgePerm t).toEmbedding (v,u) by rfl,
      mem_map']
    change (v,fibre t v u) ∈ side (twist t a).1 ↔ (v,u) ∈ side a.1
    have en : v ≠ fibre t v u ↔ v ≠ u := ne_comm.trans ((neq_fibre t v u).trans ne_comm)
    simp only [side,mem_filter,mem_univ,true_and,P_twist hg h,en,Equiv.apply_eq_iff_eq]
  rw [unit,unit,he,finsetCongr_apply,card_map]
  unfold pairSign
  congr 1
  apply prod_congr rfl
  intro k _
  exact congrArg (fun u : ℤˣ => (u:ℤ)) (bend_sign hp t (a.1 k))

lemma bill_twist (hg : both g) (h : turn g a = a) (t : ZMod p) (v : Nodes p) :
    bill (twist t a) v = bill a v := by
  simp [bill,occ_twist hg h]

end Trail
