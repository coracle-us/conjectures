import Colors
/-!
Transport between components of the active exchange graph. An ordinary exchange
between components extends across every clique incident to its starting point.
-/
open Finset
noncomputable section
namespace Corr.Pair
variable {α : Type*} [DecidableEq α] [Fintype α]
inductive Walk (d : Pair α) : Finset α → Finset α → Prop
| refl (X : Finset α) : Walk d X X
| low {i X Y} : i ∈ d.I → X ∈ d.C i → Y ∈ d.C i → Walk d X Y
| high {j X Y} : j ∈ d.S → X ∈ d.D j → Y ∈ d.D j → Walk d X Y
| trans {X Y Z} : Walk d X Y → Walk d Y Z → Walk d X Z

variable {d : Pair α} {X Y Z i j : Finset α} {x y : α}

lemma Walk.symm (h : d.Walk X Y) : d.Walk Y X := by
  induction h with
  | refl X => exact .refl _
  | low hi hx hy => exact .low hi hy hx
  | high hj hx hy => exact .high hj hy hx
  | trans _ _ h1 h2 => exact .trans h2 h1

def move (x y : α) (A : Finset α) := insert y (A.erase x)

omit [Fintype α] in
lemma move_back (hx : x ∈ X) (hy : y ∉ X) : move y x (move x y X) = X := by
  ext u
  simp only [move,mem_insert,mem_erase]
  grind

structure Bridge (d : Pair α) (x y : α) (X : Finset α) : Prop where
  start : X ∈ d.Q
  leave : x ∈ X
  enter : y ∉ X
  arrive : move x y X ∈ d.Q
  sep : ¬d.Walk X (move x y X)

lemma Bridge.rev (h : d.Bridge x y X) : d.Bridge y x (move x y X) := by
  have hx := h.leave
  have hy := h.enter
  exact ⟨h.arrive, by simp [move], by simp [move,ne_of_mem_of_not_mem hx hy],
    by rw [move_back hx hy]; exact h.start,by rw [move_back hx hy]; exact fun w => h.sep w.symm⟩

lemma Bridge.clean (h : d.Bridge x y X) : x ≠ d.e ∧ x ≠ d.f ∧ y ≠ d.e ∧ y ≠ d.f := by
  have hx := h.leave
  obtain ⟨e,f⟩ := (memQ.mp h.start).1
  obtain ⟨e',f'⟩ := (memQ.mp h.arrive).1
  unfold move at e' f'
  grind

/-- For a lower clique through X, the same exchange carries the whole clique across. -/
lemma Bridge.lower (h : d.Bridge x y X) (hi : i ∈ d.I) (hx : X ∈ d.C i) :
    x ∈ i ∧ y ∉ i ∧ move x y i ∈ d.I ∧ move x y X ∈ d.C (move x y i) ∧
    ∀ Z ∈ d.C i, d.Bridge x y Z ∧ move x y Z ∈ d.C (move x y i) := by
  have xl := h.leave
  have ye := h.enter
  have qi := (memC.mp hx).2
  have he := h.clean
  have hn := h.sep
  have ha := h.arrive
  have hs := h.start
  have xy := ne_of_mem_of_not_mem xl ye
  have xi : x ∈ i := by
    by_contra no
    apply hn
    exact .low hi hx (memC.mpr ⟨ha, by unfold move; grind⟩)
  have yi : y ∉ i := by grind
  have ix : X.erase x ∉ d.I := fun hi' => hn (.low hi' (memC.mpr ⟨hs,erase_subset _ _⟩)
    (memC.mpr ⟨ha,subset_insert _ _⟩))
  obtain ⟨⟨ie,if'⟩,ib⟩ := memI.mp hi
  have nx : x ∉ insert d.f (move x y X) := by unfold move; grind
  obtain ⟨a,h1,h2,h3⟩ := ib.exchange (memQ.mp ha).2
    (show x ∈ insert d.e (insert d.f i) by grind) nx
  have ax : a ≠ x := by grind
  have af : a ≠ d.f := by grind
  have ai : a ∉ i := by grind
  rw [erase_insert_of_ne he.1.symm,erase_insert_of_ne he.2.1.symm,insert_comm a d.e,
    insert_comm a d.f] at h3
  have ay : a = y := by
    by_contra no
    have aa : a ∈ X := by unfold move at h1; grind
    have eq : insert a i = X := eq_of_subset_of_card_le (insert_subset aa qi)
      (by rw [card_insert_of_notMem ai,iq hi hs])
    have eq' : insert a (i.erase x) = X.erase x := by rw [← eq,erase_insert_of_ne ax]
    rw [eq'] at h3
    have hcl := (memQ.mp hs).1
    exact ix (memI.mpr ⟨by unfold Clean at *; grind,h3⟩)
  subst a
  have hi' : move x y i ∈ d.I := memI.mpr ⟨by unfold Clean move; grind,h3⟩
  have hx' : move x y X ∈ d.C (move x y i) := memC.mpr ⟨ha,by unfold move; grind⟩
  have hyq : insert y i ∉ d.Q := by
    intro hq
    apply hn
    exact (.trans (.low hi hx (memC.mpr ⟨hq,subset_insert _ _⟩))
      (.low hi' (memC.mpr ⟨hq,by unfold move; grind⟩) hx'))
  refine ⟨xi,yi,hi',hx',?_⟩
  intro Z hz
  obtain ⟨qz,hiz⟩ := memC.mp hz
  obtain ⟨⟨ze,zf⟩,zb⟩ := memQ.mp qz
  have yz : y ∉ Z := by
    intro hy
    have eq : insert y i = Z := eq_of_subset_of_card_le (insert_subset hy hiz)
      (by rw [card_insert_of_notMem yi,iq hi qz])
    exact hyq (eq.symm ▸ qz)
  obtain ⟨a,ha1,ha2,ha3⟩ := (memI.mp hi').2.exchange zb (mem_insert_self _ _) (by simp [d.ne,ze])
  rw [erase_insert (by simp [d.ne,(memI.mp hi').1.1]),insert_comm] at ha3
  have af' : a ≠ d.f := by grind
  have az : a ∈ Z := by grind
  have ax' : a ≠ x := by
    rintro rfl
    have eq : insert a (move a y i) = insert y i := by
      ext u
      simp only [move,mem_insert,mem_erase]
      grind
    rw [eq] at ha3
    exact hyq (memQ.mpr ⟨by unfold Clean; grind,ha3⟩)
  have ai' : a ∉ i := by unfold move at ha2; grind
  have eq : insert a i = Z := eq_of_subset_of_card_le (insert_subset az hiz)
    (by rw [card_insert_of_notMem ai',iq hi qz])
  have eq' : insert a (move x y i) = move x y Z := by
    rw [← eq]
    unfold move
    rw [erase_insert_of_ne ax',insert_comm a y]
  rw [eq'] at ha3
  have qz' : move x y Z ∈ d.Q := memQ.mpr ⟨by unfold Clean move; grind,ha3⟩
  have hz' : move x y Z ∈ d.C (move x y i) := memC.mpr ⟨qz',by unfold move; grind⟩
  exact ⟨⟨qz,hiz xi,yz,qz',fun w => hn ((Walk.low hi hx hz).trans
    (w.trans (Walk.low hi' hz' hx')))⟩,hz'⟩

end Corr.Pair

namespace Corr.Pair
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {d : Pair α} {X Y Z i j : Finset α} {x y : α}

lemma Bridge.upper (h : d.Bridge x y X) (hj : j ∈ d.S) (hx : X ∈ d.D j) :
    x ∈ j ∧ y ∉ j ∧ move x y j ∈ d.S ∧ move x y X ∈ d.D (move x y j) ∧
    ∀ Z ∈ d.D j, d.Bridge x y Z ∧ move x y Z ∈ d.D (move x y j) := by
  have xl := h.leave
  have ye := h.enter
  have qj := (memD.mp hx).2
  have he := h.clean
  have hn := h.sep
  have ha := h.arrive
  have hs := h.start
  have xy := ne_of_mem_of_not_mem xl ye
  have xj := qj xl
  have yj : y ∉ j := by
    intro hy
    exact hn (.high hj hx (memD.mpr ⟨ha,by unfold move; grind⟩))
  have jx : insert y X ∉ d.S := fun hj' => hn (.high hj' (memD.mpr ⟨hs,subset_insert _ _⟩)
    (memD.mpr ⟨ha, by unfold move; grind⟩))
  obtain ⟨⟨je,jf⟩,jb⟩ := memS.mp hj
  obtain ⟨a,h1,h2,h3⟩ := jb.into (memQ.mp ha).2
    (show y ∈ insert d.f (move x y X) by simp [move]) yj
  have ax : a = x := by
    by_contra no
    have aa : a ∉ X := by unfold move at h2; grind
    have eq : insert a X = j := eq_of_subset_of_card_le (insert_subset h1 qj)
      (by rw [card_insert_of_notMem aa,qs hs hj])
    rw [← eq,erase_insert aa] at h3
    have hcl := (memQ.mp hs).1
    exact jx (memS.mpr ⟨by unfold Clean at *; grind,h3⟩)
  subst a
  have hj' : move x y j ∈ d.S := memS.mpr ⟨by unfold Clean move; grind,h3⟩
  have hx' : move x y X ∈ d.D (move x y j) := memD.mpr ⟨ha,by unfold move; grind⟩
  have hyq : j.erase x ∉ d.Q := by
    intro hq
    apply hn
    exact (.trans (.high hj hx (memD.mpr ⟨hq,erase_subset _ _⟩))
      (.high hj' (memD.mpr ⟨hq,subset_insert _ _⟩) hx'))
  refine ⟨xj,yj,hj',hx',?_⟩
  intro Z hz
  obtain ⟨qz,hzj⟩ := memD.mp hz
  obtain ⟨⟨ze,zf⟩,zb⟩ := memQ.mp qz
  have xz : x ∈ Z := by
    by_contra no
    have eq : insert x Z = j := eq_of_subset_of_card_le (insert_subset xj hzj)
      (by rw [card_insert_of_notMem no,qs qz hj])
    rw [← eq,erase_insert no] at hyq
    contradiction
  obtain ⟨a,ha1,ha2,ha3⟩ := (memS.mp hj').2.into zb (mem_insert_self _ _) (memS.mp hj').1.2
  have ay : y ≠ a := by
    intro eq
    rw [← eq,move,erase_insert (by grind)] at ha3
    exact hyq (memQ.mpr ⟨by unfold Clean; grind,ha3⟩)
  have af' : a ∉ Z := by grind
  have aj : a ∈ j := by unfold move at ha1; grind
  have eq : insert a Z = j := eq_of_subset_of_card_le (insert_subset aj hzj)
    (by rw [card_insert_of_notMem af',qs qz hj])
  have eq' : (move x y j).erase a = move x y Z := by
    rw [← eq]
    ext u
    simp only [move,mem_insert,mem_erase]
    grind
  rw [eq'] at ha3
  have qz' : move x y Z ∈ d.Q := memQ.mpr ⟨by unfold Clean move; grind,ha3⟩
  have hz' : move x y Z ∈ d.D (move x y j) := memD.mpr ⟨qz',by unfold move; grind⟩
  exact ⟨⟨qz,xz,by grind,qz',fun w => hn ((Walk.high hj hx hz).trans
    (w.trans (Walk.high hj' hz' hx')))⟩,hz'⟩

lemma Walk.transport (w : d.Walk X Y) (h : d.Bridge x y X) :
    d.Bridge x y Y ∧ d.Walk (move x y X) (move x y Y) := by
  induction w with
  | refl _ => exact ⟨h,.refl _⟩
  | low hi hx hy =>
    obtain ⟨_,_,h1,h2,h3⟩ := h.lower hi hx
    exact ⟨(h3 _ hy).1,.low h1 h2 (h3 _ hy).2⟩
  | high hj hx hy =>
    obtain ⟨_,_,h1,h2,h3⟩ := h.upper hj hx
    exact ⟨(h3 _ hy).1,.high h1 h2 (h3 _ hy).2⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨h1,w1⟩ := ih1 h
    obtain ⟨h2,w2⟩ := ih2 h1
    exact ⟨h2,w1.trans w2⟩

end Corr.Pair
