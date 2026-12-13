import Pencils.Spaces
import Pencils.Rectangle
import Pencils.Shifts

/-! Two selected coordinates and the correspondence of their short boxes. -/
noncomputable section
namespace Pencils
namespace Narrowing
open Function

variable {ι H : Type} [DecidableEq ι] {m : ι → ℕ} {i j : ι} {p q : ℕ}

def fill (i j : ι) (p q : ℕ) (x : ι → ℕ) : ι → ℕ := update (update x i p) j q

def grid (m : ι → ℕ) (g : (ι → ℕ) → H) (i j : ι) (p q : ℕ) (x : Set.Iic m) : H :=
  g (fill i j p q x.val)

theorem first (hne : i ≠ j) (x : ι → ℕ) : fill i j p q x i = p := by
  rw [fill,update_of_ne hne,update_self]

theorem second (x : ι → ℕ) : fill i j p q x j = q := by
  rw [fill,update_self]

theorem restored (i j : ι) (x : ι → ℕ) : fill i j (x i) (x j) x = x := by
  rw [fill,update_eq_self,update_eq_self]

theorem bounded (x : Set.Iic m) (hp : p ≤ m i) (hq : q ≤ m j) : fill i j p q x.val ≤ m := by
  intro k
  by_cases hkj : k=j
  · subst k
    rw [second]
    exact hq
  by_cases hki : k=i
  · subst k
    rw [first hkj]
    exact hp
  rw [fill,update_of_ne hkj,update_of_ne hki]
  exact x.property k

theorem inc_first (hne : i ≠ j) (x : ι → ℕ) :
    inc i (fill i j p q x) = fill i j (p+1) q x := by
  rw [inc,first hne,fill,update_comm hne.symm,update_idem,fill]

theorem inc_second (x : ι → ℕ) :
    inc j (fill i j p q x) = fill i j p (q+1) x := by
  rw [inc,second,fill,update_idem,fill]

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {g : (ι → ℕ) → H} {A : ι → Module.End ℝ H}

theorem horizontal (h : Shifts m g A) (hne : i ≠ j) :
    Horizontal (m i) (m j) (A i) (grid m g i j) := by
  intro p q x hp hq
  have hs : Short m i (fill i j p q x.val) :=
    ⟨bounded x hp.le hq,by rw [first hne]; exact hp⟩
  rw [grid,grid,(h i).2 _ hs,inc_first hne]

theorem vertical (h : Shifts m g A) :
    Vertical (m i) (m j) (A j) (grid m g i j) := by
  intro p q x hp hq
  have hs : Short m j (fill i j p q x.val) :=
    ⟨bounded x hp hq.le,by rw [second]; exact hq⟩
  rw [grid,grid,(h j).2 _ hs,inc_second]

theorem box_eq (hne : i ≠ j) {a b : ℕ} (ha : a ≤ m i + 1) (hb : b ≤ m j + 1) :
    box (grid m g i j) a b =
      Submodule.span ℝ (g '' {x | x ≤ m ∧ x i < a ∧ x j < b}) := by
  unfold box
  congr 1
  ext v
  constructor
  · rintro ⟨p,q,x,hp,hq,rfl⟩
    exact ⟨fill i j p q x.val,⟨bounded x (by omega) (by omega),
      by rw [first hne]; exact hp,by rw [second]; exact hq⟩,rfl⟩
  · rintro ⟨x,⟨hx,hp,hq⟩,rfl⟩
    exact ⟨x i,x j,⟨x,hx⟩,hp,hq,by simp only [grid,restored]⟩

theorem corner_eq (hne : i ≠ j) :
    box (grid m g i j) (m i) (m j) = corner m g i j := by
  rw [box_eq hne (by omega) (by omega)]
  unfold corner
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq,Short]
  tauto

theorem domain_right (hne : i ≠ j) :
    box (grid m g i j) (m i + 1) (m j) = domain m g j := by
  rw [box_eq hne le_rfl (by omega)]
  unfold domain
  congr 2
  ext x
  exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,Nat.lt_succ_of_le (h.1 i),h.2⟩⟩

theorem domain_left (hne : i ≠ j) :
    box (grid m g i j) (m i) (m j + 1) = domain m g i := by
  rw [box_eq hne (by omega) le_rfl]
  unfold domain
  congr 2
  ext x
  exact ⟨fun h ↦ ⟨h.1,h.2.1⟩,fun h ↦ ⟨h.1,h.2,Nat.lt_succ_of_le (h.1 j)⟩⟩

end Narrowing
end Pencils
