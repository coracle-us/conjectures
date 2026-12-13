import Socle.Compare
import Socle.Split
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

structure Plan (x y : Fin m → ℕ) (c : Fin m) (p : ℕ) where
  f : Fin m → ℕ
  g : Fin m → ℕ
  d : Fin m → ℕ
  z : Fin m → ℕ
  below : z ≤ d
  small : ∀ i, d i < p
  top : bin f d z = x
  bottom : g + z = y
  before : ∀ i, i < c → z i = d i
  after : ∀ i, c < i → z i = 0
  gap : ∑ i, f i < ∑ i, z i

variable {x y : Fin m → ℕ} {c : Fin m}

lemma make_plan (hp : 0 < p) (hx : ∀ i, x i ≤ p-1) (hy : ∀ i, y i ≤ p-1)
    (h : (∑ i, if i.val < c.val then x i else 0) <
      (∑ i, if i.val < c.val then y i else 0) + min (y c) (p-1-x c)) :
    Nonempty (Plan x y c p) := by
  let f (i : Fin m) := if i.val < c.val then x i else 0
  let z (i : Fin m) := if i.val < c.val then y i else
    if c = i then min (y c) (p-1-x c) else 0
  let g (i : Fin m) := y i - z i
  let d (i : Fin m) := x i - f i + z i
  have hf (i : Fin m) : f i ≤ x i := by unfold f; split <;> omega
  have hz (i : Fin m) : z i ≤ y i := by
    unfold z
    split
    · exact le_rfl
    split
    · subst i
      omega
    · omega
  refine ⟨f,g,d,z,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact Nat.le_add_left _ _
  · intro i
    have hu := hx i
    have hv := hy i
    unfold d f z
    split
    · omega
    split
    · subst i
      omega
    · omega
  · funext i
    have := hf i
    unfold bin d
    omega
  · funext i
    exact Nat.sub_add_cancel (hz i)
  · intro i hi
    simp only [d,f,ite_eq_left (show i.val < c.val from hi),Nat.sub_self,zero_add]
  · intro i hi
    simp [z,show ¬ i < c by omega,ne_of_lt hi]
  · have he (i : Fin m) : z i =
        (if i.val < c.val then y i else 0) + (if c = i then min (y c) (p-1-x c) else 0) := by
      unfold z
      split_ifs <;> omega
    rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]
    exact h

namespace Plan
variable (P : Plan x y c p) {v : Fin m → ℕ}

lemma sum_before (hv : v ≤ P.f) : ∑ i, (P.g + v) i < ∑ i, y i := by
  conv => rhs; rw [←P.bottom]
  simp only [Pi.add_apply,sum_add_distrib]
  have := sum_le_sum (s:=univ) (fun i _ => hv i)
  have := P.gap
  omega

lemma balance_before (hv : v ≤ P.f) (j : Fin m) :
    bin P.d P.f v j + (P.g + v) j = x j + y j := by
  conv => rhs; lhs; rw [←P.top]
  conv => rhs; rhs; rw [←P.bottom]
  have hbound : P.z j ≤ P.d j := P.below j
  have hvj : v j ≤ P.f j := hv j
  simp only [bin,Pi.add_apply]
  omega

lemma balance_after (hv : v ≤ P.d) (j : Fin m) :
    bin P.f P.d v j + (P.g + v) j = x j + y j := by
  conv => rhs; lhs; rw [←P.top]
  conv => rhs; rhs; rw [←P.bottom]
  have hbound : P.z j ≤ P.d j := P.below j
  have hvj : v j ≤ P.d j := hv j
  simp only [bin,Pi.add_apply]
  omega

lemma better (hv : v ≤ P.d) (hne : v ≠ P.z) (he : ∑ i, y i = ∑ i, (P.g+v) i) :
    moment y < moment (P.g+v) := by
  apply moment_strict c _ _ he.symm
  · intro hq
    apply hne
    exact add_left_cancel (hq.trans P.bottom.symm)
  · intro i hi
    conv => rhs; rw [←P.bottom]
    simp only [Pi.add_apply,P.before _ hi]
    exact Nat.add_le_add_left (hv _) _
  · intro i hi
    conv => lhs; rw [←P.bottom]
    simp only [Pi.add_apply,P.after _ hi]
    omega

end Plan
end Socle
