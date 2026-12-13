import Pencils.Shifts
import Pencils.Triangular

/-!
# Successive pairs of independent equations

The first list is F A^i, G A^i for 0 ≤ i ≤ a−2. The second list is
F B^j Q(A), G B^j Q(A) for 1 ≤ j ≤ b. The two terms of Q(A) retain
at most a−1 horizontal shifts when the initial exponent is zero or one.
-/
noncomputable section
namespace Pencils
open Module

variable {K H J : Type*} [Field K] [AddCommGroup H] [Module K H]

def first (A : Module.End K H) (F : H →ₗ[K] K) (i : ℕ) := F.comp (A^i)

def second (A B : Module.End K H) (r s : ℕ) (t : K) (F : H →ₗ[K] K) (j : ℕ) :=
  F.comp (advance A B r s t (j+1))

def residual (A : Module.End K H) (F G : H →ₗ[K] K) (a : ℕ) :=
  vanish ⊤ (first A F) (first A G) (a-1)

variable {a b : ℕ} {g : ℕ → ℕ → J → H} {A B : Module.End K H}
  {F G : H →ₗ[K] K} {r s : ℕ} {t : K}

theorem lower_first (hA : Horizontal a b A g) (hF : rect K g a b ≤ F.ker)
    (hG : rect K g a b ≤ G.ker) {p q m : ℕ} (hp : p+m ≤ a) (hq : q < b) (h : J) :
    g p q h ∈ vanish ⊤ (first A F) (first A G) m := by
  refine ⟨Submodule.mem_top,fun i hi ↦ ?_⟩
  have hv : (A^i) (g p q h) ∈ rect K g a b := by
    rw [hA.iterate (by omega) hq.le]
    exact rect_mem (by omega) hq h
  exact ⟨hF hv,hG hv⟩

theorem first_bound [FiniteDimensional K H] (hA : Horizontal a b A g) (hF : rect K g a b ≤ F.ker)
    (hG : rect K g a b ≤ G.ker) {q u : ℕ} (hq : q < b) (hu : u < b)
    {h k : J} (hd : minor F G (g a q h) (g a u k) ≠ 0) :
    finrank K (residual A F G a) + 2*(a-1) ≤ finrank K H := by
  apply le_trans _ (Submodule.finrank_le (⊤ : Submodule K H))
  apply triangular
  intro i hi
  have hp : (a-i)+i = a := by omega
  refine ⟨_,lower_first hA hF hG hp.le hq h,_,lower_first hA hF hG hp.le hu k,?_⟩
  simp only [minor,first,LinearMap.comp_apply,hA.iterate hp.le hq.le,hA.iterate hp.le hu.le,hp]
  exact hd

theorem lower_second (hA : Horizontal a b A g) (hB : Vertical a b B g)
    (hF : rect K g a b ≤ F.ker) (hG : rect K g a b ≤ G.ker)
    (hr : r+2 ≤ a) (hs : s+2 ≤ a) {p q m : ℕ} (hp : p ≤ 1) (hq : q+m < b) (h : J) :
    g p q h ∈ vanish (residual A F G a) (second A B r s t F) (second A B r s t G) m := by
  refine ⟨lower_first hA hF hG (by omega) (by omega) h,fun i hi ↦ ?_⟩
  have hv : advance A B r s t (i+1) (g p q h) ∈ rect K g a b :=
    advance_mem hA hB (by omega) (by omega) (by omega) _ _
  exact ⟨hF hv,hG hv⟩

theorem second_bound [FiniteDimensional K H] (hA : Horizontal a b A g) (hB : Vertical a b B g)
    (hF : rect K g a b ≤ F.ker) (hG : rect K g a b ≤ G.ker)
    (hd : Good a F G (fun p ↦ g p b)) :
    2*b ≤ finrank K (residual A F G a) := by
  obtain ⟨r,s,t,hr,hs,_,p,q,h,k,hp,hq,he⟩ := hd
  suffices ∀ i, i < b →
      ∃ x ∈ vanish (residual A F G a) (second A B r s t F) (second A B r s t G) i,
        ∃ y ∈ vanish (residual A F G a) (second A B r s t F) (second A B r s t G) i,
          minor (second A B r s t F i) (second A B r s t G i) x y ≠ 0 from
    le_trans (Nat.le_add_left _ _) (triangular this)
  intro i hi
  let j := b-(i+1)
  have hj : j+(i+1)=b := by unfold j; omega
  have hj' : j+i < b := by omega
  refine ⟨_,lower_second hA hB hF hG hr hs hp hj' h,_,lower_second hA hB hF hG hr hs hq hj' k,?_⟩
  have hp' := advance_apply hA hB (show p+r ≤ a by omega) (show p+s ≤ a by omega) hj.le t h
  have hq' := advance_apply hA hB (show q+r ≤ a by omega) (show q+s ≤ a by omega) hj.le t k
  simp only [minor,second,LinearMap.comp_apply,hp',hq',hj]
  exact he

end Pencils
