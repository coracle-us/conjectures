import Summit.Sizes
/-! Burnside in the routing space and conjugacy in the acting group. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat
open MulAction

variable {G : Type} [Group G] [Fintype G]

lemma sum_classes (w : G → ℤ) (hw : ∀ g : G, ∀ z : ConjAct G, w (z • g) = w g)
    (m : ℤ) (hv : ∀ g ≠ 1, m ∣ copies g * w g) [DecidableEq G] :
    m ∣ ∑ g ∈ univ.erase (1:G), w g := by
  classical
  let f : G → Set G := orbit (ConjAct G)
  rw [← sum_fiberwise _ f]
  refine dvd_sum fun S _ => ?_
  let s := (univ.erase (1:G)).filter (fun g => f g = S)
  change m ∣ ∑ i ∈ s, w i
  by_cases hs : s.Nonempty
  · obtain ⟨g,hg⟩ := hs
    obtain ⟨hh,hf⟩ := mem_filter.mp hg
    have hn := (mem_erase.mp hh).1
    have hf' (x : G) : x ∈ s ↔ x ∈ f g := by
      rw [← orbit_eq_iff]
      simp only [s,mem_filter,mem_erase,mem_univ,and_true,show orbit (ConjAct G) g=S from hf]
      refine and_iff_right_of_imp ?_
      intro h e
      subst x
      apply hn
      have hx : g ∈ orbit (ConjAct G) (1:G) := orbit_eq_iff.mp (hf.trans h.symm)
      obtain ⟨z,hz⟩ := mem_orbit_iff.mp hx
      simpa [ConjAct.smul_def] using hz.symm
    have hsize : s.card = copies g := by
      have hfg : (s : Set G) = f g := Set.ext hf'
      rw [copies, show orbit (ConjAct G) g = (s : Set G) from hfg.symm]
      simp
    have he : (∑ x ∈ s, w x) = s.card * w g := by
      calc
        _ = ∑ _x ∈ s, w g := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨z,rfl⟩ := mem_orbit_iff.mp ((hf' x).mp hx)
          exact hw g z
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    rw [he,hsize]
    exact hv g hn
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact dvd_zero _

variable {V : Type} [Fintype V] [DecidableEq V]

open Rotation (arcs Arc term term_congr arcs_mul fixedSum total_fixed)
def shift (ff : G →* Perm V) (g : Additive G) : Perm (Perm (Arc V)) :=
  (arcs (ff g.toMul)).permCongr

set_option maxHeartbeats 800000 in
lemma total (ff : G →* Perm V) :
    (Nat.card G : ℤ[X]) ∣ ∑ g : G, fixed (ff g) := by
  classical
  have law (d f : Additive G) (x : Perm (Arc V)) :
      shift ff (d+f) x = shift ff d (shift ff f x) := by
    simp only [shift,show (d+f).toMul=d.toMul*f.toMul from rfl,map_mul,arcs_mul,Equiv.permCongr_eq_mul,
      mul_inv_rev,mul_assoc]
  have unit (x : Perm (Arc V)) : shift ff (0:Additive G) x = x := by
    simp [shift,Equiv.permCongr_eq_mul]
  let I := Ideal.span {(Nat.card G:ℤ[X])}
  have v (x : Perm (Arc V)) : ∑ d, term (shift ff d x) ∈ I := by
    simp only [shift,term_congr,sum_const,card_univ,nsmul_eq_mul]
    rw [Ideal.mem_span_singleton,Nat.card_eq_fintype_card,Fintype.card_congr (Additive.toMul (α:=G))]
    exact dvd_mul_right _ _
  have ht := total_fixed univ (fun d x => shift ff d x) law unit (fun _ _ _ => mem_univ _)
    term I (fun x _ => v x)
  have eq (d : Additive G) :
      fixedSum univ (fun r x => shift ff r x) term d = fixed (ff d.toMul) := by
    unfold fixedSum fixed
    refine sum_congr rfl fun x _ => ?_
    have e : shift ff d x = x ↔ Commute (arcs (ff d.toMul)) x := by
      rw [shift,Equiv.permCongr_eq_mul,mul_inv_eq_iff_eq_mul]
      rfl
    split_ifs with h h' h'
    · rfl
    · exact (h' (e.mp h)).elim
    · exact (h (e.mpr h')).elim
    · rfl
  simp_rw [eq] at ht
  rw [← Equiv.sum_comp (Additive.toMul (α:=G))]
  exact Ideal.mem_span_singleton.mp ht

lemma fixed_one (V : Type) [Fintype V] [DecidableEq V] :
    fixed (1 : Perm V) = circuitPolyStar (Fintype.card V) := by
  rw [← Rotation.poly_fin, Rotation.poly_congr (Fintype.equivFin V)]
  simp [Rotation.poly,fixed,Commute,SemiconjBy]

omit [Fintype G] in
lemma fixed_smul (ff : G →* Perm V) (g : G) (z : ConjAct G) :
    fixed (ff (z • g)) = fixed (ff g) := by
  apply Rotation.fixed_congr (ff (ConjAct.ofConjAct z))
  simp [ConjAct.smul_def]

end Summit
