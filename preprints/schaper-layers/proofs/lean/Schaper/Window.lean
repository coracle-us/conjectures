import Schaper.Triple
import Schaper.Adjacent
import Schaper.Question
/-! # Passing from the original windows to three runs -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

open SchaperQuestion
variable {p t a b c j : ℕ} {s w l : List ℕ}

lemma block_pos (h : Diagram l) (g : Block l w) (hw : t ∈ w) : 0 < t := by
  apply h.1
  obtain ⟨u,v,rfl⟩ := g
  simp [hw]
lemma Bound.block (h : Bound p t w) (g : Block l w) : Bound p t l := by
  obtain ⟨u,v,rfl⟩ := g
  exact h.back.extra

lemma max_part (h : 0 < w.length) : ∃ t ∈ w, ∀ x ∈ w, x ≤ t := by
  have he : w.toFinset.Nonempty := by simpa using (List.ne_nil_of_length_pos h)
  simpa using exists_max_image w.toFinset id he

lemma parts_two (ht : 2 ≤ t) (hu : ∀ x ∈ w, x ≤ t) (hv : ∀ x ∈ w, t ≤ x+1) :
    w.Perm (run (w.count t) t ++ run (w.count (t-1)) (t-1)) := by
  apply List.perm_iff_count.mpr
  intro x
  simp only [run,List.count_append,List.count_replicate,beq_iff_eq]
  split_ifs with h g
  · omega
  · simp [h]
  · subst x; simp
  · have hn : x ∉ w := fun hx => by have := hu x hx; have := hv x hx; omega
    simp [List.count_eq_zero.mpr hn]

lemma parts_three (ht : 3 ≤ t) (hu : ∀ x ∈ w, x ≤ t) (hv : ∀ x ∈ w, t ≤ x+2) :
    w.Perm (run (w.count t) t ++ run (w.count (t-1)) (t-1) ++ run (w.count (t-2)) (t-2)) := by
  apply List.perm_iff_count.mpr
  intro x
  simp only [run,List.count_append,List.count_replicate,beq_iff_eq]
  split_ifs with h g f
  all_goals try omega
  all_goals try subst x; simp
  have hn : x ∉ w := fun hx => by have := hu x hx; have := hv x hx; omega
  simp [List.count_eq_zero.mpr hn]

variable [hp : Fact p.Prime]
lemma short_window (hw : w.length = 2*p-1) (hs : Spread w 1)
    (hd : p ≤ (w.filter (fun k => 2 ≤ k)).length) : Bound p 2 w := by
  have hp' := hp.out.one_lt
  obtain ⟨t,ht,hm⟩ := max_part (w:=w) (by omega)
  have h2 : 2 ≤ t := by
    by_contra! h2
    have he : w.filter (fun k => 2 ≤ k) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi; simp only [List.mem_filter,decide_eq_true_eq] at hi
      have := hm i hi.1; omega
    rw [he,List.length_nil] at hd; omega
  have he := parts_two h2 hm (hs _ ht)
  have hg := he.length_eq
  simp only [List.length_append,run,List.length_replicate] at hg
  apply Bound.change _ he.symm
  by_cases ha : p ≤ w.count t
  · have g := (two_low ha (b:=w.count (t-1)) (by omega)).shift (t-2)
    simpa [run, show 2+(t-2)=t by omega,show 1+(t-2)=t-1 by omega] using g
  have h3 : 3 ≤ t := by
    by_contra! hh
    have hh' := (he.filter (fun k => 2 ≤ k)).length_eq
    rw [hh'] at hd
    simp [run,h2,show ¬ 2 ≤ t-1 by omega] at hd
    omega
  have g := (two_high (a:=w.count t) (b:=w.count (t-1)) (p:=p)
    (by omega) (by omega)).shift (t-3)
  simpa [run,show 3+(t-3)=t by omega,show 2+(t-3)=t-1 by omega] using g

lemma long_window (hw : w.length = 3*p-2) (hs : Spread w 2)
    (hd : 2*p-1 ≤ (w.filter (fun k => 2 ≤ k)).length)
    (hj : 3 ≤ j) (he : p ≤ w.count j) : Bound p 3 w := by
  have hp' := hp.out.one_lt
  have hmj := List.count_pos_iff.mp (show 0 < w.count j by omega)
  obtain ⟨t,ht,hm⟩ := max_part (w:=w) (by omega)
  have hu := hm j hmj
  have hv := hs _ ht _ hmj
  have h3 : 3 ≤ t := by omega
  have hg := parts_three h3 hm (hs _ ht)
  have hl := hg.length_eq
  simp only [List.length_append,run,List.length_replicate] at hl
  let a := w.count t
  let b := w.count (t-1)
  let c := w.count (t-2)
  have hsum : a+b+c+2=3*p := by dsimp [a,b,c];omega
  have hpos : t=3 → 2*p-1 ≤ a+b := by
    intro h
    have hh := (hg.filter (fun k => 2 ≤ k)).length_eq
    rw [hh] at hd
    simpa [run,List.filter_replicate,h,a,b] using hd
  have heq : (j=t ∧ p ≤ a) ∨ (j=t-1 ∧ p ≤ b) ∨ (j=t-2 ∧ p ≤ c) := by
    rcases show j=t ∨ j=t-1 ∨ j=t-2 by omega with e|e|e
    · exact Or.inl ⟨e,by subst j; exact he⟩
    · exact Or.inr (Or.inl ⟨e,by subst j; exact he⟩)
    · exact Or.inr (Or.inr ⟨e,by subst j; exact he⟩)
  apply Bound.change _ hg.symm
  change Bound p 3 (run a t ++ run b (t-1) ++ run c (t-2))
  by_cases ha : p ≤ a
  · by_cases hab : 2*(p-1) < a+b
    · have h := (triple_top (c:=c) ha hab (by omega)).shift (t-3)
      simpa [run,show 3+(t-3)=t by omega,show 2+(t-3)=t-1 by omega,
        show 1+(t-3)=t-2 by omega] using h
    · have h := (triple_ends ha (by omega) hsum).shift (t-4)
      simpa [run,show 4+(t-4)=t by omega,show 3+(t-4)=t-1 by omega,
        show 2+(t-4)=t-2 by omega] using h
  by_cases hb : p ≤ b
  · have h := (triple_mid (by omega) hb hsum).shift (t-4)
    simpa [run,show 4+(t-4)=t by omega,show 3+(t-4)=t-1 by omega,
      show 2+(t-4)=t-2 by omega] using h
  have h := (triple_bottom (by omega) (by omega) (by omega) hsum).shift (t-5)
  simpa [run,show 5+(t-5)=t by omega,show 4+(t-5)=t-1 by omega,
    show 3+(t-5)=t-2 by omega] using h

theorem windows (h : Diagram l) (hc : Criterion l p) (ho : 2 < p) : Bound p 3 l := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rcases hc with ⟨a,b,c,u,v,w,z,rfl⟩|⟨w,hw,hs,hd,k,u,v,z,e⟩|⟨k,hk,g⟩|⟨k,hk,g⟩|
    ⟨w,g,hw,hs,hd,k,hk,he⟩
  · have ha := constant (h.1 a (by simp [hp0])) (le_refl p)
    have hb := constant (h.1 b (by simp [hp0])) (le_refl p)
    have hc' := constant (h.1 c (by simp [hp0])) (le_refl p)
    exact (((ha.back.extra.append hb).extra).append hc').extra
  · have hg := short_window hw hs hd
    rcases e with rfl|rfl
    · have hj := constant (h.1 k (by simp [hp0])) (le_refl p)
      exact (hg.back.extra.append hj).extra
    · have hj := constant (h.1 k (by simp [hp0])) (le_refl p)
      exact (hj.back.extra.append hg).extra
  · apply Bound.block _ g
    simpa [run,show 2+(k-2)=k by omega] using (thick (p:=p)).shift (k-2)
  · apply Bound.block _ g
    simpa [run,show 3+(k-3)=k by omega,show 2+(k-3)=k-1 by omega] using
      (adjacent ho).shift (k-3)
  · exact (long_window hw hs hd hk he).block g

end Schaper
end

