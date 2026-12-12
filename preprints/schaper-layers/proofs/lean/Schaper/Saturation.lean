import Schaper.Lattice
import Schaper.ExactQuestion
/-! # A saturated integral Specht lattice and the first nonzero layer -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

lemma find_first {x : Ambient l} (hx : x ≠ 0) : ∃ u : Record l, LeastWord x u := by
  let S := univ.filter (fun v => x v ≠ 0)
  have hs : S.Nonempty := by
    by_contra hn
    exact hx (funext fun v => by
      change x v = 0
      by_contra hv
      exact hn ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
  obtain ⟨u,hu,hm⟩ := exists_min_image S toLex hs
  exact ⟨u,(mem_filter.mp hu).2,fun v hv => hm v (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩

theorem saturated (hd : Diagram l) (d : ℤ) (hd0 : d ≠ 0)
    {x : Ambient l} (hx : d • x ∈ specht l) : x ∈ specht l := by
  suffices H : ∀ S : Finset (Record l), ∀ y : Ambient l, d • y ∈ specht l →
      (∀ u v, y u ≠ 0 → toLex u ≤ toLex v → v ∈ S) → y ∈ specht l by
    exact H univ x hx (fun _ _ _ _ => mem_univ _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro y hy hS
    by_cases hz : y = 0
    · rw [hz]; exact (specht l).zero_mem
    obtain ⟨u,hu⟩ := find_first hz
    have hdu : LeastWord (d • y) u := by
      simpa [LeastWord,Pi.smul_apply,smul_eq_mul,hd0] using hu
    have ht := legal_support hy hdu.1
    have hb := first_ballot hd hy hdu
    let f := y u • columnSum (placed ht)
    have hf : f ∈ specht l := (specht l).smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
    have hw : d • (y-f) ∈ specht l := by
      rw [smul_sub]
      exact (specht l).sub_mem hy ((specht l).smul_mem d hf)
    have hs : y-f ∈ specht l := by
      refine ih _ (erase_ssubset (hS u u hu.1 le_rfl)) _ hw ?_
      intro v w hv hwv
      have hlt : toLex u < toLex v := by
        by_contra hn
        have h : toLex v ≤ toLex u := le_of_not_gt hn
        apply hv
        simp only [f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pivot ht hb h]
        split_ifs with e
        · rw [e,mul_one,sub_self]
        have h0 : y v = 0 := by
          by_contra hn
          exact e (congrArg ofLex (le_antisymm (hu.2 _ hn) h))
        rw [h0,mul_zero,sub_self]
      exact mem_erase.mpr ⟨fun h => (hlt.trans_le hwv).ne (congrArg toLex h.symm),
        hS u w hu.1 (hlt.le.trans hwv)⟩
    simpa using (specht l).add_mem hs hf

variable {p a : ℕ}

lemma different (hd : Diagram l) (hp : p ≠ 0) (ha : Bound p a l)
    (he : divisibleLayer l p (a+1) ≠ (specht l : Set (Ambient l))) :
    reduced l p a ≠ reduced l p (a+1) := by
  intro eq
  apply he
  ext x
  refine ⟨fun hh => hh.1, fun hx => ⟨hx,?_⟩⟩
  have hs : x ∈ divisibleLayer l p a := (layer ha).symm ▸ hx
  have hx' : (fun u => (x u : ZMod p)) ∈ reduced l p (a+1) :=
    eq ▸ (show (fun u => (x u : ZMod p)) ∈ reduced l p a from ⟨x,hs,rfl⟩)
  obtain ⟨z,hz,he⟩ := hx'
  have hdv : ∀ u, ∃ r : ℤ, x u - z u = (p:ℤ) * r := fun u =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun he u)
  choose w hw using hdv
  have hzw : x-z = (p:ℤ) • w := funext hw
  have hg : w ∈ divisibleLayer l p a := by
    rw [layer ha]
    apply saturated hd (p:ℤ) (by exact_mod_cast hp)
    rw [←hzw]
    exact (specht l).sub_mem hx hz.1
  intro y hy
  rw [show x = z+(p:ℤ) • w by rw [←hzw]; abel]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  apply dvd_add (hz.2 y hy)
  rw [pow_succ']
  exact mul_dvd_mul_left _ (hg.2 y hy)

end Schaper
end
