import Schaper.Layers
/-! # The antidiagonal test by reversal of the two axes -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
set_option autoImplicit false
noncomputable section
namespace Schaper

variable {l : List ℕ}

variable {p n a b c d : ℕ}

def revX (n : ℕ) : ZPoly n →ₐ[ℤ] ZPoly n :=
  aeval fun x => X (x.1.rev,x.2.rev)

lemma rev_keep {P : ZPoly n} (h : Depth p d P) :
    Multiple ((p:ℤ)^d) (MvPolynomial.map (Int.castRingHom ℂ) (revX n P)) := by
  have hg : Depth p d (revX n P) :=
    depth_iff.mpr ((depth_iff.mp h).aeval _ fun _ _ => Divided.X_pow (mem_univ _) _)
  intro M
  obtain ⟨z,hz⟩ := hg M
  rw [pair] at hz
  refine ⟨z,?_⟩
  rw [coeff_map,Int.coe_castRingHom]
  dsimp only
  exact_mod_cast hz

lemma rev_head (n j : ℕ) :
    MvPolynomial.map (Int.castRingHom ℂ) (revX n (headD n (n-j))) = tailDet n j := by
  rw [headD,dite_eq_left (Nat.sub_le n j),cut,AlgHom.map_det,RingHom.map_det,tailDet,subdet]
  conv_rhs => rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm (n:=n-j))]
  congr 1
  apply Matrix.ext
  intro i k
  have hr (x : Fin (n-j)) : (Fin.castLE (Nat.sub_le n j) x).rev = shift n j (Fin.revPerm x) := by
    apply Fin.ext
    simp [shift,Fin.rev];omega
  change (MvPolynomial.map (Int.castRingHom ℂ))
    (revX n (X (Fin.castLE (Nat.sub_le n j) i,Fin.castLE (Nat.sub_le n j) k))) =
    X (shift n j (Fin.revPerm i),shift n j (Fin.revPerm k))
  simp [revX,hr, -Fin.revPerm_apply]

lemma small_fac {x : ℕ} [hp : Fact p.Prime] (hx : x < p^2) :
    padicValNat p (x !) = x/p := by
  have hl : Nat.log p x < 2 := by
    by_cases he : x = 0
    · simp [he]
    exact Nat.log_lt_of_lt_pow he hx
  rw [padicValNat_factorial hl,sum_Ico_succ_top (by decide : 1 ≤ 1),
    Ico_self,sum_empty,zero_add,pow_one]

lemma antidiagonal (h : Bound p d (run a 5 ++ run b 4 ++ run c 3)) :
    (p:ℤ)^d ∣ (((a !)^5 * (b !)^4 * (c !)^3 : ℕ) : ℤ) := by
  let f : ℕ → ℕ := fun k => if k=0 then a else if k=1 then b else c
  have H := rev_keep (h 5)
  simp only [run,flag_append,flag_const,map_mul,map_pow] at H
  rw [show MvPolynomial.map (Int.castRingHom ℂ) (revX 5 (headD 5 5)) = _ from rev_head 5 0,
      show MvPolynomial.map (Int.castRingHom ℂ) (revX 5 (headD 5 4)) = _ from rev_head 5 1,
      show MvPolynomial.map (Int.castRingHom ℂ) (revX 5 (headD 5 3)) = _ from rev_head 5 2] at H
  have hh : Multiple ((p:ℤ)^d) (C (↑(1:ℕ) : ℂ) * residue 5 3 f) := by
    simpa [residue,prod_range_succ,f]
  have he := residual_factor hh
  simpa [fees,prod_range_succ,f] using he

theorem three_ceiling [hp : Fact p.Prime] (ha : a < p) (hb : b < p)
    (hc : p ≤ c) (hc' : c < 2*p) :
    ¬ Bound p 4 (run a 5 ++ run b 4 ++ run c 3) := by
  intro h
  have he : p^4 ∣ (a !)^5 * (b !)^4 * (c !)^3 := by exact_mod_cast antidiagonal h
  have hh := (padicValNat_dvd_iff_le (by positivity : (a !)^5 * (b !)^4 * (c !)^3 ≠ 0)).mp he
  have hv := hp.out.two_le
  have hsq : 2*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hv
  have h1 : c / p = 1 := (Nat.div_eq_of_lt_le (by omega) (by omega))
  rw [padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity),
      padicValNat.pow,padicValNat.pow,padicValNat.pow,small_fac (by omega),small_fac (by omega),
      small_fac (by omega),Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,h1] at hh
  omega

end Schaper
end
