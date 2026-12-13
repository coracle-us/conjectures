import Tilt.ContentLeading
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


lemma no_extra (hp : p.Prime) (hr : 0<r) : ¬ rung ((p:ℤ)*(baseGcd t r)^(m+1)) t r (m+1) := by
  intro h
  let g := baseGcd t r
  have hg : good g t r := gcd_good
  obtain ⟨j,lo,up,hb,hgood⟩ := first_unit hp hr (t:=t) rfl
  obtain ⟨I,_,_,x,n,hx⟩ := witness t j
  have hg' : good g t j := fun i hi hj => hg i hi (hj.trans up)
  have hd := constant_forced n lo hg' hgood x hx (descend h up)
  obtain ⟨b,hk⟩ := hg j lo up
  rw [hk,mul_pow,mul_comm p] at hd
  have hpos : 0<g := gcd_pos hr
  have hpb := hp.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (pow_pos hpos _) hd)
  apply hb
  rw [hk,mul_comm p]
  exact mul_dvd_mul_left g hpb

lemma lcm_rung {a : ℕ} {D : ℤ} (ha : rung (a:ℤ) t r m) (h : rung D t r m) :
    rung ((Nat.lcm a D.natAbs:ℕ):ℤ) t r m := by
  intro I _ _ n F x hx
  exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp (ha I n F x hx))
    (Int.natAbs_dvd_natAbs.mpr (h I n F x hx)))

lemma upper_content {D : ℤ} (hr : 0<r) (h : rung D t r m) :
    D ∣ (baseGcd t r:ℤ)^m := by
  cases m with
  | zero => simpa using start_unit hr h
  | succ m =>
    let U := (baseGcd t r)^(m+1)
    have hu : rung (U:ℤ) t r (m+1) := by simpa [U] using lower_content (m:=m+1) (t:=t) (r:=r) gcd_good
    have hl := lcm_rung hu h
    obtain ⟨q,hq⟩ := Nat.dvd_lcm_left U D.natAbs
    by_cases hq1 : q=1
    · rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]
      have hs := Nat.dvd_lcm_right U D.natAbs
      rwa [hq,hq1,mul_one] at hs
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hq1
    exfalso
    apply no_extra (m:=m) (t:=t) hp hr
    intro I f dec n F x hx
    refine dvd_trans ?_ (hl I n F x hx)
    rw [hq,mul_comm U]
    change (p:ℤ)*(baseGcd t r:ℤ)^(m+1) ∣ ↑(q*(baseGcd t r)^(m+1))
    exact_mod_cast mul_dvd_mul_right hd _

theorem exact_content : contentQuestion := by
  intro t r m hr D
  exact ⟨upper_content hr,fun h I f dec n F x hx =>
    dvd_trans h (lower_content gcd_good I n F x hx)⟩
end Tilt.Kneser

