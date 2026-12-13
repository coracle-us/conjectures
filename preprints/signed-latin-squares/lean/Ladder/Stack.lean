import Ladder.Layer
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open scoped Nat
variable {F : R →ₗ[K] K} {S T : Rates m}
variable [Fact p.Prime]
variable [CharP R p] [CharP K p] [PerfectRing K p]
variable [Infinite K]

def survives (p : ℕ) (F : R →ₗ[K] K) (Y : Mat m R) (d e : ℕ) :=
  ∃ (U V : Mat m K) (B : Grid m) (T : Rates m), U.det ≠ 0 ∧ V.det ≠ 0 ∧
    Ledger p d e B T ∧ F (value Y B * flag (act U Y V) T) ≠ 0

omit [Infinite K] [CharP R p] [CharP K p] [PerfectRing K p] [Fact p.Prime] in
lemma survives.weaken (h : survives p F Y d e) (hz : z ≤ e) : survives p F Y d z := by
  obtain ⟨U,V,B,T,hu,hv,hl,hF⟩ := h
  exact ⟨U,V,B,T,hu,hv,{hl with work := hz.trans hl.work},hF⟩

theorem build_step (hm : 0 < m) (ha : BestFee p F Y A)
    (ht : survives p (rootF p (mulF F (value Y (low p A)))) Y
      (area (high p A)) (fee p (high p A))) :
    survives p F Y (area A) (fee p A) := by
  obtain ⟨G,W,B,T,hg,hw,hl,hF⟩ := ht
  rw [root_iff,mulF_apply,mul_comm] at hF
  let w := value Y B * flag (act G Y W) T
  have hmass : Mass K p (area (high p A)) (fee p (high p A)) Y w := by
    have he := ((Mass.value K p Y B).mul (mass_flag (p:=p) Y G W T)).mono hl.work
    rwa [hl.deg] at he
  obtain ⟨H,J,C,hc,h⟩ := one_layer ha hmass hF
  let S := load m (p-1) (area (low p A))
  let P := mulF F (value Y (C+p • B))
  have hc' : P (flag (act H Y J) S * flag (act G Y W) T ^ p) ≠ 0 := by
    dsimp only [P,S,mulF_apply]
    rw [value_add,value_scale]
    rw [mul_pow] at h
    convert h using 2
    ring
  obtain ⟨U,V,hu,hv,hψ⟩ := sync _ _ _ _ _ hg hw (fun i => load_small i _) hc'
  have hsz := (count_load hm (area_le
    (fun i j => Nat.le_sub_one_of_lt (low_lt p A i j)))).2
  refine ⟨U,V,C+p • B,blend p S T,hu,hv,?_,by rw [flag_blend];exact hψ⟩
  have he := hl.step rfl hc hsz
  rw [←area_split,←fee_split] at he
  exact he

omit [Infinite K] [CharP R p] [CharP K p] [PerfectRing K p] [Fact p.Prime] in
lemma at_zero (p : ℕ) (ha : F (value Y A) ≠ 0) (hd : area A = 0) :
    survives p F Y (area A) (fee p A) := by
  have he : A = 0 := by
    funext i j
    exact Nat.eq_zero_of_le_zero ((cell_le A i j).trans_eq hd)
  subst A
  refine ⟨1,1,0,0,by simp,by simp,?_,?_⟩
  · constructor <;> simp [area,slots,size,paid,tailCost,regular]
  · simpa only [flag,Pi.zero_apply,pow_zero,prod_const_one,mul_one] using ha

theorem descend (hm : 0 < m) (ha : F (value Y A) ≠ 0) :
    survives p F Y (area A) (fee p A) := by
  generalize hd : area A = d
  induction d using Nat.strong_induction_on generalizing A F with
  | h d ih =>
    by_cases hz : d = 0
    · subst d
      exact at_zero p ha hz
    obtain ⟨B,hB,hb,hw⟩ := getMax p ha
    have hr := hb.trans hd
    have hg : area (high p B) < d := by
      have hh := area_split p B
      have := Nat.mul_le_mul_right (area (high p B)) (Fact.out : p.Prime).two_le
      omega
    let L := rootF p (mulF F (value Y (low p B)))
    have hl : L (value Y (high p B)) ≠ 0 := by
      rw [show L = rootF p (mulF F (value Y (low p B))) from rfl,root_iff,mulF_apply,←value_split]
      exact hB.1
    have hh := build_step hm hB (ih _ hg hl rfl)
    exact (hr ▸ hh : survives p F Y d (fee p B)).weaken hw

end Ladder
