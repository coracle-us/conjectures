import Ladder.Assembly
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

def BestFee (p : ℕ) (F : R →ₗ[K] K) (Y : Mat m R) (A : Grid m) :=
  F (value Y A) ≠ 0 ∧ ∀ B : Grid m, F (value Y B) ≠ 0 → area B = area A → fee p B ≤ fee p A

omit [CharP R p] [CharP K p] [PerfectRing K p] [Fact p.Prime] in
lemma getMax (p : ℕ) (hh : F (value Y A) ≠ 0) :
    ∃ B : Grid m, BestFee p F Y B ∧ area B = area A ∧ fee p A ≤ fee p B := by
  classical
  let T := (Fintype.piFinset (fun _ : Fin m =>
    Fintype.piFinset (fun _ : Fin m => range (area A + 1)))).filter
      (fun B => F (value Y B) ≠ 0 ∧ area B = area A)
  have ht (B : Grid m) : B ∈ T ↔ F (value Y B) ≠ 0 ∧ area B = area A := by
    refine ⟨fun hb => (mem_filter.mp hb).2,fun hb => mem_filter.mpr ⟨?_,hb⟩⟩
    simp only [Fintype.mem_piFinset,mem_range]
    intro i j
    have := cell_le B i j
    omega
  obtain ⟨B,hb,hmax⟩ := exists_max_image T (fee p) ⟨A,(ht _).mpr ⟨hh,rfl⟩⟩
  obtain ⟨hF,he⟩ := (ht B).mp hb
  exact ⟨B,⟨hF,fun C hc hz => hmax C ((ht C).mpr ⟨hc,hz.trans he⟩)⟩,he,
    hmax _ ((ht _).mpr ⟨hh,rfl⟩)⟩

theorem no_carry (ha : BestFee p F Y A) (hm : Mass K p (area (high p A)) (fee p (high p A)) Y w)
    {C : Grid m} (hc : Live (mulF F (w^p)) Y C) (hd : area C = area (low p A)) :
    ∀ i j, C i j < p := by
  obtain ⟨U,V,hu⟩ := hc
  have hh := hm.frob.mul (mass_act (p:=p) Y U V C)
  obtain ⟨B,hB,hf,hh⟩ := hh F hu
  rw [hd,add_comm,←area_split] at hB
  have hg := ha.2 _ hh hB
  rw [fee_split p A] at hg
  intro i j
  by_contra! he
  have := fee_strict p C he
  omega

variable [Infinite K]

theorem one_layer (ha : BestFee p F Y A) (hm : Mass K p (area (high p A)) (fee p (high p A)) Y w)
    (hf : F (w^p * value Y (low p A)) ≠ 0) :
    let S := load m (p-1) (area (low p A))
    ∃ H B : Mat m K, ∃ C : Grid m, area C + size S = area (low p A) ∧
      F (w^p * (flag (act H Y B) S * value Y C)) ≠ 0 := by
  have hl : Live (mulF F (w^p)) Y (low p A) :=
    ⟨1,1,by rw [act_id];exact hf⟩
  obtain ⟨L,hL,hA⟩ := get_best hl (fun C hc hd => no_carry ha hm hc hd)
  obtain ⟨H,B,D,hD,h⟩ := extract hL
  rw [hA] at hD h
  let S := load m (p-1) (area (low p A))
  have ht : mulF (mulF F (w^p)) (flag (act H Y B) S) (value (act H Y B) D) ≠ 0 := h
  obtain ⟨C,hC,_,hz⟩ := mass_act (p:=p) Y H B D _ ht
  exact ⟨H,B,C,by rw [hC,hD],hz⟩

end Ladder
