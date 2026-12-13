import Ladder.Integer
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
open MvPolynomial AlonTarsiConstants
open scoped Nat
variable {K R J : Type} [Field K] [CommRing R] [CommRing J]
variable {A B : Grid m} {S T : Rates m}
variable {c : ℤ} {D : Ex m}

lemma detect (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (h : ∀ D : Ex m, (p:ℤ)^z ∣ Rect.signed r D)
    (hf : ¬ (p:ℤ)^z.succ ∣ Rect.signed r D) :
    ∃ A : Grid m, area A = m*r ∧ signal K m r ((p:ℤ)^z) (value (vars m K) A) ≠ 0 := by
  have hs : (detX m ^ r).coeff D ≠ 0 := fun he => hf (by simp [Rect.signed,he])
  let A : Grid m := fun i j => D (i,j)
  have hd : tab A = D := by
    ext ⟨i,j⟩
    rfl
  refine ⟨A,?_,?_⟩
  · have he := Onset.signed_area D hs
    rw [Fintype.sum_prod_type] at he
    exact he
  rw [signal_val,hd,Ne,CharP.intCast_eq_zero_iff K p]
  exact fun he => hf (by
    rw [pow_succ]
    have hh := mul_dvd_mul_left ((p:ℤ)^z) he
    rwa [Int.mul_ediv_cancel' (h D)] at hh)

theorem packed_witness (p : ℕ) [Fact p.Prime] (hm : 0 < m)
    (h : ∀ D : Ex m, (p:ℤ)^z ∣ Rect.signed r D)
    (hf : ¬ (p:ℤ)^z.succ ∣ Rect.signed r D) :
    ∃ n : ℕ → ℕ, partialSum n m = r ∧ packed p m n ∧
      ¬ (p:ℤ)^z.succ ∣ (multiple r m n : ℤ) := by
  let K := AlgebraicClosure (ZMod p)
  have hp : (p:ℤ)^z ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨A,hA,hs⟩ := detect p K h hf
  have hr := descend (p:=p) hm hs
  rw [hA] at hr
  obtain ⟨B,T,hl,hw,ht,he⟩ := strip h hp hr
  have hT : slots T = r := le_antisymm (charge h hp hm B T he) (Nat.le_of_mul_le_mul_left hl hm)
  have hn : partialSum (bins T) m = r := (bins_slot T).trans hT
  refine ⟨bins T,hn,bins_pack hw,?_⟩
  rw [show multiple r m (bins T) = Rect.witness m m (bins T) from hn ▸ multiple_eq _ _]
  exact obstruction h hT (ht (by rw [hT])) he

lemma from_packed (p : ℕ) [Fact p.Prime] (hm : 0 < m) (z : ℕ)
    (hs : ∀ n : ℕ → ℕ, partialSum n m = r → packed p m n →
      (p:ℤ)^z ∣ (multiple r m n : ℤ)) :
    ∀ D : Ex m, (p:ℤ)^z ∣ Rect.signed r D := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hw := ih (fun n hn hc => (pow_dvd_pow _ (Nat.le_succ z)).trans (hs n hn hc))
    intro D
    by_contra! hf
    obtain ⟨n,hn,hc,hf⟩ := packed_witness p hm hw hf
    exact hf (hs n hn hc)

theorem all_packed : PackedExact := by
  intro r m p hp hm z
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h n hn _
    exact up h n hn
  intro h D
  rw [divided_eq]
  exact from_packed p hm z h D

theorem all_widths : Exact := by
  intro r m hm c
  constructor
  · exact up
  intro h D
  rw [←Int.natAbs_dvd_natAbs,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  have he : ((p:ℤ)^k).natAbs ∣ c.natAbs := by simpa using hd
  have hg := (all_packed r m p hp hm k).mpr (fun n hn _ =>
    (Int.natAbs_dvd_natAbs.mp he).trans (h n hn)) D
  simpa using Int.natAbs_dvd_natAbs.mpr hg

end Ladder
