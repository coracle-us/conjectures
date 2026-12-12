import ThresholdRotate

/-! # A single trace-one matrix for every cut and both exact thresholds -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace Bell.Threshold

open Bell.Gauge

abbrev Basis (n : ℕ) := Unit × (Fin n → Fin 2)

def cutAt {n : ℕ} (g h k : ℕ) (e : g+h+2=n) : Sections g h (Fin 2) ≃ Basis n :=
  (cut g h k).trans (Equiv.cast (congrArg Basis (show lengthOf g h = n by
    unfold lengthOf
    omega)))

theorem submatrix_eq {n : ℕ} (g h k : ℕ) (e : g+h+2=n) (t : ℝ) :
    (singleState n t).submatrix (cutAt g h k e) (cutAt g h k e) = pairState g h t := by
  have he : lengthOf g h = n := by unfold lengthOf; omega
  subst he
  exact aligned g h k t

def PairSeparable {n : ℕ} (g h k : ℕ) (e : g+h+2=n) (ρ : Full Unit (Fin n)) :=
  Separable (ρ.submatrix (cutAt g h k e) (cutAt g h k e))

def EveryPair {n : ℕ} (ρ : Full Unit (Fin n)) :=
  ∀ g h k : ℕ, ∀ e : g+h+2=n, PairSeparable g h k e ρ

theorem specified_pair {n g h : ℕ} (hn : 3 ≤ n) (e : g+h+2=n) (k : ℕ) (t : ℝ) :
    PairSeparable g h k e (singleState n t) ↔ |t| ≤ (N n:ℝ)/lambda g h := by
  rw [PairSeparable, submatrix_eq,pair_iff (by omega),e]

theorem simultaneous {m : ℕ} (hm : 0 < m) (t : ℝ) :
    EveryPair (singleState (m+2) t) ↔ |t| ≤ (N (m+2):ℝ)/baseline m := by
  rw [← all_pairs_iff hm]
  constructor
  · intro he g h e
    have hp := he g h 0 (by omega)
    rwa [PairSeparable,submatrix_eq] at hp
  · intro he g h k e
    rw [PairSeparable,submatrix_eq]
    exact he g h (by omega)

theorem single_psd {n : ℕ} {ρ : Full Unit (Fin n)} {g h k : ℕ} {e : g+h+2=n}
    (hp : PairSeparable g h k e ρ) : ρ.PosSemidef := by
  have ht := (Separable.psd hp).submatrix (cutAt g h k e).symm
  simpa [Matrix.submatrix_submatrix] using ht

theorem every_pair_signal {n : ℕ} (hn : 3 ≤ n) :
    let ρ := singleState n (3/2)
    ρ.trace = 1 ∧ ρ.PosSemidef ∧ ¬ Separable ρ ∧ EveryPair ρ := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
  dsimp only
  have he : EveryPair (singleState (m+2) (3/2)) :=
    (simultaneous (by omega) _).mpr ((all_pairs_iff (m := m) (by omega) _).mp (signal m (by omega)).2)
  exact ⟨single_trace _,single_psd (he m 0 0 rfl),(signal m (by omega)).1,he⟩

end Bell.Threshold
