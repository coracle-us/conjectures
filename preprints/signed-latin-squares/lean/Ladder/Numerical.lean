import Ladder.Cayley
import Ladder.Statement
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
open Rect

def bins (T : Rates m) : ℕ → ℕ
  | 0 => 0
  | j+1 => if h : j < m then T ⟨j,h⟩ else 0

lemma bins_slot (T : Rates m) : totalTo (bins T) (m+1) = slots T := by
  rw [totalTo,sum_range_succ',←Fin.sum_univ_eq_sum_range]
  simp [bins,slots]

lemma bins_pack (h : regular p T) : packed p m (bins T) := by
  refine ⟨rfl,?_⟩
  rintro a (_|j) hj hk hh
  · omega
  rw [bins,dite_eq_left hk] at hh
  have he : j < m := by omega
  rw [bins,dite_eq_left he]
  exact h ⟨j,he⟩ ⟨j+1,hk⟩ (show j < j+1 from Nat.lt_succ_self _) _ hh

lemma bins_fee (p : ℕ) [Fact p.Prime] (T : Rates m) :
    padicValNat p (fees m (m+1) (bins T)) = tailCost p T := by
  rw [val_fees,sum_range_succ',←Fin.sum_univ_eq_sum_range]
  simp [bins,tailCost]

lemma fact_fee (p : ℕ) [Fact p.Prime] (A : Grid m) :
    padicValNat p (mfact (tab A)) = fee p A := by
  rw [mfact,val_prod _ _ _ (fun _ => Nat.factorial_ne_zero _),Fintype.sum_prod_type]
  rfl

lemma bins_stack (T : Rates m) : stackP m m (bins T) = flag (vars m ℂ) T := by
  rw [stackP,←Fin.prod_univ_eq_prod_range,flag]
  apply prod_congr rfl
  intro i _
  rw [part_eq,bins,dite_eq_left i.isLt]

lemma fees_compat (m : ℕ) (n : ℕ → ℕ) :
    fees m (m+1) n = ∏ j ∈ range m, (n j)! ^ (m-j) := by
  simp [fees,prod_range_succ]

lemma partial_le (n : ℕ → ℕ) (j : ℕ) (hj : j < m) :
    totalTo n (j+1) ≤ totalTo n (m+1) := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  exact fun i _ _ => Nat.zero_le _

lemma multiple_eq (m : ℕ) (n : ℕ → ℕ) :
    multiple (partialSum n m) m n = witness m m n := by
  let b := ∏ j ∈ range m, (totalTo n (j+1)+j)!
  have hb : 0 < b := prod_pos fun _ _ => Nat.factorial_pos _
  have eq : (∏ j ∈ range m, (totalTo n (m+1)+j)!/(totalTo n (j+1)+j)!) =
      content n m := by
    apply Nat.eq_of_mul_eq_mul_right hb
    change _ * (∏ j ∈ range m, (totalTo n (j+1)+j)!) = _ * (∏ j ∈ range m, (totalTo n (j+1)+j)!)
    rw [content_factorial,←prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    apply Nat.div_mul_cancel
    exact Nat.factorial_dvd_factorial (Nat.add_le_add_right (partial_le n j (mem_range.mp hj)) j)
  rw [multiple,prod_mul_distrib,witness,fees_compat]
  exact (congrArg (fun u => (∏ j ∈ range m, (n j)! ^ (m-j)) * u) eq).trans (mul_comm _ _)

lemma divided_eq (r : ℕ) (D : Ex m) : divided r D = Rect.signed r D := by
  rw [divided,Rect.signed,mfact,Nat.cast_prod,Fintype.prod_prod_type]
  rfl

lemma up (h : ∀ D : Ex m, c ∣ divided r D) (n : ℕ → ℕ)
    (hn : partialSum n m = r) : c ∣ (multiple r m n : ℤ) := by
  subst r
  rw [multiple_eq]
  exact chain_multiple n m le_rfl c (fun D => by rw [←divided_eq];exact h D)

end Ladder
