import Schaper.Reverse
import Schaper.Merge
/-! # The two-step content test at width three -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

variable {p r a b c : ℕ} [hp : Fact p.Prime]

def cuts (p i : ℕ) := if i=0 then p else p-1

lemma cuts_total (hs : r+2=3*p) : totalTo (cuts p) 3 = r := by
  have := hp.out.one_lt
  simp [totalTo,cuts,sum_range_succ]
  omega

lemma witness_three (ho : 2 < p) (hs : r+2=3*p) :
    padicValNat p (witness 3 2 (cuts p)) = 4 := by
  have he := cuts_total hs
  have h1 : totalTo (cuts p) 1 = p := by simp [totalTo,cuts]
  have h2 : totalTo (cuts p) 2 + 1 = 2*p := by simp [totalTo,cuts,sum_range_succ];omega
  have hc := val_content p (cuts p) 2
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,Nat.add_zero,h1,h2,he] at hc
  rw [witness,padicValNat.mul (content_ne _ _) (fees_ne _ _ _),val_fees]
  simp only [sum_range_succ,range_zero,sum_empty,zero_add]
  have hsq : 3*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p ho
  have hfa : padicValNat p (p !) = 1 := by
    rw [small_fac (by omega),Nat.div_self (by omega)]
  have hfb : padicValNat p ((p-1) !) = 0 := by
    rw [small_fac (by omega),Nat.div_eq_of_lt (by omega)]
  have hfc : padicValNat p ((2*p) !) = 2 := by
    rw [small_fac (by omega)]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hfd : padicValNat p (r !) = 2 := by
    rw [small_fac (by omega)]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hfe : padicValNat p ((r+1) !) = 2 := by
    rw [small_fac (by omega)]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hfa,hfc,hfd,hfe] at hc
  simp [cuts,hfa,hfb];omega

lemma three_rows (ho : 2 < p) (hs : r+2=3*p) : ¬ Bound p 5 (run r 3) := by
  intro h
  have hg := h 3
  rw [run,flag_const,head_full] at hg
  obtain ⟨M,hM⟩ := upper p 3 2 (cuts p) (by decide)
  rw [witness_three ho hs,cuts_total hs] at hM
  exact hM (hg M)

lemma same_run (a b k : ℕ) : run a k ++ run b k = run (a+b) k := by
  simp only [run,List.replicate_add]

theorem four_ceiling (ho : 2 < p) (hs : a+b+c+2=3*p) (hc : 2*p ≤ c) :
    ¬ Bound p 5 (run a 5 ++ run b 4 ++ run c 3) := by
  intro h
  rw [List.append_assoc] at h
  have h1 := merge_run (a:=a) (m:=4) (l:=run b 4 ++ run c 3)
    (by simp [run];omega) (by omega) h
  rw [←List.append_assoc,same_run] at h1
  have h2 := merge_run (a:=a+b) (m:=3) (l:=run c 3)
    (by simp [run]) (by omega) h1
  rw [same_run] at h2
  exact three_rows ho hs h2

end Schaper
end

