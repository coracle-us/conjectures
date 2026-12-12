import Schaper.Triple
/-! # The fourth power at the second threshold -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

variable {p a b c n : ℕ} [hp : Fact p.Prime]

lemma extend_thick (hc : 2*p ≤ c) : Depth p 3 (headD n 2 ^ c) := by
  have h : Depth p 3 (headD n 2 ^ (2*p)) := by simpa [run] using thick (p:=p) n
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [pow_add]
  exact h.left _

lemma bottom4_zero (hc : 2*p ≤ c) (hs : b+c+2 = 3*p) :
    Bound p 4 (run b 4 ++ run c 3) := by
  let xs := run b 3 ++ run c 2
  have H : Depth p 3 (flag 3 xs) := by
    simp only [xs,run,flag_append,flag_const]
    exact (extend_thick hc).right _
  have T : Test p 4 3 (flag 3 xs) := by
    intro v u
    apply op_full
    simp only [xs,run,flag_append,flag_const]
    cases b with
    | zero =>
      rw [pow_zero,one_mul]
      have hh := full_formula ((semi_head (by decide : 2 ≤ 3)).pow c)
      have he : eigen (c • wt 3 2) id = 0 := by
        norm_num [eigen,Fin.prod_univ_succ,wt]
      rw [he,map_zero,zero_mul] at hh
      rw [(mul_eq_zero.mp hh).resolve_left (full_ne _)]
      exact depth_zero _ _ _
    | succ b =>
      rw [pow_succ',mul_assoc (headD 3 3)]
      have hh := full_three b c 0
      rw [pow_zero,mul_one] at hh
      rw [hh]
      apply Depth.factor
      · exact (extend_thick hc).right _
      · apply dvd_mul_of_dvd_left; apply dvd_mul_of_dvd_left; exact ⟨3, by omega⟩
  have hp' := hp.out.one_lt
  have e := deepen_at (k:=3) (xs:=xs) (by simp [xs,run];omega) (by decide)
    (by simp [xs,run];omega) H T
  simpa [xs,run] using e

local notation "D₄" => headD 4 4
local notation "D₃" => headD 4 3
local notation "D₂" => headD 4 2

lemma fourth_test (hc : 2*p ≤ c) (hs : a+1+b+c+2 = 3*p) :
    Test p 4 3 (D₄^(a+1) * D₃^b * D₂^c) := by
  have J : Depth p 3 (D₄^a * D₂^c) := (extend_thick hc).right _
  have G : Depth p 3 (D₃^b * (D₄^a * D₂^c)) := J.right _
  intro v u
  apply op_co
  intro i j
  rw [pow_succ',mul_assoc D₄,mul_assoc D₄,mul_assoc (D₄^a),mul_left_comm (D₄^a),signed_third]
  apply Depth.factor
  · exact (((G.right _).right _).sub ((G.up i j).right _)).sub ((J.right _).right _)
  · exact ⟨3,by omega⟩

theorem bottom4 (hc : 2*p ≤ c) (hs : a+b+c+2 = 3*p) :
    Bound p 4 (run a 5 ++ run b 4 ++ run c 3) := by
  have hp' := hp.out.one_lt
  cases a with
  | zero => simpa [run] using bottom4_zero (b:=b) hc (by omega)
  | succ a =>
    let xs := run (a+1) 4 ++ run b 3 ++ run c 2
    have H : Depth p 3 (flag 4 xs) := by
      simp only [xs,run,flag_append,flag_const]
      exact (extend_thick hc).right _
    have T : Test p 4 3 (flag 4 xs) := by
      simp only [xs,run,flag_append,flag_const]; exact fourth_test hc hs
    have e := deepen_at (k:=3) (xs:=xs) (by simp [xs,run];omega) (by decide)
      (by simp [xs,run];omega) H T
    simpa [xs,run] using e

end Schaper
end
