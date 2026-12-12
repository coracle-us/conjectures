import Schaper.Layers
/-! # Three successive lengths including the unresolved family -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {p a b c n : ℕ} [hp : Fact p.Prime]

lemma mixed23 (hb : p ≤ b) (hg : 2*(p-1)<a+b) :
    Depth p 2 (headD n 3^a * headD n 2^b) := by
  simpa [run] using two_high hb hg n

lemma mixed12 (ha : p ≤ a) (hg : 2*(p-1)<a+b) :
    Depth p 2 (headD n 2^a * headD n 1^b) := by
  simpa [run] using two_low ha hg n

lemma triple_top (ha : p ≤ a) (hb : 2*(p-1)<a+b) (hs : 3*(p-1)<a+b+c) :
    Bound p 3 (run a 3 ++ run b 2 ++ run c 1) := by
  let xs := run a 2 ++ run b 1 ++ run c 0
  have H : Depth p 2 (flag 2 xs) := by
    simp only [xs,run,flag_append,flag_const]
    exact (mixed12 ha hb).left _
  have e := deepen_at (k:=3) (xs:=xs) (by simp [xs,run];omega) (by decide)
    (by simpa [xs,run,add_assoc] using hs) H (test_small (by decide) _)
  simpa [xs,run] using e

lemma triple_mid (ha : a < p) (hb : p ≤ b) (hs : a+b+c+2 = 3*p) :
    Bound p 3 (run a 4 ++ run b 3 ++ run c 2) := by
  let xs := run a 3 ++ run b 2 ++ run c 1
  have hp' := hp.out.one_lt
  have G : Depth p 2 (headD 3 2^b * headD 3 1^c) := mixed12 hb (by omega)
  have H : Depth p 2 (flag 3 xs) := by
    simp only [xs,run,flag_append,flag_const,mul_assoc]
    exact G.right _
  have T : Test p 3 3 (flag 3 xs) := by
    intro v u
    apply op_full
    simp only [xs,run,flag_append,flag_const]
    cases a with
    | zero =>
      rw [pow_zero,one_mul]
      have hh := full_formula (((semi_head (by decide : 2 ≤ 3)).pow b).mul
        ((semi_head (by decide : 1 ≤ 3)).pow c))
      have he : eigen (b • wt 3 2 + c • wt 3 1) id = 0 := by
        norm_num [eigen,Fin.prod_univ_succ,wt]
      rw [he,map_zero,zero_mul] at hh
      rw [(mul_eq_zero.mp hh).resolve_left (full_ne _)]
      exact depth_zero _ _ _
    | succ a =>
      rw [pow_succ',mul_assoc (headD 3 3),mul_assoc (headD 3 3),full_three]
      apply Depth.factor
      · rw [mul_assoc]; exact G.right _
      · apply dvd_mul_of_dvd_left; apply dvd_mul_of_dvd_left; exact ⟨3, by omega⟩
  have e := deepen_at (k:=3) (xs:=xs) (by simp [xs,run];omega) (by decide)
    (by simp [xs,run];omega) H T
  simpa [xs,run] using e

local notation "D₄" => headD 4 4
local notation "D₃" => headD 4 3
local notation "D₂" => headD 4 2

lemma last_term (ha : a+1 < p) (hc : p ≤ c) (hs : a+1+b+c+2 = 3*p)
    (i j : Fin 4) :
    Depth p 2 (C ((((a:ℤ)+1)+b+c)+1-(a+1)) * (raise i j (D₃^b) * (D₄^a * D₂^c))) := by
  have hp' := hp.out.one_lt
  by_cases eq : a+1 = p-1
  · have g := (once (n:=4) (by decide : 1 ≤ 2) hc).right (D₄^a)
    exact Depth.factor (g.right _) ⟨2, by omega⟩
  cases b with
  | zero =>
    have e : raise i j (1 : ZPoly 4) = 0 := by simp [raise]
    rw [pow_zero,e,zero_mul,mul_zero]; exact depth_zero _ _ _
  | succ b =>
    apply Depth.right
    apply Depth.up_power
    rw [mul_left_comm]
    exact (mixed23 hc (by omega)).right _

lemma third_test (ha : a+1 < p) (hc : p ≤ c) (hs : a+1+b+c+2 = 3*p) :
    Test p 3 3 (D₄^(a+1) * D₃^b * D₂^c) := by
  have hp' := hp.out.one_lt
  have G : Depth p 2 (D₃^b * (D₄^a * D₂^c)) := by
    rw [mul_left_comm]; exact (mixed23 hc (by omega)).right _
  intro v u
  apply op_co
  intro i j
  rw [pow_succ',mul_assoc D₄,mul_assoc D₄,mul_assoc (D₄^a),mul_left_comm (D₄^a),signed_third]
  apply Depth.factor
  · exact (((G.right _).right _).sub ((G.up i j).right _)).sub (last_term ha hc hs i j)
  · exact ⟨3,by omega⟩

theorem triple_bottom (ha : a < p) (hb : b < p) (hc : p ≤ c) (hs : a+b+c+2 = 3*p) :
    Bound p 3 (run a 5 ++ run b 4 ++ run c 3) := by
  have hp' := hp.out.one_lt
  cases a with
  | zero => simpa [run] using triple_mid (c:=0) hb hc (by omega)
  | succ a =>
    let xs := run (a+1) 4 ++ run b 3 ++ run c 2
    have H : Depth p 2 (flag 4 xs) := by
      simp only [xs,run,flag_append,flag_const,mul_assoc]
      exact (mixed23 hc (by omega)).right _
    have T : Test p 3 3 (flag 4 xs) := by
      simp only [xs,run,flag_append,flag_const]; exact third_test ha hc hs
    have e := deepen_at (k:=3) (xs:=xs) (by simp [xs,run];omega) (by decide)
      (by simp [xs,run];omega) H T
    simpa [xs,run] using e

lemma triple_ends (ha : p ≤ a) (hc : p ≤ c) (hs : a+b+c+2=3*p) :
    Bound p 3 (run a 4 ++ run b 3 ++ run c 2) := by
  let xs := run a 3 ++ run b 2 ++ run c 1
  have hp' := hp.out.one_lt
  have G : Depth p 1 (headD 3 1 ^ c) := once (by decide) hc
  have H : Depth p 2 (flag 3 xs) := by
    simp only [xs,run,flag_append,flag_const]
    exact ((once (by decide : 1 ≤ 3) ha).left _).mul G
  have T : Test p 3 3 (flag 3 xs) := by
    intro v u
    apply op_full
    simp only [xs,run,flag_append,flag_const]
    cases a with
    | zero => omega
    | succ a =>
      rw [pow_succ',mul_assoc (headD 3 3),mul_assoc (headD 3 3),full_three]
      by_cases he : a+1=p
      · rw [map_mul,mul_assoc]
        apply Depth.factor
        · exact (G.right _).factor (show (p:ℤ) ∣ (a:ℤ)+1 from ⟨1,by omega⟩)
        · apply dvd_mul_of_dvd_left; exact ⟨3,by omega⟩
      · apply Depth.factor
        · exact ((once (by decide : 1 ≤ 3) (show p ≤ a by omega)).left _).mul G
        · apply dvd_mul_of_dvd_left; apply dvd_mul_of_dvd_left; exact ⟨3,by omega⟩
  have e := deepen_at (k:=3) (xs:=xs) (by simp [xs,run];omega) (by decide)
    (by simp [xs,run];omega) H T
  simpa [xs,run] using e

end Schaper
end
