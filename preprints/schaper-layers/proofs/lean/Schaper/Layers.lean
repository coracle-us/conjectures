import Schaper.Minors
/-! # Two consecutive lengths -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {p a b c n k t : ℕ}
abbrev run (a i : ℕ) := List.replicate a i
lemma Bound.append {u v : List ℕ} (h : Bound p a u) (g : Bound p b v) :
    Bound p (a+b) (u++v) := by
  intro n; rw [flag_append]; exact (h n).mul (g n)
lemma Bound.shift {u : List ℕ} (h : Bound p a u) (l : ℕ) :
    Bound p a (u.map (·+l)) := by
  induction l with
  | zero => simpa
  | succ l ih => have g := ih.up; rw [List.map_map] at g; exact g
lemma Bound.extra {u v : List ℕ} (h : Bound p a u) : Bound p a (u++v) :=
  fun n => by rw [flag_append]; exact (h n).left _
lemma Bound.back {u v : List ℕ} (h : Bound p a u) : Bound p a (v++u) :=
  fun n => by rw [flag_append]; exact (h n).right _
lemma Bound.change {u v : List ℕ} (h : Bound p a u) (g : u.Perm v) : Bound p a v :=
  fun n => by rw [←flag_perm n g]; exact h n

lemma deepen_at {xs : List ℕ} [Fact p.Prime] (hl : ∀ j ∈ xs, j ≤ n) (hk : 1 ≤ k)
    (hs : k*(p-1) < xs.length) (h : Depth p a (flag n xs)) (H : Test p (a+1) k (flag n xs)) :
    Bound p (a+1) (xs.map Nat.succ) := by
  refine Bound.of_at (n:=n+1) ?_ (deepen hk hs h H)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact Nat.succ_le_succ (hl _ hi)

variable [hp : Fact p.Prime]
lemma once1 (h : p ≤ a) : Depth p 1 (headD 1 1 ^ a) := by
  rw [head_one,depth_iff,pow_one]
  exact (Divided.X_pow (mem_univ _) a).of_dvd (by exact_mod_cast Nat.dvd_factorial hp.out.pos h)

lemma twice1 : Depth p 2 (headD 1 1 ^ (2*p)) := by
  rw [head_one,depth_iff,two_mul,pow_two]
  refine (Divided.X_pow (mem_univ _) _).of_dvd ?_
  exact_mod_cast (mul_dvd_mul (Nat.dvd_factorial hp.out.pos (le_refl p))
    (Nat.dvd_factorial hp.out.pos (le_refl p))).trans (Nat.factorial_mul_factorial_dvd_factorial_add p p)

lemma constant (hk : 1 ≤ k) (ha : p ≤ a) : Bound p 1 (run a k) := by
  have h : Bound p 1 (run a 1) := by
    apply Bound.of_at (n:=1)
    · simp [run]
    simpa [run] using once1 ha
  simpa [run,show 1+(k-1)=k by omega] using h.shift (k-1)

lemma once (hk : 1 ≤ k) (ha : p ≤ a) : Depth p 1 (headD n k ^ a) := by
  simpa [run] using constant hk ha n

lemma two_low (ha : p ≤ a) (hs : 2*(p-1) < a+b) :
    Bound p 2 (run a 2 ++ run b 1) := by
  let xs := run a 1 ++ run b 0
  have H : Depth p 1 (flag 1 xs) := by
    simp [xs,run,head_zero]; exact once1 ha
  have e := deepen_at (k:=2) (xs:=xs) (by simp [xs,run];omega) (by decide)
    (by simpa [xs,run] using hs) H (test_small (by decide) _)
  simpa [xs,run] using e

lemma two_high' (hb : p ≤ b) (hs : a+b+1 = 2*p) :
    Bound p 2 (run a 3 ++ run b 2) := by
  let xs := run a 2 ++ run b 1
  have H : Depth p 1 (flag 2 xs) := by
    simp only [xs,run,flag_append,flag_const]; exact (once (by decide : 1 ≤ 1) hb).right _
  have T : Test p 2 2 (flag 2 xs) := by
    intro v u
    apply op_full
    simp only [xs,run,flag_append,flag_const]
    cases a with
    | zero =>
      rw [pow_zero,one_mul]
      have h := full_formula ((semi_head (by decide : 1 ≤ 2)).pow b)
      have he : eigen (b • wt 2 1) id = 0 := by norm_num [eigen,Fin.prod_univ_succ,wt]
      rw [he,map_zero,zero_mul] at h
      rw [(mul_eq_zero.mp h).resolve_left (full_ne _)]
      exact depth_zero _ _ _
    | succ a =>
      rw [pow_succ',mul_assoc,full_two]
      apply Depth.factor ((once (by decide : 1 ≤ 1) hb).right _)
      apply dvd_mul_of_dvd_left
      exact ⟨2, by omega⟩
  have hp' := hp.out.pos
  have e := deepen_at (k:=2) (xs:=xs) (by simp [xs,run];omega) (by decide)
    (by simp [xs,run]; omega) H T
  simpa [xs,run] using e

lemma two_high (hb : p ≤ b) (hs : 2*(p-1) < a+b) :
    Bound p 2 (run a 3 ++ run b 2) := by
  by_cases h : 2*(p-1) < b
  · have ht := two_low (a:=b) (b:=0) hb (by omega)
    have hu : Bound p 2 (run b 2) := by simpa [run] using ht
    exact hu.back
  have hp' := hp.out.pos
  let r := 2*p-1-b
  have hr : a = a-r+r := by dsimp [r]; omega
  rw [hr,run,List.replicate_add,List.append_assoc]
  exact (two_high' (a:=r) hb (by dsimp [r];omega)).back

lemma thick : Bound p 3 (run (2*p) 2) := by
  have hp' := hp.out.pos
  have H : Depth p 2 (flag 1 (run (2*p) 1)) := by simpa [run] using (twice1 (p:=p))
  have e := deepen_at (k:=2) (by simp [run]) (by decide)
    (by simp [run];omega) H (test_small (by decide) _)
  simpa [run] using e
end Schaper
end
