import PlusFour.Pairs

/-!
# Why the forced tokens do not affect the final sign

Give the forced odd token in row v a key below every free key and
strictly decreasing in v. It is first in its own row. Each earlier
row contributes its entire number of odd tokens to the inversion count
of this key. The parities of these row sizes agree on the two sides.
-/

set_option autoImplicit false
namespace PlusFour
open AlonTarsiOrders Finset

variable {N : ℕ}

def pack (u : Fin N → List ℕ) : List ℕ := (List.ofFn u).flatten

def flag (b : Bool) (x : ℕ) : List ℕ := if b then [x] else []

def keyed (K : ℕ) (b : Fin N → Bool) (u : Fin N → List ℕ) : List ℕ :=
  pack fun v => flag (b v) (N-1-v.val) ++ (u v).map (K+·)

def nFlags (b : Fin N → Bool) : ℕ := ∑ v, (b v).toNat

lemma pack_succ (u : Fin (N+1) → List ℕ) :
    pack u = u 0 ++ pack (fun v : Fin N => u v.succ) := by
  simp [pack, List.ofFn_succ]

lemma keyed_succ (K : ℕ) (b : Fin (N+1) → Bool) (u : Fin (N+1) → List ℕ) :
    keyed K b u = (flag (b 0) N ++ (u 0).map (K+·)) ++
      keyed K (fun v : Fin N => b v.succ) (fun v => u v.succ) := by
  unfold keyed
  rw [pack_succ]
  simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.sub_sub, add_comm 1]

lemma count_keyed (K : ℕ) (b : Fin N → Bool) (u : Fin N → List ℕ) (x : ℕ)
    (hx : N ≤ x) :
    (keyed K b u).countP (fun y => y < x) =
      nFlags b + ((pack u).map (K+·)).countP (fun y => y < x) := by
  induction N with
  | zero => simp [keyed, pack, nFlags]
  | succ N ih =>
    rw [keyed_succ, pack_succ, List.map_append, List.countP_append, List.countP_append,
      List.countP_append, ih _ _ (by omega)]
    have hf : nFlags b = (b 0).toNat + nFlags (fun v : Fin N => b v.succ) :=
      Fin.sum_univ_succ _
    rw [hf]
    have hN : N < x := by omega
    cases h : b 0 <;> simp [flag, hN] <;> omega

lemma cross_keyed (K : ℕ) (b : Fin N → Bool) (u : Fin N → List ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, N ≤ x) :
    crossCount l (keyed K b u) = l.length * nFlags b + crossCount l ((pack u).map (K+·)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [crossCount_cons_left, crossCount_cons_left, count_keyed K b u x (hl x (by simp)),
      ih (fun y hy => hl y (by simp [hy])), List.length_cons, Nat.succ_mul]
    omega

lemma inv_step (K : ℕ) (hK : N+1 ≤ K)
    (b : Fin (N+1) → Bool) (u : Fin (N+1) → List ℕ) :
    invCount (keyed K b u) + invCount (pack (fun v : Fin N => u v.succ)) =
      invCount (pack u) +
      invCount (keyed K (fun v : Fin N => b v.succ) (fun v => u v.succ)) +
      ((b 0).toNat + (u 0).length) * nFlags (fun v : Fin N => b v.succ) := by
  let l := flag (b 0) N ++ (u 0).map (K+·)
  let r := pack (fun v : Fin N => u v.succ)
  have hmono : StrictMono (fun x : ℕ => K+x) := fun _ _ h => Nat.add_lt_add_left h K
  have hl : ∀ x ∈ l, N ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · unfold flag at hm
      split at hm <;> simp_all only [List.mem_singleton, List.not_mem_nil]
      omega
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp hm; omega
  have hsmall : ∀ z : List ℕ, crossCount (flag (b 0) N) (z.map (K+·)) = 0 := by
    intro z
    refine crossCount_eq_zero fun x hx y hy => ?_
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    cases hb : b 0 <;> simp [flag, hb] at hx
    omega
  have hlen : l.length = (b 0).toNat + (u 0).length := by
    cases h : b 0 <;> simp [l, flag, h, add_comm]
  have hf : invCount (flag (b 0) N) = 0 := by
    cases h : b 0 <;> simp [flag]
  have hc : crossCount ((u 0).map (K+·)) (r.map (K+·)) = crossCount (u 0) r := by
    have h := invCount_map hmono (u 0 ++ r)
    rw [List.map_append, invCount_append, invCount_append, invCount_map hmono,
      invCount_map hmono] at h
    omega
  rw [keyed_succ, invCount_append, cross_keyed K _ _ _ hl, hlen, invCount_append,
    hf, hsmall, invCount_map hmono, crossCount_append_left, hsmall, hc,
    pack_succ u, invCount_append]
  unfold r
  omega

theorem paired_parity (K : ℕ) (hK : N ≤ K) (b : Fin N → Bool)
    (u v : Fin N → List ℕ)
    (huv : ∀ i, ((b i).toNat + (u i).length + ((b i).toNat + (v i).length)) % 2 = 0) :
    (invCount (keyed K b u) + invCount (keyed K b v)) % 2 =
      (invCount (pack u) + invCount (pack v)) % 2 := by
  induction N with
  | zero => simp [keyed, pack]
  | succ N ih =>
    have hi := ih (by omega) (fun i => b i.succ) (fun i => u i.succ) (fun i => v i.succ)
      (fun i => huv i.succ)
    have h₁ := inv_step K hK b u
    have h₂ := inv_step K hK b v
    have h₃ : (((b 0).toNat + (u 0).length) * nFlags (fun i : Fin N => b i.succ) +
        ((b 0).toNat + (v 0).length) * nFlags (fun i : Fin N => b i.succ)) % 2 = 0 := by
      rw [← add_mul, Nat.mul_mod, huv, zero_mul, Nat.zero_mod]
    omega

end PlusFour
