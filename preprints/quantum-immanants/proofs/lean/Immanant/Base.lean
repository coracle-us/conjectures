import Immanant.Functional

/-! The four coefficients with their two row-order corrections. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}

def b0 : U := ![0,0,1,2,3]
def cA : U := ![0,0,1,3,2]
def cB : U := ![0,0,2,3,1]
def cC : U := ![0,1,0,2,3]
def cD : U := ![0,1,0,3,2]
def cE : U := ![1,0,0,2,3]
def cF : U := ![1,0,0,3,2]

def sel (v : K) (b : U) :=
  if b = cA then -(1+v)
  else if b = cB then -v*(1+v)
  else if b = cC then 1
  else if b = cD then 1
  else if b = cE then v
  else if b = cF then v
  else 0

def base (v : K) (a : U) : V K := if a=b0 then sel v else 0
def witness (v : K) := extendF v (base v)

lemma b0_mono : Monotone b0 := Fin.monotone_iff_le_succ.mpr (by decide)

def six (b : U) := b=cA ∨ b=cB ∨ b=cC ∨ b=cD ∨ b=cE ∨ b=cF

lemma six_perm (b : U) (h : six b) : (List.ofFn b).Perm (List.ofFn b0) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma sel_zero {b : U} (v : K) (h : ¬six b) : sel v b = 0 := by
  simp only [six, not_or] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  simp [sel,a,b,c,d,e,f]

lemma sel_flip {b : U} (h : ¬six b) : ¬six (flipAt b 0) := by
  intro he
  apply h
  rw [← flip_twice b 0]
  generalize flipAt b 0 = c at he ⊢
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold six <;> decide

lemma sel_a (v : K) : sel v cA = -(1+v) := by simp [sel]
lemma sel_b (v : K) : sel v cB = -v*(1+v) := by simp [sel,show cB ≠ cA by decide]
lemma sel_c (v : K) : sel v cC = 1 := by
  simp [sel,show cC ≠ cA by decide,show cC ≠ cB by decide]
lemma sel_d (v : K) : sel v cD = 1 := by
  simp [sel,show cD ≠ cA by decide,show cD ≠ cB by decide,show cD ≠ cC by decide]
lemma sel_e (v : K) : sel v cE = v := by
  simp [sel,show cE ≠ cA by decide,show cE ≠ cB by decide,show cE ≠ cC by decide,
    show cE ≠ cD by decide]
lemma sel_f (v : K) : sel v cF = v := by
  simp [sel,show cF ≠ cA by decide,show cF ≠ cB by decide,show cF ≠ cC by decide,
    show cF ≠ cD by decide,show cF ≠ cE by decide]

lemma compatible_base (hv : v ≠ 0) : compatible v (base v) := by
  intro a _ i h
  unfold base
  split
  next he =>
    subst a
    have hi : i=0 := (by decide : ∀ i : I, b0 i.castSucc=b0 i.succ → i=0) i h
    subst i
    funext b
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hb : six b
    · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
      · exact op_flat (show flat cA 0 by rfl) _ _
      · exact op_flat (show flat cB 0 by rfl) _ _
      · rw [op_rise (show rise cC 0 by exact (by decide : cC 0 < cC 1)),
          show flipAt cC 0 = cE by decide,sel_e,sel_c,mul_one]
      · rw [op_rise (show rise cD 0 by exact (by decide : cD 0 < cD 1)),
          show flipAt cD 0 = cF by decide,sel_f,sel_d,mul_one]
      · rw [op_drop (show drop cE 0 by exact (by decide : cE 1 < cE 0)),
          show flipAt cE 0 = cC by decide,sel_c,sel_e]
        field_simp
        ring
      · rw [op_drop (show drop cF 0 by exact (by decide : cF 1 < cF 0)),
          show flipAt cF 0 = cD by decide,sel_d,sel_f]
        field_simp
        ring
    rw [op,sel_zero v (sel_flip hb),sel_zero v hb,mul_zero,mul_zero,add_zero]
  funext c
  simp [op]

lemma base_support (v : K) (a b : U) (h : base v a b ≠ 0) :
    (List.ofFn a).Perm (List.ofFn b0) ∧ (List.ofFn b).Perm (List.ofFn b0) := by
  unfold base at h
  split at h
  next he =>
    subst a
    refine ⟨List.Perm.refl _,six_perm b ?_⟩
    by_contra hn
    exact h (sel_zero v hn)
  exact (h rfl).elim

lemma witness_support (hv : v ≠ 0) {a b : U} (h : witness v a b ≠ 0) :
    (List.ofFn a).Perm (List.ofFn b0) ∧ (List.ofFn b).Perm (List.ofFn b0) :=
  supported hv (base v) (base_support v) a b h

lemma witness_sorted (v : K) : witness v b0 = sel v := by
  rw [witness,sorted_value _ _ b0_mono,base,ite_eq_left rfl]

end Immanant
