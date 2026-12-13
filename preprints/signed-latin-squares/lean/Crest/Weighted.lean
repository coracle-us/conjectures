import Universal.Result
/-! Class estimates at an arbitrary target degree z. -/
set_option autoImplicit false
noncomputable section
namespace Crest
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open Summit
open scoped Nat

def GapAt (p n z δ : ℕ) := ∀ k q x : ℕ, 0 < q → n=x+p*(p^k*q) →
    z + load p k q x + (p^k-1)*(load p k q x-1) ≤
      p^k*q*(p^k*q-1+x) + power p x + δ


variable {p k i δ z : ℕ} [hp : Fact p.Prime]
variable {V : Type} [Fintype V] [DecidableEq V] {g : Perm V}

variable {G : Type} [Group G] [Fintype G]

lemma classAt (hp2 : p ≠ 2) (sc : Scaled p) (st : Step p)
    (gap : GapAt p (Fintype.card V) z δ) (ff : G →* Perm V) (hi : Function.Injective ff)
    (hsize : Nat.card G=p^fac p (Fintype.card V)) (y : G)
    (hg : (ff y)^(p^k*p)=1) (hn : (ff y)^(p^k)≠1) (hl : z ≤ i) :
    (p:ℤ)^(fac p (Fintype.card V)+z-δ) ∣
      copies y * (zoom p (1-(Fintype.card V:ℤ)) (fixed (ff y))).coeff i := by
  classical
  obtain ⟨A,M,hf,hf',σ,e,hA,hs,he⟩ := split_top hg hn
  let _ : Stage p := ⟨k⟩
  let _ : DecidableEq A := Classical.typeDecidableEq _
  let _ : DecidableEq M := Classical.typeDecidableEq _
  have hv := top_size (p:=p) e
  have hu : H p ≤ H p-1+1 := by omega
  have ht (j) (hj : j < k) : p^j ≤ H p-1+1 :=
    (Nat.pow_le_pow_right hp.out.pos hj.le).trans hu
  have hc := shift_down hv (show ∃ z : ℤ, 1-(Fintype.card V:ℤ)=p*z+(1-(Fintype.card V:ℤ))
    from ⟨0,by simp⟩)
  have hw := shorter hp2 sc st hs ht _ hc
  have hd := size_of_class ff hi y (proper p) hs e he
  rw [hsize] at hd
  exact (extend hp2 hu hA hs e he hw).extract (copies_dvd (k:=k) _ hd) (gap k _ _ hA hv) hl

lemma groupAt {V : Type} [Fintype V] [DecidableEq V] {G : Type} [Group G] [Fintype G]
    (hp2 : p ≠ 2) (sc : Scaled p) (st : Step p)
    (gap : GapAt p (Fintype.card V) z δ)
    (ff : G →* Perm V) (hi : Function.Injective ff)
    (hh : IsPGroup p G) (hsize : Nat.card G=p^fac p (Fintype.card V))
    (hl : z ≤ i) :
    (p:ℤ)^(fac p (Fintype.card V)+z-δ) ∣
      (liftAt p (Fintype.card V)).coeff i := by
  classical
  let n := Fintype.card V
  let c : ℤ := 1-n
  let w (y : G) := (zoom p c (fixed (ff y))).coeff i
  have hw (g : G) (z : ConjAct G) : w (z • g) = w g := by unfold w;rw [fixed_smul]
  let m := (p:ℤ)^(fac p n+z-δ)
  have hne : m ∣ ∑ g ∈ univ.erase (1:G), w g := by
    apply sum_classes w hw
    intro y hy
    obtain ⟨k,hg,hn⟩ := maximal hh ff hi hy
    exact classAt hp2 sc st gap ff hi hsize y hg hn hl
  have ht := total ff
  rw [hsize,Nat.cast_pow] at ht
  have hz : m ∣ ∑ g, w g := by
    apply dvd_trans (pow_dvd_pow (p:ℤ) (show fac p n+z-δ ≤ fac p n+i by
      unfold n;omega))
    simpa only [map_sum,finsetSum_coeff] using scaled_coefficient ht c i
  rw [← add_sum_erase _ _ (mem_univ 1),dvd_add_left hne] at hz
  unfold w at hz
  rw [map_one,fixed_one] at hz
  exact hz

theorem upperAt {n : ℕ} (hp2 : p ≠ 2) (sc : Scaled p) (st : Step p) (gap : GapAt p n z δ)
    (hl : z ≤ i) : (p:ℤ)^(fac p n+z-δ) ∣ (liftAt p n).coeff i := by
  classical
  let P : Sylow p (Perm (Fin n)) := Classical.choice Sylow.nonempty
  have hs := P.card_eq_multiplicity
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin n),Nat.factorization_def _ hp.out] at hs
  rw [← Fintype.card_fin n] at gap ⊢
  exact groupAt hp2 sc st gap P.toSubgroup.subtype Subtype.val_injective P.isPGroup' hs hl

end Crest

