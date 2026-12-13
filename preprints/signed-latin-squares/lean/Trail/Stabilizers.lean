import Trail.Near
import Trail.Free
/-! # The two levels of the stabilizer identity -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}

lemma slide_sum (hp : 3 ≤ p) (hg : both g) (h : turn g a = a) (ha : good a)
    (hl : ¬(p:ℤ)^3 ∣ err p a) : (p:ℤ)^4 ∣ ∑ z : Shifts p, err p (slide z a) := by
  rw [Fintype.sum_prod_type]
  simp only [slide,turn,err_move]
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,pow_succ']
  exact mul_dvd_mul dvd_rfl (near_sum hp hg h ha hl)

open Classical
def legal (V : Type) [Fintype V] [DecidableEq V] : Finset (Table V) :=
  univ.filter (@good V _ _)
@[simp] lemma legal_iff {V : Type} [Fintype V] [DecidableEq V] (a : Table V) :
    a ∈ legal V ↔ good a := by simp [legal]

def stationary (g : Trans p) := (legal (Nodes p)).filter fun a => turn g a = a

lemma low (hp : 3 ≤ p) (hne : g ≠ 0) :
    (p:ℤ)^4 ∣ ∑ a ∈ stationary g with ¬(p:ℤ)^3 ∣ err p a, err p a := by
  let S := (stationary g).filter fun a => ¬(p:ℤ)^3 ∣ err p a
  have mem (a) : a ∈ S ↔ (good a ∧ turn g a = a) ∧ ¬(p:ℤ)^3 ∣ err p a := by
    simp [S,stationary]
  apply sum_mem_of_fixed S slide slide_add slide_zero
  · intro a ha z
    obtain ⟨⟨h0,h⟩,hl⟩ := (mem a).mp ha
    have hg := both_of_low hp h0 hne h hl
    rw [mem]
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact (good_move _ _).mpr (good_twist hg h h0 _)
    · rw [slide,turn_comm,t_twist h]
    · rw [slide,turn,err_move]
      exact twist_low hp hg h h0 hl _
  · intro a ha
    obtain ⟨⟨h0,h⟩,hl⟩ := (mem a).mp ha
    exact slide_sum hp (both_of_low hp h0 hne h hl) h h0 hl
  · intro z hz
    rw [fixedSum_filter]
    apply dvd_sum
    intro a ha
    obtain ⟨hs,he⟩ := mem_filter.mp ha
    obtain ⟨⟨h0,h⟩,hl⟩ := (mem a).mp hs
    exact absurd (free hp (both_of_low hp h0 hne h hl) h h0 hl he) hz

lemma subtotal (hp : 3 ≤ p) (hne : g ≠ 0) :
    (p:ℤ)^4 ∣ fixedSum (legal (Nodes p)) turn (err p) g := by
  rw [fixedSum_filter]
  change (p:ℤ)^4 ∣ ∑ a ∈ stationary g, err p a
  rw [← sum_filter_add_sum_filter_not (stationary g) (fun a => (p:ℤ)^3 ∣ err p a)]
  apply dvd_add _ (low hp hne)
  apply high hp
  · intro a ha r
    simp only [stationary,mem_filter,legal_iff] at ha ⊢
    refine ⟨⟨(good_move _ _).mpr ha.1.1,?_⟩,by rw [turn,err_move];exact ha.2⟩
    rw [turn_comm,ha.1.2]
  · exact fun _ ha => (mem_filter.mp ha).2
  · intro a ha
    simp only [stationary,mem_filter,legal_iff] at ha
    exact ha.1.1

theorem aggregate (hp : 3 ≤ p) :
    (p:ℤ)^4 ∣ ∑ a ∈ legal (Nodes p), err p a := by
  refine sum_mem_of_fixed (G:=Trans p) (S:=Table (Nodes p)) (legal (Nodes p))
    (turn (p:=p)) (turn_add (p:=p)) (turn_zero (p:=p)) ?_ (err p) ((p:ℤ)^4) ?_
    (fun _ hg => subtotal hp hg)
  · intro a ha g
    simp only [legal_iff,turn,good_move]
    exact (legal_iff a).mp ha
  · intro a ha
    simp only [turn,err_move,sum_const,card_univ,sizeG,nsmul_eq_mul,Nat.cast_pow]
    rw [show 4=2+2 by decide,pow_add]
    exact mul_dvd_mul dvd_rfl (base_dvd size ((legal_iff a).mp ha))

def lead (p : ℕ) (V : Type) [Fintype V] [DecidableEq V] :=
  ∑ a ∈ legal V, target p a

lemma congruence (hp : 3 ≤ p) :
    (p:ℤ)^4 ∣ (p:ℤ)*total (Nodes p) - lead p (Nodes p) := by
  simpa only [err,sum_sub_distrib,← mul_sum,lead,total,legal] using aggregate hp

end Trail
