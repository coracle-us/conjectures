import Summit.Digits
import Summit.Central
/-! Tracking the short component while a maximal orbit turns. -/
set_option synthInstance.maxSize 4096
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Delta Space Arc arcs encode fixed valid term Forms ends routes)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]


def rep (x : ZMod (H p)) : Big p := x.val
@[simp] lemma lo_rep (x : ZMod (H p)) : lo p (rep x) = x := by
  rw [rep,map_natCast,ZMod.natCast_zmod_val]

def join (p : ℕ) [Fact p.Prime] [Stage p] : ZMod (H p) × ZMod p ≃ Big p :=
  Equiv.ofBijective (fun v => rep v.1 + up p v.2) (by
    constructor
    · rintro ⟨x,y⟩ ⟨u,v⟩ h
      have he := congrArg (lo p) h
      simp only [map_add,lo_rep,lo_up,add_zero] at he
      subst u
      exact Prod.ext rfl (up_inj p (add_left_cancel h))
    · intro z
      obtain ⟨y,hy⟩ := digits (show lo p (z-rep (lo p z))=0 by simp)
      exact ⟨(lo p z,y),by change rep (lo p z)+up p y=z;rw [← hy];abel⟩)

abbrev Gaps (p : ℕ) [Stage p] := (ZMod p × Delta (H p)) ⊕ Delta p

def gap : Gaps p → Delta (H p*p)
  | .inl (u,i) => ⟨rep i.val + up p u, fun h => i.property (by
      simpa only [map_add,lo_rep,lo_up,add_zero,map_zero] using congrArg (lo p) h)⟩
  | .inr j => ⟨up p j.val, fun h => j.property ((up_eq_zero _).mp h)⟩

lemma gap_inj : Function.Injective (gap (p:=p)) := by
  rintro (⟨u,i⟩|j) (⟨v,k⟩|l) e <;>
    have h := congrArg (fun z : Delta (H p*p) => lo p z.val) e <;>
    simp only [gap,map_add,lo_rep,lo_up,add_zero] at h
  · have h' : i=k := Subtype.ext h
    subst k
    have eq : rep i.val + up p u = rep i.val + up p v := congrArg Subtype.val e
    exact congrArg Sum.inl (Prod.ext (up_inj p (add_left_cancel eq)) rfl)
  · exact (i.property h).elim
  · exact (k.property h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (up_inj p (congrArg Subtype.val e)))

lemma gap_surj : Function.Surjective (gap (p:=p)) := by
  rintro ⟨z,hz⟩
  obtain ⟨⟨x,y⟩,he⟩ := (join p).surjective z
  change rep x+up p y = z at he
  by_cases hx : x=0
  · subst x
    rw [show rep (0:ZMod (H p))=0 by simp [rep],zero_add] at he
    exact ⟨.inr ⟨y,fun h => hz (by rw [← he,h,map_zero])⟩,Subtype.ext he⟩
  · exact ⟨.inl (y,⟨x,hx⟩),Subtype.ext he⟩


variable {S : Type}
def roll (σ : Perm S) (u : Big p) := σ ^ (lo p u).val

omit hp in
lemma period {σ : Perm S} (hs : σ^(H p)=1) (n : ℕ) :
    σ ^ (n % H p) = σ ^ n := by
  conv => rhs; rw [← Nat.mod_add_div n (H p)]
  rw [pow_add,pow_mul,hs,one_pow,mul_one]

lemma roll_add {σ : Perm S} (hs : σ^(H p)=1) (u v : Big p) :
    roll σ (u+v) = roll σ u * roll σ v := by
  rw [roll,roll,roll,map_add,ZMod.val_add,period hs,pow_add]

omit hp in
lemma roll_one {σ : Perm S} (hs : σ^(H p)=1) : roll σ (1:Big p) = σ := by
  rw [roll,map_one,show (1:ZMod (H p)) = (↑(1:ℕ)) by simp,ZMod.val_natCast,
    period hs,pow_one]

lemma roll_join (σ : Perm S) (u : ZMod (H p)) (v : ZMod p) :
    roll σ (rep u + up p v) = σ ^ u.val := by simp [roll]

lemma arc_power (σ : Perm S) (n : ℕ) : (arcs σ) ^ n = arcs (σ^n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,pow_succ,ih];rfl

end Summit
