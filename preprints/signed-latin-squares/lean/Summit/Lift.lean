import Summit.Packet
/-!
# Routing over a prime power of sheets
-/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (π : Perm Q)

def tour (v : Q → Big p) : ℤ[X] :=
  ∏ C ∈ cycleSets π, W (∑ i ∈ C, v i)

lemma lift_fiber (q : Q) (b : Q → Big p) :
    {C ∈ cycleSets (skew π b) | C.image Prod.snd = cycleSet π q} =
       univ.image (fun u => cycleSet (skew π b) (u,q)) := by
  ext C
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨hc,he⟩
    have hm : q ∈ C.image Prod.snd := by rw [he]; exact self_mem_cycleSet _ _
    obtain ⟨⟨u,i⟩,hu,(eq : i = q)⟩ := mem_image.mp hm
    subst i
    exact ⟨u,(eq_cycleSet_of_mem hc hu).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨cycleSet_mem_cycleSets ..,image_snd_cycleSet_skew ..⟩

variable (d : Q → Big p) (q : Q)

lemma same_iff (b b' : Big p) :
    (skew π d).SameCycle (b,q) (b',q) ↔
      ∃ k : ℕ, b'=b+k • ∑ y ∈ cycleSet π q, d y := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    have hq : (π ^ n) q = q := by rw [skew_pow_apply] at hn; exact congrArg Prod.snd hn
    obtain ⟨k,rfl⟩ := Function.IsPeriodicPt.minimalPeriod_dvd (f:=π) (x:=q) (n:=n) hq
    rw [pow_mul,skew_pow_minimalPeriod_pow_apply] at hn
    exact ⟨k,(congrArg Prod.fst hn).symm⟩
  · rintro ⟨k,rfl⟩
    rw [← skew_pow_minimalPeriod_pow_apply,← pow_mul]
    exact Perm.sameCycle_pow_right.2 (.refl _ _)

def low (z : Big p) : Big p →+* ZMod (count z) :=
  ZMod.castHom (Nat.gcd_dvd_left (H p*p) z.val) (ZMod (count z))

lemma low_zero (z : Big p) : low z z = 0 := by
  conv => lhs; rhs; rw [← ZMod.natCast_zmod_val z]
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  exact Nat.gcd_dvd_right _ _

lemma span_gcd (z : Big p) : ∃ t : Big p, (count z:Big p) = t*z := by
  let N := H p*p
  have hh := congrArg (fun x : ℤ => (x:Big p)) (Nat.gcd_eq_gcd_ab N z.val)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,N,ZMod.natCast_self,
    ZMod.natCast_zmod_val,zero_mul,zero_add] at hh
  exact ⟨_,hh.trans (mul_comm ..)⟩

lemma from_low (s a : Big p) (h : low s a = 0) : ∃ k : ℕ, a=k • s := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, (u:Big p)=a := ⟨a.val,ZMod.natCast_zmod_val _⟩
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k,rfl⟩ := h
  obtain ⟨t,ht⟩ := span_gcd s
  refine ⟨(t*k).val,?_⟩
  rw [Nat.cast_mul,ht,nsmul_eq_mul,ZMod.natCast_zmod_val]
  ring

lemma same_low {s : Big p} (hs : s=∑ y ∈ cycleSet π q, d y)
    (b b' : Big p) :
    (skew π d).SameCycle (b,q) (b',q) ↔ low s b=low s b' := by
  rw [same_iff,← hs]
  constructor
  · rintro ⟨k,rfl⟩
    rw [map_add,map_nsmul,low_zero,nsmul_zero,add_zero]
  intro he
  obtain ⟨k,hk⟩ := from_low s (b'-b) (by rw [map_sub,he,sub_self])
  exact ⟨k,by rw [← hk];abel⟩

lemma card_fiber :
    #{C ∈ cycleSets (skew π d) | C.image Prod.snd = cycleSet π q} =
      count (∑ y ∈ cycleSet π q, d y) := by
  rw [lift_fiber]
  set s := ∑ y ∈ cycleSet π q, d y with hs
  let _ : NeZero (count s) :=
    ⟨(Nat.gcd_pos_of_pos_left s.val (NeZero.pos (H p*p))).ne'⟩
  let f : Big p → Finset (Big p × Q) := fun u => cycleSet (skew π d) (u,q)
  let a : ZMod (count s) → Big p := fun u => u.val
  have ha (u) : low s (a u)=u := by rw [show a u=(u.val:Big p) from rfl,map_natCast,
    ZMod.natCast_zmod_val]
  have he (x y : Big p) : f x=f y ↔ low s x=low s y :=
    cycleSet_eq_iff.trans (same_low π d q hs x y)
  have hh : univ.image f = univ.image (f ∘ a) := by
    ext C
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨low s x,(he _ _).mpr (ha _)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨a x,rfl⟩
  change #(univ.image f) = count s
  rw [hh,card_image_of_injective,card_univ,ZMod.card]
  intro x y h
  simpa only [ha] using (he (a x) (a y)).mp h

lemma tour_eq : tour π d = X ^ numCycles (skew π d) := by
  rw [numCycles_eq_card_cycleSets,
    card_eq_sum_card_fiberwise (f:=fun D => D.image Prod.snd) (t:=cycleSets π)]
  swap
  · intro D hD
    obtain ⟨⟨b,q⟩,rfl⟩ := mem_cycleSets.mp (mem_coe.mp hD)
    rw [mem_coe]
    change (cycleSet (skew π d) (b,q)).image Prod.snd ∈ cycleSets π
    rw [image_snd_cycleSet_skew]
    exact cycleSet_mem_cycleSets π q
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun C hC => ?_
  obtain ⟨q,rfl⟩ := mem_cycleSets.mp hC
  rw [W,card_fiber]

end Summit

