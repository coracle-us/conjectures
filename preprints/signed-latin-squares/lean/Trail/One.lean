import Trail.Capacity
/-! # Only a simultaneous rotation of both blocks can have a low-weight fixed point -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}

def both (g : Trans p) := ∀ b, g b ≠ 0
def usual (a : Table (Nodes p)) := ∀ b x, normal p a (pt b x)
def alone (g : Trans p) (b : Bool) := g b ≠ 0 ∧ g (!b) = 0

lemma fixed_root (hg : both g) {v : Nodes p} (h : rot g v = v) : v = none := by
  rcases v with _|⟨b,x⟩
  · rfl
  · change rot g (pt b x) = pt b x at h
    simp [hg b] at h

lemma t_root (hg : both g) (h : turn g a = a) : occ a.1 none = 0 := by
  apply (occ_zero _ _).mpr
  intro k
  exact fixed_root hg ((t_pair h k none).symm)

lemma apart : ∀ {b : Bool}, alone g b → ∀ v, rot g v = v ↔ v ∉ blk p b := by
  rintro b hg (_|⟨c,x⟩)
  · simp
  change rot g (pt c x) = pt c x ↔ pt c x ∉ blk p b
  have hx : c=b ∨ c= !b := by cases b <;> cases c <;> simp
  rcases hx with rfl|rfl
  · simp [hg.1]
  · simp [hg.2]

lemma alone_full (ha : good a) (h : turn g a = a)
    {b : Bool} (hg : alone g b) (v : Nodes p)
    (hb : v ∉ blk p b) (hv : normal p a v) : out a v = blk p b := by
  have he := (apart hg v).mpr hb
  have he' : a.1 0 v ∉ blk p b := by
    rw [← apart hg,← t_pair h,he]
  obtain ⟨x,hx⟩ := capacity ha hv hb he'
  refine full_out hv fun y => ?_
  let t := (y-x)/g b
  have ht : alone (t • g) b ∨ t • g = 0 := by
    by_cases hz : t=0
    · right; simp [hz]
    left
    simp [alone,hg.1,hg.2,hz]
  have htv : rot (t • g) v = v := ht.elim (fun hw => (apart hw v).mpr hb)
    (fun hw => by rw [hw,rot_zero])
  have hh := (t_mem (turn_scale h t) v (pt b x)).mpr hx
  rwa [htv,rot_pt,Pi.smul_apply,smul_eq_mul,show t*g b = y-x from div_mul_cancel₀ _ hg.1,
    add_sub_cancel] at hh

lemma one_three (hp : 3 ≤ p) (ha : good a) (h : turn g a = a)
    {b : Bool} (hg : alone g b) : (p:ℤ)^3 ∣ err p a := by
  classical
  by_cases hd : 2 ≤ #(deviations p a)
  · exact away size (by omega) 2 (by decide) hd
  have hn : ¬plain p a := by
    intro hu
    let w := pt b (0:ZMod p)
    have he : (blk p b)ᶜ ⊆ into a w := by
      intro v hv
      rw [mem_into,← mem_out,alone_full ha h hg v (mem_compl.mp hv) (hu v)]
      exact (mem_blk _ _ _).mpr rfl
    have := card_le_card he
    rw [card_rest,card_into ha,(hu w).2] at this
    omega
  apply twin_three size (by omega) ha _ hn
  let S := (blk p b)ᶜ \ deviations p a
  have hs : 2 < #S := by
    have := le_card_sdiff (deviations p a) (blk p b)ᶜ
    rw [card_rest] at this
    unfold S; omega
  apply full_twins (b:=b) hs
  intro v hv
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
  apply alone_full ha h hg v (mem_compl.mp h1)
  exact by_contra fun e => h2 (mem_filter.mpr ⟨mem_univ _,e⟩)

lemma both_of_low (hp : 3 ≤ p) (ha : good a) (hne : g ≠ 0) (h : turn g a = a)
    (hl : ¬(p:ℤ)^3 ∣ err p a) : both g := by
  intro b hb
  apply hl
  apply one_three hp ha h (b:= !b)
  refine ⟨?_, by simpa using hb⟩
  intro e
  apply hne
  ext c
  cases b <;> cases c <;> simp_all

lemma usual_of_low (hp : 3 ≤ p) (hg : both g) (h : turn g a = a)
    (hl : ¬(p:ℤ)^3 ∣ err p a) : usual a := by
  have hf : #(deviations p a) < 3 := by
    by_contra! hf
    exact hl (away size (by omega) 2 (by decide) (by omega))
  exact fun b => moving_normal hp h (hg b) hf

lemma root_live (h : occ a.1 none = 0) (hl : ¬(p:ℤ)^3 ∣ err p a) :
    0 < row a.2 none := by
  have hp := (Fact.out (p:=p.Prime)).pos
  have hn : ¬plain p a := fun he => absurd (h.symm.trans (he none).1) (by decide)
  by_contra! e
  apply hl
  rw [irregular hn,pow_succ']
  exact mul_dvd_mul dvd_rfl (((idle_bill size hp h (by omega)).trans
    (dvd_prod_of_mem _ (mem_univ none))).trans (bills_dvd a))

lemma universal_four (hp : 3 ≤ p) (ha : good a) (h : ∀ g, turn g a = a) :
    (p:ℤ)^4 ∣ err p a := by
  by_cases hf : 3 ≤ #(deviations p a)
  · exact away size (by omega) 3 (by decide) hf
  have hg : both (1 : Trans p) := fun b => one_ne_zero
  have hu : usual a := fun b => moving_normal hp (h 1) (hg b) (by omega)
  have hr := t_root hg (h 1)
  have e (b : Bool) (v) (hv : v ∈ blk p (!b)) : out a v = blk p b := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    have he : alone (axis b (1:ZMod p)) b := by simp [alone]
    exact alone_full ha (h _) he _ (by simp) (hu _ _)
  have ht : twins p a := full_twins (by rw [card_blk]; omega) (e true)
  apply twin_four size (by omega) ha ht hr
  rw [← card_out,card_eq_zero,eq_empty_iff_forall_notMem]
  rintro (_|⟨b,x⟩) hw
  · exact (ha.2.1 _ _ ((mem_out _ _).mp hw)).1 rfl
  have he : blk p (!b) = into a (pt b x) := by
    apply eq_of_subset_of_card_le _ (by rw [card_into ha,(hu b x).2,card_blk])
    intro v hv
    rw [mem_into,← mem_out,e b v hv,mem_blk]
  have hw' : none ∈ into a (pt b x) := (mem_into _ _).mpr ((mem_out _ _).mp hw)
  rw [← he] at hw'
  exact none_blk b.not hw'

end Trail
