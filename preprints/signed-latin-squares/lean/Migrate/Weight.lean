import Migrate.Compare
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Migrate
open Finset Equiv Trail Pivot
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


def diff (p : ℕ) (z j : V) (t : Box V) :=
  br (j ≠ z ∧ (z,j) ∈ t.2) * signP t.1 * br (regular (p-2) t.2) *
  (changed z j t - ordinary z (exchange z j t))

lemma need {z j : V} {t : Box V} (h : diff p z j t ≠ 0) :
    j ≠ z ∧ regular (p-2) t.2 ∧ fits z j t := by
  obtain ⟨he,h0⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hh,he⟩ := mul_ne_zero_iff.mp he
  have hn : j ≠ z := fun e => (mul_ne_zero_iff.mp hh).1 (brF (fun a => a.1 e))
  refine ⟨hn,by by_contra e; exact he (brF e),?_⟩
  by_contra hf
  rw [not_not.mp (mt fit_changed hf),not_not.mp (mt (fit_ex hn) hf),sub_zero] at h0
  exact h0 rfl

lemma gain (hp : 5 ≤ p) (hv : Fintype.card V = 2*p+1)
    (z j : V) (t : Box V) : (p:ℤ) ∣ diff p z j t := by
  by_cases h : diff p z j t = 0
  · exact h ▸ dvd_zero _
  obtain ⟨hn,hr,_⟩ := need h
  apply dvd_mul_of_dvd_right
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
  exact sub_eq_zero.mpr (compare_rows hp hv hn hr)

variable (a b : Perm V) (z j : V) (t : Box V)
lemma move_row (ha : a z=z) (hb : b z=z) (i : V) (g : Word V) :
    rowTest z (shift a b t).2 (a i) (fun k => b (g k)) = rowTest z t.2 i g := by
  have t1 (x : V) : a x=z ↔ x=z := by rw [←ha,a.apply_eq_iff_eq,ha]
  have t2 (x : V) : b x=z ↔ x=z := by rw [←hb,b.apply_eq_iff_eq,hb]
  simp only [rowTest,t1,ok,Function.Injective,b.apply_eq_iff_eq,mem_insert,t2,mem_line,shift_D]

lemma move_changed (ha : a z=z) (hb : b z=z) :
    changed z (b j) (shift a b t) = changed z j t := by
  symm
  apply Fintype.prod_equiv a
  intro i
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ : K => b)
  intro g
  change _ = rowTest z (shift a b t).2 (a i) (fun k => b (g k)) *
    br (allow (b j) (arm (shift a b t).1 (a i)) (fun k => b (g k)))
  rw [move_row a b z t ha hb]
  simp only [allow,arm,shift_P,b.apply_eq_iff_eq]

omit [Fintype V] in
lemma exchange_comm (hb : b z=z) :
    exchange z (b j) (shift a b t) = shift a b (exchange z j t) := by
  apply box_ext
  · intro k x
    rfl
  intro x y
  obtain ⟨i,rfl⟩ := a.surjective x
  obtain ⟨r,rfl⟩ := b.surjective y
  change (a i,b r) ∈ newX z (b j) (shift a b t).2 ↔ _
  rw [memX,shift_D]
  change _ ↔ (i,r) ∈ newX z j t.2
  rw [memX]
  have he : (swap z (b j)) (b r) = b (swap z j r) := by
    have t2 (x : V) : b x=z ↔ x=z := by rw [←hb,b.apply_eq_iff_eq,hb]
    simp only [swap_apply_def,t2,b.apply_eq_iff_eq]
    split_ifs <;> simp [hb]
  rw [he,shift_D]

lemma move_ord (ha : a z=z) (hb : b z=z) :
    ordinary z (shift a b t) = ordinary z t := by
  symm
  apply Fintype.prod_equiv a
  intro i
  change _ = rowTest z (shift a b t).2 (a i) (arm (shift a b t).1 (a i))
  have hx : arm (shift a b t).1 (a i) = fun k => b (arm t.1 i k) := funext (shift_P a b t i)
  rw [hx]
  exact (move_row a b z t ha hb i (arm t.1 i)).symm

lemma move_diff (p : ℕ) (ha : a z=z) (hb : b z=z) :
    diff p z (b j) (shift a b t) = diff p z j t := by
  have he : (z,b j) ∈ (shift a b t).2 ↔ (z,j) ∈ t.2 := by
    simpa only [ha] using shift_D a b t z j
  have tn : b j=z ↔ j=z := by rw [←hb,b.apply_eq_iff_eq,hb]
  simp only [diff,ne_eq,tn,he,shift_sgn,shift_regular,move_changed a b z j t ha hb,
    exchange_comm a b z j t hb,move_ord a b z _ ha hb]

end Migrate
