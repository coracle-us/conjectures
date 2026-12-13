import Migrate.Local
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Migrate
open Finset Equiv Trail Pivot
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


variable {z j : V} {t : Box V}

def ordinary (z : V) (t : Box V) := ∏ i, rowTest z t.2 i (arm t.1 i)
def changed (z j : V) (t : Box V) := ∏ i, expanded j (rowTest z t.2) i (arm t.1 i)
def exchange (z j : V) : Box V ≃ Box V :=
  (Equiv.refl (Pack V)).prodCongr (newX z j)
def fits (z j : V) (t : Box V) :=
  ∀ i, i ≠ z → clear j (insert z (line t.2 i)) (arm t.1 i)

omit [Fintype V] [DecidableEq V] in
lemma join_if (e : ∀ i, i ≠ z → ∀ k, t.1 k i ≠ z) : joined z t z := by
  intro k
  obtain ⟨i,h⟩ := (t.1 k).surjective z
  exact (show i=z from by by_contra hi; exact e i hi k h) ▸ h

omit [Fintype V] [DecidableEq V] in
lemma ne_at (h : joined z t z) (i : V) (hi : i ≠ z) (k : K) : arm t.1 i k ≠ z :=
  fun he => hi ((t.1 k).injective (he.trans (h k).symm))

lemma fits_join (hj : j ≠ z) (h : fits z j t) : joined z t z := by
  apply join_if
  intro i hi k e
  exact (h i hi).2 k (ne_of_eq_of_ne e hj.symm) (mem_insert.mpr (Or.inl e))

lemma plain (h : ordinary z t ≠ 0) (i : V) (hi : i ≠ z) :
    ok (insert z (line t.2 i)) (arm t.1 i) := by
  have hs := prod_ne_zero_iff.mp h i (mem_univ _)
  by_contra hn
  exact hs (by rw [rowTest,ite_eq_right hi,brF hn])

lemma plain_join (h : ordinary z t ≠ 0) : joined z t z := by
  apply join_if
  exact fun i hi k e => (plain h i hi).2 k (mem_insert.mpr (Or.inl e))

lemma as_ind (p : ℕ) (z : V) (t : Box V) :
   br (regular (p-2) t.2) * ordinary z t = br (fixed p z t z) := by
  by_cases hf : fixed p z t z
  · rw [brT hf,brT hf.1.1,one_mul]
    apply prod_eq_one
    intro i _
    rw [rowTest]
    split
    · rfl
    next hi =>
      have hn := ne_at hf.2 i hi
      exact brT ⟨fun k l => (hf.1.2 i).1 k l (hn k),
        fun k => fun he => ((mem_insert.mp he).elim (hn k) ((hf.1.2 i).2 k (hn k)))⟩
  · rw [brF hf]
    by_contra h
    obtain ⟨hb,ho⟩ := mul_ne_zero_iff.mp h
    have hr : regular (p-2) t.2 := by by_contra he; exact hb (brF he)
    have hj := plain_join ho
    refine hf ⟨⟨hr,fun i => ?_⟩,hj⟩
    by_cases hi : i=z
    · subst i
      simp [clear,arm,hj _]
    · exact ⟨fun _ _ _ he => (plain ho i hi).1 he,
        fun k _ he => (plain ho i hi).2 k (mem_insert_of_mem he)⟩

lemma fit_changed (h : changed z j t ≠ 0) : fits z j t := by
  intro i hi
  have hs := prod_ne_zero_iff.mp h i (mem_univ _)
  obtain ⟨w,_,he⟩ := exists_ne_zero_of_sum_ne_zero hs
  simp only [rowTest,ite_eq_right hi,← br_and] at he
  by_contra hn
  exact he (brF fun h' => hn (is_clear h'.1 h'.2))

lemma fit_ex (hj : j ≠ z) (h : ordinary z (exchange z j t) ≠ 0) : fits z j t := by
  intro i hi
  have hz : ok (insert z (line (newX z j t.2) i)) (arm t.1 i) := plain h i hi
  rw [lineX] at hz
  exact ((ok_swap hj).mp hz).1

lemma marks_total (j : V) (P : Pack V) : (∑ i, #(marks j (arm P i))) = 4 := by
  have he (i : V) : marks j (arm P i) =
     univ.filter (fun k => (P k).symm j = i) := by
    ext k
    simp only [mem_marks,arm,mem_filter,mem_univ,true_and,Equiv.symm_apply_eq]
    exact eq_comm
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter]
  simp [K]

lemma compare_rows (hp : 5 ≤ p) (hv : Fintype.card V = 2*p+1)
    (hj : j ≠ z) (hr : regular (p-2) t.2) :
    (changed z j t : ZMod p) = (ordinary z (exchange z j t) : ZMod p) := by
  by_cases ht : fits z j t
  · have e := fits_join hj ht
    have hl (i : V) :
      (expanded j (rowTest z t.2) i (arm t.1 i) : ZMod p) =
      (-1:ZMod p)^#(marks j (arm t.1 i)) * (rowTest z (newX z j t.2) i (arm t.1 i) : ZMod p) := by
      by_cases hi : i=z
      · subst i
        have hm : #(marks j (arm t.1 z)) = 0 := zero_marks.mp
           (fun k => ne_of_eq_of_ne (e k) hj.symm)
        rw [hm,pow_zero,one_mul,expanded,sum_eq_single (arm t.1 z)]
        · simp [rowTest,allow]
        · intro g _ hn
          have hno : ¬ allow j (arm t.1 z) g := fun hg =>
            hn (funext fun k => ((hg k).resolve_left (ne_of_eq_of_ne (e k) hj.symm)).symm)
          rw [brF hno,mul_zero]
        · simp
      · exact loc hp hv hj hi (hr i).1 _
    unfold changed ordinary
    rw [Int.cast_prod,Int.cast_prod]
    simp_rw [hl]
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,marks_total,show (-1:ZMod p)^4 = 1 by ring,one_mul]
    rfl
  · rw [not_not.mp (mt fit_changed ht),not_not.mp (mt (fit_ex hj) ht)]

end Migrate
