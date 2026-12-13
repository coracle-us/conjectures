import Entire
import Weights

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


variable {α : Type*} [DecidableEq α] [Fintype α] (M : Matroid α) (e f : α)

open scoped Classical in
/-- Full bases that allow removing e and inserting f. -/
def swappable : Finset (Finset α) :=
  (slice M e f true false).filter fun B => M.IsBase (↑(insert f (B.erase e)) : Set α)

def swapMass (w : α → ℝ) := ∑ B ∈ swappable M e f, ∏ i ∈ B, w i
lemma mem_swappable {B : Finset α} :
    B ∈ swappable M e f ↔
    M.IsBase (↑B : Set α) ∧ e ∈ B ∧ f ∉ B ∧ M.IsBase (↑(insert f (B.erase e)) : Set α) := by
  classical
  simp [swappable,mem_slice,and_assoc]

namespace Pair
variable (d : Pair α)

lemma restore (U : Finset α) (hu : U ∈ d.W) : insert d.e U ∈ swappable d.M d.e d.f := by
  obtain ⟨h1,h2⟩ := mem_inter.mp hu
  obtain ⟨⟨he,hf⟩,hA⟩ := memP.mp h1
  rw [mem_swappable,erase_insert he]
  exact ⟨hA,mem_insert_self _ _,by simp [d.ne.symm,hf],(memQ.mp h2).2⟩

lemma remove (B : Finset α) (hb : B ∈ swappable d.M d.e d.f) :
    B.erase d.e ∈ d.W ∧ insert d.e (B.erase d.e) = B := by
  obtain ⟨h1,he,hf,h2⟩ := (mem_swappable _ _ _).mp hb
  have h3 : d.Clean (B.erase d.e) := by unfold Clean; simp [hf]
  exact ⟨mem_inter.mpr ⟨memP.mpr ⟨h3,by rw [insert_erase he]; exact h1⟩,memQ.mpr ⟨h3,h2⟩⟩,
    insert_erase he⟩

lemma event_stripped (w : α → ℝ) :
    swapMass d.M d.e d.f w = w d.e * ∑ U ∈ d.W, ∏ i ∈ U, w i := by
  rw [mul_sum]
  unfold swapMass
  symm
  apply sum_bij (fun U _ => insert d.e U) d.restore
  · intro A ha B hb h
    have h1 := (memP.mp (mem_inter.mp ha).1).1.1
    have h2 := (memP.mp (mem_inter.mp hb).1).1.1
    simpa only [erase_insert h1,erase_insert h2] using congrArg (fun s => erase s d.e) h
  · intro B hb
    exact ⟨_,(d.remove B hb).1,(d.remove B hb).2⟩
  intro U hu
  rw [prod_insert (memP.mp (mem_inter.mp hu).1).1.1]

lemma project {m : α → ℕ} (hm : ∀ x, 0 < m x) {a b : Copies m}
    (ne : a ≠ b) (ea : a.fst = d.e) (fb : b.fst = d.f)
    (ha : m a.fst=1) (hb : m b.fst=1) (U : Finset (Copies m)) :
    U ∈ (⟨d.M.comap Sigma.fst,a,b,ne⟩ : Pair (Copies m)).W ↔
      U.image Sigma.fst ∈ d.W ∧ Set.InjOn Sigma.fst (↑U : Set (Copies m)) := by
  have he : d.e ∈ U.image Sigma.fst ↔ a ∈ U := ea ▸ marked a ha U
  have hf : d.f ∈ U.image Sigma.fst ↔ b ∈ U := fb ▸ marked b hb U
  simp only [W,mem_inter,memP,memQ,Clean,he,hf,Base]
  by_cases h1 : a ∈ U
  · simp [h1]
  by_cases h2 : b ∈ U
  · simp [h2]
  have h3 : d.e ∉ Sigma.fst '' (↑U : Set (Copies m)) := by rw [← coe_image]; exact mt he.mp h1
  have h4 : d.f ∉ Sigma.fst '' (↑U : Set (Copies m)) := by rw [← coe_image]; exact mt hf.mp h2
  simp only [h1,h2,not_false_eq_true,true_and,coe_insert,proj_base d.M (fst_surj hm),
    Set.injOn_insert (show a ∉ (↑U : Set (Copies m)) from h1),
    Set.injOn_insert (show b ∉ (↑U : Set (Copies m)) from h2),
    Set.image_insert_eq,coe_image,ea,fb,h3,h4]
  tauto

lemma count_W {m : α → ℕ} (hm : ∀ x, 0 < m x) {a b : Copies m}
    (ne : a ≠ b) (ea : a.fst = d.e) (fb : b.fst = d.f)
    (ha : m a.fst=1) (hb : m b.fst=1) :
    ((⟨d.M.comap Sigma.fst,a,b,ne⟩ : Pair (Copies m)).W.card:ℝ) =
    ∑ U ∈ d.W, ∏ i ∈ U, (m i:ℝ) := by
  let H := (⟨d.M.comap Sigma.fst,a,b,ne⟩ : Pair (Copies m)).W
  let p (U : Finset (Copies m)) := U.image Sigma.fst
  have h (U) : U ∈ H ↔ p U ∈ d.W ∧ Set.InjOn Sigma.fst (U : Set (Copies m)) :=
    d.project hm ne ea fb ha hb _
  have hp : Set.MapsTo p ↑H ↑d.W := fun U hu => ((h U).mp hu).1
  have h' (B) (hb : B ∈ d.W) : H.filter (fun U => p U = B) = fibers m B := by
    ext U
    rw [mem_filter,mem_fibers,h]
    change (p U ∈ d.W ∧ _) ∧ p U = B ↔ p U = B ∧ _
    grind
  change (H.card:ℝ) = _
  rw [card_eq_sum_card_fiberwise hp,Nat.cast_sum]
  exact sum_congr rfl fun B hb => by rw [h' B hb,fiber_size,Nat.cast_prod]

lemma strip_clip (m : α → ℕ) :
    (∑ U ∈ d.W, ∏ i ∈ U, (clip d.e d.f m i : ℝ)) =
    ∑ U ∈ d.W, ∏ i ∈ U, (m i:ℝ) := by
  apply sum_congr rfl
  intro U hu
  obtain ⟨he,hf⟩ := (memP.mp (mem_inter.mp hu).1).1
  apply prod_congr rfl
  intro i hi
  rw [clip,if_neg (by grind)]

lemma integral (m : α → ℕ) (hm : ∀ i, 0 < m i) :
    let N := mass d.M (fun i => m i) d.e d.f
    |Real.sqrt (N true false*N false true) - Real.sqrt (N true true*N false false)| ≤
    Real.sqrt (swapMass d.M d.e d.f (fun i => m i)*swapMass d.M d.f d.e (fun i => m i)) := by
  let n := clip d.e d.f m
  have hp (i) : 0 < n i := by unfold n clip; split <;> simp [hm]
  let a : Copies n := ⟨d.e,0,hp d.e⟩
  let b : Copies n := ⟨d.f,0,hp d.f⟩
  have ha : n a.fst=1 := by simp [a,n,clip]
  have hb : n b.fst=1 := by simp [b,n,clip]
  have hne : a ≠ b := fun h => d.ne (congrArg Sigma.fst h)
  let l : Pair (Copies n) := ⟨d.M.comap Sigma.fst,a,b,hne⟩
  have h := l.overlap_all
  rw [← l.c10,← l.c01,← l.c11,← l.c00] at h
  have hW := d.count_W hp hne rfl rfl ha hb
  rw [hW] at h
  simp only [l,mass_count d.M hp a b ha hb,a,b,n,d.strip_clip] at h
  have hs : swapMass d.M d.f d.e (fun i => m i) =
      (m d.f:ℝ) * ∑ U ∈ d.W, ∏ i ∈ U, (m i:ℝ) := by
    have hf := d.flip.event_stripped (fun i => m i)
    rw [W,flip_P,flip_Q,inter_comm] at hf
    exact hf
  dsimp only
  simp only [mark_out d.M d.e d.f d.ne m,Bool.false_eq_true,if_false,if_true,one_mul,mul_one,
    d.event_stripped,hs]
  rw [mul_mul_mul_comm, mul_assoc ((m d.e:ℝ)*m d.f),mul_mul_mul_comm (m d.e:ℝ) _ (m d.f:ℝ)]
  have hpos : 0 ≤ (m d.e:ℝ)*m d.f := by positivity
  rw [Real.sqrt_mul hpos,Real.sqrt_mul hpos,Real.sqrt_mul hpos,← mul_sub,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_mul_self (by positivity)]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

end Pair

end Corr
