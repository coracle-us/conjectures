import Lift
/-! Two uniform blocks, one free coordinate and one zero coordinate before the lift. -/
noncomputable section
open Finset Module
namespace Corr.DW

abbrev Block (r : ℕ) := Fin (2*r)
abbrev Ground (r : ℕ) := (Block r ⊕ Block r) ⊕ Bool
abbrev U (K : Type*) (r : ℕ) := Fin r → K
abbrev Space (K : Type*) (r : ℕ) := U K r × U K r

variable {r : ℕ}
def pack (A B : Finset (Block r)) (T : Finset Bool) : Finset (Ground r) :=
  (A.disjSum B).disjSum T

lemma size (A B : Finset (Block r)) (T : Finset Bool) :
    (pack A B T).card = A.card+B.card+T.card := by simp [pack]

variable (K : Type*) [Field K] [Infinite K]
def nodes (r : ℕ) (i : Option (Block r)) : K :=
  Infinite.natEmbedding K (match i with | none => 0 | some j => j.val+1)

omit [Field K] in
lemma nodes_inj (r : ℕ) : Function.Injective (nodes K r) := by
  intro i j h
  have he := (Infinite.natEmbedding K).injective h
  cases i <;> cases j <;> simp_all
  exact Fin.ext he

def coord (r : ℕ) (i : Block r) := moment K r (nodes K r (some i))
def extra (r : ℕ) := moment K r (nodes K r none)

def Separates (A : Finset (Block r)) (T : Finset Bool) :=
  ∀ x : U K r, (∀ i ∈ A, coord K r i x = 0) → (true ∈ T → extra K r x = 0) → x = 0

lemma ordinary (A : Finset (Block r)) (h : r ≤ A.card) {x : U K r}
    (hx : ∀ i ∈ A, coord K r i x = 0) : x = 0 :=
  (moment_full (r := r) ((nodes_inj K r).comp (Option.some_injective _)) A).mpr h x hx

lemma separates_iff (A : Finset (Block r)) (T : Finset Bool) :
    Separates K A T ↔ r ≤ A.card + if true ∈ T then 1 else 0 := by
  by_cases ht : true ∈ T
  · let emb : Block r ↪ Option (Block r) := ⟨some,Option.some_injective _⟩
    let B := insert none (A.map emb)
    have hsize : B.card = A.card+1 := by
      rw [card_insert_of_notMem (by simp [emb]),card_map]
    rw [if_pos ht,← hsize,← moment_full (nodes_inj K r)]
    unfold Full Separates
    constructor
    · intro h x hx
      apply h x
      · exact fun i hi => hx _ (mem_insert_of_mem (mem_map_of_mem emb hi))
      exact fun _ => hx none (mem_insert_self _ _)
    intro h x hx he
    apply h x
    intro i hi
    rcases mem_insert.mp hi with rfl | ha
    · exact he ht
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
    exact hx j hj
  rw [if_neg ht,add_zero,← moment_full ((nodes_inj K r).comp (Option.some_injective _))]
  simp only [Separates,ht,false_implies,forall_true_left,Full,Function.comp_apply,mem_coe,coord]

def columns (r : ℕ) : Ground r → Space K r →ₗ[K] K
  | .inl (.inl i) => (coord K r i).comp (LinearMap.fst K _ _)
  | .inl (.inr i) => (coord K r i).comp (LinearMap.snd K _ _)
  | .inr true => (extra K r).comp (LinearMap.fst K _ _) +
                   (extra K r).comp (LinearMap.snd K _ _)
  | .inr false => 0

lemma zero_iff (A B : Finset (Block r)) (T : Finset Bool) (x y : U K r) :
    (∀ i ∈ pack A B T, columns K r i (x,y) = 0) ↔
      (∀ i ∈ A, coord K r i x = 0) ∧ (∀ i ∈ B, coord K r i y = 0) ∧
      (true ∈ T → extra K r x + extra K r y = 0) := by
  constructor
  · intro h
    exact ⟨fun i hi => h (.inl (.inl i)) (by simp [pack,hi]),
      fun i hi => h (.inl (.inr i)) (by simp [pack,hi]),
      fun ht => h (.inr true) (by simp [pack,ht])⟩
  rintro ⟨hx,hy,ht⟩ ( (i|i) | (_|_) ) hi
  · exact hx i (by simpa [pack] using hi)
  · exact hy i (by simpa [pack] using hi)
  · rfl
  · exact ht (by simpa [pack] using hi)

lemma full_iff (A B : Finset (Block r)) (T : Finset Bool)
    (hcard : A.card+B.card+T.card=2*r+1) :
    Full (columns K r) (pack A B T) ↔
      r ≤ A.card+(if true ∈ T then 1 else 0) ∧ r ≤ B.card+(if true ∈ T then 1 else 0) := by
  rw [← separates_iff K,← separates_iff K]
  constructor
  · intro h
    constructor
    · intro x hx he
      have hh := h (x,0) ((zero_iff K _ _ _ _ _).mpr
        ⟨hx,by simp,fun ht => by simp [he ht]⟩)
      exact congrArg Prod.fst hh
    intro y hy he
    have hh := h (0,y) ((zero_iff K _ _ _ _ _).mpr
      ⟨by simp,hy,fun ht => by simp [he ht]⟩)
    exact congrArg Prod.snd hh
  rintro ⟨hl,hr⟩ ⟨x,y⟩ h
  obtain ⟨hx,hy,he⟩ := (zero_iff K _ _ _ _ _).mp h
  have ht : T.card ≤ 2 := by simpa using T.card_le_univ
  have h' : r ≤ A.card ∨ r ≤ B.card := by omega
  rcases h' with ha|hb
  · have h0 := ordinary K A ha hx
    exact Prod.ext h0 (hr y hy (fun ht => by simpa [h0] using he ht))
  have h0 := ordinary K B hb hy
  exact Prod.ext (hl x hx (fun ht => by simpa [h0] using he ht)) h0

def Counts (A B : Finset (Block r)) (T : Finset Bool) : Prop :=
  A.card+B.card+T.card=2*r+1 ∧
    r ≤ A.card+(if true ∈ T then 1 else 0) ∧ r ≤ B.card+(if true ∈ T then 1 else 0)

theorem exists_blocks (r : ℕ) :
    ∃ (M : Matroid (Ground r)) (u : Ground r → (Space K r × K) →ₗ[K] K),
      Represents M u ∧ ∀ (A B : Finset (Block r)) T, M.IsBase ↑(pack A B T) ↔ Counts A B T := by
  obtain ⟨u,h⟩ := generic_lift (columns K r)
  have he (A B : Finset (Block r)) (T) : Function.Bijective (eval u (pack A B T)) ↔ Counts A B T := by
    rw [h,size,show finrank K (Space K r) = 2*r by simp [Space,U,finrank_prod,two_mul]]
    exact and_congr_right fun h' => full_iff K A B T h'
  have hb : ∃ A, Function.Bijective (eval u A) := by
    obtain ⟨B,_,hc⟩ := exists_subset_card_eq
      (show r ≤ (univ : Finset (Block r)).card by simp [Block]; omega)
    refine ⟨_,(he B B {false}).mpr ?_⟩
    simp [Counts,hc,two_mul]
  exact ⟨represented u hb,u,represented_ok u hb,he⟩
end Corr.DW
