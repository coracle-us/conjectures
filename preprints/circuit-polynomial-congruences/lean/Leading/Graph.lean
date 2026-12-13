import Leading.Normalize
import Leading.Assembly
/-! Normalization of the loopless complete graph. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Equiv Polynomial AlonTarsiOrders Connected
variable {A : Type} [DecidableEq A] [Fintype A] {H G : Pile A} {t : Finset A}

open Rotation (Arc)
def P (n : ℕ) := reflect (n.choose 2) (circuitPolyStar n)
def edges (A : Type) [Fintype A] := powersetCard 2 (univ : Finset A)

omit [DecidableEq A] in
lemma pair_edges : pairs (edges A) := fun _ h => (mem_powersetCard.mp h).2

lemma chosen (S : Finset A) : present (edges A) S = powersetCard 2 S := by
  ext t
  simp [present,edges,mem_powersetCard,and_comm]

def identify (S : Finset A) : Arc S ≃ Dart (powersetCard 2 S) :=
  Equiv.ofBijective (fun e =>
    ⟨(e.val.1.val,e.val.2.val),mem_powersetCard.mpr
      ⟨insert_subset e.val.1.property (singleton_subset_iff.mpr e.val.2.property),
        card_pair (fun h => e.property (Subtype.ext h))⟩⟩)
    (by
      constructor
      · intro e j h
        have he := congrArg (fun z : Dart (powersetCard 2 S) => z.val) h
        exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst he))
          (Subtype.ext (congrArg Prod.snd he)))
      · intro e
        have hs := (mem_powersetCard.mp e.property).1
        have hp : pairs (powersetCard 2 S) := fun _ h => (mem_powersetCard.mp h).2
        exact ⟨⟨(⟨_,hs (mem_insert_self ..)⟩,⟨_,hs (mem_insert_of_mem (mem_singleton_self _))⟩),
          fun h => hp.ne e (congrArg Subtype.val h)⟩,rfl⟩)

lemma card_eval (S : Finset A) : full (powersetCard 2 S) = circuitPolyStar #S := by
  classical
  rw [← Terraces.poly_card S _ (Fintype.card_coe _)]
  unfold full total Rotation.poly
  apply Eq.trans (Equiv.sum_comp (identify S).permCongr
    (Connected.weight (duo A) id (powersetCard 2 S))).symm
  apply sum_congr rfl
  intro π _
  have he : system _ ((identify S).permCongr π) ↔ Rotation.valid π := by
    change Rotation.routes (fun e : Dart (powersetCard 2 S) => e.val) ((identify S).permCongr π) ↔ _
    rw [Rotation.routes_congr]
    exact forall_congr' fun _ => Subtype.val_injective.eq_iff
  exact if_congr he (congrArg (fun n => (X:ℤ[X])^n) (numCycles_permCongr ..)) rfl

lemma read_norm (S : Finset A) : normFull (powersetCard 2 S) = P #S := by
  rw [normFull,card_eval,card_powersetCard,P]

lemma complete (n : ℕ) : normFull (edges (Fin n)) = P n := by
  rw [edges,read_norm,card_univ,Fintype.card_fin]

theorem bounded (n : ℕ) : (circuitPolyStar n).natDegree ≤ n.choose 2 := by
  have h := full_le (pair_edges (A:=Fin n))
  rwa [edges,card_eval,card_powersetCard,card_univ,Fintype.card_fin] at h

theorem head_one (n : ℕ) : X ∣ P n - 1 := by
  rw [← complete]
  exact normal pair_edges

theorem tiny {n : ℕ} (h : n ≤ 2) : P n = 1 := by
  rw [← complete]
  have hh : #(edges (Fin n)) ≤ 1 := by
    rw [edges,card_powersetCard,card_univ,Fintype.card_fin]
    interval_cases n <;> decide
  rcases (edges (Fin n)).eq_empty_or_nonempty with he|⟨t,ht⟩
  · rw [he,norm_empty]
  · have hc : #(edges (Fin n)) = 1 := le_antisymm hh (card_pos.mpr ⟨_,ht⟩)
    obtain ⟨u,hu⟩ := card_eq_one.mp hc
    have hs : pairs ({u} : Pile (Fin n)) := hu ▸ pair_edges
    rw [hu,show ({u}:Pile (Fin n)) = insert u ∅ by rfl,recurrence hs (notMem_empty _)]
    simp [norm_empty,weight_one (hs u (mem_singleton_self _))]

variable {R : Type} [CommRing R] {φ : ℤ[X] →+* R}

lemma unit_of (hx : IsNilpotent (φ X)) {f : ℤ[X]} (hf : X ∣ f - 1) : IsUnit (φ f) := by
  obtain ⟨q,hq⟩ := hf
  obtain ⟨k,hk⟩ := hx
  have he : IsNilpotent (φ X * φ q) := ⟨k,by rw [mul_pow,hk,zero_mul]⟩
  rw [eq_add_of_sub_eq hq,add_comm,map_add,map_one,map_mul]
  exact he.isUnit_one_add

lemma edge_model (hx : IsNilpotent (φ X)) :
    Assembly (φ X) (edges A) (φ ∘ normFull) (φ ∘ normPiece) := by
  constructor
  · exact fun _ h => unit_of hx (normal (smaller pair_edges h))
  · intro G hG t ht hn
    simp only [Function.comp_apply,recurrence (smaller pair_edges (insert_subset ht hG)) hn,
      map_sum,map_mul]
  · intro H t hH _ ht
    have h := smaller pair_edges hH
    rw [card_sdiff_of_subset (subset_area ht),h _ ht,← map_pow]
    exact map_dvd φ (weight h ht)

lemma edge_eval (φ : ℤ[X] →+* R) (S : Finset A) :
    onSet (φ ∘ normFull) (edges A) S = φ (P #S) := by
  rw [onSet,chosen,Function.comp_apply,read_norm]

end Leading
