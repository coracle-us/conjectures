import Leading.Planar
/-! Top-degree filtration of the full and connected enumerators. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Equiv Polynomial AlonTarsiOrders Connected
variable {A : Type} [DecidableEq A] [Fintype A] {H G : Pile A} {t : Finset A}

omit [Fintype A] [DecidableEq A] in
lemma smaller (h : pairs G) (he : H ⊆ G) : pairs H := fun _ hu => h _ (he hu)

lemma piece_le (h : pairs G) (ht : t ∈ G) : (piece G).natDegree ≤ #G :=
  (piece_degree h ht).trans (Nat.sub_le _ _)

omit [Fintype A] in
lemma add_size (hn : t ∉ G) (hs : H ⊆ G) :
    #(insert t G) = #(insert t H) + #(G \ H) := by
  rw [card_insert_of_notMem hn,card_insert_of_notMem (fun he => hn (hs he)),
    card_sdiff_of_subset hs]
  have := card_le_card hs
  omega

lemma decompose (hn : t ∉ G) : full (insert t G) =
    ∑ H ∈ G.powerset, piece (insert t H) * full (G \ H) := component _ _ hn

theorem full_le (h : pairs G) : (full G).natDegree ≤ #G := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with rfl|⟨u,hu⟩
    · simp [full,total_empty]
    suffices ∀ (H : Pile A), u ∉ H → insert u H = G → (full G).natDegree ≤ #G from
      this _ (notMem_erase u G) (insert_erase hu)
    rintro H hn rfl
    rw [decompose hn]
    apply natDegree_sum_le_of_forall_le
    intro J hj
    have hs := mem_powerset.mp hj
    have hd : H \ J ⊂ insert u H := Finset.ssubset_of_subset_of_ssubset sdiff_subset (ssubset_insert hn)
    rw [add_size hn hs]
    exact (natDegree_mul_le).trans (Nat.add_le_add
      (piece_le (smaller h (insert_subset (mem_insert_self ..) (hs.trans (subset_insert ..))))
        (mem_insert_self ..)) (ih _ hd (smaller h hd.1)))

lemma reflect_sum {I : Type} (n : ℕ) (S : Finset I) (f : I → ℤ[X]) :
    reflect n (∑ i ∈ S, f i) = ∑ i ∈ S, reflect n (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi,reflect_add,ih,sum_insert hi]

def normFull (G : Pile A) := reflect #G (full G)
def normPiece (G : Pile A) := reflect #G (piece G)

lemma recurrence (h : pairs (insert t G)) (hn : t ∉ G) : normFull (insert t G) =
    ∑ H ∈ G.powerset, normPiece (insert t H) * normFull (G \ H) := by
  rw [normFull,decompose hn,reflect_sum]
  apply sum_congr rfl
  intro H hH
  have hs := mem_powerset.mp hH
  have he := smaller h (insert_subset (mem_insert_self ..) (hs.trans (subset_insert ..)))
  rw [add_size hn hs]
  exact reflect_mul _ _ (piece_le he (mem_insert_self ..))
    (full_le (smaller h (sdiff_subset.trans (subset_insert ..))))

lemma weight (h : pairs G) (ht : t ∈ G) : X^(#(area G)-2) ∣ normPiece G := by
  classical
  rw [normPiece,piece_eq,reflect_sum]
  apply Finset.dvd_sum
  intro d hd
  obtain ⟨_,hh,hv⟩ := mem_filter.mp hd
  have h₀ := euler h ht hh hv
  have hvv := vertices h ht
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_reflect,revAt_le (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_X_pow]
  omega

lemma weight_one (ht : #t = 2) : normPiece {t} = 1 := by
  rw [normPiece,single ht,card_singleton,reflect_one_X]

lemma norm_empty : normFull (∅ : Pile A) = 1 := by
  simp [normFull,full,total_empty]

theorem normal (h : pairs G) : X ∣ normFull G - 1 := by
  induction G using Finset.induction_on with
  | empty => simp [norm_empty]
  | @insert t G ht ih =>
    have hs := smaller h (subset_insert t G)
    rw [recurrence h ht,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset G)),
      sdiff_empty,show insert t (∅ : Pile A) = {t} from rfl,weight_one (h _ (mem_insert_self ..)),
      one_mul,add_sub_right_comm]
    apply dvd_add (ih hs)
    apply Finset.dvd_sum
    intro H hH
    obtain ⟨hne,hj⟩ := mem_erase.mp hH
    have hh := mem_powerset.mp hj
    have he := smaller h (insert_subset (mem_insert_self ..) (hh.trans (subset_insert ..)))
    have hc : 2 ≤ #(insert t H) := by
      rw [card_insert_of_notMem (fun e => ht (hh e))]
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
      omega
    have hv := he.size hc
    exact dvd_mul_of_dvd_left ((dvd_pow_self _ (by omega : #(area (insert t H)) - 2 ≠ 0)).trans
      (weight he (mem_insert_self ..))) _

end Leading
