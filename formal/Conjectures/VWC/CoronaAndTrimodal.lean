import Conjectures.VWC.Defs
import Conjectures.VWC.BipartiteDisproofs

/-!
# Corona Counterexamples (`α = 1721`, `1973`, Baker `2037`) and Trimodal Bipartite Witness (`α = 7602`)

Certifies inside Lean 4 + Mathlib (`SimpleGraph`, `IsCoronaGraph`, `IsVeryWellCovered`, `IsBipartite`,
`Connected`, `Polynomial ℕ`, zero-`sorry`, zero-escape):

1. `disproof_corona_lc_1721`: `((86 * K_14) ∨ E_517) ∘ K_1` (`α = 1721`, `|V| = 3442`),
   connected corona VWC graph, `¬ IsLogConcave`, exact LC failure `{645}`, exact peak `{947}`.
2. `disproof_corona_uni_1973`: `((126 * K_10 ∪ 10 * K_11) ∨ E_603) ∘ K_1` (`α = 1973`, `|V| = 3946`),
   connected corona VWC graph improving Baker's 4,074-vertex corona by 64 in `α` / 128 in `|V|`,
   `¬ IsUnimodal ∧ ¬ IsLogConcave`, exact global peaks `{1061, 1069}`, exact dip `{1066}`,
   exact LC failures `{1063..1067}`.
3. `baker_corona_uni_2037`: Lucas Baker's July 2026 connected corona
   `((39 * K_11 ∪ 85 * K_12) ∨ E_588) ∘ K_1` (`α = 2037`, `|V| = 4074`),
   `¬ IsUnimodal ∧ ¬ IsLogConcave`, exact global peaks `{1086, 1101}`, exact dip `{1095}`,
   exact LC failures `{1090..1098}`.
4. `trimodal_bip_7602`: Explicit 3-layer connected bipartite VWC preorder chain
   `(900 * K_{4,4}) → (450 * K_{4,4} ∪ 734 * K_2) → (1468 * K_2)` (`α = 7602`, `|V| = 15204`),
   proving `HasAtLeastLStrictModes (indepPoly G) 3` with strict interior peaks `{3874, 3952, 4027}`
   separated by strict interior dips `{3906, 4005}`.
-/

namespace Conjectures.VWC

open SimpleGraph Polynomial

/-! ### Part A: Mixed-Clique Corona Join Family `((a₁ K_{d₁} ∪ a₂ K_{d₂}) ∨ E_b) ∘ K₁` -/

/-- `a` disjoint copies of `G` on vertex type `Fin a × U`. -/
def multiDisjointUnion {U : Type*} (a : ℕ) (G : SimpleGraph U) : SimpleGraph (Fin a × U) where
  Adj v w := v.1 = w.1 ∧ G.Adj v.2 w.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v.2 h.2⟩

/-- Corona of `a` disjoint copies of `G` has independence polynomial `I(G ∘ K₁; x)^a`. -/
theorem indepPoly_corona_multiDisjointUnion {U : Type*} [Fintype U]
    (a : ℕ) (G : SimpleGraph U) :
    indepPoly (coronaGraph (multiDisjointUnion a G)) = (indepPoly (coronaGraph G)) ^ a := by
  induction a with
  | zero =>
    rw [pow_zero]
    classical
    rw [indepPoly_coronaGraph]
    have hfilt :
        ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 0 × U) =>
            (multiDisjointUnion 0 G).IsIndepSet (S : Set (Fin 0 × U))),
          (Polynomial.X : Polynomial ℕ) ^ S.card *
            (1 + Polynomial.X) ^ (Fintype.card (Fin 0 × U) - S.card) =
        ∑ S ∈ ({∅} : Finset (Finset (Fin 0 × U))),
          (Polynomial.X : Polynomial ℕ) ^ S.card *
            (1 + Polynomial.X) ^ (Fintype.card (Fin 0 × U) - S.card) := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro _
        ext ⟨i, _⟩
        exact Fin.elim0 i
      · rintro rfl
        simp [SimpleGraph.isIndepSet_iff]
    rw [hfilt, Finset.sum_singleton]
    simp
  | succ a ih =>
    let eVert : (Fin (a + 1) × U) ≃ (Fin a × U) ⊕ U :=
      { toFun := fun ⟨i, u⟩ => Fin.lastCases (Sum.inr u) (fun j => Sum.inl (j, u)) i
        invFun := fun s =>
          match s with
          | Sum.inl (j, u) => (j.castSucc, u)
          | Sum.inr u => (Fin.last a, u)
        left_inv := by
          rintro ⟨i, u⟩
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := by
          rintro (⟨j, u⟩ | u) <;> simp }
    let eCor : coronaGraph (multiDisjointUnion (a + 1) G) ≃g
               coronaGraph (disjointUnion (multiDisjointUnion a G) G) :=
      { toEquiv := eVert.prodCongr (Equiv.refl Bool)
        map_rel_iff' := by
          rintro ⟨⟨i₁, u₁⟩, b₁⟩ ⟨⟨i₂, u₂⟩, b₂⟩
          cases b₁ <;> cases b₂
          · refine Fin.lastCases ?_ (fun j₁ => ?_) i₁ <;>
            refine Fin.lastCases ?_ (fun j₂ => ?_) i₂ <;>
            simp [coronaGraph, disjointUnion, multiDisjointUnion, eVert,
              Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
          · refine Fin.lastCases ?_ (fun j₁ => ?_) i₁ <;>
            refine Fin.lastCases ?_ (fun j₂ => ?_) i₂ <;>
            simp [coronaGraph, eVert, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
          · refine Fin.lastCases ?_ (fun j₁ => ?_) i₁ <;>
            refine Fin.lastCases ?_ (fun j₂ => ?_) i₂ <;>
            simp [coronaGraph, eVert, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
          · simp [coronaGraph] }
    rw [indepPoly_congr eCor, indepPoly_corona_disjointUnion, ih, pow_succ]

/-- Skeleton vertex type for `((a₁ K_{d₁} ∪ a₂ K_{d₂}) ∨ E_b)`. -/
abbrev TwoCliqueSkelIdx (a₁ d₁ a₂ d₂ b : ℕ) :=
  ((Fin a₁ × Fin d₁) ⊕ (Fin a₂ × Fin d₂)) ⊕ Fin b

/-- Skeleton graph `H = (a₁ K_{d₁} ∪ a₂ K_{d₂}) ∨ E_b`. -/
def twoCliqueSkeleton (a₁ d₁ a₂ d₂ b : ℕ) : SimpleGraph (TwoCliqueSkelIdx a₁ d₁ a₂ d₂ b) :=
  graphJoin
    (disjointUnion
      (multiDisjointUnion a₁ (⊤ : SimpleGraph (Fin d₁)))
      (multiDisjointUnion a₂ (⊤ : SimpleGraph (Fin d₂))))
    (⊥ : SimpleGraph (Fin b))

/-- Corona graph `((a₁ K_{d₁} ∪ a₂ K_{d₂}) ∨ E_b) ∘ K₁`. -/
def twoCliqueCorona (a₁ d₁ a₂ d₂ b : ℕ) :
    SimpleGraph (TwoCliqueSkelIdx a₁ d₁ a₂ d₂ b × Bool) :=
  coronaGraph (twoCliqueSkeleton a₁ d₁ a₂ d₂ b)

theorem twoCliqueCorona_isCoronaGraph (a₁ d₁ a₂ d₂ b : ℕ) :
    IsCoronaGraph (twoCliqueCorona a₁ d₁ a₂ d₂ b) :=
  coronaGraph_isCoronaGraph _

theorem twoCliqueCorona_vwc (a₁ d₁ a₂ d₂ b : ℕ) :
    IsVeryWellCovered (twoCliqueCorona a₁ d₁ a₂ d₂ b) :=
  coronaGraph_vwc _

theorem twoCliqueCorona_indepNum (a₁ d₁ a₂ d₂ b : ℕ) :
    (twoCliqueCorona a₁ d₁ a₂ d₂ b).indepNum = a₁ * d₁ + a₂ * d₂ + b := by
  rw [twoCliqueCorona, coronaGraph_indepNum]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem twoCliqueCorona_card (a₁ d₁ a₂ d₂ b : ℕ) :
    Fintype.card (TwoCliqueSkelIdx a₁ d₁ a₂ d₂ b × Bool) = 2 * (a₁ * d₁ + a₂ * d₂ + b) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  ring

theorem twoCliqueCorona_connected {a₁ d₁ a₂ d₂ b : ℕ}
    (hL : 1 ≤ a₁ * d₁ + a₂ * d₂) (hb : 1 ≤ b) :
    (twoCliqueCorona a₁ d₁ a₂ d₂ b).Connected := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have : Nonempty ((Fin a₁ × Fin d₁) ⊕ (Fin a₂ × Fin d₂)) := by
    by_cases h1 : 0 < a₁ * d₁
    · have ha : 0 < a₁ := Nat.pos_of_mul_pos_right h1
      have hd : 0 < d₁ := Nat.pos_of_mul_pos_left h1
      exact ⟨Sum.inl (⟨0, ha⟩, ⟨0, hd⟩)⟩
    · have h2 : 0 < a₂ * d₂ := by omega
      have ha : 0 < a₂ := Nat.pos_of_mul_pos_right h2
      have hd : 0 < d₂ := Nat.pos_of_mul_pos_left h2
      exact ⟨Sum.inr (⟨0, ha⟩, ⟨0, hd⟩)⟩
  exact coronaGraph_connected (graphJoin_connected _ _)

/-- Exact closed-form evaluation of `I(twoCliqueCorona a₁ d₁ a₂ d₂ b; x)`. -/
def evalTwoCliqueCorona (a₁ d₁ a₂ d₂ b x : ℕ) : ℕ :=
  let m := a₁ * d₁ + a₂ * d₂ + b
  (1 + x) ^ b *
    ((1 + x) ^ (d₁ - 1) * (1 + (d₁ + 1) * x)) ^ a₁ *
    ((1 + x) ^ (d₂ - 1) * (1 + (d₂ + 1) * x)) ^ a₂ +
  (1 + x) ^ (a₁ * d₁ + a₂ * d₂) * (1 + 2 * x) ^ b -
  (1 + x) ^ m

theorem eval_indepPoly_twoCliqueCorona {a₁ d₁ a₂ d₂ b : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (x : ℕ) :
    (indepPoly (twoCliqueCorona a₁ d₁ a₂ d₂ b)).eval x =
      evalTwoCliqueCorona a₁ d₁ a₂ d₂ b x := by
  have hjoin := indepPoly_corona_graphJoin
    (disjointUnion
      (multiDisjointUnion a₁ (⊤ : SimpleGraph (Fin d₁)))
      (multiDisjointUnion a₂ (⊤ : SimpleGraph (Fin d₂))))
    (⊥ : SimpleGraph (Fin b))
  rw [indepPoly_corona_disjointUnion,
      indepPoly_corona_multiDisjointUnion,
      indepPoly_corona_multiDisjointUnion,
      indepPoly_corona_top hd₁,
      indepPoly_corona_top hd₂,
      indepPoly_corona_bot] at hjoin
  have hev := congrArg (Polynomial.eval x) hjoin
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] at hev
  dsimp only [twoCliqueCorona, twoCliqueSkeleton, evalTwoCliqueCorona] at hev ⊢
  have hmul : (1 + x) ^ b *
      (((1 + x) ^ (d₁ - 1) * (1 + (d₁ + 1) * x)) ^ a₁ *
       ((1 + x) ^ (d₂ - 1) * (1 + (d₂ + 1) * x)) ^ a₂) =
      (1 + x) ^ b *
      ((1 + x) ^ (d₁ - 1) * (1 + (d₁ + 1) * x)) ^ a₁ *
      ((1 + x) ^ (d₂ - 1) * (1 + (d₂ + 1) * x)) ^ a₂ := by ring
  rw [hmul] at hev
  omega

/-! ### Kernel-Verified Corona Counterexamples (`α = 1721`, `1973`, and Baker `2037`) -/

/-- Fast `fastPow`-based evaluator for `twoCliqueCorona a₁ d₁ a₂ d₂ b` (zero `Nat.pow`). -/
def evalTwoCliqueCoronaFast (a₁ d₁ a₂ d₂ b x : ℕ) : ℕ :=
  let m := a₁ * d₁ + a₂ * d₂ + b
  fastPow (1 + x) b *
    fastPow (fastPow (1 + x) (d₁ - 1) * (1 + (d₁ + 1) * x)) a₁ *
    fastPow (fastPow (1 + x) (d₂ - 1) * (1 + (d₂ + 1) * x)) a₂ +
  fastPow (1 + x) (a₁ * d₁ + a₂ * d₂) * fastPow (1 + 2 * x) b -
  fastPow (1 + x) m

theorem evalTwoCliqueCoronaFast_eq {a₁ d₁ a₂ d₂ b : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hm : a₁ * d₁ + a₂ * d₂ + b < 65536) (ha₁ : a₁ < 65536) (ha₂ : a₂ < 65536)
    (hd₁' : d₁ < 65536) (hd₂' : d₂ < 65536) (x : ℕ) :
    evalTwoCliqueCoronaFast a₁ d₁ a₂ d₂ b x = (indepPoly (twoCliqueCorona a₁ d₁ a₂ d₂ b)).eval x := by
  rw [eval_indepPoly_twoCliqueCorona hd₁ hd₂]
  unfold evalTwoCliqueCoronaFast evalTwoCliqueCorona
  dsimp only
  rw [fastPow_eq_pow (1 + x) b (by omega),
      fastPow_eq_pow (1 + x) (d₁ - 1) (by omega),
      fastPow_eq_pow _ a₁ ha₁,
      fastPow_eq_pow (1 + x) (d₂ - 1) (by omega),
      fastPow_eq_pow _ a₂ ha₂,
      fastPow_eq_pow (1 + x) (a₁ * d₁ + a₂ * d₂) (by omega),
      fastPow_eq_pow (1 + 2 * x) b (by omega),
      fastPow_eq_pow (1 + x) (a₁ * d₁ + a₂ * d₂ + b) hm]

/-- Pure kernel check for `G_cor_lc = ((86 K_14) ∨ E_517) ∘ K_1` (`α = 1721`, `|V| = 3442`). -/
theorem kernel_check_cor_1721 :
    evalTwoCliqueCoronaFast 86 14 0 1 517 1 < (1 <<< 2048) ∧
    scanPacked 2048 1721 (evalTwoCliqueCoronaFast 86 14 0 1 517 (1 <<< 2048)) =
      ([947], [], [645]) := by
  decide

/-- Pure kernel check for `G_cor_uni = ((126 K_10 ∪ 10 K_11) ∨ E_603) ∘ K_1` (`α = 1973`, `|V| = 3946`). -/
theorem kernel_check_cor_1973 :
    evalTwoCliqueCoronaFast 126 10 10 11 603 1 < (1 <<< 2350) ∧
    scanPacked 2350 1973 (evalTwoCliqueCoronaFast 126 10 10 11 603 (1 <<< 2350)) =
      ([1061, 1069], [1066], [1063, 1064, 1065, 1066, 1067]) := by
  decide

/-- Pure kernel check for Lucas Baker's July 2026 corona `((39 K_11 ∪ 85 K_12) ∨ E_588) ∘ K_1`
    (`α = 2037`, `|V| = 4074`). -/
theorem kernel_check_baker_2037 :
    evalTwoCliqueCoronaFast 39 11 85 12 588 1 < (1 <<< 2400) ∧
    scanPacked 2400 2037 (evalTwoCliqueCoronaFast 39 11 85 12 588 (1 <<< 2400)) =
      ([1086, 1101], [1095], [1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098]) := by
  decide

/-- Connected Corona Log-Concavity Disproof at `α = 1721`, `|V| = 3442`. -/
theorem disproof_corona_lc_1721 :
    let G := twoCliqueCorona 86 14 0 1 517
    G.Connected ∧ IsCoronaGraph G ∧ IsVeryWellCovered G ∧
    Fintype.card (TwoCliqueSkelIdx 86 14 0 1 517 × Bool) = 3442 ∧ G.indepNum = 1721 ∧
    ¬ IsLogConcave (indepPoly G) ∧
    (∀ k, StrictPeakAt (indepPoly G) k ↔ k = 947) ∧
    (∀ k, 1 ≤ k ∧ k < 1721 ∧ ((indepPoly G).coeff k) ^ 2 <
        (indepPoly G).coeff (k - 1) * (indepPoly G).coeff (k + 1) ↔ k = 645) := by
  intro G
  have hdeg : (indepPoly G).natDegree = 1721 := by
    rw [natDegree_indepPoly, twoCliqueCorona_indepNum]
  have heval1 : evalTwoCliqueCoronaFast 86 14 0 1 517 1 = (indepPoly G).eval 1 :=
    evalTwoCliqueCoronaFast_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) 1
  have hevalB : evalTwoCliqueCoronaFast 86 14 0 1 517 (2 ^ 2048) = (indepPoly G).eval (2 ^ 2048) :=
    evalTwoCliqueCoronaFast_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (2 ^ 2048)
  have hbound : (indepPoly G).eval 1 < 2 ^ 2048 := by
    rw [← heval1, ← one_shiftLeft_eq_two_pow]; exact kernel_check_cor_1721.1
  have hscan : scanPacked 2048 1721 ((indepPoly G).eval (2 ^ 2048)) = ([947], [], [645]) := by
    rw [← hevalB, ← one_shiftLeft_eq_two_pow]; exact kernel_check_cor_1721.2
  have hspec := scanPacked_spec (indepPoly G) 2048 1721 hdeg (by omega) (by omega) hbound
  have hpeaks : ∀ k, StrictPeakAt (indepPoly G) k ↔ k = 947 := by
    intro k; rw [← hspec.1 k, hscan]; simp
  have hlcs : ∀ k, 1 ≤ k ∧ k < 1721 ∧ ((indepPoly G).coeff k) ^ 2 <
      (indepPoly G).coeff (k - 1) * (indepPoly G).coeff (k + 1) ↔ k = 645 := by
    intro k; rw [← hspec.2.2 k, hscan]; simp
  have hnotlc : ¬ IsLogConcave (indepPoly G) := by
    have h645 := (hlcs 645).mpr rfl
    exact not_isLogConcave_of_witness h645.1 h645.2.2
  exact ⟨twoCliqueCorona_connected (by omega) (by omega),
         twoCliqueCorona_isCoronaGraph _ _ _ _ _,
         twoCliqueCorona_vwc _ _ _ _ _,
         by rw [twoCliqueCorona_card],
         twoCliqueCorona_indepNum _ _ _ _ _,
         hnotlc, hpeaks, hlcs⟩

/-- Connected Corona Unimodality Disproof at `α = 1973`, `|V| = 3946` (improves Baker's 4,074 corona). -/
theorem disproof_corona_uni_1973 :
    let G := twoCliqueCorona 126 10 10 11 603
    G.Connected ∧ IsCoronaGraph G ∧ IsVeryWellCovered G ∧
    Fintype.card (TwoCliqueSkelIdx 126 10 10 11 603 × Bool) = 3946 ∧ G.indepNum = 1973 ∧
    ¬ IsUnimodal (indepPoly G) ∧ ¬ IsLogConcave (indepPoly G) ∧
    (∀ k, StrictPeakAt (indepPoly G) k ↔ k = 1061 ∨ k = 1069) ∧
    (∀ k, StrictDipAt (indepPoly G) k ↔ k = 1066) := by
  intro G
  have hdeg : (indepPoly G).natDegree = 1973 := by
    rw [natDegree_indepPoly, twoCliqueCorona_indepNum]
  have heval1 : evalTwoCliqueCoronaFast 126 10 10 11 603 1 = (indepPoly G).eval 1 :=
    evalTwoCliqueCoronaFast_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) 1
  have hevalB : evalTwoCliqueCoronaFast 126 10 10 11 603 (2 ^ 2350) = (indepPoly G).eval (2 ^ 2350) :=
    evalTwoCliqueCoronaFast_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (2 ^ 2350)
  have hbound : (indepPoly G).eval 1 < 2 ^ 2350 := by
    rw [← heval1, ← one_shiftLeft_eq_two_pow]; exact kernel_check_cor_1973.1
  have hscan : scanPacked 2350 1973 ((indepPoly G).eval (2 ^ 2350)) =
      ([1061, 1069], [1066], [1063, 1064, 1065, 1066, 1067]) := by
    rw [← hevalB, ← one_shiftLeft_eq_two_pow]; exact kernel_check_cor_1973.2
  have hspec := scanPacked_spec (indepPoly G) 2350 1973 hdeg (by omega) (by omega) hbound
  have hpeaks : ∀ k, StrictPeakAt (indepPoly G) k ↔ k = 1061 ∨ k = 1069 := by
    intro k; rw [← hspec.1 k, hscan]; simp
  have hdips : ∀ k, StrictDipAt (indepPoly G) k ↔ k = 1066 := by
    intro k; rw [← hspec.2.1 k, hscan]; simp
  have hlcs : 1 ≤ 1063 ∧ 1063 < 1973 ∧ ((indepPoly G).coeff 1063) ^ 2 <
      (indepPoly G).coeff 1062 * (indepPoly G).coeff 1064 := by
    have := (hspec.2.2 1063).mp (by rw [hscan]; simp)
    simpa using this
  exact ⟨twoCliqueCorona_connected (by omega) (by omega),
         twoCliqueCorona_isCoronaGraph _ _ _ _ _,
         twoCliqueCorona_vwc _ _ _ _ _,
         by rw [twoCliqueCorona_card],
         twoCliqueCorona_indepNum _ _ _ _ _,
         not_isUnimodal_of_strictDip ((hdips 1066).mpr rfl),
         not_isLogConcave_of_witness hlcs.1 hlcs.2.2,
         hpeaks, hdips⟩

/-- Independent Lean 4 certification of Lucas Baker's July 2026 connected corona counterexample
    `((39 K_11 ∪ 85 K_12) ∨ E_588) ∘ K_1` (`α = 2037`, `|V| = 4074`). -/
theorem baker_corona_uni_2037 :
    let G := twoCliqueCorona 39 11 85 12 588
    G.Connected ∧ IsCoronaGraph G ∧ IsVeryWellCovered G ∧
    Fintype.card (TwoCliqueSkelIdx 39 11 85 12 588 × Bool) = 4074 ∧ G.indepNum = 2037 ∧
    ¬ IsUnimodal (indepPoly G) ∧ ¬ IsLogConcave (indepPoly G) ∧
    (∀ k, StrictPeakAt (indepPoly G) k ↔ k = 1086 ∨ k = 1101) ∧
    (∀ k, StrictDipAt (indepPoly G) k ↔ k = 1095) := by
  intro G
  have hdeg : (indepPoly G).natDegree = 2037 := by
    rw [natDegree_indepPoly, twoCliqueCorona_indepNum]
  have heval1 : evalTwoCliqueCoronaFast 39 11 85 12 588 1 = (indepPoly G).eval 1 :=
    evalTwoCliqueCoronaFast_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) 1
  have hevalB : evalTwoCliqueCoronaFast 39 11 85 12 588 (2 ^ 2400) = (indepPoly G).eval (2 ^ 2400) :=
    evalTwoCliqueCoronaFast_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (2 ^ 2400)
  have hbound : (indepPoly G).eval 1 < 2 ^ 2400 := by
    rw [← heval1, ← one_shiftLeft_eq_two_pow]; exact kernel_check_baker_2037.1
  have hscan : scanPacked 2400 2037 ((indepPoly G).eval (2 ^ 2400)) =
      ([1086, 1101], [1095], [1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098]) := by
    rw [← hevalB, ← one_shiftLeft_eq_two_pow]; exact kernel_check_baker_2037.2
  have hspec := scanPacked_spec (indepPoly G) 2400 2037 hdeg (by omega) (by omega) hbound
  have hpeaks : ∀ k, StrictPeakAt (indepPoly G) k ↔ k = 1086 ∨ k = 1101 := by
    intro k; rw [← hspec.1 k, hscan]; simp
  have hdips : ∀ k, StrictDipAt (indepPoly G) k ↔ k = 1095 := by
    intro k; rw [← hspec.2.1 k, hscan]; simp
  have hlcs : 1 ≤ 1090 ∧ 1090 < 2037 ∧ ((indepPoly G).coeff 1090) ^ 2 <
      (indepPoly G).coeff 1089 * (indepPoly G).coeff 1091 := by
    have := (hspec.2.2 1090).mp (by rw [hscan]; simp)
    simpa using this
  exact ⟨twoCliqueCorona_connected (by omega) (by omega),
         twoCliqueCorona_isCoronaGraph _ _ _ _ _,
         twoCliqueCorona_vwc _ _ _ _ _,
         by rw [twoCliqueCorona_card],
         twoCliqueCorona_indepNum _ _ _ _ _,
         not_isUnimodal_of_strictDip ((hdips 1095).mpr rfl),
         not_isLogConcave_of_witness hlcs.1 hlcs.2.2,
         hpeaks, hdips⟩

/-! ### Part B: Explicit Strict Trimodal Connected Bipartite VWC Chain (`α = 7602`, `|V| = 15204`) -/

/-- Layer index for a 3-layer bipartite preorder chain
    `(p₁ K_{4,4}) → (p₂ K_{4,4} ∪ q₂ K_2) → (q₃ K_2)`. -/
abbrev TriIdx (p₁ p₂ q₂ q₃ : ℕ) :=
  (Fin p₁ × Fin 4) ⊕ ((Fin p₂ × Fin 4) ⊕ Fin q₂) ⊕ Fin q₃

/-- 3-layer preorder `triD`: twin classes within each layer plus all arcs from lower to higher layers. -/
def triD {p₁ p₂ q₂ q₃ : ℕ} : TriIdx p₁ p₂ q₂ q₃ → TriIdx p₁ p₂ q₂ q₃ → Prop
  | Sum.inl (a₁, _), Sum.inl (a₂, _) => a₁ = a₂
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr (Sum.inl (Sum.inl (a₁, _))), Sum.inr (Sum.inl (Sum.inl (a₂, _))) => a₁ = a₂
  | Sum.inr (Sum.inl (Sum.inr j₁)), Sum.inr (Sum.inl (Sum.inr j₂)) => j₁ = j₂
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr j₁), Sum.inr (Sum.inr j₂) => j₁ = j₂
  | _, _ => False

/-- The 3-layer connected bipartite VWC graph `G(triD, ⊥)`. -/
def bip3Chain (p₁ p₂ q₂ q₃ : ℕ) : SimpleGraph (TriIdx p₁ p₂ q₂ q₃ × Bool) :=
  vwcGraph triD ⊥

theorem bip3Chain_card (p₁ p₂ q₂ q₃ : ℕ) :
    Fintype.card (TriIdx p₁ p₂ q₂ q₃ × Bool) = 2 * (4 * p₁ + 4 * p₂ + q₂ + q₃) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  ring

private theorem triD_refl {p₁ p₂ q₂ q₃ : ℕ} (u : TriIdx p₁ p₂ q₂ q₃) : triD u u := by
  rcases u with ⟨a, q⟩ | (⟨a, q⟩ | j) | j <;> rfl

private theorem triD_trans {p₁ p₂ q₂ q₃ : ℕ} (a b c : TriIdx p₁ p₂ q₂ q₃)
    (h1 : triD a b) (h2 : triD b c) : triD a c := by
  rcases a with ⟨a₁, _⟩ | (⟨a₁, _⟩ | j₁) | j₁ <;>
  rcases b with ⟨a₂, _⟩ | (⟨a₂, _⟩ | j₂) | j₂ <;>
  rcases c with ⟨a₃, _⟩ | (⟨a₃, _⟩ | j₃) | j₃ <;>
  first | trivial | exact h1.elim | exact h2.elim | exact h1.trans h2

theorem bip3Chain_vwc (p₁ p₂ q₂ q₃ : ℕ) : IsVeryWellCovered (bip3Chain p₁ p₂ q₂ q₃) :=
  vwcGraph_vwc triD ⊥ triD_refl triD_trans
    (fun _ _ _ h => h) (fun _ _ _ h _ => h)

theorem bip3Chain_indepNum (p₁ p₂ q₂ q₃ : ℕ) :
    (bip3Chain p₁ p₂ q₂ q₃).indepNum = 4 * p₁ + 4 * p₂ + q₂ + q₃ := by
  have h := vwcGraph_indepNum (triD (p₁ := p₁) (p₂ := p₂) (q₂ := q₂) (q₃ := q₃)) ⊥
    triD_refl triD_trans (fun _ _ _ h => h) (fun _ _ _ h _ => h)
  simp only [bip3Chain, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h ⊢
  omega

theorem bip3Chain_bipartite (p₁ p₂ q₂ q₃ : ℕ) : (bip3Chain p₁ p₂ q₂ q₃).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v : TriIdx p₁ p₂ q₂ q₃ × Bool => if v.2 then (1 : Fin 2) else (0 : Fin 2)) ?_⟩
  rintro ⟨u, bu⟩ ⟨v, bv⟩ hadj
  cases bu <;> cases bv <;> first | exact hadj.elim | simp

theorem bip3Chain_connected {p₁ p₂ q₂ q₃ : ℕ} (hp₁ : 1 ≤ p₁) (hq₃ : 1 ≤ q₃) :
    (bip3Chain p₁ p₂ q₂ q₃).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let u₁ : TriIdx p₁ p₂ q₂ q₃ := Sum.inl (⟨0, hp₁⟩, ⟨0, by omega⟩)
  let u₃ : TriIdx p₁ p₂ q₂ q₃ := Sum.inr (Sum.inr ⟨0, hq₃⟩)
  refine ⟨(u₁, true), ?_⟩
  have h_u1t_u3f : (bip3Chain p₁ p₂ q₂ q₃).Adj (u₁, true) (u₃, false) := trivial
  have hX : ∀ u : TriIdx p₁ p₂ q₂ q₃, (bip3Chain p₁ p₂ q₂ q₃).Reachable (u₁, true) (u, false) := by
    rintro (a | (a | j) | j)
    · -- Layer 1: (u₁, true) ~ (u₃, false) ~ (Sum.inl a, true) ~ (Sum.inl a, false)
      exact (SimpleGraph.Adj.reachable h_u1t_u3f).trans
        ((SimpleGraph.Adj.reachable (show (bip3Chain p₁ p₂ q₂ q₃).Adj (u₃, false) (Sum.inl a, true) from trivial)).trans
          (SimpleGraph.Adj.reachable (show (bip3Chain p₁ p₂ q₂ q₃).Adj (Sum.inl a, true) (Sum.inl a, false) from triD_refl (Sum.inl a : TriIdx p₁ p₂ q₂ q₃))))
    · exact SimpleGraph.Adj.reachable (show (bip3Chain p₁ p₂ q₂ q₃).Adj (u₁, true) (Sum.inr (Sum.inl (Sum.inl a)), false) from trivial)
    · exact SimpleGraph.Adj.reachable (show (bip3Chain p₁ p₂ q₂ q₃).Adj (u₁, true) (Sum.inr (Sum.inl (Sum.inr j)), false) from trivial)
    · exact SimpleGraph.Adj.reachable (show (bip3Chain p₁ p₂ q₂ q₃).Adj (u₁, true) (Sum.inr (Sum.inr j), false) from trivial)
  rintro ⟨u, b⟩
  cases b
  · exact hX u
  · exact (hX u).trans (SimpleGraph.Adj.reachable (show (bip3Chain p₁ p₂ q₂ q₃).Adj (u, false) (u, true) from triD_refl u))

/-- Exact closed-form evaluation of `I(bip3Chain p₁ p₂ q₂ q₃; x)` (with factored powers for fast GMP evaluation). -/
def evalBip3Chain (p₁ p₂ q₂ q₃ x : ℕ) : ℕ :=
  let m := 4 * p₁ + 4 * p₂ + q₂ + q₃
  (1 + x) ^ (4 * p₂ + q₂ + q₃) * (2 * (1 + x) ^ 4 - 1) ^ p₁ +
  (1 + x) ^ (4 * p₁ + q₃) * (2 * (1 + x) ^ 4 - 1) ^ p₂ * (1 + 2 * x) ^ q₂ +
  (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂) * (1 + 2 * x) ^ q₃ -
  2 * (1 + x) ^ m

/-- Helper: general 2-component layer sum over `(Fin p × Fin 4) ⊕ Fin q` for `(p K_{4,4} ∪ q K_2)`. -/
theorem sum_layer2_eval (p q x : ℕ) :
    ∑ S ∈ (Finset.univ : Finset ((Fin p × Fin 4) ⊕ Fin q)).powerset,
      x ^ S.card * (1 + x) ^ (4 * p + q -
        (4 * ((Finset.univ.filter (fun a : Fin p × Fin 4 => Sum.inl a ∈ S)).image Prod.fst).card +
         (Finset.univ.filter (fun j : Fin q => Sum.inr j ∈ S)).card)) =
    (2 * (1 + x) ^ 4 - 1) ^ p * (1 + 2 * x) ^ q := by
  classical
  have hL : ∑ A ∈ (Finset.univ : Finset (Fin p × Fin 4)).powerset,
      x ^ A.card * (1 + x) ^ (p * 4 - 4 * (A.image Prod.fst).card) =
      (2 * (1 + x) ^ 4 - 1) ^ p := by
    have h := sum_blocks_eval p 4 x
    exact h
  have hR : ∑ B ∈ (Finset.univ : Finset (Fin q)).powerset,
      x ^ B.card * (1 + x) ^ (q - B.card) = (1 + 2 * x) ^ q := by
    have hbot := congrArg (Polynomial.eval x) (indepPoly_corona_bot (U := Fin q))
    rw [eval_indepPoly_coronaGraph] at hbot
    have hconv :
        ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin q) => (⊥ : SimpleGraph (Fin q)).IsIndepSet (S : Set (Fin q))),
          x ^ S.card * (1 + x) ^ (Fintype.card (Fin q) - S.card) =
        ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
          x ^ S.card * (1 + x) ^ (q - S.card) :=
      Finset.sum_congr (by ext S; simp [SimpleGraph.isIndepSet_iff, Set.Pairwise]) (fun _ _ => by simp)
    rw [hconv] at hbot
    simpa [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Fintype.card_fin] using hbot
  rw [← hL, ← hR, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let eL : Fin p × Fin 4 ↪ (Fin p × Fin 4) ⊕ Fin q := ⟨Sum.inl, Sum.inl_injective⟩
  let eR : Fin q ↪ (Fin p × Fin 4) ⊕ Fin q := ⟨Sum.inr, Sum.inr_injective⟩
  have heL : ∀ a, eL a = Sum.inl a := fun _ => rfl
  have heR : ∀ j, eR j = Sum.inr j := fun _ => rfl
  refine Finset.sum_bij (fun S _ =>
    (Finset.univ.filter (fun a => Sum.inl a ∈ S),
     Finset.univ.filter (fun j => Sum.inr j ∈ S))) ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro S₁ _ S₂ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    ext (a | j)
    · simpa using Finset.ext_iff.mp h1 a
    · simpa using Finset.ext_iff.mp h2 j
  · rintro ⟨A, B⟩ _
    refine ⟨A.map eL ∪ B.map eR, by simp, ?_⟩
    ext x
    · simp [heL, heR]
    · simp [heL, heR]
  · intro S _
    set A := Finset.univ.filter (fun a : Fin p × Fin 4 => Sum.inl a ∈ S)
    set B := Finset.univ.filter (fun j : Fin q => Sum.inr j ∈ S)
    have hdisj : Disjoint (A.map eL) (B.map eR) := by
      rw [Finset.disjoint_left]; rintro (a | j) h1 h2 <;> simp [heL, heR] at h1 h2
    have hunion : A.map eL ∪ B.map eR = S := by
      ext (a | j) <;> simp [A, B, heL, heR]
    have hcard : S.card = A.card + B.card := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_map, Finset.card_map] at this
      exact this
    have hcA : 4 * (A.image Prod.fst).card ≤ p * 4 := by
      rw [mul_comm 4]
      exact Nat.mul_le_mul_right 4 (by simpa using Finset.card_le_univ (A.image Prod.fst))
    have hcB : B.card ≤ q := by simpa using Finset.card_le_univ B
    have hexp : 4 * p + q - (4 * (A.image Prod.fst).card + B.card) =
        (p * 4 - 4 * (A.image Prod.fst).card) + (q - B.card) := by omega
    rw [hexp, hcard, pow_add, pow_add]
    ring

/-- Exact evaluation formula for the 3-layer bipartite preorder chain `bip3Chain`. -/
theorem eval_indepPoly_bip3Chain (p₁ p₂ q₂ q₃ x : ℕ) :
    (indepPoly (bip3Chain p₁ p₂ q₂ q₃)).eval x = evalBip3Chain p₁ p₂ q₂ q₃ x := by
  classical
  have hmaster := congrArg (Polynomial.eval x) (indepPoly_vwcGraph (triD (p₁ := p₁) (p₂ := p₂) (q₂ := q₂) (q₃ := q₃)) ⊥)
  rw [Polynomial.eval_finsetSum] at hmaster
  simp_rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X] at hmaster
  let U := TriIdx p₁ p₂ q₂ q₃
  let L1 := Fin p₁ × Fin 4
  let L2 := (Fin p₂ × Fin 4) ⊕ Fin q₂
  let L3 := Fin q₃
  have hcardU : Fintype.card U = 4 * p₁ + 4 * p₂ + q₂ + q₃ := by
    simp only [U, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hfilt :
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset U => (⊥ : SimpleGraph U).IsIndepSet (S : Set U)),
        x ^ S.card * (1 + x) ^ (Fintype.card U - (downClosed triD S).card) =
      ∑ S ∈ (Finset.univ : Finset U).powerset,
        x ^ S.card * (1 + x) ^ (Fintype.card U - (downClosed triD S).card) :=
    Finset.sum_congr (by ext S; simp [SimpleGraph.isIndepSet_iff, Set.Pairwise]) (fun _ _ => rfl)
  rw [hfilt] at hmaster
  -- Biject `Finset U` with triples `(S₁, S₂, S₃) : Finset L1 × Finset L2 × Finset L3`
  let e1 : L1 ↪ U := ⟨Sum.inl, Sum.inl_injective⟩
  let e2 : L2 ↪ U := ⟨fun u => Sum.inr (Sum.inl u), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩
  let e3 : L3 ↪ U := ⟨fun u => Sum.inr (Sum.inr u), fun _ _ h => Sum.inr_injective (Sum.inr_injective h)⟩
  have he1 : ∀ u, e1 u = Sum.inl u := fun _ => rfl
  have he2 : ∀ u, e2 u = Sum.inr (Sum.inl u) := fun _ => rfl
  have he3 : ∀ u, e3 u = Sum.inr (Sum.inr u) := fun _ => rfl
  let toTriple : Finset U → Finset L1 × Finset L2 × Finset L3 := fun S =>
    (Finset.univ.filter (fun u => e1 u ∈ S),
     Finset.univ.filter (fun u => e2 u ∈ S),
     Finset.univ.filter (fun u => e3 u ∈ S))
  let fromTriple : Finset L1 × Finset L2 × Finset L3 → Finset U := fun ⟨S₁, S₂, S₃⟩ =>
    S₁.map e1 ∪ S₂.map e2 ∪ S₃.map e3
  have hcard_from : ∀ S₁ S₂ S₃, (fromTriple (S₁, S₂, S₃)).card = S₁.card + S₂.card + S₃.card := by
    intro S₁ S₂ S₃
    have hd12 : Disjoint (S₁.map e1) (S₂.map e2) := by
      rw [Finset.disjoint_left]; rintro (a | (b | c)) h1 h2 <;> simp [he1, he2] at h1 h2
    have hd123 : Disjoint (S₁.map e1 ∪ S₂.map e2) (S₃.map e3) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_union, Finset.mem_map, he1, he2, he3] at h1 h2
      obtain ⟨c, _, rfl⟩ := h2
      rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    dsimp only [fromTriple]
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_map, Finset.card_map, Finset.card_map]
  -- Evaluate the sum over triples directly via `Finset.sum_bij`
  let P1 := (Finset.univ : Finset L1).powerset
  let P2 := (Finset.univ : Finset L2).powerset
  let P3 := (Finset.univ : Finset L3).powerset
  have hbij :
      ∑ S ∈ (Finset.univ : Finset U).powerset,
        x ^ S.card * (1 + x) ^ (Fintype.card U - (downClosed triD S).card) =
      ∑ S₃ ∈ P3, ∑ S₂ ∈ P2, ∑ S₁ ∈ P1,
        x ^ (S₁.card + S₂.card + S₃.card) *
          (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, S₂, S₃))).card) := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun S _ =>
      (((toTriple S).2.2, (toTriple S).2.1), (toTriple S).1)) ?_ ?_ ?_ ?_
    · intro S _; simp [P1, P2, P3]
    · intro S₁ _ S₂ _ h
      obtain ⟨h32, h1⟩ := Prod.mk.inj h
      obtain ⟨h3, h2⟩ := Prod.mk.inj h32
      ext (a | b | c)
      · simpa [toTriple, he1] using Finset.ext_iff.mp h1 a
      · simpa [toTriple, he2] using Finset.ext_iff.mp h2 b
      · simpa [toTriple, he3] using Finset.ext_iff.mp h3 c
    · rintro ⟨⟨S₃, S₂⟩, S₁⟩ _
      refine ⟨fromTriple (S₁, S₂, S₃), by simp, ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · ext c
        simp only [toTriple, fromTriple, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map, he1, he2, he3]
        constructor
        · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨c', hc', h⟩)
          · cases h
          · cases h
          · exact (Sum.inr_injective (Sum.inr_injective h)) ▸ hc'
        · intro hc; exact Or.inr ⟨c, hc, rfl⟩
      · ext b
        simp only [toTriple, fromTriple, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map, he1, he2, he3]
        constructor
        · rintro ((⟨_, _, h⟩ | ⟨b', hb', h⟩) | ⟨_, _, h⟩)
          · cases h
          · exact (Sum.inl_injective (Sum.inr_injective h)) ▸ hb'
          · cases h
        · intro hb; exact Or.inl (Or.inr ⟨b, hb, rfl⟩)
      · ext a
        simp only [toTriple, fromTriple, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map, he1, he2, he3]
        constructor
        · rintro ((⟨a', ha', h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)
          · exact (Sum.inl_injective h) ▸ ha'
          · cases h
          · cases h
        · intro ha; exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
    · intro S _
      have hrec : fromTriple ((toTriple S).1, (toTriple S).2.1, (toTriple S).2.2) = S := by
        ext (a | b | c)
        · simp only [toTriple, fromTriple, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, he1, he2, he3]
          constructor
          · rintro ((⟨a', ha', h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)
            · exact h ▸ ha'
            · cases h
            · cases h
          · intro ha; exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
        · simp only [toTriple, fromTriple, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, he1, he2, he3]
          constructor
          · rintro ((⟨_, _, h⟩ | ⟨b', hb', h⟩) | ⟨_, _, h⟩)
            · cases h
            · exact h ▸ hb'
            · cases h
          · intro hb; exact Or.inl (Or.inr ⟨b, hb, rfl⟩)
        · simp only [toTriple, fromTriple, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, he1, he2, he3]
          constructor
          · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨c', hc', h⟩)
            · cases h
            · cases h
            · exact h ▸ hc'
          · intro hc; exact Or.inr ⟨c, hc, rfl⟩
      have hsc : S.card = (toTriple S).1.card + (toTriple S).2.1.card + (toTriple S).2.2.card := by
        conv_lhs => rw [← hrec]
        exact hcard_from (toTriple S).1 (toTriple S).2.1 (toTriple S).2.2
      rw [hrec, ← hsc]
  -- Helper powerset sum identities for free layers
  have hpow1 : ∑ S₁ ∈ P1, x ^ S₁.card = (1 + x) ^ (4 * p₁) := by
    have := congrArg (Polynomial.eval x) (sum_powerset_X_pow_card (Finset.univ : Finset L1))
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Finset.card_univ, L1, Fintype.card_prod,
      Fintype.card_fin] at this
    rw [mul_comm p₁ 4] at this
    exact this
  have hpow2 : ∑ S₂ ∈ P2, x ^ S₂.card = (1 + x) ^ (4 * p₂ + q₂) := by
    have := congrArg (Polynomial.eval x) (sum_powerset_X_pow_card (Finset.univ : Finset L2))
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Finset.card_univ, L2, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin] at this
    rw [mul_comm p₂ 4] at this
    exact this
  have hsum3_all : ∑ S₃ ∈ P3, x ^ S₃.card * (1 + x) ^ (q₃ - S₃.card) = (1 + 2 * x) ^ q₃ := by
    have hbot := congrArg (Polynomial.eval x) (indepPoly_corona_bot (U := L3))
    rw [eval_indepPoly_coronaGraph] at hbot
    have hconv :
        ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset L3 => (⊥ : SimpleGraph L3).IsIndepSet (S : Set L3)),
          x ^ S.card * (1 + x) ^ (Fintype.card L3 - S.card) =
        ∑ S ∈ P3, x ^ S.card * (1 + x) ^ (q₃ - S.card) :=
      Finset.sum_congr (by ext S; simp [P3, SimpleGraph.isIndepSet_iff, Set.Pairwise]) (fun _ _ => by simp [L3])
    rw [hconv] at hbot
    simpa [L3, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Fintype.card_fin] using hbot
  -- Split `S₃ ∈ P3` into `S₃ = ∅` and `S₃ ≠ ∅`
  have hemp3 : (∅ : Finset L3) ∈ P3 := by simp [P3]
  rw [← Finset.add_sum_erase _ _ hemp3] at hbij
  -- Case 1: `S₃ ≠ ∅`
  have hcase3 :
      ∑ S₃ ∈ P3.erase ∅, ∑ S₂ ∈ P2, ∑ S₁ ∈ P1,
        x ^ (S₁.card + S₂.card + S₃.card) *
          (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, S₂, S₃))).card) +
      (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂ + q₃) =
      (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂) * (1 + 2 * x) ^ q₃ := by
    have hinner : ∀ S₃ ∈ P3.erase ∅,
        ∑ S₂ ∈ P2, ∑ S₁ ∈ P1,
          x ^ (S₁.card + S₂.card + S₃.card) *
            (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, S₂, S₃))).card) =
        (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂) * (x ^ S₃.card * (1 + x) ^ (q₃ - S₃.card)) := by
      intro S₃ hS₃
      have hne3 : S₃ ≠ ∅ := (Finset.mem_erase.mp hS₃).1
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne3
      have hdc : ∀ S₁ S₂,
          (downClosed triD (fromTriple (S₁, S₂, S₃))).card = 4 * p₁ + 4 * p₂ + q₂ + S₃.card := by
        intro S₁ S₂
        have heq : downClosed triD (fromTriple (S₁, S₂, S₃)) =
            fromTriple (Finset.univ, Finset.univ, S₃) := by
          ext (a | b | c)
          · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, fromTriple,
              Finset.mem_union, Finset.mem_map, he1, he2, he3]
            constructor
            · intro _; left; left; exact ⟨a, rfl⟩
            · intro _; exact ⟨Sum.inr (Sum.inr j₀), Or.inr ⟨j₀, hj₀, rfl⟩, trivial⟩
          · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, fromTriple,
              Finset.mem_union, Finset.mem_map, he1, he2, he3]
            constructor
            · intro _; left; right; exact ⟨b, rfl⟩
            · intro _
              rcases b with ⟨_, _⟩ | _ <;>
                exact ⟨Sum.inr (Sum.inr j₀), Or.inr ⟨j₀, hj₀, rfl⟩, trivial⟩
          · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, fromTriple,
              Finset.mem_union, Finset.mem_map, he1, he2, he3]
            constructor
            · rintro ⟨w, hw, htw⟩
              right
              rcases w with a | b | c'
              · exact htw.elim
              · exact htw.elim
              · cases htw
                rcases hw with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨j', hj', h⟩
                · cases h
                · cases h
                · cases Sum.inr_injective (Sum.inr_injective h)
                  exact ⟨c, hj', rfl⟩
            · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨j', hj', h⟩)
              · cases h
              · cases h
              · cases Sum.inr_injective (Sum.inr_injective h)
                exact ⟨Sum.inr (Sum.inr c), Or.inr ⟨c, hj', rfl⟩, rfl⟩
        rw [heq, hcard_from, Finset.card_univ, Finset.card_univ]
        simp only [L1, L2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        ring
      have hrew : ∀ S₂ ∈ P2, ∀ S₁ ∈ P1,
          x ^ (S₁.card + S₂.card + S₃.card) *
            (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, S₂, S₃))).card) =
          x ^ S₂.card * (x ^ S₁.card * (x ^ S₃.card * (1 + x) ^ (q₃ - S₃.card))) := by
        intro S₂ _ S₁ _
        rw [hdc S₁ S₂, hcardU]
        have : 4 * p₁ + 4 * p₂ + q₂ + q₃ - (4 * p₁ + 4 * p₂ + q₂ + S₃.card) = q₃ - S₃.card := by omega
        rw [this, pow_add, pow_add]
        ring
      calc ∑ S₂ ∈ P2, ∑ S₁ ∈ P1,
            x ^ (S₁.card + S₂.card + S₃.card) *
              (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, S₂, S₃))).card)
          = ∑ S₂ ∈ P2, ∑ S₁ ∈ P1,
              x ^ S₂.card * (x ^ S₁.card * (x ^ S₃.card * (1 + x) ^ (q₃ - S₃.card))) :=
            Finset.sum_congr rfl fun S₂ h2 => Finset.sum_congr rfl fun S₁ h1 => hrew S₂ h2 S₁ h1
        _ = (∑ S₂ ∈ P2, x ^ S₂.card) * ((∑ S₁ ∈ P1, x ^ S₁.card) * (x ^ S₃.card * (1 + x) ^ (q₃ - S₃.card))) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂) * (x ^ S₃.card * (1 + x) ^ (q₃ - S₃.card)) := by
            rw [hpow1, hpow2, pow_add]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ hemp3] at hsum3_all
    simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at hsum3_all
    calc (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂) * ∑ S₃ ∈ P3.erase ∅, x ^ S₃.card * (1 + x) ^ (q₃ - S₃.card) +
          (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂ + q₃)
        = (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂) *
            ((1 + x) ^ q₃ + ∑ S₃ ∈ P3.erase ∅, x ^ S₃.card * (1 + x) ^ (q₃ - S₃.card)) := by
          rw [pow_add]; ring
      _ = (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂) * (1 + 2 * x) ^ q₃ := by rw [hsum3_all]
  -- Split `S₃ = ∅` term into `S₂ = ∅` and `S₂ ≠ ∅`
  have hemp2 : (∅ : Finset L2) ∈ P2 := by simp [P2]
  rw [← Finset.add_sum_erase _ _ hemp2] at hbij
  -- Case 2: `S₃ = ∅, S₂ ≠ ∅`
  have hcase2 :
      ∑ S₂ ∈ P2.erase ∅, ∑ S₁ ∈ P1,
        x ^ (S₁.card + S₂.card + (∅ : Finset L3).card) *
          (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, S₂, ∅))).card) +
      (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂ + q₃) =
      (1 + x) ^ (4 * p₁ + q₃) * (2 * (1 + x) ^ 4 - 1) ^ p₂ * (1 + 2 * x) ^ q₂ := by
    have hinner2 : ∀ S₂ ∈ P2.erase ∅,
        ∑ S₁ ∈ P1,
          x ^ (S₁.card + S₂.card + (∅ : Finset L3).card) *
            (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, S₂, ∅))).card) =
        (1 + x) ^ (4 * p₁ + q₃) *
          (x ^ S₂.card * (1 + x) ^ (4 * p₂ + q₂ -
            (4 * ((Finset.univ.filter (fun a : Fin p₂ × Fin 4 => Sum.inl a ∈ S₂)).image Prod.fst).card +
             (Finset.univ.filter (fun j : Fin q₂ => Sum.inr j ∈ S₂)).card))) := by
      intro S₂ hS₂
      have hne2 : S₂ ≠ ∅ := (Finset.mem_erase.mp hS₂).1
      obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne2
      set A₂ := Finset.univ.filter (fun a : Fin p₂ × Fin 4 => Sum.inl a ∈ S₂)
      set B₂ := Finset.univ.filter (fun j : Fin q₂ => Sum.inr j ∈ S₂)
      let eL2 : Fin p₂ × Fin 4 ↪ L2 := ⟨Sum.inl, Sum.inl_injective⟩
      let eR2 : Fin q₂ ↪ L2 := ⟨Sum.inr, Sum.inr_injective⟩
      have heL2 : ∀ a, eL2 a = Sum.inl a := fun _ => rfl
      have heR2 : ∀ j, eR2 j = Sum.inr j := fun _ => rfl
      set dc2 : Finset L2 := ((A₂.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 4))).map eL2 ∪ B₂.map eR2
      have hdc2_card : dc2.card = 4 * (A₂.image Prod.fst).card + B₂.card := by
        have hd : Disjoint (((A₂.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 4))).map eL2) (B₂.map eR2) := by
          rw [Finset.disjoint_left]; rintro (a | j) h1 h2 <;> simp [heL2, heR2] at h1 h2
        rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map,
          Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm 4]
      have hdc : ∀ S₁ : Finset L1,
          (downClosed triD (fromTriple (S₁, S₂, ∅))).card = 4 * p₁ + dc2.card := by
        intro S₁
        have heq : downClosed triD (fromTriple (S₁, S₂, ∅)) = fromTriple (Finset.univ, dc2, ∅) := by
          ext (a | b | c)
          · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, fromTriple,
              Finset.mem_union, Finset.mem_map, Finset.map_empty, Finset.notMem_empty, or_false,
              he1, he2]
            constructor
            · intro _; left; exact ⟨a, rfl⟩
            · intro _; exact ⟨Sum.inr (Sum.inl b₀), Or.inr ⟨b₀, hb₀, rfl⟩, trivial⟩
          · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, fromTriple,
              Finset.mem_union, Finset.mem_map, Finset.map_empty, Finset.notMem_empty, or_false,
              he1, he2]
            constructor
            · rintro ⟨w, hw, htw⟩
              right
              rcases hw with (⟨_, _, rfl⟩ | ⟨b', hb', rfl⟩)
              · rcases b with ⟨_, _⟩ | _ <;> exact htw.elim
              · refine ⟨b, ?_, rfl⟩
                rcases b with ⟨p, q⟩ | j <;> rcases b' with ⟨p', q'⟩ | j'
                · cases htw
                  simp only [dc2, Finset.mem_union, Finset.mem_map, heL2, heR2]
                  left
                  exact ⟨(p, q), Finset.mem_product.mpr
                    ⟨Finset.mem_image.mpr ⟨(p, q'), by simp [A₂, hb'], rfl⟩, Finset.mem_univ q⟩, rfl⟩
                · exact htw.elim
                · exact htw.elim
                · cases htw
                  simp only [dc2, Finset.mem_union, Finset.mem_map, heL2, heR2]
                  right
                  exact ⟨j, by simp [B₂, hb'], rfl⟩
            · rintro (⟨_, h⟩ | ⟨b', hb', h⟩)
              · cases h
              · cases Sum.inl_injective (Sum.inr_injective h)
                simp only [dc2, Finset.mem_union, Finset.mem_map, heL2, heR2] at hb'
                rcases hb' with ⟨⟨p, q⟩, hprod, rfl⟩ | ⟨j, hB, rfl⟩
                · obtain ⟨⟨p', q'⟩, hA, hp⟩ := Finset.mem_image.mp (Finset.mem_product.mp hprod).1
                  simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hA
                  exact ⟨Sum.inr (Sum.inl (Sum.inl (p', q'))),
                    Or.inr ⟨Sum.inl (p', q'), hA, rfl⟩, hp.symm⟩
                · simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hB
                  exact ⟨Sum.inr (Sum.inl (Sum.inr j)),
                    Or.inr ⟨Sum.inr j, hB, rfl⟩, rfl⟩
          · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, fromTriple,
              Finset.mem_union, Finset.mem_map, Finset.map_empty, Finset.notMem_empty, or_false,
              he1, he2]
            constructor
            · rintro ⟨w, hw, htw⟩
              rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
              · exact htw.elim
              · exact htw.elim
            · rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> cases h
        rw [heq, hcard_from, Finset.card_univ, Finset.card_empty]
        simp only [L1, Fintype.card_prod, Fintype.card_fin]
        ring
      have hle2 : dc2.card ≤ 4 * p₂ + q₂ := by
        rw [hdc2_card]
        have h1 : (A₂.image Prod.fst).card ≤ p₂ := by simpa using Finset.card_le_univ (A₂.image Prod.fst)
        have h2 : B₂.card ≤ q₂ := by simpa using Finset.card_le_univ B₂
        omega
      have hrew2 : ∀ S₁ ∈ P1,
          x ^ (S₁.card + S₂.card + (∅ : Finset L3).card) *
            (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, S₂, ∅))).card) =
          x ^ S₁.card * ((1 + x) ^ q₃ * (x ^ S₂.card * (1 + x) ^ (4 * p₂ + q₂ - dc2.card))) := by
        intro S₁ _
        rw [hdc S₁, hcardU, Finset.card_empty, Nat.add_zero]
        have : 4 * p₁ + 4 * p₂ + q₂ + q₃ - (4 * p₁ + dc2.card) = q₃ + (4 * p₂ + q₂ - dc2.card) := by omega
        rw [this, pow_add, pow_add]
        ring
      calc ∑ S₁ ∈ P1,
            x ^ (S₁.card + S₂.card + (∅ : Finset L3).card) *
              (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, S₂, ∅))).card)
          = ∑ S₁ ∈ P1, x ^ S₁.card * ((1 + x) ^ q₃ * (x ^ S₂.card * (1 + x) ^ (4 * p₂ + q₂ - dc2.card))) :=
            Finset.sum_congr rfl hrew2
        _ = (∑ S₁ ∈ P1, x ^ S₁.card) * ((1 + x) ^ q₃ * (x ^ S₂.card * (1 + x) ^ (4 * p₂ + q₂ - dc2.card))) := by
            rw [← Finset.sum_mul]
        _ = (1 + x) ^ (4 * p₁ + q₃) * (x ^ S₂.card * (1 + x) ^ (4 * p₂ + q₂ -
              (4 * (A₂.image Prod.fst).card + B₂.card))) := by
            rw [hpow1, hdc2_card, pow_add]; ring
    rw [Finset.sum_congr rfl hinner2, ← Finset.mul_sum]
    have hL2 := sum_layer2_eval p₂ q₂ x
    rw [← Finset.add_sum_erase _ _ hemp2] at hL2
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, Finset.filter_false,
      Finset.image_empty, Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at hL2
    calc (1 + x) ^ (4 * p₁ + q₃) *
          ∑ S₂ ∈ P2.erase ∅,
            x ^ S₂.card * (1 + x) ^ (4 * p₂ + q₂ -
              (4 * ((Finset.univ.filter (fun a : Fin p₂ × Fin 4 => Sum.inl a ∈ S₂)).image Prod.fst).card +
               (Finset.univ.filter (fun j : Fin q₂ => Sum.inr j ∈ S₂)).card)) +
          (1 + x) ^ (4 * p₁ + 4 * p₂ + q₂ + q₃)
        = (1 + x) ^ (4 * p₁ + q₃) *
            ((1 + x) ^ (4 * p₂ + q₂) +
             ∑ S₂ ∈ P2.erase ∅,
               x ^ S₂.card * (1 + x) ^ (4 * p₂ + q₂ -
                 (4 * ((Finset.univ.filter (fun a : Fin p₂ × Fin 4 => Sum.inl a ∈ S₂)).image Prod.fst).card +
                  (Finset.univ.filter (fun j : Fin q₂ => Sum.inr j ∈ S₂)).card))) := by
          have : 4 * p₁ + 4 * p₂ + q₂ + q₃ = (4 * p₁ + q₃) + (4 * p₂ + q₂) := by omega
          rw [this, pow_add]; ring
      _ = (1 + x) ^ (4 * p₁ + q₃) * (2 * (1 + x) ^ 4 - 1) ^ p₂ * (1 + 2 * x) ^ q₂ := by
          rw [hL2]; ring
  -- Case 3: `S₃ = ∅, S₂ = ∅`
  have hcase1 :
      ∑ S₁ ∈ P1,
        x ^ (S₁.card + (∅ : Finset L2).card + (∅ : Finset L3).card) *
          (1 + x) ^ (Fintype.card U - (downClosed triD (fromTriple (S₁, ∅, ∅))).card) =
      (1 + x) ^ (4 * p₂ + q₂ + q₃) * (2 * (1 + x) ^ 4 - 1) ^ p₁ := by
    have hL1 := sum_blocks_eval p₁ 4 x
    rw [← hL1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    have hdc1 : (downClosed triD (fromTriple (S₁, ∅, ∅))).card = 4 * (S₁.image Prod.fst).card := by
      have heq : downClosed triD (fromTriple (S₁, ∅, ∅)) =
          ((S₁.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 4))).map e1 := by
        ext (⟨p, q⟩ | b | c)
        · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, fromTriple,
            Finset.mem_union, Finset.mem_map, Finset.map_empty, Finset.notMem_empty, or_false,
            he1]
          constructor
          · rintro ⟨_, ⟨⟨p', q'⟩, hS1, rfl⟩, htw⟩
            exact ⟨(p, q), Finset.mem_product.mpr
              ⟨Finset.mem_image.mpr ⟨(p', q'), hS1, htw.symm⟩, Finset.mem_univ q⟩, rfl⟩
          · rintro ⟨⟨p', q'⟩, hprod, heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective heq)
            obtain ⟨⟨p'', q''⟩, hS1, hp⟩ := Finset.mem_image.mp (Finset.mem_product.mp hprod).1
            exact ⟨Sum.inl (p'', q''), ⟨(p'', q''), hS1, rfl⟩, hp.symm⟩
        · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, fromTriple,
            Finset.mem_union, Finset.mem_map, Finset.map_empty, Finset.notMem_empty, or_false,
            he1]
          constructor
          · rintro ⟨_, ⟨_, _, rfl⟩, htw⟩
            rcases b with ⟨_, _⟩ | _ <;> exact htw.elim
          · rintro ⟨_, _, h⟩; cases h
        · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, fromTriple,
            Finset.mem_union, Finset.mem_map, Finset.map_empty, Finset.notMem_empty, or_false,
            he1]
          constructor
          · rintro ⟨_, ⟨_, _, rfl⟩, htw⟩; exact htw.elim
          · rintro ⟨_, _, h⟩; cases h
      rw [heq, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    simp only [hdc1, hcardU, Finset.card_empty, Nat.add_zero]
    have hle1 : 4 * (S₁.image Prod.fst).card ≤ p₁ * 4 := by
      rw [mul_comm 4]
      exact Nat.mul_le_mul_right 4 (by simpa using Finset.card_le_univ (S₁.image Prod.fst))
    have hexp : 4 * p₁ + 4 * p₂ + q₂ + q₃ - 4 * (S₁.image Prod.fst).card =
        (4 * p₂ + q₂ + q₃) + (p₁ * 4 - 4 * (S₁.image Prod.fst).card) := by omega
    rw [hexp, pow_add]
    ring
  rw [bip3Chain, hmaster, hbij, hcase1]
  dsimp only [evalBip3Chain]
  omega

/-- Fast factored `fastPow` evaluation of `evalBip3Chain 900 450 734 1468` (zero `Nat.pow`). -/
def evalBipTri900Fast (B : ℕ) : ℕ :=
  let u := fastPow (1 + B) 4002
  let v := fastPow (2 * fastPow (1 + B) 4 - 1) 450
  let w := fastPow (1 + 2 * B) 734
  let b1 := fastPow (1 + B) 1066
  let b2 := b1 * b1
  u * (v * v + b1 * v * w + b2 * (w * w) - 2 * fastPow (1 + B) 3600)

theorem evalBipTri900Fast_eq (B : ℕ) :
    evalBipTri900Fast B = evalBip3Chain 900 450 734 1468 B := by
  unfold evalBipTri900Fast
  rw [fastPow_eq_pow (1 + B) 4002 (by omega),
      fastPow_eq_pow (1 + B) 4 (by omega),
      fastPow_eq_pow _ 450 (by omega),
      fastPow_eq_pow (1 + 2 * B) 734 (by omega),
      fastPow_eq_pow (1 + B) 1066 (by omega),
      fastPow_eq_pow (1 + B) 3600 (by omega)]
  dsimp only [evalBip3Chain]
  have e0 : 4 * 450 + 734 + 1468 = 4002 := rfl
  have e1 : 900 = 450 + 450 := rfl
  have e2 : 1468 = 734 + 734 := rfl
  have e3 : 4 * 900 + 1468 = 4002 + 1066 := rfl
  have e4 : 4 * 900 + 4 * 450 + 734 = 4002 + (1066 + 1066) := rfl
  have e5 : 4 * 900 + 4 * 450 + 734 + 1468 = 4002 + 3600 := rfl
  rw [e0, e1, e2, e3, e4, e5, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, Nat.mul_sub]
  generalize (1 + B) ^ 4002 = A
  generalize (2 * (1 + B) ^ 4 - 1) ^ 450 = V
  generalize (1 + 2 * B) ^ 734 = W
  generalize (1 + B) ^ 1066 = B1
  generalize (1 + B) ^ 3600 = B2
  congr 1 <;> ring

/-- Pure kernel check of the 3 strict interior peaks `{3874, 3952, 4027}` and 2 separating
    strict interior dips `{3906, 4005}` of `G_bip_tri = bip3Chain 900 450 734 1468` (`α = 7602`). -/
theorem kernel_check_bip_tri_7602 :
    evalBipTri900Fast 1 < (1 <<< 8500) ∧
    let val := evalBipTri900Fast (1 <<< 8500)
    let c := coeffAt 8500 val
    (c 3873 < c 3874 ∧ c 3875 < c 3874) ∧
    (c 3906 < c 3905 ∧ c 3906 < c 3907) ∧
    (c 3951 < c 3952 ∧ c 3953 < c 3952) ∧
    (c 4005 < c 4004 ∧ c 4005 < c 4006) ∧
    (c 4026 < c 4027 ∧ c 4028 < c 4027) := by
  decide

/-- Strict Trimodal Connected Bipartite VWC Theorem at `α = 7602`, `|V| = 15204`:
    `G_bip_tri = bip3Chain 900 450 734 1468` is connected, bipartite, very well-covered,
    and has 3 strict interior local maxima `{3874, 3952, 4027}` separated by
    2 strict interior local minima `{3906, 4005}`. -/
theorem trimodal_bip_7602 :
    let G := bip3Chain 900 450 734 1468
    G.Connected ∧ G.IsBipartite ∧ IsVeryWellCovered G ∧
    Fintype.card (TriIdx 900 450 734 1468 × Bool) = 15204 ∧ G.indepNum = 7602 ∧
    HasAtLeastLStrictModes (indepPoly G) 3 ∧
    StrictPeakAt (indepPoly G) 3874 ∧ StrictDipAt (indepPoly G) 3906 ∧
    StrictPeakAt (indepPoly G) 3952 ∧ StrictDipAt (indepPoly G) 4005 ∧
    StrictPeakAt (indepPoly G) 4027 := by
  intro G
  have hdeg : (indepPoly G).natDegree = 7602 := by
    rw [natDegree_indepPoly, bip3Chain_indepNum]
  have hev1 : (indepPoly G).eval 1 = evalBipTri900Fast 1 := by
    rw [eval_indepPoly_bip3Chain, ← evalBipTri900Fast_eq]
  have hevB : (indepPoly G).eval (2 ^ 8500) = evalBipTri900Fast (2 ^ 8500) := by
    rw [eval_indepPoly_bip3Chain, ← evalBipTri900Fast_eq]
  have hbound : (indepPoly G).eval 1 < 2 ^ 8500 := by
    rw [hev1, ← one_shiftLeft_eq_two_pow]; exact kernel_check_bip_tri_7602.1
  have hc : ∀ k, coeffAt 8500 (evalBipTri900Fast (1 <<< 8500)) k = (indepPoly G).coeff k := by
    intro k
    rw [one_shiftLeft_eq_two_pow, ← hevB]
    exact coeffAt_eval_eq_coeff (indepPoly G) 8500 hbound k
  have hk := kernel_check_bip_tri_7602.2
  have hp1 : StrictPeakAt (indepPoly G) 3874 := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [← hc 3873, ← hc 3874]; exact hk.1.1
    · rw [← hc 3875, ← hc 3874]; exact hk.1.2
  have hd1 : StrictDipAt (indepPoly G) 3906 := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [← hc 3906, ← hc 3905]; exact hk.2.1.1
    · rw [← hc 3906, ← hc 3907]; exact hk.2.1.2
  have hp2 : StrictPeakAt (indepPoly G) 3952 := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [← hc 3951, ← hc 3952]; exact hk.2.2.1.1
    · rw [← hc 3953, ← hc 3952]; exact hk.2.2.1.2
  have hd2 : StrictDipAt (indepPoly G) 4005 := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [← hc 4005, ← hc 4004]; exact hk.2.2.2.1.1
    · rw [← hc 4005, ← hc 4006]; exact hk.2.2.2.1.2
  have hp3 : StrictPeakAt (indepPoly G) 4027 := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [← hc 4026, ← hc 4027]; exact hk.2.2.2.2.1
    · rw [← hc 4028, ← hc 4027]; exact hk.2.2.2.2.2
  have hmodes : HasAtLeastLStrictModes (indepPoly G) 3 := by
    let pks : Fin 3 → ℕ
      | ⟨0, _⟩ => 3874
      | ⟨1, _⟩ => 3952
      | ⟨2, _⟩ => 4027
    let dps : Fin 2 → ℕ
      | ⟨0, _⟩ => 3906
      | ⟨1, _⟩ => 4005
    refine ⟨pks, dps, ?_, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      match i with
      | 0 => exact hp1
      | 1 => exact hp2
      | 2 => exact hp3
    · rintro ⟨i, hi⟩
      match i with
      | 0 => exact hd1
      | 1 => exact hd2
    · rintro ⟨i, hi⟩
      match i with
      | 0 => exact ⟨by dsimp [pks, dps]; omega, by dsimp [pks, dps]; omega⟩
      | 1 => exact ⟨by dsimp [pks, dps]; omega, by dsimp [pks, dps]; omega⟩
  exact ⟨bip3Chain_connected (by omega) (by omega),
         bip3Chain_bipartite _ _ _ _,
         bip3Chain_vwc _ _ _ _,
         by rw [bip3Chain_card],
         bip3Chain_indepNum _ _ _ _,
         hmodes, hp1, hd1, hp2, hd2, hp3⟩

end Conjectures.VWC
