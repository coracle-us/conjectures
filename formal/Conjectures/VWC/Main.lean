import Conjectures.VWC.Defs
import Conjectures.VWC.BipartiteDisproofs
import Conjectures.VWC.CoronaAndTrimodal
import Conjectures.VWC.UniversalAndFerrers
import Conjectures.VWC.StrictLModality

/-!
# Main Entrypoint: Complete Mathlib Formalization of the Levit–Mandrescu VWC Results

Aggregates and exports all headline theorems formalized directly on Mathlib's `SimpleGraph`,
`SimpleGraph.IsIndepSet`, `SimpleGraph.indepNum`, `SimpleGraph.IsBipartite`,
`SimpleGraph.Connected`, and `Polynomial ℕ` (zero `sorry`, zero `native_decide`, zero escape tokens):

1. **Connected Bipartite VWC Counterexamples** (`BipartiteDisproofs.lean`):
   - `disproof_log_concavity_bip_694`: `α = 694`, `|V| = 1388`, `¬ IsLogConcave`, exact LC failure `{351}`, exact peak `{381}`.
   - `disproof_unimodality_bip_704`: `α = 704`, `|V| = 1408`, `¬ IsUnimodal ∧ ¬ IsLogConcave`, exact global peak set `{370, 375}`, exact dip `{374}`, exact LC failures `{372, 373, 374}`.
2. **Connected Corona Counterexamples & Trimodal Witness** (`CoronaAndTrimodal.lean`):
   - `disproof_corona_lc_1721`: `α = 1721`, `|V| = 3442`, `¬ IsLogConcave`, exact LC failure `{645}`.
   - `disproof_corona_uni_1973`: `α = 1973`, `|V| = 3946` (improving Baker's 4,074 corona by 64 in `α` / 128 in `|V|`), exact global peaks `{1061, 1069}`, exact dip `{1066}`.
   - `baker_corona_uni_2037`: Independent Lean 4 certification of Lucas Baker's July 2026 connected corona (`α = 2037`, `|V| = 4074`), exact global peaks `{1086, 1101}`, exact dip `{1095}`.
   - `trimodal_bip_7602`: Explicit 3-layer connected bipartite VWC chain (`α = 7602`, `|V| = 15204`), `HasAtLeastLStrictModes _ 3`, strict peaks `{3874, 3952, 4027}`, strict dips `{3906, 4005}`.
3. **Favaron Characterization, Universal VWC Theorem, & Ferrers Tie-Breaking** (`UniversalAndFerrers.lean`):
   - `favaron_iff_isVeryWellCovered`: full `↔` Favaron (1982) characterization via Berge's lemma + Hall.
   - `universal_vwc_theorem`: full `↔` Universal VWC Independence Polynomial Theorem (Theorem 1.2).
   - `indepPoly_acyclic_vwc_eq_corona`: Corollary 2.4.
   - `indepPoly_ferrers_vwc`, `indepPoly_ferrers_corona`: Lemma 4.1 (two-chain Ferrers poset).
   - `exists_tie_free_ferrers_t`: Even-`M` pigeonhole tie-breaking lemma.
4. **Arbitrary Strict `L`-Modality Theorem (Theorem 1.3)** (`StrictLModality.lean`):
   - `strict_L_modality_bipartite`: for every `L ≥ 1`, connected bipartite VWC graph with `≥ L` strict interior modes.
   - `strict_L_modality_corona`: for every `L ≥ 1`, connected corona graph with `≥ L` strict interior modes.
-/

namespace Conjectures.VWC

/-- Headline existential disproof of the Levit–Mandrescu log-concavity conjecture
    within connected bipartite very well-covered graphs (`α = 694`, `|V| = 1388`). -/
theorem exists_bipartite_vwc_not_logConcave :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ IsVeryWellCovered G ∧
      Fintype.card V = 1388 ∧ G.indepNum = 694 ∧ ¬ IsLogConcave (indepPoly G) :=
  ⟨BipIndex 122 4 206 × Bool, inferInstance, bipXJoin 122 4 206,
    disproof_log_concavity_bip_694.1,
    disproof_log_concavity_bip_694.2.1,
    disproof_log_concavity_bip_694.2.2.1,
    disproof_log_concavity_bip_694.2.2.2.1,
    disproof_log_concavity_bip_694.2.2.2.2.1,
    disproof_log_concavity_bip_694.2.2.2.2.2.1⟩

/-- Headline existential disproof of the Levit–Mandrescu unimodality & log-concavity conjectures
    within connected bipartite very well-covered graphs (`α = 704`, `|V| = 1408`). -/
theorem exists_bipartite_vwc_not_unimodal :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ IsVeryWellCovered G ∧
      Fintype.card V = 1408 ∧ G.indepNum = 704 ∧
      ¬ IsUnimodal (indepPoly G) ∧ ¬ IsLogConcave (indepPoly G) :=
  ⟨BipIndex 125 4 204 × Bool, inferInstance, bipXJoin 125 4 204,
    disproof_unimodality_bip_704.1,
    disproof_unimodality_bip_704.2.1,
    disproof_unimodality_bip_704.2.2.1,
    disproof_unimodality_bip_704.2.2.2.1,
    disproof_unimodality_bip_704.2.2.2.2.1,
    disproof_unimodality_bip_704.2.2.2.2.2.1,
    disproof_unimodality_bip_704.2.2.2.2.2.2.1⟩

/-- Headline existential disproof of the Levit–Mandrescu unimodality & log-concavity conjectures
    within connected corona graphs `H ∘ K₁` (`α = 1973`, `|V| = 3946`). -/
theorem exists_corona_not_unimodal :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ IsCoronaGraph G ∧ IsVeryWellCovered G ∧
      Fintype.card V = 3946 ∧ G.indepNum = 1973 ∧
      ¬ IsUnimodal (indepPoly G) ∧ ¬ IsLogConcave (indepPoly G) :=
  ⟨TwoCliqueSkelIdx 126 10 10 11 603 × Bool, inferInstance, twoCliqueCorona 126 10 10 11 603,
    disproof_corona_uni_1973.1,
    disproof_corona_uni_1973.2.1,
    disproof_corona_uni_1973.2.2.1,
    disproof_corona_uni_1973.2.2.2.1,
    disproof_corona_uni_1973.2.2.2.2.1,
    disproof_corona_uni_1973.2.2.2.2.2.1,
    disproof_corona_uni_1973.2.2.2.2.2.2.1⟩

end Conjectures.VWC
