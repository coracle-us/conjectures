import Pencils.SharpGridModel
import Pencils.SharpPair
import Pencils.SharpTriple
import Mathlib.Tactic.FinCases

/-! Reindex the product examples on the shared dependent grid. -/

noncomputable section
namespace Pencils.Sharp

private def pairEquiv (a b : ℕ) : Grid ![a, b] ≃ PairIndex a b where
  toFun x := (x 0, x 1)
  invFun p := Fin.cons p.1 (Fin.cons p.2 (fun i => Fin.elim0 i))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by rfl

private def tripleEquiv (a : ℕ) : Grid ![a, 1, 1] ≃ TripleIndex a where
  toFun x := (x 0, x 1, x 2)
  invFun p := Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 (fun i => Fin.elim0 i)))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by rfl

private theorem pair_eval (a b : ℕ) (u v : Fin 2 → ℝ) (s : PairIndex a b) :
    evalReal ![a, b] u v ((pairEquiv a b).symm s) =
      binary a (u 0) (v 0) s.1 * binary b (u 1) (v 1) s.2 := by
  rw [evalReal, Fin.prod_univ_two]
  rfl

private theorem triple_eval (a : ℕ) (u v : Fin 3 → ℝ) (s : TripleIndex a) :
    evalReal ![a, 1, 1] u v ((tripleEquiv a).symm s) =
      binary a (u 0) (v 0) s.1 *
        (binary 1 (u 1) (v 1) s.2.1 * binary 1 (u 2) (v 2) s.2.2) := by
  rw [evalReal, Fin.prod_univ_three, mul_assoc]
  rfl

theorem pair_grid (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    AtRank ![a, b] (2 * (a + b) - 2) := by
  obtain ⟨M, hp, hh, hr, hn⟩ := pair_sharp a b ha hb
  let e := pairEquiv a b
  refine ⟨M.submatrix e e, hp.submatrix e, ?_, (M.rank_submatrix e e).trans hr, ?_⟩
  · intro s t u v he
    exact hh (e s) (e t) (e u) (e v) (he 0) (he 1)
  · rintro ⟨n, d, u, v, hd, huv, hM⟩
    apply hn
    refine ⟨n, d, (fun t => u t 0), (fun t => v t 0), (fun t => u t 1), (fun t => v t 1),
      hd, (fun t => huv t 0), ?_⟩
    intro s q
    have h := hM (e.symm s) (e.symm q)
    rw [Matrix.submatrix_apply, e.apply_symm_apply, e.apply_symm_apply] at h
    simpa only [e, pair_eval] using h

theorem triple_grid (a : ℕ) (ha : 1 ≤ a) : AtRank ![a, 1, 1] (2 * a + 2) := by
  obtain ⟨M, hp, hh, hr, hn⟩ := triple_sharp a ha
  let e := tripleEquiv a
  refine ⟨M.submatrix e e, hp.submatrix e, ?_, (M.rank_submatrix e e).trans hr, ?_⟩
  · intro s t u v he
    exact hh (e s) (e t) (e u) (e v) (he 0) (he 1) (he 2)
  · rintro ⟨n, d, u, v, hd, huv, hM⟩
    apply hn
    refine ⟨n, d, (fun t => u t 0), (fun t => v t 0),
      (fun t => binary 1 (u t 1) (v t 1)), (fun t => binary 1 (u t 2) (v t 2)),
      hd, (fun t => huv t 0), ?_⟩
    intro s q
    have h := hM (e.symm s) (e.symm q)
    rw [Matrix.submatrix_apply, e.apply_symm_apply, e.apply_symm_apply] at h
    simpa only [e, triple_eval] using h

end Pencils.Sharp
