import PlusFour.DAG4
import PlusFour.Decode

/-!
# The complete odd contraction

There are 4,214 nonzero monomials including the constant term. Every
coefficient in this table was checked by exact cover, independently of
the number of ordinary rows that will be used.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace PlusFour
open CoverData

def grid : List Shift := ps0.map shortRead

lemma grid_ok : grid.map reencode = ps0 := by decide +kernel

lemma grid_size : grid.length = 4214 := by decide +kernel

theorem grid_run (n : ℕ) :
    run rows n vacuum = (grid.map fun s => s.2 * effect n s.1).sum :=
  extract hs0 grid_ok n

end PlusFour
