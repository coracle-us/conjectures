import OOOOOOB.CertCheck

/-!
# Lean 4.33.1 Kernel Verification of `H1` (`Lose H1`)

`H1 = [0, 0, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7]` has counts `(0,2,2,2,2,2,3)`,
total tokens `61 ≡ 1 (mod 3)`, and is certified as a `P`-position (`Lose H1`)
via the shared 11,680-node certificate tree `certTree`.
-/

namespace OOOOOOB

def H1 : List Nat := [0, 0, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7]

set_option maxHeartbeats 2000000 in
theorem H1_mem_certTree : inW certTree (counts7 H1) = true := by decide

theorem lose_H1 : Lose H1 :=
  cert_lose certTree certTree_ok H1 (by decide) (by decide) H1_mem_certTree

end OOOOOOB
