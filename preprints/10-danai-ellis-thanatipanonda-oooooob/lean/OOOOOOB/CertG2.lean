import OOOOOOB.CertCheck

/-!
# Lean 4.33.1 Kernel Verification of `G2` (`Lose G2`)

`G2 = [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7]` has counts `(2,2,2,2,2,2,4)`,
total tokens `70 ≡ 1 (mod 3)`, and is certified as a `P`-position (`Lose G2`)
via the shared 11,680-node certificate tree `certTree`.
-/

namespace OOOOOOB

def G2 : List Nat := [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7]

set_option maxHeartbeats 2000000 in
theorem G2_mem_certTree : inW certTree (counts7 G2) = true := by decide

theorem lose_G2 : Lose G2 :=
  cert_lose certTree certTree_ok G2 (by decide) (by decide) G2_mem_certTree

end OOOOOOB
