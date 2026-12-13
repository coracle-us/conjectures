import Carry.Numeric
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}

set_option maxHeartbeats 4000000 in
theorem binary124 : sharp 2 124 124 6134 := by
  apply compute (x:=25) (h:=7)
  all_goals decide +kernel

set_option maxHeartbeats 4000000 in
theorem thirteen124 : sharp 13 124 124 49 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply compute (x:=0) (h:=2)
  all_goals decide +kernel

theorem binary5 : sharp 2 5 4 7 := by
  apply compute (x:=1) (h:=3)
  all_goals decide +kernel

end Carry
