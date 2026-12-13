import Hypertree.Block17
import Hypertree.Block22
import Hypertree.Dimension

/-! The 17-label and 22-label examples pass the quantified irreducibility test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Hypertree
open Module Finset
open Matrix


theorem Block17.irreducible : Irreducible Block17.triples :=
  Block17.certificate.irreducible (by simp) Block17.size_three Block17.degree_two

theorem Block22.irreducible : Irreducible Block22.triples :=
  Block22.certificate.irreducible (by simp) Block22.size_three Block22.degree_two

theorem Block17.distinct : Function.Injective (fun t ↦ (Block17.triples t).vertices) :=
  Block17.irreducible.distinct

theorem Block22.distinct : Function.Injective (fun t ↦ (Block22.triples t).vertices) :=
  Block22.irreducible.distinct

end Hypertree
