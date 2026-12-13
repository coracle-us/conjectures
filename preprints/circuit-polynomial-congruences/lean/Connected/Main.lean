import Connected.Tally
/-! All primes, all offsets. No rank, size or congruence hypothesis on block counts. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Polynomial AlonTarsiOrders Cumulants
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem inputs (p m : ℕ) [Fact p.Prime] : Inputs p m := by
  intro n
  refine ⟨graph p m,part p m,?_⟩
  exact {
    empty := total_empty _ _
    full := evaluate p m
    split := fun _ _ _ _ ht => component _ _ ht
    cost := fun _ hg hh => part_cost p m hg hh
    core := fun _ _ _ h₀ => core_cost p m h₀ }

theorem successive (p m : ℕ) [Fact p.Prime] :
    Smooth (p:Loc p) 0 (Cumulants.next (progression p m) (pair p)) :=
  (inputs p m).smooth

theorem rectangle (p m : ℕ) [Fact p.Prime] {u v s t : ℕ} (hu : p^s ∣ u) (hv : p^t ∣ v) :
    (p:ℤ[X])^(1+s+t) ∣ circuitPolyStar (p*(u+v)+m)*circuitPolyStar m -
      (X^p-X)^(p*(u*v))*circuitPolyStar (p*u+m)*circuitPolyStar (p*v+m) :=
  (inputs p m).rect hu hv

end Connected
