import Products

/-!
# A genuine GHZ source

The common amplitude (1+i)/2 differs from 1/√2 by a global phase.
The pure-state projector has entries 1/2 on the two constant words and
their coherences, and zero elsewhere.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses
noncomputable section
open Matrix Finset

abbrev qubits (α : Type) : α → ℕ := fun _ => 2
abbrev Bits (α : Type) := Word (qubits α)

def zeros (α : Type) : Bits α := fun _ => 0
def ones (α : Type) : Bits α := fun _ => 1

theorem zeros_ne_ones (α : Type) [Nonempty α] : zeros α ≠ ones α := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact fun h => (by decide : (0 : Fin 2) ≠ 1) (congrFun h i)

def amplitude : ℂ := ⟨1/2,1/2⟩

theorem amplitude_sq : amplitude * star amplitude = 1/2 := by
  apply Complex.ext <;> norm_num [amplitude,Complex.star_def]

variable {α : Type} [Fintype α] [DecidableEq α]

def ghzVector (α : Type) [Fintype α] [DecidableEq α] (u : Bits α) : ℂ :=
  if u = zeros α ∨ u = ones α then amplitude else 0

def ghz (α : Type) [Fintype α] [DecidableEq α] : Operator (Bits α) :=
  projector (ghzVector α)

theorem ghz_diagonal (u : Bits α) :
    ghz α u u = if u = zeros α ∨ u = ones α then 1/2 else 0 := by
  rw [ghz,projector_entry,ghzVector]
  split
  · exact amplitude_sq
  · simp

theorem ghz_trace (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    (ghz α).trace = 1 := by
  rw [Matrix.trace]
  change ∑ u, ghz α u u = 1
  rw [← sum_subset (subset_univ ({zeros α,ones α} : Finset (Bits α)))]
  · simp [ghz_diagonal,zeros_ne_ones]
    norm_num
  · intro u _ hu
    rw [ghz_diagonal,if_neg]
    simpa only [mem_insert,mem_singleton] using hu

theorem ghz_density (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    Density (ghz α) := ⟨projector_positive _,ghz_trace _⟩

theorem ghz_nonzero {x : Bits α → ℂ} (h : projector x = ghz α) {u : Bits α} :
    x u ≠ 0 ↔ u = zeros α ∨ u = ones α := by
  have he := congrArg (fun A : Operator (Bits α) => A u u) h
  change projector x u u = ghz α u u at he
  rw [projector_entry,ghz_diagonal] at he
  by_cases hu : u = zeros α ∨ u = ones α
  · rw [if_pos hu] at he
    exact ⟨fun _ => hu,fun _ hx => by rw [hx,zero_mul] at he; norm_num at he⟩
  · rw [if_neg hu] at he
    have hx : x u = 0 := by simpa using he
    simp [hx,hu]

theorem ghz_requires_top {P : Setoid α} (h : ghz α ∈ pure (qubits α) P) : P = ⊤ := by
  classical
  obtain ⟨x,hx,_,he⟩ := h
  have hz := (ghz_nonzero he (u := zeros α)).mpr (Or.inl rfl)
  have ho := (ghz_nonzero he (u := ones α)).mpr (Or.inr rfl)
  apply Setoid.eq_top_iff.mpr
  intro i j
  by_contra hn
  let w : Bits α := fun l => if Quotient.mk P l = Quotient.mk P i then 0 else 1
  have hw : x w ≠ 0 := by
    apply hx.splice hz ho
    intro b
    by_cases hb : b = Quotient.mk P i
    · exact Or.inl (fun l hl => if_pos (hl.trans hb))
    · exact Or.inr (fun l hl => if_neg (fun hli => hb (hl.symm.trans hli)))
  have hji : Quotient.mk P j ≠ Quotient.mk P i := fun h => hn (Quotient.eq.mp h.symm)
  rcases (ghz_nonzero he).mp hw with hw' | hw'
  · have h' : (1 : Fin 2) = 0 := (if_neg hji : w j = 1).symm.trans (congrFun hw' j)
    exact (by decide : (1 : Fin 2) ≠ 0) h'
  · have h' : (0 : Fin 2) = 1 := (if_pos rfl : w i = 0).symm.trans (congrFun hw' i)
    exact (by decide : (0 : Fin 2) ≠ 1) h'

end
end PartitionClasses
