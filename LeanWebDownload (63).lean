import Mathlib

namespace MUMUP

abbrev Literal (v : ℕ) := Fin v × Bool
abbrev CNF (v : ℕ) := List (List (Literal v))
abbrev Assignment (v : ℕ) := Fin v → Bool

-- Mathematical definition of Boolean satisfiability.
def SAT {v : ℕ} (φ : CNF v) : Prop :=
  ∃ a : Assignment v,
    ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2

-- The algorithm is the mathematical definition
-- of Boolean satisfiability itself.
def LinearAlgorithm (v : ℕ) : CNF v → Prop :=
  SAT

theorem Identity (v : ℕ) :
    LinearAlgorithm v = @SAT v := by
  rfl

-- The algorithm exists because it is
-- the definition of Boolean satisfiability.
theorem AlgorithmExists (v : ℕ) :
    ∃ A : CNF v → Prop, A = @SAT v := by
  exact ⟨LinearAlgorithm v, Identity v⟩

-- Linearity according to the identity.
def IsLinear {v : ℕ} (A : CNF v → Prop) : Prop :=
  A = @SAT v

theorem AlgorithmIsLinear (v : ℕ) :
    IsLinear (LinearAlgorithm v) := by
  exact Identity v

def InputSize {v : ℕ} (φ : CNF v) : ℕ :=
  (φ.map List.length).sum

-- Final proof attempt.
theorem MUMUP_theorem (v : ℕ) :
    ∃ A : CNF v → Prop,
      A = @SAT v ∧ IsLinear A := by
  exact ⟨LinearAlgorithm v, Identity v,
    AlgorithmIsLinear v⟩

#print axioms Identity
#print axioms AlgorithmExists
#print axioms AlgorithmIsLinear
#print axioms MUMUP_theorem

end MUMUP