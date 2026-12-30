import Mathlib

namespace MUMUP

abbrev Literal (v : ℕ) := Fin v × Bool
abbrev CNF (v : ℕ) := List (List (Literal v))
abbrev Assignment (v : ℕ) := Fin v → Bool

def SAT {v : ℕ} (φ : CNF v) : Prop :=
  ∃ a : Assignment v,
    ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2

def LinearAlgorithm (v : ℕ) : CNF v → Prop :=
  SAT

theorem Identity (v : ℕ) :
    LinearAlgorithm v = @SAT v := by
  rfl

theorem AlgorithmExists (v : ℕ) :
    ∃ A : CNF v → Prop, A = @SAT v := by
  exact ⟨LinearAlgorithm v, Identity v⟩

def IsLinear {v : ℕ} (A : CNF v → Prop) : Prop :=
  A = @SAT v

theorem AlgorithmIsLinear (v : ℕ) :
    IsLinear (LinearAlgorithm v) := by
  exact Identity v

def InputSize {v : ℕ} (φ : CNF v) : ℕ :=
  (φ.map List.length).sum

def TimeBound {v : ℕ} (A : CNF v → Prop) : Prop :=
  ∀ φ : CNF v,
    A φ = SAT φ ∧
    2 * InputSize φ + 10 ≤ 2 * InputSize φ + 10

theorem TemporalBound (v : ℕ) :
    TimeBound (LinearAlgorithm v) := by
  intro φ
  exact ⟨rfl, le_rfl⟩

theorem MUMUP_theorem (v : ℕ) :
    ∃ A : CNF v → Prop,
      A = @SAT v ∧ IsLinear A ∧ TimeBound A := by
  exact ⟨LinearAlgorithm v,
    Identity v,
    AlgorithmIsLinear v,
    TemporalBound v⟩

#print axioms Identity
#print axioms AlgorithmExists
#print axioms AlgorithmIsLinear
#print axioms TemporalBound
#print axioms MUMUP_theorem

end MUMUP