import Mathlib

namespace MUMUP

abbrev Literal (v : Nat) := Fin v × Bool
abbrev Clause (v : Nat) := List (Literal v)
abbrev CNF (v : Nat) := List (Clause v)
abbrev Assignment (v : Nat) := Fin v → Bool

def evalLiteral {v : Nat}
    (a : Assignment v) (l : Literal v) : Bool :=
  a l.1 == l.2

-- Mathematical definition of Boolean satisfiability.
def SAT {v : Nat} (φ : CNF v) : Prop :=
  ∃ a : Assignment v,
    ∀ c ∈ φ, ∃ l ∈ c, evalLiteral a l = true

-- Automatically synthesize a computable algorithm.
def algorithm {v : Nat} (φ : CNF v) :
    Decidable (SAT φ) := by
  unfold SAT
  infer_instance

-- Executable SAT solver.
def solveSAT {v : Nat} (φ : CNF v) : Bool :=
  @decide (SAT φ) (algorithm φ)

theorem correctness {v : Nat} (φ : CNF v) :
    solveSAT φ = true ↔ SAT φ := by
  simp [solveSAT]

-- Experimental execution.
#eval solveSAT (v := 2) [[(0, true)], [(1, false)]]

#eval solveSAT (v := 1) [[(0, true)], [(0, false)]]

#print algorithm
#print axioms algorithm

end MUMUP