import Mathlib

namespace MUMUP

-- Boolean CNF representation.

abbrev Literal (v : Nat) := Fin v × Bool
abbrev Clause (v : Nat) := List (Literal v)
abbrev CNF (v : Nat) := List (Clause v)
abbrev Assignment (v : Nat) := Fin v → Bool

-- Literal evaluation.

def evalLiteral {v : Nat}
    (a : Assignment v) (l : Literal v) : Bool :=
  a l.1 == l.2

-- Mathematical definition of Boolean satisfiability.

def SAT {v : Nat} (φ : CNF v) : Prop :=
  ∃ a : Assignment v,
    ∀ c ∈ φ, ∃ l ∈ c, evalLiteral a l = true

-- The algorithm is synthesized directly from
-- the mathematical definition of Boolean satisfiability.

def algorithm {v : Nat} (φ : CNF v) :
    Decidable (SAT φ) := by
  unfold SAT
  infer_instance

-- Executable algorithm.

def solveSAT {v : Nat} (φ : CNF v) : Bool :=
  @decide (SAT φ) (algorithm φ)

-- Correctness.

theorem correctness {v : Nat} (φ : CNF v) :
    solveSAT φ = true ↔ SAT φ := by
  simp [solveSAT]

-- Input size: total number of literals.

def inputSize {v : Nat} (φ : CNF v) : Nat :=
  (φ.map List.length).sum

-- SAT tests.

#eval solveSAT (v := 2)
  [[(0, true)], [(1, false)]]

#eval solveSAT (v := 3)
  [[(0, true), (1, false)],
   [(1, true), (2, true)],
   [(2, false)]]

-- UNSAT tests.

#eval solveSAT (v := 1)
  [[(0, true)], [(0, false)]]

#eval solveSAT (v := 2)
  [[(0, true), (1, true)],
   [(0, false), (1, true)],
   [(0, true), (1, false)],
   [(0, false), (1, false)]]

-- Edge cases.

#eval solveSAT (v := 0) []
#eval solveSAT (v := 0) [[]]

-- Inspect the synthesized algorithm.

#print algorithm
#print solveSAT
#print correctness

-- Print implicit arguments and internal instances.

set_option pp.all true in
#print algorithm

set_option pp.all true in
#print solveSAT

-- Inspect decidability synthesis.

set_option pp.all true in
#synth Decidable
  (∃ a : Assignment 2,
    ∀ c ∈ ([[ (0, true) ]] : CNF 2),
      ∃ l ∈ c, evalLiteral a l = true)

-- Trace the complete instance synthesis process.

set_option trace.Meta.synthInstance true in
def inspectAlgorithm {v : Nat} (φ : CNF v) :
    Decidable (SAT φ) := by
  unfold SAT
  infer_instance

-- Inspect the generated term.

set_option pp.all true in
#print inspectAlgorithm

-- Axiom inspection.

#print axioms algorithm
#print axioms solveSAT
#print axioms correctness

end MUMUP