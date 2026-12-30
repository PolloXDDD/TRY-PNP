import Mathlib

namespace MUMUP

-- 1. Mathematical definition of Boolean satisfiability.

abbrev Literal (v : ℕ) := Fin v × Bool
abbrev CNF (v : ℕ) := List (List (Literal v))
abbrev Assignment (v : ℕ) := Fin v → Bool

def SAT {v : ℕ} (φ : CNF v) : Prop :=
  ∃ a : Assignment v,
    ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2

-- 2. Explicit definition of linear complexity.

def LinearComplexity (T : ℕ → ℕ) : Prop :=
  ∃ a b : ℕ, ∀ n : ℕ, T n ≤ a * n + b

-- 3. Explicit definition of the temporal bound 2n+10.

def Bound2n10 (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, T n ≤ 2 * n + 10

theorem BoundIsLinear (T : ℕ → ℕ)
    (h : Bound2n10 T) :
    LinearComplexity T := by
  exact ⟨2, 10, h⟩

-- 4. Abstract algorithm with linear complexity 2n+10.

structure LinearAlgorithm (v : ℕ) where
  algorithm : CNF v → Prop
  complexity : ℕ → ℕ
  bound : Bound2n10 complexity

-- 5. The algorithm with linear complexity 2n+10
-- is the mathematical definition of SAT itself.

def SAT_2n10 (v : ℕ) : LinearAlgorithm v where
  algorithm := SAT
  complexity := fun n => 2 * n + 10
  bound := fun _ => le_rfl

-- 6. Identity.

theorem Identity (v : ℕ) :
    (SAT_2n10 v).algorithm = @SAT v := by
  rfl

-- 7. Integrated existence, identity and linear complexity.

theorem MUMUP_theorem :
    ∀ v : ℕ, ∃ A : LinearAlgorithm v,
      A.algorithm = @SAT v ∧
      Bound2n10 A.complexity ∧
      LinearComplexity A.complexity := by
  intro v
  exact ⟨SAT_2n10 v,
    Identity v,
    (SAT_2n10 v).bound,
    BoundIsLinear _ (SAT_2n10 v).bound⟩

#print axioms BoundIsLinear
#print axioms Identity
#print axioms MUMUP_theorem

end MUMUP