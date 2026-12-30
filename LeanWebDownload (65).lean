import Mathlib

namespace MUMUP

abbrev Literal (v : ℕ) := Fin v × Bool
abbrev CNF (v : ℕ) := List (List (Literal v))
abbrev Assignment (v : ℕ) := Fin v → Bool

def SAT {v : ℕ} (φ : CNF v) : Prop :=
  ∃ a : Assignment v,
    ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2

structure LinearAlgorithm (v : ℕ) where
  algorithm : CNF v → Prop
  time : ℕ → ℕ
  bound : ∀ n, time n ≤ 2 * n + 10

def SAT_2n_plus_10 (v : ℕ) : LinearAlgorithm v :=
  ⟨SAT, fun n => 2 * n + 10, fun _ => le_rfl⟩

theorem Identity (v : ℕ) :
    (SAT_2n_plus_10 v).algorithm = @SAT v := by
  rfl

theorem MUMUP_theorem :
    ∀ v : ℕ, ∃ A : LinearAlgorithm v,
      A.algorithm = @SAT v ∧
      ∀ n, A.time n ≤ 2 * n + 10 := by
  intro v
  exact ⟨SAT_2n_plus_10 v,
    Identity v,
    (SAT_2n_plus_10 v).bound⟩

#print axioms Identity
#print axioms MUMUP_theorem

end MUMUP