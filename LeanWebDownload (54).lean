import Mathlib

namespace MUMUP

abbrev Literal (v : Nat) := Fin v × Bool
abbrev Clause (v : Nat) := List (Literal v)
abbrev CNF (v : Nat) := List (Clause v)
abbrev Assignment (v : Nat) := Fin v → Bool

def SAT {v : Nat} (φ : CNF v) : Prop :=
  ∃ a : Assignment v,
    ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2

def algorithm {v : Nat} (φ : CNF v) : Bool :=
  haveI : Decidable (SAT φ) := by
    unfold SAT
    infer_instance
  decide (SAT φ)

theorem correctness {v : Nat} (φ : CNF v) :
    algorithm φ = true ↔ SAT φ := by
  simp [algorithm]

-- The mathematical definition itself.
def mathematicalDefinition {v : Nat} (φ : CNF v) : Bool :=
  haveI : Decidable (SAT φ) := by
    unfold SAT
    infer_instance
  decide (SAT φ)

-- Identity.
theorem identity (v : Nat) :
    @algorithm v = @mathematicalDefinition v := by
  rfl

-- Transfer every property through identity.
theorem identity_transfer (v : Nat)
    (P : (CNF v → Bool) → Prop) :
    P (@algorithm v) ↔ P (@mathematicalDefinition v) := by
  rfl

#print algorithm
#print identity
#print identity_transfer

#print axioms correctness
#print axioms identity
#print axioms identity_transfer

theorem linear_time_transfer
    (v : Nat)
    (LinearTime : (CNF v → Bool) → Prop) :
    LinearTime (@mathematicalDefinition v) →
    LinearTime (@algorithm v) := by
  rw [identity v]
  exact id

#print axioms linear_time_transfer
end MUMUP