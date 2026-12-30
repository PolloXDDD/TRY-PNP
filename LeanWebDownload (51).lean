import Mathlib

namespace MUMUP

-- ==========================================
-- 1. BOOLEAN SATISFIABILITY
-- ==========================================

abbrev Literal (v : Nat) := Fin v × Bool
abbrev Clause (v : Nat) := List (Literal v)
abbrev CNF (v : Nat) := List (Clause v)
abbrev Assignment (v : Nat) := Fin v → Bool

def evalLiteral {v : Nat}
    (a : Assignment v) (l : Literal v) : Bool :=
  a l.1 == l.2

def SAT {v : Nat} (φ : CNF v) : Prop :=
  ∃ a : Assignment v,
    ∀ c ∈ φ, ∃ l ∈ c, evalLiteral a l = true

-- ==========================================
-- 2. ORIGINAL SYNTHESIZED ALGORITHM
-- ==========================================

def algorithm {v : Nat} (φ : CNF v) :
    Decidable (SAT φ) := by
  unfold SAT
  infer_instance

def solveSAT {v : Nat} (φ : CNF v) : Bool :=
  @decide (SAT φ) (algorithm φ)

theorem correctness {v : Nat} (φ : CNF v) :
    solveSAT φ = true ↔ SAT φ := by
  simp [solveSAT]

-- ==========================================
-- 3. INPUT ENCODING
-- ==========================================

inductive Symbol where
  | zero
  | one
  | blank
  | separator
  | endClause
  deriving DecidableEq, Repr, Inhabited

def encodeNat (n : Nat) : List Symbol :=
  (List.replicate n Symbol.one) ++ [Symbol.zero]

def encodeLiteral {v : Nat}
    (l : Literal v) : List Symbol :=
  encodeNat l.1.val ++
  [if l.2 then Symbol.one else Symbol.zero,
   Symbol.separator]

def encodeClause {v : Nat}
    (c : Clause v) : List Symbol :=
  c.flatMap encodeLiteral ++ [Symbol.endClause]

def encode {v : Nat} (φ : CNF v) : List Symbol :=
  encodeNat v ++ φ.flatMap encodeClause

def inputSize {v : Nat} (φ : CNF v) : Nat :=
  (encode φ).length

-- ==========================================
-- 4. DETERMINISTIC TURING MACHINE
-- ==========================================

inductive Direction where
  | left
  | right
  | stay
  deriving DecidableEq, Repr

structure Transition (q : Nat) where
  nextState : Fin (q + 1)
  write : Symbol
  move : Direction

structure Machine where
  states : Nat
  start : Fin (states + 1)
  accept : Fin (states + 1)
  reject : Fin (states + 1)
  transition :
    Fin (states + 1) →
    Symbol →
    Transition states

structure Configuration (M : Machine) where
  state : Fin (M.states + 1)
  head : Int
  tape : Int → Symbol

def initial (M : Machine)
    (input : List Symbol) : Configuration M :=
  {
    state := M.start
    head := 0
    tape := fun i =>
      if i < 0 then
        Symbol.blank
      else
        (input[i.toNat]?).getD Symbol.blank
  }

def halted (M : Machine)
    (c : Configuration M) : Bool :=
  c.state == M.accept || c.state == M.reject

def step (M : Machine)
    (c : Configuration M) : Configuration M :=
  if halted M c then
    c
  else
    let t := M.transition c.state (c.tape c.head)
    {
      state := t.nextState
      head :=
        match t.move with
        | .left => c.head - 1
        | .right => c.head + 1
        | .stay => c.head
      tape := fun i =>
        if i = c.head then t.write else c.tape i
    }

-- Every recursive iteration is one TM transition.

def run (M : Machine) :
    Nat → Configuration M → Configuration M
  | 0, c => c
  | n + 1, c => run M n (step M c)

-- ==========================================
-- 5. LINEAR TIME REQUIREMENT
-- ==========================================

def CorrectWithin
    (M : Machine)
    (bound : Nat → Nat) : Prop :=
  M.accept ≠ M.reject ∧
  ∀ (v : Nat) (φ : CNF v),
    let result :=
      run M (bound (inputSize φ))
        (initial M (encode φ))
    halted M result = true ∧
    (result.state = M.accept ↔ SAT φ)

-- General linear-time SAT.

def LinearSAT : Prop :=
  ∃ (M : Machine) (c d : Nat),
    CorrectWithin M (fun n => c * n + d)

-- Specific MUMUP bound.

def MUMUP : Prop :=
  ∃ M : Machine,
    CorrectWithin M (fun n => 2 * n + 10)

-- ==========================================
-- 6. AUTOMATIC SYNTHESIS TARGET
-- ==========================================

-- A machine together with its linear-time
-- correctness certificate.

structure LinearSolver where
  machine : Machine
  c : Nat
  d : Nat
  certificate :
    CorrectWithin machine (fun n => c * n + d)

-- Ask Lean to synthesize the complete solver.

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
def synthesizeLinearSolver : LinearSolver := by
  exact?

-- ==========================================
-- 7. EXTRACT THE SYNTHESIZED ALGORITHM
-- ==========================================

def explicitAlgorithm : Machine :=
  synthesizeLinearSolver.machine

theorem linearSAT_theorem : LinearSAT := by
  exact ⟨
    synthesizeLinearSolver.machine,
    synthesizeLinearSolver.c,
    synthesizeLinearSolver.d,
    synthesizeLinearSolver.certificate
  ⟩

-- ==========================================
-- 8. INSPECTION
-- ==========================================

set_option pp.all true in
#print synthesizeLinearSolver

#print explicitAlgorithm
#print linearSAT_theorem
#print axioms linearSAT_theorem

end MUMUP