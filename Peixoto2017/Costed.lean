module

public import Mathlib.Data.Nat.Notation

/-! # Computations that count their steps

The cost model of the running times of `Peixoto2017.Costs`: a computation runs in the state monad
`Costed`, whose state is the number of steps taken so far. `Costed.step a` returns `a` and counts
one step; `Costed.value` and `Costed.steps` are the result and the number of steps of a run started
from zero. What one step may do is a convention of the algorithms written in the monad, which
`Peixoto2017.Costs` states. -/

@[expose] public section

namespace Peixoto2017

/-- A computation that counts its steps: a state monad whose state is the number of steps taken
so far. -/
abbrev Costed (α : Type) : Type := StateM ℕ α

namespace Costed

/-- One step that returns `a`. -/
def step {α : Type} (a : α) : Costed α := modify (· + 1) *> pure a

/-- The result of a computation. -/
def value {α : Type} (m : Costed α) : α := (m.run 0).1

/-- The number of steps of a computation. -/
def steps {α : Type} (m : Costed α) : ℕ := (m.run 0).2

end Costed

end Peixoto2017
