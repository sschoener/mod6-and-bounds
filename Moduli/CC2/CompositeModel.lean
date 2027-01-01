import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
variable {m d n s : ℕ}

/-- A weighted MODₘ gate: it outputs `weight` when the biased weighted sum of its Boolean
inputs lies in `accept`, and 0 otherwise. -/
structure Gate (m n : ℕ) where
  wire : Fin n → ZMod m
  bias : ZMod m
  accept : Set (ZMod m)
  weight : ZMod m

def Gate.eval (g : Gate m n) (x : Cube n) : ZMod m :=
  if dot g.wire x + g.bias ∈ g.accept then g.weight else 0

/-- The output gate tests the biased sum of the bottom gates against an accepting set. -/
def ComputesAND (C : Fin s → Gate m n) :=
  ∃ (bias : ZMod m) (accept : Set (ZMod m)), ∀ x,
    (∑ i, (C i).eval x) + bias ∈ accept ↔ ∀ i, x i = true
end CC2.Composite
end
