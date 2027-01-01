import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Goal
open Finset
open scoped Classical Pointwise
noncomputable section
namespace CC2.WeakDegree
variable {n k : ℕ}

/-- The nonzero wires of a `MOD6` gate. -/
def supp (g : MOD6 n) : Finset (Fin n) := univ.filter fun j => g.wire j ≠ 0
end CC2.WeakDegree
end
