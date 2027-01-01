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
import CC2.Model
open Finset Submodule Module
open scoped Classical
noncomputable section
namespace CC2
variable {n s t N r k : ℕ}

def to3 : ZMod 6 →+* Trit where
  toFun := ternary
  map_zero' := by decide
  map_one' := by decide
  map_add' := by decide
  map_mul' := by decide

def to2 : ZMod 6 →+* Bit where
  toFun := binary
  map_zero' := by decide
  map_one' := by decide
  map_add' := by decide
  map_mul' := by decide
end CC2
end
