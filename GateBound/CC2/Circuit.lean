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
import CC2.Binary
import CC2.Degree
import CC2.Model
import CC2.Rank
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

def channel {K : Type} [Field K] (π : ZMod 6 →+* K) (C : Fin s → Gate n)
    (i : Fin s) (x : Bit) (y : Trit) :=
  π ((C i).table x y - (C i).eval (origin n))

theorem channels (C : Fin s → Gate n) :
    binary ∘ score C = binarySum (fun i => (C i).a) (fun i => (C i).b) (channel to2 C) ∧
    ternary ∘ score C = ternarySum (fun i => (C i).a) (fun i => (C i).b) (channel to3 C) := by
  change to2 ∘ score C = _ ∧ to3 ∘ score C = _
  constructor <;> ext x <;>
    simp [score,binarySum,ternarySum,channel,origin,Gate.eval,sum_sub_distrib] <;> rfl
end CC2
end
