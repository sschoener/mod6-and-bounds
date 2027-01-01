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
import CC2.Degree
import CC2.Model
open Finset Submodule Module
open scoped Classical
noncomputable section
namespace CC2
variable {K L : Type} [Field K] [Field L] {n t N s d r : ℕ}

theorem Low.scale {f : Cube n → L} (h : Low d f) (a : L) : Low d (a • f) := by
  have hh := (Low.const (n := n) (d := 0) a).mul h
  rw [zero_add] at hh
  exact hh
end CC2
end
