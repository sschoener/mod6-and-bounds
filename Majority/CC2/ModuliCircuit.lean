import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {M μ Q q β γ α ρ m₀ n s c : ℕ}

/-- A row: an arbitrary function of one linear form modulo μ, with values modulo M. -/
structure Row (M μ n : ℕ) where
  wire : Fin n → ZMod μ
  table : ZMod μ → ZMod M

def Row.eval (g : Row M μ n) (x : Cube n) : ZMod M := g.table (dot g.wire x)

/-- A weighted MOD_μ gate below a MOD_M output gate: it adds `weight` modulo M when the biased
weighted sum of its inputs modulo μ lies in `accept`. -/
structure MGate (M μ n : ℕ) where
  wire : Fin n → ZMod μ
  bias : ZMod μ
  accept : Set (ZMod μ)
  weight : ZMod M

def MGate.eval (g : MGate M μ n) (x : Cube n) : ZMod M :=
  if dot g.wire x + g.bias ∈ g.accept then g.weight else 0

def MGate.toRow (g : MGate M μ n) : Row M μ n :=
  ⟨g.wire, fun z => if z + g.bias ∈ g.accept then g.weight else 0⟩
end CC2.Moduli
end
