import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Cover
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {μ ρ n m t w s a a₂ k l d N c e S S₂ d₁ d₂ : ℕ} {K : Type} [Field K] [Fintype Kˣ]

/-- A condition on row values with a small expansion along every affine family of forms. -/
def Spread (S d₁ : ℕ) (Ψ : (Fin s → ZMod μ) → K) : Prop :=
  ∀ (z : Fin s → ZMod μ) (w : ℕ) (V : Fin s → Fin w → ZMod μ),
    Expansion S d₁ (fun y : Cube w => Ψ (fun i => z i + dot (V i) y))
end CC2.Moduli
end
