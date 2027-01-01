import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Circuit
import CC2.Degree
import CC2.Goal
import CC2.Model
open Finset
noncomputable section
namespace CC2.TopSet
variable {n s : ℕ}

theorem score_translate (C : Fin s → MOD6 n) (b : ZMod 6) (y : Cube n) :
    score (translate ∘ C) y =
      ((∑ i, (C i).eval (flipInput y)) + b) - ((∑ i, (C i).eval (fun _ => true)) + b) := by
  have h : flipInput (fun _ => false : Cube n) = fun _ => true := by funext j; simp [flipInput]
  simp only [score, Function.comp_apply, translate_eval, h]
  ring

theorem flip_origin : flipInput (origin n) = fun _ => true := by
  funext j; simp [flipInput, origin]

theorem flip_all (y : Cube n) : (∀ i, flipInput y i = true) ↔ y = origin n := by
  constructor
  · intro h; funext i; simpa [flipInput, origin] using h i
  · rintro rfl i; simp [flipInput, origin]

/-- Two residues of ℤ/6 agree if they agree modulo 2 and modulo 3. -/
theorem crt_ne {a b : ZMod 6} (h : a ≠ b) : to2 a ≠ to2 b ∨ to3 a ≠ to3 b := by
  revert a b; decide
end CC2.TopSet
end
