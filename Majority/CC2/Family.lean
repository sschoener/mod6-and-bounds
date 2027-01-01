import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Binary
import CC2.Circuit
import CC2.Degree
import CC2.Goal
import CC2.Model
import CC2.Rank
open Finset
open scoped Classical
noncomputable section
namespace CC2.Search
variable {n s : ℕ} (C : Fin s → MOD6 n)

abbrev gates := translate ∘ C
abbrev rows₂ := fun i => (gates C i).a
abbrev rows₃ := fun i => (gates C i).b
abbrev tables₂ := channel to2 (gates C)
abbrev tables₃ := channel to3 (gates C)
abbrev P := binarySum (rows₂ C) (rows₃ C) (tables₂ C)
abbrev Q := ternarySum (rows₂ C) (rows₃ C) (tables₃ C)

theorem centered : P C (origin n) = 0 ∧ Q C (origin n) = 0 := by
  change binarySum _ _ _ _ = 0 ∧ ternarySum _ _ _ _ = 0
  rw [← (channels (gates C)).1, ← (channels (gates C)).2]
  exact (crt_zero _).mpr (sub_self _)

/-- Pull correctness back to these very gates, without a sixfold size increase. -/
theorem correct_iff : ComputesAND C ↔ Isolates (origin n) (P C) (Q C) := by
  change ComputesAND C ↔ Isolates _ (binarySum _ _ _) (ternarySum _ _ _)
  rw [← (channels (gates C)).1, ← (channels (gates C)).2]
  refine ⟨translate_and C,fun h => ?_⟩
  obtain ⟨S,hS⟩ := (model _).mpr h
  refine ⟨-(∑ i, (C i).eval (flipInput (origin n))), S, fun x => ?_⟩
  have inv : flipInput (flipInput x) = x := by ext; simp [flipInput]
  simpa [score,gates,translate_eval,inv,flipInput,origin,funext_iff,sub_eq_add_neg]
    using hS (flipInput x)
end CC2.Search
end
