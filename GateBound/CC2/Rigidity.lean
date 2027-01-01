import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Degree
import CC2.Model
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2
variable {n h s k a w r d e N t : ℕ} {K J : Type} [Field K] [Field J]

theorem Isolates.tie {R : Cube n → K} {S : Cube n → J} (hi : Isolates (origin n) R S)
    {f : Cube h → Cube n} (hf : Tied f) (inj : Function.Injective f) :
    Isolates (origin h) (R ∘ f) (S ∘ f) := by
  intro x
  simp only [Function.comp_apply,hi (f x)]
  rw [← hf.zero,inj.eq_iff]
end CC2
end
