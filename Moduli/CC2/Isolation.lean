import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Cover
import CC2.Degree
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2
variable {n s d M : ℕ}

theorem single_support {K : Type} [Field K] [Fintype Kˣ] {f : Cube n → K}
    (spec : Expansion M d f) (z : Cube n) (h : ∀ x, f x ≠ 0 ↔ x = z) :
    Fintype.card Kˣ ^ n ≤ M * volume K n d := by
  have hh (w : Fin n → Kˣ) : ∑ x, test (fun i => (w i : K)) x * f x ≠ 0 := by
    rw [sum_eq_single z]
    · apply mul_ne_zero _ ((h z).mpr rfl)
      apply prod_ne_zero_iff.mpr
      intro i _; split <;> simp
    · intro x _ hx; rw [not_ne_iff.mp (mt (h x).mp hx),mul_zero]
    · simp
  simpa [hh,Fintype.card_fun] using support_bound spec
end CC2
end
