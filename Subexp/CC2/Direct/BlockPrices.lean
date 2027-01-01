import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.SubexpSharp
open Finset
namespace CC2.Direct.BlockPrices

theorem bill (m c D : ℕ) (fits : D ≤ c*m) :
    (∑ j ∈ range D, m.choose j * c^j) * D^D ≤ D * (3*c*m)^D := by
  calc
    _ ≤ (∑ j ∈ range D, m.choose j * c^j) * (3^D * D.factorial) :=
      Nat.mul_le_mul_left _ (SubexpSharp.pow_self_le D)
    _ = (∑ j ∈ range D, m.choose j * c^j * D.factorial) * 3^D := by
      rw [← sum_mul]
      ring
    _ ≤ (∑ _ ∈ range D, (c*m)^D) * 3^D := by
      apply Nat.mul_le_mul_right
      exact sum_le_sum fun j hj => SubexpSharp.term_le (mem_range.mp hj).le fits
    _ = _ := by
      rw [sum_const,card_range,smul_eq_mul]
      simp only [mul_pow]
      ring
end CC2.Direct.BlockPrices
