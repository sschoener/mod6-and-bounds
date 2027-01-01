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
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
variable {q n s k L : ℕ}

theorem penalty_q {D : ℕ} (hD : 0 < D) (hk : 2*q*k ≤ D) : (D+q)^k ≤ 2*D^k := by
  have aux (j : ℕ) (hj : q*j ≤ D) : (D-q*j)*(D+q)^j ≤ D*D^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : q*(j+1) = q*j+q := by ring
      have h : (D-q*(j+1))*(D+q) ≤ (D-q*j)*D := by
        have e : D-q*(j+1)+q = D-q*j := by omega
        rw [← e]; nlinarith [Nat.sub_le D (q*(j+1))]
      rw [pow_succ',pow_succ,← mul_assoc,← mul_assoc]
      apply (Nat.mul_le_mul_right _ h).trans
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (ih (by omega))
  have e2 : 2*q*k = 2*(q*k) := by ring
  have hq : q*k ≤ D := by omega
  apply Nat.le_of_mul_le_mul_left _ hD
  calc D*(D+q)^k ≤ (2*(D-q*k))*(D+q)^k := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((D-q*k)*(D+q)^k) := by ring
    _ ≤ 2*(D*D^k) := Nat.mul_le_mul_left _ (aux k hq)
    _ = D*(2*D^k) := by ring
end CC2.Composite
end
