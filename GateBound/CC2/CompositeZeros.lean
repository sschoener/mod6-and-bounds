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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
variable {q n s w r a h : ℕ} [Fact q.Prime]

theorem prime_q : q.Prime := Fact.out

theorem card_units : Fintype.card (ZMod q)ˣ = q - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime prime_q]
open Real in

theorem tradeoff {c W A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hW : 2*c^2*A + 2*c*D < W) (h : W/c - √(W*A/2) ≤ D) : False := by
  have hW0 : 0 < W := by nlinarith
  set X := W/c - D with hXdef
  clear_value X
  have hcX : W < 2*c*X := by
    rw [hXdef, mul_sub, show 2*c*(W/c) = 2*W by field_simp; ring]
    nlinarith
  have hX0 : 0 ≤ X := by nlinarith
  have hXs : X ≤ √(W*A/2) := by linarith
  have hsq : X^2 ≤ W*A/2 := by
    have := pow_le_pow_left₀ hX0 hXs 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have h4 : W^2 < (2*c*X)^2 := pow_lt_pow_left₀ hcX hW0.le (by norm_num)
  have e4 : (2*c*X)^2 = 4*c^2*X^2 := by ring
  have h45 : 4*c^2*X^2 ≤ 4*c^2*(W*A/2) := mul_le_mul_of_nonneg_left hsq (by positivity)
  have e5 : 4*c^2*(W*A/2) = (2*c^2*A)*W := by ring
  have e6 : W^2 = W*W := by ring
  have h5 : W*W < (2*c^2*A)*W := by rw [← e6, ← e5]; rw [e4] at h4; linarith
  have h6 : W < 2*c^2*A := lt_of_mul_lt_mul_right h5 hW0.le
  nlinarith
end CC2.Composite
end
