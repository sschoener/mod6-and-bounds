import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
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
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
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
import CC2.CompositeModel
import CC2.DirectWires
import CC2.DirectWires.Rows
import CC2.Goal
import CC2.Majority
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliMajority
import CC2.Problems.Majority.Direct.NearQuadratic
import CC2.Problems.Majority.Moduli.Bound
import CC2.Problems.Majority.Moduli.Reading
open Finset
open scoped Classical
noncomputable section
namespace CC2.DirectWires
variable {q β n s : ℕ}

theorem majority_wired {C : Fin s → MOD6 n} {a : Fin n → ZMod 6}
    (hc : ComputesWired C a fun x => n ≤ 2 * Majority.ones x) :
    Problems.Majority.Direct.quota 3 n ^ 2 ≤ (s+6) * 6 :=
  Problems.Majority.Direct.near_quadratic_gates (C := Fin.append C (unit a)) (wired_computes hc)

theorem majority_prime_power_wired [Fact q.Prime] (hq2 : q ≠ 2) (hβ : 0 < β)
    {C : Fin s → CC2.Composite.Gate (2*q^β) n} {a : Fin n → ZMod (2*q^β)}
    (hc : Composite.ComputesWired C a fun x => n ≤ 2 * Majority.ones x) :
    3 * Moduli.Threshold.quota (q^β) 2 n ^ 2 ≤ (s+2*q^β) * (2*q^β) :=
  haveI : NeZero (2*q^β) := ⟨by have := (Fact.out : q.Prime).pos; positivity⟩
  Moduli.Threshold.near_quadratic_gates hq2 hβ (C := Fin.append C (Composite.unit a))
    (Composite.wired_computes hc)

theorem majority_rows_wired [Fact q.Prime] (hq2 : q ≠ 2) (β μ : ℕ) [NeZero μ] (hμ : 1 < μ) :
    ∃ D, 0 < D ∧ ∀ n s (C : Fin s → Moduli.Row (2*q^β) μ n) (a : Fin n → ZMod (2*q^β)),
      Rows.ComputesWired C a (fun x => n ≤ 2 * Majority.ones x) →
      (n / (D * (Nat.log 2 n + 2)))^2 ≤ (s+n) * μ := by
  obtain ⟨D, hD, h⟩ := Problems.Majority.Moduli.near_quadratic hq2 β μ
  refine ⟨D, hD, fun n s C a hc => (h n (s+n) (Fin.append C (Rows.unit a)) ?_).1⟩
  obtain ⟨A, hA⟩ := Rows.wired_computes hμ hc
  exact ⟨A, hA⟩
end CC2.DirectWires
end
