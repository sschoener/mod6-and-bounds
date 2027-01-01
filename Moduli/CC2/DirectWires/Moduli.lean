import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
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
import CC2.CompositeModel
import CC2.DirectWires.Rows
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliMixed
open Finset
open scoped Classical
noncomputable section
namespace CC2.DirectWires
variable {q β μ : ℕ}

theorem prime_power_quantitative_wired [Fact q.Prime] (hq2 : q ≠ 2) (hβ : β ≠ 0) :
    ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → CC2.Composite.Gate (2*q^β) n) (a : Fin n → ZMod (2*q^β)),
      Composite.ComputesWired C a (fun x => ∀ i, x i = true) →
      n*(q^β)^(Nat.log 2 n) < D*(Nat.log 2 n+1)^5*(q^β-1)^(Nat.log 2 n)*(s+2*q^β) := by
  haveI : NeZero (2*q^β) := ⟨by have := (Fact.out : q.Prime).pos; positivity⟩
  obtain ⟨D, N₀, h⟩ := Moduli.prime_power_quantitative hq2 hβ
  exact ⟨D, N₀, fun n hn s C a hc => h n hn (s+2*q^β) _ (Composite.wired_and hc)⟩

theorem odd_part_quantitative_wired [Fact q.Prime] (hq2 : q ≠ 2) (hρ : 3 ≤ ordCompl[2] μ) (β : ℕ) :
    ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Moduli.Row (2*q^β) μ n) (a : Fin n → ZMod (2*q^β)),
      Rows.ComputesWired C a (fun x => ∀ i, x i = true) →
      n*(ordCompl[2] μ)^(Nat.log 2 n) <
        D*(Nat.log 2 n+1)^(ordProj[2] μ+3)*(ordCompl[2] μ-1)^(Nat.log 2 n)*(s+n) := by
  have hμ : 1 < μ := lt_of_lt_of_le (by omega) (hρ.trans (Nat.ordCompl_le μ 2))
  obtain ⟨D, N₀, h⟩ := Moduli.odd_part_quantitative hq2 hρ β
  exact ⟨D, N₀, fun n hn s C a hc => h n hn (s+n) _ (Rows.wired_and hμ hc)⟩
end CC2.DirectWires
end
