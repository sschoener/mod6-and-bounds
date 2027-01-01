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
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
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
import CC2.Direct.Gate
import CC2.Direct.ProductBound
import CC2.Direct.RecycleScale
import CC2.DirectWires
import CC2.Goal
open Finset
open scoped Classical
noncomputable section
namespace CC2.DirectWires
variable {n s : ℕ}

theorem near_power_wired (C : Fin s → MOD6 n) (a : Fin n → ZMod 6) (hn : 0 < n)
    (hc : ComputesANDWired C a) :
    let L := Nat.log 2 n
    (3^L)^5 < 2^28*(L+21)^8*(s+6)^5 :=
  Direct.Recycle.near_power _ hn (wired_and hc)

theorem power_wired (C : Fin s → MOD6 n) (a : Fin n → ZMod 6) (hn : 0 < n)
    (hc : ComputesANDWired C a) :
    n^3 < (2048*(s+6))^2 :=
  Direct.Secant.power _ hn (wired_and hc)

theorem crossover_wired (C : Fin s → MOD6 n) (a : Fin n → ZMod 6) (hn : 196126 ≤ n)
    (hc : ComputesANDWired C a) :
    n < s + 6 :=
  Direct.Elimination.crossover _ (wired_and hc) hn
end CC2.DirectWires
end
