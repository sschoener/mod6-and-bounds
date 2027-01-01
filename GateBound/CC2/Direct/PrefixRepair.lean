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
import CC2.Binary
import CC2.Cover
import CC2.Degree
import CC2.Direct.Scale
import CC2.Model
open Finset Module
open scoped Classical
noncomputable section
namespace CC2.Direct.PrefixRepair
open GateBound

local instance : Fintype Four := Fintype.ofFinite _
variable {k n s t L r : ℕ}

def weight (w : Fin k → Fourˣ) := test (fun j => (w j : Four))

theorem functional (w : Fin k → Fourˣ) :
    ∃ φ : Dual Bit Four, φ (weight w (origin k)) = 1 := by
  have hn : weight w (origin k) ∉ (⊥ : Submodule Bit Four) := by
    simp [weight,test,origin,prod_ne_zero_iff]
  obtain ⟨φ,hφ,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hn inferInstance
  exact ⟨φ,(show ∀ z : Bit, z ≠ 0 → z = 1 by decide) _ hφ⟩
open Shifts
open ExactProjection

theorem ball (k : ℕ) : 2 * volume Four k 1 = (k+2)*2^k := by
  have recu (m j : ℕ) : budget Four (m+1) 1 j =
      budget Four m 1 (j+1) + 2 * budget Four m 1 j := by
    rw [← step (1 : Fourˣ),← add_sum_erase _ _ (mem_univ 1)]
    simp only [if_true]
    congr 1
    rw [sum_congr rfl (g := fun _ => budget Four m 1 j)
      (fun i hi => by rw [if_neg (mem_erase.mp hi).1.symm,add_zero]),
      sum_const,card_erase_of_mem (mem_univ _),card_univ,units_four,smul_eq_mul]
  have zero (m) : budget Four m 1 1 = 2^m := by
    induction m with
    | zero => simp [budget]
    | succ m ih =>
      rw [recu,ih,show budget Four m 1 (1+1) = 0 by simp [budget],pow_succ]
      ring
  change 2 * budget Four k 1 0 = _
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    rw [recu,zero,pow_succ]
    nlinarith
end CC2.Direct.PrefixRepair
end
