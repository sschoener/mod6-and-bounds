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
open Finset
open scoped Classical
namespace CC2
variable {n s k : ℕ}

theorem choose_interval {m : ℕ} (hm : k ≤ m) (hm' : m+k ≤ n) :
    n.choose k ≤ n.choose m := by
  have first (j : ℕ) (hj : k ≤ j) (hh : j ≤ n/2) : n.choose k ≤ n.choose j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hh : m ≤ n/2
  · exact first m hm hh
  · rw [← Nat.choose_symm (show m ≤ n by omega)]
    exact first _ (by omega) (by omega)
end CC2
