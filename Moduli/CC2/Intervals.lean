import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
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
import CC2.Degree
import CC2.GateBound
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.GateBound.Growth.Intervals
variable {n s a k d : ℕ}

def segment (i j : Fin d) : Cube d := fun t => decide (i ≤ t ∧ t < j)
def interval (p : Fin d × Fin d) : Cube d := segment (min p.1 p.2) (max p.1 p.2)

def pairs (d : ℕ) := univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2)

theorem count_pairs (d : ℕ) : (pairs d).card + d = d^2 := by
  have h := filter_card_add_filter_neg_card_eq_card (s := univ)
    (fun p : Fin d × Fin d => p.1 ≠ p.2)
  have he : (univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d := by
    rw [card_filter,Fintype.sum_prod_type]; simp
  simpa [pairs,he,pow_two] using h

def toggle (u : Cube d) (x : Cube 1) := if x 0 then u else origin d

theorem toggle_face {p : Fin d × Fin d} (hp : p ∈ pairs d) : Face (toggle (interval p)) := by
  have h : min p.1 p.2 < max p.1 p.2 := by
    have := (mem_filter.mp hp).2
    rcases lt_or_gt_of_ne this with h|h
    · rwa [min_eq_left h.le,max_eq_right h.le]
    rwa [min_eq_right h.le,max_eq_left h.le]
  constructor
  · intro j
    by_cases hj : interval p j = true
    · exact Or.inr ⟨0,fun x => by cases hx : x 0 <;> simp [toggle,hx,hj,origin]⟩
    exact Or.inl (fun x => by cases hx : x 0 <;> simp [toggle,hx,hj,origin])
  intro x hx
  have he := congrFun hx (min p.1 p.2)
  funext i; fin_cases i
  cases hu : x 0 <;> simp [toggle,interval,segment,origin,h,hu] at *
end CC2.GateBound.Growth.Intervals
end
