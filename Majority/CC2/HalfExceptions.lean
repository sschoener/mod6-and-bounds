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
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.HalfSymmetric
import CC2.HalfTernary
import CC2.Model
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.HalfExceptions
open HalfSymmetric HalfTernary
variable {M n s e : ℕ}

/-- f is a sum of characters, indexed by ι, times functions of degree at most d. -/
def Rep (ι : Type) [Fintype ι] (d : ℕ) (f : Cube M → Trit) : Prop :=
  ∃ (u : ι → Fin M → Bit) (p : ι → Cube M → Trit),
    (∀ i, p i ∈ HalfSymmetric.Low M d) ∧ ∀ y, ∑ i, chi (u i) y * p i y = f y

theorem chi_sum {κ : Type} (s : Finset κ) (w : κ → Fin M → Bit) (y : Cube M) :
    ∏ i ∈ s, chi (w i) y = chi (∑ i ∈ s, w i) y := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, chi_mul]

theorem low_prod {κ : Type} (s : Finset κ) {d : ℕ} (p : κ → Cube M → Trit)
    (hp : ∀ i, p i ∈ HalfSymmetric.Low M d) :
    (∏ i ∈ s, p i) ∈ HalfSymmetric.Low M (d * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using const_mem (M := M) 1 0
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_not_mem ha, mul_add, mul_one, add_comm]
    exact low_mul (hp _) ih

theorem psi_sum {κ : Type} (s : Finset κ) (w : κ → Fin M → Trit) (y : Cube M) :
    ∏ i ∈ s, psi (w i) y = psi (∑ i ∈ s, w i) y := by
  induction s using Finset.induction_on with
  | empty => simp [psi_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, psi_mul]

theorem low4_prod {κ : Type} (s : Finset κ) {d : ℕ} (p : κ → Cube M → F4)
    (hp : ∀ i, p i ∈ Low4 M d) :
    (∏ i ∈ s, p i) ∈ Low4 M (d * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using const4_mem (M := M) 1 0
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_not_mem ha, mul_add, mul_one, add_comm]
    exact low4_mul (hp _) ih
end CC2.HalfExceptions
end
