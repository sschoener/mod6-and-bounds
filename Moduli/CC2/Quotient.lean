import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Model
import CC2.Switch
open Finset Submodule Module
open scoped Classical
noncomputable section
namespace CC2
variable {K L : Type} [Field K] [Field L] {n t N s d r : ℕ}

/-- Value of a linear measurement on a masked copy. -/
def part (a : Fin (t*N) → K) (j : Fin t) (l : Fin N) := a (finProdFinEquiv (j,l))

theorem blocks_zero (a : Fin (t*N) → K) (y : Cube N)
    (h : ∀ j, dot (part a j) y = 0) (u : Cube t) :
    dot a ((blocks t N).send y u) = 0 := by
  unfold dot
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro j _
  have key (l : Fin N) : (blocks t N).send y u (finProdFinEquiv (j,l)) = (u j && y l) := by
    change (u (finProdFinEquiv.symm (finProdFinEquiv (j,l))).1 && y (finProdFinEquiv.symm (finProdFinEquiv (j,l))).2) = _
    rw [Equiv.symm_apply_apply]
  cases hj : u j
  · simp [key,hj]
  · simpa [key,hj,part,dot] using h j
end CC2
end
