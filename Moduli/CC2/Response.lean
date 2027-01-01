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
import CC2.Quotient
open Finset Submodule Module
open scoped Classical
noncomputable section
namespace CC2
variable {K L : Type} [Field K] [Field L] {s r d t N e p q M D : ℕ}

def bank (B : Fin r → Fin (t*N) → K) (l : Fin (t*r)) : Fin N → K :=
  part (B (finProdFinEquiv.symm l).2) (finProdFinEquiv.symm l).1

omit [Field K] in
theorem bank_eval (B : Fin r → Fin (t*N) → K) (j : Fin t) (i : Fin r) :
    bank B (finProdFinEquiv (j,i)) = part (B i) j := by
  unfold bank
  rw [Equiv.symm_apply_apply]
end CC2
end
