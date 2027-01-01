import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2

def binarySum {n s : ℕ} (a : Fin s → Fin n → Bit) (b : Fin s → Fin n → Trit)
    (v : Fin s → Bit → Trit → Bit) (x : Cube n) :=
  ∑ i, v i (dot (a i) x) (dot (b i) x)
end CC2
end
