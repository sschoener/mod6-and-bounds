import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Model
open scoped Classical
open Finset
namespace CC2
variable {n d e : ℕ} {K : Type} [Field K]
variable {f g : Cube n → K}

def origin (n : ℕ) : Cube n := fun _ => false
end CC2
