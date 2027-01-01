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
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2
variable {n s N : ℕ}

def pad (_h : N ≤ n) (x : Cube N) (i : Fin n) :=
  if h' : i.val < N then x ⟨i.val,h'⟩ else false

theorem pad_tied (h : N ≤ n) : Tied (pad h) := by
  intro i
  by_cases hi : i.val < N
  · exact Or.inr ⟨⟨i.val,hi⟩,fun x => by simp [pad,hi]⟩
  · exact Or.inl (fun x => by simp [pad,hi])

theorem pad_inj (h : N ≤ n) : Function.Injective (pad h) := by
  intro x y he
  funext i
  simpa [pad] using congrFun he (Fin.castLE h i)
end CC2
end
