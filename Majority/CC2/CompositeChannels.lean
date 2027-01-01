import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Goal
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
variable {m q n s : ℕ} {K : Type} [CommRing K]

theorem flip_dot' (a : Fin n → ZMod m) (x : Cube n) :
    dot a (flipInput x) = (∑ i, a i) - dot a x := by
  unfold dot
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases h : x i <;> simp [flipInput,h]
section CRT
variable (hq : Nat.Coprime 2 q)

theorem dot_hom {L : Type} [CommRing L] (π : ZMod m →+* L) (a : Fin n → ZMod m) (x : Cube n) :
    dot (π ∘ a) x = π (dot a x) := by simp [dot,map_sum,apply_ite π]
end CRT
end CC2.Composite
end
