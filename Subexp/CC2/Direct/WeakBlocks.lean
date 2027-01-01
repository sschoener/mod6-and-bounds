import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Model
import CC2.WeakDegree
import CC2.WeakOR
open Finset
open scoped Classical
noncomputable section
namespace CC2.Direct.WeakBlocks
variable {n p m : ℕ} {K : Type} [CommRing K] (π : ZMod 6 →+* K)
  (c : Finset (Fin m) → ZMod 6)

def blank (T : Finset (Fin m)) : K :=
  ∑ S, if T ⊆ S then π (c S) * (-1)^T.card else 0

theorem expansion (x : Cube m) :
    ∑ T, blank π c T * (if ∀ i ∈ T, x i = false then 1 else 0) = π (WeakOR.eval c x) := by
  simp only [blank,sum_mul]
  rw [sum_comm,WeakOR.map_eval]
  apply sum_congr rfl
  intro S _
  let Y := S.filter fun i => x i = false
  have term (T : Finset (Fin m)) :
      (if T ⊆ S then π (c S) * (-1)^T.card else 0) *
        (if ∀ i ∈ T, x i = false then 1 else 0) =
      if T ∈ Y.powerset then π (c S) * (-1)^T.card else 0 := by
    have e : T ∈ Y.powerset ↔ T ⊆ S ∧ ∀ i ∈ T, x i = false := by
      simp only [Y,mem_powerset,subset_iff,mem_filter,forall_and]
    simp only [e]
    split_ifs <;> simp_all
  simp_rw [term]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,WeakOR.mono_apply]
  have h := congrArg (fun z : ℤ => (z : K)) (Finset.sum_powerset_neg_one_pow_card (x := Y))
  have e : Y = ∅ ↔ ∀ i ∈ S, x i = true := by simp [Y,filter_eq_empty_iff]
  simpa [e] using congrArg (fun z => π (c S) * z) h

theorem cut {A : ℕ} (support : ∀ S, π (c S) ≠ 0 → S.card < A) (x : Cube m) :
    ∑ j ∈ range A, ∑ T ∈ powersetCard j (univ : Finset (Fin m)),
      blank π c T * (if ∀ i ∈ T, x i = false then 1 else 0) = π (WeakOR.eval c x) := by
  rw [← expansion π c x]
  simp only [powersetCard_eq_filter,powerset_univ,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  by_cases h : T.card < A
  · simp [h]
  · have z : blank π c T = 0 := by
      apply sum_eq_zero
      intro S _
      split
      next hs =>
        have : π (c S) = 0 := by
          by_contra ne
          exact h (lt_of_le_of_lt (card_le_card hs) (support S ne))
        rw [this,zero_mul]
      next => rfl
    simp [z]
end CC2.Direct.WeakBlocks
end
