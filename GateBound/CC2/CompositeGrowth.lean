import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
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
import CC2.Intervals
import CC2.Model
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
open CC2.GateBound CC2.GateBound.Growth.Intervals
variable {q n m t w s a r k l d : ℕ} {K : Type} [CommRing K]

theorem dot_join_left' {f : Cube k → Cube n} {g : Cube l → Cube m} (hg : Tied g)
    (b : Fin (n+m) → K) (j : Fin k) :
    dot b (joinMask f g (single (Fin.castAdd l j))) =
      dot (b ∘ Fin.castAdd m) (f (single j)) := by
  have he : (fun i => single (Fin.castAdd l j) (Fin.natAdd k i)) = origin l := by
    funext i; simp [single,origin,Fin.ext_iff]; omega
  rw [joinMask,he,hg.zero]
  unfold single
  simp [dot,Fin.sum_univ_add,origin]

theorem dot_join_right' {f : Cube k → Cube n} {g : Cube l → Cube m} (hf : Tied f)
    (b : Fin (n+m) → K) (j : Fin l) :
    dot b (joinMask f g (single (Fin.natAdd k j))) =
      dot (b ∘ Fin.natAdd n) (g (single j)) := by
  have he : (fun i => single (Fin.natAdd k j) (Fin.castAdd l i)) = origin k := by
    funext i; simp [single,origin,Fin.ext_iff]; omega
  rw [joinMask,he,hf.zero]
  unfold single
  simp [dot,Fin.sum_univ_add,origin]

def price (d c : ℕ) (z : K) := if z = 0 then c / d else c

def prefQ (b : Fin d → K) (i : Fin d) := ∑ t, if t < i then b t else 0

theorem segment_sum_q (b : Fin d → K) {i j : Fin d} (h : i ≤ j) :
    dot b (segment i j) + prefQ b i = prefQ b j := by
  unfold prefQ dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [GateBound.Growth.Intervals.segment,decide_eq_true_eq]
  split_ifs <;> first | omega | simp_all

theorem collision_q (b : Fin d → K) (i j : Fin d) :
    dot b (interval (i,j)) = 0 ↔ prefQ b i = prefQ b j := by
  rcases le_total i j with h|h
  · simp only [interval,min_eq_left h,max_eq_right h]
    exact ⟨fun hz => by simpa [hz] using segment_sum_q b h,
      fun he => add_right_cancel ((segment_sum_q b h).trans (by rw [zero_add,he]))⟩
  simp only [interval,min_eq_right h,max_eq_left h]
  exact ⟨fun hz => by simpa [hz] using (segment_sum_q b h).symm,
    fun he => add_right_cancel ((segment_sum_q b h).trans (by rw [zero_add,he]))⟩
end CC2.Composite
end
