import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Degree
import CC2.Model
open Finset
open scoped Classical
namespace CC2
variable {n s h w k a : ℕ}

theorem local_degree {K : Type} [Field K] (S : Finset (Fin n)) (f : Cube n → K)
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : Low S.card f := by
  let restrict (x : Cube n) : ↥S → Bool := fun i => x i
  let extend (b : ↥S → Bool) (i : Fin n) := if h : i ∈ S then b ⟨i,h⟩ else false
  let v (b : ↥S → Bool) (i : Fin n) (y : Bool) : K :=
    if i ∈ S → y = extend b i then 1 else 0
  have he (b : ↥S → Bool) (x : Cube n) :
      ∏ i, v b i (x i) = if restrict x = b then 1 else 0 := by
    split
    · rename_i h; subst b
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ S <;> simp [v, extend,restrict,hi]
    · rename_i h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ i.val)
      simpa [v,extend,i.property,restrict] using hi
  have eq : f = ∑ b : ↥S → Bool, (fun x => f (extend b) * ∏ i, v b i (x i)) := by
    ext x
    simp [sum_apply,he]
    apply hf
    intro i hi
    simp [extend,restrict,hi]
  rw [eq]
  apply Low.sum
  intro b _
  exact Low.atom _ S le_rfl _ (by intro i hi; simp [v,hi])
end CC2
