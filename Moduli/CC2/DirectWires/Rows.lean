import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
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
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.CompositeModel
import CC2.Model
import CC2.ModuliCircuit
open Finset
open scoped Classical
noncomputable section
namespace CC2.DirectWires
variable {m M μ n s : ℕ}

theorem dot_single' {K : Type} [CommRing K] (j : Fin n) (x : Cube n) :
    dot (Pi.single j (1 : K)) x = if x j then 1 else 0 := by
  unfold dot
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Pi.single_apply, hk]
  · simp
namespace Composite

/-- The output gate tests the biased sum of the bottom gates and of the weighted inputs. -/
def ComputesWired (C : Fin s → CC2.Composite.Gate m n) (a : Fin n → ZMod m) (f : Cube n → Prop) :=
  ∃ (bias : ZMod m) (accept : Set (ZMod m)), ∀ x,
    (∑ i, (C i).eval x) + dot a x + bias ∈ accept ↔ f x

/-- The gate that outputs v exactly when ⟨a, x⟩ = v. -/
def unit [NeZero m] (a : Fin n → ZMod m) (i : Fin m) : CC2.Composite.Gate m n :=
  ⟨a, 0, {ZMod.finEquiv m i}, ZMod.finEquiv m i⟩

/-- The m gates sum to the linear form: ⟨a, x⟩ = ∑ᵥ v·[⟨a, x⟩ = v]. -/
theorem unit_sum [NeZero m] (a : Fin n → ZMod m) (x : Cube n) :
    (∑ i, (unit a i).eval x) = dot a x := by
  simp only [unit, CC2.Composite.Gate.eval, add_zero, Set.mem_singleton_iff]
  exact (Equiv.sum_comp (ZMod.finEquiv m).toEquiv (fun v => if dot a x = v then v else 0)).trans
    (by simp)

theorem wired_sum [NeZero m] (C : Fin s → CC2.Composite.Gate m n) (a : Fin n → ZMod m)
    (x : Cube n) :
    (∑ i, (Fin.append C (unit a) i).eval x) = (∑ i, (C i).eval x) + dot a x := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, unit_sum]

theorem wired_computes [NeZero m] {C : Fin s → CC2.Composite.Gate m n} {a : Fin n → ZMod m}
    {f : Cube n → Prop} (h : ComputesWired C a f) :
    ∃ (bias : ZMod m) (accept : Set (ZMod m)), ∀ x,
      (∑ i, (Fin.append C (unit a) i).eval x) + bias ∈ accept ↔ f x := by
  obtain ⟨b, A, h⟩ := h
  exact ⟨b, A, fun x => by rw [wired_sum]; exact h x⟩

theorem wired_and [NeZero m] {C : Fin s → CC2.Composite.Gate m n} {a : Fin n → ZMod m}
    (h : ComputesWired C a fun x => ∀ i, x i = true) :
    CC2.Composite.ComputesAND (Fin.append C (unit a)) :=
  wired_computes h
end Composite
end CC2.DirectWires
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.DirectWires
variable {m M μ n s : ℕ}
namespace Rows

/-- The sum of the rows and of the weighted inputs lies in the accepting set exactly when f holds. -/
def ComputesWired (C : Fin s → Moduli.Row M μ n) (a : Fin n → ZMod M) (f : Cube n → Prop) :=
  ∃ accept : Set (ZMod M), ∀ x, (∑ i, (C i).eval x) + dot a x ∈ accept ↔ f x

def unit (a : Fin n → ZMod M) (j : Fin n) : Moduli.Row M μ n :=
  ⟨Pi.single j 1, fun z => if z = 1 then a j else 0⟩

theorem unit_eval (hμ : 1 < μ) (a : Fin n → ZMod M) (j : Fin n) (x : Cube n) :
    (unit (μ := μ) a j).eval x = if x j then a j else 0 := by
  haveI : Fact (1 < μ) := ⟨hμ⟩
  have h01 : (0 : ZMod μ) ≠ 1 := zero_ne_one
  cases h : x j <;> simp [unit, Moduli.Row.eval, dot_single', h, h01]

theorem wired_sum (hμ : 1 < μ) (C : Fin s → Moduli.Row M μ n) (a : Fin n → ZMod M) (x : Cube n) :
    (∑ i, (Fin.append C (unit a) i).eval x) = (∑ i, (C i).eval x) + dot a x := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, unit_eval hμ]
  rfl

theorem wired_computes (hμ : 1 < μ) {C : Fin s → Moduli.Row M μ n} {a : Fin n → ZMod M}
    {f : Cube n → Prop} (h : ComputesWired C a f) :
    ∃ accept : Set (ZMod M), ∀ x, (∑ i, (Fin.append C (unit a) i).eval x) ∈ accept ↔ f x := by
  obtain ⟨A, h⟩ := h
  exact ⟨A, fun x => by rw [wired_sum hμ]; exact h x⟩

theorem wired_and (hμ : 1 < μ) {C : Fin s → Moduli.Row M μ n} {a : Fin n → ZMod M}
    (h : ComputesWired C a fun x => ∀ i, x i = true) :
    Moduli.Computes (Fin.append C (unit a)) :=
  wired_computes hμ h
end Rows
end CC2.DirectWires
end
