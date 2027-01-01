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
import CC2.Goal
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.DirectWires
variable {n s : ℕ}

/-- The output gate tests the biased sum of the bottom gates and of the weighted inputs. -/
def ComputesWired (C : Fin s → MOD6 n) (a : Fin n → ZMod 6) (f : Cube n → Prop) :=
  ∃ (bias : ZMod 6) (accept : Set (ZMod 6)), ∀ x,
    (∑ i, (C i).eval x) + dot a x + bias ∈ accept ↔ f x

/-- The AND function with direct input wires to the output gate. -/
def ComputesANDWired (C : Fin s → MOD6 n) (a : Fin n → ZMod 6) :=
  ComputesWired C a fun x => ∀ i, x i = true

/-- The gate that outputs v exactly when ⟨a, x⟩ = v. -/
def unit (a : Fin n → ZMod 6) (i : Fin 6) : MOD6 n :=
  ⟨a, 0, {ZMod.finEquiv 6 i}, ZMod.finEquiv 6 i⟩

/-- The six gates sum to the linear form: ⟨a, x⟩ = ∑ᵥ v·[⟨a, x⟩ = v]. -/
theorem unit_sum (a : Fin n → ZMod 6) (x : Cube n) :
    (∑ i, (unit a i).eval x) = dot a x := by
  simp only [unit, MOD6.eval, add_zero, Set.mem_singleton_iff]
  exact (Equiv.sum_comp (ZMod.finEquiv 6).toEquiv (fun v => if dot a x = v then v else 0)).trans
    (by simp)

theorem wired_sum (C : Fin s → MOD6 n) (a : Fin n → ZMod 6) (x : Cube n) :
    (∑ i, (Fin.append C (unit a) i).eval x) = (∑ i, (C i).eval x) + dot a x := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, unit_sum]

/-- Six extra gates replace the direct wires. -/
theorem wired_computes {C : Fin s → MOD6 n} {a : Fin n → ZMod 6} {f : Cube n → Prop}
    (h : ComputesWired C a f) :
    ∃ (bias : ZMod 6) (accept : Set (ZMod 6)), ∀ x,
      (∑ i, (Fin.append C (unit a) i).eval x) + bias ∈ accept ↔ f x := by
  obtain ⟨b, A, h⟩ := h
  exact ⟨b, A, fun x => by rw [wired_sum]; exact h x⟩

theorem wired_and {C : Fin s → MOD6 n} {a : Fin n → ZMod 6} (h : ComputesANDWired C a) :
    ComputesAND (Fin.append C (unit a)) :=
  wired_computes h

/-- Conversely, circuits without direct wires are the case a = 0. -/
theorem and_wired {C : Fin s → MOD6 n} (h : ComputesAND C) : ComputesANDWired C 0 := by
  obtain ⟨b, A, h⟩ := h
  exact ⟨b, A, fun x => by simpa [dot] using h x⟩
end CC2.DirectWires
end
