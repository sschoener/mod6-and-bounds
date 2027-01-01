import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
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
import CC2.Model
import CC2.Switch
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.GateBound
variable {n m t w s a r k l : ℕ}

def single (i : Fin n) : Cube n := fun j => decide (j = i)

def joinMask (f : Cube k → Cube n) (g : Cube l → Cube m) (x : Cube (k+l)) :=
  Fin.append (f (fun i => x (Fin.castAdd l i))) (g (fun i => x (Fin.natAdd k i)))

structure Face (f : Cube k → Cube n) : Prop where
  tied : Tied f
  detects : ∀ x, f x = origin n → x = origin k

theorem Face.comp {f : Cube k → Cube n} {g : Cube l → Cube k} (hf : Face f) (hg : Face g) :
    Face (f ∘ g) := ⟨hf.tied.comp hg.tied,fun x h => hg.detects x (hf.detects _ h)⟩

theorem Face.join {f : Cube k → Cube n} {g : Cube l → Cube m} (hf : Face f) (hg : Face g) :
    Face (joinMask f g) := by
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rcases hf.tied i with h|⟨j,h⟩
      · exact Or.inl (fun _ => by simp [joinMask,h])
      exact Or.inr ⟨Fin.castAdd l j,fun _ => by simp [joinMask,h]⟩
    | right i =>
      rcases hg.tied i with h|⟨j,h⟩
      · exact Or.inl (fun _ => by simp [joinMask,h])
      exact Or.inr ⟨Fin.natAdd k j,fun _ => by simp [joinMask,h]⟩
  intro x hx
  have ha := hf.detects (fun i => x (Fin.castAdd l i))
    (by funext i; simpa [joinMask,origin] using congrFun hx (Fin.castAdd m i))
  have hb := hg.detects (fun i => x (Fin.natAdd k i))
    (by funext i; simpa [joinMask,origin] using congrFun hx (Fin.natAdd n i))
  funext i; cases i using Fin.addCases with
  | left i => exact congrFun ha i
  | right i => exact congrFun hb i

theorem Face.copies {y : Cube n} (hy : y ≠ origin n) (k : ℕ) :
    Face ((blocks k n).send y) :=
  ⟨blocks_left y,fun x h => ((blocks _ _).active y x h).resolve_left hy⟩
end CC2.GateBound
end
