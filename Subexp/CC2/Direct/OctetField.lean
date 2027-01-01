import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.MinimalAxioms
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Model
import CC2.Subexp
open Finset
namespace CC2.Direct.Octet

/-- The field with four elements, written u + vω with ω² = ω + 1. -/
structure F4 where
  re : Bit
  im : Bit
deriving DecidableEq, Fintype
namespace F4

instance : Zero F4 := ⟨⟨0,0⟩⟩
instance : One F4 := ⟨⟨1,0⟩⟩
instance : Add F4 := ⟨fun a b => ⟨a.re+b.re,a.im+b.im⟩⟩
instance : Neg F4 := ⟨fun a => a⟩
instance : Mul F4 := ⟨fun a b => ⟨a.re*b.re+a.im*b.im,a.re*b.im+a.im*b.re+a.im*b.im⟩⟩

instance : CommRing F4 := CommRing.ofMinimalAxioms (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide)

/-- The 𝔽₂-linear coordinate with value one at 1 and zero at ω. -/
def reHom : F4 →+ Bit where
  toFun := re
  map_zero' := rfl
  map_add' _ _ := rfl
end F4
end CC2.Direct.Octet

open Finset
namespace CC2.Direct.Octet

/-- The character q ↦ ω^q. -/
def chi (q : Trit) : F4 := if q = 0 then ⟨1,0⟩ else if q = 1 then ⟨0,1⟩ else ⟨1,1⟩

theorem chi_zero : chi 0 = 1 := by decide
theorem chi_add : ∀ a b : Trit, chi (a+b) = chi a * chi b := by decide

/-- Two weights for the halves and one of seven signed rows. -/
abbrev Y := Trit × Trit × Fin 7

def lrow : Fin 7 → Fin 8 → Trit :=
  ![![0,0,0,0,0,0,0,0],![1,1,2,2,1,1,2,2],![1,2,1,2,1,2,1,2],![1,2,2,1,1,2,2,1],
    ![2,2,1,1,2,2,1,1],![2,1,2,1,2,1,2,1],![2,1,1,2,2,1,1,2]]

def row (k : Y) (q : Fin 8) : Trit := (if q.val < 4 then k.1 else k.2.1) + lrow k.2.2 q

theorem row_zero : ∀ q, row 0 q = 0 := by decide

set_option maxRecDepth 100000 in
theorem octet8 : ∀ y0 y1 y2 y3 y4 y5 y6 y7 : Bool,
    ∑ k : Y, chi (dot (row k) ![y0,y1,y2,y3,y4,y5,y6,y7]) =
      if (y0 || y1 || y2 || y3 || y4 || y5 || y6 || y7) then 0 else 1 := by decide +kernel

theorem card_Y : Fintype.card Y = 63 := by decide
end CC2.Direct.Octet
