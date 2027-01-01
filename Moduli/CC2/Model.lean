import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace CC2

abbrev Bit := ZMod 2
abbrev Trit := ZMod 3
abbrev Cube (n : ℕ) := Fin n → Bool

def dot {n : ℕ} {K : Type} [CommRing K] (a : Fin n → K) (x : Cube n) : K :=
  ∑ j, if x j then a j else 0

def binary (t : ZMod 6) : Bit := t.val
def ternary (t : ZMod 6) : Trit := t.val

def Isolates {X A B : Type} [Zero A] [Zero B] (o : X) (P : X → A) (Q : X → B) :=
  ∀ x, P x = 0 ∧ Q x = 0 ↔ x = o
end CC2
