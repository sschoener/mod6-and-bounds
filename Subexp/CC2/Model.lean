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

structure Gate (n : ℕ) where
  a : Fin n → Bit
  b : Fin n → Trit
  table : Bit → Trit → ZMod 6

def Gate.eval {n : ℕ} (g : Gate n) (x : Cube n) : ZMod 6 :=
  g.table (dot g.a x) (dot g.b x)

def score {n s : ℕ} (C : Fin s → Gate n) (x : Cube n) : ZMod 6 :=
  (∑ i, (C i).eval x) - (∑ i, (C i).eval (fun _ => false))

def binary (t : ZMod 6) : Bit := t.val
def ternary (t : ZMod 6) : Trit := t.val

theorem crt_zero (t : ZMod 6) : binary t = 0 ∧ ternary t = 0 ↔ t = 0 := by
  revert t
  decide

theorem crt_table (p : Bit) (q : Trit) :
    ∃ t : ZMod 6, binary t = p ∧ ternary t = q := by
  revert p q
  decide

def Isolates {X A B : Type} [Zero A] [Zero B] (o : X) (P : X → A) (Q : X → B) :=
  ∀ x, P x = 0 ∧ Q x = 0 ↔ x = o

theorem model {n s : ℕ} (C : Fin s → Gate n) :
    (∃ accept : Set (ZMod 6), ∀ x, score C x ∈ accept ↔ x = (fun _ => false)) ↔
    Isolates (fun _ => false) (binary ∘ score C) (ternary ∘ score C) := by
  have h : score C (fun _ => false) = 0 := by simp [score]
  constructor
  · rintro ⟨S, hS⟩ x
    simp only [Function.comp_apply, crt_zero]
    constructor
    · intro hx
      apply (hS x).mp
      rw [hx, ← h]
      exact (hS _).mpr rfl
    · rintro rfl
      exact h
  · intro hI
    refine ⟨{0}, fun x => ?_⟩
    simpa only [Set.mem_singleton_iff, Function.comp_apply, crt_zero] using hI x
end CC2
