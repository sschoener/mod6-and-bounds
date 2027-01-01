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
import CC2.Circuit
import CC2.Degree
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2
variable {n s : ℕ}

structure MOD6 (n : ℕ) where
  wire : Fin n → ZMod 6
  bias : ZMod 6
  accept : Set (ZMod 6)
  weight : ZMod 6

def MOD6.eval (g : MOD6 n) (x : Cube n) :=
  if dot g.wire x + g.bias ∈ g.accept then g.weight else 0

def ComputesAND (C : Fin s → MOD6 n) :=
  ∃ (bias : ZMod 6) (accept : Set (ZMod 6)), ∀ x,
    (∑ i, (C i).eval x) + bias ∈ accept ↔ ∀ i, x i = true

def Solves (C : Fin s → Gate n) :=
  Isolates (origin n) (binary ∘ score C) (ternary ∘ score C)

def flipInput (x : Cube n) : Cube n := fun i => !(x i)

theorem flip_dot (a : Fin n → ZMod 6) (x : Cube n) :
    dot a (flipInput x) = (∑ i, a i) - dot a x := by
  unfold dot
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases h : x i <;> simp [flipInput,h]

def pack (p : Bit) (q : Trit) := Classical.choose (crt_table p q)
theorem unpack (p : Bit) (q : Trit) :
    to2 (pack p q) = p ∧ to3 (pack p q) = q := Classical.choose_spec (crt_table p q)

theorem repack (r : ZMod 6) : pack (to2 r) (to3 r) = r := by
  apply sub_eq_zero.mp
  apply (crt_zero _).mp
  change to2 _ = 0 ∧ to3 _ = 0
  simp [(unpack _ _).1,(unpack _ _).2]

theorem dot_map {K : Type} [CommRing K] (π : ZMod 6 →+* K) (a : Fin n → ZMod 6) (x : Cube n) :
    dot (π ∘ a) x = π (dot a x) := by simp [dot,map_sum,apply_ite π]

def translate (g : MOD6 n) : Gate n :=
  ⟨to2 ∘ g.wire, to3 ∘ g.wire, fun p q =>
    if (∑ i, g.wire i) - pack p q + g.bias ∈ g.accept then g.weight else 0⟩

theorem translate_eval (g : MOD6 n) (x : Cube n) :
    (translate g).eval x = g.eval (flipInput x) := by
  simp [Gate.eval,translate,MOD6.eval,flip_dot,dot_map,repack]

theorem translate_and (C : Fin s → MOD6 n) (h : ComputesAND C) :
    Solves (translate ∘ C) := by
  obtain ⟨b,S,hS⟩ := h
  apply (model _).mp
  refine ⟨{z | z + (∑ i, (C i).eval (flipInput (fun _ => false))) + b ∈ S},fun x => ?_⟩
  simp only [Set.mem_setOf_eq,score,Function.comp_apply,translate_eval,sub_add_cancel,hS]
  simp [flipInput,origin,funext_iff]

def wire6 (g : Gate n) (i : Fin n) := pack (g.a i) (g.b i)
end CC2
end
