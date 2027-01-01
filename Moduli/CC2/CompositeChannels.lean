import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.CompositeModel
import CC2.Degree
import CC2.Goal
import CC2.Model
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
variable {m q n s : ℕ} {K : Type} [CommRing K]

/-- The binary channel: a sum of tables of one binary and one q-ary linear form per row. -/
def pSum (a : Fin s → Fin n → Bit) (b : Fin s → Fin n → K) (v : Fin s → Bit → K → Bit)
    (x : Cube n) : Bit :=
  ∑ i, v i (dot (a i) x) (dot (b i) x)

/-- The q-ary channel. -/
def qSum (a : Fin s → Fin n → Bit) (b : Fin s → Fin n → K) (v : Fin s → Bit → K → K)
    (x : Cube n) : K :=
  ∑ i, v i (dot (a i) x) (dot (b i) x)

theorem flip_dot' (a : Fin n → ZMod m) (x : Cube n) :
    dot a (flipInput x) = (∑ i, a i) - dot a x := by
  unfold dot
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases h : x i <;> simp [flipInput,h]
section CRT
variable (hq : Nat.Coprime 2 q)

/-- The Chinese remainder isomorphism ℤ/2q ≅ ℤ/2 × ℤ/q. -/
def crt : ZMod (2*q) ≃+* ZMod 2 × ZMod q := ZMod.chineseRemainder hq

def half : ZMod (2*q) →+* ZMod 2 := (RingHom.fst _ _).comp (crt hq).toRingHom
def part : ZMod (2*q) →+* ZMod q := (RingHom.snd _ _).comp (crt hq).toRingHom

theorem crt_zero (r : ZMod (2*q)) : half hq r = 0 ∧ part hq r = 0 ↔ r = 0 := by
  constructor
  · rintro ⟨h1,h2⟩
    apply (crt hq).injective
    rw [map_zero]
    exact Prod.ext h1 h2
  · rintro rfl; simp

theorem crt_pack (r : ZMod (2*q)) : (crt hq).symm (half hq r, part hq r) = r := by
  change (crt hq).symm ((crt hq r).1, (crt hq r).2) = r
  simp

theorem dot_hom {L : Type} [CommRing L] (π : ZMod m →+* L) (a : Fin n → ZMod m) (x : Cube n) :
    dot (π ∘ a) x = π (dot a x) := by simp [dot,map_sum,apply_ite π]

/-- The table of a gate on negated inputs, as a function of its two residues. -/
def table (g : Gate (2*q) n) (c : Bit) (z : ZMod q) : ZMod (2*q) :=
  if (∑ i, g.wire i) - (crt hq).symm (c,z) + g.bias ∈ g.accept then g.weight else 0

theorem table_eval (g : Gate (2*q) n) (x : Cube n) :
    g.eval (flipInput x) = table hq g (dot (half hq ∘ g.wire) x) (dot (part hq ∘ g.wire) x) := by
  simp only [Gate.eval,table,flip_dot',dot_hom,crt_pack]

include hq in
/-- **Channels.** A MOD(2q) circuit for AND with q odd gives binary forms aᵢ, q-ary forms bᵢ and
tables such that the binary sum P and the q-ary sum Q vanish together only at the origin. -/
theorem channels_of_and (C : Fin s → Gate (2*q) n) (h : ComputesAND C) :
    ∃ (A : Fin s → Fin n → Bit) (B : Fin s → Fin n → ZMod q)
      (p : Fin s → Bit → ZMod q → Bit) (v : Fin s → Bit → ZMod q → ZMod q),
      Isolates (origin n) (pSum A B p) (qSum A B v) := by
  obtain ⟨b,S,hS⟩ := h
  let A (i : Fin s) := half hq ∘ (C i).wire
  let B (i : Fin s) := part hq ∘ (C i).wire
  let T (i : Fin s) := table hq (C i)
  let score (x : Cube n) := (∑ i, T i (dot (A i) x) (dot (B i) x)) - ∑ i, T i 0 0
  refine ⟨A,B,fun i c z => half hq (T i c z) - half hq (T i 0 0),
    fun i c z => part hq (T i c z) - part hq (T i 0 0),fun x => ?_⟩
  have hp : pSum A B (fun i c z => half hq (T i c z) - half hq (T i 0 0)) x = half hq (score x) := by
    simp [pSum,score,map_sum,sum_sub_distrib]
  have hv : qSum A B (fun i c z => part hq (T i c z) - part hq (T i 0 0)) x = part hq (score x) := by
    simp [qSum,score,map_sum,sum_sub_distrib]
  rw [hp,hv,crt_zero]
  have hf (y : Cube n) : (∑ i, (C i).eval (flipInput y)) = ∑ i, T i (dot (A i) y) (dot (B i) y) :=
    sum_congr rfl fun i _ => table_eval hq (C i) y
  have h0 : (∑ i, T i 0 0) = ∑ i, (C i).eval (flipInput (origin n)) := by
    rw [hf]; simp [dot,origin]
  constructor
  · intro hx
    have he : (∑ i, (C i).eval (flipInput x)) = ∑ i, (C i).eval (flipInput (origin n)) := by
      rw [hf,← h0]; exact sub_eq_zero.mp hx
    have hm := (hS (flipInput (origin n))).mpr (fun i => by simp [flipInput,origin])
    rw [← he,hS] at hm
    funext i
    simpa [flipInput,origin] using hm i
  · rintro rfl
    simp [score,dot,origin]
end CRT
end CC2.Composite
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
variable {m q n s : ℕ} {K : Type} [CommRing K]

theorem coprime_two {q : ℕ} [Fact q.Prime] (h2 : q ≠ 2) : Nat.Coprime 2 q :=
  (Nat.coprime_primes Nat.prime_two Fact.out).mpr (Ne.symm h2)
end CC2.Composite
end
