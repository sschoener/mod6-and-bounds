import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CC2.Direct.OctetBound
import CC2.Goal
namespace CC2.Direct.OctetCover
open OctetBound

/-- A quadtree. A leaf names shifts of the two powers, a binary cut
and a ternary slope, the last two in units of 1/10000. -/
inductive Cert
  | leaf (i j ξ μ : ℕ)
  | node (a b c d : Cert)

/-- The rectangle of a leaf after its shifts. -/
def place (i j ξ μ : ℕ) (x₁ x₂ q₁ q₂ : ℚ) : Leaf :=
  ⟨3^i*x₁, 3^i*x₂, 2^j*q₁, 2^j*q₂, ξ/10000, μ/10000⟩

/-- The checker. A node splits both sides at their midpoints. -/
def check (δ C : ℚ) (Λ G : ℕ) : Cert → ℚ → ℚ → ℚ → ℚ → Bool
  | .leaf i j ξ μ, x₁, x₂, q₁, q₂ => decide (Good δ C Λ G (place i j ξ μ x₁ x₂ q₁ q₂))
  | .node a b c d, x₁, x₂, q₁, q₂ =>
    check δ C Λ G a x₁ ((x₁+x₂)/2) q₁ ((q₁+q₂)/2) &&
    check δ C Λ G b ((x₁+x₂)/2) x₂ q₁ ((q₁+q₂)/2) &&
    check δ C Λ G c x₁ ((x₁+x₂)/2) ((q₁+q₂)/2) q₂ &&
    check δ C Λ G d ((x₁+x₂)/2) x₂ ((q₁+q₂)/2) q₂

/-- A circuit for AND at length n with at most 2ᴱ gates and E ≤ C·M·ℓ,
where ℓ = ⌊log₂ n⌋ and M = ⌊√(n/ℓ)⌋. -/
def Bound (C : ℚ) (n : ℕ) : Prop :=
  ∃ s E : ℕ, (∃ D : Fin s → MOD6 n, ComputesAND D) ∧ s ≤ 2^E ∧
    (E : ℚ) ≤ C * Nat.sqrt (n / Nat.log 2 n) * Nat.log 2 n

theorem sound (δ C : ℚ) (Λ G : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΛ : 10 ≤ Λ) (n : ℕ)
    (hn : Λ ≤ Nat.log 2 n) : ∀ (c : Cert) (x₁ x₂ q₁ q₂ : ℚ),
    check δ C Λ G c x₁ x₂ q₁ q₂ = true → ∀ t r : ℕ,
    x₁ * (Nat.sqrt (n / Nat.log 2 n) : ℚ) ≤ 3^t →
    (3:ℚ)^t ≤ x₂ * Nat.sqrt (n / Nat.log 2 n) →
    q₁ * (Nat.sqrt (n / Nat.log 2 n) : ℚ) ≤ 2^r →
    (2:ℚ)^r ≤ q₂ * Nat.sqrt (n / Nat.log 2 n) → Bound C n := by
  intro c
  induction c with
  | leaf i j ξ μ =>
    intro x₁ x₂ q₁ q₂ ok t r h1 h2 h3 h4
    have good : Good δ C Λ G (place i j ξ μ x₁ x₂ q₁ q₂) := of_decide_eq_true ok
    have p3 : (0:ℚ) ≤ 3^i := by positivity
    have p2 : (0:ℚ) ≤ 2^j := by positivity
    refine leaf_bound δ C Λ G _ hδ hδ1 good hΛ n (t+i) (r+j) hn ?_ ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_left h1 p3
      simp only [place]
      rw [pow_add]
      linarith
    · have := mul_le_mul_of_nonneg_left h2 p3
      simp only [place]
      rw [pow_add]
      linarith
    · have := mul_le_mul_of_nonneg_left h3 p2
      simp only [place]
      rw [pow_add]
      linarith
    · have := mul_le_mul_of_nonneg_left h4 p2
      simp only [place]
      rw [pow_add]
      linarith
  | node a b c d iha ihb ihc ihd =>
    intro x₁ x₂ q₁ q₂ ok t r h1 h2 h3 h4
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨oa,ob⟩,oc⟩,od⟩ := ok
    rcases le_total ((3:ℚ)^t) ((x₁+x₂)/2 * Nat.sqrt (n / Nat.log 2 n)) with hx | hx <;>
      rcases le_total ((2:ℚ)^r) ((q₁+q₂)/2 * Nat.sqrt (n / Nat.log 2 n)) with hq | hq
    · exact iha _ _ _ _ oa t r h1 hx h3 hq
    · exact ihc _ _ _ _ oc t r h1 hx hq h4
    · exact ihb _ _ _ _ ob t r hx h2 h3 hq
    · exact ihd _ _ _ _ od t r hx h2 hq h4

/-- **Covering.** Some power of three lies in [3M/10, 9M/10] and some
power of two in [M/2, M], so a checked tree over this rectangle gives
the bound at every length with ⌊log₂ n⌋ ≥ Λ. -/
theorem covered (δ C : ℚ) (Λ G : ℕ) (c : Cert) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΛ : 10 ≤ Λ)
    (ok : check δ C Λ G c (3/10) (9/10) (1/2) 1 = true) (n : ℕ) (hn : Λ ≤ Nat.log 2 n) :
    Bound C n := by
  obtain ⟨-,-,-,-,F5⟩ := scale n (hΛ.trans hn)
  have hM : 10 ≤ Nat.sqrt (n / Nat.log 2 n) := (hΛ.trans hn).trans F5
  have key := sound δ C Λ G hδ hδ1 hΛ n hn c _ _ _ _ ok
    (Nat.log 3 (9 * Nat.sqrt (n / Nat.log 2 n) / 10)) (Nat.log 2 (Nat.sqrt (n / Nat.log 2 n)))
  generalize Nat.sqrt (n / Nat.log 2 n) = M at hM key
  have a1 : 3^Nat.log 3 (9*M/10) ≤ 9*M/10 := Nat.pow_log_le_self 3 (by omega)
  have a2 : 9*M/10 < 3^(Nat.log 3 (9*M/10) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have b1 : 2^Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  have b2 : M < 2^(Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [pow_succ] at a2 b2
  generalize hp : 3^Nat.log 3 (9*M/10) = p at a1 a2
  generalize hq : 2^Nat.log 2 M = q at b1 b2
  have hpq : (3:ℚ)^Nat.log 3 (9*M/10) = p := by exact_mod_cast hp
  have hqq : (2:ℚ)^Nat.log 2 M = q := by exact_mod_cast hq
  rw [hpq,hqq] at key
  have c1 : ((3*M : ℕ) : ℚ) ≤ ((10*p : ℕ) : ℚ) := Nat.cast_le.mpr (by omega)
  have c2 : ((10*p : ℕ) : ℚ) ≤ ((9*M : ℕ) : ℚ) := Nat.cast_le.mpr (by omega)
  have c3 : ((M : ℕ) : ℚ) ≤ ((2*q : ℕ) : ℚ) := Nat.cast_le.mpr (by omega)
  have c4 : ((q : ℕ) : ℚ) ≤ ((M : ℕ) : ℚ) := Nat.cast_le.mpr b1
  push_cast at c1 c2 c3
  exact key (by linarith) (by linarith) (by linarith) (by linarith)
end CC2.Direct.OctetCover
