import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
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
import CC2.Direct.OctetCert
import CC2.Direct.OctetCover
import CC2.Goal
namespace CC2.Direct.OctetUniform
open OctetBound OctetCover OctetCert

/-- From E ≤ (a/b)·M·ℓ to (b·E)² ≤ a²·n·⌊log₂ n⌋. -/
theorem square (a b n : ℕ) (hb : 0 < b) (hn : 10 ≤ Nat.log 2 n) (h : Bound ((a:ℚ)/b) n) :
    ∃ s E : ℕ, (∃ D : Fin s → MOD6 n, ComputesAND D) ∧ s ≤ 2^E ∧
      b^2 * E^2 ≤ a^2 * (n * Nat.log 2 n) := by
  obtain ⟨s,E,hD,hs,hE⟩ := h
  refine ⟨s,E,hD,hs,?_⟩
  obtain ⟨F1,-⟩ := scale n hn
  generalize Nat.log 2 n = ℓ at *
  generalize Nat.sqrt (n / ℓ) = M at *
  have bq : (0:ℚ) < b := by exact_mod_cast hb
  have h : b*E ≤ a*(M*ℓ) := by
    have h1 : ((b*E : ℕ) : ℚ) ≤ ((a*(M*ℓ) : ℕ) : ℚ) := by
      push_cast
      calc
        (b:ℚ)*E ≤ b*((a:ℚ)/b*M*ℓ) := mul_le_mul_of_nonneg_left hE bq.le
        _ = a*(M*ℓ) := by
          field_simp
          ring
    exact_mod_cast h1
  calc
    b^2*E^2 = (b*E)^2 := by ring
    _ ≤ (a*(M*ℓ))^2 := Nat.pow_le_pow_left h 2
    _ = a^2*((M*M*ℓ)*ℓ) := by ring
    _ ≤ a^2*(n*ℓ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ F1)

/-- From the integer form to log₂ s ≤ (a/b)·√(n·log₂ n). -/
theorem real (a b n s E : ℕ) (hb : 0 < b) (n0 : n ≠ 0) (hs : s ≤ 2^E)
    (hE : b^2 * E^2 ≤ a^2 * (n * Nat.log 2 n)) :
    (s : ℝ) ≤ 2^((a/b : ℝ) * Real.sqrt (n * Real.logb 2 n)) := by
  have npos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero n0
  have bpos : (0:ℝ) < b := by exact_mod_cast hb
  have hlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) npos,Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 n0
  have sq : ((b:ℝ)*E)^2 ≤ (a:ℝ)^2 * (n * Real.logb 2 n) := by
    have h : (b:ℝ)^2*(E:ℝ)^2 ≤ (a:ℝ)^2*((n:ℝ)*((Nat.log 2 n : ℕ) : ℝ)) := by
      exact_mod_cast hE
    have h2 : (a:ℝ)^2*(n*Nat.log 2 n) ≤ (a:ℝ)^2*(n*Real.logb 2 n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog npos.le) (by positivity)
    calc
      ((b:ℝ)*E)^2 = (b:ℝ)^2*(E:ℝ)^2 := by ring
      _ ≤ _ := h.trans h2
  have root := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)] at root
  have expo : (E:ℝ) ≤ (a/b : ℝ) * Real.sqrt (n * Real.logb 2 n) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ bpos]
    linarith
  calc
    (s:ℝ) ≤ ((2^E : ℕ) : ℝ) := Nat.cast_le.mpr hs
    _ = (2:ℝ)^(E:ℝ) := by
      rw [Real.rpow_natCast]
      push_cast
      rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) expo

/-- **Uniform octet bound, integer form.** Here E² ≤ (137/125)²·n·⌊log₂ n⌋. -/
theorem uniform (n : ℕ) (hn : 10000000 ≤ Nat.log 2 n) :
    ∃ s E : ℕ, (∃ D : Fin s → MOD6 n, ComputesAND D) ∧ s ≤ 2^E ∧
      125^2 * E^2 ≤ 137^2 * (n * Nat.log 2 n) := by
  apply square 137 125 n (by norm_num) (le_trans (by norm_num) hn)
  have h := covered (1/100000) (137/125) 10000000 16 tree (by norm_num) (by norm_num)
    (by norm_num) tree_ok n hn
  exact_mod_cast h

/-- **Uniform octet bound.** log₂ s ≤ (137/125)·√(n·log₂ n) at every
length n ≥ 2^(10⁷). -/
theorem uniform_real (n : ℕ) (hn : 10000000 ≤ Nat.log 2 n) :
    ∃ s : ℕ, (∃ D : Fin s → MOD6 n, ComputesAND D) ∧
      (s : ℝ) ≤ 2^((137/125 : ℝ) * Real.sqrt (n * Real.logb 2 n)) := by
  obtain ⟨s,E,hD,hs,hE⟩ := uniform n hn
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  exact ⟨s,hD,by exact_mod_cast real 137 125 n s E (by norm_num) n0 hs hE⟩

/-- **Aligned lengths.** If 3ᵗ lies in [0.860·M, 0.864·M] and 2ʳ in
[0.998·M, 1.002·M] for the scale M = ⌊√(n/⌊log₂ n⌋)⌋, the exponent is at
most 0.937·√(n·log₂ n). -/
theorem aligned (n t r : ℕ) (hn : 10000000 ≤ Nat.log 2 n)
    (h1 : 860 * Nat.sqrt (n / Nat.log 2 n) ≤ 1000 * 3^t)
    (h2 : 1000 * 3^t ≤ 864 * Nat.sqrt (n / Nat.log 2 n))
    (h3 : 998 * Nat.sqrt (n / Nat.log 2 n) ≤ 1000 * 2^r)
    (h4 : 1000 * 2^r ≤ 1002 * Nat.sqrt (n / Nat.log 2 n)) :
    ∃ s E : ℕ, (∃ D : Fin s → MOD6 n, ComputesAND D) ∧ s ≤ 2^E ∧
      1000^2 * E^2 ≤ 937^2 * (n * Nat.log 2 n) := by
  apply square 937 1000 n (by norm_num) (le_trans (by norm_num) hn)
  have c1 : ((860 * Nat.sqrt (n / Nat.log 2 n) : ℕ) : ℚ) ≤ ((1000 * 3^t : ℕ) : ℚ) :=
    Nat.cast_le.mpr h1
  have c2 : ((1000 * 3^t : ℕ) : ℚ) ≤ ((864 * Nat.sqrt (n / Nat.log 2 n) : ℕ) : ℚ) :=
    Nat.cast_le.mpr h2
  have c3 : ((998 * Nat.sqrt (n / Nat.log 2 n) : ℕ) : ℚ) ≤ ((1000 * 2^r : ℕ) : ℚ) :=
    Nat.cast_le.mpr h3
  have c4 : ((1000 * 2^r : ℕ) : ℚ) ≤ ((1002 * Nat.sqrt (n / Nat.log 2 n) : ℕ) : ℚ) :=
    Nat.cast_le.mpr h4
  push_cast at c1 c2 c3 c4
  have h := leaf_bound (1/100000) (937/1000) 10000000 16
    ⟨860/1000,864/1000,998/1000,1002/1000,998/1000,0⟩ (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) n t r hn (by show _ ≤ _; linarith) (by show _ ≤ _; linarith)
    (by show _ ≤ _; linarith) (by show _ ≤ _; linarith)
  exact_mod_cast h
end CC2.Direct.OctetUniform
