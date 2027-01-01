import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.BlockSubexp
import CC2.Goal
import CC2.SymmetricBound
open Finset
namespace CC2.SymmetryGap
open Subexp

theorem nb_mul {b : ℕ} (m : ℕ) (hb : 0 < b) : BlockSubexp.nb (b * m) b = m := by
  unfold BlockSubexp.nb
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm]; omega
  · have : b * m + b - 1 < b * m + b := by omega
    calc b * m + b - 1 < b * m + b := this
      _ = (m + 1) * b := by ring

theorem choose_lower (m : ℕ) : m ^ (m + 1) ≤ (6 * (m * m)).choose (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : (m * (m + 1)) ^ (m + 1) ≤ (m + 1) ^ (m + 1) * (6 * (m * m)).choose (m + 1) := by
    calc (m * (m + 1)) ^ (m + 1) ≤ (6 * (m * m) + 1 - (m + 1)) ^ (m + 1) := by
            apply Nat.pow_le_pow_left
            have : m * (m + 1) + (m + 1) ≤ 6 * (m * m) + 1 := by nlinarith
            omega
      _ ≤ (6 * (m * m)).descFactorial (m + 1) := Nat.pow_sub_le_descFactorial _ _
      _ = Nat.factorial (m + 1) * (6 * (m * m)).choose (m + 1) :=
            Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
  rw [mul_pow, mul_comm (m ^ (m + 1))] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by positivity)

theorem exponent (k c d : ℕ) (hd : 32 * k < d) (hd2 : 2 ≤ d) (hc : 1 ≤ c) :
    k * (4 + d ^ 2 + (3 * d ^ 2 + 2) * (6 * c)) < c * d ^ 3 := by
  have hX : 0 < c * d ^ 2 := by positivity
  have h4 : 4 ≤ c * d ^ 2 := by nlinarith
  have h5 : d ^ 2 ≤ c * d ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h6 : c ≤ c * d ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have e : (3 * d ^ 2 + 2) * (6 * c) = 18 * (c * d ^ 2) + 12 * c := by ring
  have h7 : 4 + d ^ 2 + (3 * d ^ 2 + 2) * (6 * c) ≤ 32 * (c * d ^ 2) := by rw [e]; linarith
  calc k * (4 + d ^ 2 + (3 * d ^ 2 + 2) * (6 * c)) ≤ k * (32 * (c * d ^ 2)) :=
        Nat.mul_le_mul_left _ h7
    _ = (32 * k) * (c * d ^ 2) := by ring
    _ < d * (c * d ^ 2) := Nat.mul_lt_mul_of_pos_right hd hX
    _ = c * d ^ 3 := by ring

/-- **Symmetry gap.** For every k and N there is n ≥ N and an AND circuit on n inputs with s
gates such that every symmetric AND circuit on n inputs has more than `sᵏ` gates. -/
theorem symmetry_gap (k N : ℕ) :
    ∃ n ≥ N, ∃ s, ∃ C : Fin s → MOD6 n, ComputesAND C ∧
      ∀ s' (C' : Fin s' → MOD6 n), SymmetricBound.SymmetricMOD C' → ComputesAND C' →
        s ^ k < s' := by
  obtain ⟨d, hd⟩ : ∃ d, d = 35 * k + N + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 3 ^ (d ^ 2) := ⟨_, rfl⟩
  have hd2 : 2 ≤ d := by omega
  have hc1 : 1 ≤ c := hc ▸ Nat.one_le_pow _ _ (by norm_num)
  have hb : 0 < d ^ 2 := by positivity
  have hn : d ^ 2 * (6 * (c * c)) = 6 * ((d * c) * (d * c)) := by ring
  have hdc : d ≤ d * c := Nat.le_mul_of_pos_right _ hc1
  have hNn : N ≤ d ^ 2 * (6 * (c * c)) := by rw [hn]; nlinarith
  obtain ⟨s, hs, C, hC⟩ := BlockSubexp.and_block (d ^ 2 * (6 * (c * c))) (d ^ 2) hb (by positivity)
  rw [nb_mul _ hb, show 6 * (6 * (c * c)) = (6 * c) * (6 * c) by ring, Nat.sqrt_eq] at hs
  refine ⟨_, hNn, s, C, hC, fun s' C' hsym hC' => ?_⟩
  have hlow := SymmetricBound.standard_lower C' hsym hC' (by rw [hn]; nlinarith)
  rw [hn, Nat.mul_div_cancel_left _ (by norm_num), Nat.sqrt_eq] at hlow
  -- the block circuit has at most 3^(4 + d² + (3d²+2)·6c) gates
  have hu : s ≤ 3 ^ (4 + d ^ 2 + (3 * d ^ 2 + 2) * (6 * c)) := by
    refine le_trans hs ?_
    rw [pow_add, pow_add]
    apply Nat.mul_le_mul
    · calc 6 * (6 * c) = 36 * c := by ring
        _ ≤ 3 ^ 4 * 3 ^ d ^ 2 := Nat.mul_le_mul (by norm_num) hc.le
    · rw [show 3 ^ ((3 * d ^ 2 + 2) * (6 * c)) = (3 ^ (3 * d ^ 2 + 2)) ^ (6 * c) from
        pow_mul _ _ _]
      apply Nat.pow_le_pow_left
      calc 6 * (c * c) * 3 ^ d ^ 2 = 6 * 3 ^ (3 * d ^ 2) := by rw [hc]; ring
        _ ≤ 3 ^ 2 * 3 ^ (3 * d ^ 2) := Nat.mul_le_mul (by norm_num) le_rfl
        _ = 3 ^ (3 * d ^ 2 + 2) := by ring
  -- every symmetric circuit has at least (dc)^(dc+1) ≥ 3^(c·d³) gates
  have hl : 3 ^ (c * d ^ 3) ≤ s' := by
    refine le_trans ?_ (le_trans (choose_lower (d * c)) hlow)
    calc 3 ^ (c * d ^ 3) = (3 ^ (d ^ 2)) ^ (d * c) := by rw [← pow_mul]; congr 1; ring
      _ = c ^ (d * c) := by rw [hc]
      _ ≤ (d * c) ^ (d * c) := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _
      _ ≤ (d * c) ^ (d * c + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  calc s ^ k ≤ (3 ^ (4 + d ^ 2 + (3 * d ^ 2 + 2) * (6 * c))) ^ k := Nat.pow_le_pow_left hu k
    _ = 3 ^ (k * (4 + d ^ 2 + (3 * d ^ 2 + 2) * (6 * c))) := by rw [← pow_mul, mul_comm]
    _ < 3 ^ (c * d ^ 3) := Nat.pow_lt_pow_right (by norm_num) (exponent k c d (by omega) hd2 hc1)
    _ ≤ s' := hl
end CC2.SymmetryGap
