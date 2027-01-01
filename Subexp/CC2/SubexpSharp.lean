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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Circuit
import CC2.Degree
import CC2.Goal
import CC2.Model
import CC2.Subexp
open Finset
open scoped Classical Nat
noncomputable section
namespace CC2.SubexpSharp
open Subexp
variable {n : ℕ}

/-- Split a residue into its parts of weight 3, 4 and 2. -/
def piece : Fin 3 → ZMod 6 → ZMod 6
  | 0 => fun v => if to2 v = 1 then 3 else 0
  | 1 => fun v => if to3 v = 1 then 4 else 0
  | 2 => fun v => if to3 v = 2 then 2 else 0

def wt : Fin 3 → ZMod 6
  | 0 => 3
  | 1 => 4
  | 2 => 2

theorem pieces (v : ZMod 6) : ∑ c, piece c v = v := by
  revert v; decide

theorem piece_eq (c : Fin 3) (v : ZMod 6) :
    (if piece c v = wt c then wt c else 0) = piece c v := by
  revert c v; decide

/-- The `MOD6` gate for one part of a table gate. -/
def part (g : Gate n) (c : Fin 3) : MOD6 n :=
  ⟨wire6 g, -(∑ i, wire6 g i), {z | piece c (g.table (to2 (-z)) (to3 (-z))) = wt c}, wt c⟩

theorem part_eval (g : Gate n) (c : Fin 3) (x : Cube n) :
    (part g c).eval x = piece c (g.eval (flipInput x)) := by
  have ha : to2 ∘ wire6 g = g.a := funext fun _ => (unpack _ _).1
  have hb : to3 ∘ wire6 g = g.b := funext fun _ => (unpack _ _).2
  have e : dot (wire6 g) x + -(∑ i, wire6 g i) = -dot (wire6 g) (flipInput x) := by
    rw [flip_dot]; ring
  have e2 : to2 (dot (wire6 g) (flipInput x)) = dot g.a (flipInput x) := by
    rw [← dot_map, ha]
  have e3 : to3 (dot (wire6 g) (flipInput x)) = dot g.b (flipInput x) := by
    rw [← dot_map, hb]
  simp only [part, MOD6.eval, e, Set.mem_setOf_eq, neg_neg, e2, e3]
  exact piece_eq c _

theorem parts_eval (g : Gate n) (x : Cube n) :
    ∑ c, (part g c).eval x = g.eval (flipInput x) := by
  simp only [part_eval, pieces]

/-- Any table circuit solving AND gives a `MOD6` circuit with three times as many gates. -/
theorem encode3 {s : ℕ} (C : Fin s → Gate n) (h : Solves C) :
    ∃ D : Fin (s*3) → MOD6 n, ComputesAND D := by
  let e : (Fin s × Fin 3) ≃ Fin (s*3) := Fintype.equivFinOfCardEq (by simp)
  let f (z : Fin s × Fin 3) := part (C z.1) z.2
  obtain ⟨S,hS⟩ := (model C).mpr h
  refine ⟨f ∘ e.symm,-(∑ i, (C i).eval (origin n)),S,fun x => ?_⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,f,parts_eval]
  rw [← sub_eq_add_neg]
  change score C (flipInput x) ∈ S ↔ _
  rw [hS]
  simp [flipInput,funext_iff]

/-- For every positive n there are `2ʳ, 3ᵗ ≤ √(6n)` with `n < 2ʳ3ᵗ`. -/
theorem moduli (hn : 0 < n) : ∃ r t, 4 ^ r ≤ 6 * n ∧ 9 ^ t ≤ 6 * n ∧ n < 2 ^ r * 3 ^ t := by
  set r := Nat.log 4 (6 * n)
  have h6 : 6 * n ≠ 0 := by omega
  have hr : 4 ^ r ≤ 6 * n := Nat.pow_log_le_self 4 h6
  have hr' : 6 * n < 4 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have ex : ∃ t, n < 2 ^ r * 3 ^ t := ⟨n, by
    have h1 : n < 3 ^ n := Nat.lt_pow_self (by norm_num)
    have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    nlinarith⟩
  refine ⟨r, Nat.find ex, hr, ?_, Nat.find_spec ex⟩
  rcases hk : Nat.find ex with _ | k
  · simp; omega
  · have hmin : ¬ n < 2 ^ r * 3 ^ k := Nat.find_min ex (by omega)
    push_neg at hmin
    have hsq : 4 ^ r * 9 ^ k ≤ n * n := by
      have := Nat.mul_le_mul hmin hmin
      calc 4 ^ r * 9 ^ k = (2 ^ r * 3 ^ k) * (2 ^ r * 3 ^ k) := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, show (9 : ℕ) = 3 * 3 by rfl, mul_pow, mul_pow]; ring
        _ ≤ n * n := this
    have key : 9 ^ (k + 1) * (6 * n) < 9 ^ (k + 1) * 4 ^ (r + 1) :=
      Nat.mul_lt_mul_of_pos_left hr' (by positivity)
    have e : 9 ^ (k + 1) * 4 ^ (r + 1) = 36 * (4 ^ r * 9 ^ k) := by ring
    rw [e] at key
    have : 9 ^ (k + 1) * (6 * n) < 6 * n * (6 * n) := by nlinarith
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right this)

theorem factorial_le_mul_pow {j M : ℕ} (h : j ≤ M) : M ! ≤ j ! * M ^ (M - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show j + (d + 1) = (j + d) + 1 by ring, Nat.factorial_succ,
      show j + d + 1 - j = d + 1 by omega, pow_succ]
    have ih := ih (by omega)
    rw [show j + d - j = d by omega] at ih
    calc (j + d + 1) * (j + d)! ≤ (j + d + 1) * (j ! * (j + d) ^ d) := Nat.mul_le_mul_left _ ih
      _ ≤ (j + d + 1) * (j ! * (j + d + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
      _ = j ! * ((j + d + 1) ^ d * (j + d + 1)) := by ring

/-- One term of the cost, scaled by `M!`. -/
theorem term_le {j M c : ℕ} (hj : j ≤ M) (hM : M ≤ c * n) :
    n.choose j * c ^ j * M ! ≤ (c * n) ^ M := by
  have h1 : n.choose j * j ! ≤ n ^ j := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n j
  calc n.choose j * c ^ j * M ! ≤ n.choose j * c ^ j * (j ! * M ^ (M - j)) :=
        Nat.mul_le_mul_left _ (factorial_le_mul_pow hj)
    _ = (n.choose j * j !) * c ^ j * M ^ (M - j) := by ring
    _ ≤ n ^ j * c ^ j * (c * n) ^ (M - j) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (Nat.pow_le_pow_left hM _)
    _ = (c * n) ^ M := by rw [← mul_pow, mul_comm n c, ← pow_add, Nat.add_sub_cancel' hj]

/-- `Mᴹ ≤ 3ᴹ · M!`, from `Mᴹ/M! ≤ eᴹ`. -/
theorem pow_self_le (M : ℕ) : M ^ M ≤ 3 ^ M * M ! := by
  have h := Real.pow_div_factorial_le_exp (x := (M : ℝ)) (by positivity) M
  have hf : (0 : ℝ) < M ! := by exact_mod_cast Nat.factorial_pos M
  rw [div_le_iff₀ hf] at h
  have he : Real.exp (M : ℝ) ≤ 3 ^ M := by
    rw [show (M : ℝ) = M * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (le_trans Real.exp_one_lt_d9.le (by norm_num)) M
  have : (M : ℝ) ^ M ≤ 3 ^ M * M ! := le_trans h (mul_le_mul_of_nonneg_right he hf.le)
  exact_mod_cast this
end CC2.SubexpSharp
end
