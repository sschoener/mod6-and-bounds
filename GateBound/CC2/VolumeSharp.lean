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
import CC2.Cover
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.VolumeSharp
variable {n m t w s a r k l : ℕ}

/-- **Weighted volume.** V(N, D)·bᴺ ≤ (b+1)ᴺ·bᴰ for b ≥ 1. -/
theorem volume_weighted {b : ℕ} (hb : 1 ≤ b) (N D : ℕ) :
    volume Trit N D * b ^ N ≤ (b + 1) ^ N * b ^ D := by
  have key : ∑ v : Fin N → Tritˣ, ∏ i, (if v i = 1 then 1 else b : ℕ) = (b + 1) ^ N := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Tritˣ) => (if x = 1 then 1 else b : ℕ))]
    have : ∑ x : Tritˣ, (if x = 1 then 1 else b : ℕ) = b + 1 := by
      rw [Finset.sum_ite]
      simp only [sum_const, smul_eq_mul, mul_one]
      rw [show (univ.filter (fun x : Tritˣ => x = 1)).card = 1 from by decide,
        show (univ.filter (fun x : Tritˣ => ¬ x = 1)).card = 1 from by decide]
      ring
    rw [prod_const, card_univ, Fintype.card_fin, this]
  have hv : ∀ v : Fin N → Tritˣ, (univ.filter (fun j => v j = 1)).card ≤ D →
      b ^ N ≤ (∏ i, (if v i = 1 then 1 else b : ℕ)) * b ^ D := by
    intro v hv
    have e : ∏ i, (if v i = 1 then 1 else b : ℕ) =
        b ^ (univ.filter (fun i => ¬ v i = 1)).card := by
      rw [Finset.prod_ite, prod_const, prod_const, one_pow, one_mul]
    rw [e, ← pow_add]
    apply Nat.pow_le_pow_right hb
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => v i = 1)
    simp only [card_univ, Fintype.card_fin] at this
    omega
  have hmain : (univ.filter (fun v : Fin N → Tritˣ => (univ.filter (fun j => v j = 1)).card ≤ D)).card *
        b ^ N ≤ (b + 1) ^ N * b ^ D := by
   calc (univ.filter (fun v : Fin N → Tritˣ => (univ.filter (fun j => v j = 1)).card ≤ D)).card *
        b ^ N
      = ∑ v ∈ univ.filter (fun v : Fin N → Tritˣ => (univ.filter (fun j => v j = 1)).card ≤ D),
          b ^ N := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ univ.filter (fun v : Fin N → Tritˣ => (univ.filter (fun j => v j = 1)).card ≤ D),
          (∏ i, (if v i = 1 then 1 else b : ℕ)) * b ^ D :=
        sum_le_sum fun v hv' => hv v (mem_filter.mp hv').2
    _ ≤ ∑ v : Fin N → Tritˣ, (∏ i, (if v i = 1 then 1 else b : ℕ)) * b ^ D :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = (b + 1) ^ N * b ^ D := by rw [← sum_mul, key]
  unfold volume
  convert hmain

/-- **Cover with weight 2ᵗ.** If 2ᴺ ≤ M·V(N, D), M ≤ 2ᴸ and 2ᶜ·(2ᵗ+1)ᵖ ≤ (2·2ᵗ)ᵖ, then
cN ≤ pL + tpD. -/
theorem tradeoff_pow {M D L N : ℕ} (t p c : ℕ) (hm : M ≤ 2 ^ L)
    (hc : Fintype.card Tritˣ ^ N ≤ M * volume Trit N D)
    (hk : 2 ^ c * (2 ^ t + 1) ^ p ≤ (2 * 2 ^ t) ^ p) : c * N ≤ p * L + t * p * D := by
  rw [show Fintype.card Tritˣ = 2 by decide] at hc
  have h1 : (2 * 2 ^ t) ^ N ≤ 2 ^ L * ((2 ^ t + 1) ^ N * (2 ^ t) ^ D) :=
    calc (2 * 2 ^ t) ^ N = 2 ^ N * (2 ^ t) ^ N := mul_pow _ _ _
      _ ≤ M * volume Trit N D * (2 ^ t) ^ N := Nat.mul_le_mul_right _ hc
      _ = M * (volume Trit N D * (2 ^ t) ^ N) := by ring
      _ ≤ 2 ^ L * ((2 ^ t + 1) ^ N * (2 ^ t) ^ D) :=
          Nat.mul_le_mul hm (volume_weighted (Nat.one_le_two_pow) N D)
  have h2 := Nat.pow_le_pow_left h1 p
  have h3 := Nat.pow_le_pow_left hk N
  have h4 : 2 ^ (c * N) * ((2 ^ t + 1) ^ N) ^ p ≤ 2 ^ (p * L + t * p * D) * ((2 ^ t + 1) ^ N) ^ p :=
    calc 2 ^ (c * N) * ((2 ^ t + 1) ^ N) ^ p = (2 ^ c * (2 ^ t + 1) ^ p) ^ N := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm c N, mul_comm N p]
      _ ≤ ((2 * 2 ^ t) ^ p) ^ N := h3
      _ = ((2 * 2 ^ t) ^ N) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm N p]
      _ ≤ (2 ^ L * ((2 ^ t + 1) ^ N * (2 ^ t) ^ D)) ^ p := h2
      _ = 2 ^ (p * L + t * p * D) * ((2 ^ t + 1) ^ N) ^ p := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, ← pow_mul]
          ring_nf
  have h5 := Nat.le_of_mul_le_mul_right h4 (by positivity)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h5

/-- **Sharp volume tradeoff.** If 2ᴺ ≤ M·V(N, D) and M ≤ 2ᴸ, then 9N ≤ 10L + 40D,
4N ≤ 5L + 15D and 2N ≤ 5L + 5D. -/
theorem volume_sharp {M D L N : ℕ} (hm : M ≤ 2 ^ L)
    (hc : Fintype.card Tritˣ ^ N ≤ M * volume Trit N D) :
    9 * N ≤ 10 * L + 40 * D ∧ 4 * N ≤ 5 * L + 15 * D ∧ 2 * N ≤ 5 * L + 5 * D := by
  have h1 := tradeoff_pow 4 10 9 hm hc (by norm_num)
  have h2 := tradeoff_pow 3 5 4 hm hc (by norm_num)
  have h3 := tradeoff_pow 1 5 2 hm hc (by norm_num)
  refine ⟨by linarith, by linarith, by linarith⟩
end CC2.VolumeSharp
end
