import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Lucas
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
import CC2.Degree
import CC2.Direct.Gate
import CC2.Family
import CC2.GateBound
import CC2.Goal
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.FoldedVolume
open Direct GateBound GateBound.Growth GateBound.Growth.Intervals Direct.Paired Direct.Reduced
variable {n s a k m w : ℕ}

theorem weighted (N D : ℕ) :
    volume Trit N D * (3^N * 2^D) ≤ 5^N * 3^D := by
  let W (v : Fin N → Tritˣ) := ∏ i, (if v i = 1 then 2 else 3 : ℕ)
  have total : ∑ v, W v = 5^N := by
    unfold W
    rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Tritˣ) => (if x = 1 then 2 else 3 : ℕ))]
    have h : ∑ x : Tritˣ, (if x = 1 then 2 else 3 : ℕ) = 5 := by
      rw [sum_ite]
      simp only [sum_const,smul_eq_mul]
      decide
    simp [h]
  let S := univ.filter fun v : Fin N → Tritˣ => (univ.filter fun i => v i = 1).card ≤ D
  suffices S.card * (3^N * 2^D) ≤ 5^N * 3^D by unfold volume; unfold S at this; convert this
  rw [← total, sum_mul, ← smul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (f := fun v => W v * 3^D) (subset_univ S))
  apply sum_le_sum
  intro v hv
  have h := (mem_filter.mp hv).2
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le h
  have hn := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => v i = 1)
  rw [card_univ,Fintype.card_fin] at hn
  unfold W
  rw [prod_ite,prod_const,prod_const,he,pow_add,pow_add]
  conv_lhs => lhs; rw [← hn,pow_add]
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) e)).trans_eq
  ring

theorem trade {N D L : ℕ} (hc : Fintype.card Tritˣ ^ N ≤ 2^L * volume Trit N D) :
    4*N ≤ 16*L + 9*D := by
  rw [show Fintype.card Tritˣ = 2 by decide] at hc
  have h : 6^N * 2^D ≤ 2^L * (5^N * 3^D) := by
    rw [show (6:ℕ) = 2*3 by decide,mul_pow,mul_assoc]
    exact (Nat.mul_le_mul_right _ hc).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (weighted N D))
  have p := Nat.pow_le_pow_left h 200
  have left := Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^52 * 5^200 ≤ 6^200) N
  have right := Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^200 ≤ 2^317) D
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at left
  rw [← pow_mul,← pow_mul] at right
  simp only [mul_pow,← pow_mul,mul_comm N 200,mul_comm D 200] at p
  have q := (Nat.mul_le_mul_right _ left).trans (p.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ right)))
  rw [mul_right_comm,← pow_add,mul_left_comm,← pow_add,mul_comm (5^_)] at q
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_mul_le_mul_right q (by positivity))
  omega

theorem finish (C : Fin s → MOD6 (m+w)) (hc : ComputesAND C)
    (ha : 1 ≤ a) (hs : s ≤ 2^a*2^k) {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0) :
    16*w ≤ 16*((8*a+17)*2^k+11)+9*(∑ i, charge 4 (Search.rows₂ C i ∘ Fin.castAdd w)
      (Search.rows₃ C i ∘ Fin.castAdd w) f) := by
  obtain ⟨r,b,hh,hcvr⟩ := Halves.foldedCover 4 C hc ha hs hf hz
  nlinarith only [trade hcvr,hh,Nat.div_mul_le_self (b+1) 2,Nat.zero_le b]
end CC2.FoldedVolume
end
