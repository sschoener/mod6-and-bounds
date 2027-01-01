import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.CompositeZeros
import CC2.Cover
import CC2.Degree
import CC2.Isolation
import CC2.Model
import CC2.Tail
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {w S S₂ d d₂ a a₂ c : ℕ} {K : Type} [Field K] [Fintype Kˣ]

omit [Field K] in
theorem card_units_pos [Monoid K] [Fintype Kˣ] : 0 < Fintype.card Kˣ :=
  Fintype.card_pos_iff.mpr ⟨1⟩

/-- **Common nonvanishing lemma.** -/
theorem nonvanishing {I J : Type} [Fintype I] [Fintype J] (hc : Fintype.card Kˣ = c)
    (F : I → Cube w → K) (hf0 : ∀ i, F i (origin w) ≠ 0) (hf : ∀ i, Expansion S d (F i))
    (G : J → Cube w → K) (hg0 : ∀ j, G j (origin w) ≠ 0) (hg : ∀ j, Expansion S₂ d₂ (G j))
    (hs : S ≤ 2^a) (hs₂ : S₂ ≤ 2^a₂)
    (hw : 2*c*((c*a+d)*Fintype.card I + (c*a₂+d₂)*Fintype.card J) < w) :
    ∃ y, y ≠ origin w ∧ (∀ i, F i y ≠ 0) ∧ ∀ j, G j y ≠ 0 := by
  have cpos : 0 < c := hc ▸ card_units_pos
  have eg : Expansion (S^Fintype.card I) (Fintype.card I*d) (∏ i, F i) := by
    simpa only [card_univ] using Expansion.prod univ F (fun i _ => hf i)
  have eh : Expansion (S₂^Fintype.card J) (Fintype.card J*d₂) (∏ j, G j) := by
    simpa only [card_univ] using Expansion.prod univ G (fun j _ => hg j)
  by_contra! hne
  have eq (y : Cube w) : ((∏ i, F i) * ∏ j, G j) y ≠ 0 ↔ y = origin w := by
    constructor
    · intro hy
      rw [Pi.mul_apply, mul_ne_zero_iff, prod_apply, prod_apply] at hy
      by_contra hn
      obtain ⟨j,hj⟩ := hne y hn (fun i => prod_ne_zero_iff.mp hy.1 i (mem_univ i))
      exact hy.2 (prod_eq_zero (mem_univ j) hj)
    · rintro rfl
      rw [Pi.mul_apply, prod_apply, prod_apply]
      exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => hf0 i))
        (prod_ne_zero_iff.mpr (fun j _ => hg0 j))
  have bound := single_support (eg.mul eh) _ eq
  rw [hc] at bound
  have hM : S^Fintype.card I * S₂^Fintype.card J ≤
      2^(a*Fintype.card I + a₂*Fintype.card J) := by
    rw [pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_left hs₂ _)
  have hMpos : 0 < S^Fintype.card I * S₂^Fintype.card J := by
    by_contra h0
    have h0' : S^Fintype.card I * S₂^Fintype.card J = 0 := by omega
    rw [h0', zero_mul] at bound
    have := pow_pos cpos w
    omega
  have hoef := hoeffding (K := K) (n := w)
    (d := Fintype.card I*d + Fintype.card J*d₂)
    (m := S^Fintype.card I * S₂^Fintype.card J) (by rw [hc]; exact bound)
  rw [hc] at hoef
  have hlog : Real.log ((S^Fintype.card I * S₂^Fintype.card J : ℕ) : ℝ) ≤
      ((a*Fintype.card I + a₂*Fintype.card J : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast hMpos)
      (show ((S^Fintype.card I * S₂^Fintype.card J : ℕ) : ℝ) ≤
        ((2^(a*Fintype.card I + a₂*Fintype.card J) : ℕ) : ℝ) by exact_mod_cast hM)
    have h2 : Real.log ((2^(a*Fintype.card I + a₂*Fintype.card J) : ℕ) : ℝ) =
        ((a*Fintype.card I + a₂*Fintype.card J : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    have h0 : (0:ℝ) ≤ ((a*Fintype.card I + a₂*Fintype.card J : ℕ) : ℝ) := by positivity
    rw [h2] at h1
    nlinarith
  have hcr : (0:ℝ) < (c : ℝ) := by exact_mod_cast cpos
  apply Composite.tradeoff (c := (c : ℝ)) (W := w)
    (A := ((a*Fintype.card I + a₂*Fintype.card J : ℕ) : ℝ))
    (D := ((Fintype.card I*d + Fintype.card J*d₂ : ℕ) : ℝ)) hcr (by positivity) (by positivity)
  · have hw' : ((2*c*((c*a+d)*Fintype.card I + (c*a₂+d₂)*Fintype.card J) : ℕ) : ℝ) < w := by
      exact_mod_cast hw
    push_cast at hw' ⊢
    linarith
  · refine le_trans ?_ hoef
    apply sub_le_sub_left
    apply Real.sqrt_le_sqrt
    have : (0:ℝ) ≤ w := by positivity
    have := mul_le_mul_of_nonneg_left hlog this
    linarith
end CC2.Moduli
end
