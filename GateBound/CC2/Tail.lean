import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Cover
open Finset Real
open scoped Classical
noncomputable section
namespace CC2

theorem tilt {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) :
    log (q-1+exp (-t)) - log q ≤ t^2/8-t/q := by
  let f (x : ℝ) := q-1+exp (-x)
  have hp (x : ℝ) : 0 < f x := add_pos_of_nonneg_of_pos (by linarith) (exp_pos _)
  let g (x : ℝ) := x/4 - 1/q + exp (-x)/f x
  let a (x : ℝ) := x^2/8 - x/q - (log (f x) - log q)
  have de (x : ℝ) : HasDerivAt (fun x => exp (-x)) (-exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  have df (x : ℝ) : HasDerivAt f (-exp (-x)) x := (de x).const_add _
  have dg (x : ℝ) : HasDerivAt g
      (1/4 + ((-exp (-x)) * f x - exp (-x) * (-exp (-x)))/(f x)^2) x := by
    exact (((hasDerivAt_id' x).div_const 4).sub_const _).add ((de x).div (df x) (hp x).ne')
  have da (x : ℝ) : HasDerivAt a (g x) x := by
    convert ((((hasDerivAt_id' x).pow 2).div_const 8).sub
      ((hasDerivAt_id' x).div_const q)).sub (((df x).log (hp x).ne').sub_const (log q)) using 1
    unfold g
    ring
  have mg : Monotone g := by
    apply monotone_of_hasDerivAt_nonneg dg
    intro x
    change 0 ≤ 1/4 + _ / (f x)^2
    have hh := hp x
    field_simp
    apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg (f x - 2*exp (-x))]
  have hg0 : g 0 = 0 := by simp [g,f]
  have ma : MonotoneOn a (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (continuous_iff_continuousAt.mpr (fun x => (da x).continuousAt)).continuousOn
      (fun x _ => (da x).hasDerivWithinAt)
    intro x hx
    rw [← hg0]
    exact mg (interior_subset hx)
  have ha := ma (Set.left_mem_Ici) ht ht
  simpa [a,f,sub_nonneg] using ha

theorem weighted (K : Type) [Field K] [Fintype Kˣ] (n d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (volume K n d : ℝ) * exp (-t*d) ≤ ((Fintype.card Kˣ : ℝ)-1+exp (-t))^n := by
  let w (a : Kˣ) : ℝ := if a = 1 then exp (-t) else 1
  have hw : ∑ a, w a = (Fintype.card Kˣ : ℝ) - 1 + exp (-t) := by
    rw [← sum_erase_add _ _ (mem_univ (1 : Kˣ))]
    have hh : ∑ a ∈ univ.erase (1 : Kˣ), w a = ∑ _a ∈ univ.erase (1 : Kˣ), (1:ℝ) := by
      apply sum_congr rfl
      intro i hi; simp [w,(mem_erase.mp hi).1]
    rw [hh,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨1⟩)]
    simp [w]
  let S := univ.filter (fun v : Fin n → Kˣ => (univ.filter (fun j => v j = 1)).card ≤ d)
  have hh : ∑ v ∈ S, exp (-t*d) ≤ ∑ v : Fin n → Kˣ, ∏ i, w (v i) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun v _ _ =>
      prod_nonneg (fun i _ => by unfold w; split <;> positivity)))
    apply sum_le_sum
    intro v hv
    have h := (mem_filter.mp hv).2
    unfold w
    rw [← prod_filter, prod_const, ← exp_nat_mul,exp_le_exp, mul_comm]
    exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr h) (by linarith)
  rw [← hw, ← show (∏ _ : Fin n, ∑ a, w a) = (∑ a,w a)^n by simp,
    Fintype.prod_sum (κ := fun _ => Kˣ) (fun _ z => w z)]
  rwa [sum_const,nsmul_eq_mul] at hh

theorem hoeffding {K : Type} [Field K] [Fintype Kˣ] {n d m : ℕ}
    (h : Fintype.card Kˣ ^ n ≤ m * volume K n d) :
    (n : ℝ) / Fintype.card Kˣ - √((n : ℝ)*log m/2) ≤ d := by
  let q : ℝ := Fintype.card Kˣ
  have hq : 1 ≤ q := by
    unfold q; exact_mod_cast (show 1 ≤ Fintype.card Kˣ from Fintype.card_pos_iff.mpr ⟨1⟩)
  have hq' : 0 < q := by linarith
  have h' : q^n ≤ (m : ℝ) * volume K n d := by unfold q; exact_mod_cast h
  have hm : 0 < (m : ℝ) := pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos hq' n) h') (by positivity)
  have main (t : ℝ) (ht : 0 ≤ t) :
      t * ((n : ℝ)/q - d) ≤ log m + n * t^2/8 := by
    have hh : q^n * exp (-t*d) ≤ m * (q-1+exp (-t))^n := by
      exact (mul_le_mul_of_nonneg_right h' (exp_pos _).le).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (weighted K n d ht) hm.le)
    have hpos : 0 < q-1+exp (-t) :=
      add_pos_of_nonneg_of_pos (by linarith) (exp_pos _)
    have hv := Real.log_le_log (by positivity) hh
    rw [log_mul (by positivity) (by positivity), log_pow, log_exp,
      log_mul hm.ne' (by positivity),log_pow] at hv
    have hu := mul_le_mul_of_nonneg_left (tilt hq ht) (Nat.cast_nonneg n)
    rw [mul_sub, ← mul_div_assoc]
    simp only [div_eq_mul_inv] at *
    linarith
  change (n : ℝ)/q - _ ≤ _
  rw [sub_le_comm]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n : ℝ) := by positivity
  let z := (n : ℝ)/q - d
  by_cases hz : 0 ≤ z
  · have hu := main (4*z/n) (by positivity)
    change 4*z/n * z ≤ _ at hu
    have hv : z^2 ≤ n*log m/2 := by
      field_simp at hu
      rw [div_le_div_iff₀ hn' (by positivity)] at hu
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^2 by positivity)
      linear_combination hu / 16
    exact (Real.le_sqrt hz ((sq_nonneg z).trans hv)).mpr hv
  · exact (le_of_not_ge hz).trans (Real.sqrt_nonneg _)
end CC2
end
