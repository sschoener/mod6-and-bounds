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
import CC2.CompositeChannels
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.Isolation
import CC2.Model
import CC2.Subexp
import CC2.Switch
import CC2.Tail
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
variable {q n s w r a h : ℕ} [Fact q.Prime]

theorem prime_q : q.Prime := Fact.out

theorem three_le (h2 : q ≠ 2) : 3 ≤ q := by
  have := (prime_q (q := q)).two_le
  omega

theorem two_ne (h2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_zmod_eq_zero_iff_dvd] at h'
  have := (Nat.prime_dvd_prime_iff_eq prime_q Nat.prime_two).mp h'
  exact h2 this

theorem neg_one_ne (h2 : q ≠ 2) : (-1 : ZMod q) ≠ 1 := by
  intro h
  apply two_ne h2
  linear_combination -h

/-- The parity character with values ±1 in 𝔽_q. -/
def sign (h2 : q ≠ 2) : Phase Bit (ZMod q) where
  χ x := if x = 0 then 1 else -1
  zero := by simp
  add := by
    intro x y
    fin_cases x <;> fin_cases y <;> apply Units.ext <;>
      simp [show (1:Bit)+1 = 0 by decide]
  inj := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp at hxy ⊢
    · exact neg_one_ne h2 (by simpa using congrArg Units.val hxy.symm)
    · exact neg_one_ne h2 (by simpa using congrArg Units.val hxy)
  size := by simpa [ZMod.card] using two_ne h2

theorem fermat (z : ZMod q) (hz : z ≠ 0) : z^(q-1) = 1 := ZMod.pow_card_sub_one_eq_one hz

theorem q_pos : q - 1 ≠ 0 := by have := (prime_q (q := q)).two_le; omega

/-- **Expansion of the q-ary channel.** -/
theorem q_expansion (h2 : q ≠ 2) (A : Fin s → Fin n → Bit) (B : Fin s → Fin n → ZMod q)
    (v : Fin s → Bit → ZMod q → ZMod q) :
    Expansion (s*2) (q-1) (qSum A B v) := by
  have e := (sign h2).expansion A (fun i y x => v i y (dot (B i) x))
    (fun i y => table_low (e := q-1) (B i) (v i y) fermat q_pos)
  simpa [Bit, ZMod.card] using e

theorem Tied.qexp (h2 : q ≠ 2) {f : Cube h → Cube n} (hf : Tied f)
    (A : Fin s → Fin n → Bit) (B : Fin s → Fin n → ZMod q) (v : Fin s → Bit → ZMod q → ZMod q) :
    Expansion (s*2) (q-1) (qSum A B v ∘ f) := by
  choose A' ha using fun i => hf.linear (A i)
  choose B' hb using fun i => hf.linear (B i)
  have e : qSum A B v ∘ f = qSum A' B' v := by
    funext x; simp [qSum,ha,hb]
  rw [e]; exact q_expansion h2 A' B' v

theorem card_units : Fintype.card (ZMod q)ˣ = q - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime prime_q]
open Real in

theorem tradeoff {c W A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hW : 2*c^2*A + 2*c*D < W) (h : W/c - √(W*A/2) ≤ D) : False := by
  have hW0 : 0 < W := by nlinarith
  set X := W/c - D with hXdef
  clear_value X
  have hcX : W < 2*c*X := by
    rw [hXdef, mul_sub, show 2*c*(W/c) = 2*W by field_simp; ring]
    nlinarith
  have hX0 : 0 ≤ X := by nlinarith
  have hXs : X ≤ √(W*A/2) := by linarith
  have hsq : X^2 ≤ W*A/2 := by
    have := pow_le_pow_left₀ hX0 hXs 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have h4 : W^2 < (2*c*X)^2 := pow_lt_pow_left₀ hcX hW0.le (by norm_num)
  have e4 : (2*c*X)^2 = 4*c^2*X^2 := by ring
  have h45 : 4*c^2*X^2 ≤ 4*c^2*(W*A/2) := mul_le_mul_of_nonneg_left hsq (by positivity)
  have e5 : 4*c^2*(W*A/2) = (2*c^2*A)*W := by ring
  have e6 : W^2 = W*W := by ring
  have h5 : W*W < (2*c^2*A)*W := by rw [← e6, ← e5]; rw [e4] at h4; linarith
  have h6 : W < 2*c^2*A := lt_of_mul_lt_mul_right h5 hW0.le
  nlinarith

/-- **Common zero lemma over 𝔽_q.** -/
theorem simultaneous (h2 : q ≠ 2) {I : Type} [Fintype I] (F : I → Cube w → ZMod q)
    (hz : ∀ i, F i (origin w) = 0) (he : ∀ i, Expansion (s*2) (q-1) (F i))
    (V : Fin r → Fin w → ZMod q) (hs : 1+(s*2)^(q-1) ≤ 2^a)
    (hw : 2*(q-1)^2*((a+q)*Fintype.card I + r) < w) :
    ∃ y, y ≠ origin w ∧ (∀ i, F i y = 0) ∧ ∀ j, dot (V j) y = 0 := by
  let G := ∏ i, (1 - (F i)^(q-1))
  let H := ∏ j, (1 - (dot (V j))^(q-1))
  have eg : Expansion ((1+(s*2)^(q-1))^Fintype.card I) (Fintype.card I*((q-1)*(q-1))) G := by
    simpa only [card_univ] using Expansion.prod univ (fun i => 1 - (F i)^(q-1))
      (fun i _ => ((he i).pow (q-1)).compl)
  by_contra! hne
  have eq (y : Cube w) : (G * H) y ≠ 0 ↔ y = origin w := by
    refine ⟨fun hy => ?_,by rintro rfl; simp [G,H,prod_apply,hz,dot,origin,q_pos]⟩
    rw [Pi.mul_apply,mul_ne_zero_iff] at hy
    have ff (i) : F i y = 0 := by
      by_contra hn
      apply hy.1
      unfold G; rw [prod_apply]
      exact prod_eq_zero (mem_univ i) (by simp [fermat _ hn])
    by_contra hn
    obtain ⟨j,hj⟩ := hne y hn ff
    apply hy.2
    unfold H; rw [prod_apply]
    exact prod_eq_zero (mem_univ j) (by simp [fermat _ hj])
  have bound := single_support (eg.mul (kernel_degree V (q-1)).expand) _ eq
  rw [card_units, mul_one] at bound
  have hoef := hoeffding (K := ZMod q) (n := w)
    (d := Fintype.card I*((q-1)*(q-1)) + r*(q-1)) (m := (1+(s*2)^(q-1))^Fintype.card I)
    (by rw [card_units]; exact bound)
  rw [card_units] at hoef
  -- the number of terms is at most 2^(a·#I)
  have hm : (1+(s*2)^(q-1))^Fintype.card I ≤ 2^(a*Fintype.card I) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hs _
  have hmpos : 0 < (1+(s*2)^(q-1))^Fintype.card I := by positivity
  have hlog : Real.log ((1+(s*2)^(q-1))^Fintype.card I : ℕ) ≤ (a*Fintype.card I : ℕ) := by
    have h1 := Real.log_le_log (by exact_mod_cast hmpos)
      (show (((1+(s*2)^(q-1))^Fintype.card I : ℕ) : ℝ) ≤ ((2^(a*Fintype.card I) : ℕ) : ℝ) by
        exact_mod_cast hm)
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h1
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    have h0 : (0:ℝ) ≤ ((a*Fintype.card I : ℕ) : ℝ) := by positivity
    rw [Nat.cast_pow, Real.log_pow]
    push_cast at h1 h0 ⊢
    nlinarith
  have hq3 := three_le h2
  have hc : (0:ℝ) < ((q-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  apply tradeoff (c := ((q-1 : ℕ) : ℝ)) (W := w) (A := (a*Fintype.card I : ℕ))
    (D := ((Fintype.card I*((q-1)*(q-1)) + r*(q-1) : ℕ) : ℝ)) hc (by positivity) (by positivity)
  · have hw' : ((2*(q-1)^2*((a+q)*Fintype.card I + r) : ℕ) : ℝ) < w := by exact_mod_cast hw
    have hqc : ((q-1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    push_cast at hw' ⊢
    nlinarith [hc, hqc, (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _),
      (Nat.cast_nonneg a : (0:ℝ) ≤ _), (Nat.cast_nonneg r : (0:ℝ) ≤ _),
      mul_nonneg (mul_nonneg hc.le hc.le) (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _)]
  · refine le_trans ?_ hoef
    apply sub_le_sub_left
    apply Real.sqrt_le_sqrt
    have : (0:ℝ) ≤ w := by positivity
    have := mul_le_mul_of_nonneg_left hlog this
    linarith
end CC2.Composite
end
