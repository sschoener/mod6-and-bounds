import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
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
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Degree
import CC2.Model
import CC2.Subexp
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {m n p e : ℕ} {K : Type}
section Action
variable [CommRing K]

/-- Shift a function on ℤ/m by one. -/
def shift (m : ℕ) (K : Type) [CommRing K] : Module.End K (ZMod m → K) :=
  LinearMap.funLeft K K (fun z : ZMod m => z + 1)

theorem shift_pow (j : ℕ) (g : ZMod m → K) (z : ZMod m) :
    ((shift m K)^j) g z = g (z + j) := by
  induction j generalizing g z with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [shift, LinearMap.funLeft_apply, add_assoc]

/-- The action of a polynomial through shifts. -/
def act (P : K[X]) (g : ZMod m → K) : ZMod m → K := aeval (shift m K) P g

theorem act_X_pow (j : ℕ) (g : ZMod m → K) (z : ZMod m) : act (X^j : K[X]) g z = g (z + j) := by
  simp [act, shift_pow]

theorem act_mul (P Q : K[X]) (g : ZMod m → K) : act (P*Q) g = act P (act Q g) := by
  simp [act, map_mul, Module.End.mul_apply]

theorem act_sub (P Q : K[X]) (g : ZMod m → K) : act (P-Q) g = act P g - act Q g := by
  simp [act, map_sub]

theorem act_one (g : ZMod m → K) : act (1 : K[X]) g = g := by simp [act]

theorem act_zero (P : K[X]) : act P (0 : ZMod m → K) = 0 := by simp [act]

theorem act_sum {ι : Type} (s : Finset ι) (P : ι → K[X]) (g : ZMod m → K) (z : ZMod m) :
    act (∑ i ∈ s, P i) g z = ∑ i ∈ s, act (P i) g z := by
  simp [act, map_sum, LinearMap.sum_apply, Finset.sum_apply]

/-- X^m − 1 acts as zero on functions on ℤ/m. -/
theorem act_period (g : ZMod m → K) : act (X^m - 1 : K[X]) g = 0 := by
  funext z
  rw [act_sub, Pi.sub_apply, act_X_pow, act_one]
  simp

theorem act_of_dvd {P : K[X]} (h : (X^m - 1 : K[X]) ∣ P) (g : ZMod m → K) : act P g = 0 := by
  obtain ⟨Q, rfl⟩ := h
  rw [mul_comm, act_mul, act_period, act_zero]

theorem act_diff (j : ℕ) (g : ZMod m → K) (z : ZMod m) :
    act (X^j - 1 : K[X]) g z = g (z + j) - g z := by
  rw [act_sub, Pi.sub_apply, act_X_pow, act_one]

/-- The sum of a function of one form over a cube is the action of ∏ (X^cⱼ + 1). -/
theorem cube_sum [NeZero m] {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ZMod m) (g : ZMod m → K)
    (z : ZMod m) :
    ∑ u : ι → Bool, g (z + ∑ j, if u j then c j else 0) =
      act (∏ j, (X^(c j).val + 1 : K[X])) g z := by
  have h1 : (∏ j, (X^(c j).val + 1 : K[X])) =
      ∑ u : ι → Bool, X^(∑ j, if u j then (c j).val else 0) := by
    calc (∏ j, (X^(c j).val + 1 : K[X]))
        = ∏ j, ∑ y : Bool, (if y then (X^(c j).val : K[X]) else 1) := by
          apply prod_congr rfl; intro j _; simp [Fintype.sum_bool]
      _ = ∑ u : ι → Bool, ∏ j, (if u j then (X^(c j).val : K[X]) else 1) :=
          Fintype.prod_sum (κ := fun _ => Bool) _
      _ = _ := by
          apply sum_congr rfl; intro u _
          rw [← prod_pow_eq_pow_sum]
          apply prod_congr rfl; intro j _; split <;> simp
  rw [h1, act_sum]
  apply sum_congr rfl
  intro u _
  rw [act_X_pow]
  congr 2
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp
end Action
end CC2.Moduli
end

open Finset Polynomial
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {m n p e : ℕ} {K : Type}

/-- **Cancellation.** Let m = 2^α·ρ. If 2^α switches have coefficients divisible by ρ, then every
function of the form sums to zero over the cube, for every offset. -/
theorem cancel {α ρ : ℕ} (hm : 2^α * ρ = m) [NeZero m] {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ZMod m) (g : ZMod m → Bit) (z : ZMod m)
    (S : Finset ι) (hS : 2^α ≤ S.card) (hc : ∀ j ∈ S, ρ ∣ (c j).val) :
    ∑ u : ι → Bool, g (z + ∑ j, if u j then c j else 0) = 0 := by
  rw [cube_sum]
  have hz : act (∏ j, (X^(c j).val + 1 : Bit[X])) g = 0 := by
    apply act_of_dvd
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hfrob : (X^m - 1 : Bit[X]) = (X^ρ - 1)^(2^α) := by
      rw [sub_pow_char_pow_of_commute 2 α (Commute.all _ _), one_pow, ← pow_mul, mul_comm ρ, hm]
    have hfac (j : ι) (hj : j ∈ S) : (X^ρ - 1 : Bit[X]) ∣ X^(c j).val + 1 := by
      obtain ⟨d, hd⟩ := hc j hj
      have h1 : (X^(c j).val + 1 : Bit[X]) = (X^ρ)^d - 1^d := by
        rw [hd, pow_mul, one_pow, sub_eq_add_neg, CharTwo.neg_eq]
      rw [h1]
      exact sub_dvd_pow_sub_pow _ _ _
    rw [hfrob]
    calc (X^ρ - 1 : Bit[X])^(2^α) ∣ (X^ρ - 1)^S.card := pow_dvd_pow _ hS
      _ = ∏ _j ∈ S, (X^ρ - 1 : Bit[X]) := by rw [prod_const]
      _ ∣ ∏ j ∈ S, (X^(c j).val + 1 : Bit[X]) := prod_dvd_prod_of_dvd _ _ hfac
      _ ∣ ∏ j, (X^(c j).val + 1 : Bit[X]) := prod_dvd_prod_of_subset _ _ _ (subset_univ S)
  rw [hz]; rfl
section Degree
variable [Field K]

/-- Functions annihilated by (X−1)^(k+1) have degree at most k along any partial form. -/
theorem low_of_kill [NeZero m] (b : Fin n → ZMod m) (S : Finset (Fin n)) :
    ∀ (k : ℕ) (h : ZMod m → K) (z : ZMod m), act ((X - 1 : K[X])^(k+1)) h = 0 →
      Low k (fun x : Cube n => h (z + ∑ j ∈ S, if x j then b j else 0)) := by
  induction S using Finset.induction_on with
  | empty => intro k h z _; simpa using Low.const (n := n) (d := k) (h z)
  | @insert j S hj ih =>
    intro k h z hk
    let h' : ZMod m → K := act (X^(b j).val - 1 : K[X]) h
    let lamp : Cube n → K := fun x => if x j then 1 else 0
    have hl : Low 1 lamp := by
      have := Low.dot (K := K) (n := n) (fun i => if i = j then 1 else 0)
      convert this using 1
      funext x
      simp only [lamp, dot]
      rw [sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd (mem_univ j) h)]
      simp
    have split : (fun x : Cube n => h (z + ∑ i ∈ insert j S, if x i then b i else 0)) =
        (fun x : Cube n => h (z + ∑ i ∈ S, if x i then b i else 0)) +
          lamp * (fun x : Cube n => h' (z + ∑ i ∈ S, if x i then b i else 0)) := by
      funext x
      simp only [Pi.add_apply, Pi.mul_apply, lamp, h', act_diff, sum_insert hj]
      cases hx : x j
      · simp
      · simp only [if_true, one_mul, ZMod.natCast_zmod_val]
        rw [add_sub_cancel]
        congr 1; ring
    rw [split]
    refine (ih k h z hk).add ?_
    cases k with
    | zero =>
      have hz : h' = 0 := by
        change act (X^(b j).val - 1 : K[X]) h = 0
        obtain ⟨Q, hQ⟩ := sub_one_dvd_pow_sub_one (X : K[X]) (b j).val
        rw [hQ, mul_comm, act_mul]
        simp only [zero_add, pow_one] at hk
        rw [hk, act_zero]
      have hz0 : (lamp * fun x : Cube n => h' (z + ∑ i ∈ S, if x i then b i else 0)) =
          fun _ => 0 := by
        funext x; simp [hz]
      rw [hz0]; exact Low.const 0
    | succ k =>
      have hk' : act ((X - 1 : K[X])^(k+1)) h' = 0 := by
        change act ((X - 1 : K[X])^(k+1)) (act (X^(b j).val - 1 : K[X]) h) = 0
        obtain ⟨Q, hQ⟩ := sub_one_dvd_pow_sub_one (X : K[X]) (b j).val
        rw [← act_mul, hQ, show (X - 1 : K[X])^(k+1) * ((X - 1) * Q) = Q * (X - 1)^(k+1+1) by ring,
          act_mul, hk, act_zero]
      have := hl.mul (ih k h' z hk')
      rwa [Nat.add_comm] at this

/-- **Tables modulo a prime power.** Over a field of characteristic p, a function of one linear
form modulo p^e has degree at most p^e − 1. -/
theorem table_low_pow [CharP K p] [Fact p.Prime] (b : Fin n → ZMod (p^e)) (g : ZMod (p^e) → K) :
    Low (p^e - 1) (fun x => g (dot b x)) := by
  haveI : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hpos : 0 < p^e := Nat.pos_of_ne_zero (NeZero.ne _)
  have hkill : act ((X - 1 : K[X])^(p^e - 1 + 1)) g = 0 := by
    rw [Nat.sub_add_cancel hpos]
    apply act_of_dvd
    rw [sub_pow_char_pow_of_commute p e (Commute.all _ _), one_pow]
  have := low_of_kill b univ (p^e - 1) g 0 hkill
  simpa [dot] using this
end Degree
end CC2.Moduli
end
