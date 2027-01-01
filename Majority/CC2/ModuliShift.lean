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
end Action
end CC2.Moduli
end

open Finset Polynomial
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {m n p e : ℕ} {K : Type}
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
