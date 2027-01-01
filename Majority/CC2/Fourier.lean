import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Cover
import CC2.Degree
import CC2.Model
open Finset
open scoped Classical
namespace CC2
namespace Moduli
variable {n d s : ℕ} {J K : Type}

/-- A faithful additive character of a finite commutative ring into a field. -/
structure Wave (J K : Type) [CommRing J] [Fintype J] [Field K] where
  χ : J → Kˣ
  zero : χ 0 = 1
  add : ∀ a b, χ (a+b) = χ a * χ b
  inj : Function.Injective χ
  size : (Fintype.card J : K) ≠ 0
namespace Wave
variable [CommRing J] [Fintype J] [Field K] (p : Wave J K)

theorem orth (x : J) :
    (∑ b : J, (p.χ (b*x) : K)) = if x = 0 then (Fintype.card J : K) else 0 := by
  by_cases hx : x = 0
  · simp [hx,p.zero]
  rw [if_neg hx]
  have h : (p.χ x : K) ≠ 1 := by
    intro he
    apply hx
    apply p.inj
    rw [p.zero]
    exact Units.ext he
  have hh := Equiv.sum_comp (Equiv.addRight (1 : J)) (fun b => (p.χ (b*x) : K))
  simp only [Equiv.coe_addRight, add_mul, one_mul, p.add, Units.val_mul, ← sum_mul] at hh
  exact (mul_eq_zero.mp (show (∑ b : J, (p.χ (b*x) : K)) * ((p.χ x : K) - 1) = 0 by
    rw [mul_sub, mul_one, hh, sub_self])).resolve_right (sub_ne_zero.mpr h)

theorem tensor_dot (b : J) (a : Fin n → J) (x : Cube n) :
    (p.χ (b * dot a x) : K) = tensor (fun i => (p.χ (b*a i) : K)) x := by
  unfold dot tensor
  rw [mul_sum]
  generalize (univ : Finset (Fin n)) = t
  induction t using Finset.induction_on with
  | empty => simp [p.zero]
  | @insert i t hi ih =>
    rw [sum_insert hi, prod_insert hi, p.add, Units.val_mul, ih]
    cases x i <;> simp [p.zero]

theorem invert (v : J → K) (x : J) :
    v x = ∑ b : J, (∑ y : J, v y * (p.χ (-(b*y)) : K) / (Fintype.card J : K)) *
      (p.χ (b*x) : K) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have h (y b : J) : v y * (p.χ (-(b*y)) : K) / (Fintype.card J : K) * (p.χ (b*x) : K)
      = v y / (Fintype.card J : K) * (p.χ (b*(x-y)) : K) := by
    rw [mul_sub, sub_eq_add_neg, p.add, Units.val_mul]
    ring
  simp_rw [h, ← mul_sum, p.orth, sub_eq_zero, mul_ite, mul_zero]
  simp [p.size]

include p in
/-- Tables of one reading in J, with coefficients of degree d in the remaining readings. -/
theorem expansion (a : Fin s → Fin n → J) (v : Fin s → J → Cube n → K)
    (hv : ∀ i y, Low d (v i y)) :
    Expansion (s * Fintype.card J) d (fun x => ∑ i, v i (dot (a i) x) x) := by
  let c (i : Fin s) (b y : J) := (p.χ (-(b*y)) : K) / (Fintype.card J : K)
  refine ⟨Fin s × J, inferInstance, fun ib j => p.χ (ib.2 * a ib.1 j),
    fun ib => ∑ y, v ib.1 y * (fun _ => c ib.1 ib.2 y), by simp, ?_, ?_⟩
  · intro ib
    apply Low.sum
    intro y _
    exact (hv _ _).mul (Low.const (d := 0) _)
  · intro x
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [p.invert (fun y => v i y x) (dot (a i) x)]
    simp only [p.tensor_dot, sum_apply, Pi.mul_apply, c, mul_div_assoc]
end Wave
end Moduli
end CC2

open Finset
open scoped Classical
namespace CC2
variable {n d s : ℕ} {J K : Type} [Field J] [Fintype J] [Field K]

structure Phase (J K : Type) [Field J] [Fintype J] [Field K] where
  χ : J → Kˣ
  zero : χ 0 = 1
  add : ∀ a b, χ (a+b) = χ a * χ b
  inj : Function.Injective χ
  size : (Fintype.card J : K) ≠ 0
namespace Phase
variable (p : Phase J K)

/-- A phase is the wave of a finite field. -/
def toWave : Moduli.Wave J K := ⟨p.χ, p.zero, p.add, p.inj, p.size⟩

theorem tensor_dot (b : J) (a : Fin n → J) (x : Cube n) :
    (p.χ (b * dot a x) : K) = tensor (fun i => (p.χ (b*a i) : K)) x :=
  p.toWave.tensor_dot b a x

theorem invert (v : J → K) (x : J) :
    v x = ∑ b : J, (∑ y : J, v y * (p.χ (-(b*y)) : K) / (Fintype.card J : K)) *
      (p.χ (b*x) : K) :=
  p.toWave.invert v x

include p in
theorem expansion (a : Fin s → Fin n → J) (v : Fin s → J → Cube n → K)
    (hv : ∀ i y, Low d (v i y)) :
    Expansion (s * Fintype.card J) d (fun x => ∑ i, v i (dot (a i) x) x) :=
  p.toWave.expansion a v hv
end Phase
end CC2

open Finset
open scoped Classical
namespace CC2
variable {n d s : ℕ} {J K : Type} [Field J] [Fintype J] [Field K]

/-- Interpolate the same-characteristic input of a table. -/
theorem table_low [Fintype K] {e : ℕ} (a : Fin n → K) (v : K → K)
    (he : ∀ z : K, z ≠ 0 → z^e = 1) (he0 : e ≠ 0) :
    Low e (fun x => v (dot a x)) := by
  let g (j : K) := (1 : Cube n → K) - (dot a - (fun _ => j))^e
  have hl (j : K) : Low e (g j) := by
    have hh := (Low.dot a).sub (Low.const j)
    have h := Low.prod (univ : Finset (Fin e)) (fun _ => dot a - (fun _ => j)) (fun _ _ => hh)
    simp only [prod_const, card_univ, Fintype.card_fin, mul_one] at h
    exact (Low.const 1).sub h
  have hx (x : Cube n) (j : K) : g j x = if dot a x = j then 1 else 0 := by
    by_cases h : dot a x = j
    · simp [g, h, he0]
    · simp [g, h, he _ (sub_ne_zero.mpr h)]
  have heq : (fun x => v (dot a x)) = ∑ j : K, g j * (fun _ => v j) := by
    ext x
    simp [sum_apply, hx, ite_mul]
  rw [heq]
  exact Low.sum _ _ (fun j _ => (hl j).mul (Low.const (d := 0) _))

def parity : Phase Bit Trit where
  χ x := if x = 0 then 1 else -1
  zero := by decide
  add := by decide
  inj := by intro a b; revert a b; decide
  size := by decide

theorem ternary_expansion (a : Fin s → Fin n → Bit) (b : Fin s → Fin n → Trit)
    (v : Fin s → Bit → Trit → Trit) :
    Expansion (s*2) 2 (fun x => ∑ i, v i (dot (a i) x) (dot (b i) x)) := by
  have h := parity.expansion a (fun i y x => v i y (dot (b i) x))
    (fun i y => table_low (e := 2) (b i) (v i y) (by decide) (by decide))
  simpa [Bit, ZMod.card] using h
end CC2
