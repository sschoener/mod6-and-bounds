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
import CC2.CompositeChannels
import CC2.Cover
import CC2.Fourier
import CC2.Model
import CC2.ModuliShift
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {n d s m : ℕ} {J K : Type}

/-- The character z ↦ ζ^z of ℤ/m₀ given by a root of unity of order m₀. -/
def Wave.ofRoot [Field K] {m₀ : ℕ} [NeZero m₀] (ζ : Kˣ) (hζ : orderOf ζ = m₀)
    (hne : (m₀ : K) ≠ 0) : Wave (ZMod m₀) K where
  χ z := ζ ^ z.val
  zero := by simp
  add a b := by
    have h := pow_mod_orderOf ζ (a.val + b.val)
    rw [hζ] at h
    rw [ZMod.val_add, h, pow_add]
  inj a b h := by
    have hm := pow_eq_pow_iff_modEq.mp h
    rw [hζ] at hm
    exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt hm (ZMod.val_lt a) (ZMod.val_lt b))
  size := by simpa [ZMod.card] using hne

/-- The parity character with values ±1, for any field in which 2 ≠ 0. -/
def Wave.sign [Field K] (h2 : (2 : K) ≠ 0) : Wave (ZMod 2) K :=
  Wave.ofRoot (-1 : Kˣ) (by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by simp, fun j hj hpos => ?_⟩
    have hj1 : j = 1 := by omega
    subst hj1
    intro h
    apply h2
    have h' : (-1 : K) = 1 := by simpa using congrArg Units.val h
    linear_combination -h') (by simpa using h2)

theorem cast_eq_zero_iff {e : ℕ} [NeZero m] (h : e ∣ m) (z : ZMod m) :
    ZMod.castHom h (ZMod e) z = 0 ↔ e ∣ z.val := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_zmod_eq_zero_iff_dvd]

/-- Two coprime quotients of ℤ/m whose moduli multiply to m determine the residue. -/
theorem cast_pair_injective {e f : ℕ} [NeZero m] (hm : e * f = m) (hc : Nat.Coprime e f)
    (he : e ∣ m) (hf : f ∣ m) (z z' : ZMod m)
    (h1 : ZMod.castHom he (ZMod e) z = ZMod.castHom he (ZMod e) z')
    (h2 : ZMod.castHom hf (ZMod f) z = ZMod.castHom hf (ZMod f) z') : z = z' := by
  have d1 : e ∣ (z - z').val := (cast_eq_zero_iff he _).mp (by rw [map_sub, h1, sub_self])
  have d2 : f ∣ (z - z').val := (cast_eq_zero_iff hf _).mp (by rw [map_sub, h2, sub_self])
  have d3 : m ∣ (z - z').val := (dvd_of_eq hm.symm).trans (hc.mul_dvd_of_dvd_of_dvd d1 d2)
  have hz : (z - z').val = 0 := Nat.eq_zero_of_dvd_of_lt d3 (ZMod.val_lt _)
  exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz)
section Rows
variable [Field K] {q γ m₀ : ℕ}

/-- **Rows modulo m.** Let m = q^γ·m₀ with m₀ coprime to q, and let K have characteristic q and
a faithful character of ℤ/m₀. Then every sum of s tables of forms modulo m has an expansion with
s·m₀ frequencies and coefficient degree at most q^γ − 1. -/
theorem rows_expansion [Fact q.Prime] [CharP K q] [NeZero m₀] (hm : q^γ * m₀ = m)
    (hc : Nat.Coprime (q^γ) m₀) (ω : Wave (ZMod m₀) K)
    (W : Fin s → Fin n → ZMod m) (v : Fin s → ZMod m → K) :
    Expansion (s * m₀) (q^γ - 1) (fun x => ∑ i, v i (dot (W i) x)) := by
  haveI : NeZero m := ⟨by
    rw [← hm]
    exact Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : q.Prime).ne_zero) (NeZero.ne _)⟩
  have d1 : q^γ ∣ m := ⟨m₀, hm.symm⟩
  have d0 : m₀ ∣ m := ⟨q^γ, by rw [← hm, mul_comm]⟩
  let π₁ := ZMod.castHom d1 (ZMod (q^γ))
  let π₀ := ZMod.castHom d0 (ZMod m₀)
  let v' (i : Fin s) (y : ZMod m₀) (u : ZMod (q^γ)) : K :=
    if h : ∃ z, π₁ z = u ∧ π₀ z = y then v i h.choose else 0
  have hv' (i : Fin s) (z : ZMod m) : v' i (π₀ z) (π₁ z) = v i z := by
    have h : ∃ z', π₁ z' = π₁ z ∧ π₀ z' = π₀ z := ⟨z, rfl, rfl⟩
    simp only [v', dif_pos h]
    congr 1
    exact cast_pair_injective hm hc d1 d0 _ _ h.choose_spec.1 h.choose_spec.2
  have key := ω.expansion (fun i => π₀ ∘ W i) (fun i y x => v' i y (dot (π₁ ∘ W i) x))
    (fun i y => table_low_pow (π₁ ∘ W i) (v' i y))
  rw [ZMod.card] at key
  convert key using 2
  rename_i x
  apply sum_congr rfl
  intro i _
  beta_reduce
  rw [Composite.dot_hom π₁ (W i) x, Composite.dot_hom π₀ (W i) x, hv']

/-- A single table of one form. -/
theorem row_expansion [Fact q.Prime] [CharP K q] [NeZero m₀] (hm : q^γ * m₀ = m)
    (hc : Nat.Coprime (q^γ) m₀) (ω : Wave (ZMod m₀) K)
    (W : Fin n → ZMod m) (v : ZMod m → K) :
    Expansion m₀ (q^γ - 1) (fun x => v (dot W x)) := by
  have h := rows_expansion (s := 1) hm hc ω (fun _ => W) (fun _ => v)
  simpa using h
end Rows
end CC2.Moduli
end
