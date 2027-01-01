import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.ModuliPower
open Filter Topology
noncomputable section
namespace CC2.Moduli
variable {μ q β α ρ n s c e e₂ N L : ℕ}

/-- A polynomial of any degree times uᴸ is eventually below vᴸ when u < v. -/
theorem eventually_poly (C D : ℕ) {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    ∃ L₀, ∀ L ≥ L₀, C*(L+1)^D*u^L < v^L := by
  set r : ℝ := (v:ℝ)/u with hr
  have hr1 : 1 < r := by
    rw [hr, one_lt_div (by exact_mod_cast hu)]; exact_mod_cast huv
  have ht := tendsto_pow_const_div_const_pow_of_one_lt D hr1
  have hε : (0:ℝ) < 1/(2^D*C+1) := by positivity
  obtain ⟨L₁,hL₁⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 _ hε)
  refine ⟨max L₁ 1,fun L hL => ?_⟩
  have h := hL₁ L (le_of_max_le_left hL)
  have hL1 : 1 ≤ L := le_of_max_le_right hL
  have hrL : 0 < r^L := pow_pos (by linarith) L
  rw [div_lt_div_iff₀ hrL (by positivity), one_mul] at h
  have hshift : ((L:ℝ)+1)^D ≤ 2^D*(L:ℝ)^D := by
    have h1L : (1:ℝ) ≤ L := by exact_mod_cast hL1
    have : (L:ℝ)+1 ≤ 2*L := by linarith
    calc ((L:ℝ)+1)^D ≤ (2*L)^D := pow_le_pow_left₀ (by positivity) this D
      _ = 2^D*(L:ℝ)^D := by rw [mul_pow]
  have key : (C:ℝ)*((L:ℝ)+1)^D < r^L := by
    calc (C:ℝ)*((L:ℝ)+1)^D ≤ C*(2^D*(L:ℝ)^D) := mul_le_mul_of_nonneg_left hshift (by positivity)
      _ ≤ (2^D*C+1)*(L:ℝ)^D := by nlinarith [pow_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) D]
      _ < r^L := by linarith [h]
  have hvu : r^L*(u:ℝ)^L = (v:ℝ)^L := by
    rw [hr, ← mul_pow, div_mul_cancel₀ _ (by exact_mod_cast hu.ne')]
  have : (C:ℝ)*((L:ℝ)+1)^D*(u:ℝ)^L < (v:ℝ)^L := by
    rw [← hvu]; exact mul_lt_mul_of_pos_right key (pow_pos (by exact_mod_cast hu) L)
  exact_mod_cast this

theorem BB_le {E : ℕ} (he : e ≤ E*(L+1)) :
    BB c e N L ≤ 2*(2*c*E*(27+N*2^N)+3+N)*(L+1)^4 := by
  unfold BB dd
  have hX : 1 ≤ L+1 := by omega
  have h3 : 1 ≤ (L+1)^3 := Nat.one_le_pow _ _ hX
  have h2 : (L+1)^2 ≤ (L+1)^4 := Nat.pow_le_pow_right hX (by norm_num)
  have ea : (3*(L+1))^3 + N*2^N ≤ (27+N*2^N)*(L+1)^3 := by
    have e1 : (3*(L+1))^3 = 27*(L+1)^3 := by ring
    have e2 := Nat.le_mul_of_pos_right (N*2^N) h3
    calc (3*(L+1))^3 + N*2^N ≤ 27*(L+1)^3 + N*2^N*(L+1)^3 := by omega
      _ = (27+N*2^N)*(L+1)^3 := by ring
  have eb : 2*c*e*((3*(L+1))^3 + N*2^N) ≤ 2*c*(E*(L+1))*((27+N*2^N)*(L+1)^3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ he) ea
  have ec : 3*(L+1)*L ≤ 3*(L+1)^4 := by
    calc 3*(L+1)*L = 3*((L+1)*L) := by ring
      _ ≤ 3*(L+1)^2 := by nlinarith
      _ ≤ 3*(L+1)^4 := Nat.mul_le_mul_left _ h2
  have ed : N ≤ N*(L+1)^4 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hX)
  calc 2*(2*c*e*((3*(L+1))^3 + N*2^N) + 3*(L+1)*L + N)
      ≤ 2*(2*c*(E*(L+1))*((27+N*2^N)*(L+1)^3) + 3*(L+1)^4 + N*(L+1)^4) := by omega
    _ = 2*(2*c*E*(27+N*2^N)+3+N)*(L+1)^4 := by ring

theorem KK_le {E : ℕ} (hN : 1 ≤ N) (he : e ≤ E*(L+1)) :
    KK c e e₂ N L ≤ 16*c*e₂*(N*N)*(2*(2*c*E*(27+N*2^N)+3+N))*3^(N-1)*(L+1)^(N+3) := by
  unfold KK
  have h1 := BB_le (c := c) (N := N) he
  have h2 : (dd L)^(N-1) = 3^(N-1)*(L+1)^(N-1) := by unfold dd; rw [mul_pow]
  have h3 : (L+1)^4*(L+1)^(N-1) = (L+1)^(N+3) := by
    rw [← pow_add]; congr 1; omega
  rw [h2]
  calc 16*c*e₂*(N*N)*BB c e N L*(3^(N-1)*(L+1)^(N-1))
      ≤ 16*c*e₂*(N*N)*(2*(2*c*E*(27+N*2^N)+3+N)*(L+1)^4)*(3^(N-1)*(L+1)^(N-1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = 16*c*e₂*(N*N)*(2*(2*c*E*(27+N*2^N)+3+N))*3^(N-1)*((L+1)^4*(L+1)^(N-1)) := by ring
    _ = _ := by rw [h3]
end CC2.Moduli
end
