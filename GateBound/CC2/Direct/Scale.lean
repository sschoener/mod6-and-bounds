import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Bounds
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
import CC2.Direct.Gate
import CC2.Goal
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Scale
open GateBound GateBound.Growth GateBound.Growth.Intervals Reduced
variable {n k s p q b c : ℕ}

theorem turning {A B : ℕ} (h : A < B) (p : ℕ) :
    ∃ b ≤ B*p/(B-A), (0 < b → B*(b+31)^p ≤ A*(b+32)^p) ∧
      A*(b+33)^p ≤ B*(b+32)^p := by
  let z := B*p/(B-A)
  have he : A*(z+33)^p ≤ B*(z+32)^p := by
    have aux (j : ℕ) : (z+33)^j*(z+33) ≤ (z+32)^j*(z+33)+j*(z+33)^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ,pow_succ]
        linarith only [Nat.mul_le_mul_right (z+32) ih,Nat.zero_le (j*(z+33)^j)]
    have hz : B*p < (z+1)*(B-A) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by exact Nat.lt_succ_self z)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < z+33 by positivity)
    have hl : B*p+A*(z+33) ≤ B*(z+33) := by
      nlinarith only [hz, h,congrArg (· * (z+1)) (Nat.sub_add_cancel h.le)]
    nlinarith only [Nat.mul_le_mul_left B (aux p),Nat.mul_le_mul_right ((z+33)^p) hl]
  have ex : ∃ t, A*(t+33)^p ≤ B*(t+32)^p := ⟨z,he⟩
  refine ⟨Nat.find ex,Nat.find_min' ex he,?_,Nat.find_spec ex⟩
  intro hb
  have hh := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
  rw [show Nat.find ex-1+33 = Nat.find ex+32 by omega,
      show Nat.find ex-1+32 = Nat.find ex+31 by omega] at hh
  exact le_of_not_ge hh

theorem rational (hp : q ≤ p) (h : 2^p < 3^q) :
    ∃ c : ℕ, ∀ {n s : ℕ} (C : Fin s → MOD6 n), 0 < n → ComputesAND C → n^p < (2^c*s)^q := by
  obtain ⟨b,_,h₁,h₂⟩ := turning h p
  let d := max (3968^p) (256^(p-q)*4^q*(b+32)^p)
  have hq : 0 < q := by
    by_contra! h0
    rw [show q = 0 by omega,pow_zero] at h
    exact (not_lt.mpr (Nat.one_le_pow p 2 (by decide))) h
  have hd : d ≤ (2^(Nat.log 2 d+1))^q := by
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le.trans
      (Nat.le_self_pow (by omega : q ≠ 0) _)
  refine ⟨Nat.log 2 d+1,fun C hn hc => power C hn hc hq hp ((le_max_left _ _).trans hd) h₁ h₂ ?_⟩
  exact Nat.mul_le_mul ((le_max_right _ _).trans hd) (Nat.pow_le_pow_left h.le _)
end CC2.Direct.Scale
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.ExactProjection
open GateBound
variable {K : Type} [Field K] [Fintype Kˣ] {n d k m M a : ℕ}

def budget (K : Type) [Field K] [Fintype Kˣ] (m d k : ℕ) :=
  (univ.filter fun v : Fin m → Kˣ => (univ.filter fun j => v j = 1).card + k ≤ d).card

theorem step (v : Kˣ) (m d k : ℕ) :
    (∑ w : Kˣ, budget K m d (k + if v = w then 1 else 0)) = budget K (m+1) d k := by
  let e : Kˣ ≃ Kˣ := Equiv.mulLeft v
  rw [← Equiv.sum_comp e]
  unfold budget
  conv_rhs =>
    rw [card_filter,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Kˣ)),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [card_filter]
  apply sum_congr rfl
  intro z _
  have he : v = e u ↔ u = 1 := by simp [e,eq_comm]
  have app : (Fin.consEquiv (fun _ : Fin (m+1) => Kˣ)) (u,z) = Fin.cons u z := rfl
  simp only [app,he,card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  split_ifs <;> omega
end CC2.Direct.ExactProjection
end
