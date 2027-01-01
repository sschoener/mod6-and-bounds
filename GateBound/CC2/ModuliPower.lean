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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.CompositePower
import CC2.ModuliRounds
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {ρ n s k L c e e₂ N : ℕ}

def dd (L : ℕ) := 3*(L+1)
/-- The polynomial allowance for the width of all rounds. -/
def BB (c e N L : ℕ) := 2*(2*c*e*((dd L)^3 + N*2^N) + dd L*L + N)
/-- The polynomial loss in the final bound. -/
def KK (c e e₂ N L : ℕ) := 16*c*e₂*(N*N)*BB c e N L*(dd L)^(N-1)

theorem used_closed (c e d k : ℕ) :
    used c e d k + 2*c*e*d^3 = 2*c*e*d^3*2^k + d*k := by
  induction k with
  | zero => simp [used]
  | succ k ih =>
    have e1 : d*roundWidth c e d k = 2*c*e*d^3*2^k + d := by unfold roundWidth; ring
    have e2 : 2*c*e*d^3*2^(k+1) = 2*(2*c*e*d^3*2^k) := by ring
    rw [used,e1,e2]
    nlinarith only [ih]

theorem room (hk : k ≤ L) :
    2*(used c e (dd L) k + N*(2*c*(e*(2^k*2^N))+1)) ≤ BB c e N L * 2^k := by
  have hu := used_closed c e (dd L) k
  have hp : 1 ≤ 2^k := Nat.one_le_two_pow
  have h1 : dd L * k ≤ dd L * L * 2^k :=
    (Nat.mul_le_mul_left _ hk).trans (Nat.le_mul_of_pos_right _ hp)
  have e1 : N*(2*c*(e*(2^k*2^N))+1) = 2*c*e*(N*2^N)*2^k + N := by ring
  have h2 : N ≤ N*2^k := Nat.le_mul_of_pos_right _ hp
  unfold BB
  rw [e1]
  nlinarith only [hu,h1,h2,Nat.zero_le (2*c*e*(dd L)^3)]

theorem window (hN : 1 ≤ N) (lo : 2^L ≤ n) (hi : n < 2^(L+1)) (hB : BB c e N L ≤ 2^L) :
    ∃ k ≤ L, 2*(used c e (dd L) k + N*(2*c*(e*(2^k*2^N))+1)) ≤ n ∧
      2^(L-k) ≤ 2*BB c e N L := by
  have hpos : 0 < BB c e N L := by unfold BB; omega
  have stop : n < BB c e N L * 2^(L+1) := hi.trans_le (Nat.le_mul_of_pos_left _ hpos)
  have ex : ∃ k, n < BB c e N L * 2^(k+1) := ⟨L,stop⟩
  let k := Nat.find ex
  have hk : k ≤ L := Nat.find_min' ex stop
  refine ⟨k,hk,?_,?_⟩
  · cases e' : k with
    | zero =>
      have := room (c := c) (e := e) (N := N) (Nat.zero_le L)
      simp only [pow_zero,mul_one] at this
      exact this.trans (hB.trans lo)
    | succ j =>
      apply (room (show j+1 ≤ L by omega)).trans
      exact le_of_not_gt (Nat.find_min ex (show j < k by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  rw [← pow_add,Nat.sub_add_cancel hk,mul_comm 2, mul_assoc,← pow_succ']
  exact lo.trans (Nat.find_spec ex).le

/-- The main step: with the chosen parameters, n·ρᵏ < 8·c·e₂·N²·s·d^(N−1)·(ρ−1)ᵏ. -/
theorem main_step (hρ : 3 ≤ ρ) (hN : 1 ≤ N) (lo : 2^L ≤ n) (hi : n < 2^(L+1))
    (hB : BB c e N L ≤ 2^L)
    (fin : ∀ k ≤ L, n < used c e (dd L) k + N*(2*c*(e*(2^k*2^N))+1) +
      2*c*e₂*(N*N)*((((ρ-1)*dd L+ρ)^k*(s*(dd L)^(N-1)))/(ρ*dd L)^k)) :
    ∃ k ≤ L, n*ρ^k < 8*c*e₂*(N*N)*(s*(dd L)^(N-1))*(ρ-1)^k ∧ 2^(L-k) ≤ 2*BB c e N L := by
  obtain ⟨k,hk,hr,ht⟩ := window (c := c) (e := e) hN lo hi hB
  have h := fin k hk
  have hd : 2 ≤ dd L := by unfold dd; omega
  generalize hdd : dd L = d at h hr hd ⊢
  generalize hX : (((ρ-1)*d+ρ)^k*(s*d^(N-1)))/(ρ*d)^k = X at h
  have hu : n < 4*c*e₂*(N*N)*X := by
    have : 2*(2*c*e₂*(N*N)*X) = 4*c*e₂*(N*N)*X := by ring
    omega
  have hD : 0 < (ρ-1)*d := Nat.mul_pos (by omega) (by omega)
  have hpen : ((ρ-1)*d+ρ)^k ≤ 2*((ρ-1)*d)^k :=
    Composite.penalty_q hD (by
      obtain ⟨r,rfl⟩ : ∃ r, ρ = r+3 := ⟨ρ-3,by omega⟩
      rw [show r+3-1 = r+2 by omega]
      have hkd : 3*(k+1) ≤ d := by
        rw [← hdd]; unfold dd; omega
      nlinarith [Nat.mul_le_mul_left (2*(r+3)) hk])
  refine ⟨k,hk,?_,ht⟩
  apply Nat.lt_of_mul_lt_mul_right (a := d^k)
  have hX' : X*(ρ*d)^k ≤ ((ρ-1)*d+ρ)^k*(s*d^(N-1)) := by
    rw [← hX]; exact Nat.div_mul_le_self _ _
  have hdpos : 0 < (ρ*d)^k := pow_pos (Nat.mul_pos (by omega) (by omega)) k
  calc n*ρ^k*d^k = n*(ρ*d)^k := by rw [mul_pow,mul_assoc]
    _ < 4*c*e₂*(N*N)*X*(ρ*d)^k := Nat.mul_lt_mul_of_pos_right hu hdpos
    _ = 4*c*e₂*(N*N)*(X*(ρ*d)^k) := by ring
    _ ≤ 4*c*e₂*(N*N)*(((ρ-1)*d+ρ)^k*(s*d^(N-1))) := Nat.mul_le_mul_left _ hX'
    _ ≤ 4*c*e₂*(N*N)*((2*((ρ-1)*d)^k)*(s*d^(N-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpen)
    _ = 8*c*e₂*(N*N)*(s*d^(N-1))*(ρ-1)^k*d^k := by rw [mul_pow]; ring

theorem combine (hρ : 3 ≤ ρ) (hk : k ≤ L) (lo : 2^L ≤ n)
    (hu : n*ρ^k < 8*c*e₂*(N*N)*(s*(dd L)^(N-1))*(ρ-1)^k) (ht : 2^(L-k) ≤ 2*BB c e N L) :
    (2*ρ)^L < KK c e e₂ N L*(ρ-1)^L*s := by
  let m := L-k
  have he : k+m = L := Nat.add_sub_of_le hk
  have hqm : ρ^m ≤ 2^m*(ρ-1)^m := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have h1 : 2^L*ρ^k < 8*c*e₂*(N*N)*(s*(dd L)^(N-1))*(ρ-1)^k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ lo) hu
  calc (2*ρ)^L = 2^L*ρ^k*ρ^m := by rw [mul_pow,← he,pow_add ρ]; ring
    _ < 8*c*e₂*(N*N)*(s*(dd L)^(N-1))*(ρ-1)^k*ρ^m :=
      Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by omega) m)
    _ ≤ 8*c*e₂*(N*N)*(s*(dd L)^(N-1))*(ρ-1)^k*(2^m*(ρ-1)^m) := Nat.mul_le_mul_left _ hqm
    _ ≤ 8*c*e₂*(N*N)*(s*(dd L)^(N-1))*(ρ-1)^k*(2*BB c e N L*(ρ-1)^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = KK c e e₂ N L*((ρ-1)^k*(ρ-1)^m)*s := by unfold KK; ring
    _ = KK c e e₂ N L*(ρ-1)^L*s := by rw [← pow_add,he]

/-- **Power bound from the finite bound.** If circuits with at most n³ rows satisfy the finite
bound for every number of rounds k ≤ L = ⌊log₂ n⌋, then (2ρ)ᴸ < KK·(ρ−1)ᴸ·s. -/
theorem power_bound (hρ : 3 ≤ ρ) (hN : 1 ≤ N) (hce : 1 ≤ c*e₂)
    (hB : BB c e N (Nat.log 2 n) ≤ 2^(Nat.log 2 n))
    (fin : s ≤ n^3 → ∀ k ≤ Nat.log 2 n,
      n < used c e (dd (Nat.log 2 n)) k + N*(2*c*(e*(2^k*2^N))+1) +
        2*c*e₂*(N*N)*((((ρ-1)*dd (Nat.log 2 n)+ρ)^k*(s*(dd (Nat.log 2 n))^(N-1)))/
          (ρ*dd (Nat.log 2 n))^k)) :
    (2*ρ)^(Nat.log 2 n) < KK c e e₂ N (Nat.log 2 n)*(ρ-1)^(Nat.log 2 n)*s := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [Nat.log_zero_right, pow_zero] at hB
    unfold BB at hB; omega
  generalize hL : Nat.log 2 n = L at hB fin ⊢
  have lo : 2^L ≤ n := hL ▸ Nat.pow_log_le_self _ hn
  have hi : n < 2^(L+1) := hL ▸ Nat.lt_pow_succ_log_self (by decide) _
  by_cases hs : s ≤ n^3
  · obtain ⟨k,hk,hu,ht⟩ := main_step hρ hN lo hi hB (fin hs)
    exact combine hρ hk lo hu ht
  push_neg at hs
  have hK : 1 ≤ KK c e e₂ N L := by
    unfold KK
    have h1 : 0 < BB c e N L := by unfold BB; omega
    have h3 : 0 < dd L := by unfold dd; omega
    have h4 : 0 < (dd L)^(N-1) := pow_pos h3 _
    have h5 : 0 < N*N := Nat.mul_pos hN hN
    have h6 : 0 < 16*c*e₂ := by
      have : 16*c*e₂ = 16*(c*e₂) := by ring
      omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h6 h5) h1) h4
  calc (2*ρ)^L ≤ (3*(ρ-1))^L := Nat.pow_le_pow_left (by omega) _
    _ = 3^L*(ρ-1)^L := mul_pow _ _ _
    _ < s*(ρ-1)^L := by
      apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) L)
      calc 3^L ≤ (2^L)^3 := by
            rw [← pow_mul,mul_comm,pow_mul]; exact Nat.pow_le_pow_left (by decide) _
        _ ≤ n^3 := Nat.pow_le_pow_left lo 3
        _ < s := hs
    _ ≤ KK c e e₂ N L*(ρ-1)^L*s := by
      rw [mul_comm s,mul_assoc]; exact Nat.le_mul_of_pos_left _ hK
end CC2.Moduli
end
