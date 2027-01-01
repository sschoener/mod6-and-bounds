import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Pi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.BlockSubexp
import CC2.Circuit
import CC2.Direct.Octet
import CC2.Direct.PartialDigit
import CC2.Goal
import CC2.Model
import CC2.Subexp
import CC2.WeakDegree
import CC2.WeakExact
import CC2.WeakOR
open Finset
open scoped Classical
noncomputable section
namespace CC2.Direct.SimulDigit
open WeakOR WeakDegree Subexp BlockSubexp PartialDigit
variable {n : ℕ}

theorem inverse {k N : ℕ} (h : Nat.Coprime k N) (hN : 0 < N) : ∃ c, k * c ≡ 1 [MOD N] := by
  rcases Nat.lt_or_ge 1 N with h1 | h1
  · obtain ⟨c,hc⟩ := Nat.exists_mul_emod_eq_one_of_coprime h h1
    refine ⟨c,?_⟩
    change _ % _ = 1 % _
    rw [hc,Nat.mod_eq_of_lt h1]
  · have e : N = 1 := by omega
    exact ⟨0,by rw [e]; exact Nat.modEq_one⟩

/-- A residue z of c·w modulo N pulls back along the inverse M of c. -/
theorem pull {N M c w z i : ℕ} (hc : M * c ≡ 1 [MOD N]) (hz : c * w ≡ z [MOD N])
    (hi : z + i = 0 ∨ z + i = N) : N ∣ w + M * i := by
  have h1 : M * c * w ≡ w [MOD N] := by simpa using hc.mul_right w
  have h2 : M * c * w ≡ M * z [MOD N] := by
    rw [Nat.mul_assoc]
    exact hz.mul_left M
  have h3 : w + M * i ≡ M * z + M * i [MOD N] := (h1.symm.trans h2).add_right _
  apply (Nat.modEq_zero_iff_dvd).mp
  apply h3.trans
  rw [← Nat.mul_add]
  rcases hi with e | e
  · rw [e,Nat.mul_zero]
  · rw [e]
    exact (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_left _ _)

/-- Zeros of the binary score lie at most 2ʳ−a steps of M below a multiple of 2ʳ. -/
theorem binary_pass (r a c w M : ℕ) (ha : 0 < a) (haQ : a ≤ 2^r) (hc : M * c ≡ 1 [MOD 2^r])
    (h : (1 : Bit) + (((2^r - 1 + c*w).choose (a-1) : ℕ) : Bit) = 0) :
    ∃ i, i + a ≤ 2^r ∧ 2^r ∣ w + M * i := by
  have pp : 0 < 2^r := by positivity
  have E := Nat.div_add_mod (c*w) (2^r)
  have L := Nat.mod_lt (c*w) pp
  have hz : c * w ≡ (c*w) % 2^r [MOD 2^r] := (Nat.mod_modEq _ _).symm
  rcases Nat.eq_zero_or_pos ((c*w) % 2^r) with z0 | zp
  · exact ⟨0,by omega,pull hc hz (Or.inl (by omega))⟩
  · have val : 2^r - 1 + c*w = 2^r * ((c*w)/2^r + 1) + ((c*w) % 2^r - 1) := by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [val,choose_two_pow r _ _ (a-1) (by omega)] at h
    have big : a ≤ (c*w) % 2^r := by
      by_contra lt
      rw [Nat.choose_eq_zero_of_lt (by omega)] at h
      exact absurd h (by decide)
    exact ⟨2^r - (c*w) % 2^r,by omega,pull hc hz (Or.inr (by omega))⟩

/-- Zeros of the signed digit lie at most 3ᵗ−1−u steps of M below a multiple of 3ᵗ⁺¹. -/
theorem ternary_pass (t u c w M : ℕ) (hu : u < 3^t) (hc : M * c ≡ 1 [MOD 3^(t+1)])
    (h : price t u (c*w) = 0) :
    ∃ j, j + u + 1 ≤ 3^t ∧ 3^(t+1) ∣ w + M * j := by
  have e3 : 3^(t+1) = 3 * 3^t := by rw [pow_succ,Nat.mul_comm]
  have pp : 0 < 3^(t+1) := by positivity
  have L := Nat.mod_lt (c*w) pp
  have hz : c * w ≡ (c*w) % 3^(t+1) [MOD 3^(t+1)] := (Nat.mod_modEq _ _).symm
  rw [periodic t u hu hz] at h
  rcases Nat.eq_zero_or_pos ((c*w) % 3^(t+1)) with z0 | zp
  · exact ⟨0,by omega,pull hc hz (Or.inl (by omega))⟩
  · have big : 2*3^t + u < (c*w) % 3^(t+1) := by
      by_contra le
      exact positive t u hu zp (by omega) h
    exact ⟨3^(t+1) - (c*w) % 3^(t+1),by omega,pull hc hz (Or.inr (by omega))⟩

/-- **Both degrees adjustable.** -/
theorem design (r t a u : ℕ) (ha : 0 < a) (haQ : a ≤ 2^r) (hu : u < 3^t)
    (room : n + 2^r * (3^t - 1 - u) < 3^(t+1) * a) :
    ∃ d : Finset (Fin n) → ZMod 6, Represents d ∧
      (∀ S, to2 (d S) ≠ 0 → S.card ≤ a - 1) ∧
      (∀ S, to3 (d S) ≠ 0 → S.card ≤ u + 3^t) ∧ Symmetric d := by
  have cop : (2^r).Coprime (3^(t+1)) :=
    Nat.coprime_pow_primes _ _ Nat.prime_two Nat.prime_three (by decide)
  obtain ⟨c₂,h₂⟩ := inverse cop.symm (show 0 < 2^r by positivity)
  obtain ⟨c₃,h₃⟩ := inverse cop (show 0 < 3^(t+1) by positivity)
  have lt : a - 1 < 2^r := by omega
  refine weights_design (fun w => 1 + (((2^r - 1 + c₂*w).choose (a-1) : ℕ) : Bit))
    (fun z => price t u (c₃*z))
    (add_mem (one_mem Bit (a-1)) (choose_ones_deg Bit c₂ (a-1) (2^r-1)))
    (degree t u c₃) ?_ (by simp [zero]) ?_
  · simp only [mul_zero,add_zero]
    rw [choose_pred_two_pow r _ lt]
    decide
  intro w hw hp hq
  obtain ⟨i,hi,di⟩ := binary_pass r a c₂ w _ ha haQ h₂ hp
  obtain ⟨j,hj,dj⟩ := ternary_pass t u c₃ w _ hu h₃ hq
  have d2 : 2^r ∣ w + 3^(t+1)*i + 2^r*j := Dvd.dvd.add di (dvd_mul_right _ _)
  have d3 : 3^(t+1) ∣ w + 3^(t+1)*i + 2^r*j := by
    have h := Dvd.dvd.add dj (dvd_mul_right (3^(t+1)) i)
    rwa [add_right_comm] at h
  have dd := cop.mul_dvd_of_dvd_of_dvd d2 d3
  have e1 : 3^(t+1)*i ≤ 3^(t+1)*(2^r - a) := Nat.mul_le_mul_left _ (by omega)
  have e2 : 2^r*j ≤ 2^r*(3^t - 1 - u) := Nat.mul_le_mul_left _ (by omega)
  have e3 : 3^(t+1)*(2^r - a) + 3^(t+1)*a = 3^(t+1)*2^r := by
    rw [← Nat.mul_add,Nat.sub_add_cancel haQ]
  have e4 : 2^r * 3^(t+1) = 3^(t+1) * 2^r := Nat.mul_comm _ _
  have small : w + 3^(t+1)*i + 2^r*j < 2^r * 3^(t+1) := by omega
  have z := Nat.eq_zero_of_dvd_of_lt dd small
  omega

/-- Circuits from blocks of b octets with both degrees adjustable. -/
theorem circuits (n b r t a u : ℕ) (pos : 0 < b) (ha : 0 < a) (haQ : a ≤ 2^r) (hu : u < 3^t)
    (room : nb (nb n 8) b + 2^r * (3^t - 1 - u) < 3^(t+1) * a) :
    ∃ s ≤ Octet.cost (nb (nb n 8) b) b a (u+3^t+1),
      ∃ C : Fin s → MOD6 n, ComputesAND C := by
  obtain ⟨d,hd,h2,h3,_⟩ := design r t a u ha haQ hu room
  exact Octet.consecutive n b a (u+3^t+1) pos d hd
    (fun S h => by have := h2 S h; omega) (fun S h => Nat.lt_succ_of_le (h3 S h))
end CC2.Direct.SimulDigit
end
