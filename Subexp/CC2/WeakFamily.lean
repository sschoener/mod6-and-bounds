import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.WeakOR
open Finset
open scoped Classical
namespace CC2.WeakOR
open CC2.WeakDegree
variable {n : ℕ}

/-- Lucas for the lowest block of p-adic digits: for a < p^m, C(p^m·q + r, a) ≡ C(r, a) mod p. -/
theorem choose_prime_pow {p : ℕ} [hp : Fact p.Prime] (m q r a : ℕ) (ha : a < p ^ m) :
    (((p ^ m * q + r).choose a : ℕ) : ZMod p) = ((r.choose a : ℕ) : ZMod p) := by
  rw [Nat.add_choose_eq, Nat.cast_sum, sum_eq_single (0, a)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = a := by simpa using hij
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        exact absurd (by simp at hsum; simp [hsum]) hne
      · exact h0
    obtain ⟨u, hu⟩ := choose_dvd (p := p) m q i hi0 (by omega)
    have h2 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    simp only [hu, Nat.cast_mul, h2, zero_mul]
  · intro hmem
    exact absurd (by simp) hmem

/-- C(N, p^l − 1) is 1 modulo p when p^l divides N + 1 and 0 otherwise. -/
theorem choose_pred_pow {p : ℕ} [hp : Fact p.Prime] (l N : ℕ) :
    ((N.choose (p ^ l - 1) : ℕ) : ZMod p) = if p ^ l ∣ N + 1 then 1 else 0 := by
  have hpos : 0 < p ^ l := pow_pos hp.out.pos l
  have hlt : p ^ l - 1 < p ^ l := by omega
  have hw := Nat.div_add_mod (N + 1) (p ^ l)
  have hr := Nat.mod_lt (N + 1) hpos
  by_cases hd : p ^ l ∣ N + 1
  · rw [if_pos hd]
    obtain ⟨q, hq⟩ := hd
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h
        simp at hq
      · exact h
    have e : N = p ^ l * (q - 1) + (p ^ l - 1) := by
      have h1 : p ^ l * q = p ^ l * (q - 1) + p ^ l := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega]
        rw [mul_add, mul_one]
      omega
    rw [e, choose_prime_pow _ _ _ _ hlt, Nat.choose_self]
    simp
  · rw [if_neg hd]
    have h0 : 0 < (N + 1) % p ^ l := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
    obtain ⟨q, r, hqr, hr0, hrl⟩ : ∃ q r, N = p ^ l * q + (r - 1) ∧ 0 < r ∧ r < p ^ l :=
      ⟨(N + 1) / p ^ l, (N + 1) % p ^ l, by omega, h0, hr⟩
    rw [hqr, choose_prime_pow _ _ _ _ hlt, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- C(N, p^k) ≡ ⌊N / p^k⌋ modulo p: the binomial reads off the digit of N at p^k. -/
theorem choose_pow_digit {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    ∀ N : ℕ, ((N.choose (p ^ k) : ℕ) : ZMod p) = ((N / p ^ k : ℕ) : ZMod p) := by
  have hpos : 0 < p ^ k := pow_pos hp.out.pos k
  have hs : p ^ k - 1 + 1 = p ^ k := Nat.sub_add_cancel hpos
  intro N
  induction N with
  | zero => rw [Nat.choose_eq_zero_of_lt hpos, Nat.zero_div]
  | succ N ih =>
    have h1 := Nat.choose_succ_succ' N (p ^ k - 1)
    rw [hs] at h1
    rw [h1, Nat.cast_add, ih, choose_pred_pow, Nat.succ_div, Nat.cast_add]
    split_ifs <;> simp [add_comm]
end CC2.WeakOR
