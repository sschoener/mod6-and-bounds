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
import CC2.CompositeBound
import CC2.CompositeChannels
import CC2.CompositeModel
import CC2.CompositeRounds
import CC2.CompositeZeros
import CC2.Degree
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
open CC2.GateBound
variable {q n s k L : ℕ}

def dd (L : ℕ) := 3*(L+1)
def aa (q L : ℕ) := (q-1)*(3*L+4)
def cc (q L : ℕ) := 2*(q-1)^2*(aa q L + q)
/-- The polynomial allowance for the width of all rounds. -/
def BB (q L : ℕ) := 2*(cc q L*((dd L)^3+8) + dd L*L + 2)
/-- The polynomial loss in the final bound. -/
def KK (q L : ℕ) := 64*BB q L*(q-1)^2*dd L

theorem used_closed (q d a k : ℕ) :
    used q d a k + 2*(q-1)^2*(a+q)*d^3 = 2*(q-1)^2*(a+q)*d^3*2^k + d*k := by
  induction k with
  | zero => simp [used]
  | succ k ih =>
    have e : d*roundWidth q d a k = 2*(q-1)^2*(a+q)*d^3*2^k + d := by unfold roundWidth; ring
    have e2 : 2*(q-1)^2*(a+q)*d^3*2^(k+1) = 2*(2*(q-1)^2*(a+q)*d^3*2^k) := by ring
    rw [used,e,e2]
    nlinarith only [ih]

theorem room (hk : k ≤ L) :
    2*(used q (dd L) (aa q L) k + 2*(2*(q-1)^2*((aa q L+q)*(2^k*4))+1)) ≤ BB q L * 2^k := by
  have hu := used_closed q (dd L) (aa q L) k
  have hp : 1 ≤ 2^k := Nat.one_le_two_pow
  have h1 : dd L * k ≤ dd L * L * 2^k :=
    (Nat.mul_le_mul_left _ hk).trans (Nat.le_mul_of_pos_right _ hp)
  have e : 2*(q-1)^2*((aa q L+q)*(2^k*4)) = 4*(cc q L*2^k) := by unfold cc; ring
  have e2 : 2*(q-1)^2*(aa q L+q)*(dd L)^3 = cc q L*(dd L)^3 := by unfold cc; ring
  unfold BB
  rw [e2] at hu
  rw [e]
  nlinarith only [hu,h1,hp,Nat.zero_le (cc q L*(dd L)^3)]

theorem window (lo : 2^L ≤ n) (hi : n < 2^(L+1)) (hB : BB q L ≤ 2^L) :
    ∃ k ≤ L, 2*(used q (dd L) (aa q L) k + 2*(2*(q-1)^2*((aa q L+q)*(2^k*4))+1)) ≤ n ∧
      2^(L-k) ≤ 2*BB q L := by
  have hpos : 0 < BB q L := by unfold BB; omega
  have stop : n < BB q L * 2^(L+1) := hi.trans_le (Nat.le_mul_of_pos_left _ hpos)
  have ex : ∃ k, n < BB q L * 2^(k+1) := ⟨L,stop⟩
  let k := Nat.find ex
  have hk : k ≤ L := Nat.find_min' ex stop
  refine ⟨k,hk,?_,?_⟩
  · cases e : k with
    | zero =>
      have := room (q := q) (Nat.zero_le L)
      simp only [pow_zero,mul_one] at this
      exact this.trans (hB.trans lo)
    | succ j =>
      apply (room (show j+1 ≤ L by omega)).trans
      exact le_of_not_gt (Nat.find_min ex (show j < k by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  rw [← pow_add,Nat.sub_add_cancel hk,mul_comm 2, mul_assoc,← pow_succ']
  exact lo.trans (Nat.find_spec ex).le

theorem penalty_q {D : ℕ} (hD : 0 < D) (hk : 2*q*k ≤ D) : (D+q)^k ≤ 2*D^k := by
  have aux (j : ℕ) (hj : q*j ≤ D) : (D-q*j)*(D+q)^j ≤ D*D^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : q*(j+1) = q*j+q := by ring
      have h : (D-q*(j+1))*(D+q) ≤ (D-q*j)*D := by
        have e : D-q*(j+1)+q = D-q*j := by omega
        rw [← e]; nlinarith [Nat.sub_le D (q*(j+1))]
      rw [pow_succ',pow_succ,← mul_assoc,← mul_assoc]
      apply (Nat.mul_le_mul_right _ h).trans
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (ih (by omega))
  have e2 : 2*q*k = 2*(q*k) := by ring
  have hq : q*k ≤ D := by omega
  apply Nat.le_of_mul_le_mul_left _ hD
  calc D*(D+q)^k ≤ (2*(D-q*k))*(D+q)^k := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((D-q*k)*(D+q)^k) := by ring
    _ ≤ 2*(D*D^k) := Nat.mul_le_mul_left _ (aux k hq)
    _ = D*(2*D^k) := by ring

theorem size_bits (hs : s ≤ n^3) (hi : n < 2^(L+1)) (hq : 2 ≤ q) :
    1+(s*2)^(q-1) ≤ 2^aa q L := by
  have he : s*2 < 2^(3*L+4) := by
    have h3 : n^3 < 2^(3*L+3) := by
      rw [show 3*L+3 = (L+1)*3 by ring,pow_mul]; exact Nat.pow_lt_pow_left hi (by decide)
    rw [show 3*L+4 = (3*L+3)+1 by ring, pow_succ]; omega
  have hp := Nat.pow_lt_pow_left he (show q-1 ≠ 0 by omega)
  rw [← pow_mul,show (3*L+4)*(q-1) = aa q L by unfold aa; ring] at hp
  omega
variable [Fact q.Prime]

/-- The main step: with the chosen parameters, n·qᵏ < 32(q−1)²·s·d·(q−1)ᵏ. -/
theorem main_step (h2 : q ≠ 2) (A : Fin s → Fin n → Bit) (B : Fin s → Fin n → ZMod q)
    (p : Fin s → Bit → ZMod q → Bit) (v : Fin s → Bit → ZMod q → ZMod q)
    (iso : Isolates (origin n) (pSum A B p) (qSum A B v))
    (hL : L = Nat.log 2 n) (hs : s ≤ n^3) (lo : 2^L ≤ n) (hi : n < 2^(L+1))
    (hB : BB q L ≤ 2^L) :
    ∃ k ≤ L, n*q^k < 32*(q-1)^2*(s*dd L)*(q-1)^k ∧ 2^(L-k) ≤ 2*BB q L := by
  have hq3 := three_le h2
  obtain ⟨k,hk,hr,ht⟩ := window lo hi hB
  set d := dd L with hd'
  have hd : 2 ≤ d := by rw [hd']; unfold dd; omega
  have h := finite_bound_q h2 hd A B p v iso (size_bits hs hi (by omega)) k
  generalize hX : (((q-1)*d+q)^k*(s*d))/(q*d)^k = X at h
  have hu : n < 16*(q-1)^2*X := by linarith
  have hD : 0 < (q-1)*d := Nat.mul_pos (by omega) (by omega)
  have hpen : ((q-1)*d+q)^k ≤ 2*((q-1)*d)^k :=
    penalty_q hD (by
      rw [hd']; unfold dd
      obtain ⟨r,rfl⟩ : ∃ r, q = r+3 := ⟨q-3,by omega⟩
      rw [show r+3-1 = r+2 by omega]
      nlinarith [Nat.mul_le_mul_left (2*(r+3)) hk])
  refine ⟨k,hk,?_,ht⟩
  apply Nat.lt_of_mul_lt_mul_right (a := d^k)
  have hX' : X*(q*d)^k ≤ ((q-1)*d+q)^k*(s*d) := by rw [← hX]; exact Nat.div_mul_le_self _ _
  calc n*q^k*d^k = n*(q*d)^k := by rw [mul_pow,mul_assoc]
    _ < 16*(q-1)^2*X*(q*d)^k := Nat.mul_lt_mul_of_pos_right hu (by positivity)
    _ = 16*(q-1)^2*(X*(q*d)^k) := by ring
    _ ≤ 16*(q-1)^2*(((q-1)*d+q)^k*(s*d)) := Nat.mul_le_mul_left _ hX'
    _ ≤ 16*(q-1)^2*((2*((q-1)*d)^k)*(s*d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpen)
    _ = 32*(q-1)^2*(s*dd L)*(q-1)^k*d^k := by rw [mul_pow]; ring

omit [Fact q.Prime] in
theorem combine (hq : 3 ≤ q) (hk : k ≤ L) (lo : 2^L ≤ n)
    (hu : n*q^k < 32*(q-1)^2*(s*dd L)*(q-1)^k) (ht : 2^(L-k) ≤ 2*BB q L) :
    (2*q)^L < KK q L*(q-1)^L*s := by
  let m := L-k
  have he : k+m = L := Nat.add_sub_of_le hk
  have hqm : q^m ≤ 2^m*(q-1)^m := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have h1 : 2^L*q^k < 32*(q-1)^2*(s*dd L)*(q-1)^k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ lo) hu
  calc (2*q)^L = 2^L*q^k*q^m := by rw [mul_pow,← he,pow_add q]; ring
    _ < 32*(q-1)^2*(s*dd L)*(q-1)^k*q^m :=
      Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ ≤ 32*(q-1)^2*(s*dd L)*(q-1)^k*(2^m*(q-1)^m) := Nat.mul_le_mul_left _ hqm
    _ ≤ 32*(q-1)^2*(s*dd L)*(q-1)^k*(2*BB q L*(q-1)^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = KK q L*((q-1)^k*(q-1)^m)*s := by unfold KK; ring
    _ = KK q L*(q-1)^L*s := by rw [← pow_add,he]

/-- **Gate bound for isolating channels.** -/
theorem channel_bound (h2 : q ≠ 2) (A : Fin s → Fin n → Bit) (B : Fin s → Fin n → ZMod q)
    (p : Fin s → Bit → ZMod q → Bit) (v : Fin s → Bit → ZMod q → ZMod q)
    (iso : Isolates (origin n) (pSum A B p) (qSum A B v))
    (hB : BB q (Nat.log 2 n) ≤ 2^(Nat.log 2 n)) :
    (2*q)^(Nat.log 2 n) < KK q (Nat.log 2 n)*(q-1)^(Nat.log 2 n)*s := by
  have hq3 := three_le h2
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [Nat.log_zero_right, pow_zero] at hB
    unfold BB at hB; omega
  set L := Nat.log 2 n with hL
  have lo : 2^L ≤ n := Nat.pow_log_le_self _ hn
  have hi : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  by_cases hs : s ≤ n^3
  · obtain ⟨k,hk,hu,ht⟩ := main_step h2 A B p v iso hL hs lo hi hB
    exact combine hq3 hk lo hu ht
  push_neg at hs
  have hK : 1 ≤ KK q L := by
    unfold KK
    have h1 : 0 < BB q L := by unfold BB; omega
    have h2 : 0 < (q-1)^2 := pow_pos (by omega) 2
    have h3 : 0 < dd L := by unfold dd; omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h2) h3
  calc (2*q)^L ≤ (3*(q-1))^L := Nat.pow_le_pow_left (by omega) _
    _ = 3^L*(q-1)^L := mul_pow _ _ _
    _ < s*(q-1)^L := by
      apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) L)
      calc 3^L ≤ (2^L)^3 := by rw [← pow_mul,mul_comm,pow_mul]; exact Nat.pow_le_pow_left (by decide) _
        _ ≤ n^3 := Nat.pow_le_pow_left lo 3
        _ < s := hs
    _ ≤ KK q L*(q-1)^L*s := by
      rw [mul_comm s,mul_assoc]; exact Nat.le_mul_of_pos_left _ hK

/-- **Gate bound for MOD(2q) circuits.** Let q be an odd prime and L = ⌊log₂ n⌋, with the
polynomial allowance BB(q,L) ≤ 2ᴸ. Every depth-two MOD(2q) circuit computing AND on n inputs with
s bottom gates satisfies (2q)ᴸ < KK(q,L)·(q−1)ᴸ·s. -/
theorem gate_bound (h2 : q ≠ 2) (C : Fin s → Gate (2*q) n) (hC : ComputesAND C)
    (hB : BB q (Nat.log 2 n) ≤ 2^(Nat.log 2 n)) :
    (2*q)^(Nat.log 2 n) < KK q (Nat.log 2 n)*(q-1)^(Nat.log 2 n)*s := by
  obtain ⟨A,B,p,v,iso⟩ := channels_of_and (coprime_two h2) C hC
  exact channel_bound h2 A B p v iso hB
end CC2.Composite
end
