import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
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
import CC2.Goal
import CC2.Intervals
import CC2.Model
import CC2.Repair
namespace CC2.GateBound.Growth.Intervals
variable {n s d k L : ℕ}

theorem penalty (hd : 0 < d) (hk : 3*k ≤ d) :
    (2*d+3)^k ≤ 2*(2*d)^k := by
  have aux (j : ℕ) (hj : 3*j ≤ d) :
      (2*d-3*j)*(2*d+3)^j ≤ 2*d*(2*d)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : (2*d-3*(j+1))*(2*d+3) ≤ (2*d-3*j)*(2*d) := by
        have e : 2*d-3*(j+1)+3 = 2*d-3*j := by omega
        rw [← e]; nlinarith [Nat.sub_le (2*d) (3*(j+1))]
      rw [pow_succ',pow_succ,← mul_assoc,← mul_assoc]
      apply (Nat.mul_le_mul_right _ h).trans
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (ih (by omega))
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← mul_assoc,mul_comm d 2]
  exact (Nat.mul_le_mul_right _ (show d ≤ 2*d-3*k by omega)).trans (aux k hk)

def budget (L : ℕ) := 4096*(L+1)^4

theorem room (hk : k ≤ L) :
    2*overhead (3*(L+1)) (6*L+8) k ≤ budget L * 2^k := by
  unfold overhead budget
  have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have h := used_eq (3*(L+1)) (6*L+8) k
  have he := Nat.mul_le_mul_left (3*(L+1)) hk
  nlinarith only [hp,h,he,Nat.mul_le_mul_left (L^2) hp,Nat.mul_le_mul_left L hp,
    Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4*2^k),
    Nat.zero_le (L^3*2^k),Nat.zero_le (L^2*2^k),Nat.zero_le (L*2^k)]

theorem window (lo : 2^L ≤ n) (hi : n < 2^(L+1)) (hl : 13 ≤ L) :
    ∃ k ≤ L, 2*overhead (3*(L+1)) (6*L+8) k ≤ n ∧ 2^(L-k) ≤ 2*budget L := by
  have stop : n < budget L * 2^(L+1) :=
    hi.trans_le (Nat.le_mul_of_pos_left _ (by unfold budget; positivity))
  have ex : ∃ k, n < budget L * 2^(k+1) := ⟨L,stop⟩
  let k := Nat.find ex
  have hk : k ≤ L := Nat.find_min' ex stop
  refine ⟨k,hk,?_,?_⟩
  · cases e : k with
    | zero =>
      apply le_trans _ lo
      simp only [overhead,used,pow_zero]
      clear lo hi stop ex k hk e
      induction L,hl using Nat.le_induction with
      | base => decide
      | succ i _ ih => rw [pow_succ]; omega
    | succ j =>
      apply (room (show j+1 ≤ L by omega)).trans
      exact le_of_not_gt (Nat.find_min ex (show j < k by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  rw [← pow_add,Nat.sub_add_cancel hk,mul_comm 2, mul_assoc,← pow_succ']
  exact lo.trans (Nat.find_spec ex).le

/-- The arithmetic needs only this range of finite interval estimates.
It applies unchanged to an effective input length after paying for constraints. -/
def Estimates (n s : ℕ) :=
  ∀ (k : ℕ), k ≤ Nat.log 2 n →
    1+(s*2)^2 ≤ 2^(6*Nat.log 2 n+8) →
    let d := 3*(Nat.log 2 n+1)
    let a := 6*Nat.log 2 n+8
    n ≤ used d a k + ((8*a+10)*(2^k+1)+5*((2*d+3)^k*(s*d)/(3*d)^k))

theorem estimates (C : Fin s → MOD6 n) (hc : ComputesAND C) : Estimates n s := by
  intro k _ h
  exact Repair.interval_bound (by omega : 2 ≤ 3*(Nat.log 2 n+1)) C hc h k

theorem main_step_of_estimates (hc : Estimates n s) (hL : L = Nat.log 2 n)
    (hs : s ≤ n^3) (lo : 2^L ≤ n) (hi : n < 2^(L+1)) (hl : 13 ≤ L) :
    ∃ k ≤ L, n*3^k < 20*(s*(3*(L+1)))*2^k ∧ 2^(L-k) ≤ 2*budget L := by
  obtain ⟨k,hk,hr,ht⟩ := window lo hi hl
  let d := 3*(L+1)
  have hd : 2 ≤ d := by unfold d; omega
  have hw : 1+(s*2)^2 ≤ 2^(6*L+8) := by
    have hh : s*2 < 2^((L+1)*3+1) := by
      rw [pow_succ,pow_mul]
      exact Nat.mul_lt_mul_of_pos_right (hs.trans_lt (Nat.pow_lt_pow_left hi (by decide))) (by decide)
    rw [add_comm,show 6*L+8 = ((L+1)*3+1)*2 by omega,pow_mul]
    exact Nat.succ_le_of_lt (Nat.pow_lt_pow_left hh (by decide))
  have h : n ≤ used d (6*L+8) k + ((8*(6*L+8)+10)*(2^k+1)+5*((2*d+3)^k*(s*d)/(3*d)^k)) := by
    subst L; exact hc k hk hw
  change 2*overhead d (6*L+8) k ≤ n at hr
  unfold overhead at hr
  have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have he : (8*(6*L+8)+10)*(2^k+1) < 2*(16*(6*L+8+4)*2^k+1) := by
    nlinarith only [hp,Nat.mul_le_mul_left L hp,Nat.zero_le L]
  have hu : n < 10*((2*d+3)^k*(s*d)/(3*d)^k) := by omega
  refine ⟨k,hk,?_,ht⟩
  apply Nat.lt_of_mul_lt_mul_right (a := d^k)
  calc
    _ = n*(3*d)^k := by rw [mul_pow 3 d,mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_right hu (show 0 < (3*d)^k by positivity)
    _ ≤ 10*((2*d+3)^k*(s*d)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right (s*d)
      (penalty (show 0 < d by omega) (show 3*k ≤ d by unfold d; omega)))
    _ = _ := by change _ = 20*(s*d)*2^k*d^k; rw [mul_pow]; ring

theorem remainder (m : ℕ) : (3^m)^5 ≤ (2^m)^5*(2^m)^3 := by
  rw [← pow_add,← pow_mul,← pow_mul,mul_comm m 5,mul_comm m 8,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem combine (hk : k ≤ L) (lo : 2^L ≤ n)
    (hu : n*3^k < 20*(s*(3*(L+1)))*2^k) (ht : 2^(L-k) ≤ 2*budget L) :
    (3^L)^5 < 2^70*(L+1)^17*s^5 := by
  let m := L-k
  have he : k+m = L := Nat.add_sub_of_le hk
  have h : 2^m*3^k < 20*(s*(3*(L+1))) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^k)
    rw [mul_right_comm,← pow_add,mul_comm,show m+k = L by omega,mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lo) hu
  have hh : 0 < 2*budget L := by unfold budget; positivity
  calc
    _ = (3^k)^5*(3^m)^5 := by rw [← mul_pow,← pow_add,he]
    _ ≤ _ := Nat.mul_le_mul_left _ (remainder m)
    _ = (2^m*3^k)^5*(2^m)^3 := by ring
    _ < _ := Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0))
      (Nat.pow_le_pow_left ht 3) (Nat.pow_pos hh)
    _ = (60^5*8192^3)*((L+1)^17*s^5) := by unfold budget; ring
    _ ≤ _ := by rw [mul_assoc (2^70)]; exact Nat.mul_le_mul_right _ (by decide : 60^5*8192^3 ≤ 2^70)

theorem near_of_estimates (hn : 0 < n) (sp : 0 < s) (hc : Estimates n s) :
    (3^(Nat.log 2 n))^5 < 2^70*(Nat.log 2 n+1)^17*s^5 := by
  let L := Nat.log 2 n
  have lo : 2^L ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hi : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  by_cases hl : 13 ≤ L
  · by_cases hs : s ≤ n^3
    · obtain ⟨k,hk,h,ht⟩ := main_step_of_estimates hc rfl hs lo hi hl
      exact combine hk lo h ht
    have h : 3^L < s := by
      apply lt_of_le_of_lt _ (lt_of_not_ge hs)
      apply le_trans _ (Nat.pow_le_pow_left lo 3)
      rw [← pow_mul,mul_comm L,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))
  change (3^L)^5 < 2^70*(L+1)^17*s^5
  by_cases hl' : L ≤ 8
  · calc
      _ ≤ (3^8)^5 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hl') _
      _ < 2^70 := by decide
      _ ≤ _ := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ (3^12)^5 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (show L ≤ 12 by omega)) _
    _ < 2^70*10^17 := by decide
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 10 ≤ L+1 by omega) 17)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))

/-- Every positive input length. L is the floor of the binary logarithm. -/
theorem near_power (C : Fin s → MOD6 n) (hn : 0 < n) (hc : ComputesAND C) :
    (3^(Nat.log 2 n))^5 < 2^70*(Nat.log 2 n+1)^17*s^5 := by
  have sp : 0 < s := by
    by_contra! h0
    have e : s = 0 := by omega
    subst s
    obtain ⟨b,S,hS⟩ := hc
    have hx := (hS (fun _ => true)).mpr (fun _ => rfl)
    have hy := hS (fun _ => false)
    simp at hx hy
    exact hy.mp hx ⟨0,hn⟩
  exact near_of_estimates hn sp (estimates C hc)
end CC2.GateBound.Growth.Intervals
