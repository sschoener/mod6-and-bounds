import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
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
import CC2.Degree
import CC2.Direct.Gate
import CC2.Direct.Recycle
import CC2.Family
import CC2.FoldedVolume
import CC2.GateBound
import CC2.Goal
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.Direct.Recycle
open GateBound GateBound.Growth GateBound.Growth.Intervals Paired Reduced
variable {s n k a j : ℕ}

private def major (a j : ℕ) :=
  (20*(a+j)+189)*(j^2+11*j+23)*(j^2+11*j+29)

private theorem major_le (a j : ℕ) :
    major a j ≤ 648*(24*a+120)*2^(j+1) := by
  by_cases h : j < 3
  · interval_cases j <;> unfold major <;> ring_nf <;> omega
  push_neg at h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => unfold major; ring_nf; omega
  | succ t ih =>
    rw [← Nat.add_assoc,pow_succ,← mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right 2 (ih (by omega)))
    unfold major
    ring_nf
    omega

private theorem capacity (a i j : ℕ) :
    Reduced.length (a+j) i (Compact.arity j-1) ≤ 3*((8*a+40)*2^(i+(j+1))) := by
  have h : 6*(Compact.arity j-1) ≤ j^2+11*j+23 := by
    rw [show j^2+11*j+23 = (j+2)*(j+9)+5 by ring]
    unfold Compact.arity; omega
  have h' := Nat.mul_le_mul h (Nat.add_le_add_right h 6)
  have he := major_le a j
  unfold major at he
  rw [pow_add]
  nlinarith only [Reduced.length_le (a+j) i (Compact.arity j-1),
    Nat.mul_le_mul_left ((20*(a+j)+189)*2^i) h',Nat.mul_le_mul_left (2^i) he]

private def tab (a k j : ℕ) := Recycle.budget Compact.arity
  (fun t => Reduced.length (a+t) (k-(t+1)) (Compact.arity t-1))
  ⟨16,16*((8*a+17)*2^k+11),9⟩ j

private theorem arity (j : ℕ) : 4 ≤ Compact.arity j := by
  have : 18 ≤ (j+2)*(j+9) := by nlinarith
  unfold Compact.arity; omega

private theorem spaceStep {d D R u B U W : ℕ} (hd : 4 ≤ d)
    (hu : u ≤ 3*B) (ht : u+U ≤ W)
    (h : 3*R + 2*D*(U+u) ≤ D*(3*B+2*W)) :
    3*reserve D R d u + 2*(6*(d-1)*D)*U ≤ (6*(d-1)*D)*(3*B+2*W) := by
  unfold reserve
  rcases max_choice (6*(d-1)*D*u) (3*d*D*u+6*(d-1)*R) with e|e
  · rw [e]
    nlinarith only [Nat.mul_le_mul_left (6*(d-1)*D) hu,Nat.mul_le_mul_left (12*(d-1)*D) ht]
  rw [e]
  have hw : 9*d ≤ 12*(d-1) := by omega
  nlinarith only [Nat.mul_le_mul_left (6*(d-1)) h,Nat.mul_le_mul_right (D*u) hw]

private theorem prefixWidth (a k j : ℕ) (hj : j ≤ k) :
    width a (k-j) j ≤ width a k 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have h := ih (by omega)
    rw [show k-j = k-(j+1)+1 by omega,width] at h
    exact (Nat.le_add_right _ _).trans h

private theorem spaceInv (a k j : ℕ) (hj : j ≤ k) :
    let b := tab a k j
    3*b.space + 2*b.scale*width a (k-j) j ≤ b.scale*(3*((8*a+40)*2^k)+2*width a k 0) := by
  induction j with
  | zero =>
    simp only [tab,Recycle.budget,Nat.sub_zero]
    nlinarith only [show 1 ≤ 2^k from Nat.one_le_pow _ _ (by decide)]
  | succ j ih =>
    have h := ih (by omega)
    have hw := prefixWidth a k j (by omega)
    dsimp only at h
    rw [show k-j = k-(j+1)+1 by omega,width] at h hw
    rw [Nat.add_comm] at hw
    have hu := capacity a (k-(j+1)) j
    rw [Nat.sub_add_cancel hj] at hu
    exact spaceStep (arity j) hu hw h

private theorem priceInv (a k j : ℕ) :
    let b := tab a k j
    4*3^j*(j+8)*b.price ≤ 9*b.scale*(j+2)*2^j := by
  induction j with
  | zero => simp only [tab,Recycle.budget]; decide
  | succ j ih =>
    let d := Compact.arity j
    have hd : (j+2)*(j+9) ≤ 6*(d-1) := by unfold d Compact.arity; omega
    have he : d = (d-1)+1 := by unfold d; have := arity j; omega
    have hw : d*((j+2)*(j+9)) ≤ (d-1)*((j+3)*(j+8)) := by
      nlinarith only [hd,congrArg (fun x => x*((j+2)*(j+9))) he]
    dsimp only at ih
    let b := tab a k j
    change 4*3^j*(j+8)*b.price ≤ 9*b.scale*(j+2)*2^j at ih
    change 4*3^(j+1)*(j+1+8)*(4*d*b.price) ≤ 9*(6*(d-1)*b.scale)*(j+1+2)*2^(j+1)
    rw [pow_succ,pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < j+8)
    nlinarith only [Nat.mul_le_mul_right (12*d*(j+9)) ih,
      Nat.mul_le_mul_right (108*b.scale*2^j) hw]

private theorem positive (a k j : ℕ) : 0 < (tab a k j).scale := by
  induction j with
  | zero => exact Nat.succ_pos _
  | succ j ih =>
    have : 0 < Compact.arity j-1 := by have := arity j; omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) this) ih

private theorem fixed (C : Fin s → MOD6 n) (hc : ComputesAND C)
    (ha : 1 ≤ a) (k : ℕ) (hs : s ≤ 2^(a+k-1)) :
    12*n*3^k ≤ 4*(3*((8*a+40)*2^k)+2*width a k 0)*3^k + 27*2^k*((k+2)*s) := by
  have hh := iterate 4 ha hs Compact.arity (fun i _ => le_trans (by decide) (arity i))
    (fun t => Reduced.length (a+t) (k-(t+1)) (Compact.arity t-1)) (fun _ _ => le_rfl)
    ⟨16,16*((8*a+17)*2^k+11),9⟩ (by
      intro m w C hc f hf hz
      exact FoldedVolume.finish C hc ha (hs.trans (by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))) hf hz) (le_refl k)
  dsimp only at hh
  rw [Nat.sub_self] at hh
  have hb := hh.root C hc
  change (tab a k k).scale*n ≤ (tab a k k).space + (tab a k k).price*(s*(4+k+4)) at hb
  have hw := spaceInv a k k le_rfl
  simp only [Nat.sub_self,width,mul_zero,add_zero] at hw
  have hp := priceInv a k k
  dsimp only at hp
  apply Nat.le_of_mul_le_mul_left _ (positive a k k)
  nlinarith only [Nat.mul_le_mul_left (12*3^k) hb,
    Nat.mul_le_mul_right (4*3^k) hw,Nat.mul_le_mul_right (3*s) hp]

private theorem costBound (k : ℕ) :
    3*((8*Scale.allowance k+40)*2^k)+2*width (Scale.allowance k) k 0 ≤
      3*(30*(k+31)*2^k) := by
  cases k with
  | zero => decide +kernel
  | succ k =>
    cases k with
    | zero => decide +kernel
    | succ k =>
      let a := Scale.allowance (k+2)
      have hw := width_le a k 2
      simp only [P,Reduced.R] at hw
      have h₀ := Reduced.length_le (a+0) (k+1) (Compact.arity 0-1)
      have h₁ := Reduced.length_le (a+1) k (Compact.arity 1-1)
      have ha : 5*a ≤ 3*(k+2)+40 := by unfold a Scale.allowance; omega
      change 3*((8*a+40)*2^(k+2))+2*width a (k+2) 0 ≤ _
      rw [width,width,pow_succ,pow_succ]
      rw [pow_succ] at h₀
      norm_num [Compact.arity] at h₀ h₁ hw ⊢
      nlinarith only [hw,h₀,h₁,Nat.mul_le_mul_right (2^k) ha,Nat.zero_le (k*2^k),Nat.zero_le (2^k)]

private theorem tailPower (m : ℕ) (h : 11 ≤ m) : 7*(3^m)^5 ≤ 4*((2^m)^5*(2^m)^3) := by
  induction m,h using Nat.le_induction with
  | base => decide +kernel
  | succ i _ ih =>
    rw [pow_succ 3,pow_succ 2,mul_pow,mul_pow,mul_pow]
    nlinarith only [ih,Nat.zero_le ((2^i)^5*(2^i)^3)]

private theorem finishScale {m A B y : ℕ} (hm : 11 ≤ m)
    (lo : 2^(k+m) ≤ n) (hi : n < y*(k+32)*2^k)
    (h : A*n*3^k < B*(s*(k+32))*2^k)
    (price : 4*B^5*y^3 ≤ 7*A^5*2^28) :
    (3^(k+m))^5 < 2^28*(k+32)^8*s^5 := by
  have hh : A*(2^m*3^k) < B*(s*(k+32)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^k)
    rw [show A*(2^m*3^k)*2^k = A*2^(k+m)*3^k by rw [pow_add]; ring]
    exact lt_of_le_of_lt (by gcongr) h
  have hd : 2^m ≤ y*(k+32) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
    rw [← pow_add,add_comm m]
    exact lo.trans hi.le
  have hy : 0 < y*(k+32) := lt_of_lt_of_le (by positivity) hd
  apply Nat.lt_of_mul_lt_mul_left (a := 7*A^5)
  calc
    _ = A^5*(3^k)^5*(7*(3^m)^5) := by rw [pow_add]; ring
    _ ≤ A^5*(3^k)^5*(4*((2^m)^5*(2^m)^3)) :=
      Nat.mul_le_mul_left _ (tailPower m hm)
    _ = (A*(2^m*3^k))^5*(4*(2^m)^3) := by ring
    _ < (B*(s*(k+32)))^5*(4*(y*(k+32))^3) :=
      Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left hh (by decide))
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd 3)) (by positivity)
    _ = 4*B^5*y^3*((k+32)^8*s^5) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ price).trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem near_power (C : Fin s → MOD6 n) (hn : 0 < n) (hc : ComputesAND C) :
    let L := Nat.log 2 n
    (3^L)^5 < 2^28*(L+21)^8*s^5 := by
  let L := Nat.log 2 n
  have lo : 2^L ≤ n := Nat.pow_log_le_self _ hn.ne'
  have sp : 0 < s := by
    by_contra! h0
    have hh := Direct.Scale.fraction C hn hc
    simp [show s = 0 by omega] at hh
  by_cases hl : L < 12
  · by_cases h : L < 8
    · exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : L ≤ 7)) 5).trans_lt
        ((by decide +kernel : (3^7)^5 < 2^28*21^8*1^5).trans_le (by gcongr _ * ?_ ^ _ * ?_ ^ _ <;> omega))
    have h8 := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ L)).trans lo
    have hs : 20 ≤ s := by
      apply le_of_not_gt; intro h0
      have h' := Halves.basic C hc (by decide : 1 ≤ 6) 0 (by change s ≤ 32; omega)
      simp [Reduced.width] at h'
      omega
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : L ≤ 11)) 5).trans_lt
      ((by decide +kernel : (3^11)^5 < 2^28*29^8*20^5).trans_le (by gcongr _ * ?_ ^ _ * ?_ ^ _; omega))
  have ex : ∃ k, n < 128*(k+32)*2^k :=
    ⟨n,(Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_left _ (by positivity))⟩
  let k := Nat.find ex
  have ht : n < 128*(k+32)*2^k := Nat.find_spec ex
  have hr : 64*(k+31)*2^k ≤ n := by
    cases he : k with
    | zero => exact le_trans (by decide : 1984 ≤ 2^12) ((Nat.pow_le_pow_right (by decide) (le_of_not_gt hl)).trans lo)
    | succ i =>
      have h := le_of_not_gt (Nat.find_min ex (show i < Nat.find ex by change i < k; omega))
      rw [pow_succ]
      exact le_trans (le_of_eq (by ring)) h

  have hk : 2^(k+11) ≤ n := by
    rw [pow_add,mul_comm]
    by_cases h : k = 0
    · rw [h]; simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ L)).trans lo
    exact (Nat.mul_le_mul_right _ (by omega : 2^11 ≤ 64*(k+31))).trans hr
  have hL : k+11 ≤ L := Nat.le_log_of_pow_le (by decide) hk
  let m := L-k
  have he : k+m = L := Nat.add_sub_of_le (by omega)
  have hm : 11 ≤ m := by omega
  rw [← he] at lo
  apply lt_of_lt_of_le _ (show 2^28*(k+32)^8*s^5 ≤ 2^28*(L+21)^8*s^5 by gcongr _ * ?_ ^ _ * _; omega)
  change (3^L)^5 < _
  rw [← he]
  by_cases hs : s ≤ 2^(Scale.allowance k+k-1)
  swap
  · have hb : 64*3^k ≤ 2^(Scale.allowance k+k-1) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm k,pow_mul 3]
      refine (Nat.mul_le_mul_left (64^5) (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) k)).trans ?_
      rw [show (64:ℕ)^5 = 2^30 by decide,← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide); unfold Scale.allowance; omega

    apply finishScale (A := 1) (B := 2) hm lo ht _ (by decide +kernel)
    have hbig := hb.trans_lt (lt_of_not_ge hs)
    rw [one_mul]
    calc
      _ ≤ (128*(k+32)*2^k)*3^k := Nat.mul_le_mul_right _ ht.le
      _ = 2*((64*3^k)*(k+32))*2^k := by ring
      _ < _ := by gcongr
  have hf := fixed C hc (by unfold Scale.allowance; omega : 1 ≤ Scale.allowance k) k hs
  have main : 4*n*3^k ≤ 4*(30*(k+31)*2^k)*3^k + 9*2^k*((k+2)*s) := by
    nlinarith only [hf,Nat.mul_le_mul_right (3^k) (costBound k)]
  have step (x y : ℕ) (hx : 30 < x) (low : x*(k+31)*2^k ≤ n)
      (high : n < y*(k+32)*2^k)
      (price : 4*(9*x)^5*y^3 ≤ 7*(4*(x-30))^5*2^28) :
      (3^(k+m))^5 < 2^28*(k+32)^8*s^5 := by
    apply finishScale hm lo high _ price
    nlinarith only [Nat.mul_le_mul_left x main,Nat.mul_le_mul_right (3^k) low,
      congrArg (fun z => z*n*3^k) (Nat.sub_add_cancel hx.le),show 0 < x*s*2^k by positivity]
  by_cases h70 : n < 70*(k+31)*2^k
  · exact step 64 70 (by decide) hr (h70.trans_le (by gcongr; omega)) (by decide +kernel)
  by_cases h79 : n < 79*(k+31)*2^k
  · exact step 70 79 (by decide) (le_of_not_gt h70) (h79.trans_le (by gcongr; omega)) (by decide +kernel)
  by_cases h90 : n < 90*(k+31)*2^k
  · exact step 79 90 (by decide) (le_of_not_gt h79) (h90.trans_le (by gcongr; omega)) (by decide +kernel)
  by_cases h102 : n < 102*(k+31)*2^k
  · exact step 90 102 (by decide) (le_of_not_gt h90) (h102.trans_le (by gcongr; omega)) (by decide +kernel)
  by_cases h112 : n < 112*(k+31)*2^k
  · exact step 102 112 (by decide) (le_of_not_gt h102) (h112.trans_le (by gcongr; omega)) (by decide +kernel)
  by_cases h119 : n < 119*(k+31)*2^k
  · exact step 112 119 (by decide) (le_of_not_gt h112) (h119.trans_le (by gcongr; omega)) (by decide +kernel)
  by_cases h123 : n < 123*(k+31)*2^k
  · exact step 119 123 (by decide) (le_of_not_gt h119) (h123.trans_le (by gcongr; omega)) (by decide +kernel)
  by_cases h126 : n < 126*(k+31)*2^k
  · exact step 123 126 (by decide) (le_of_not_gt h123) (h126.trans_le (by gcongr; omega)) (by decide +kernel)
  by_cases h127 : n < 127*(k+31)*2^k
  · exact step 126 127 (by decide) (le_of_not_gt h126) (h127.trans_le (by gcongr; omega)) (by decide +kernel)
  exact step 127 128 (by decide) (le_of_not_gt h127) ht (by decide +kernel)
end CC2.Direct.Recycle
end
