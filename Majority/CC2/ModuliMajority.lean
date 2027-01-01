import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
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
import CC2.CompositeChannels
import CC2.CompositeModel
import CC2.Degree
import CC2.Goal
import CC2.Majority
import CC2.Model
import CC2.ModuliThreshold
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli.Threshold
open CC2.Majority (ones ones_eq_card)
variable {n m t s r θ d w : ℕ} {q β : ℕ}
section Blind
variable [Fact q.Prime] (W : Fin s → Fin n → ZMod (2*q^β))
  (R : Fin s → ZMod (2*q^β) → ZMod (q^β))

/-- **One reading is blind.** If the tuple inequality fails at dimension w, every input with at
least w true bits has a lighter input with the same value of the odd channel. -/
theorem blind (hq2 : q ≠ 2)
    (hB : ¬ 2^w ≤ (s+1)^(q^β-1) * (w+1)^((q^β-1)*(q^β-1))) (x : Cube n) (hx : w ≤ ones x) :
    ∃ y, ones y < ones x ∧ rowSum W R y = rowSum W R x := by
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := univ.filter fun j => x j = true) (n := w)
    (by rw [← ones_eq_card]; exact hx)
  have c1 : Fintype.card {j // j ∈ T} = w := by simp [hTc]
  have c2 : Fintype.card {j // ¬ j ∈ T} = n - w := by
    rw [Fintype.card_subtype_compl, c1]; simp
  let e : Fin n ≃ Fin w ⊕ Fin (n-w) := (Equiv.sumCompl (· ∈ T)).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq c1) (Fintype.equivFinOfCardEq c2))
  have he : ∀ i, x (e.symm (.inl i)) = true := by
    intro i
    have : e.symm (.inl i) = ((Fintype.equivFinOfCardEq c1).symm i).val := by simp [e]
    rw [this]
    exact (mem_filter.mp (hT (Subtype.property _))).2
  let y (z : Cube w) : Cube n := fun j => match e j with
    | .inl i => !z i
    | .inr i => x (e.symm (.inr i))
  have y0 : y (origin w) = x := by
    funext j
    have hj : e.symm (e j) = j := e.symm_apply_apply j
    simp only [y]
    cases h : e j with
    | inl i => rw [h] at hj; simp [origin, ← hj, he]
    | inr i => rw [h] at hj; simp [hj]
  have hdot : ∀ (v : Fin n → ZMod (2*q^β)) (z : Cube w), dot v (y z) =
      (∑ i, v (e.symm (.inl i)) + ∑ i, if x (e.symm (.inr i)) then v (e.symm (.inr i)) else 0) +
        dot (fun i => - v (e.symm (.inl i))) z := by
    intro v z
    unfold dot
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_sum_type, y, Equiv.apply_symm_apply]
    have hi : ∀ i : Fin w, (if (!z i) = true then v (e.symm (.inl i)) else 0) =
        v (e.symm (.inl i)) + (if z i = true then - v (e.symm (.inl i)) else 0) := by
      intro i; cases z i <;> simp
    simp_rw [hi, sum_add_distrib]
    abel
  have hones : ∀ z : Cube w, ones (y z) + ones z = ones x := by
    intro z
    rw [← y0]
    unfold ones
    rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm (fun j => if y (origin w) j then 1 else 0)]
    simp only [Fintype.sum_sum_type, y, Equiv.apply_symm_apply, origin]
    have hi : ∀ i : Fin w, (if (!z i) = true then 1 else 0) + (if z i = true then 1 else 0) =
        (if (!false) = true then 1 else 0 : ℕ) := by
      intro i; cases z i <;> simp
    rw [add_right_comm, ← sum_add_distrib]
    simp_rw [hi]
  by_contra hno
  push_neg at hno
  apply hB
  let cst (l : Fin s) : ZMod (2*q^β) := ∑ i, W l (e.symm (.inl i)) +
    ∑ i, if x (e.symm (.inr i)) then W l (e.symm (.inr i)) else 0
  have e1 : ∀ z', ∑ l, R l (cst l + dot (fun i => - W l (e.symm (.inl i))) z') =
      rowSum W R (y z') := by
    intro z'
    unfold rowSum
    apply sum_congr rfl
    intro l _
    rw [hdot]
  have H := tuple hq2 (κ := Unit) (fun l i => - W l (e.symm (.inl i)))
    (fun _ l v => R l (cst l + v)) (by
      intro z hz
      by_contra hzo
      have h1 := hz ()
      have e2 : ∑ l, R l (cst l + 0) = rowSum W R x := by
        rw [← y0, ← e1 (origin w)]
        simp only [dot_origin]
      rw [e1 z, e2] at h1
      exact hno (y z) (by have := hones z; have := ones_pos hzo; omega) h1)
  simpa using H

/-- Descent below θ. -/
theorem descend (hq2 : q ≠ 2)
    (hB : ¬ 2^θ ≤ (s+1)^(q^β-1) * (θ+1)^((q^β-1)*(q^β-1))) (x : Cube n) (hx : θ ≤ ones x) :
    ∃ y, ones y < θ ∧ rowSum W R y = rowSum W R x := by
  induction h : ones x using Nat.strong_induction_on generalizing x with
  | _ v ih =>
    obtain ⟨y, hy, he⟩ := blind W R hq2 hB x hx
    by_cases hv : ones y < θ
    · exact ⟨y, hv, he⟩
    · obtain ⟨y', h1, h2⟩ := ih (ones y) (by omega) y (by omega) rfl
      exact ⟨y', h1, h2.trans he⟩
end Blind
end CC2.Moduli.Threshold
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli.Threshold
open CC2.Majority (ones ones_eq_card)
variable {n m t s r θ d w : ℕ} {q β : ℕ}

/-- The circuit computes the threshold function at θ through an arbitrary output test. -/
def ComputesTh {N : ℕ} (C : Fin s → Composite.Gate N n) (θ : ℕ) :=
  ∃ (bias : ZMod N) (accept : Set (ZMod N)), ∀ x,
    (∑ i, (C i).eval x) + bias ∈ accept ↔ θ ≤ ones x

/-- Weak majority: the circuit accepts exactly when at least half of the inputs are true. -/
def ComputesMAJ {N : ℕ} (C : Fin s → Composite.Gate N n) :=
  ∃ (bias : ZMod N) (accept : Set (ZMod N)), ∀ x,
    (∑ i, (C i).eval x) + bias ∈ accept ↔ n ≤ 2 * ones x

theorem ComputesMAJ.th {N : ℕ} {C : Fin s → Composite.Gate N n} (h : ComputesMAJ C) :
    ComputesTh C ((n+1)/2) := by
  obtain ⟨b, A, h⟩ := h
  exact ⟨b, A, fun x => (h x).trans (by omega)⟩

/-- The binary and the odd table of a gate, as functions of its form. -/
def binTable (g : Composite.Gate (2*q^β) n) (v : ZMod (2*q^β)) : ZMod 2 :=
  π₂ (q^β) (if v + g.bias ∈ g.accept then g.weight else 0)

def oddTable (g : Composite.Gate (2*q^β) n) (v : ZMod (2*q^β)) : ZMod (q^β) :=
  πQ (q^β) (if v + g.bias ∈ g.accept then g.weight else 0)

theorem bin_eq (C : Fin s → Composite.Gate (2*q^β) n) (x : Cube n) :
    rowSum (fun l => (C l).wire) (fun l => binTable (C l)) x =
      π₂ (q^β) (∑ i, (C i).eval x) := by
  simp [rowSum, binTable, Composite.Gate.eval, map_sum]

theorem odd_eq (C : Fin s → Composite.Gate (2*q^β) n) (x : Cube n) :
    rowSum (fun l => (C l).wire) (fun l => oddTable (C l)) x =
      πQ (q^β) (∑ i, (C i).eval x) := by
  simp [rowSum, oddTable, Composite.Gate.eval, map_sum]

/-- The gates that read input j and have odd weight. -/
def incident (C : Fin s → Composite.Gate (2*q^β) n) (j : Fin n) : Finset (Fin s) :=
  univ.filter fun l => (C l).wire j ≠ 0 ∧ π₂ (q^β) (C l).weight ≠ 0

theorem inc_subset (C : Fin s → Composite.Gate (2*q^β) n) (j : Fin n) :
    inc (fun l => (C l).wire) (fun l => binTable (C l)) j ⊆ incident C j := by
  intro l hl
  simp only [inc, incident, mem_filter, mem_univ, true_and] at hl ⊢
  refine ⟨hl.1, fun h0 => hl.2 ?_⟩
  funext v
  simp only [binTable, Pi.zero_apply]
  split_ifs
  · exact h0
  · exact map_zero _
section Gates
variable [Fact q.Prime]

/-- **A threshold circuit has an edge.** -/
theorem edge_of_threshold (hq2 : q ≠ 2) {C : Fin s → Composite.Gate (2*q^β) n} (hc : ComputesTh C θ)
    (hB : ¬ 2^θ ≤ (s+1)^(q^β-1) * (θ+1)^((q^β-1)*(q^β-1))) :
    Edge (rowSum (fun l => (C l).wire) (fun l => binTable (C l)))
      (rowSum (fun l => (C l).wire) (fun l => oddTable (C l))) θ := by
  have hq : q.Prime := Fact.out
  haveI : NeZero (q^β) := ⟨pow_ne_zero _ hq.ne_zero⟩
  obtain ⟨b, A, h⟩ := hc
  have key : ∀ x x',
      rowSum (fun l => (C l).wire) (fun l => binTable (C l)) x =
        rowSum (fun l => (C l).wire) (fun l => binTable (C l)) x' →
      rowSum (fun l => (C l).wire) (fun l => oddTable (C l)) x =
        rowSum (fun l => (C l).wire) (fun l => oddTable (C l)) x' →
      ∑ i, (C i).eval x = ∑ i, (C i).eval x' := by
    intro x x' h2 hQ
    rw [bin_eq, bin_eq] at h2
    rw [odd_eq, odd_eq] at hQ
    exact crt_inj (coprime_two_pow hq2) _ _ h2 hQ
  have two : ∀ u v z : ZMod 2, u ≠ v → z = u ∨ z = v := by decide
  refine ⟨fun x x' hx hx' hV => ?_, fun x x' hx hx' hV hU => ?_⟩
  · by_contra hU
    obtain ⟨y, hy, hVy⟩ := descend _ _ hq2 hB x hx
    rcases two _ _ (rowSum (fun l => (C l).wire) (fun l => binTable (C l)) y) hU with e | e
    · have hacc := (h x).mpr hx
      rw [← key y x e hVy] at hacc
      have := (h y).mp hacc
      omega
    · have hacc := (h x').mpr hx'
      rw [← key y x' e (hVy.trans hV)] at hacc
      have := (h y).mp hacc
      omega
  · have hacc := (h x).mpr hx
    rw [key x x' hU hV] at hacc
    have := (h x').mp hacc
    omega

/-- **Finite tradeoff for a threshold.** With a ladder of t ≤ θ prefixes, blocks of m inputs
and 2m + t + θ ≤ n, every input is read by at least t(r+1)/(2q^β) gates of odd weight, as soon
as the three finite inequalities hold. -/
theorem threshold_incident (hq2 : q ≠ 2) (hβ : 0 < β) {C : Fin s → Composite.Gate (2*q^β) n}
    (hc : ComputesTh C θ) (j : Fin n) (ht : 0 < t) (htθ : t ≤ θ) (hn : 2*m + t + θ ≤ n)
    (hB : ¬ 2^θ ≤ (s+1)^(q^β-1) * (θ+1)^((q^β-1)*(q^β-1)))
    (hs : ((s+1)^(q^β-1))^(4*t) * (m+1)^(4*t*((q^β-1)*(q^β-1))) < 2^m)
    (hr : ((incident C j).card * q^β + 1)^r * ((m+1)^r * (q^β-1)^m) < (q^β)^m) :
    t * (r+1) ≤ (incident C j).card * (2*q^β) := by
  have hle := card_le_card (inc_subset C j)
  refine (edge_incident _ _ _ hq2 hβ (edge_of_threshold hq2 hc hB) j ht htθ hn hs
    (lt_of_le_of_lt ?_ hr)).trans (Nat.mul_le_mul_right _ hle)
  gcongr
end Gates
end CC2.Moduli.Threshold
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli.Threshold
open CC2.Majority (ones ones_eq_card)
variable {n m t s r θ d w : ℕ} {q β : ℕ}

/-- The length of the ladder for circuits with at most (n+2)ᵈ gates. -/
def quota (Q d n : ℕ) := n / (20 * Q * (d+Q) * (Nat.log 2 n + 2))

theorem quota_le (Q d n : ℕ) : quota Q d n ≤ n := Nat.div_le_self _ _

theorem bernoulli (a k : ℕ) : (a + k) * a^k ≤ a * (a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (a + (k+1)) * a^(k+1) = (a * (a + (k+1))) * a^k := by ring
      _ ≤ ((a+1) * (a+k)) * a^k := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (a+1) * ((a+k) * a^k) := by ring
      _ ≤ (a+1) * (a * (a+1)^k) := Nat.mul_le_mul_left _ ih
      _ = a * (a+1)^(k+1) := by ring

/-- (1 + 1/a)^m ≥ 2^⌊m/a⌋. -/
theorem pow_ratio (a m : ℕ) (ha : 0 < a) : 2^(m/a) * a^m ≤ (a+1)^m := by
  have h2 : 2 * a^a ≤ (a+1)^a := by
    have := bernoulli a a
    have e : (a + a) * a^a = a * (2 * a^a) := by ring
    rw [e] at this
    exact Nat.le_of_mul_le_mul_left this ha
  have aux : ∀ e ρ : ℕ, 2^e * a^(a*e+ρ) ≤ (a+1)^(a*e+ρ) := by
    intro e ρ
    rw [pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h2 e) (Nat.pow_le_pow_left (Nat.le_succ a) ρ)
  have := aux (m/a) (m%a)
  rwa [Nat.div_add_mod] at this

/-- The three finite inequalities and the layout, for size (n+2)ᵈ and a ladder of length t with
t·20·Q·(d+Q)·(⌊log₂ n⌋+2) ≤ n. -/
theorem budgets {a : ℕ} (ha : 2 ≤ a) (hs : s ≤ (n+2)^d) (ht : 0 < t)
    (h : t * (20 * (a+1) * (d+(a+1)) * (Nat.log 2 n + 2)) ≤ n) (hm : m = n/5) :
    2*m + t + (n+1)/2 ≤ n ∧
    ((s+1)^a)^(4*t) * (m+1)^(4*t*(a*a)) < 2^m ∧
    (s*(a+1)+1)^(3*t) * ((m+1)^(3*t) * a^m) < (a+1)^m ∧
    ¬ 2^((n+1)/2) ≤ (s+1)^a * ((n+1)/2+1)^(a*a) := by
  let L := Nat.log 2 n + 2
  let X := (d+(a+1))*L
  let A := t*X
  have hL : 2 ≤ L := by unfold L; omega
  have hn2 : n+2 ≤ 2^L := by
    have H := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    unfold L
    rw [pow_succ]; omega
  have hX : 6 ≤ X := by
    calc 6 ≤ (0+(2+1))*2 := by norm_num
      _ ≤ (d+(a+1))*L := Nat.mul_le_mul (by omega) hL
  have hXA : X ≤ A := Nat.le_mul_of_pos_left _ ht
  have htA : t ≤ A := Nat.le_mul_of_pos_right _ (by omega)
  have hAQ : 20*(A*(a+1)) ≤ n := by
    have e : 20*(A*(a+1)) = t * (20 * (a+1) * (d+(a+1)) * (Nat.log 2 n + 2)) := by
      simp only [A, X, L]; ring
    rw [e]; exact h
  have hAa : A*(a+1) = a*A + A := by ring
  have hm4 : 4*(a*A) + 4*A ≤ m := by omega
  have haA : a ≤ a*A := Nat.le_mul_of_pos_right _ (by omega)
  have haX : a*X ≤ a*A := Nat.mul_le_mul_left _ hXA
  have hs1 : s+1 ≤ (2^L)^(d+1) := by
    have hp : 1 ≤ (n+2)^d := Nat.one_le_pow _ _ (by omega)
    calc s+1 ≤ (n+2)^d * 2 := by omega
      _ ≤ (n+2)^d * (n+2) := Nat.mul_le_mul_left _ (by omega)
      _ = (n+2)^(d+1) := (pow_succ _ _).symm
      _ ≤ (2^L)^(d+1) := Nat.pow_le_pow_left hn2 _
  have hm1 : m+1 ≤ 2^L := by omega
  have hθ1 : (n+1)/2+1 ≤ 2^L := by omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · calc ((s+1)^a)^(4*t) * (m+1)^(4*t*(a*a))
        ≤ (((2^L)^(d+1))^a)^(4*t) * (2^L)^(4*t*(a*a)) := by gcongr
      _ = 2^(4*(a*A)) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        simp only [A, X]; ring
      _ < 2^m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  · have hQ : a+1 ≤ 2^a := Nat.lt_two_pow_self
    have hsQ : s*(a+1)+1 ≤ 2^a * (2^L)^(d+1) := by
      calc s*(a+1)+1 ≤ (a+1)*(s+1) := by nlinarith
        _ ≤ 2^a * (2^L)^(d+1) := Nat.mul_le_mul hQ hs1
    have hexp : (a + L*(d+1) + L) * (3*t) ≤ 3*A := by
      have h1 : a ≤ (a-1)*L := by
        calc a ≤ (a-1)*2 := by omega
          _ ≤ (a-1)*L := Nat.mul_le_mul_left _ hL
      have h2 : (a-1)*L + L*(d+1) + L = X := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a-1, by omega⟩
        simp only [X, Nat.add_sub_cancel]; ring
      calc (a + L*(d+1) + L) * (3*t) ≤ X * (3*t) := Nat.mul_le_mul_right _ (by omega)
        _ = 3*A := by simp only [A]; ring
    have hE : 3*A < m/a := by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
      calc (3*A+1)*a = 3*(a*A) + a := by ring
        _ ≤ m := by omega
    have hlow : (s*(a+1)+1)^(3*t) * (m+1)^(3*t) < 2^(m/a) := by
      calc (s*(a+1)+1)^(3*t) * (m+1)^(3*t)
          ≤ (2^a * (2^L)^(d+1))^(3*t) * (2^L)^(3*t) := by gcongr
        _ = 2^((a + L*(d+1) + L) * (3*t)) := by
          rw [← mul_pow, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
        _ < 2^(m/a) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    calc (s*(a+1)+1)^(3*t) * ((m+1)^(3*t) * a^m)
        = ((s*(a+1)+1)^(3*t) * (m+1)^(3*t)) * a^m := by ring
      _ < 2^(m/a) * a^m := Nat.mul_lt_mul_of_pos_right hlow (pow_pos (by omega) _)
      _ ≤ (a+1)^m := pow_ratio a m (by omega)
  · rw [not_le]
    calc (s+1)^a * ((n+1)/2+1)^(a*a) ≤ ((2^L)^(d+1))^a * (2^L)^(a*a) := by gcongr
      _ = 2^(a*X) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        simp only [X]; ring
      _ < 2^((n+1)/2) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The tuple inequality fails at every θ above (Q−1)·(d+Q)·(⌊log₂ n⌋+2), for size (n+2)ᵈ. -/
theorem margin_budget {a : ℕ} (hs : s ≤ (n+2)^d)
    (hw : a * ((d+(a+1)) * (Nat.log 2 n + 2)) < θ) (hθ : θ ≤ n+1) :
    ¬ 2^θ ≤ (s+1)^a * (θ+1)^(a*a) := by
  let L := Nat.log 2 n + 2
  have hn2 : n+2 ≤ 2^L := by
    have H := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    unfold L
    rw [pow_succ]; omega
  have hs1 : s+1 ≤ (2^L)^(d+1) := by
    have hp : 1 ≤ (n+2)^d := Nat.one_le_pow _ _ (by omega)
    calc s+1 ≤ (n+2)^d * 2 := by omega
      _ ≤ (n+2)^d * (n+2) := Nat.mul_le_mul_left _ (by omega)
      _ = (n+2)^(d+1) := (pow_succ _ _).symm
      _ ≤ (2^L)^(d+1) := Nat.pow_le_pow_left hn2 _
  have hθ1 : θ+1 ≤ 2^L := by omega
  rw [not_le]
  calc (s+1)^a * (θ+1)^(a*a) ≤ ((2^L)^(d+1))^a * (2^L)^(a*a) := by gcongr
    _ = 2^(a * ((d+(a+1)) * L)) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    _ < 2^θ := Nat.pow_lt_pow_right (by norm_num) hw

/-- A shorter ladder is cheaper. -/
theorem tuple_budget_mono {a k : ℕ} (htk : t ≤ k)
    (h : ((s+1)^a)^(4*k) * (m+1)^(4*k*(a*a)) < 2^m) :
    ((s+1)^a)^(4*t) * (m+1)^(4*t*(a*a)) < 2^m := by
  refine lt_of_le_of_lt (Nat.mul_le_mul ?_ ?_) h
  · exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
section Majority
variable [Fact q.Prime]

theorem three_le_pow (hq2 : q ≠ 2) (hβ : 0 < β) : 3 ≤ q^β := by
  have hq : q.Prime := Fact.out
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  exact h3.trans (Nat.le_self_pow hβ.ne' q)

/-- **Each input.** In a circuit for Majority with at most (n+2)ᵈ gates, every input is read by
at least 3·k²/(2q^β) gates of odd weight, k = ⌊n/(20·q^β·(d+q^β)·(⌊log₂ n⌋+2))⌋. -/
theorem per_input (hq2 : q ≠ 2) (hβ : 0 < β) {C : Fin s → Composite.Gate (2*q^β) n}
    (hc : ComputesMAJ C) (hs : s ≤ (n+2)^d) (j : Fin n) :
    3 * quota (q^β) d n ^ 2 ≤ (incident C j).card * (2*q^β) := by
  by_cases ht : quota (q^β) d n = 0
  · simp [ht]
  have h3 := three_le_pow (q := q) hq2 hβ
  obtain ⟨a, hQ⟩ : ∃ a, q^β = a + 1 := ⟨q^β - 1, by omega⟩
  have ha : 2 ≤ a := by omega
  have hq1 : q^β - 1 = a := by omega
  have hquota : quota (q^β) d n * (20 * (a+1) * (d+(a+1)) * (Nat.log 2 n + 2)) ≤ n := by
    rw [← hQ]; exact Nat.div_mul_le_self _ _
  obtain ⟨hn, hT, hR, hE⟩ := budgets ha hs (Nat.pos_of_ne_zero ht) hquota (m := n/5) rfl
  have hl : (incident C j).card ≤ s := (card_le_univ _).trans (by simp)
  generalize quota (q^β) d n = k at *
  have H := threshold_incident hq2 hβ hc.th j (Nat.pos_of_ne_zero ht) (by omega) hn
    (by rw [hq1]; exact hE) (by rw [hq1]; exact hT) (r := 3 * k) (by
      rw [hq1, hQ]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1) _)) hR)
  refine le_trans ?_ H
  calc 3 * k^2 = k * (3*k) := by ring
    _ ≤ k * (3*k+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Count each nonzero input coefficient once. -/
def inputWires {N : ℕ} (C : Fin s → Composite.Gate N n) : ℕ :=
  ∑ i, (univ.filter fun j => (C i).wire j ≠ 0).card

omit [Fact q.Prime] in
theorem incident_sum (C : Fin s → Composite.Gate (2*q^β) n) :
    ∑ j, (incident C j).card ≤ inputWires C := by
  simp only [incident, inputWires, card_filter]
  rw [sum_comm]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  split_ifs <;> simp_all

theorem poly_wires (hq2 : q ≠ 2) (hβ : 0 < β) {C : Fin s → Composite.Gate (2*q^β) n}
    (hc : ComputesMAJ C) (hs : s ≤ (n+2)^d) :
    n * (3 * quota (q^β) d n ^ 2) ≤ inputWires C * (2*q^β) := by
  have H := sum_le_sum (s := univ) (fun j _ => per_input hq2 hβ hc hs (d := d) j)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul] at H
  exact H.trans (Nat.mul_le_mul_right _ (incident_sum C))

/-- Gates without wires move into the bias. -/
theorem discard_empty {N : ℕ} (C : Fin s → Composite.Gate N n) (hc : ComputesMAJ C) :
    ∃ (l : ℕ) (D : Fin l → Composite.Gate N n), ComputesMAJ D ∧ l ≤ inputWires C ∧
      inputWires D ≤ inputWires C := by
  let supp (g : Composite.Gate N n) := univ.filter fun j => g.wire j ≠ 0
  let T := univ.filter (fun i => 0 < (supp (C i)).card)
  let D (l : Fin T.card) := C (T.equivFin.symm l)
  have E {K : Type} [AddCommMonoid K] (f : Composite.Gate N n → K) :
      ∑ l, f (D l) = ∑ i ∈ T, f (C i) :=
    (Equiv.sum_comp T.equivFin.symm (fun i : T => f (C i))).trans
      (sum_attach T (fun i => f (C i)))
  have le : ∑ i ∈ T, (supp (C i)).card ≤ inputWires C :=
    sum_le_sum_of_subset (subset_univ T)
  refine ⟨_, D, ?_, ?_, (E (fun g => (supp g).card)).le.trans le⟩
  · obtain ⟨b, A, h⟩ := hc
    refine ⟨(∑ i ∈ Tᶜ, (C i).eval (origin n)) + b, A, fun x => ?_⟩
    have H : ∑ i ∈ Tᶜ, (C i).eval (origin n) = ∑ i ∈ Tᶜ, (C i).eval x := by
      apply sum_congr rfl; intro i hi
      have hz : supp (C i) = ∅ := by simpa [T] using hi
      have hw : (C i).wire = 0 := by
        funext j
        have hj : j ∉ supp (C i) := by simp [hz]
        simpa [supp] using hj
      simp [Composite.Gate.eval, hw, dot]
    rw [E (fun g => g.eval x), H, ← add_assoc, sum_add_sum_compl]
    exact h x
  · refine le_trans ?_ le
    simpa using sum_le_sum (s := T) (fun i hi =>
      show 1 ≤ (supp (C i)).card from (mem_filter.mp hi).2)

/-- **Near-cubic wires.** Every depth-two MOD(2q^β) circuit for Majority has
3·n·k² ≤ 2q^β·W for its number W of nonzero input coefficients,
k = ⌊n/(20·q^β·(3+q^β)·(⌊log₂ n⌋+2))⌋. -/
theorem near_cubic_wires (hq2 : q ≠ 2) (hβ : 0 < β) {C : Fin s → Composite.Gate (2*q^β) n}
    (hc : ComputesMAJ C) :
    n * (3 * quota (q^β) 3 n ^ 2) ≤ inputWires C * (2*q^β) := by
  have h3 := three_le_pow (q := q) hq2 hβ
  obtain ⟨l, D, hD, hl, hw⟩ := discard_empty C hc
  by_cases hs : l ≤ (n+2)^3
  · exact (poly_wires hq2 hβ hD hs).trans (Nat.mul_le_mul_right _ hw)
  have hk : 60 * quota (q^β) 3 n ≤ n := by
    have h1 : 60 ≤ 20 * q^β * (3+q^β) * (Nat.log 2 n + 2) := by
      calc 60 = 20 * 3 * 1 * 1 := by norm_num
        _ ≤ 20 * q^β * (3+q^β) * (Nat.log 2 n + 2) := by gcongr <;> omega
    calc 60 * quota (q^β) 3 n ≤ 20 * q^β * (3+q^β) * (Nat.log 2 n + 2) * quota (q^β) 3 n :=
          Nat.mul_le_mul_right _ h1
      _ ≤ n := Nat.mul_div_le _ _
  have H : n * (3 * quota (q^β) 3 n ^ 2) ≤ (n+2)^3 := by
    have h2 : 3 * quota (q^β) 3 n ^ 2 ≤ (n+2)^2 := by nlinarith
    calc n * (3 * quota (q^β) 3 n ^ 2) ≤ (n+2) * (n+2)^2 := Nat.mul_le_mul (by omega) h2
      _ = (n+2)^3 := by ring
  calc n * (3 * quota (q^β) 3 n ^ 2) ≤ (n+2)^3 := H
    _ ≤ inputWires C := by omega
    _ ≤ inputWires C * (2*q^β) := Nat.le_mul_of_pos_right _ (by omega)

/-- **Near-quadratic gates.** Every depth-two MOD(2q^β) circuit for Majority on n inputs, with
arbitrary wires, biases, accepting sets and weights, has 3·k² ≤ 2q^β·s gates,
k = ⌊n/(20·q^β·(2+q^β)·(⌊log₂ n⌋+2))⌋. -/
theorem near_quadratic_gates (hq2 : q ≠ 2) (hβ : 0 < β) {C : Fin s → Composite.Gate (2*q^β) n}
    (hc : ComputesMAJ C) :
    3 * quota (q^β) 2 n ^ 2 ≤ s * (2*q^β) := by
  have h3 := three_le_pow (q := q) hq2 hβ
  by_cases hn : n = 0
  · simp [hn, quota]
  by_cases hs : s ≤ (n+2)^2
  · have hl : (incident C ⟨0, Nat.pos_of_ne_zero hn⟩).card ≤ s :=
      (card_le_univ _).trans (by simp)
    exact (per_input hq2 hβ hc hs ⟨0, Nat.pos_of_ne_zero hn⟩).trans
      (Nat.mul_le_mul_right _ hl)
  have hk := quota_le (q^β) 2 n
  have h2 : quota (q^β) 2 n ^ 2 ≤ (n+2)^2 := Nat.pow_le_pow_left (by omega) 2
  calc 3 * quota (q^β) 2 n ^ 2 ≤ 3 * s := by omega
    _ ≤ s * (2*q^β) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

/-- **Each input at a low threshold.** A circuit for the threshold θ ≤ ⌈n/2⌉ with at most
(n+2)ᵈ gates and θ above (Q−1)·(d+Q)·(⌊log₂ n⌋+2), Q = q^β. Every input is read by at least
3·min(θ,k)·k/(2Q) gates of odd weight. -/
theorem threshold_per_input (hq2 : q ≠ 2) (hβ : 0 < β) {C : Fin s → Composite.Gate (2*q^β) n}
    (hc : ComputesTh C θ) (hs : s ≤ (n+2)^d) (hθ : 2*θ ≤ n+1)
    (hm : (q^β-1) * ((d+q^β) * (Nat.log 2 n + 2)) < θ) (j : Fin n) :
    3 * (min θ (quota (q^β) d n) * quota (q^β) d n) ≤ (incident C j).card * (2*q^β) := by
  by_cases ht : quota (q^β) d n = 0
  · simp [ht]
  have h3 := three_le_pow (q := q) hq2 hβ
  obtain ⟨a, hQ⟩ : ∃ a, q^β = a + 1 := ⟨q^β - 1, by omega⟩
  have ha : 2 ≤ a := by omega
  have hq1 : q^β - 1 = a := by omega
  have hquota : quota (q^β) d n * (20 * (a+1) * (d+(a+1)) * (Nat.log 2 n + 2)) ≤ n := by
    rw [← hQ]; exact Nat.div_mul_le_self _ _
  obtain ⟨hn, hT, hR, -⟩ := budgets ha hs (Nat.pos_of_ne_zero ht) hquota (m := n/5) rfl
  have hl : (incident C j).card ≤ s := (card_le_univ _).trans (by simp)
  rw [hq1, hQ] at hm
  generalize quota (q^β) d n = k at *
  have hθ0 : 0 < θ := by omega
  have h1 : min θ k ≤ θ := min_le_left _ _
  have h2 : min θ k ≤ k := min_le_right _ _
  have h0 : 0 < min θ k := lt_min hθ0 (Nat.pos_of_ne_zero ht)
  have H := threshold_incident hq2 hβ hc j h0 h1 (m := n/5) (by omega)
    (by rw [hq1]; exact margin_budget hs hm (by omega))
    (by rw [hq1]; exact tuple_budget_mono h2 hT) (r := 3 * k) (by
      rw [hq1, hQ]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1) _)) hR)
  refine le_trans ?_ H
  calc 3 * (min θ k * k) = min θ k * (3*k) := by ring
    _ ≤ min θ k * (3*k+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

omit [Fact q.Prime] in
/-- The circuit on complemented inputs: the same gates, weights and wires up to sign. It
computes the threshold n + 1 − θ through the complementary output test. -/
theorem dual {N : ℕ} {C : Fin s → Composite.Gate N n} (hc : ComputesTh C θ) :
    ∃ D : Fin s → Composite.Gate N n, ComputesTh D (n+1-θ) ∧
      (∀ i j, (D i).wire j ≠ 0 ↔ (C i).wire j ≠ 0) ∧ ∀ i, (D i).weight = (C i).weight := by
  obtain ⟨b, A, h⟩ := hc
  refine ⟨fun i => ⟨fun j => -(C i).wire j, (∑ j, (C i).wire j) + (C i).bias, (C i).accept,
    (C i).weight⟩, ⟨b, Aᶜ, fun x => ?_⟩, fun i j => by simp, fun i => rfl⟩
  have hev : ∀ i, (⟨fun j => -(C i).wire j, (∑ j, (C i).wire j) + (C i).bias, (C i).accept,
      (C i).weight⟩ : Composite.Gate N n).eval x = (C i).eval (flipInput x) := by
    intro i
    simp only [Composite.Gate.eval]
    have : dot (fun j => -(C i).wire j) x + ((∑ j, (C i).wire j) + (C i).bias) =
        dot (C i).wire (flipInput x) + (C i).bias := by
      have hneg : dot (fun j => -(C i).wire j) x = - dot (C i).wire x := by
        unfold dot
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j _
        split_ifs <;> simp
      rw [Composite.flip_dot', hneg]
      ring
    rw [this]
  have hones : ones (flipInput x) + ones x = n := by
    unfold ones
    rw [← sum_add_distrib]
    have : ∀ j : Fin n, (if flipInput x j = true then 1 else 0) +
        (if x j = true then 1 else 0) = 1 := by
      intro j; cases hx : x j <;> simp [flipInput, hx]
    simp [this]
  simp only [hev]
  rw [Set.mem_compl_iff, h (flipInput x)]
  omega

/-- **Near-quadratic gates for every threshold.** Let μ = min(θ, n+1−θ) exceed
(Q−1)·(2+Q)·(⌊log₂ n⌋+2), Q = q^β. Every depth-two MOD(2Q) circuit for the threshold θ has
3·min(μ,k)·k ≤ 2Q·s, k = ⌊n/(20·Q·(2+Q)·(⌊log₂ n⌋+2))⌋. -/
theorem threshold_gates (hq2 : q ≠ 2) (hβ : 0 < β) {C : Fin s → Composite.Gate (2*q^β) n}
    (hc : ComputesTh C θ)
    (hm : (q^β-1) * ((2+q^β) * (Nat.log 2 n + 2)) < min θ (n+1-θ)) :
    3 * (min (min θ (n+1-θ)) (quota (q^β) 2 n) * quota (q^β) 2 n) ≤ s * (2*q^β) := by
  have h3 := three_le_pow (q := q) hq2 hβ
  have low : ∀ {θ' : ℕ} {D : Fin s → Composite.Gate (2*q^β) n}, ComputesTh D θ' →
      2*θ' ≤ n+1 → (q^β-1) * ((2+q^β) * (Nat.log 2 n + 2)) < θ' →
      3 * (min θ' (quota (q^β) 2 n) * quota (q^β) 2 n) ≤ s * (2*q^β) := by
    intro θ' D hD hθ' hm'
    by_cases hn : n = 0
    · simp [hn, quota]
    by_cases hs : s ≤ (n+2)^2
    · have hl : (incident D ⟨0, Nat.pos_of_ne_zero hn⟩).card ≤ s :=
        (card_le_univ _).trans (by simp)
      exact (threshold_per_input hq2 hβ hD hs hθ' hm' ⟨0, Nat.pos_of_ne_zero hn⟩).trans
        (Nat.mul_le_mul_right _ hl)
    have hk := quota_le (q^β) 2 n
    have h2 : min θ' (quota (q^β) 2 n) * quota (q^β) 2 n ≤ (n+2)*(n+2) :=
      Nat.mul_le_mul ((min_le_right _ _).trans (by omega)) (by omega)
    have e : (n+2)^2 = (n+2)*(n+2) := sq _
    calc 3 * (min θ' (quota (q^β) 2 n) * quota (q^β) 2 n) ≤ 3 * s := by omega
      _ ≤ s * (2*q^β) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  by_cases hθ : 2*θ ≤ n+1
  · have e : min θ (n+1-θ) = θ := min_eq_left (by omega)
    rw [e] at hm ⊢
    exact low hc hθ hm
  · have e : min θ (n+1-θ) = n+1-θ := min_eq_right (by omega)
    rw [e] at hm ⊢
    obtain ⟨D, hD, -, -⟩ := dual hc
    exact low hD (by omega) hm
end Majority
end CC2.Moduli.Threshold
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli.Threshold
open CC2.Majority (ones ones_eq_card)
variable {n m t s r θ d w : ℕ} {q β : ℕ}

/-- **The project model.** Every depth-two MOD6 circuit for Majority has
3·⌊n/(300·(⌊log₂ n⌋+2))⌋² ≤ 6s. -/
theorem mod6_gates {C : Fin s → MOD6 n} (hc : CC2.Majority.ComputesMAJ C) :
    3 * (n / (300 * (Nat.log 2 n + 2)))^2 ≤ s * 6 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := near_quadratic_gates (q := 3) (β := 1) (by norm_num) (by norm_num)
    (C := fun i => (Composite.ofMOD6 (C i) : Composite.Gate (2*3^1) n)) hc
  have e : quota (3^1) 2 n = n / (300 * (Nat.log 2 n + 2)) := by
    unfold quota; norm_num
  rw [e] at h
  exact h

/-- **MOD10.** Every depth-two MOD10 circuit for Majority has
3·⌊n/(700·(⌊log₂ n⌋+2))⌋² ≤ 10s. -/
theorem mod10_gates {C : Fin s → Composite.Gate 10 n} (hc : ComputesMAJ C) :
    3 * (n / (700 * (Nat.log 2 n + 2)))^2 ≤ s * 10 := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := near_quadratic_gates (q := 5) (β := 1) (by norm_num) (by norm_num)
    (C := (C : Fin s → Composite.Gate (2*5^1) n)) hc
  have e : quota (5^1) 2 n = n / (700 * (Nat.log 2 n + 2)) := by
    unfold quota; norm_num
  rw [e] at h
  exact h
end CC2.Moduli.Threshold
end
