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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Circuit
import CC2.Degree
import CC2.Goal
import CC2.Majority
import CC2.Model
import CC2.Problems.Majority.Direct.Controls
import CC2.Problems.Majority.Direct.Unique
import CC2.Subexp
import CC2.WeakDegree
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Direct
open CC2.Majority
variable {n m t s d : ℕ}

/-- The list length used for circuits with at most (n+2)^d bottom gates. -/
def quota (d n : ℕ) := n / (64 * (d+4) * (Nat.log 2 n + 2))

theorem quota_le (d n : ℕ) : quota d n ≤ n := Nat.div_le_self _ _

theorem budgets (hs : s ≤ (n+2)^d) (ht : 0 < t)
    (h : t * (64 * (d+4) * (Nat.log 2 n + 2)) ≤ n) (hm : m = n/5) :
    Small s m ∧ 4*m + 2*t + 2 ≤ n ∧
    ((2*s+2)^2)^(4*t) * (2*m+1)^(4*(4*t)+1) < 2^m ∧
    (s * 6 * 3 + 1)^t * ((2*m+1)^(t+1) * 2^m) < 3^m := by
  let L := Nat.log 2 n + 2
  let A := (d+4)*t*L
  have hL : 2 ≤ L := by unfold L; omega
  have hA : 64*A ≤ n := by unfold A L; convert h using 1; ring
  have htA : 8*t ≤ A := by
    calc 8*t = 4*t*2 := by ring
         _ ≤ A := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hL
  have hLA : 4*L ≤ A := Nat.mul_le_mul_right _ (by nlinarith)
  have hn : n+2 ≤ 2^L := by
    have H := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    unfold L
    rw [pow_succ]; omega
  have he : 18*s+2 ≤ (2^L)^(d+1) := by
    have hp : 1 ≤ (n+2)^d := Nat.one_le_pow _ _ (by omega)
    calc 18*s+2 ≤ (n+2)^d * 20 := by omega
         _ ≤ (2^L)^d * 2^L := Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (by omega)
         _ = _ := (pow_succ _ _).symm
  have hk : 2*m+1 ≤ 2^L := by omega
  have hpow : 2^(3*(m/2)) ≤ 3^m := by
    calc 2^(3*(m/2)) = 8^(m/2) := by rw [pow_mul]; norm_num
         _ ≤ 9^(m/2) := Nat.pow_le_pow_left (by decide) _
         _ = 3^(2*(m/2)) := by rw [pow_mul]; norm_num
         _ ≤ 3^m := Nat.pow_le_pow_right (by decide) (by omega)
  have H₂ : ((2^L)^(d+1))^t * ((2^L)^(t+2) * 2^m) < 3^m := by
    refine lt_of_lt_of_le ?_ hpow
    rw [← mul_assoc, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    have E : L*((d+1)*t + (t+2)) ≤ A := by unfold A; nlinarith
    omega
  have H₃ : (((2^L)^(d+1))^2)^(4*t) * (2^L)^(4*(4*t)+1) < 2^m := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have E : L*((d+1)*(2*(4*t)) + (4*(4*t)+1)) ≤ 8*A := by unfold A; nlinarith
    omega
  refine ⟨⟨not_le.mpr (lt_of_le_of_lt ?_ H₂), not_le.mpr (lt_of_le_of_lt ?_ H₃)⟩,
    by omega, lt_of_le_of_lt ?_ H₃, lt_of_le_of_lt ?_ H₂⟩
  · have H : 3*s+2 ≤ ((2^L)^(d+1))^t :=
      le_trans (by omega : 3*s+2 ≤ (2^L)^(d+1)) (Nat.le_self_pow (by omega) _)
    gcongr <;> omega
  · have E : 1+(2*s+1)^2 ≤ ((2^L)^(d+1))^2 := by nlinarith
    have H := E.trans (Nat.le_self_pow (show 4*t ≠ 0 by omega) _)
    gcongr <;> omega
  · gcongr; omega
  · gcongr <;> omega

/-- Each input individually, counting only gates with odd top coefficient. -/
theorem per_input {C : Fin s → MOD6 n} (hc : ComputesMAJ C) (hs : s ≤ (n+2)^d)
    (j : Fin n) : quota d n ^ 2 ≤ (incident C j).card * 6 := by
  by_cases ht : quota d n = 0
  · simp [ht]
  obtain ⟨small,hn,h₃,h₂⟩ := budgets hs (Nat.pos_of_ne_zero ht)
    (Nat.div_mul_le_self _ _) (m := n/5) rfl
  obtain ⟨b,A,hb⟩ := hc
  obtain ⟨_,hp⟩ := canonical_channels (C := C) (bias := b) (A := A) hb small (by omega)
  have hl : (incident C j).card ≤ s := (card_le_univ _).trans (by simp)
  have H := incident_bound (C := C) hp j (Nat.pos_of_ne_zero ht) hn h₃
    (r := quota d n) (lt_of_le_of_lt (by gcongr) h₂)
  rw [sq]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) H
open WeakDegree (supp)

/-- Count each nonzero input coefficient once. -/
def inputWires (C : Fin s → MOD6 n) := ∑ i, (supp (C i)).card

theorem poly_wires {C : Fin s → MOD6 n} (hc : ComputesMAJ C) (hs : s ≤ (n+2)^d) :
    n * quota d n ^ 2 ≤ inputWires C * 6 := by
  have H := sum_le_sum (s := univ) (fun j _ => per_input hc hs j)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul] at H
  refine H.trans (Nat.mul_le_mul_right _ ?_)
  simp only [incident, inputWires, supp, card_filter]
  rw [sum_comm]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  split_ifs <;> simp_all

theorem discard_empty (C : Fin s → MOD6 n) (hc : ComputesMAJ C) :
    ∃ (l : ℕ) (D : Fin l → MOD6 n), ComputesMAJ D ∧ l ≤ inputWires C ∧
      inputWires D ≤ inputWires C := by
  let T := univ.filter (fun i => 0 < (supp (C i)).card)
  let D (l : Fin T.card) := C (T.equivFin.symm l)
  have E {K : Type} [AddCommMonoid K] (f : MOD6 n → K) :
      ∑ l, f (D l) = ∑ i ∈ T, f (C i) :=
    (Equiv.sum_comp T.equivFin.symm (fun i : T => f (C i))).trans
      (sum_attach T (fun i => f (C i)))
  have le : ∑ i ∈ T, (supp (C i)).card ≤ inputWires C :=
    sum_le_sum_of_subset (subset_univ T)
  refine ⟨_,D,?_,?_,(E (fun g => (supp g).card)).le.trans le⟩
  · obtain ⟨b,A,h⟩ := hc
    refine ⟨(∑ i ∈ Tᶜ, (C i).eval (origin n)) + b, A, fun x => ?_⟩
    have H : ∑ i ∈ Tᶜ, (C i).eval (origin n) = ∑ i ∈ Tᶜ, (C i).eval x := by
      apply sum_congr rfl; intro i hi
      have hz : supp (C i) = ∅ := by simpa [T] using hi
      have hw : (C i).wire = 0 := by
        funext j
        have hj : j ∉ supp (C i) := by simp [hz]
        simpa [supp] using hj
      simp [CC2.MOD6.eval, hw, dot]
    rw [E (fun g => g.eval x), H, ← add_assoc, sum_add_sum_compl]
    exact h x
  · refine le_trans ?_ le
    simpa using sum_le_sum (s := T) (fun i hi =>
      show 1 ≤ (supp (C i)).card from (mem_filter.mp hi).2)

/-- Unconditional near-cubic input wire bound. -/
theorem near_cubic_wires {C : Fin s → MOD6 n} (hc : ComputesMAJ C) :
    n * quota 3 n ^ 2 ≤ inputWires C * 6 := by
  obtain ⟨l,D,hD,hl,hw⟩ := discard_empty C hc
  by_cases hs : l ≤ (n+2)^3
  · exact (poly_wires hD hs).trans (Nat.mul_le_mul_right _ hw)
  have H : n * quota 3 n ^ 2 ≤ (n+2)^3 := by
    rw [pow_succ' (n+2) 2]
    have := quota_le 3 n
    gcongr <;> omega
  omega

/-- Unconditional near-quadratic bottom gate bound. -/
theorem near_quadratic_gates {C : Fin s → MOD6 n} (hc : ComputesMAJ C) :
    quota 3 n ^ 2 ≤ s * 6 := by
  by_cases hn : n = 0
  · simp [hn, quota]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  have H : inputWires C ≤ n*s := by
    rw [mul_comm]
    simpa using sum_le_sum (s := univ) (fun i _ =>
      show (supp (C i)).card ≤ n from (card_le_univ _).trans (by simp))
  rw [← mul_assoc]
  exact (near_cubic_wires hc).trans (Nat.mul_le_mul_right _ H)
end CC2.Problems.Majority.Direct
end
