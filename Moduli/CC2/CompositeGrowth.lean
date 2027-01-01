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
import CC2.CompositeZeros
import CC2.Degree
import CC2.GateBound
import CC2.Intervals
import CC2.Model
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
open CC2.GateBound CC2.GateBound.Growth.Intervals
variable {q n m t w s a r k l d : ℕ} {K : Type} [CommRing K]

theorem dot_join_left' {f : Cube k → Cube n} {g : Cube l → Cube m} (hg : Tied g)
    (b : Fin (n+m) → K) (j : Fin k) :
    dot b (joinMask f g (single (Fin.castAdd l j))) =
      dot (b ∘ Fin.castAdd m) (f (single j)) := by
  have he : (fun i => single (Fin.castAdd l j) (Fin.natAdd k i)) = origin l := by
    funext i; simp [single,origin,Fin.ext_iff]; omega
  rw [joinMask,he,hg.zero]
  unfold single
  simp [dot,Fin.sum_univ_add,origin]

theorem dot_join_right' {f : Cube k → Cube n} {g : Cube l → Cube m} (hf : Tied f)
    (b : Fin (n+m) → K) (j : Fin l) :
    dot b (joinMask f g (single (Fin.natAdd k j))) =
      dot (b ∘ Fin.natAdd n) (g (single j)) := by
  have he : (fun i => single (Fin.natAdd k j) (Fin.castAdd l i)) = origin k := by
    funext i; simp [single,origin,Fin.ext_iff]; omega
  rw [joinMask,he,hf.zero]
  unfold single
  simp [dot,Fin.sum_univ_add,origin]

/-- Two distinct switches on which the row has zero q-ary coefficient. -/
def Twice (b : Fin n → K) (f : Cube t → Cube n) :=
  ∃ j l, j ≠ l ∧ dot b (f (single j)) = 0 ∧ dot b (f (single l)) = 0

def cost (D : ℕ) (b : Fin n → K) (f : Cube k → Cube n) : ℕ :=
  if Twice b f then 0 else if ∀ j, dot b (f (single j)) ≠ 0 then D else 1

def price (d c : ℕ) (z : K) := if z = 0 then c / d else c

theorem cost_join (hd : 2 ≤ d) (b : Fin (n+m) → K) {f : Cube k → Cube n}
    {g : Cube 1 → Cube m} (hf : Face f) (hg : Face g) :
    cost d b (joinMask f g) ≤ price d (cost d (b ∘ Fin.castAdd m) f)
      (dot (b ∘ Fin.natAdd n) (g (single 0))) := by
  let L := b ∘ Fin.castAdd m
  have old (h : Twice L f) : Twice b (joinMask f g) := by
    obtain ⟨j,l,hjl,hj,hl⟩ := h
    exact ⟨Fin.castAdd 1 j,Fin.castAdd 1 l,by simpa using hjl,
      (dot_join_left' hg.tied _ _).trans hj,(dot_join_left' hg.tied _ _).trans hl⟩
  have both (j) (hj : dot L (f (single j)) = 0)
      (h : dot (b ∘ Fin.natAdd n) (g (single 0)) = 0) : Twice b (joinMask f g) :=
    ⟨Fin.castAdd 1 j,Fin.natAdd k 0,by simp [Fin.ext_iff]; omega,
      (dot_join_left' hg.tied _ _).trans hj,(dot_join_right' hf.tied _ _).trans h⟩
  by_cases ho : Twice L f
  · simp [cost,old ho]
  by_cases hn : ∀ j, dot L (f (single j)) ≠ 0
  · by_cases h : dot (b ∘ Fin.natAdd n) (g (single 0)) = 0
    · have he := (dot_join_right' hf.tied b 0).trans h
      have hh : ¬∀ j, dot b (joinMask f g (single j)) ≠ 0 := fun u => u _ he
      simp only [cost,price,show b ∘ Fin.castAdd m = L from rfl,ho,hn,h,hh,if_false,if_true]
      split <;> simp [Nat.div_self (show 0 < d by omega)]
    simp only [cost,price,show b ∘ Fin.castAdd m = L from rfl,ho,hn,h,if_false,if_true]
    split_ifs <;> simp; omega
  push_neg at hn
  obtain ⟨j,hj⟩ := hn
  have hh : ¬∀ j, dot b (joinMask f g (single j)) ≠ 0 :=
    fun u => u _ ((dot_join_left' hg.tied b j).trans hj)
  have he : ¬∀ j, dot L (f (single j)) ≠ 0 := fun u => u j hj
  by_cases h : dot (b ∘ Fin.natAdd n) (g (single 0)) = 0
  · simp [cost,both j hj h]
  simp only [cost,price,show b ∘ Fin.castAdd m = L from rfl,ho,he,h,hh,if_false]
  split <;> simp [Nat.div_self (show 0 < d by omega)]

theorem remaining (hd : 1 ≤ d) (B : Fin s → Fin n → K) (f : Cube k → Cube n) :
    (univ.filter fun i => ¬ Twice (B i) f).card ≤ ∑ i, cost d (B i) f := by
  rw [card_filter]
  apply sum_le_sum; intro i _
  unfold cost; split_ifs <;> omega

def prefQ (b : Fin d → K) (i : Fin d) := ∑ t, if t < i then b t else 0

theorem segment_sum_q (b : Fin d → K) {i j : Fin d} (h : i ≤ j) :
    dot b (segment i j) + prefQ b i = prefQ b j := by
  unfold prefQ dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [GateBound.Growth.Intervals.segment,decide_eq_true_eq]
  split_ifs <;> first | omega | simp_all

theorem collision_q (b : Fin d → K) (i j : Fin d) :
    dot b (interval (i,j)) = 0 ↔ prefQ b i = prefQ b j := by
  rcases le_total i j with h|h
  · simp only [interval,min_eq_left h,max_eq_right h]
    exact ⟨fun hz => by simpa [hz] using segment_sum_q b h,
      fun he => add_right_cancel ((segment_sum_q b h).trans (by rw [zero_add,he]))⟩
  simp only [interval,min_eq_right h,max_eq_left h]
  exact ⟨fun hz => by simpa [hz] using (segment_sum_q b h).symm,
    fun he => add_right_cancel ((segment_sum_q b h).trans (by rw [zero_add,he]))⟩
variable [Fact q.Prime]

theorem collisions_q (f : Fin d → ZMod q) :
    d^2 ≤ q * ∑ i, ∑ j, if f i = f j then 1 else (0 : ℕ) := by
  let N (z : ZMod q) := (univ.filter fun i => f i = z).card
  have ht : ∑ z, N z = d := by
    simpa [N] using sum_fiberwise univ f (fun _ => (1:ℕ))
  have he : (∑ i, ∑ j, if f i = f j then 1 else (0:ℕ)) = ∑ z, (N z)^2 := by
    rw [← sum_fiberwise univ f]
    apply sum_congr rfl
    intro z _
    rw [pow_two,show N z * N z = ∑ _i ∈ univ.filter (fun i => f i = z), N z by simp [N]]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp only [N,card_filter,eq_comm]
  rw [he]
  simpa [ht,ZMod.card] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod q => (1:ℕ)) N

theorem zeros_q (b : Fin d → ZMod q) :
    d^2 ≤ q * (((pairs d).filter fun p => dot b (interval p) = 0).card + d) := by
  have he : (∑ i, ∑ j, if prefQ b i = prefQ b j then 1 else (0:ℕ)) =
      ((pairs d).filter fun p => dot b (interval p) = 0).card + d := by
    rw [card_filter,pairs,sum_filter,Fintype.sum_prod_type]
    conv => rhs; arg 2; rw [show d = ∑ _i : Fin d, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show (1:ℕ) = ∑ j, if i = j then 1 else 0 by simp,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h,collision_q]
  rw [← he]; exact collisions_q _

theorem weighted_q (b : Fin d → ZMod q) (c : ℕ) (hd : 2 ≤ d) :
    q*d*(∑ p ∈ pairs d, price d c (dot b (interval p))) ≤
      (pairs d).card*(((q-1)*d+q)*c) := by
  have hq : 1 ≤ q := (prime_q (q := q)).one_lt.le
  let Z := ((pairs d).filter fun p => dot b (interval p) = 0).card
  let N := ((pairs d).filter fun p => ¬dot b (interval p) = 0).card
  have hp := count_pairs d
  have he : Z + N = (pairs d).card := filter_card_add_filter_neg_card_eq_card _
  have hz : d^2 ≤ q*(Z+d) := zeros_q b
  -- q·N ≤ (q−1)·d²
  have hn : q*N + d^2 ≤ q*d^2 := by
    have : q*N + q*(Z+d) = q*d^2 := by rw [← mul_add]; congr 1; omega
    omega
  have hb : q*(Z+d*N) ≤ (pairs d).card*((q-1)*d+q) := by
    obtain ⟨p,rfl⟩ : ∃ p, q = p+1 := ⟨q-1,by omega⟩
    obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1,by omega⟩
    simp only [Nat.add_sub_cancel] at *
    have hP : (pairs (e+1)).card = (e+1)*e := by
      have := hp; rw [pow_two] at this; nlinarith
    rw [hP]
    have hZ : Z = (e+1)*e - N := by rw [← hP]; omega
    have hN : N ≤ (e+1)*e := by rw [← hP]; omega
    have hNp : (p+1)*N ≤ p*(e+1)^2 := by nlinarith
    rw [hZ]
    have : (p+1)*((e+1)*e - N + (e+1)*N) = (p+1)*((e+1)*e) + (p+1)*(e*N) := by
      zify [hN]; ring
    rw [this]
    nlinarith [Nat.mul_le_mul_left e hNp]
  have hs : (∑ p ∈ pairs d, price d c (dot b (interval p))) = Z*(c/d)+N*c := by
    unfold price
    rw [← sum_filter_add_sum_filter_not (pairs d) (fun p => dot b (interval p) = 0)]
    congr 1
    · exact (sum_congr rfl (fun p hp => if_pos (mem_filter.mp hp).2)).trans (by simp [Z])
    · exact (sum_congr rfl (fun p hp => if_neg (mem_filter.mp hp).2)).trans (by simp [N])
  rw [hs]
  have h1 := Nat.mul_le_mul_left Z (Nat.div_mul_le_self c d)
  have h2 := Nat.mul_le_mul_right c hb
  calc q*d*(Z*(c/d)+N*c) = q*(Z*(c/d*d)) + q*(d*N)*c := by ring
    _ ≤ q*(Z*c) + q*(d*N)*c := by gcongr
    _ = q*(Z+d*N)*c := by ring
    _ ≤ (pairs d).card*((q-1)*d+q)*c := h2
    _ = _ := by ring

theorem select_mask_q (B : Fin s → Fin d → ZMod q) (c : Fin s → ℕ) (hd : 2 ≤ d) :
    ∃ p ∈ pairs d, q*d*(∑ i, price d (c i) (dot (B i) (interval p))) ≤
      ((q-1)*d+q)*∑ i, c i := by
  have hp : (pairs d).Nonempty :=
    ⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_univ _,by simp [Fin.ext_iff]⟩⟩
  by_contra! h
  have hh := sum_lt_sum_of_nonempty hp h
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at hh
  have hr := sum_le_sum (s := univ) (fun i _ => weighted_q (B i) (c i) hd)
  rw [← mul_sum,← mul_sum,← mul_sum] at hr
  exact (not_lt_of_ge hr) hh
end CC2.Composite
end
