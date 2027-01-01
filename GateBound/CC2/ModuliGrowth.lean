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
import CC2.CompositeGrowth
import CC2.Degree
import CC2.GateBound
import CC2.Intervals
import CC2.Model
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
open CC2.GateBound CC2.GateBound.Growth.Intervals
variable {ρ n m t w s k l d N : ℕ} {K : Type} [CommRing K]

/-- `Tied.linear` for forms over a commutative ring. -/
theorem tied_linear {f : Cube k → Cube n} (hf : Tied f) (a : Fin n → K) :
    ∃ b : Fin k → K, ∀ y, dot a (f y) = dot b y := by
  have he (i : Fin n) : ∃ v : Fin k → K, ∀ y,
      (if f y i then a i else 0) = dot v y := by
    rcases hf i with hz|⟨j,hj⟩
    · exact ⟨0,fun y => by simp [hz,dot]⟩
    refine ⟨fun l => if l = j then a i else 0, fun y => ?_⟩
    rw [hj,dot,sum_eq_single j]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  choose v hv using he
  refine ⟨fun j => ∑ i, v i j, fun y => ?_⟩
  unfold dot
  simp_rw [hv, dot]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases y i <;> simp

/-- The number of switches on which the form vanishes. -/
def silent (b : Fin n → K) (f : Cube k → Cube n) : ℕ :=
  (univ.filter fun j : Fin k => dot b (f (single j)) = 0).card

theorem silent_spec (b : Fin n → K) (f : Cube k → Cube n) :
    ∃ S : Finset (Fin k), S.card = silent b f ∧ ∀ j ∈ S, dot b (f (single j)) = 0 :=
  ⟨univ.filter fun j => dot b (f (single j)) = 0, rfl, fun _ hj => (mem_filter.mp hj).2⟩

theorem silent_join (b : Fin (n+m) → K) {f : Cube k → Cube n} {g : Cube l → Cube m}
    (hf : Tied f) (hg : Tied g) :
    silent b (joinMask f g) = silent (b ∘ Fin.castAdd m) f + silent (b ∘ Fin.natAdd n) g := by
  unfold silent
  rw [card_filter, card_filter, card_filter, Fin.sum_univ_add]
  congr 1
  · exact sum_congr rfl (fun j _ => by rw [Composite.dot_join_left' hg])
  · exact sum_congr rfl (fun j _ => by rw [Composite.dot_join_right' hf])

def cost (N d : ℕ) (b : Fin n → K) (f : Cube k → Cube n) : ℕ :=
  if N ≤ silent b f then 0 else d^(N-1-silent b f)

theorem cost_le (hd : 1 ≤ d) (b : Fin n → K) (f : Cube k → Cube n) :
    cost N d b f ≤ d^(N-1) := by
  unfold cost; split_ifs
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right hd (Nat.sub_le _ _)

theorem cost_join (hd : 1 ≤ d) (b : Fin (n+m) → K) {f : Cube k → Cube n}
    {g : Cube 1 → Cube m} (hf : Face f) (hg : Face g) :
    cost N d b (joinMask f g) ≤ Composite.price d (cost N d (b ∘ Fin.castAdd m) f)
      (dot (b ∘ Fin.natAdd n) (g (single 0))) := by
  have hs := silent_join b hf.tied hg.tied
  have h1 : silent (b ∘ Fin.natAdd n) g =
      if dot (b ∘ Fin.natAdd n) (g (single 0)) = 0 then 1 else 0 := by
    unfold silent
    rw [card_filter, Fin.sum_univ_one]
  rw [h1] at hs
  unfold cost Composite.price
  rw [hs]
  by_cases hz : dot (b ∘ Fin.natAdd n) (g (single 0)) = 0
  · simp only [if_pos hz]
    by_cases h : N ≤ silent (b ∘ Fin.castAdd m) f + 1
    · simp [h]
    · have h' : ¬ N ≤ silent (b ∘ Fin.castAdd m) f := by omega
      rw [if_neg h, if_neg h']
      have e : N - 1 - silent (b ∘ Fin.castAdd m) f =
          (N - 1 - (silent (b ∘ Fin.castAdd m) f + 1)) + 1 := by omega
      rw [e, pow_succ, Nat.mul_div_cancel _ (by omega)]
  · simp only [if_neg hz, add_zero]; exact le_rfl

theorem remaining (hd : 1 ≤ d) (B : Fin s → Fin n → K) (f : Cube k → Cube n) :
    (univ.filter fun i => ¬ N ≤ silent (B i) f).card ≤ ∑ i, cost N d (B i) f := by
  rw [card_filter]
  apply sum_le_sum; intro i _
  by_cases h : N ≤ silent (B i) f
  · simp [cost, h]
  · simp only [cost, h, if_false, not_false_eq_true, if_true]
    exact Nat.one_le_pow _ _ hd
variable [NeZero ρ]

theorem collisions_mod (f : Fin d → ZMod ρ) :
    d^2 ≤ ρ * ∑ i, ∑ j, if f i = f j then 1 else (0 : ℕ) := by
  let M (z : ZMod ρ) := (univ.filter fun i => f i = z).card
  have ht : ∑ z, M z = d := by
    simpa [M] using sum_fiberwise univ f (fun _ => (1:ℕ))
  have he : (∑ i, ∑ j, if f i = f j then 1 else (0:ℕ)) = ∑ z, (M z)^2 := by
    rw [← sum_fiberwise univ f]
    apply sum_congr rfl
    intro z _
    rw [pow_two,show M z * M z = ∑ _i ∈ univ.filter (fun i => f i = z), M z by simp [M]]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp only [M,card_filter,eq_comm]
  rw [he]
  simpa [ht,ZMod.card] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod ρ => (1:ℕ)) M

theorem zeros_mod (b : Fin d → ZMod ρ) :
    d^2 ≤ ρ * (((pairs d).filter fun p => dot b (interval p) = 0).card + d) := by
  have he : (∑ i, ∑ j, if Composite.prefQ b i = Composite.prefQ b j then 1 else (0:ℕ)) =
      ((pairs d).filter fun p => dot b (interval p) = 0).card + d := by
    rw [card_filter,pairs,sum_filter,Fintype.sum_prod_type]
    conv => rhs; arg 2; rw [show d = ∑ _i : Fin d, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show (1:ℕ) = ∑ j, if i = j then 1 else 0 by simp,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h,Composite.collision_q]
  rw [← he]; exact collisions_mod _

theorem weighted_mod (b : Fin d → ZMod ρ) (c : ℕ) (hd : 2 ≤ d) :
    ρ*d*(∑ p ∈ pairs d, Composite.price d c (dot b (interval p))) ≤
      (pairs d).card*(((ρ-1)*d+ρ)*c) := by
  have hq : 1 ≤ ρ := NeZero.one_le
  let Z := ((pairs d).filter fun p => dot b (interval p) = 0).card
  let M := ((pairs d).filter fun p => ¬dot b (interval p) = 0).card
  have hp := count_pairs d
  have he : Z + M = (pairs d).card := filter_card_add_filter_neg_card_eq_card _
  have hz : d^2 ≤ ρ*(Z+d) := zeros_mod b
  have hn : ρ*M + d^2 ≤ ρ*d^2 := by
    have : ρ*M + ρ*(Z+d) = ρ*d^2 := by rw [← mul_add]; congr 1; omega
    omega
  have hb : ρ*(Z+d*M) ≤ (pairs d).card*((ρ-1)*d+ρ) := by
    obtain ⟨p,rfl⟩ : ∃ p, ρ = p+1 := ⟨ρ-1,by omega⟩
    obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1,by omega⟩
    simp only [Nat.add_sub_cancel] at *
    have hP : (pairs (e+1)).card = (e+1)*e := by
      have := hp; rw [pow_two] at this; nlinarith
    rw [hP]
    have hZ : Z = (e+1)*e - M := by rw [← hP]; omega
    have hN : M ≤ (e+1)*e := by rw [← hP]; omega
    have hNp : (p+1)*M ≤ p*(e+1)^2 := by nlinarith
    rw [hZ]
    have : (p+1)*((e+1)*e - M + (e+1)*M) = (p+1)*((e+1)*e) + (p+1)*(e*M) := by
      zify [hN]; ring
    rw [this]
    nlinarith [Nat.mul_le_mul_left e hNp]
  have hs : (∑ p ∈ pairs d, Composite.price d c (dot b (interval p))) = Z*(c/d)+M*c := by
    unfold Composite.price
    rw [← sum_filter_add_sum_filter_not (pairs d) (fun p => dot b (interval p) = 0)]
    congr 1
    · exact (sum_congr rfl (fun p hp => if_pos (mem_filter.mp hp).2)).trans (by simp [Z])
    · exact (sum_congr rfl (fun p hp => if_neg (mem_filter.mp hp).2)).trans (by simp [M])
  rw [hs]
  have h1 := Nat.mul_le_mul_left Z (Nat.div_mul_le_self c d)
  have h2 := Nat.mul_le_mul_right c hb
  calc ρ*d*(Z*(c/d)+M*c) = ρ*(Z*(c/d*d)) + ρ*(d*M)*c := by ring
    _ ≤ ρ*(Z*c) + ρ*(d*M)*c := by gcongr
    _ = ρ*(Z+d*M)*c := by ring
    _ ≤ (pairs d).card*((ρ-1)*d+ρ)*c := h2
    _ = _ := by ring

/-- One interval of blocks multiplies the total cost by at most ((ρ−1)d+ρ)/(ρd). -/
theorem select_mod (B : Fin s → Fin d → ZMod ρ) (c : Fin s → ℕ) (hd : 2 ≤ d) :
    ∃ p ∈ pairs d, ρ*d*(∑ i, Composite.price d (c i) (dot (B i) (interval p))) ≤
      ((ρ-1)*d+ρ)*∑ i, c i := by
  have hp : (pairs d).Nonempty :=
    ⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_univ _,by simp [Fin.ext_iff]⟩⟩
  by_contra! h
  have hh := sum_lt_sum_of_nonempty hp h
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at hh
  have hr := sum_le_sum (s := univ) (fun i _ => weighted_mod (B i) (c i) hd)
  rw [← mul_sum,← mul_sum,← mul_sum] at hr
  exact (not_lt_of_ge hr) hh
end CC2.Moduli
end
