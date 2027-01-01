import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Circuit
import CC2.Degree
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.Subexp
variable {n : ℕ}

theorem choose_add_pow (p r V k : ℕ) [hp : Fact p.Prime] (hk : k < p ^ r) :
    (((p ^ r + V).choose k : ℕ) : ZMod p) = ((V.choose k : ℕ) : ZMod p) := by
  rw [Nat.add_choose_eq, Nat.cast_sum]
  rw [Finset.sum_eq_single (0, k)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hij
      exact hne (by simp [hij])
    have hd : p ∣ (p ^ r).choose i :=
      Nat.Prime.dvd_choose_pow hp.out hi (by simp at hij; omega)
    rw [Nat.cast_mul, (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd, zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h

theorem choose_mod_pow (p r V k : ℕ) [Fact p.Prime] (hk : k < p ^ r) :
    ((V.choose k : ℕ) : ZMod p) = (((V % p ^ r).choose k : ℕ) : ZMod p) := by
  conv_lhs => rw [← Nat.mod_add_div V (p ^ r)]
  generalize V / p ^ r = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc, add_comm _ (p ^ r), choose_add_pow p r _ k hk, ih]

def coef {R : Type*} [CommRing R] (g : ℕ → R) : ℕ → R
  | v => g v - ∑ k : Fin v, coef g k * ((v.choose k : ℕ) : R)
decreasing_by exact k.isLt

theorem coef_spec {R : Type*} [CommRing R] (g : ℕ → R) {v N : ℕ} (h : v < N) :
    ∑ k ∈ range N, coef g k * ((v.choose k : ℕ) : R) = g v := by
  have hsplit : ∑ k ∈ range N, coef g k * ((v.choose k : ℕ) : R) =
      ∑ k ∈ range (v + 1), coef g k * ((v.choose k : ℕ) : R) := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  rw [hsplit, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  conv_lhs => arg 2; rw [coef]
  rw [Fin.sum_univ_eq_sum_range (fun k => coef g k * ((v.choose k : ℕ) : R))]
  ring

/-- Every function of `V mod pʳ` is a combination of `C(V,k)` with `k < pʳ`. -/
theorem symmetric_rep (p r : ℕ) [Fact p.Prime] (G : ℕ → ZMod p) (V : ℕ) :
    ∑ k ∈ range (p ^ r), coef G k * ((V.choose k : ℕ) : ZMod p) = G (V % p ^ r) := by
  have hp : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  rw [← coef_spec G (Nat.mod_lt V hp)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [choose_mod_pow p r V k (mem_range.mp hk)]

theorem dot_add {K : Type} [CommRing K] (a b : Fin n → K) (x : Cube n) :
    dot (a + b) x = dot a x + dot b x := by
  simp only [dot, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl; intro j _; split_ifs <;> simp

theorem dot_single {K : Type} [CommRing K] (i : Fin n) (c : K) (x : Cube n) (hx : x i = true) :
    dot (Pi.single i c) x = c := by
  simp only [dot]
  rw [Finset.sum_eq_single i]
  · simp [hx]
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem dot_zero_of {K : Type} [CommRing K] (a : Fin n → K) (x : Cube n)
    (h : ∀ j, x j = true → a j = 0) : dot a x = 0 := by
  simp only [dot]
  apply sum_eq_zero; intro j _; split_ifs with hj
  · exact h j hj
  · rfl

/-- Vectors over `K` supported in `S`. -/
def supp (K : Type) [Zero K] [Fintype K] [DecidableEq K] (S : Finset (Fin n)) :
    Finset (Fin n → K) :=
  Fintype.piFinset (fun i => if i ∈ S then (univ : Finset K) else {0})

theorem mem_supp {K : Type} [Zero K] [Fintype K] [DecidableEq K] {S : Finset (Fin n)}
    {a : Fin n → K} : a ∈ supp K S ↔ ∀ i, i ∉ S → a i = 0 := by
  simp only [supp, Fintype.mem_piFinset]
  constructor
  · intro h i hi; have := h i; simpa [hi] using this
  · intro h i; by_cases hi : i ∈ S <;> simp [hi, h]

theorem card_supp (K : Type) [Zero K] [Fintype K] [DecidableEq K] (S : Finset (Fin n)) :
    (supp K S).card = Fintype.card K ^ S.card := by
  simp only [supp, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ S then (univ : Finset K) else {0}).card =
      if i ∈ S then Fintype.card K else 1 := by
    intro i; split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite_mem, univ_inter, prod_const]

theorem shift_supp {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (c : K) {a : Fin n → K}
    (ha : a ∈ supp K S) : a + Pi.single i c ∈ supp K S := by
  rw [mem_supp] at ha ⊢
  intro j hj
  have : j ≠ i := fun h => hj (h ▸ hi)
  simp [ha j hj, Pi.single_apply, this]

theorem sum_shift {K M : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] [AddCommMonoid M]
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (c : K) (f : (Fin n → K) → M) :
    ∑ a ∈ supp K S, f (a + Pi.single i c) = ∑ a ∈ supp K S, f a := by
  apply Finset.sum_nbij' (· + Pi.single i c) (· - Pi.single i c)
  · intro a ha; exact shift_supp hi c ha
  · intro a ha
    have := shift_supp hi (-c) ha
    simpa [sub_eq_add_neg, Pi.single_neg] using this
  · intro a _; simp
  · intro a _; simp
  · intro a _; rfl

/-- Ternary table used for the binary channel. -/
def hA (q : Trit) : Bit := if q = 2 then 0 else 1

/-- Binary table used for the ternary channel. -/
def hB (q : Bit) : Trit := if q = 0 then 1 else 2

theorem sumA (S : Finset (Fin n)) (x : Cube n) :
    ∑ β ∈ supp Trit S, hA (dot β x) = if (∀ i ∈ S, x i = false) then 1 else 0 := by
  split_ifs with h
  · have hz : ∀ β ∈ supp Trit S, hA (dot β x) = 1 := by
      intro β hβ
      rw [dot_zero_of β x]; · rfl
      intro j hj
      apply (mem_supp.mp hβ) j
      intro hjS; have := h j hjS; simp [this] at hj
    rw [sum_congr rfl hz, sum_const, card_supp, nsmul_eq_mul, mul_one]
    simp only [ZMod.card, Nat.cast_pow]
    rw [show ((3 : ℕ) : Bit) = 1 by decide, one_pow]
  · push_neg at h
    obtain ⟨i, hi, hx⟩ := h
    simp only [Bool.not_eq_false] at hx
    have e1 := sum_shift hi (1 : Trit) (fun β => hA (dot β x))
    have e2 := sum_shift hi (2 : Trit) (fun β => hA (dot β x))
    simp only [dot_add, dot_single i _ x hx] at e1 e2
    have key : ∀ β ∈ supp Trit S,
        hA (dot β x) + hA (dot β x + 1) + hA (dot β x + 2) = 0 := by
      intro β _
      generalize dot β x = q
      revert q; decide
    have := sum_congr rfl key
    rw [sum_add_distrib, sum_add_distrib, e1, e2, sum_const_zero] at this
    have h3 : ∀ z : Bit, z + z + z = z := by decide
    rw [h3] at this
    exact this

theorem sumB (S : Finset (Fin n)) (x : Cube n) :
    ∑ α ∈ supp Bit S, hB (dot α x) = if (∀ i ∈ S, x i = false) then 2 ^ S.card else 0 := by
  split_ifs with h
  · have hz : ∀ α ∈ supp Bit S, hB (dot α x) = 1 := by
      intro α hα
      rw [dot_zero_of α x]; · rfl
      intro j hj
      apply (mem_supp.mp hα) j
      intro hjS; have := h j hjS; simp [this] at hj
    rw [sum_congr rfl hz, sum_const, card_supp, nsmul_eq_mul, mul_one]
    simp
  · push_neg at h
    obtain ⟨i, hi, hx⟩ := h
    simp only [Bool.not_eq_false] at hx
    have e1 := sum_shift hi (1 : Bit) (fun α => hB (dot α x))
    simp only [dot_add, dot_single i _ x hx] at e1
    have key : ∀ α ∈ supp Bit S, hB (dot α x) + hB (dot α x + 1) = 0 := by
      intro α _
      generalize dot α x = q
      revert q; decide
    have := sum_congr rfl key
    rw [sum_add_distrib, e1, sum_const_zero] at this
    have h2 : ∀ z : Trit, z + z = 0 → z = 0 := by decide
    exact h2 _ this

/-- Number of false coordinates. -/
def falses (x : Cube n) : ℕ := (univ.filter (fun i => x i = false)).card

theorem count_subsets {R : Type} [CommRing R] (x : Cube n) (k : ℕ) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
      (if (∀ i ∈ S, x i = false) then (1 : R) else 0) = (((falses x).choose k : ℕ) : R) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, falses, ← card_powersetCard]
  congr 2
  ext S
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_iff]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨fun i hi => by simpa using h2 i hi, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun i _ => mem_univ i, h2⟩, fun i hi => by simpa using h1 hi⟩

def lift2 (z : Bit) : ZMod 6 := 3 * (z.val : ZMod 6)
def lift3 (z : Trit) : ZMod 6 := 4 * (z.val : ZMod 6)

theorem to2_lift2 (z : Bit) : to2 (lift2 z) = z := by revert z; decide
theorem to3_lift2 (z : Bit) : to3 (lift2 z) = 0 := by revert z; decide
theorem to2_lift3 (z : Trit) : to2 (lift3 z) = 0 := by revert z; decide
theorem to3_lift3 (z : Trit) : to3 (lift3 z) = z := by revert z; decide

def expo (p m : ℕ) := Nat.log p m + 1

theorem expo_lt (p m : ℕ) (hp : 1 < p) : m < p ^ expo p m := Nat.lt_pow_succ_log_self hp m

theorem expo_le (p m : ℕ) (hm : m ≠ 0) : p ^ expo p m ≤ p * m := by
  rw [expo, pow_succ, mul_comm]
  exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p hm)
section Main
variable (n)

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem falses_origin : falses (origin n) = n := by simp [falses, origin]
end Main
end CC2.Subexp
end
