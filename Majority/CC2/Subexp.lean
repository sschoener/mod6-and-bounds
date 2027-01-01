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
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.Subexp
variable {n : ℕ}

theorem dot_add {K : Type} [CommRing K] (a b : Fin n → K) (x : Cube n) :
    dot (a + b) x = dot a x + dot b x := by
  simp only [dot, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl; intro j _; split_ifs <;> simp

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

/-- Index set: support size `k < D`, a support `S` of that size, and a vector on `S`. -/
def index (K : Type) [Zero K] [Fintype K] [DecidableEq K] (n D : ℕ) :
    Finset (ℕ × Finset (Fin n) × (Fin n → K)) :=
  ((range D) ×ˢ univ ×ˢ univ).filter (fun t => t.2.1.card = t.1 ∧ t.2.2 ∈ supp K t.2.1)

theorem sum_index {K M : Type} [Zero K] [Fintype K] [DecidableEq K] [AddCommMonoid M]
    (D : ℕ) (F : ℕ × Finset (Fin n) × (Fin n → K) → M) :
    ∑ t ∈ index K n D, F t =
      ∑ k ∈ range D, ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        ∑ β ∈ supp K S, F (k, S, β) := by
  rw [index, sum_filter, sum_product]
  apply sum_congr rfl; intro k _
  rw [sum_product, powersetCard_eq_filter, powerset_univ, sum_filter]
  apply sum_congr rfl; intro S _
  by_cases hS : S.card = k
  · simp only [hS, true_and, if_true]
    rw [← sum_filter]; congr 1; ext β; simp
  · simp [hS]

theorem card_index (K : Type) [Zero K] [Fintype K] [DecidableEq K] (D : ℕ) :
    (index K n D).card = ∑ k ∈ range D, n.choose k * Fintype.card K ^ k := by
  rw [card_eq_sum_ones, sum_index]
  apply sum_congr rfl; intro k _
  have : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      ∑ β ∈ supp K S, (1 : ℕ) = Fintype.card K ^ k := by
    intro S hS; rw [← card_eq_sum_ones, card_supp, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

theorem geom_le (m D : ℕ) : ∑ k ∈ range D, m ^ k ≤ (m + 1) ^ D := by
  rw [add_pow]
  apply le_trans (sum_le_sum_of_subset (range_subset.mpr (Nat.le_succ D)))
  apply sum_le_sum; intro k hk
  rw [one_pow, mul_one]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by simp at hk; omega))

theorem card_index_le (K : Type) [Zero K] [Fintype K] [DecidableEq K] (D : ℕ) :
    (index K n D).card ≤ (Fintype.card K * n + 1) ^ D := by
  rw [card_index]
  refine le_trans (sum_le_sum fun k _ => ?_) (geom_le _ D)
  rw [mul_pow, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow n k)
section Main
variable (n)

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
end Main
end CC2.Subexp
end
