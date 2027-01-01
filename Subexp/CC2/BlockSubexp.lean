import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Complex.ExponentialBounds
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
import CC2.Goal
import CC2.Model
import CC2.Subexp
import CC2.SubexpSharp
open Finset
open scoped Classical Nat
noncomputable section
namespace CC2.BlockSubexp
open Subexp SubexpSharp
section Blocks
variable {n m : ℕ} (blk : Fin n → Fin m)

/-- The inputs lying in the blocks of `T`. -/
def pre (T : Finset (Fin m)) : Finset (Fin n) := univ.filter (fun i => blk i ∈ T)

/-- The block pattern: block j is true when some input in it is true. -/
def bor (x : Cube n) : Cube m := fun j => decide (∃ i, blk i = j ∧ x i = true)

theorem pre_false (T : Finset (Fin m)) (x : Cube n) :
    (∀ i ∈ pre blk T, x i = false) ↔ (∀ j ∈ T, bor blk x j = false) := by
  simp only [pre, mem_filter, mem_univ, true_and, bor, decide_eq_false_iff_not, not_exists,
    not_and]
  constructor
  · intro h j hj i hi hx
    have := h i (hi ▸ hj)
    rw [this] at hx
    exact Bool.false_ne_true hx
  · intro h i hi
    by_contra hx
    exact h _ hi i rfl (by simpa using hx)

theorem bor_origin : bor blk (origin n) = origin m := by
  funext j
  simp [bor, origin]

theorem eq_origin_of_bor {x : Cube n} (h : bor blk x = origin m) : x = origin n := by
  funext i
  have := congrFun h (blk i)
  simp only [bor, origin, decide_eq_false_iff_not, not_exists, not_and] at this
  simpa [origin] using this i rfl

/-- Index set: `k < D` blocks `T` and a form supported on their inputs. -/
def bindex (K : Type) [Zero K] [Fintype K] [DecidableEq K] (D : ℕ) :
    Finset (ℕ × Finset (Fin m) × (Fin n → K)) :=
  ((range D) ×ˢ univ ×ˢ univ).filter (fun t => t.2.1.card = t.1 ∧ t.2.2 ∈ supp K (pre blk t.2.1))

theorem sum_bindex {K M : Type} [Zero K] [Fintype K] [DecidableEq K] [AddCommMonoid M]
    (D : ℕ) (F : ℕ × Finset (Fin m) × (Fin n → K) → M) :
    ∑ t ∈ bindex blk K D, F t =
      ∑ k ∈ range D, ∑ T ∈ powersetCard k (univ : Finset (Fin m)),
        ∑ β ∈ supp K (pre blk T), F (k, T, β) := by
  rw [bindex, sum_filter, sum_product]
  apply sum_congr rfl; intro k _
  rw [sum_product, powersetCard_eq_filter, powerset_univ, sum_filter]
  apply sum_congr rfl; intro T _
  by_cases hT : T.card = k
  · simp only [hT, true_and, if_true]
    rw [← sum_filter]; congr 1; ext β; simp
  · simp [hT]

theorem card_bindex_le (K : Type) [Zero K] [Fintype K] [DecidableEq K] (D b : ℕ)
    (hK : 0 < Fintype.card K) (hb : ∀ T, (pre blk T).card ≤ b * T.card) :
    (bindex blk K D).card ≤ ∑ k ∈ range D, m.choose k * Fintype.card K ^ (b * k) := by
  rw [card_eq_sum_ones, sum_bindex]
  apply sum_le_sum; intro k _
  have h : ∀ T ∈ powersetCard k (univ : Finset (Fin m)),
      ∑ β ∈ supp K (pre blk T), (1 : ℕ) ≤ Fintype.card K ^ (b * k) := by
    intro T hT
    rw [← card_eq_sum_ones, card_supp]
    apply Nat.pow_le_pow_right hK
    have := hb T
    rwa [(mem_powersetCard.mp hT).2] at this
  refine le_trans (sum_le_sum h) ?_
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
end Blocks
end CC2.BlockSubexp
end

open Finset
open scoped Classical Nat
noncomputable section
namespace CC2.BlockSubexp
open Subexp SubexpSharp
section Circuit
variable {n m : ℕ} (blk : Fin n → Fin m) (D₂ D₃ : ℕ) (c₂ : ℕ → Bit) (c₃ : ℕ → Trit)

def gate₂ (t : ℕ × Finset (Fin m) × (Fin n → Trit)) : Gate n :=
  ⟨0, t.2.2, fun _ q => lift2 (c₂ t.1 * hA q)⟩

def gate₃ (t : ℕ × Finset (Fin m) × (Fin n → Bit)) : Gate n :=
  ⟨t.2.2, 0, fun p _ => lift3 (c₃ t.1 * 2 ^ (pre blk t.2.1).card * hB p)⟩

def ι := ↥(bindex blk Trit D₂) ⊕ ↥(bindex blk Bit D₃)

instance : Fintype (ι blk D₂ D₃) := by unfold ι; infer_instance

def gates : ι blk D₂ D₃ → Gate n
  | Sum.inl t => gate₂ c₂ t.1
  | Sum.inr t => gate₃ blk c₃ t.1

def total (x : Cube n) : ZMod 6 := ∑ i, (gates blk D₂ D₃ c₂ c₃ i).eval x

theorem to2_total (x : Cube n) :
    to2 (total blk D₂ D₃ c₂ c₃ x) =
      ∑ k ∈ range D₂, c₂ k * (((falses (bor blk x)).choose k : ℕ) : Bit) := by
  simp only [total, ι, Fintype.sum_sum_type, gates, Gate.eval, gate₂, gate₃, map_add, map_sum,
    to2_lift2, to2_lift3, sum_const_zero, add_zero]
  rw [Finset.sum_coe_sort (bindex blk Trit D₂)
    (fun t => c₂ t.1 * hA (dot t.2.2 x)), sum_bindex]
  apply sum_congr rfl; intro k _
  simp only [← mul_sum, sumA]
  congr 1
  rw [← count_subsets (bor blk x) k]
  apply sum_congr rfl; intro T _
  simp only [pre_false]

theorem to3_total (x : Cube n) :
    to3 (total blk D₂ D₃ c₂ c₃ x) =
      ∑ k ∈ range D₃, c₃ k * (((falses (bor blk x)).choose k : ℕ) : Trit) := by
  simp only [total, ι, Fintype.sum_sum_type, gates, Gate.eval, gate₂, gate₃, map_add, map_sum,
    to3_lift2, to3_lift3, sum_const_zero, zero_add]
  rw [Finset.sum_coe_sort (bindex blk Bit D₃)
    (fun t => c₃ t.1 * 2 ^ (pre blk t.2.1).card * hB (dot t.2.2 x)), sum_bindex]
  apply sum_congr rfl; intro k _
  simp only [← mul_sum, sumB]
  rw [← count_subsets (bor blk x) k, mul_sum]
  apply sum_congr rfl; intro T _
  simp only [pre_false]
  split_ifs
  · rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
    have : (2 : Trit) ^ 2 = 1 := by decide
    rw [this, one_pow, mul_one]
  · simp
end Circuit
end CC2.BlockSubexp
end

open Finset
open scoped Classical Nat
noncomputable section
namespace CC2.BlockSubexp
open Subexp SubexpSharp
section Moduli
variable {n m : ℕ} (blk : Fin n → Fin m) (r t : ℕ)

def H₂ (m r : ℕ) (u : ℕ) : Bit := if u = m % 2 ^ r then 0 else 1
def H₃ (m t : ℕ) (u : ℕ) : Trit := if u = m % 3 ^ t then 0 else 1

abbrev tot (x : Cube n) : ZMod 6 :=
  total blk (2 ^ r) (3 ^ t) (coef (H₂ m r)) (coef (H₃ m t)) x

theorem isolates (h : m < 2 ^ r * 3 ^ t) (x : Cube n) :
    (to2 (tot blk r t x - tot blk r t (origin n)) = 0 ∧
     to3 (tot blk r t x - tot blk r t (origin n)) = 0) ↔ x = origin n := by
  have e2 : to2 (tot blk r t x - tot blk r t (origin n)) =
      H₂ m r (falses (bor blk x) % 2 ^ r) := by
    rw [map_sub, to2_total, to2_total, symmetric_rep, symmetric_rep, bor_origin, falses_origin]
    simp [H₂]
  have e3 : to3 (tot blk r t x - tot blk r t (origin n)) =
      H₃ m t (falses (bor blk x) % 3 ^ t) := by
    rw [map_sub, to3_total, to3_total, symmetric_rep, symmetric_rep, bor_origin, falses_origin]
    simp [H₃]
  rw [e2, e3]
  constructor
  · rintro ⟨h2, h3⟩
    simp only [H₂, H₃, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at h2 h3
    have hc : (2 ^ r).Coprime (3 ^ t) :=
      Nat.coprime_pow_primes _ _ Nat.prime_two Nat.prime_three (by norm_num)
    have hm : falses (bor blk x) ≡ m [MOD 2 ^ r * 3 ^ t] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h2, h3⟩
    have hle : falses (bor blk x) ≤ m := by
      simpa [falses] using card_le_univ (univ.filter (fun j => bor blk x j = false))
    have heq := hm.eq_of_lt_of_lt (lt_of_le_of_lt hle h) h
    have hu : univ.filter (fun j => bor blk x j = false) = univ :=
      Finset.eq_univ_of_card _ (by simpa [falses] using heq)
    apply eq_origin_of_bor blk
    funext j
    have := (Finset.ext_iff.mp hu j).mpr (mem_univ j)
    simpa [origin] using this
  · rintro rfl
    simp [H₂, H₃, bor_origin, falses_origin]

def circuit : Fin (Fintype.card (ι blk (2 ^ r) (3 ^ t))) → Gate n :=
  gates blk (2 ^ r) (3 ^ t) (coef (H₂ m r)) (coef (H₃ m t)) ∘ (Fintype.equivFin _).symm

theorem circuit_solves (h : m < 2 ^ r * 3 ^ t) : Solves (circuit blk r t) := by
  unfold Solves Isolates
  intro x
  have hs : ∀ y, ∑ i, (circuit blk r t i).eval y = tot blk r t y := fun y =>
    Equiv.sum_comp (Fintype.equivFin (ι blk (2 ^ r) (3 ^ t))).symm
      (fun i => (gates blk (2 ^ r) (3 ^ t) (coef (H₂ m r)) (coef (H₃ m t)) i).eval y)
  have e : score (circuit blk r t) x = tot blk r t x - tot blk r t (origin n) := by
    unfold score
    rw [hs, hs]
    rfl
  rw [Function.comp_apply, Function.comp_apply, e]
  exact isolates blk r t h x

/-- **Block circuit.** For any partition of the inputs into m blocks of at most b inputs and
`m < 2ʳ3ᵗ`, AND is computed by a weighted depth-two `MOD6` circuit with at most
`3(∑_{k<2ʳ} C(m,k)·3^(bk) + ∑_{k<3ᵗ} C(m,k)·2^(bk))` gates. -/
theorem and_blocks (b : ℕ) (hb : ∀ T, (pre blk T).card ≤ b * T.card) (h : m < 2 ^ r * 3 ^ t) :
    ∃ s ≤ 3 * (∑ k ∈ range (2 ^ r), m.choose k * 3 ^ (b * k) +
        ∑ k ∈ range (3 ^ t), m.choose k * 2 ^ (b * k)),
      ∃ C : Fin s → MOD6 n, ComputesAND C := by
  obtain ⟨D, hD⟩ := encode3 (circuit blk r t) (circuit_solves blk r t h)
  refine ⟨_, ?_, D, hD⟩
  have h2 := card_bindex_le blk Trit (2 ^ r) b (by simp) hb
  have h3 := card_bindex_le blk Bit (3 ^ t) b (by simp) hb
  simp only [ZMod.card] at h2 h3
  simp only [ι, Fintype.card_sum, Fintype.card_coe]
  omega
end Moduli
end CC2.BlockSubexp
end

open Finset
open scoped Classical Nat
noncomputable section
namespace CC2.BlockSubexp
open Subexp SubexpSharp
section Consecutive
variable (n b : ℕ)

/-- Number of blocks of b consecutive inputs, `⌈n/b⌉`. -/
def nb : ℕ := (n + b - 1) / b

theorem div_lt_nb (hb : 0 < b) (i : Fin n) : i.val / b < nb n b := by
  unfold nb
  have e : (i.val + b) / b = i.val / b + 1 := Nat.add_div_right _ hb
  have : (i.val + b) / b ≤ (n + b - 1) / b := Nat.div_le_div_right (by omega)
  omega

/-- Input i lies in block `⌊i/b⌋`. -/
def cblk (hb : 0 < b) (i : Fin n) : Fin (nb n b) := ⟨i.val / b, div_lt_nb n b hb i⟩

theorem cblk_pre (hb : 0 < b) (T : Finset (Fin (nb n b))) :
    (pre (cblk n b hb) T).card ≤ b * T.card := by
  have hsub : pre (cblk n b hb) T ⊆ T.biUnion (fun j => pre (cblk n b hb) {j}) := by
    intro i hi
    simp only [pre, mem_filter, mem_univ, true_and] at hi
    simp only [mem_biUnion, pre, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨_, hi, rfl⟩
  have hone : ∀ j, (pre (cblk n b hb) {j}).card ≤ b := by
    intro j
    have := card_le_card_of_injOn (fun i : Fin n => i.val % b) (t := range b)
      (s := pre (cblk n b hb) {j}) (fun i _ => mem_range.mpr (Nat.mod_lt _ hb)) (by
        intro i hi i' hi' he
        simp only [pre, mem_filter, mem_univ, true_and, mem_singleton, coe_filter,
          Set.mem_setOf_eq, cblk] at hi hi'
        have h1 : i.val / b = j.val := congrArg Fin.val hi
        have h2 : i'.val / b = j.val := congrArg Fin.val hi'
        have := Nat.div_add_mod i.val b
        have := Nat.div_add_mod i'.val b
        simp only at he
        apply Fin.ext
        rw [← Nat.div_add_mod i.val b, ← Nat.div_add_mod i'.val b, h1, h2, he])
    simpa using this
  calc (pre (cblk n b hb) T).card ≤ (T.biUnion (fun j => pre (cblk n b hb) {j})).card :=
        card_le_card hsub
    _ ≤ ∑ j ∈ T, (pre (cblk n b hb) {j}).card := card_biUnion_le
    _ ≤ ∑ j ∈ T, b := sum_le_sum fun j _ => hone j
    _ = b * T.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Blocks of size b.** With `m = ⌈n/b⌉` and `M = ⌊√(6m)⌋`, AND on n inputs is computed by a
weighted depth-two `MOD6` circuit with at most `6M·(m·3ᵇ)ᴹ` gates. -/
theorem and_block (hb : 0 < b) (hn : 0 < n) :
    ∃ s ≤ 6 * Nat.sqrt (6 * nb n b) * (nb n b * 3 ^ b) ^ Nat.sqrt (6 * nb n b),
      ∃ C : Fin s → MOD6 n, ComputesAND C := by
  set m := nb n b
  set M := Nat.sqrt (6 * m)
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (div_lt_nb n b hb ⟨0, hn⟩)
  obtain ⟨r, t, hr, ht, h⟩ := moduli hm
  obtain ⟨s, hs, C, hC⟩ := and_blocks (cblk n b hb) r t b (cblk_pre n b hb) h
  refine ⟨s, le_trans hs ?_, C, hC⟩
  have h₂ : 2 ^ r ≤ M := Nat.le_sqrt'.mpr (by rw [← pow_mul, mul_comm, pow_mul]; simpa using hr)
  have h₃ : 3 ^ t ≤ M := Nat.le_sqrt'.mpr (by rw [← pow_mul, mul_comm, pow_mul]; simpa using ht)
  set X := m * 3 ^ b
  have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have term : ∀ k ≤ M, ∀ c ≤ 3, m.choose k * c ^ (b * k) ≤ X ^ M := by
    intro k hk c hc
    calc m.choose k * c ^ (b * k) ≤ m ^ k * (3 ^ b) ^ k := by
          rw [pow_mul]
          exact Nat.mul_le_mul (Nat.choose_le_pow m k)
            (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc b) k)
      _ = X ^ k := by rw [← mul_pow]
      _ ≤ X ^ M := Nat.pow_le_pow_right hX hk
  have s2 : ∑ k ∈ range (2 ^ r), m.choose k * 3 ^ (b * k) ≤ M * X ^ M := by
    calc _ ≤ ∑ k ∈ range (2 ^ r), X ^ M :=
          sum_le_sum fun k hk => term k (by simp at hk; omega) 3 le_rfl
      _ ≤ M * X ^ M := by rw [sum_const, card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ h₂
  have s3 : ∑ k ∈ range (3 ^ t), m.choose k * 2 ^ (b * k) ≤ M * X ^ M := by
    calc _ ≤ ∑ k ∈ range (3 ^ t), X ^ M :=
          sum_le_sum fun k hk => term k (by simp at hk; omega) 2 (by norm_num)
      _ ≤ M * X ^ M := by rw [sum_const, card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ h₃
  linarith

/-- **Blocks of size `⌊log₂ n⌋`.** For n ≥ 2 let `b = ⌊log₂ n⌋`, `m = ⌈n/b⌉` and
`M = ⌊√(6m)⌋`. AND on n inputs is computed by a weighted depth-two `MOD6` circuit with at most
`6M·n^(3M)` gates. Since `M² ≤ 6m ≤ 6n/b + 6`, this is `2^((3√6 + o(1))·√(n·log₂ n))`. -/
theorem and_log_blocks (hn : 2 ≤ n) :
    ∃ s ≤ 6 * Nat.sqrt (6 * nb n (Nat.log 2 n)) * n ^ (3 * Nat.sqrt (6 * nb n (Nat.log 2 n))),
      ∃ C : Fin s → MOD6 n, ComputesAND C := by
  set b := Nat.log 2 n
  have hb : 0 < b := Nat.log_pos (by norm_num) hn
  obtain ⟨s, hs, C, hC⟩ := and_block n b hb (by omega)
  refine ⟨s, le_trans hs ?_, C, hC⟩
  have hm : nb n b ≤ n := by
    unfold nb
    apply Nat.div_le_of_le_mul
    have : 1 ≤ n := by omega
    have h1 : 1 ≤ b := hb
    have h2 : (b - 1) * (n - 1) + (n + b - 1) = b * n := by
      zify [h1, this, (by omega : 1 ≤ n + b)]
      ring
    omega
  have h3 : 3 ^ b ≤ n ^ 2 := by
    calc 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by norm_num) b
      _ = (2 ^ b) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
  apply Nat.mul_le_mul_left
  rw [pow_mul, show n ^ 3 = n * n ^ 2 by ring]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hm h3) _
end Consecutive
end CC2.BlockSubexp
end
