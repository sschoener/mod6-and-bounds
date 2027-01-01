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
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.BlockSubexp
import CC2.Circuit
import CC2.Degree
import CC2.Goal
import CC2.Model
import CC2.Subexp
import CC2.SubexpSharp
import CC2.SymmetricBound
open Finset
open scoped Classical
noncomputable section
namespace CC2.BlockSymmetry
open Subexp SubexpSharp BlockSubexp SymmetricBound
variable {n m : ℕ}

/-- A permutation of the inputs respects the blocks when it maps every block onto a block. -/
def Respects (blk : Fin n → Fin m) (π : Equiv.Perm (Fin n)) :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i, blk (π i) = σ (blk i)

/-- A `MOD6` circuit is block-symmetric when every permutation of the inputs that respects the
blocks permutes its gates. With one block per input this is `SymmetricMOD`. -/
def BlockSymmetricMOD {s : ℕ} (blk : Fin n → Fin m) (C : Fin s → MOD6 n) :=
  ∀ π, Respects blk π → ∃ ρ : Equiv.Perm (Fin s), ∀ i, C (ρ i) = permMOD π (C i)

theorem symmetric_of_id {s : ℕ} (C : Fin s → MOD6 n) (h : BlockSymmetricMOD id C) :
    SymmetricMOD C := fun π => h π ⟨π, fun _ => rfl⟩

theorem respects_symm {blk : Fin n → Fin m} {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)}
    (h : ∀ i, blk (π i) = σ (blk i)) (i : Fin n) : blk (π.symm i) = σ.symm (blk i) := by
  rw [Equiv.eq_symm_apply, ← h, Equiv.apply_symm_apply]
section Index
variable (blk : Fin n → Fin m) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m))

/-- Move a set of blocks and a form on their inputs along `π`: the permuted gate reads `β ∘ π`,
which lives on the blocks `σ⁻¹ T`. -/
def move {K : Type} (t : ℕ × Finset (Fin m) × (Fin n → K)) : ℕ × Finset (Fin m) × (Fin n → K) :=
  (t.1, t.2.1.map σ.symm.toEmbedding, t.2.2 ∘ π)
variable {blk π σ}

theorem pre_move (h : ∀ i, blk (π i) = σ (blk i)) (T : Finset (Fin m)) (i : Fin n) :
    i ∈ pre blk (T.map σ.symm.toEmbedding) ↔ π i ∈ pre blk T := by
  simp only [pre, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm, h]

theorem card_pre_move (h : ∀ i, blk (π i) = σ (blk i)) (T : Finset (Fin m)) :
    (pre blk (T.map σ.symm.toEmbedding)).card = (pre blk T).card := by
  refine card_bij (fun i _ => π i) (fun i hi => (pre_move h T i).mp hi)
    (fun _ _ _ _ e => π.injective e) (fun j hj => ⟨π.symm j, ?_, by simp⟩)
  rw [pre_move h]; simpa using hj

theorem move_mem {K : Type} [Zero K] [Fintype K] [DecidableEq K] {D : ℕ}
    (h : ∀ i, blk (π i) = σ (blk i)) {t : ℕ × Finset (Fin m) × (Fin n → K)}
    (ht : t ∈ bindex blk K D) : move π σ t ∈ bindex blk K D := by
  simp only [bindex, mem_filter, mem_product, mem_range, mem_univ, and_true] at ht ⊢
  obtain ⟨hD, hc, hs⟩ := ht
  refine ⟨hD, by simp [move, hc], ?_⟩
  rw [mem_supp] at hs ⊢
  intro i hi
  exact hs (π i) (by rwa [← pre_move h])

theorem move_move {K : Type} (t : ℕ × Finset (Fin m) × (Fin n → K)) :
    move π.symm σ.symm (move π σ t) = t := by
  obtain ⟨k, T, β⟩ := t
  simp only [move, map_map, Prod.mk.injEq, true_and]
  constructor
  · ext j; simp
  · funext i; simp

/-- The relabelling of the index set `bindex` along a block-respecting permutation. -/
def moveEquiv (K : Type) [Zero K] [Fintype K] [DecidableEq K] (D : ℕ)
    (h : ∀ i, blk (π i) = σ (blk i)) : ↥(bindex blk K D) ≃ ↥(bindex blk K D) where
  toFun t := ⟨move π σ t.1, move_mem h t.2⟩
  invFun t := ⟨move π.symm σ.symm t.1, move_mem (respects_symm h) t.2⟩
  left_inv t := Subtype.ext (move_move t.1)
  right_inv t := Subtype.ext (by
    have := move_move (π := π.symm) (σ := σ.symm) t.1
    simpa using this)
end Index
end CC2.BlockSymmetry
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.BlockSymmetry
open Subexp SubexpSharp BlockSubexp SymmetricBound
variable {n m : ℕ}
section Gates
variable (blk : Fin n → Fin m) (D₂ D₃ : ℕ) (c₂ : ℕ → Bit) (c₃ : ℕ → Trit)

theorem gate₂_move {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)}
    (t : ℕ × Finset (Fin m) × (Fin n → Trit)) :
    BlockSubexp.gate₂ c₂ (move π σ t) = perm π (BlockSubexp.gate₂ c₂ t) := rfl

theorem gate₃_move {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)}
    (h : ∀ i, blk (π i) = σ (blk i)) (t : ℕ × Finset (Fin m) × (Fin n → Bit)) :
    BlockSubexp.gate₃ blk c₃ (move π σ t) = perm π (BlockSubexp.gate₃ blk c₃ t) := by
  simp only [BlockSubexp.gate₃, perm, move, card_pre_move h]
  rfl

theorem gates_respect {π : Equiv.Perm (Fin n)} (hπ : Respects blk π) :
    ∃ ρ : Equiv.Perm (ι blk D₂ D₃), ∀ i,
      BlockSubexp.gates blk D₂ D₃ c₂ c₃ (ρ i) = perm π (BlockSubexp.gates blk D₂ D₃ c₂ c₃ i) := by
  obtain ⟨σ, h⟩ := hπ
  refine ⟨Equiv.sumCongr (moveEquiv Trit D₂ h) (moveEquiv Bit D₃ h), ?_⟩
  rintro (t | t)
  · exact gate₂_move c₂ t.1
  · exact gate₃_move blk c₃ h t.1
end Gates
end CC2.BlockSymmetry
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.BlockSymmetry
open Subexp SubexpSharp BlockSubexp SymmetricBound
variable {n m : ℕ}
section Encode
variable {s : ℕ}

/-- The pairing of gates and parts used by `encode`. -/
def pairing (s : ℕ) : (Fin s × Fin 3) ≃ Fin (s * 3) := Fintype.equivFinOfCardEq (by simp)

/-- The `MOD6` circuit of `SubexpSharp.encode3`, written out. -/
def encode (C : Fin s → Gate n) : Fin (s * 3) → MOD6 n :=
  (fun z : Fin s × Fin 3 => SubexpSharp.part (C z.1) z.2) ∘ (pairing s).symm

theorem encode_computes (C : Fin s → Gate n) (h : Solves C) : ComputesAND (encode C) := by
  obtain ⟨S, hS⟩ := (model C).mpr h
  refine ⟨-(∑ i, (C i).eval (origin n)), S, fun x => ?_⟩
  rw [encode, ← Equiv.sum_comp (pairing s), Fintype.sum_prod_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, parts_eval]
  rw [← sub_eq_add_neg]
  change score C (flipInput x) ∈ S ↔ _
  rw [hS]
  simp [flipInput, funext_iff]

theorem part_perm (π : Equiv.Perm (Fin n)) (g : Gate n) (c : Fin 3) :
    SubexpSharp.part (perm π g) c = permMOD π (SubexpSharp.part g c) := by
  have hw : wire6 (perm π g) = wire6 g ∘ π := rfl
  have hs : ∑ i, wire6 g (π i) = ∑ i, wire6 g i := Equiv.sum_comp π _
  simp only [SubexpSharp.part, permMOD, hw, Function.comp_apply, hs]
  rfl

theorem encode_respects (C : Fin s → Gate n) {π : Equiv.Perm (Fin n)} {ρ : Equiv.Perm (Fin s)}
    (h : ∀ i, C (ρ i) = perm π (C i)) :
    ∃ ρ' : Equiv.Perm (Fin (s * 3)), ∀ j, encode C (ρ' j) = permMOD π (encode C j) := by
  refine ⟨(pairing s).symm.trans ((Equiv.prodCongr ρ (Equiv.refl _)).trans (pairing s)), ?_⟩
  intro j
  simp only [encode, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, h, part_perm]
  rfl
end Encode
end CC2.BlockSymmetry
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.BlockSymmetry
open Subexp SubexpSharp BlockSubexp SymmetricBound
variable {n m : ℕ}
section Moduli
variable (blk : Fin n → Fin m) (r t : ℕ)

/-- **Block-symmetric block circuit.** `BlockSubexp.and_blocks` with a circuit that every
block-respecting permutation of the inputs maps to itself. -/
theorem and_blocks_symmetric (b : ℕ) (hb : ∀ T, (pre blk T).card ≤ b * T.card)
    (h : m < 2 ^ r * 3 ^ t) :
    ∃ s ≤ 3 * (∑ k ∈ range (2 ^ r), m.choose k * 3 ^ (b * k) +
        ∑ k ∈ range (3 ^ t), m.choose k * 2 ^ (b * k)),
      ∃ C : Fin s → MOD6 n, ComputesAND C ∧ BlockSymmetricMOD blk C := by
  refine ⟨_, ?_, encode (BlockSubexp.circuit blk r t),
    encode_computes _ (circuit_solves blk r t h), ?_⟩
  · have h2 := card_bindex_le blk Trit (2 ^ r) b (by simp) hb
    have h3 := card_bindex_le blk Bit (3 ^ t) b (by simp) hb
    simp only [ZMod.card] at h2 h3
    simp only [BlockSubexp.ι, Fintype.card_sum, Fintype.card_coe]
    omega
  · intro π hπ
    obtain ⟨ρ, hρ⟩ := gates_respect blk (2 ^ r) (3 ^ t) (coef (BlockSubexp.H₂ m r))
      (coef (BlockSubexp.H₃ m t)) hπ
    let e := Fintype.equivFin (BlockSubexp.ι blk (2 ^ r) (3 ^ t))
    refine encode_respects (ρ := e.symm.trans (ρ.trans e)) _ (fun i => ?_)
    simp only [BlockSubexp.circuit, Function.comp_apply, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    exact hρ _
end Moduli
end CC2.BlockSymmetry
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.BlockSymmetry
open Subexp SubexpSharp BlockSubexp SymmetricBound
variable {n m : ℕ}
section Consecutive
variable (n b : ℕ)

/-- **Blocks of size `⌊log₂ n⌋`, block-symmetric.** For n ≥ 2 let `b = ⌊log₂ n⌋`,
`m = ⌈n/b⌉` and `M = ⌊√(6m)⌋`. AND on n inputs is computed by a weighted depth-two `MOD6` circuit
with at most `6M·n^(3M)` gates which every permutation of the inputs mapping the blocks of b
consecutive inputs onto blocks maps to itself. -/
theorem and_log_blocks_symmetric (hn : 2 ≤ n) :
    ∃ s ≤ 6 * Nat.sqrt (6 * nb n (Nat.log 2 n)) * n ^ (3 * Nat.sqrt (6 * nb n (Nat.log 2 n))),
      ∃ C : Fin s → MOD6 n, ComputesAND C ∧
        BlockSymmetricMOD (cblk n (Nat.log 2 n) (Nat.log_pos (by norm_num) hn)) C := by
  set b := Nat.log 2 n
  have hb : 0 < b := Nat.log_pos (by norm_num) hn
  set m := nb n b
  set M := Nat.sqrt (6 * m)
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (div_lt_nb n b hb ⟨0, by omega⟩)
  obtain ⟨r, t, hr, ht, h⟩ := moduli hm
  obtain ⟨s, hs, C, hC, hsym⟩ := and_blocks_symmetric (cblk n b hb) r t b (cblk_pre n b hb) h
  refine ⟨s, le_trans hs ?_, C, hC, hsym⟩
  -- the same estimate as `and_block` and `and_log_blocks`
  have h₂ : 2 ^ r ≤ M := Nat.le_sqrt'.mpr (by rw [← pow_mul, mul_comm, pow_mul]; simpa using hr)
  have h₃ : 3 ^ t ≤ M := Nat.le_sqrt'.mpr (by rw [← pow_mul, mul_comm, pow_mul]; simpa using ht)
  have hmn : m ≤ n := by
    show nb n b ≤ n
    unfold nb
    apply Nat.div_le_of_le_mul
    have : 1 ≤ n := by omega
    have h1 : 1 ≤ b := hb
    have h2 : (b - 1) * (n - 1) + (n + b - 1) = b * n := by
      zify [h1, this, (by omega : 1 ≤ n + b)]
      ring
    omega
  have h3b : 3 ^ b ≤ n ^ 2 := by
    calc 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by norm_num) b
      _ = (2 ^ b) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
  have hX : m * 3 ^ b ≤ n ^ 3 := by
    rw [show n ^ 3 = n * n ^ 2 by ring]; exact Nat.mul_le_mul hmn h3b
  have hn1 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega)
  have term : ∀ k ≤ M, ∀ c ≤ 3, m.choose k * c ^ (b * k) ≤ (n ^ 3) ^ M := by
    intro k hk c hc
    calc m.choose k * c ^ (b * k) ≤ m ^ k * (3 ^ b) ^ k := by
          rw [pow_mul]
          exact Nat.mul_le_mul (Nat.choose_le_pow m k)
            (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc b) k)
      _ = (m * 3 ^ b) ^ k := by rw [← mul_pow]
      _ ≤ (n ^ 3) ^ k := Nat.pow_le_pow_left hX k
      _ ≤ (n ^ 3) ^ M := Nat.pow_le_pow_right hn1 hk
  have s2 : ∑ k ∈ range (2 ^ r), m.choose k * 3 ^ (b * k) ≤ M * (n ^ 3) ^ M := by
    calc _ ≤ ∑ k ∈ range (2 ^ r), (n ^ 3) ^ M :=
          sum_le_sum fun k hk => term k (by simp at hk; omega) 3 le_rfl
      _ ≤ M * (n ^ 3) ^ M := by
          rw [sum_const, card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ h₂
  have s3 : ∑ k ∈ range (3 ^ t), m.choose k * 2 ^ (b * k) ≤ M * (n ^ 3) ^ M := by
    calc _ ≤ ∑ k ∈ range (3 ^ t), (n ^ 3) ^ M :=
          sum_le_sum fun k hk => term k (by simp at hk; omega) 2 (by norm_num)
      _ ≤ M * (n ^ 3) ^ M := by
          rw [sum_const, card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ h₃
  rw [← pow_mul] at s2 s3
  nlinarith
end Consecutive
end CC2.BlockSymmetry
end
