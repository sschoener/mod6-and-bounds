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
import CC2.HalfSymmetric
import CC2.HalfTernary
import CC2.Model
import CC2.Subexp
import CC2.TopSet
open Finset
open scoped Classical
noncomputable section
namespace CC2.Majority
variable {n k s : ℕ}

/-- The number of true inputs. -/
def ones (x : Cube n) : ℕ := ∑ j, if x j then 1 else 0

/-- Weak majority: the circuit accepts exactly when at least half of the inputs are true. -/
def ComputesMAJ (C : Fin s → MOD6 n) :=
  ∃ (bias : ZMod 6) (accept : Set (ZMod 6)), ∀ x,
    (∑ i, (C i).eval x) + bias ∈ accept ↔ n ≤ 2 * ones x

theorem ones_eq_card (x : Cube n) : ones x = (univ.filter fun j => x j = true).card := by
  simp [ones, Finset.sum_boole]

theorem ones_le (x : Cube n) : ones x ≤ n := by
  rw [ones_eq_card]
  exact (card_le_univ _).trans (by simp)

theorem ones_eq_iff (x : Cube n) : ones x = n ↔ ∀ i, x i = true := by
  rw [ones_eq_card]
  constructor
  · intro h i
    have hu : (univ.filter fun j => x j = true) = univ :=
      (card_eq_iff_eq_univ _).mp (by simpa using h)
    have hi : i ∈ (univ.filter fun j => x j = true) := by rw [hu]; exact mem_univ i
    simpa using hi
  · intro h
    have hu : (univ.filter fun j => x j = true) = univ := by
      ext i; simp [h i]
    rw [hu]; simp

theorem dot_eq_sum {K : Type} [CommRing K] (a : Fin n → K) (x : Cube n) :
    dot a x = ∑ j ∈ univ.filter (fun j => x j = true), a j := by
  simp [dot, Finset.sum_filter]

/-- The input whose true bits are exactly A. -/
def ind (A : Finset (Fin n)) : Cube n := fun j => decide (j ∈ A)

theorem filter_ind (A : Finset (Fin n)) : (univ.filter fun j => ind A j = true) = A := by
  ext j; simp [ind]

theorem ones_ind (A : Finset (Fin n)) : ones (ind A) = A.card := by
  rw [ones_eq_card, filter_ind]

/-- Where an input comes from: a constant, a switch, or a negated switch. -/
inductive Src (k : ℕ) where
  | const (c : Bool)
  | pos (t : Fin k)
  | neg (t : Fin k)

def Src.val : Src k → Cube k → Bool
  | .const c, _ => c
  | .pos t, y => y t
  | .neg t, y => !(y t)

/-- The input of length n produced by the switches y. -/
def sub (σ : Fin n → Src k) (y : Cube k) : Cube n := fun j => (σ j).val y

def Src.shift : Src k → ZMod 6 → ZMod 6
  | .const c, w => if c = true then w else 0
  | .pos _, _ => 0
  | .neg _, w => w

def Src.coef : Src k → Fin k → ZMod 6 → ZMod 6
  | .const _, _, _ => 0
  | .pos u, t, w => if u = t then w else 0
  | .neg u, t, w => if u = t then -w else 0

theorem sum_switch (y : Cube k) (u : Fin k) (v : ZMod 6) :
    (∑ t, if y t = true then (if u = t then v else 0) else 0) = if y u = true then v else 0 := by
  rw [Finset.sum_eq_single u]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · intro h
    exact absurd (mem_univ u) h

theorem Src.term (σ : Src k) (w : ZMod 6) (y : Cube k) :
    (if σ.val y = true then w else 0) =
      σ.shift w + ∑ t, if y t = true then σ.coef t w else 0 := by
  cases σ with
  | const c => simp [Src.val, Src.shift, Src.coef]
  | pos u => simp only [Src.val, Src.shift, Src.coef, sum_switch, zero_add]
  | neg u =>
    simp only [Src.val, Src.shift, Src.coef, sum_switch]
    by_cases h : y u = true <;> simp [h]

/-- Substitute into a gate. Constants and negations move into the bias. -/
def subst (g : MOD6 n) (σ : Fin n → Src k) : MOD6 k :=
  { g with wire := fun t => ∑ j, (σ j).coef t (g.wire j)
           bias := g.bias + ∑ j, (σ j).shift (g.wire j) }

theorem dot_sub (w : Fin n → ZMod 6) (σ : Fin n → Src k) (y : Cube k) :
    dot w (sub σ y) =
      (∑ j, (σ j).shift (w j)) + dot (fun t => ∑ j, (σ j).coef t (w j)) y := by
  unfold dot sub
  simp only [Src.term]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : y t = true <;> simp [h]

theorem eval_subst (g : MOD6 n) (σ : Fin n → Src k) (y : Cube k) :
    (subst g σ).eval y = g.eval (sub σ y) := by
  simp only [CC2.MOD6.eval, subst, dot_sub]
  congr 2
  ring

/-- The value tested by the output gate. -/
def top (C : Fin s → MOD6 n) (bias : ZMod 6) (x : Cube n) : ZMod 6 :=
  (∑ i, (C i).eval x) + bias

/-- The circuit computes majority through the output test `· + bias ∈ A`. -/
def Computes (C : Fin s → MOD6 n) (bias : ZMod 6) (A : Set (ZMod 6)) :=
  ∀ x, top C bias x ∈ A ↔ n ≤ 2 * ones x

/-- **The binary channel cannot isolate a point of a subcube.** No correctness is assumed. -/
theorem iso2 (C : Fin s → MOD6 n) (bias : ZMod 6) (σ : Fin n → Src k)
    (h : ∀ y : Cube k, to2 (top C bias (sub σ y)) = to2 (top C bias (sub σ fun _ => true)) →
      ∀ t, y t = true) :
    3 ^ k ≤ (3 * s + 2) * ((2 * k + 1) ^ 3 * 2 ^ k) := by
  apply HalfTernary.binary_exp (translate ∘ fun i => subst (C i) σ)
  intro y _
  change to2 (score (translate ∘ fun i => subst (C i) σ) y) = 0 ↔ y = origin k
  rw [TopSet.score_translate _ bias y, map_sub, sub_eq_zero]
  simp only [eval_subst]
  constructor
  · intro hy
    exact (TopSet.flip_all y).mp (h _ hy)
  · rintro rfl
    rw [TopSet.flip_origin]

/-- **The ternary channel cannot isolate a point of a subcube.** -/
theorem iso3 (C : Fin s → MOD6 n) (bias : ZMod 6) (σ : Fin n → Src k)
    (h : ∀ y : Cube k, to3 (top C bias (sub σ y)) = to3 (top C bias (sub σ fun _ => true)) →
      ∀ t, y t = true) :
    2 ^ k ≤ (1 + (2 * s + 1) ^ 2) * (2 * k + 1) ^ 7 := by
  apply HalfSymmetric.ternary_exp (translate ∘ fun i => subst (C i) σ)
  intro y _
  change to3 (score (translate ∘ fun i => subst (C i) σ) y) = 0 ↔ y = origin k
  rw [TopSet.score_translate _ bias y, map_sub, sub_eq_zero]
  simp only [eval_subst]
  constructor
  · intro hy
    exact (TopSet.flip_all y).mp (h _ hy)
  · rintro rfl
    rw [TopSet.flip_origin]

/-- Both exponential inequalities fail at k switches. -/
def Small (s k : ℕ) : Prop :=
  ¬ 3 ^ k ≤ (3 * s + 2) * ((2 * k + 1) ^ 3 * 2 ^ k) ∧
  ¬ 2 ^ k ≤ (1 + (2 * s + 1) ^ 2) * (2 * k + 1) ^ 7

/-- The inputs of block t. -/
def block (β : Fin n → Option (Fin k)) (t : Fin k) : Finset (Fin n) :=
  univ.filter fun j => β j = some t

/-- Switch t controls block t. Every other input keeps its value in x. -/
def down (β : Fin n → Option (Fin k)) (x : Cube n) : Fin n → Src k := fun j =>
  match β j with
  | some t => .pos t
  | none => .const (x j)

/-- Switch t controls block t negatively. Every other input keeps its value in z. -/
def up (β : Fin n → Option (Fin k)) (z : Cube n) : Fin n → Src k := fun j =>
  match β j with
  | some t => .neg t
  | none => .const (z j)

theorem sub_down (β : Fin n → Option (Fin k)) (x : Cube n) (y : Cube k) (j : Fin n) :
    sub (down β x) y j = match β j with
      | some t => y t
      | none => x j := by
  unfold sub down
  cases β j <;> rfl

theorem sub_up (β : Fin n → Option (Fin k)) (z : Cube n) (y : Cube k) (j : Fin n) :
    sub (up β z) y j = match β j with
      | some t => !(y t)
      | none => z j := by
  unfold sub up
  cases β j <;> rfl

theorem down_top (β : Fin n → Option (Fin k)) (x : Cube n)
    (hβ : ∀ j t, β j = some t → x j = true) : sub (down β x) (fun _ => true) = x := by
  funext j
  rw [sub_down]
  cases h : β j with
  | none => rfl
  | some t => exact (hβ j t h).symm

theorem up_top (β : Fin n → Option (Fin k)) (z : Cube n)
    (hβ : ∀ j t, β j = some t → z j = false) : sub (up β z) (fun _ => true) = z := by
  funext j
  rw [sub_up]
  cases h : β j with
  | none => rfl
  | some t => simp [hβ j t h]

/-- Turning a block off lowers the weight by at least its size. -/
theorem down_le (β : Fin n → Option (Fin k)) (x : Cube n)
    (hβ : ∀ j t, β j = some t → x j = true) (y : Cube k) (t : Fin k) (ht : y t = false) :
    ones (sub (down β x) y) + (block β t).card ≤ ones x := by
  rw [ones_eq_card, ones_eq_card, ← card_union_of_disjoint]
  · apply card_le_card
    intro j hj
    simp only [mem_union, mem_filter, mem_univ, true_and, block] at hj ⊢
    rcases hj with hj | hj
    · rw [sub_down] at hj
      cases h : β j with
      | none => rw [h] at hj; exact hj
      | some u => exact hβ j u h
    · exact hβ j t hj
  · rw [disjoint_left]
    intro j hj hj'
    simp only [mem_filter, mem_univ, true_and, block] at hj hj'
    rw [sub_down, hj'] at hj
    simp [ht] at hj

/-- The weight drops by at most the total size of the blocks. -/
theorem down_ge (β : Fin n → Option (Fin k)) (x : Cube n) (y : Cube k) :
    ones x ≤ ones (sub (down β x) y) + ∑ t, (block β t).card := by
  rw [ones_eq_card, ones_eq_card]
  calc (univ.filter fun j => x j = true).card
      ≤ ((univ.filter fun j => sub (down β x) y j = true) ∪
          univ.biUnion (block β)).card := by
        apply card_le_card
        intro j hj
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_biUnion, block] at hj ⊢
        cases h : β j with
        | none => left; rw [sub_down, h]; exact hj
        | some u => right; exact ⟨u, rfl⟩
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)

/-- Turning a block on raises the weight by at least its size. -/
theorem up_ge (β : Fin n → Option (Fin k)) (z : Cube n)
    (hβ : ∀ j t, β j = some t → z j = false) (y : Cube k) (t : Fin k) (ht : y t = false) :
    ones z + (block β t).card ≤ ones (sub (up β z) y) := by
  rw [ones_eq_card, ones_eq_card, ← card_union_of_disjoint]
  · apply card_le_card
    intro j hj
    simp only [mem_union, mem_filter, mem_univ, true_and, block] at hj ⊢
    rw [sub_up]
    rcases hj with hj | hj
    · cases h : β j with
      | none => exact hj
      | some u => rw [hβ j u h] at hj; exact absurd hj (by simp)
    · rw [hj]; simp [ht]
  · rw [disjoint_left]
    intro j hj hj'
    simp only [mem_filter, mem_univ, true_and, block] at hj hj'
    rw [hβ j t hj'] at hj
    exact absurd hj (by simp)

/-- Any set with at least k·d elements contains k disjoint blocks of exactly d elements. -/
theorem exists_blocks (S : Finset (Fin n)) (k d : ℕ) (h : k * d ≤ S.card) :
    ∃ β : Fin n → Option (Fin k), (∀ j t, β j = some t → j ∈ S) ∧
      ∀ t, (block β t).card = d := by
  have hc : Fintype.card (Fin k × Fin d) ≤ Fintype.card S := by simpa using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let β : Fin n → Option (Fin k) := fun j =>
    if hj : ∃ p, (f p : Fin n) = j then some (Classical.choose hj).1 else none
  have hval (p : Fin k × Fin d) : β (f p : Fin n) = some p.1 := by
    have hex : ∃ q, (f q : Fin n) = (f p : Fin n) := ⟨p, rfl⟩
    have hq := f.injective (Subtype.ext (Classical.choose_spec hex))
    simp only [β, dif_pos hex, hq]
  refine ⟨β, ?_, ?_⟩
  · intro j t hjt
    by_cases hj : ∃ p, (f p : Fin n) = j
    · obtain ⟨p, rfl⟩ := hj
      exact (f p).2
    · have hnone : β j = none := dif_neg hj
      rw [hnone] at hjt
      cases hjt
  · intro t
    have himg : block β t = univ.image fun u : Fin d => (f (t, u) : Fin n) := by
      ext j
      simp only [block, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hjt
        by_cases hj : ∃ p, (f p : Fin n) = j
        · obtain ⟨p, rfl⟩ := hj
          rw [hval] at hjt
          have hp : p.1 = t := by simpa using hjt
          exact ⟨p.2, by rw [← hp]⟩
        · have hnone : β j = none := dif_neg hj
          rw [hnone] at hjt
          cases hjt
      · rintro ⟨u, rfl⟩
        exact hval (t, u)
    rw [himg, card_image_of_injective]
    · simp
    · intro u u' huu
      have := f.injective (Subtype.ext huu)
      simpa using this

theorem zeros_card (z : Cube n) : (univ.filter fun j => z j = false).card + ones z = n := by
  rw [ones_eq_card]
  have h := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n)))
    (p := fun j => z j = false)
  simp only [Bool.not_eq_false, card_univ, Fintype.card_fin] at h
  exact h

/-- A reading f of the tested value is blind at k if on every k-cube some setting with a false
switch has the reading of the all-true setting. -/
def Blind (C : Fin s → MOD6 n) (bias : ZMod 6) (k : ℕ) {γ : Type} (f : ZMod 6 → γ) : Prop :=
  ∀ σ : Fin n → Src k, ∃ y : Cube k,
    f (top C bias (sub σ y)) = f (top C bias (sub σ fun _ => true)) ∧ ∃ t, y t = false

theorem blind2 (C : Fin s → MOD6 n) (bias : ZMod 6)
    (hs : ¬ 3 ^ k ≤ (3 * s + 2) * ((2 * k + 1) ^ 3 * 2 ^ k)) : Blind C bias k to2 := by
  intro σ
  by_contra hne
  push_neg at hne
  exact hs (iso2 C bias σ fun y hy t => by simpa using hne y hy t)

theorem blind3 (C : Fin s → MOD6 n) (bias : ZMod 6)
    (hs : ¬ 2 ^ k ≤ (1 + (2 * s + 1) ^ 2) * (2 * k + 1) ^ 7) : Blind C bias k to3 := by
  intro σ
  by_contra hne
  push_neg at hne
  exact hs (iso3 C bias σ fun y hy t => by simpa using hne y hy t)
section Reading
variable {γ : Type} {f : ZMod 6 → γ} {C : Fin s → MOD6 n} {bias : ZMod 6}

/-- **Descent.** A blind reading at an input with at least k true bits recurs at a strictly
smaller weight. Proof: k of the true bits form a cube whose top is x. -/
theorem lower (hb : Blind C bias k f) (x : Cube n) (hx : k ≤ ones x) :
    ∃ y, ones y < ones x ∧ f (top C bias y) = f (top C bias x) := by
  obtain ⟨β, hβ, hsize⟩ := exists_blocks (univ.filter fun j => x j = true) k 1
    (by rw [← ones_eq_card]; omega)
  have hβ' : ∀ j t, β j = some t → x j = true := fun j t h => by simpa using hβ j t h
  obtain ⟨y, hy, t, ht⟩ := hb (down β x)
  rw [down_top β x hβ'] at hy
  have h1 := down_le β x hβ' y t ht
  have h3 := hsize t
  exact ⟨_, by omega, hy⟩

/-- **Ascent.** A blind reading at an input with at least k false bits recurs at a strictly
larger weight. -/
theorem upper (hb : Blind C bias k f) (z : Cube n) (hz : ones z + k ≤ n) :
    ∃ y, ones z < ones y ∧ f (top C bias y) = f (top C bias z) := by
  obtain ⟨β, hβ, hsize⟩ := exists_blocks (univ.filter fun j => z j = false) k 1
    (by have := zeros_card z; omega)
  have hβ' : ∀ j t, β j = some t → z j = false := fun j t h => by simpa using hβ j t h
  obtain ⟨y, hy, t, ht⟩ := hb (up β z)
  rw [up_top β z hβ'] at hy
  have h1 := up_ge β z hβ' y t ht
  have h3 := hsize t
  exact ⟨_, by omega, hy⟩

/-- Every blind reading occurs at weight below k. -/
theorem low (hb : Blind C bias k f) (x : Cube n) :
    ∃ y, ones y < k ∧ f (top C bias y) = f (top C bias x) := by
  induction h : ones x using Nat.strong_induction_on generalizing x with
  | _ w ih =>
    by_cases hw : ones x < k
    · exact ⟨x, hw, rfl⟩
    · obtain ⟨y, hy, he⟩ := lower hb x (by omega)
      obtain ⟨y', hy', he'⟩ := ih (ones y) (by omega) y rfl
      exact ⟨y', hy', he'.trans he⟩

/-- Every blind reading occurs at weight above n − k. -/
theorem high (hb : Blind C bias k f) (x : Cube n) :
    ∃ y, n < ones y + k ∧ f (top C bias y) = f (top C bias x) := by
  induction h : n - ones x using Nat.strong_induction_on generalizing x with
  | _ w ih =>
    by_cases hw : n < ones x + k
    · exact ⟨x, hw, rfl⟩
    · obtain ⟨y, hy, he⟩ := upper hb x (by omega)
      have hy' := ones_le y
      obtain ⟨y', hy'', he'⟩ := ih (n - ones y) (by omega) y rfl
      exact ⟨y', hy'', he'.trans he⟩
end Reading
end CC2.Majority
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Majority
variable {n k s : ℕ}

/-- An accepted value that neither channel separates from the rejected values. -/
def AccMixed (A : Set (ZMod 6)) (a : ZMod 6) : Prop :=
  a ∈ A ∧ (∃ b, b ∉ A ∧ to2 b = to2 a) ∧ (∃ b, b ∉ A ∧ to3 b = to3 a)

/-- A rejected value that neither channel separates from the accepted values. -/
def RejMixed (A : Set (ZMod 6)) (b : ZMod 6) : Prop :=
  b ∉ A ∧ (∃ a, a ∈ A ∧ to2 a = to2 b) ∧ (∃ a, a ∈ A ∧ to3 a = to3 b)
variable {C : Fin s → MOD6 n} {bias : ZMod 6} {A : Set (ZMod 6)}

theorem crt_eq {a b : ZMod 6} (h2 : to2 a = to2 b) (h3 : to3 a = to3 b) : a = b := by
  by_contra h
  rcases TopSet.crt_ne h with h | h
  · exact h h2
  · exact h h3

theorem bit_cases : ∀ p : Bit, p = 0 ∨ p = 1 := by decide

/-- The output test separates light inputs from heavy inputs at k: it rejects every input with
fewer than k true bits and accepts every input with fewer than k false bits. Nothing is assumed
in between. Majority, every threshold from k to n − k + 1 and approximate majority qualify. -/
def Separates (C : Fin s → MOD6 n) (bias : ZMod 6) (A : Set (ZMod 6)) (k : ℕ) : Prop :=
  (∀ x, ones x < k → top C bias x ∉ A) ∧ ∀ x, n < ones x + k → top C bias x ∈ A

/-- Majority separates at every k ≤ ⌈n/2⌉. -/
theorem Computes.separates (hc : Computes C bias A) (hk : 2 * k ≤ n + 1) :
    Separates C bias A k :=
  ⟨fun x hx h => by have := (hc x).mp h; omega, fun x hx => (hc x).mpr (by omega)⟩
namespace Separates

/-- **Accepted values are mixed.** If both inequalities fail at k, the tested value at every
accepted input shares each residue with the value at a rejected input. -/
theorem acc_mixed (h : Separates C bias A k) (hs : Small s k) (x : Cube n)
    (hx : top C bias x ∈ A) : AccMixed A (top C bias x) := by
  obtain ⟨y, hy, he⟩ := low (blind2 C bias hs.1) x
  obtain ⟨y', hy', he'⟩ := low (blind3 C bias hs.2) x
  exact ⟨hx, ⟨_, h.1 y hy, he⟩, ⟨_, h.1 y' hy', he'⟩⟩

/-- **Rejected values are mixed.** -/
theorem rej_mixed (h : Separates C bias A k) (hs : Small s k) (z : Cube n)
    (hz : top C bias z ∉ A) : RejMixed A (top C bias z) := by
  obtain ⟨y, hy, he⟩ := high (blind2 C bias hs.1) z
  obtain ⟨y', hy', he'⟩ := high (blind3 C bias hs.2) z
  exact ⟨hz, ⟨_, h.2 y hy, he⟩, ⟨_, h.2 y' hy', he'⟩⟩

/-- **Normal form.** If the output test separates at k and both inequalities fail at k, then
x is accepted exactly when P(x) = α(Q(x)), where P and Q are the binary and ternary residues
of the tested value. This holds at every input. -/
theorem normal_form (h : Separates C bias A k) (hs : Small s k) :
    ∃ α : Trit → Bit, ∀ x, top C bias x ∈ A ↔ to2 (top C bias x) = α (to3 (top C bias x)) := by
  refine ⟨fun q => if ∃ a, a ∈ A ∧ to3 a = q ∧ to2 a = 1 then 1 else 0, fun x => ?_⟩
  beta_reduce
  constructor
  · intro hv
    obtain ⟨-, -, w, hw, hw3⟩ := h.acc_mixed hs x hv
    have hne : to2 w ≠ to2 (top C bias x) := fun h2 => hw (crt_eq h2 hw3 ▸ hv)
    rcases bit_cases (to2 (top C bias x)) with h0 | h1
    · rw [h0, if_neg]
      rintro ⟨a, ha, ha3, ha2⟩
      have hw1 : to2 w = 1 := (bit_cases (to2 w)).resolve_left fun h => hne (h.trans h0.symm)
      exact hw (crt_eq (hw1.trans ha2.symm) (hw3.trans ha3.symm) ▸ ha)
    · rw [h1, if_pos ⟨_, hv, rfl, h1⟩]
  · intro hx
    by_contra hv
    obtain ⟨-, -, y, hy, hy3⟩ := h.rej_mixed hs x hv
    have hne : to2 y ≠ to2 (top C bias x) := fun h2 => hv (crt_eq h2 hy3 ▸ hy)
    rcases bit_cases (to2 (top C bias x)) with h0 | h1
    · have hy1 : to2 y = 1 := (bit_cases (to2 y)).resolve_left fun h => hne (h.trans h0.symm)
      rw [h0, if_pos ⟨y, hy, hy3, hy1⟩] at hx
      exact absurd hx (by decide)
    · rw [h1] at hx
      split_ifs at hx with hex
      · obtain ⟨a, ha, ha3, ha2⟩ := hex
        exact hv (crt_eq (ha2.trans h1.symm) ha3 ▸ ha)
      · exact absurd hx (by decide)
end Separates
end CC2.Majority
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Majority
variable {n k s : ℕ}
variable {C : Fin s → MOD6 n} {bias : ZMod 6} {A : Set (ZMod 6)}

/-- The input x with the inputs in S set to true. -/
def raise (S : Finset (Fin n)) (x : Cube n) : Cube n := fun j => if j ∈ S then true else x j

theorem filter_raise (S : Finset (Fin n)) (x : Cube n) :
    (univ.filter fun j => raise S x j = true) = (univ.filter fun j => x j = true) ∪ S := by
  ext j
  by_cases hj : j ∈ S <;> simp [raise, hj]

theorem disjoint_raise (S : Finset (Fin n)) (x : Cube n) (hx : ∀ j ∈ S, x j = false) :
    Disjoint (univ.filter fun j => x j = true) S := by
  rw [disjoint_left]
  intro j hj hjS
  simp [hx j hjS] at hj

theorem ones_raise (S : Finset (Fin n)) (x : Cube n) (hx : ∀ j ∈ S, x j = false) :
    ones (raise S x) = ones x + S.card := by
  rw [ones_eq_card, ones_eq_card, filter_raise, card_union_of_disjoint (disjoint_raise S x hx)]

theorem dot_raise {K : Type} [CommRing K] (a : Fin n → K) (S : Finset (Fin n)) (x : Cube n)
    (hx : ∀ j ∈ S, x j = false) : dot a (raise S x) = dot a x + ∑ j ∈ S, a j := by
  rw [dot_eq_sum, dot_eq_sum, filter_raise, sum_union (disjoint_raise S x hx)]
open HalfSymmetric (chi const_mem poly_mem low_mul low_mono indicator_bound chi_zero chi_mul
  split_bit trit_poly)

/-- The ternary channel of c gates is a sum of 2c + 1 characters times quadratics. -/
theorem channel_expansion {M c : ℕ} (F : Fin c → Gate M) :
    ∃ (u : Option (Fin c × Bool) → Fin M → Bit) (p : Option (Fin c × Bool) → Cube M → Trit),
      (∀ j, p j ∈ HalfSymmetric.Low M 2) ∧ ∀ y, to3 (score F y) = ∑ j, chi (u j) y * p j y := by
  let K : Trit := ∑ i, to3 ((F i).eval (fun _ => false))
  let f (i : Fin c) (α : Bit) (v : Trit) : Trit := to3 ((F i).table α v)
  let uQ : Option (Fin c × Bool) → Fin M → Bit
    | none => 0
    | some (_, false) => 0
    | some (i, true) => (F i).a
  let pQ : Option (Fin c × Bool) → Cube M → Trit
    | none => fun _ => -K
    | some (i, false) => fun y => 2 * (f i 0 (dot (F i).b y) + f i 1 (dot (F i).b y))
    | some (i, true) => fun y => 2 * (f i 0 (dot (F i).b y) - f i 1 (dot (F i).b y))
  refine ⟨uQ, pQ, ?_, ?_⟩
  · intro j
    rcases j with _ | ⟨i, _ | _⟩
    · exact const_mem _ _
    · exact poly_mem (fun v => 2 * (f i 0 v + f i 1 v)) _
    · exact poly_mem (fun v => 2 * (f i 0 v - f i 1 v)) _
  · intro y
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, uQ, pQ, chi_zero, one_mul]
    simp only [score, map_sub, map_sum]
    rw [sub_eq_add_neg, add_comm]
    congr 1
    apply sum_congr rfl; intro i _
    change f i (dot (F i).a y) (dot (F i).b y) = _
    rw [split_bit (fun α => f i α (dot (F i).b y)) (dot (F i).a y)]
    simp only [chi]
    ring

/-- A function of a sum of characters times quadratics is a sum of characters times quartics,
indexed by pairs. -/
theorem function_expansion {ι : Type} [Fintype ι] {M : ℕ} (u₀ : ι → Fin M → Bit)
    (p₀ : ι → Cube M → Trit) (hp₀ : ∀ j, p₀ j ∈ HalfSymmetric.Low M 2) (g : Trit → Trit) :
    ∃ (u : Option ι × Option ι → Fin M → Bit) (p : Option ι × Option ι → Cube M → Trit),
      (∀ j, p j ∈ HalfSymmetric.Low M 4) ∧
        ∀ y, g (∑ j, chi (u₀ j) y * p₀ j y) = ∑ j, chi (u j) y * p j y := by
  let u' : Option ι → Fin M → Bit
    | none => 0
    | some j => u₀ j
  let p : Option ι × Option ι → Cube M → Trit
    | (none, none) => fun _ => g 0
    | (none, some j) => (g 2 - g 1) • p₀ j
    | (some _, none) => fun _ => 0
    | (some i, some j) => (2 * g 1 - g 0 - g 2) • (p₀ i * p₀ j)
  refine ⟨fun t => u' t.1 + u' t.2, p, ?_, ?_⟩
  · rintro ⟨_ | i, _ | j⟩
    · show (fun _ => g 0 : Cube M → Trit) ∈ HalfSymmetric.Low M 4
      exact const_mem _ _
    · show (g 2 - g 1) • p₀ j ∈ HalfSymmetric.Low M 4
      exact Submodule.smul_mem _ _ (low_mono (show 2 ≤ 4 by norm_num) (hp₀ j))
    · show (fun _ => 0 : Cube M → Trit) ∈ HalfSymmetric.Low M 4
      exact const_mem _ _
    · show (2 * g 1 - g 0 - g 2) • (p₀ i * p₀ j) ∈ HalfSymmetric.Low M 4
      have h22 := low_mul (hp₀ i) (hp₀ j)
      exact Submodule.smul_mem _ _ h22
  · intro y
    have hsq : (∑ j, chi (u₀ j) y * p₀ j y) ^ 2 =
        ∑ i, ∑ j, chi (u₀ i + u₀ j) y * (p₀ i y * p₀ j y) := by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← chi_mul]; ring
    rw [trit_poly g (∑ j, chi (u₀ j) y * p₀ j y), hsq, Fintype.sum_prod_type]
    simp only [Fintype.sum_option, u', p, add_zero, zero_add, chi_zero, one_mul, mul_zero,
      sum_const_zero, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [mul_sum, mul_sum]
    congr 1
    · congr 1
      exact sum_congr rfl fun j _ => by ring
    · refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring

theorem trit_cases : ∀ q : Trit, q = 0 ∨ q = 1 ∨ q = 2 := by decide

/-- A function 𝔽₃ → 𝔽₂ that is not constant cuts out three consecutive residues modulo 6:
a shift of {2, 3, 4}. Checked over the 8 functions. -/
theorem shift_arc : ∀ a b c : Bit, ¬ (a = b ∧ b = c) → ∃ d : ZMod 6, ∀ t : ZMod 6,
    (to2 t = if to3 t = 0 then a else if to3 t = 1 then b else c) ↔
      (t + d = 2 ∨ t + d = 3 ∨ t + d = 4) := by decide

/-- The residues 2, 3, 4 are those with P = 1 ⇔ Q = 0. -/
theorem mem_arc_iff : ∀ t : ZMod 6, t ∈ ({2, 3, 4} : Set (ZMod 6)) ↔ (to2 t = 1 ↔ to3 t = 0) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Changing the bias shifts the tested value. -/
theorem top_add (C : Fin s → MOD6 n) (bias d : ZMod 6) (x : Cube n) :
    top C (bias + d) x = top C bias x + d := by
  unfold top
  ring

/-- **Canonical output test.** Let the output test separate at k, with both inequalities failing
at k. Then after a change of the bias alone, the same gates separate through the test
T ∈ {2, 3, 4}: every input is accepted by the old test exactly when the new tested value is 2, 3
or 4. Proof: by the normal form the old test is P = α(Q). If α were constant the binary channel
alone would decide, against `low` and `high`. Every other α cuts out a shift of {2, 3, 4}. -/
theorem Separates.canonical (h : Separates C bias A k) (hs : Small s k) :
    ∃ d : ZMod 6, ∀ x, top C bias x ∈ A ↔ top C (bias + d) x ∈ ({2, 3, 4} : Set (ZMod 6)) := by
  obtain ⟨α, hα⟩ := h.normal_form hs
  have hne : ¬ (α 0 = α 1 ∧ α 1 = α 2) := by
    rintro ⟨h01, h12⟩
    have hconst : ∀ q, α q = α 0 := by
      intro q
      rcases trit_cases q with rfl | rfl | rfl
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    obtain ⟨y, hy, hey⟩ := low (blind2 C bias hs.1) (fun _ => true)
    obtain ⟨y', hy', hey'⟩ := high (blind2 C bias hs.1) (fun _ => true)
    have hrej := h.1 y hy
    have hacc := h.2 y' hy'
    rw [hα, hconst] at hacc hrej
    exact hrej (hey.trans (hey'.symm.trans hacc))
  obtain ⟨d, hd⟩ := shift_arc (α 0) (α 1) (α 2) hne
  refine ⟨d, fun x => ?_⟩
  have hsel : α (to3 (top C bias x)) = if to3 (top C bias x) = 0 then α 0
      else if to3 (top C bias x) = 1 then α 1 else α 2 := by
    rcases trit_cases (to3 (top C bias x)) with h | h | h
    · rw [h, if_pos rfl]
    · rw [h, if_neg (by decide), if_pos rfl]
    · rw [h, if_neg (by decide), if_neg (by decide)]
  rw [hα, top_add, hsel, hd]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **Canonical output test for majority.** If a circuit computes majority through any output
test and both inequalities fail at some k ≤ ⌈n/2⌉, the same gates compute majority through the
test T ∈ {2, 3, 4} after a change of the bias. -/
theorem canonical (hc : Computes C bias A) (hs : Small s k) (hk : 2 * k ≤ n + 1) :
    ∃ d : ZMod 6, Computes C (bias + d) {2, 3, 4} := by
  obtain ⟨d, hd⟩ := (hc.separates hk).canonical hs
  exact ⟨d, fun x => (hd x).symm.trans (hc x)⟩

/-- **The remaining case in the channels.** Below both bounds, after a change of the bias, an
input has a majority of true bits exactly when P = 1 ⇔ Q = 0. -/
theorem canonical_channels (hc : Computes C bias A) (hs : Small s k) (hk : 2 * k ≤ n + 1) :
    ∃ d : ZMod 6, ∀ x, n ≤ 2 * ones x ↔
      (to2 (top C (bias + d) x) = 1 ↔ to3 (top C (bias + d) x) = 0) := by
  obtain ⟨d, hd⟩ := canonical hc hs hk
  exact ⟨d, fun x => (hd x).symm.trans (mem_arc_iff _)⟩
end CC2.Majority
end
