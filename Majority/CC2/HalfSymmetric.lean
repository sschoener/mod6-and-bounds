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
import CC2.Model
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.HalfSymmetric
variable {M n s e : ℕ}

/-- The sign of a binary value, in 𝔽₃. -/
def sgn (u : Bit) : Trit := if u = 0 then 1 else -1

theorem sgn_add (u v : Bit) : sgn (u + v) = sgn u * sgn v := by
  fin_cases u <;> fin_cases v <;> decide

/-- The character y ↦ (−1)^(w·y). -/
def chi (w : Fin M → Bit) (y : Cube M) : Trit := sgn (dot w y)

theorem chi_mul (w w' : Fin M → Bit) (y : Cube M) : chi w y * chi w' y = chi (w + w') y := by
  simp only [chi, Subexp.dot_add, sgn_add]

theorem chi_zero (y : Cube M) : chi 0 y = 1 := by
  simp [chi, sgn, dot]

theorem chi_origin (w : Fin M → Bit) : chi w (origin M) = 1 := by
  simp [chi, sgn, dot, origin]

/-- The monomial ∏_{i ∈ T} yᵢ. -/
def mono (T : Finset (Fin M)) (y : Cube M) : Trit := ∏ i ∈ T, if y i then 1 else 0

def monos (M d : ℕ) : Set (Cube M → Trit) := {f | ∃ T : Finset (Fin M), T.card ≤ d ∧ f = mono T}

/-- Functions of degree at most d. -/
def Low (M d : ℕ) : Submodule Trit (Cube M → Trit) := Submodule.span Trit (monos M d)

theorem mono_mem {T : Finset (Fin M)} {d : ℕ} (h : T.card ≤ d) : mono T ∈ Low M d :=
  Submodule.subset_span ⟨T, h, rfl⟩

theorem low_mono {d d' : ℕ} (h : d ≤ d') : Low M d ≤ Low M d' :=
  Submodule.span_mono fun _ ⟨T, hT, hf⟩ => ⟨T, le_trans hT h, hf⟩

theorem mono_eq (T : Finset (Fin M)) (y : Cube M) :
    mono T y = if ∀ i ∈ T, y i = true then 1 else 0 := by
  unfold mono
  split_ifs with h
  · exact prod_eq_one fun i hi => by simp [h i hi]
  · push_neg at h
    obtain ⟨i, hi, hy⟩ := h
    exact prod_eq_zero hi (by simp [hy])

theorem mono_mul (T T' : Finset (Fin M)) : mono T * mono T' = mono (T ∪ T') := by
  funext y
  simp only [Pi.mul_apply, mono_eq, mem_union]
  by_cases h1 : ∀ i ∈ T, y i = true <;> by_cases h2 : ∀ i ∈ T', y i = true
  · rw [if_pos h1, if_pos h2, if_pos (fun i hi => hi.elim (h1 i) (h2 i))]; ring
  · rw [if_neg h2, mul_zero, if_neg (fun h => h2 fun i hi => h i (Or.inr hi))]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 fun i hi => h i (Or.inl hi))]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 fun i hi => h i (Or.inl hi))]

theorem low_mul {d d' : ℕ} {f g : Cube M → Trit} (hf : f ∈ Low M d) (hg : g ∈ Low M d') :
    f * g ∈ Low M (d + d') := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, hT, rfl⟩ := hf
      obtain ⟨T', hT', rfl⟩ := hg
      rw [mono_mul]
      exact mono_mem (le_trans (card_union_le _ _) (Nat.add_le_add hT hT'))
    | zero => simp
    | add g g' _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul c g _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add f f' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c f _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem const_mem (c : Trit) (d : ℕ) : (fun _ => c) ∈ Low M d := by
  have : (fun _ => c : Cube M → Trit) = c • mono ∅ := by funext y; simp [mono]
  rw [this]
  exact Submodule.smul_mem _ c (mono_mem (by simp))

theorem dot_mem (b : Fin M → Trit) : (fun y => dot b y) ∈ Low M 1 := by
  have : (fun y => dot b y : Cube M → Trit) = ∑ i, b i • mono {i} := by
    funext y; simp only [dot, Finset.sum_apply, Pi.smul_apply, mono, prod_singleton, smul_eq_mul]
    apply sum_congr rfl; intro i _; split_ifs <;> simp
  rw [this]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (mono_mem (by simp))

theorem trit_poly (f : Trit → Trit) (v : Trit) :
    f v = f 0 + (f 2 - f 1) * v + (2 * f 1 - f 0 - f 2) * v ^ 2 := by
  have h3 : (3 : Trit) = 0 := rfl
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · ring
  · ring
  · linear_combination (f 2 + f 0 - 2 * f 1) * h3

theorem poly_mem (f : Trit → Trit) (b : Fin M → Trit) : (fun y => f (dot b y)) ∈ Low M 2 := by
  have h1 := dot_mem b
  have h2 : (fun y => dot b y ^ 2 : Cube M → Trit) ∈ Low M 2 := by
    have := low_mul h1 h1
    convert this using 1; funext y; simp [sq]
  have : (fun y => f (dot b y) : Cube M → Trit) =
      (fun _ => f 0) + (f 2 - f 1) • (fun y => dot b y) +
        (2 * f 1 - f 0 - f 2) • (fun y => dot b y ^ 2) := by
    funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact trit_poly f _
  rw [this]
  exact add_mem (add_mem (const_mem _ _) (Submodule.smul_mem _ _ (low_mono (by norm_num) h1)))
    (Submodule.smul_mem _ _ h2)

def flip (i : Fin M) (y : Cube M) : Cube M := Function.update y i (!y i)

theorem flip_flip (i : Fin M) (y : Cube M) : flip i (flip i y) = y := by
  funext j; by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

theorem dot_flip (w : Fin M → Bit) (i : Fin M) (y : Cube M) :
    dot w (flip i y) = dot w y + w i := by
  simp only [dot]
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  have : ∑ j ∈ univ.erase i, (if flip i y j then w j else 0) =
      ∑ j ∈ univ.erase i, (if y j then w j else 0) := by
    apply sum_congr rfl; intro j hj
    simp [flip, Finset.ne_of_mem_erase hj]
  rw [this]
  have hw : w i + w i = 0 := by generalize w i = c; fin_cases c <;> rfl
  cases h : y i <;> simp [flip, h, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  · ring
  · linear_combination -hw

theorem mono_flip {T : Finset (Fin M)} {i : Fin M} (hi : i ∉ T) (y : Cube M) :
    mono T (flip i y) = mono T y := by
  apply prod_congr rfl; intro j hj
  have : j ≠ i := fun h => hi (h ▸ hj)
  simp [flip, this]

theorem orth_mono (w : Fin M → Bit) (T : Finset (Fin M)) (i : Fin M) (hi : i ∉ T)
    (hw : w i ≠ 0) : ∑ y, chi w y * mono T y = 0 := by
  have hw1 : w i = 1 := by
    generalize w i = c at hw ⊢
    fin_cases c
    · exact absurd rfl hw
    · rfl
  have key : ∑ y, chi w y * mono T y = ∑ y, chi w (flip i y) * mono T (flip i y) :=
    (Fintype.sum_equiv ⟨flip i, flip i, flip_flip i, flip_flip i⟩ _ _ (fun _ => rfl)).symm
  have hneg : ∀ y, chi w (flip i y) * mono T (flip i y) = -(chi w y * mono T y) := by
    intro y
    rw [mono_flip hi, chi, dot_flip, hw1, sgn_add]
    simp [sgn, chi]
  simp only [hneg, sum_neg_distrib] at key
  have : (2 : Trit) * ∑ y, chi w y * mono T y = 0 := by rw [two_mul]; nth_rw 1 [key]; ring
  have h2 : (2 : Trit) ≠ 0 := by decide
  exact (mul_eq_zero.mp this).resolve_left h2

def wt (w : Fin M → Bit) : ℕ := (univ.filter (fun i => w i ≠ 0)).card

theorem orth_low (w : Fin M → Bit) {d : ℕ} {f : Cube M → Trit} (hf : f ∈ Low M d)
    (hw : d < wt w) : ∑ y, chi w y * f y = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨T, hT, rfl⟩ := hf
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 ∧ i ∉ T := by
      by_contra! h
      have : univ.filter (fun i => w i ≠ 0) ⊆ T := fun i hi => h i (mem_filter.mp hi).2
      exact absurd (le_trans (card_le_card this) hT) (not_le.mpr hw)
    exact orth_mono w T i hi.2 hi.1
  | zero => simp
  | add f g _ _ h h' => simp only [Pi.add_apply, mul_add, sum_add_distrib, h, h', add_zero]
  | smul c f _ h =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ y, chi w y * (c * f y) = c * ∑ y, chi w y * f y by
      rw [mul_sum]; apply sum_congr rfl; intro y _; ring, h, mul_zero]

theorem card_light (d : ℕ) :
    (univ.filter (fun v : Fin M → Bit => wt v ≤ d)).card ≤ (2 * M + 1) ^ (d + 1) := by
  have hle := Subexp.card_index_le Bit (n := M) (d + 1)
  rw [ZMod.card] at hle
  refine le_trans ?_ hle
  refine card_le_card_of_injOn (fun v => (wt v, univ.filter (fun i => v i ≠ 0), v)) ?_ ?_
  · intro v hv
    have hv' := (mem_filter.mp (mem_coe.mp hv)).2
    simp only [Subexp.index, mem_filter, mem_product, mem_range, mem_univ, and_true, true_and,
      coe_filter]
    refine ⟨by unfold wt at hv' ⊢; omega, rfl, Subexp.mem_supp.mpr fun i hi => ?_⟩
    simpa using hi
  · intro v _ v' _ h
    simp only [Prod.mk.injEq] at h
    exact h.2.2

/-- **Indicator bound, counting form.** If the indicator of the origin is a sum of |ι| characters
times functions of degree at most d, then 2ᴹ ≤ |ι|·#{v ∈ 𝔽₂ᴹ : wt v ≤ d}. -/
theorem indicator_card {ι : Type} [Fintype ι] (u : ι → Fin M → Bit) (p : ι → Cube M → Trit)
    {d : ℕ} (hp : ∀ i, p i ∈ Low M d)
    (hG : ∀ y, ∑ i, chi (u i) y * p i y = if y = origin M then 1 else 0) :
    2 ^ M ≤ Fintype.card ι * (univ.filter (fun v : Fin M → Bit => wt v ≤ d)).card := by
  by_contra hlt
  push_neg at hlt
  let bad := univ.biUnion (fun i => univ.filter (fun w : Fin M → Bit => wt (w + u i) ≤ d))
  have hbad : bad.card < 2 ^ M := by
    refine lt_of_le_of_lt (card_biUnion_le) (lt_of_le_of_lt ?_ hlt)
    rw [← smul_eq_mul, ← card_univ (α := ι), ← sum_const]
    apply sum_le_sum; intro i _
    refine le_of_eq ?_
    apply card_bij (fun w _ => w + u i)
    · intro w hw; simpa using hw
    · intro w _ w' _ h; simpa using h
    · intro v hv
      refine ⟨v - u i, by simpa using hv, by simp⟩
  have hcard : (univ : Finset (Fin M → Bit)).card = 2 ^ M := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨w, -, hw⟩ := exists_mem_not_mem_of_card_lt_card (s := bad) (t := univ)
    (by rw [hcard]; exact hbad)
  have hfar : ∀ i, d < wt (w + u i) := by
    intro i
    by_contra h
    exact hw (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, not_lt.mp h⟩⟩)
  have h1 : ∑ y, chi w y * (∑ i, chi (u i) y * p i y) = 1 := by
    simp only [hG, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, chi_origin]
  have h0 : ∑ y, chi w y * (∑ i, chi (u i) y * p i y) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero; intro i _
    rw [← orth_low (w + u i) (hp i) (hfar i)]
    apply sum_congr rfl; intro y _
    rw [← mul_assoc, chi_mul]
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- **Indicator bound.** If the indicator of the origin is a sum of |ι| characters times
functions of degree at most d, then 2ᴹ ≤ |ι|·(2M+1)^(d+1). -/
theorem indicator_bound {ι : Type} [Fintype ι] (u : ι → Fin M → Bit) (p : ι → Cube M → Trit)
    {d : ℕ} (hp : ∀ i, p i ∈ Low M d)
    (hG : ∀ y, ∑ i, chi (u i) y * p i y = if y = origin M then 1 else 0) :
    2 ^ M ≤ Fintype.card ι * (2 * M + 1) ^ (d + 1) :=
  le_trans (indicator_card u p hp hG) (Nat.mul_le_mul_left _ (card_light d))

theorem split_bit (T : Bit → Trit) (u : Bit) :
    T u = 2 * (T 0 + T 1) + sgn u * (2 * (T 0 - T 1)) := by
  have h3 : (3 : Trit) = 0 := rfl
  have hu : u = 0 ∨ u = 1 := by fin_cases u <;> simp
  rcases hu with rfl | rfl
  · simp only [sgn, if_true, one_mul]; linear_combination (-(T 0)) * h3
  · simp only [sgn, show (1 : Bit) ≠ 0 by decide, if_false]; linear_combination (-(T 1)) * h3

theorem sq_of_ne {z : Trit} (h : z ≠ 0) : z ^ 2 = 1 := by
  fin_cases z
  · exact absurd rfl h
  · rfl
  · rfl

/-- The score of any circuit vanishes at the origin. -/
theorem score_origin_zero {c : ℕ} (F : Fin c → Gate M) : score F (origin M) = 0 := sub_self _

/-- The product (1 − S²)(1 − Q²) as a sum of characters times functions of degree at most 6, for
the ternary channel Q of any c gates and S = |y| mod 3. -/
theorem ternary_core {c : ℕ} (F : Fin c → Gate M) :
    ∃ (u : Option (Option (Fin c × Bool) × Option (Fin c × Bool)) → Fin M → Bit)
      (p : Option (Option (Fin c × Bool) × Option (Fin c × Bool)) → Cube M → Trit),
      (∀ t, p t ∈ Low M 6) ∧ ∀ y, ∑ t, chi (u t) y * p t y =
        (1 - ((univ.filter (fun i => y i = true)).card : Trit) ^ 2) *
          (1 - (ternary (score F y)) ^ 2) := by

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
  have hpQ : ∀ j, pQ j ∈ HalfSymmetric.Low M 2 := by
    intro j
    rcases j with _ | ⟨i, _ | _⟩
    · exact const_mem _ _
    · exact poly_mem (fun v => 2 * (f i 0 v + f i 1 v)) _
    · exact poly_mem (fun v => 2 * (f i 0 v - f i 1 v)) _
  have hQ : ∀ y, ternary (score F y) = ∑ j, chi (uQ j) y * pQ j y := by
    intro y
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, uQ, pQ, chi_zero, one_mul]
    change to3 (score F y) = _
    simp only [score, map_sub, map_sum]
    rw [sub_eq_add_neg, add_comm]
    congr 1
    apply sum_congr rfl; intro i _
    change f i (dot (F i).a y) (dot (F i).b y) = _
    rw [split_bit (fun α => f i α (dot (F i).b y)) (dot (F i).a y)]
    simp only [chi]
    ring
  let S : Cube M → Trit := fun y => dot (fun _ => (1 : Trit)) y
  have hS : ∀ y : Cube M, S y = ((univ.filter (fun i => y i = true)).card : Trit) := by
    intro y; simp only [S, dot]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hSmem : (fun y => 1 - S y ^ 2 : Cube M → Trit) ∈ HalfSymmetric.Low M 2 := by
    have h1 := dot_mem (M := M) (fun _ => (1 : Trit))
    have h2 := low_mul h1 h1
    have : (fun y => 1 - S y ^ 2 : Cube M → Trit) =
        (fun _ => (1 : Trit)) - (fun y => dot (fun _ => (1 : Trit)) y) * (fun y => dot (fun _ => 1) y) := by
      funext y; simp [S, sq]
    rw [this]
    exact sub_mem (const_mem _ _) h2
  let u : Option (Option (Fin c × Bool) × Option (Fin c × Bool)) → Fin M → Bit
    | none => 0
    | some (j, k) => uQ j + uQ k
  let p : Option (Option (Fin c × Bool) × Option (Fin c × Bool)) → Cube M → Trit
    | none => fun y => 1 - S y ^ 2
    | some (j, k) => fun y => -(pQ j y * pQ k y * (1 - S y ^ 2))
  have hp : ∀ t, p t ∈ HalfSymmetric.Low M 6 := by
    intro t
    rcases t with _ | ⟨j, k⟩
    · exact low_mono (by norm_num) hSmem
    · have := low_mul (low_mul (hpQ j) (hpQ k)) hSmem
      have e : p (some (j, k)) = -(pQ j * pQ k * fun y => 1 - S y ^ 2) := by
        funext y; simp [p]
      rw [e]; exact neg_mem this
  refine ⟨u, p, hp, fun y => ?_⟩
  rw [← hS y]
  have hQQ : (∑ j, chi (uQ j) y * pQ j y) ^ 2 =
      ∑ j, ∑ k, (chi (uQ j) y * pQ j y) * (chi (uQ k) y * pQ k y) := by
    rw [sq, sum_mul_sum]
  rw [Fintype.sum_option, Fintype.sum_prod_type, hQ y, hQQ]
  simp only [u, p, chi_zero, one_mul]
  generalize (1 - S y ^ 2) = A
  rw [mul_sub, mul_one, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl; intro j _
  rw [mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl; intro k _
  rw [← chi_mul]
  ring

/-- **Exponential cost of a ternary detector.** If the ternary channel of a circuit with c gates
vanishes, among the inputs of weight divisible by 3, only at the origin, then
2ᴹ ≤ (1+(2c+1)²)·(2M+1)⁷. -/
theorem ternary_exp {c : ℕ} (F : Fin c → Gate M)
    (h : ∀ y : Cube M, ((univ.filter (fun i => y i = true)).card : Trit) = 0 →
      (ternary (score F y) = 0 ↔ y = origin M)) :
    2 ^ M ≤ (1 + (2 * c + 1) ^ 2) * (2 * M + 1) ^ 7 := by
  obtain ⟨u, p, hp, hu⟩ := ternary_core F
  have hG : ∀ y, ∑ t, chi (u t) y * p t y = if y = origin M then 1 else 0 := by
    intro y
    rw [hu y]
    by_cases hy : y = origin M
    · subst hy
      have h0 : (univ.filter (fun i => origin M i = true)).card = 0 := by simp [origin]
      have hq : ternary (score F (origin M)) = 0 := by rw [score_origin_zero]; rfl
      rw [if_pos rfl, h0, hq]; ring
    · rw [if_neg hy]
      by_cases h3 : ((univ.filter (fun i => y i = true)).card : Trit) = 0
      · have hq : ternary (score F y) ≠ 0 := fun hq => hy ((h y h3).mp hq)
        rw [sq_of_ne hq]; ring
      · rw [sq_of_ne h3]; ring
  have := indicator_bound u p hp hG
  simpa [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, mul_comm 2, add_comm 1, sq] using this
end CC2.HalfSymmetric
end
