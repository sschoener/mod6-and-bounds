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
import CC2.HalfSymmetric
import CC2.Model
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.HalfTernary
open HalfSymmetric
variable {M n s e : ℕ}

abbrev F4 := GaloisField 2 2

noncomputable instance : Fintype F4 := Fintype.ofFinite F4

theorem card_F4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num

theorem char_two (x : F4) : x + x = 0 := by
  rw [← two_mul, show (2 : F4) = 0 from CharP.cast_eq_zero F4 2, zero_mul]

theorem exists_omega : ∃ w : F4, w ≠ 0 ∧ w ≠ 1 := by
  by_contra! h
  have : (univ : Finset F4) ⊆ {0, 1} := fun x _ => by
    by_cases hx : x = 0
    · simp [hx]
    · simp [h x hx]
  have := card_le_card this
  rw [card_univ, card_F4] at this
  exact absurd (le_trans this (card_insert_le _ _)) (by simp)

def ω : F4 := Classical.choose exists_omega

theorem omega_ne_zero : ω ≠ 0 := (Classical.choose_spec exists_omega).1
theorem omega_ne_one : ω ≠ 1 := (Classical.choose_spec exists_omega).2

theorem omega_cube : ω ^ 3 = 1 := by
  have := FiniteField.pow_card_sub_one_eq_one ω omega_ne_zero
  rwa [card_F4] at this

theorem omega_sum : 1 + ω + ω ^ 2 = 0 := by
  have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    have : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
    rw [this, omega_cube, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr omega_ne_one)

/-- ω raised to a ternary exponent. -/
def tpow (v : Trit) : F4 := ω ^ v.val

theorem tpow_add (u v : Trit) : tpow (u + v) = tpow u * tpow v := by
  simp only [tpow, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (u.val + v.val) 3, pow_add, pow_mul, omega_cube, one_pow,
    one_mul]

theorem tpow_zero : tpow 0 = 1 := by simp [tpow]

theorem sum_trit {β : Type} [AddCommMonoid β] (f : Trit → β) :
    ∑ k : Trit, f k = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem tpow_one : tpow 1 = ω := by simp [tpow, show (1 : Trit).val = 1 from rfl]
theorem tpow_two : tpow 2 = ω ^ 2 := by simp [tpow, show (2 : Trit).val = 2 from rfl]

theorem tpow_sum (m : Trit) : ∑ k : Trit, tpow (k * m) = if m = 0 then 1 else 0 := by
  have h3 : (3 : F4) = 1 := by
    have := char_two (1 : F4)
    linear_combination this
  rw [sum_trit]
  fin_cases m
  · show tpow (0 * 0) + tpow (1 * 0) + tpow (2 * 0) = if (0 : Trit) = 0 then 1 else 0
    rw [if_pos rfl, mul_zero, mul_zero, mul_zero, tpow_zero]; linear_combination h3
  · show tpow (0 * 1) + tpow (1 * 1) + tpow (2 * 1) = if (1 : Trit) = 0 then 1 else 0
    rw [if_neg (by decide), zero_mul, mul_one, mul_one, tpow_zero, tpow_one, tpow_two]
    exact omega_sum
  · show tpow (0 * 2) + tpow (1 * 2) + tpow (2 * 2) = if (2 : Trit) = 0 then 1 else 0
    rw [if_neg (by decide), zero_mul, one_mul, show (2 * 2 : Trit) = 1 from rfl, tpow_zero,
      tpow_one, tpow_two]
    linear_combination omega_sum

/-- The character y ↦ ω^(c·y). -/
def psi (c : Fin M → Trit) (y : Cube M) : F4 := tpow (dot c y)

theorem psi_mul (c c' : Fin M → Trit) (y : Cube M) : psi c y * psi c' y = psi (c + c') y := by
  simp only [psi, Subexp.dot_add, tpow_add]

theorem psi_zero (y : Cube M) : psi 0 y = 1 := by simp [psi, dot, tpow_zero]

theorem psi_origin (c : Fin M → Trit) : psi c (origin M) = 1 := by
  simp [psi, dot, origin, tpow_zero]

def mono4 (T : Finset (Fin M)) (y : Cube M) : F4 := ∏ i ∈ T, if y i then 1 else 0

def monos4 (M d : ℕ) : Set (Cube M → F4) :=
  {f | ∃ T : Finset (Fin M), T.card ≤ d ∧ f = mono4 T}

def Low4 (M d : ℕ) : Submodule F4 (Cube M → F4) := Submodule.span F4 (monos4 M d)

theorem mono4_mem {T : Finset (Fin M)} {d : ℕ} (h : T.card ≤ d) : mono4 T ∈ Low4 M d :=
  Submodule.subset_span ⟨T, h, rfl⟩

theorem low4_mono {d d' : ℕ} (h : d ≤ d') : Low4 M d ≤ Low4 M d' :=
  Submodule.span_mono fun _ ⟨T, hT, hf⟩ => ⟨T, le_trans hT h, hf⟩

theorem mono4_eq (T : Finset (Fin M)) (y : Cube M) :
    mono4 T y = if ∀ i ∈ T, y i = true then 1 else 0 := by
  unfold mono4
  split_ifs with h
  · exact prod_eq_one fun i hi => by simp [h i hi]
  · push_neg at h
    obtain ⟨i, hi, hy⟩ := h
    exact prod_eq_zero hi (by simp [hy])

theorem mono4_mul (T T' : Finset (Fin M)) : mono4 T * mono4 T' = mono4 (T ∪ T') := by
  funext y
  simp only [Pi.mul_apply, mono4_eq, mem_union]
  by_cases h1 : ∀ i ∈ T, y i = true <;> by_cases h2 : ∀ i ∈ T', y i = true
  · rw [if_pos h1, if_pos h2, if_pos (fun i hi => hi.elim (h1 i) (h2 i))]; ring
  · rw [if_neg h2, mul_zero, if_neg (fun h => h2 fun i hi => h i (Or.inr hi))]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 fun i hi => h i (Or.inl hi))]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 fun i hi => h i (Or.inl hi))]

theorem low4_mul {d d' : ℕ} {f g : Cube M → F4} (hf : f ∈ Low4 M d) (hg : g ∈ Low4 M d') :
    f * g ∈ Low4 M (d + d') := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, hT, rfl⟩ := hf
      obtain ⟨T', hT', rfl⟩ := hg
      rw [mono4_mul]
      exact mono4_mem (le_trans (card_union_le _ _) (Nat.add_le_add hT hT'))
    | zero => simp
    | add g g' _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul c g _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add f f' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c f _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem const4_mem (c : F4) (d : ℕ) : (fun _ => c) ∈ Low4 M d := by
  have : (fun _ => c : Cube M → F4) = c • mono4 ∅ := by funext y; simp [mono4]
  rw [this]
  exact Submodule.smul_mem _ c (mono4_mem (by simp))

theorem dot4_mem (b : Fin M → F4) : (fun y => dot b y) ∈ Low4 M 1 := by
  have : (fun y => dot b y : Cube M → F4) = ∑ i, b i • mono4 {i} := by
    funext y; simp only [dot, Finset.sum_apply, Pi.smul_apply, mono4, prod_singleton, smul_eq_mul]
    apply sum_congr rfl; intro i _; split_ifs <;> simp
  rw [this]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (mono4_mem (by simp))

theorem dot_flip_zero (w : Fin M → Trit) (i : Fin M) (hw : w i = 0) (y : Cube M) :
    dot w (flip i y) = dot w y := by
  simp only [dot]
  apply sum_congr rfl; intro j _
  by_cases h : j = i
  · subst h; simp [hw]
  · simp [HalfSymmetric.flip, h]

theorem orth4_mono (w : Fin M → Trit) (T : Finset (Fin M)) (i : Fin M) (hi : i ∉ T)
    (hw : w i = 0) : ∑ y, psi w y * mono4 T y = 0 := by
  let F : Cube M → F4 := fun y => psi w y * mono4 T y
  have hF : ∀ y, F (flip i y) = F y := by
    intro y
    simp only [F, psi, dot_flip_zero w i hw]
    congr 1
    apply prod_congr rfl; intro j hj
    have : j ≠ i := fun h => hi (h ▸ hj)
    simp [HalfSymmetric.flip, this]
  change ∑ y, F y = 0
  rw [← sum_filter_add_sum_filter_not univ (fun y : Cube M => y i = true)]
  have : ∑ y ∈ univ.filter (fun y : Cube M => y i = true), F y =
      ∑ y ∈ univ.filter (fun y : Cube M => ¬ y i = true), F y := by
    refine sum_nbij' (flip i) (flip i) (fun y hy => ?_) (fun y hy => ?_)
      (fun y _ => flip_flip i y) (fun y _ => flip_flip i y) (fun y _ => (hF y).symm)
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢; simp [HalfSymmetric.flip, hy]
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢; simp [HalfSymmetric.flip]; simpa using hy
  rw [this]
  exact char_two _

def zeros (w : Fin M → Trit) : ℕ := (univ.filter (fun i => w i = 0)).card

theorem orth4_low (w : Fin M → Trit) {d : ℕ} {f : Cube M → F4} (hf : f ∈ Low4 M d)
    (hw : d < zeros w) : ∑ y, psi w y * f y = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨T, hT, rfl⟩ := hf
    obtain ⟨i, hi⟩ : ∃ i, w i = 0 ∧ i ∉ T := by
      by_contra! h
      have : univ.filter (fun i => w i = 0) ⊆ T := fun i hi => h i (mem_filter.mp hi).2
      exact absurd (le_trans (card_le_card this) hT) (not_le.mpr hw)
    exact orth4_mono w T i hi.2 hi.1
  | zero => simp
  | add f g _ _ h h' => simp only [Pi.add_apply, mul_add, sum_add_distrib, h, h', add_zero]
  | smul c f _ h =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ y, psi w y * (c * f y) = c * ∑ y, psi w y * f y by
      rw [mul_sum]; apply sum_congr rfl; intro y _; ring, h, mul_zero]

theorem card_dense (d : ℕ) :
    (univ.filter (fun v : Fin M → Trit => zeros v ≤ d)).card ≤
      (2 * M + 1) ^ (d + 1) * 2 ^ M := by
  let ind (v : Fin M → Trit) : Fin M → Bit := fun i => if v i = 0 then 1 else 0
  let two (v : Fin M → Trit) : Fin M → Bool := fun i => decide (v i = 2)
  have hlight : ∀ v, wt (ind v) = zeros v := by
    intro v; simp only [wt, zeros, ind]; congr 1; ext i; simp
  have := card_le_card_of_injOn (fun v => (ind v, two v))
    (s := univ.filter (fun v : Fin M → Trit => zeros v ≤ d))
    (t := (univ.filter (fun v : Fin M → Bit => wt v ≤ d)) ×ˢ univ) ?_ ?_
  · rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact le_trans this (Nat.mul_le_mul_right _ (card_light d))
  · intro v hv
    simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_univ, true_and] at hv ⊢
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
    rw [hlight]; exact hv
  · intro v _ v' _ h
    simp only [Prod.mk.injEq] at h
    funext i
    have h1 := congrFun h.1 i
    have h2 := congrFun h.2 i
    simp only [ind, two] at h1 h2
    revert h1 h2
    generalize v i = a; generalize v' i = b
    fin_cases a <;> fin_cases b <;> simp <;>
      (intro h1 h2; first | exact absurd h1 (ne_of_beq_false rfl) | exact absurd h2 (ne_of_beq_false rfl))

/-- **Indicator bound over 𝔽₄, counting form.** If the indicator of the origin is a sum of |ι|
characters ω^(⟨u,y⟩) times functions of degree at most d, then 3ᴹ ≤ |ι|·#{z ∈ 𝔽₃ᴹ : z has at most d
zeros}. -/
theorem indicator_card4 {ι : Type} [Fintype ι] (u : ι → Fin M → Trit) (p : ι → Cube M → F4)
    {d : ℕ} (hp : ∀ i, p i ∈ Low4 M d)
    (hG : ∀ y, ∑ i, psi (u i) y * p i y = if y = origin M then 1 else 0) :
    3 ^ M ≤ Fintype.card ι * (univ.filter (fun z : Fin M → Trit => zeros z ≤ d)).card := by
  by_contra hlt
  push_neg at hlt
  let bad := univ.biUnion (fun i => univ.filter (fun z : Fin M → Trit => zeros (z + u i) ≤ d))
  have hbad : bad.card < 3 ^ M := by
    refine lt_of_le_of_lt (card_biUnion_le) (lt_of_le_of_lt ?_ hlt)
    rw [← smul_eq_mul, ← card_univ (α := ι), ← sum_const]
    apply sum_le_sum; intro i _
    refine le_of_eq ?_
    apply card_bij (fun z _ => z + u i)
    · intro z hz; simpa using hz
    · intro z _ z' _ h; simpa using h
    · intro v hv
      refine ⟨v - u i, by simpa using hv, by simp⟩
  have hcard : (univ : Finset (Fin M → Trit)).card = 3 ^ M := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨z, -, hz⟩ := exists_mem_not_mem_of_card_lt_card (s := bad) (t := univ)
    (by rw [hcard]; exact hbad)
  have hfar : ∀ i, d < zeros (z + u i) := by
    intro i
    by_contra h
    exact hz (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, not_lt.mp h⟩⟩)
  have h1 : ∑ y, psi z y * (∑ i, psi (u i) y * p i y) = 1 := by
    simp only [hG, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, psi_origin]
  have h0 : ∑ y, psi z y * (∑ i, psi (u i) y * p i y) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero; intro i _
    rw [← orth4_low (z + u i) (hp i) (hfar i)]
    apply sum_congr rfl; intro y _
    rw [← mul_assoc, psi_mul]
  rw [h0] at h1
  exact zero_ne_one h1

theorem indicator_bound4 {ι : Type} [Fintype ι] (u : ι → Fin M → Trit) (p : ι → Cube M → F4)
    {d : ℕ} (hp : ∀ i, p i ∈ Low4 M d)
    (hG : ∀ y, ∑ i, psi (u i) y * p i y = if y = origin M then 1 else 0) :
    3 ^ M ≤ Fintype.card ι * ((2 * M + 1) ^ (d + 1) * 2 ^ M) :=
  calc 3 ^ M ≤ Fintype.card ι * (univ.filter (fun z : Fin M → Trit => zeros z ≤ d)).card :=
        indicator_card4 u p hp hG
    _ ≤ Fintype.card ι * ((2 * M + 1) ^ (d + 1) * 2 ^ M) := Nat.mul_le_mul_left _ (card_dense d)

/-- Reduction of bits into 𝔽₄. -/
def ι2 : Bit →+* F4 := ZMod.castHom (dvd_refl 2) F4

theorem ι2_dot (a : Fin M → Bit) (y : Cube M) : ι2 (dot a y) = dot (fun i => ι2 (a i)) y := by
  simp [dot, map_sum, apply_ite ι2]

theorem ι2_cases (b : Bit) : ι2 b = if b = 0 then 0 else 1 := by
  fin_cases b
  · simp
  · simp only [show ((1 : Fin 2) : Bit) = 1 from rfl, map_one]; rfl

/-- Coefficients of a function on 𝔽₃ in the basis of the three characters. -/
def coef (f : Trit → F4) (k : Trit) : F4 := ∑ j, f j * tpow (-(k * j))

theorem interp (f : Trit → F4) (v : Trit) : f v = ∑ k, coef f k * tpow (k * v) := by
  simp only [coef, sum_mul]
  rw [sum_comm]
  have : ∀ j, ∑ k : Trit, f j * tpow (-(k * j)) * tpow (k * v) =
      f j * (if v - j = 0 then 1 else 0) := by
    intro j
    rw [← tpow_sum, mul_sum]
    apply sum_congr rfl; intro k _
    rw [mul_assoc, ← tpow_add]; congr 2; ring
  simp only [this, mul_ite, mul_one, mul_zero, sub_eq_zero, sum_ite_eq, sum_ite_eq', mem_univ,
    if_true]

theorem split_bit2 (T : Bit → F4) (u : Bit) : T u = (1 + ι2 u) * T 0 + ι2 u * T 1 := by
  fin_cases u
  · simp
  · show T 1 = (1 + ι2 1) * T 0 + ι2 1 * T 1
    rw [map_one, char_two]; ring

theorem dot_smul_trit (k : Trit) (b : Fin M → Trit) (y : Cube M) :
    dot (k • b) y = k * dot b y := by
  simp only [dot, mul_sum, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl; intro i _; split_ifs <;> simp

/-- The product (1 + P)(1 + |y|) over 𝔽₄ as a sum of characters times functions of degree at
most 2, for the binary channel P of any c gates. -/
theorem binary_core {c : ℕ} (F : Fin c → Gate M) :
    ∃ (u : Option (Option (Fin c × Trit)) → Fin M → Trit)
      (p : Option (Option (Fin c × Trit)) → Cube M → F4),
      (∀ t, p t ∈ Low4 M 2) ∧ ∀ y, ∑ t, psi (u t) y * p t y =
        (1 + ι2 (binary (score F y))) *
          (1 + ι2 ((univ.filter (fun i => y i = true)).card : Bit)) := by

  let K : F4 := -∑ i, ι2 (to2 ((F i).eval (fun _ => false)))
  let f (i : Fin c) (α : Bit) (v : Trit) : F4 := ι2 (to2 ((F i).table α v))
  let L (i : Fin c) (y : Cube M) : F4 := dot (fun j => ι2 ((F i).a j)) y
  let uP : Option (Fin c × Trit) → Fin M → Trit
    | none => 0
    | some (i, k) => k • (F i).b
  let pP : Option (Fin c × Trit) → Cube M → F4
    | none => fun _ => K
    | some (i, k) => fun y => coef (f i 0) k + (coef (f i 0) k + coef (f i 1) k) * L i y
  have hpP : ∀ j, pP j ∈ Low4 M 1 := by
    intro j
    rcases j with _ | ⟨i, k⟩
    · exact const4_mem _ _
    · have hL := dot4_mem (M := M) (fun j => ι2 ((F i).a j))
      have : pP (some (i, k)) = (fun _ => coef (f i 0) k) +
          (coef (f i 0) k + coef (f i 1) k) • (fun y => dot (fun j => ι2 ((F i).a j)) y) := by
        funext y; simp [pP, L]
      rw [this]
      exact add_mem (const4_mem _ _) (Submodule.smul_mem _ _ hL)
  have hP : ∀ y, ι2 (binary (score F y)) = ∑ j, psi (uP j) y * pP j y := by
    intro y
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [uP, pP, psi_zero, one_mul]
    change ι2 (to2 (score F y)) = _
    simp only [score, map_sub, map_sum]
    rw [sub_eq_add_neg, add_comm]
    congr 1
    apply sum_congr rfl; intro i _
    change f i (dot (F i).a y) (dot (F i).b y) = _
    rw [split_bit2 (fun α => f i α (dot (F i).b y)) (dot (F i).a y)]
    rw [interp (f i 0) (dot (F i).b y), interp (f i 1) (dot (F i).b y), mul_sum, mul_sum,
      ← sum_add_distrib]
    apply sum_congr rfl; intro k _
    simp only [psi, dot_smul_trit, L, ← ι2_dot]
    ring
  let S : Cube M → F4 := fun y => dot (fun _ => (1 : F4)) y
  have hS : ∀ y : Cube M, S y = ι2 ((univ.filter (fun i => y i = true)).card : Bit) := by
    intro y; simp only [S, dot]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, map_natCast]
  have hSmem : (fun y => 1 + S y : Cube M → F4) ∈ Low4 M 1 := by
    have : (fun y => 1 + S y : Cube M → F4) =
        (fun _ => (1 : F4)) + (fun y => dot (fun _ => (1 : F4)) y) := by funext y; simp [S]
    rw [this]; exact add_mem (const4_mem _ _) (dot4_mem _)
  let u : Option (Option (Fin c × Trit)) → Fin M → Trit
    | none => 0
    | some j => uP j
  let p : Option (Option (Fin c × Trit)) → Cube M → F4
    | none => fun y => 1 + S y
    | some j => fun y => pP j y * (1 + S y)
  have hp : ∀ t, p t ∈ Low4 M 2 := by
    intro t
    rcases t with _ | j
    · exact low4_mono (by norm_num) hSmem
    · have e : p (some j) = pP j * (fun y => 1 + S y) := by funext y; rfl
      rw [e]
      have h12 := low4_mul (hpP j) hSmem
      exact h12
  refine ⟨u, p, hp, fun y => ?_⟩
  show _ = (1 + ι2 (binary (score F y))) * (1 + ι2 ((univ.filter (fun i => y i = true)).card : Bit))
  rw [← hS y]
  rw [Fintype.sum_option, hP y]
  simp only [u, p, psi_zero, one_mul]
  rw [add_mul, one_mul, sum_mul]
  congr 1
  apply sum_congr rfl; intro j _; ring

/-- **Exponential cost of a binary detector.** If the binary channel of a circuit with c gates
vanishes, among the inputs of even weight, only at the origin, then
3ᴹ ≤ (3c+2)·(2M+1)³·2ᴹ. -/
theorem binary_exp {c : ℕ} (F : Fin c → Gate M)
    (h : ∀ y : Cube M, ((univ.filter (fun i => y i = true)).card : Bit) = 0 →
      (binary (score F y) = 0 ↔ y = origin M)) :
    3 ^ M ≤ (3 * c + 2) * ((2 * M + 1) ^ 3 * 2 ^ M) := by
  obtain ⟨u, p, hp, hu⟩ := binary_core F
  have hG : ∀ y, ∑ t, psi (u t) y * p t y = if y = origin M then 1 else 0 := by
    intro y
    rw [hu y]
    by_cases hy : y = origin M
    · subst hy
      have h0 : (univ.filter (fun i => origin M i = true)).card = 0 := by simp [origin]
      have hq : binary (score F (origin M)) = 0 := by rw [score_origin_zero]; rfl
      rw [if_pos rfl, h0, hq, map_zero]; simp
    · rw [if_neg hy]
      by_cases h2 : ((univ.filter (fun i => y i = true)).card : Bit) = 0
      · have hq : binary (score F y) ≠ 0 := fun hq => hy ((h y h2).mp hq)
        rw [ι2_cases (binary _), if_neg hq, char_two, zero_mul]
      · rw [ι2_cases ((univ.filter (fun i => y i = true)).card : Bit), if_neg h2, char_two,
          mul_zero]
  have := indicator_bound4 u p hp hG
  simpa [Fintype.card_option, Fintype.card_prod, mul_comm 3, add_assoc] using this
end CC2.HalfTernary
end
