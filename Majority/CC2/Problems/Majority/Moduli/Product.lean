import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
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
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.CompositeZeros
import CC2.Cover
import CC2.Degree
import CC2.Model
import CC2.ModuliSpread
import CC2.ModuliZeros
import CC2.Subexp
import CC2.Tail
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Moduli
open CC2.Moduli
variable {m r t S δ c : ℕ} {K : Type} [Field K] [Fintype Kˣ] {J : Type} [Fintype J]

/-- **Room outside the balls.** With M ≤ 2ᴬ frequencies and degree D, fewer than cʷ test vectors
are excluded as soon as w > 2c(cA + D). -/
theorem volume_lt (hc : Fintype.card Kˣ = c) {M A D w : ℕ} (hM : M ≤ 2^A)
    (hw : 2*c*(c*A + D) < w) : M * volume K w D < c^w := by
  have cpos : 0 < c := hc ▸ card_units_pos
  by_contra hcon
  have bound : c^w ≤ M * volume K w D := not_lt.mp hcon
  have hMpos : 0 < M := by
    by_contra h0
    have h0' : M = 0 := by omega
    rw [h0', zero_mul] at bound
    have := pow_pos cpos w
    omega
  have hoef := hoeffding (K := K) (n := w) (d := D) (m := M) (by rw [hc]; exact bound)
  rw [hc] at hoef
  have hlog : Real.log (M : ℝ) ≤ (A : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast hMpos)
      (show (M : ℝ) ≤ ((2^A : ℕ) : ℝ) by exact_mod_cast hM)
    have h2 : Real.log ((2^A : ℕ) : ℝ) = (A : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    have h0 : (0:ℝ) ≤ (A : ℝ) := by positivity
    rw [h2] at h1
    nlinarith
  have hcr : (0:ℝ) < (c : ℝ) := by exact_mod_cast cpos
  apply Composite.tradeoff (c := (c : ℝ)) (W := w) (A := (A : ℝ)) (D := (D : ℝ)) hcr
    (by positivity) (by positivity)
  · have hw' : ((2*c*(c*A + D) : ℕ) : ℝ) < w := by exact_mod_cast hw
    push_cast at hw' ⊢
    linarith
  · refine le_trans ?_ hoef
    apply sub_le_sub_left
    apply Real.sqrt_le_sqrt
    have : (0:ℝ) ≤ w := by positivity
    have := mul_le_mul_of_nonneg_left hlog this
    linarith

omit [Fintype J] in
/-- A product over a set of at most r elements is a product along a list of length r. -/
theorem pad_prod {B : Type} [CommMonoid B] (f : J → B) (T : Finset J) (hr : T.card ≤ r) :
    ∃ v : Fin r → Option J, ∏ i, (v i).elim 1 f = ∏ a ∈ T, f a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := T) (β := Fin r) (by simpa using hr)
  let v (i : Fin r) : Option J := if h : ∃ a, e a = i then some h.choose.val else none
  refine ⟨v, ?_⟩
  rw [← Finset.prod_coe_sort T f,
    ← prod_subset (subset_univ (univ.image e)) (f := fun i => (v i).elim 1 f) ?_,
    prod_image e.injective.injOn]
  · apply prod_congr rfl; intro a _
    have h : ∃ b, e b = e a := ⟨a,rfl⟩
    simp [v, h, e.injective h.choose_spec]
  · intro i _ hi
    simp at hi
    simp [v, hi]

/-- **Product test.** Let F i j be bit-valued coordinates on t strings of length m whose sums
over i vanish together only at the zero strings. If every coordinate has S frequencies and degree
δ over a field of characteristic two with c nonzero elements, and
t·(#J+1)ʳ·(1+S)ʳ·volume(m, rδ) < cᵐ, then there are at least t(r+1) coordinates. -/
theorem product_price [CharP K 2] (ι : ZMod 2 →+* K) (ht : 0 < t)
    (F : Fin t → J → Cube m → ZMod 2)
    (hu : ∀ x : Fin t → Cube m, (∀ j, ∑ i, F i j (x i) = 0) → x = fun _ => origin m)
    (hb : ∀ i j, F i j (origin m) = 0)
    (he : ∀ i j, Expansion S δ (fun x => ι (F i j x)))
    (h : t * ((Fintype.card J + 1)^r * ((1+S)^r * volume K m (r*δ))) < Fintype.card Kˣ ^ m) :
    t * (r+1) ≤ Fintype.card J := by
  let c (i : Fin t) : K := if i = ⟨0, ht⟩ then 1 else 0
  let f (i : Fin t) (j : J) : Cube m → K := fun x => c i + ι (F i j x)
  have hf (i : Fin t) (j : J) : Expansion (1+S) δ (f i j) :=
    ((Low.const (n := m) (d := δ) (c i)).expand).add (he i j)
  let g (i : Fin t) (v : Fin r → Option J) : Cube m → K := ∏ l, (v l).elim 1 (f i)
  have hg (i : Fin t) (v : Fin r → Option J) : Expansion ((1+S)^r) (r*δ) (g i v) := by
    have key := Expansion.prod (univ : Finset (Fin r)) (fun l => (v l).elim 1 (f i))
      (m := 1+S) (d := δ) (fun l _ => by
        show Expansion (1+S) δ ((v l).elim 1 (f i))
        cases v l with
        | none =>
          exact expansion_mono (Low.const (n := m) (d := δ) (1:K)).expand
            (Nat.le_add_right 1 S) le_rfl
        | some j => exact hf i j)
    simpa using key
  let bad (p : Fin t × (Fin r → Option J)) := univ.filter (fun w : Fin m → Kˣ =>
    ∑ x, test (fun j => (w j : K)) x * g p.1 p.2 x ≠ 0)
  have hbad (p : Fin t × (Fin r → Option J)) :
      (bad p).card ≤ (1+S)^r * volume K m (r*δ) := support_bound (hg p.1 p.2)
  have hall : (univ.biUnion bad).card < (univ : Finset (Fin m → Kˣ)).card := by
    refine lt_of_le_of_lt (card_biUnion_le.trans
      (sum_le_card_nsmul _ _ _ (fun p _ => hbad p))) ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option, smul_eq_mul]
    rw [mul_assoc]
    exact h
  obtain ⟨w, -, hw⟩ := exists_mem_not_mem_of_card_lt_card hall
  let w' : Fin m → K := fun j => (w j : K)
  have hz (i : Fin t) (T : Finset J) (hT : T.card ≤ r) :
      ∑ x, test w' x * ∏ j ∈ T, f i j x = 0 := by
    obtain ⟨v, hv⟩ := pad_prod (f i) T hT
    have hn : w ∉ bad (i, v) := fun hm => hw (mem_biUnion.mpr ⟨_, mem_univ _, hm⟩)
    have h0 : ∑ x, test w' x * g i v x = 0 :=
      not_not.mp fun hne => hn (mem_filter.mpr ⟨mem_univ _, hne⟩)
    have hgv : g i v = ∏ j ∈ T, f i j := hv
    rw [hgv] at h0
    simpa only [Finset.prod_apply] using h0
  let W (x : Fin t → Cube m) : K := ∏ i, test w' (x i)
  have bit : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  have hsum (x : Fin t → Cube m) (j : J) :
      ∑ i, f i j (x i) = 1 + ι (∑ i, F i j (x i)) := by
    simp [f, c, sum_add_distrib, map_sum]
  have H : ∑ x : Fin t → Cube m, W x * ∏ j, ∑ i, f i j (x i) ≠ 0 := by
    rw [sum_eq_single (fun _ => origin m)]
    · apply mul_ne_zero
      · apply prod_ne_zero_iff.mpr
        intro i _
        simp [test, origin, w', Finset.prod_ne_zero_iff]
      · apply prod_ne_zero_iff.mpr
        intro j _
        rw [hsum]
        simp [hb]
    · intro x _ hx
      obtain ⟨j,hj⟩ := not_forall.mp (mt (hu x) hx)
      have e : ∑ i, f i j (x i) = 0 := by
        rw [hsum, bit _ hj, map_one]
        exact CharTwo.add_self_eq_zero (1:K)
      rw [prod_eq_zero (mem_univ j) e, mul_zero]
    · simp
  apply le_of_not_lt
  intro hlt
  apply H
  simp_rw [Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro gg _
  let Sf (i : Fin t) := univ.filter (fun j => gg j = i)
  have hs : ∃ i, (Sf i).card ≤ r := by
    refine not_forall_not.mp fun hall' => ?_
    have le := sum_le_sum (s := univ) (fun i _ => Nat.succ_le_of_lt (not_le.mp (hall' i)))
    simp [Sf, sum_card_fiberwise_eq_card_filter] at le
    exact not_le.mpr hlt le
  let G (i : Fin t) (x : Cube m) := test w' x * ∏ j ∈ Sf i, f i j x
  have E (x : Fin t → Cube m) :
      W x * ∏ j, f (gg j) j (x (gg j)) = ∏ i, G i (x i) := by
    simp only [G, W, prod_mul_distrib]
    congr 1
    rw [← prod_fiberwise univ gg (fun j => f (gg j) j (x (gg j)))]
    apply prod_congr rfl; intro i _
    apply prod_congr rfl; intro j hj
    rw [(mem_filter.mp hj).2]
  simp_rw [E]
  rw [← Fintype.prod_sum]
  obtain ⟨i,hi⟩ := hs
  exact prod_eq_zero (mem_univ i) (hz i (Sf i) hi)
end CC2.Problems.Majority.Moduli
end
