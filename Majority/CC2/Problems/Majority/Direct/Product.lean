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
import CC2.Degree
import CC2.HalfExceptions
import CC2.HalfTernary
import CC2.Model
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Direct
open HalfTernary HalfExceptions
variable {m r t : ℕ} {J I : Type} [Fintype J] [Fintype I]

theorem far_shift (u : J → Fin m → Trit)
    (h : Fintype.card J * ((2*m+1)^(r+1) * 2^m) < 3^m) :
    ∃ z, ∀ j, r < zeros (z + u j) := by
  let bad := univ.biUnion (fun i => univ.filter (fun z : Fin m → Trit => zeros (z + u i) ≤ r))
  have hbad : bad.card < 3 ^ m := by
    refine lt_of_le_of_lt card_biUnion_le (lt_of_le_of_lt ?_ h)
    rw [← smul_eq_mul, ← card_univ (α := J), ← sum_const]
    apply sum_le_sum; intro i _
    refine le_trans (le_of_eq ?_) (card_dense (M := m) r)
    apply card_bij (fun z _ => z + u i)
    · intro z hz; simpa using hz
    · intro z _ z' _ h'; simpa using h'
    · intro v hv
      refine ⟨v - u i, by simpa using hv, by simp⟩
  obtain ⟨z, -, hz⟩ := exists_mem_not_mem_of_card_lt_card (s := bad)
    (t := univ) (by simpa [Fintype.card_fun, ZMod.card] using hbad)
  exact ⟨z, fun i => by_contra fun hn =>
    hz (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, not_lt.mp hn⟩⟩)⟩

theorem pad_sum {A B : Type} [Fintype A] [AddCommMonoid B] (f : A → B)
    (hr : Fintype.card A ≤ r) :
    ∃ v : Fin r → Option A, ∑ i, (v i).elim 0 f = ∑ a, f a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := A) (β := Fin r) (by simpa)
  let v (i : Fin r) := if h : ∃ a, e a = i then some h.choose else none
  refine ⟨v, ?_⟩
  rw [← sum_subset (subset_univ (univ.image e)) (f := fun i => (v i).elim 0 f) ?_,
    sum_image e.injective.injOn]
  · apply sum_congr rfl; intro a _
    have h : ∃ b, e b = e a := ⟨a,rfl⟩
    simp [v, h, e.injective h.choose_spec]
  · intro i _ hi
    simp at hi
    simp [v, hi]

omit [Fintype J] in
/-- One shift works for all short products, including products with different
affine offsets in every factor. -/
theorem annihilator (u : I → Fin m → Trit)
    (h : (Fintype.card I + 1)^r * ((2*m+1)^(r+1) * 2^m) < 3^m) :
    ∃ z : Fin m → Trit, ∀ (f : J → Cube m → F4),
      (∀ j, ∃ p : I → Cube m → F4, (∀ a, p a ∈ Low4 m 1) ∧
        ∀ x, f j x = ∑ a, psi (u a) x * p a x) →
      ∀ S : Finset J, S.card ≤ r → ∑ x, psi z x * ∏ j ∈ S, f j x = 0 := by
  let U (v : Fin r → Option I) := ∑ i, (v i).elim 0 u
  obtain ⟨z,hz⟩ := far_shift (r := r) U (by simpa [Fintype.card_fun,ZMod.card] using h)
  refine ⟨z, fun f hf S hS => ?_⟩
  choose p hp he using hf
  simp_rw [← prod_attach S (fun j => f j _), he]
  change ∑ x, psi z x * (∏ j : S, ∑ a, psi (u a) x * p j.val a x) = 0
  simp_rw [Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  let w (j : S) := u (a j)
  obtain ⟨v,hv⟩ := pad_sum w (r := r) (by simpa)
  have hw : r < zeros (z + ∑ j, w j) := by
    let V (i : Fin r) := (v i).map a
    have ev : U V = ∑ j, w j := by
      rw [← hv]
      apply sum_congr rfl; intro i _
      unfold V
      cases v i <;> rfl
    rw [← ev]; exact hz V
  have H := low4_prod univ (fun j : S => p j.val (a j)) (fun j => hp _ _)
  rw [← orth4_low _ (low4_mono (by simpa using hS : 1 * (univ : Finset S).card ≤ r) H) hw]
  apply sum_congr rfl; intro x _
  rw [prod_mul_distrib, ← mul_assoc, psi_sum, psi_mul, Finset.prod_apply]

/-- Multiplying one linear factor per output coordinate separates the base
tuple. In every expanded term a short fiber forces cancellation. -/
theorem product_price (ht : 0 < t) (F : Fin t → J → Cube m → Bit)
    (hu : ∀ x : Fin t → Cube m, (∀ j, ∑ i, F i j (x i) = 0) → x = fun _ => origin m)
    (hb : ∀ i j, F i j (origin m) = 0)
    (u : I → Fin m → Trit)
    (he : ∀ i j (c : F4), ∃ p : I → Cube m → F4, (∀ a, p a ∈ Low4 m 1) ∧
        ∀ x, c + ι2 (F i j x) = ∑ a, psi (u a) x * p a x)
    (h : (Fintype.card I + 1)^r * ((2*m+1)^(r+1) * 2^m) < 3^m) :
    t * (r+1) ≤ Fintype.card J := by
  obtain ⟨z,hz⟩ := annihilator (J := J) u h
  let c (i : Fin t) : F4 := if i = ⟨0, ht⟩ then 1 else 0
  let f (i : Fin t) (j : J) (x : Cube m) := c i + ι2 (F i j x)
  let W (x : Fin t → Cube m) := ∏ i, psi z (x i)
  have H : ∑ x : Fin t → Cube m, W x * ∏ j, ∑ i, f i j (x i) = 1 := by
    rw [sum_eq_single (fun _ => origin m)]
    · simp [W, f, hb, c, psi_origin]
    · intro x _ hx
      obtain ⟨j,hj⟩ := not_forall.mp (mt (hu x) hx)
      have e : ∑ i, f i j (x i) = 0 := by
        simp only [f, sum_add_distrib, ← map_sum]
        rw [ι2_cases, if_neg hj]
        simp [c, char_two]
      rw [prod_eq_zero (mem_univ j) e, mul_zero]
    · simp
  by_contra! hlt
  simp_rw [Fintype.prod_sum, mul_sum] at H
  rw [sum_comm] at H
  apply zero_ne_one (α := F4)
  refine Eq.trans ?_ H
  symm
  apply sum_eq_zero
  intro g _
  let S (i : Fin t) := univ.filter (fun j => g j = i)
  have hs : ∃ i, (S i).card ≤ r := by
    by_contra! hall
    have le := sum_le_sum (s := univ) (fun i _ => Nat.succ_le_of_lt (hall i))
    simp [S, sum_card_fiberwise_eq_card_filter] at le
    exact not_le.mpr hlt le
  let G (i : Fin t) (x : Cube m) := psi z x * ∏ j ∈ S i, f i j x
  have E (x : Fin t → Cube m) :
      W x * ∏ j, f (g j) j (x (g j)) = ∏ i, G i (x i) := by
    simp only [G, W, prod_mul_distrib]
    congr 1
    rw [← prod_fiberwise univ g (fun j => f (g j) j (x (g j)))]
    apply prod_congr rfl; intro i _
    apply prod_congr rfl; intro j hj
    rw [(mem_filter.mp hj).2]
  simp_rw [E]
  rw [← Fintype.prod_sum]
  obtain ⟨i,hi⟩ := hs
  exact prod_eq_zero (mem_univ i) (hz (f i) (fun j => he i j (c i)) (S i) hi)
end CC2.Problems.Majority.Direct
end
