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
import CC2.Degree
import CC2.Fourier
import CC2.Majority
import CC2.Model
import CC2.ModuliField
import CC2.ModuliRows
import CC2.ModuliSpectrum
import CC2.Subexp
open Finset Polynomial
open scoped Classical Pointwise
noncomputable section
namespace CC2.Moduli.Threshold
open CC2.Moduli.Spectrum
open CC2.Majority (ones ones_eq_card ind ones_ind)
variable {n m t a s r θ c M : ℕ} {q β : ℕ}

/-- The residue modulo 2. -/
def π₂ (Q : ℕ) : ZMod (2*Q) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 Q) (ZMod 2)

/-- The residue modulo Q. -/
def πQ (Q : ℕ) : ZMod (2*Q) →+* ZMod Q := ZMod.castHom (dvd_mul_left Q 2) (ZMod Q)

theorem crt_inj {Q : ℕ} [NeZero Q] (hQ : Nat.Coprime 2 Q) (z z' : ZMod (2*Q))
    (h2 : π₂ Q z = π₂ Q z') (hQ' : πQ Q z = πQ Q z') : z = z' := by
  haveI : NeZero (2*Q) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne Q)⟩
  exact cast_pair_injective rfl hQ (dvd_mul_right 2 Q) (dvd_mul_left Q 2) z z' h2 hQ'

theorem coprime_two_pow [Fact q.Prime] (hq2 : q ≠ 2) : Nat.Coprime 2 (q^β) :=
  Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two (Fact.out : q.Prime)).mpr
    (Ne.symm hq2))

theorem dot_origin {R : Type} [CommRing R] (w : Fin M → R) : dot w (origin M) = 0 := by
  simp [dot, origin]

/-- **A tuple of odd channels cannot isolate a point.** Let c rows read forms Wz on a cube of
dimension M, and let each j in a finite set carry its own tables T j with values modulo q^β.
If the origin is the only point at which every sum of tables takes its value at the origin,
then 2ᴹ ≤ (c+1)^((q^β−1)·#j)·(M+1)^((q^β−1)²·#j). -/
theorem tuple [Fact q.Prime] (hq2 : q ≠ 2) {κ : Type} [Fintype κ]
    (Wz : Fin c → Fin M → ZMod (2*q^β)) (T : κ → Fin c → ZMod (2*q^β) → ZMod (q^β))
    (h : ∀ z : Cube M, (∀ j, ∑ l, T j l (dot (Wz l) z) = ∑ l, T j l 0) → z = origin M) :
    2^M ≤ ((c+1)^(q^β-1))^Fintype.card κ *
      (M+1)^(Fintype.card κ * ((q^β-1)*(q^β-1))) := by
  have hq : q.Prime := Fact.out
  haveI : NeZero (q^β) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 q).mp (by exact_mod_cast h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  let ω : Wave (ZMod 2) (ZMod q) := Wave.sign h2
  let B : Finset (Fin M → ZMod 2) := insert 0 (univ.image fun l => π₂ (q^β) ∘ Wz l)
  have hB0 : (0 : Fin M → ZMod 2) ∈ B := mem_insert_self _ _
  have hBc : B.card ≤ c + 1 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact card_image_le.trans (by simp)
  have hrow : ∀ l (g : ZMod (2*q^β) → ZMod q),
      Spec ω B (q^β - 1) (fun z => g (dot (Wz l) z)) := by
    intro l g
    refine row_spec ω (π₂ (q^β)) (πQ (q^β)) (crt_inj (coprime_two_pow hq2)) (Wz l) g ?_
    intro e
    have he : e = 0 ∨ e = 1 := by revert e; decide
    rcases he with rfl | rfl
    · rw [zero_smul]; exact hB0
    · rw [one_smul]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
  let F (j : κ) : Cube M → ZMod q := fun z =>
    if ∑ l, T j l (dot (Wz l) z) = ∑ l, T j l 0 then 1 else 0
  have hF : ∀ j, Spec ω (sums B (q^β-1)) ((q^β-1)*(q^β-1)) (F j) := by
    intro j
    have key := sum_spec (ω := ω) hB0 (fun l (z : Cube M) => T j l (dot (Wz l) z))
      (fun l g => hrow l (fun v => g (T j l v))) univ (q^β-1)
      (fun v => if v = ∑ l, T j l 0 then (1 : ZMod q) else 0) 0 (kill_prime_pow _)
    simpa [F] using key
  have hP := Spec.prod (ω := ω) univ F (fun j _ => hF j)
  have hs : (∏ j, F j) = spike M (ZMod q) := by
    funext z
    rw [Finset.prod_apply]
    unfold spike
    by_cases hz : z = origin M
    · subst hz
      rw [if_pos rfl]
      refine prod_eq_one fun j _ => ?_
      simp [F, dot_origin]
    · rw [if_neg hz]
      obtain ⟨j, hj⟩ := not_forall.mp (mt (h z) hz)
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  rw [hs, card_univ] at hP
  have key := hP.spike
  rw [ZMod.card] at key
  have e1 : (2 - 1 : ℕ)^M = 1 := by simp
  rw [e1, mul_one] at key
  refine key.trans (Nat.mul_le_mul_right _ ?_)
  exact (card_sums _ _).trans (Nat.pow_le_pow_left
    ((card_sums _ _).trans (Nat.pow_le_pow_left hBc _)) _)

/-- The embedding of 𝔽₂ in a field of characteristic 2. -/
def ι (K : Type) [Field K] [CharP K 2] : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

theorem ι_ne {K : Type} [Field K] [CharP K 2] {b : ZMod 2} (h : b ≠ 0) : ι K b = 1 := by
  have hb : b = 1 := by revert b; decide
  rw [hb, map_one]

/-- **The price of a unique zero sum.** Multiply one affine factor per coordinate. In every
expanded term one of the t strings receives at most r factors, and the character w kills it. -/
theorem product_price {K : Type} [Field K] [CharP K 2] {J : Type} [CommRing J] [Fintype J]
    (ω : Wave J K) {Jx : Type} [Fintype Jx] (ht : 0 < t)
    (F : Fin t → Jx → Cube m → ZMod 2)
    (hu : ∀ x : Fin t → Cube m, (∀ j, ∑ i, F i j (x i) = 0) → x = fun _ => origin m)
    (hb : ∀ i j, F i j (origin m) = 0)
    (B : Finset (Fin m → J)) (h0 : (0 : Fin m → J) ∈ B)
    (he : ∀ i j (e : K), Spec ω B 1 (fun x => e + ι K (F i j x)))
    (w : Fin m → J) (hw : ∀ b ∈ sums B r, r < agree b w) :
    t * (r+1) ≤ Fintype.card Jx := by
  let τ : Cube m → K := test (fun j => (ω.χ (w j) : K))
  have hτ : τ (origin m) ≠ 0 := by
    simp [τ, test, origin, Finset.prod_ne_zero_iff]
  have hz : ∀ (i : Fin t) (e : K) (S : Finset Jx), S.card ≤ r →
      ∑ x, τ x * ∏ j ∈ S, (e + ι K (F i j x)) = 0 := by
    intro i e S hS
    have hp := Spec.prod (ω := ω) S (fun j x => e + ι K (F i j x)) (fun j _ => he i j e)
    have hp' := hp.mono (sums_mono h0 hS) (by simpa using hS)
    have := hp'.kill w hw
    simpa [Finset.prod_apply] using this
  let e (i : Fin t) : K := if i = ⟨0, ht⟩ then 1 else 0
  let f (i : Fin t) (j : Jx) (x : Cube m) : K := e i + ι K (F i j x)
  let Wt (x : Fin t → Cube m) : K := ∏ i, τ (x i)
  have H : ∑ x : Fin t → Cube m, Wt x * ∏ j, ∑ i, f i j (x i) = τ (origin m)^t := by
    rw [sum_eq_single (fun _ => origin m)]
    · simp [Wt, f, hb, e]
    · intro x _ hx
      obtain ⟨j, hj⟩ := not_forall.mp (mt (hu x) hx)
      have e0 : ∑ i, f i j (x i) = 0 := by
        simp only [f, sum_add_distrib, ← map_sum]
        rw [ι_ne hj]
        simp only [e, sum_ite_eq', mem_univ, if_true]
        exact CharTwo.add_self_eq_zero 1
      rw [prod_eq_zero (mem_univ j) e0, mul_zero]
    · simp
  by_contra! hlt
  simp_rw [Fintype.prod_sum, mul_sum] at H
  rw [sum_comm] at H
  apply pow_ne_zero t hτ
  rw [← H]
  apply sum_eq_zero
  intro g _
  let S (i : Fin t) := univ.filter (fun j => g j = i)
  have hs : ∃ i, (S i).card ≤ r := by
    by_contra! hall
    have le := sum_le_sum (s := univ) (fun i _ => Nat.succ_le_of_lt (hall i))
    simp [S, sum_card_fiberwise_eq_card_filter] at le
    exact not_le.mpr hlt le
  let G (i : Fin t) (x : Cube m) := τ x * ∏ j ∈ S i, f i j x
  have E (x : Fin t → Cube m) :
      Wt x * ∏ j, f (g j) j (x (g j)) = ∏ i, G i (x i) := by
    simp only [G, Wt, prod_mul_distrib]
    congr 1
    rw [← prod_fiberwise univ g (fun j => f (g j) j (x (g j)))]
    apply prod_congr rfl; intro i _
    apply prod_congr rfl; intro j hj
    rw [(mem_filter.mp hj).2]
  simp_rw [E]
  rw [← Fintype.prod_sum]
  obtain ⟨i, hi⟩ := hs
  exact prod_eq_zero (mem_univ i) (hz i (e i) (S i) hi)

abbrev Layout (n m t a : ℕ) := Fin n ≃ Option (Fin m ⊕ Fin t ⊕ Fin a ⊕ Fin m)

/-- The input with control c, variable block x, prefix p, fixed block u and completion z. -/
def place (e : Layout n m t a) (b : Bool) (x : Cube m) (p : Cube t) (u : Cube a) (z : Cube m) :
    Cube n := fun j => match e j with
  | none => b
  | some (.inl i) => x i
  | some (.inr (.inl i)) => p i
  | some (.inr (.inr (.inl i))) => u i
  | some (.inr (.inr (.inr i))) => z i

theorem ones_place (e : Layout n m t a) (b : Bool) (x : Cube m) (p : Cube t) (u : Cube a)
    (z : Cube m) :
    ones (place e b x p u z) =
      (if b then 1 else 0) + (ones x + (ones p + (ones u + ones z))) := by
  unfold ones
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, place, Equiv.apply_symm_apply]

theorem ones_origin : ones (origin M) = 0 := by simp [ones, origin]

theorem ones_pos {x : Cube m} (h : x ≠ origin m) : 0 < ones x := by
  rw [ones_eq_card, card_pos]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, by simpa [origin] using hi⟩⟩

theorem weight_exists {d k : ℕ} (h : k ≤ d) : ∃ x : Cube d, ones x = k := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (n := k) (s := (univ : Finset (Fin d)))
    (by simpa using h)
  exact ⟨ind S, (ones_ind _).trans hS⟩
section Rows
variable {N : ℕ} {Γ : Type} [AddCommGroup Γ]

/-- The rows of a form on the four blocks. -/
def rX (e : Layout n m t a) (w : Fin n → ZMod N) : Fin m → ZMod N :=
  fun i => w (e.symm (some (.inl i)))
def rP (e : Layout n m t a) (w : Fin n → ZMod N) : Fin t → ZMod N :=
  fun i => w (e.symm (some (.inr (.inl i))))
def rU (e : Layout n m t a) (w : Fin n → ZMod N) : Fin a → ZMod N :=
  fun i => w (e.symm (some (.inr (.inr (.inl i)))))
def rZ (e : Layout n m t a) (w : Fin n → ZMod N) : Fin m → ZMod N :=
  fun i => w (e.symm (some (.inr (.inr (.inr i)))))

theorem dot_place (e : Layout n m t a) (w : Fin n → ZMod N) (b : Bool) (x : Cube m)
    (p : Cube t) (u : Cube a) (z : Cube m) :
    dot w (place e b x p u z) = (if b then w (e.symm none) else 0) +
      (dot (rX e w) x + (dot (rP e w) p + (dot (rU e w) u + dot (rZ e w) z))) := by
  unfold dot
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, place, Equiv.apply_symm_apply,
    rX, rP, rU, rZ]

/-- The sum of the tables of the rows. -/
def rowSum (W : Fin s → Fin n → ZMod N) (P : Fin s → ZMod N → Γ) (x : Cube n) : Γ :=
  ∑ l, P l (dot (W l) x)

/-- The rows that read input j and have a nonzero table. -/
def inc (W : Fin s → Fin n → ZMod N) (P : Fin s → ZMod N → Γ) (j : Fin n) : Finset (Fin s) :=
  univ.filter fun l => W l j ≠ 0 ∧ P l ≠ 0
variable (e : Layout n m t a) (W : Fin s → Fin n → ZMod N) (P : Fin s → ZMod N → Γ)

/-- The change of the table of row l when the control is switched on. -/
def change (l : Fin s) (v : ZMod N) : Γ := P l (W l (e.symm none) + v) - P l v

def feature (l : Fin s) (p : Cube t) (v : ZMod N) (x : Cube m) : Γ :=
  change e W P l (dot (rX e (W l)) x + (dot (rP e (W l)) p + v)) -
    change e W P l (dot (rP e (W l)) p + v)

def offset (l : Fin s) (u : Cube a) (z : Cube m) : ZMod N :=
  dot (rU e (W l)) u + dot (rZ e (W l)) z

/-- The difference of the sum between the two settings of the control. -/
def delta (x : Cube m) (p : Cube t) (u : Cube a) (z : Cube m) : Γ :=
  rowSum W P (place e true x p u z) - rowSum W P (place e false x p u z)

theorem delta_sum (x : Cube m) (p : Cube t) (u : Cube a) (z : Cube m) :
    delta e W P x p u z =
      ∑ l, change e W P l (dot (rX e (W l)) x + (dot (rP e (W l)) p + offset e W l u z)) := by
  unfold delta rowSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [dot_place, dot_place]
  simp [change, offset]

theorem feature_origin (l : Fin s) (p : Cube t) (v : ZMod N) :
    feature e W P l p v (origin m) = 0 := by
  simp [feature, dot_origin]

theorem delta_eq (x : Cube m) (p : Cube t) (u : Cube a) (z : Cube m) :
    delta e W P x p u z - delta e W P (origin m) p u z =
      ∑ l ∈ inc W P (e.symm none), feature e W P l p (offset e W l u z) x := by
  rw [delta_sum, delta_sum, ← sum_sub_distrib]
  symm
  have hf : ∀ l, change e W P l (dot (rX e (W l)) x + (dot (rP e (W l)) p + offset e W l u z)) -
      change e W P l (dot (rX e (W l)) (origin m) + (dot (rP e (W l)) p + offset e W l u z)) =
      feature e W P l p (offset e W l u z) x := by
    intro l; simp [feature, dot_origin]
  simp_rw [hf]
  apply sum_subset (filter_subset _ _)
  intro l _ hl
  simp only [inc, mem_filter, mem_univ, true_and, not_and_or, not_not] at hl
  rcases hl with hl | hl
  · simp [feature, change, hl]
  · simp [feature, change, hl]
end Rows
end CC2.Moduli.Threshold
end

open Finset Polynomial
open scoped Classical Pointwise
noncomputable section
namespace CC2.Moduli.Threshold
open CC2.Moduli.Spectrum
open CC2.Majority (ones ones_eq_card ind ones_ind)
variable {n m t a s r θ c M : ℕ} {q β : ℕ}

/-- **An edge at θ.** On inputs of weight at least θ the value of V determines U. An input of
weight θ − 1 and an input of weight at least θ with the same V have different U. -/
structure Edge {Γ : Type} (U : Cube n → ZMod 2) (V : Cube n → Γ) (θ : ℕ) : Prop where
  inj : ∀ x x', θ ≤ ones x → θ ≤ ones x' → V x = V x' → U x = U x'
  sep : ∀ x x', θ ≤ ones x → ones x' + 1 = θ → V x = V x' → U x ≠ U x'
section Core
variable [Fact q.Prime] (W : Fin s → Fin n → ZMod (2*q^β)) (P : Fin s → ZMod (2*q^β) → ZMod 2)
  (R : Fin s → ZMod (2*q^β) → ZMod (q^β))

/-- **The ladder is unique.** Prefix i has weight i and the fixed block of step k has weight
θ − 1 − k. If the sum over the ladder of the control differences does not depend on the
variable strings, at every completion, then all variable strings are zero. -/
theorem unique (hq2 : q ≠ 2) (e : Layout n m t a)
    (hE : Edge (rowSum W P) (rowSum W R) θ) (p : Fin t → Cube t)
    (hw : ∀ i, ones (p i) = i.val) (ht : t ≤ θ) (u : Fin t → Cube a)
    (hu : ∀ i, ones (u i) = θ - 1 - i.val)
    (hs : ((s+1)^(q^β-1))^(4*t) * (m+1)^(4*t*((q^β-1)*(q^β-1))) < 2^m)
    (x : Fin t → Cube m)
    (hx : ∀ k z, ∑ i, (delta e W P (x i) (p i) (u k) z -
      delta e W P (origin m) (p i) (u k) z) = 0) :
    x = fun _ => origin m := by
  by_contra hn
  let S := univ.filter (fun i => x i ≠ origin m)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let k := S.min' hS
  have hk : x k ≠ origin m := (mem_filter.mp (min'_mem S hS)).2
  have hkt := k.isLt
  let xx (i : Fin t) (d : Bool) : Cube m := if d then x i else origin m
  let φ (j : Fin t × Bool × Bool) (z : Cube m) : Cube n :=
    place e j.2.2 (xx j.1 j.2.1) (p j.1) (u k) z
  let T (j : Fin t × Bool × Bool) (l : Fin s) (v : ZMod (2*q^β)) : ZMod (q^β) :=
    R l ((if j.2.2 then W l (e.symm none) else 0) +
      (dot (rX e (W l)) (xx j.1 j.2.1) + (dot (rP e (W l)) (p j.1) +
        (dot (rU e (W l)) (u k) + v))))
  have HV : ∀ j z, ∑ l, T j l (dot (rZ e (W l)) z) = rowSum W R (φ j z) := by
    intro j z
    unfold rowSum
    apply sum_congr rfl
    intro l _
    simp only [T, φ]
    rw [dot_place]
  have HV0 : ∀ j, ∑ l, T j l 0 = rowSum W R (φ j (origin m)) := by
    intro j
    rw [← HV j (origin m)]
    simp only [dot_origin]
  have H := tuple hq2 (fun l => rZ e (W l)) T (by
    intro z hz
    by_contra hy
    have hpos := ones_pos hy
    have hV : ∀ j, rowSum W R (φ j z) = rowSum W R (φ j (origin m)) := by
      intro j
      rw [← HV, ← HV0]
      exact hz j
    let U (i : Fin t) (d b : Bool) (z' : Cube m) : ZMod 2 := rowSum W P (φ (i, d, b) z')
    have wt : ∀ (i : Fin t) (d b : Bool) (z' : Cube m), ones (φ (i, d, b) z') =
        (if b then 1 else 0) + (ones (xx i d) + (i.val + (θ - 1 - k.val + ones z'))) := by
      intro i d b z'
      simp only [φ]
      rw [ones_place, hw, hu]
    have same : ∀ (i : Fin t) (d b : Bool),
        θ ≤ (if b then 1 else 0) + (ones (xx i d) + (i.val + (θ - 1 - k.val))) →
        U i d b z = U i d b (origin m) := by
      intro i d b hθ
      apply hE.inj _ _ _ _ (hV (i, d, b))
      · rw [wt]; omega
      · rw [wt, ones_origin]; omega
    have D : ∀ (i : Fin t) (z' : Cube m),
        delta e W P (x i) (p i) (u k) z' - delta e W P (origin m) (p i) (u k) z' =
          (U i true true z' - U i true false z') - (U i false true z' - U i false false z') := by
      intro i z'
      simp only [delta, U, φ, xx, if_true, Bool.false_eq_true, if_false]
    have eq : ∑ i, ((delta e W P (x i) (p i) (u k) z -
        delta e W P (origin m) (p i) (u k) z) -
        (delta e W P (x i) (p i) (u k) (origin m) -
        delta e W P (origin m) (p i) (u k) (origin m))) = 0 := by
      rw [sum_sub_distrib, hx k z, hx k (origin m), sub_self]
    have h₀ : ones (xx k false) = 0 := by simp [xx, ones_origin]
    have h₁ : 0 < ones (xx k true) := by simpa [xx] using ones_pos hk
    rw [sum_eq_single k] at eq
    · rw [D, D] at eq
      have h11 := same k true true (by omega)
      have h10 := same k true false (by simp only [Bool.false_eq_true, if_false]; omega)
      have h01 := same k false true (by simp only [if_true]; omega)
      have h00 : U k false false z ≠ U k false false (origin m) := by
        apply hE.sep _ _ _ _ (hV (k, false, false))
        · rw [wt]; simp only [Bool.false_eq_true, if_false]; omega
        · rw [wt, ones_origin]; simp only [Bool.false_eq_true, if_false]; omega
      apply h00
      rw [h11, h10, h01] at eq
      linear_combination eq
    · intro i _ hi
      rw [D, D]
      by_cases he : x i = origin m
      · have hd : ∀ b z', U i true b z' = U i false b z' := by
          intro b z'; simp [U, φ, xx, he]
        simp [hd]
      · have hki : k < i :=
          lt_of_le_of_ne (min'_le S i (mem_filter.mpr ⟨mem_univ _, he⟩)) (Ne.symm hi)
        have hki' : k.val < i.val := hki
        rw [same i true true (by omega), same i true false (by omega),
          same i false true (by omega), same i false false (by omega)]
        ring
    · simp)
  have hc : Fintype.card (Fin t × Bool × Bool) = 4*t := by
    simp; ring
  rw [hc] at H
  exact not_le.mpr hs H

/-- **Finite tradeoff at an edge.** With a ladder of t ≤ θ prefixes, a variable block and a
completion block of m inputs each, and θ − 1 further inputs to reach the edge, every input is
read by at least t(r+1)/(2q^β) rows with a nonzero binary table. -/
theorem edge_incident (hq2 : q ≠ 2) (hβ : 0 < β) (hE : Edge (rowSum W P) (rowSum W R) θ)
    (j : Fin n) (ht : 0 < t) (htθ : t ≤ θ) (hn : 2*m + t + θ ≤ n)
    (hs : ((s+1)^(q^β-1))^(4*t) * (m+1)^(4*t*((q^β-1)*(q^β-1))) < 2^m)
    (hr : ((inc W P j).card * q^β + 1)^r * ((m+1)^r * (q^β-1)^m) < (q^β)^m) :
    t * (r+1) ≤ (inc W P j).card * (2*q^β) := by
  have hq : q.Prime := Fact.out
  haveI : NeZero (q^β) := ⟨pow_ne_zero _ hq.ne_zero⟩
  haveI : NeZero (2*q^β) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne _)⟩
  haveI : Fact (1 < q^β) := ⟨Nat.one_lt_pow hβ.ne' hq.one_lt⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, _, _, _, -, ⟨ω⟩⟩ := exists_wave (q := 2) (m₀ := q^β) (coprime_two_pow hq2)
  -- the layout
  let a := n - (2*m + t + 1)
  have hc : Fintype.card (Fin n) =
      Fintype.card (Option (Fin m ⊕ Fin t ⊕ Fin a ⊕ Fin m)) := by
    simp [a]; omega
  let e₀ := Fintype.equivOfCardEq hc
  let e : Layout n m t a := (Equiv.swap j (e₀.symm none)).trans e₀
  have ej : e.symm none = j := by simp [e]
  choose u hu using fun i : Fin t => weight_exists (d := a) (k := θ - 1 - i.val)
    (by unfold a; omega)
  choose p hw using fun i : Fin t => weight_exists i.isLt.le
  rw [← ej] at hr ⊢
  -- the tests
  let Jx := {l // l ∈ inc W P (e.symm none)} × ZMod (2*q^β)
  let F (i : Fin t) (lv : Jx) : Cube m → ZMod 2 := feature e W P lv.1.val (p i) lv.2
  have eq : Fintype.card Jx = (inc W P (e.symm none)).card * (2*q^β) := by
    simp [Jx, ZMod.card]
  rw [← eq]
  -- the frequencies
  let B : Finset (Fin m → ZMod (q^β)) := insert 0
    ((univ : Finset ({l // l ∈ inc W P (e.symm none)} × ZMod (q^β))).image
      fun lc => lc.2 • (πQ (q^β) ∘ rX e (W lc.1.val)))
  have hB0 : (0 : Fin m → ZMod (q^β)) ∈ B := mem_insert_self _ _
  have hBc : B.card ≤ (inc W P (e.symm none)).card * q^β + 1 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact card_image_le.trans (by simp [ZMod.card])
  obtain ⟨w, hw'⟩ := far_exists (sums B r) r (by
    rw [ZMod.card]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hr
    exact (card_sums _ _).trans (Nat.pow_le_pow_left hBc _))
  let π₁ : ZMod (2*q^β) →+* ZMod (2^1) :=
    ZMod.castHom (show 2^1 ∣ 2*q^β from ⟨q^β, by ring⟩) (ZMod (2^1))
  have hinj : ∀ z z' : ZMod (2*q^β), πQ (q^β) z = πQ (q^β) z' → π₁ z = π₁ z' → z = z' := by
    intro z z' h1 h2
    exact cast_pair_injective (e := 2^1) (f := q^β) (by ring)
      (by rw [pow_one]; exact coprime_two_pow hq2)
      ⟨q^β, by ring⟩ (dvd_mul_left _ 2) z z' h2 h1
  refine product_price ω ht F ?_ (fun i lv => feature_origin e W P _ _ _) B hB0 ?_ w hw'
  · intro x hx
    apply unique W P R hq2 e hE p hw htθ u hu hs
    intro k z
    simp_rw [delta_eq]
    rw [sum_comm]
    apply sum_eq_zero
    intro l hl
    exact hx (⟨l, hl⟩, offset e W l (u k) z)
  · intro i lv e'
    have key := row_spec (B := B) ω (πQ (q^β)) π₁ hinj (rX e (W lv.1.val))
      (fun v => e' + ι K (change e W P lv.1.val (v + (dot (rP e (W lv.1.val)) (p i) + lv.2)) -
        change e W P lv.1.val (dot (rP e (W lv.1.val)) (p i) + lv.2)))
      (fun c => mem_insert_of_mem (mem_image.mpr ⟨(lv.1, c), mem_univ _, rfl⟩))
    exact key.mono (Subset.refl _) (by norm_num)
end Core
end CC2.Moduli.Threshold
end
