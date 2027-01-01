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
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.Goal
import CC2.Majority
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliRows
import CC2.Problems.Majority.Direct.Controls
import CC2.Problems.Majority.Direct.Unique
import CC2.Problems.Majority.Moduli.Product
import CC2.Problems.Majority.Moduli.Reading
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Moduli
open CC2.Majority CC2.Moduli
variable {μ Q n m t a s r : ℕ}

def rowX (e : Direct.Layout n m t a) (g : Row (2*Q) μ n) (i : Fin m) : ZMod μ :=
  g.wire (e.symm (some (.inl i)))

def rowP (e : Direct.Layout n m t a) (g : Row (2*Q) μ n) (i : Fin t) : ZMod μ :=
  g.wire (e.symm (some (.inr (.inl i))))

def offset (e : Direct.Layout n m t a) (g : Row (2*Q) μ n) (q : Cube a) (y : Cube m) : ZMod μ :=
  dot (fun i => g.wire (e.symm (some (.inr (.inr (.inl i)))))) q +
  dot (fun i => g.wire (e.symm (some (.inr (.inr (.inr i)))))) (flipInput y)

/-- The binary table of a row. -/
def tableBit (g : Row (2*Q) μ n) (v : ZMod μ) : ZMod 2 := hom2 Q (g.table v)

def change (e : Direct.Layout n m t a) (g : Row (2*Q) μ n) (v : ZMod μ) : ZMod 2 :=
  tableBit g (g.wire (e.symm none) + v) - tableBit g v

theorem eval_change (e : Direct.Layout n m t a) (g : Row (2*Q) μ n) (x : Cube m) (p : Cube t)
    (q : Cube a) (y : Cube m) :
    hom2 Q (g.eval (sub (Direct.frame e true x p q) y)) -
      hom2 Q (g.eval (sub (Direct.frame e false x p q) y)) =
    change e g (dot (rowX e g) x + dot (rowP e g) p + offset e g q y) := by
  have E (b : Bool) : dot g.wire (sub (Direct.frame e b x p q) y) =
      (if b then g.wire (e.symm none) else 0) +
      (dot (rowX e g) x + dot (rowP e g) p + offset e g q y) := by
    unfold offset dot
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, sub, Direct.frame,
      Equiv.apply_symm_apply, Src.val, rowX, rowP, flipInput]
    ring
  simp [Row.eval, E, change, tableBit]

/-- The rows whose binary table changes under a shift by their coefficient at j. Such a row has a
nonzero coefficient at j, and as a weighted gate it has odd weight. -/
def incident (C : Fin s → Row (2*Q) μ n) (j : Fin n) :=
  univ.filter fun l => ∃ v, tableBit (C l) ((C l).wire j + v) ≠ tableBit (C l) v

def feature (e : Direct.Layout n m t a) (g : Row (2*Q) μ n) (p : Cube t) (v : ZMod μ)
    (x : Cube m) : ZMod 2 :=
  change e g (dot (rowX e g) x + dot (rowP e g) p + v) -
  change e g (dot (rowX e g) (origin m) + dot (rowP e g) p + v)

/-- Every feature is a table of one form modulo μ = 2^α·m₂: it has m₂ frequencies and degree
2^α − 1 over a field of characteristic two with a faithful character of ℤ/m₂. -/
theorem feature_expansion {K : Type} [Field K] [CharP K 2] {α' m₂ : ℕ} [NeZero m₂]
    (hμ : 2^α' * m₂ = μ) (hco : Nat.Coprime (2^α') m₂) (ω : Wave (ZMod m₂) K)
    (ι : ZMod 2 →+* K) (e : Direct.Layout n m t a) (g : Row (2*Q) μ n) (p : Cube t)
    (v : ZMod μ) :
    Expansion m₂ (2^α' - 1) (fun x : Cube m => ι (feature e g p v x)) :=
  row_expansion hμ hco ω (rowX e g) (fun d => ι (change e g (d + dot (rowP e g) p + v) -
    change e g (dot (rowX e g) (origin m) + dot (rowP e g) p + v)))

def delta (e : Direct.Layout n m t a) (C : Fin s → Row (2*Q) μ n)
    (x : Cube m) (p : Cube t) (q : Cube a) (y : Cube m) : ZMod 2 :=
  sum2 C (sub (Direct.frame e true x p q) y) - sum2 C (sub (Direct.frame e false x p q) y)

theorem delta_eq (e : Direct.Layout n m t a) (C : Fin s → Row (2*Q) μ n)
    (x : Cube m) (p : Cube t) (q : Cube a) (y : Cube m) :
    delta e C x p q y - delta e C (origin m) p q y =
      ∑ l ∈ incident C (e.symm none), feature e (C l) p (offset e (C l) q y) x := by
  simp only [delta, sum2, total, map_sum, ← sum_sub_distrib, eval_change]
  symm
  apply sum_subset (filter_subset _ _)
  intro l _ hl
  have hz (v : ZMod μ) : change e (C l) v = 0 :=
    sub_eq_zero.mpr (not_not.mp fun hne => hl (mem_filter.mpr ⟨mem_univ _, v, hne⟩))
  simp [feature, hz]

theorem delta_agree (e : Direct.Layout n m t a) {C : Fin s → Row (2*Q) μ n}
    {α : ZMod Q → ZMod 2} (hp : ∀ x, n ≤ 2 * ones x ↔ sum2 C x = α (sumQ C x))
    (x : Cube m) (p : Cube t) (q : Cube a) (y : Cube m) (hy : y ≠ origin m)
    (hq : n ≤ 2 * (1 + (ones x + (ones p + ones q))))
    (he : ∀ c, sumQ C (sub (Direct.frame e c x p q) (flipInput y)) =
      sumQ C (sub (Direct.frame e c x p q) fun _ => true)) :
    delta e C x p q (flipInput y) = delta e C x p q (fun _ => true) ↔
      n ≤ 2 * (ones x + (ones p + ones q)) := by
  have H (c : Bool) :
      sum2 C (sub (Direct.frame e c x p q) (flipInput y)) =
        sum2 C (sub (Direct.frame e c x p q) fun _ => true) ↔
        n ≤ 2 * ((if c then 1 else 0) + (ones x + (ones p + ones q))) := by
    have hy' : n ≤ 2 * ones (sub (Direct.frame e c x p q) (flipInput y)) := by
      rw [Direct.frame_ones, show flipInput (flipInput y) = y by funext i; simp [flipInput]]
      have := Direct.ones_pos hy
      omega
    have ht := hp (sub (Direct.frame e c x p q) fun _ => true)
    rw [Direct.frame_ones,
      show ones (flipInput (fun _ : Fin m => true)) = 0 by simp [ones,flipInput],
      add_zero] at ht
    have h1 := (hp _).mp hy'
    rw [he c] at h1
    rw [ht, h1]
    exact eq_comm
  unfold delta
  rw [(H true).mpr hq, sub_right_inj, H false]
  simp

/-- The two comparison strings at the least changed index straddle the threshold at the corner.
All higher indices are already accepted. -/
theorem unique_family {ι : Type} [Fintype ι] (z₀ : ι) (q : Fin t → ι → Cube a)
    (e : Direct.Layout n m t a) {C : Fin s → Row (2*Q) μ n} {α : ZMod Q → ZMod 2}
    (hp : ∀ x, n ≤ 2 * ones x ↔ sum2 C x = α (sumQ C x))
    (p : Fin t → Cube t) (hw : ∀ i, ones (p i) = i.val)
    (ht : 2*t ≤ n) (hq : ∀ i, ones (q i z₀) = (n-1)/2 - i.val)
    (hmore : ∀ i z, z ≠ z₀ → ones (q i z₀) < ones (q i z))
    (hblind : Blind (sumQ C) m (4*t*Fintype.card ι))
    (x : Fin t → Cube m)
    (hx : ∀ k y, ∑ i, ∑ z, (delta e C (x i) (p i) (q k z) y -
      delta e C (origin m) (p i) (q k z) y) = 0) :
    x = fun _ => origin m := by
  refine not_not.mp fun hn => ?_
  let S := univ.filter (fun i => x i ≠ origin m)
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let k := S.min' hS
  have hk : x k ≠ origin m := (mem_filter.mp (min'_mem S hS)).2
  have hbase := hq k
  have hmin (z : ι) : ones (q k z₀) ≤ ones (q k z) := by
    by_cases h : z = z₀
    · exact h ▸ le_rfl
    · exact (hmore k z h).le
  let σ (j : Fin t × Bool × Bool × ι) :=
    Direct.frame e j.2.2.1 (if j.2.1 then x j.1 else origin m) (p j.1) (q k j.2.2.2)
  have hcard : Fintype.card (Fin t × Bool × Bool × ι) = 4*t*Fintype.card ι := by
    simp; ring
  obtain ⟨y', ⟨u, hu⟩, hag⟩ := hblind _ hcard.le σ
  let y := flipInput y'
  have hyy : flipInput y = y' := by funext i; simp [y, flipInput]
  have hy : y ≠ origin m := by
    intro h0
    have := congrFun h0 u
    simp [y, flipInput, origin, hu] at this
  have agree (i : Fin t) (d : Bool) (z : ι) (hi : k ≤ i) :
      delta e C (if d then x i else origin m) (p i) (q k z) (flipInput y) =
        delta e C (if d then x i else origin m) (p i) (q k z) (fun _ => true) ↔
      n ≤ 2 * (ones (if d then x i else origin m) + (ones (p i) + ones (q k z))) := by
    apply delta_agree e hp _ _ _ _ hy
    · rw [hw]; have := hmin z; omega
    · intro c
      rw [hyy]
      exact hag (i,d,c,z)
  let D (i : Fin t) (z : ι) (y : Cube m) :=
    delta e C (x i) (p i) (q k z) y - delta e C (origin m) (p i) (q k z) y
  have zero (y : Cube m) : ∑ i, ∑ z, D i z y = 0 := hx k y
  have eq : ∑ i, ∑ z, (D i z (flipInput y) - D i z (fun _ => true)) = 0 := by
    simp_rw [sum_sub_distrib, zero, sub_self]
  have h₀ : ones (origin m) = 0 := by simp [ones,origin]
  have vanish (i : Fin t) (z : ι) (hi : k ≤ i) (h : i ≠ k ∨ z ≠ z₀) :
      D i z (flipInput y) - D i z (fun _ => true) = 0 := by
    have H' (d : Bool) := (agree i d z hi).mpr (by
      rw [hw]; have := hmin z
      rcases h with h | h
      · omega
      · have := hmore k z h; omega)
    have h1 := H' true
    have h0 := H' false
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h0
    unfold D
    rw [h1,h0,sub_self]
  rw [sum_eq_single k] at eq
  · rw [sum_eq_single z₀ (fun z _ hz => vanish k z le_rfl (Or.inr hz)) (by simp)] at eq
    have hk' := (agree k true z₀ le_rfl).mpr (by
      simp only [if_true, hw]; have := Direct.ones_pos hk; omega)
    have hne := mt (agree k false z₀ le_rfl).mp (by
      simp only [Bool.false_eq_true, if_false, h₀, hw]; omega)
    simp only [if_true] at hk'
    unfold D at eq
    rw [sub_eq_zero, hk', sub_right_inj] at eq
    exact hne eq
  · intro i _ hi
    by_cases he : x i = origin m
    · simp [D, he]
    have hki : k < i :=
      lt_of_le_of_ne (min'_le S i (mem_filter.mpr ⟨mem_univ _,he⟩)) (Ne.symm hi)
    exact sum_eq_zero fun z _ => vanish i z hki.le (Or.inl hi)
  · simp

/-- Test only the rows that survive a sum over extra control settings. -/
theorem survivor_price {K : Type} [Field K] [Fintype Kˣ] [CharP K 2] {α' m₂ : ℕ} [NeZero m₂]
    [NeZero μ] (hμ : 2^α' * m₂ = μ) (hco : Nat.Coprime (2^α') m₂) (ω : Wave (ZMod m₂) K)
    {ι : Type} [Fintype ι] (z₀ : ι) (q : Fin t → ι → Cube a)
    (e : Direct.Layout n m t a) {C : Fin s → Row (2*Q) μ n} {α : ZMod Q → ZMod 2}
    (hp : ∀ x, n ≤ 2 * ones x ↔ sum2 C x = α (sumQ C x))
    (ht : 0 < t) (hn : 2*t ≤ n)
    (hq : ∀ i, ones (q i z₀) = (n-1)/2 - i.val)
    (hmore : ∀ i z, z ≠ z₀ → ones (q i z₀) < ones (q i z))
    (hblind : Blind (sumQ C) m (4*t*Fintype.card ι))
    (S : Finset (Fin s))
    (dead : ∀ l ∈ incident C (e.symm none), l ∉ S → ∀ k p y x,
      ∑ z, feature e (C l) p (offset e (C l) (q k z) y) x = 0)
    (hr : t * ((S.card * μ + 1)^r * ((1+m₂)^r * volume K m (r*(2^α'-1)))) <
      Fintype.card Kˣ ^ m) :
    t * (r+1) ≤ S.card * μ := by
  choose p hw using fun i : Fin t => Direct.weight_exists i.isLt.le
  let F (i : Fin t) (j : S × ZMod μ) := feature e (C j.1.val) (p i) j.2
  have eq : Fintype.card (S × ZMod μ) = S.card * μ := by simp [ZMod.card]
  rw [← eq] at hr ⊢
  refine product_price (K := K) (ZMod.castHom (dvd_refl 2) K) ht F ?_ (by simp [F, feature])
    (fun i j => feature_expansion hμ hco ω _ e _ _ _) hr
  intro x hx
  apply unique_family z₀ q e hp p hw hn hq hmore hblind
  intro k y
  simp_rw [delta_eq]
  rw [sum_comm]
  simp_rw [show ∀ z, (∑ i, ∑ l ∈ incident C (e.symm none),
    feature e (C l) (p i) (offset e (C l) (q k z) y) (x i)) =
    ∑ l ∈ incident C (e.symm none), ∑ i,
    feature e (C l) (p i) (offset e (C l) (q k z) y) (x i) from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_eq_zero; intro l hl
  by_cases h : l ∈ S
  · exact sum_eq_zero fun z _ => hx (⟨l,h⟩,offset e (C l) (q k z) y)
  · rw [sum_comm]
    exact sum_eq_zero fun i _ => dead l hl h k (p i) y (x i)

/-- **Finite tradeoff.** Under the normal form, every input has many incident rows. The chain
length t is bounded by blindness of the channel modulo Q, and the degree r by the count of test
vectors over the field of characteristic two. -/
theorem incident_bound {K : Type} [Field K] [Fintype Kˣ] [CharP K 2] {α' m₂ : ℕ} [NeZero m₂]
    [NeZero μ] (hμ : 2^α' * m₂ = μ) (hco : Nat.Coprime (2^α') m₂) (ω : Wave (ZMod m₂) K)
    {C : Fin s → Row (2*Q) μ n} {α : ZMod Q → ZMod 2}
    (hp : ∀ x, n ≤ 2 * ones x ↔ sum2 C x = α (sumQ C x))
    (j : Fin n) (ht : 0 < t) (hn : 4*m + 2*t + 2 ≤ n)
    (hblind : Blind (sumQ C) m (4*t))
    (hr : t * (((incident C j).card * μ + 1)^r * ((1+m₂)^r * volume K m (r*(2^α'-1)))) <
      Fintype.card Kˣ ^ m) :
    t * (r+1) ≤ (incident C j).card * μ := by
  let a := n - (2*m + t + 1)
  have hc : Fintype.card (Fin n) =
      Fintype.card (Option (Fin m ⊕ Fin t ⊕ Fin a ⊕ Fin m)) := by
    simp [a]; omega
  let e₀ := Fintype.equivOfCardEq hc
  let e : Direct.Layout n m t a := (Equiv.swap j (e₀.symm none)).trans e₀
  have ej : e.symm none = j := by simp [e]
  choose q hq using fun i : Fin t => Direct.weight_exists (d := a) (k := (n-1)/2 - i.val)
    (by unfold a; omega)
  rw [← ej] at hr ⊢
  exact survivor_price hμ hco ω () (fun i _ => q i) e hp ht (by omega) hq
    (by simp) (by simpa using hblind) _ (fun _ hl h => (h hl).elim) hr
end CC2.Problems.Majority.Moduli
end
