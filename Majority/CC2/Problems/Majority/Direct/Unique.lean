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
import CC2.HalfTernary
import CC2.Majority
import CC2.Model
import CC2.Problems.Majority.Direct.Controls
import CC2.Problems.Majority.Direct.Product
import CC2.Problems.Majority.Direct.Tuple
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Direct
open CC2.Majority
variable {n m t a s r : ℕ}

theorem weight_exists {d k : ℕ} (h : k ≤ d) : ∃ x : Cube d, ones x = k := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (n := k) (s := (univ : Finset (Fin d))) (by simpa using h)
  exact ⟨ind S, (ones_ind _).trans hS⟩

theorem ones_pos {x : Cube m} (h : x ≠ origin m) : 0 < ones x := by
  rw [ones_eq_card, card_pos]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, by simpa [origin] using hi⟩⟩

theorem delta_agree (e : Layout n m t a) {C : Fin s → MOD6 n} {b : ZMod 6}
    (hp : IsPair C C b b) (x : Cube m) (p : Cube t) (q : Cube a)
    (y : Cube m) (hy : y ≠ origin m)
    (hq : n ≤ 2 * (1 + (ones x + (ones p + ones q))))
    (he : ∀ c, to3 (top C b (sub (frame e c x p q) (flipInput y))) =
      to3 (top C b (sub (frame e c x p q) fun _ => true))) :
    delta e C b x p q (flipInput y) = delta e C b x p q (fun _ => true) ↔
      n ≤ 2 * (ones x + (ones p + ones q)) := by
  have H (c : Bool) :
      to2 (top C b (sub (frame e c x p q) (flipInput y))) =
        to2 (top C b (sub (frame e c x p q) fun _ => true)) ↔
        n ≤ 2 * ((if c then 1 else 0) + (ones x + (ones p + ones q))) := by
    have hy' : n ≤ 2 * ones (sub (frame e c x p q) (flipInput y)) := by
      rw [frame_ones, show flipInput (flipInput y) = y by funext i; simp [flipInput]]
      have := ones_pos hy
      omega
    have ht := hp (sub (frame e c x p q) fun _ => true)
    rw [frame_ones, show ones (flipInput (fun _ : Fin m => true)) = 0 by simp [ones,flipInput],
      add_zero] at ht
    rw [hp, he] at hy'
    rw [ht, ← hy']
    exact ⟨fun h => by rw [h], fun h => bit_eq_of_iff _ _ h.symm⟩
  unfold delta
  rw [(H true).mpr hq, sub_right_inj, H false]
  simp

/-- The two comparison strings at the least changed index straddle the
threshold at the corner. All higher indices are already accepted. -/
theorem unique_family {ι : Type} [Fintype ι] (z₀ : ι) (q : Fin t → ι → Cube a) (e : Layout n m t a) {C : Fin s → MOD6 n} {b : ZMod 6}
    (hp : IsPair C C b b) (p : Fin t → Cube t) (hw : ∀ i, ones (p i) = i.val)
    (ht : 2*t ≤ n) (hq : ∀ i, ones (q i z₀) = (n-1)/2 - i.val)
    (hmore : ∀ i z, z ≠ z₀ → ones (q i z₀) < ones (q i z))
    (hs : ((2*s+2)^2)^(4*t*Fintype.card ι) * (2*m+1)^(4*(4*t*Fintype.card ι)+1) < 2^m)
    (x : Fin t → Cube m) (hx : ∀ k y, ∑ i, ∑ z, (delta e C b (x i) (p i) (q k z) y - delta e C b (origin m) (p i) (q k z) y) = 0) :
    x = fun _ => origin m := by
  by_contra hn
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
    frame e j.2.2.1 (if j.2.1 then x j.1 else origin m) (p j.1) (q k j.2.2.2)
  have H := tuple3_exp (fun j => translate ∘ fun l => subst (C l) (σ j))
    (fun j v => v + to3 (top C b (sub (σ j) fun _ => true))) (by
      intro y h
      by_contra hy
      have agree (i : Fin t) (d : Bool) (z : ι) (hi : k ≤ i) :
          delta e C b (if d then x i else origin m) (p i) (q k z) (flipInput y) =
            delta e C b (if d then x i else origin m) (p i) (q k z) (fun _ => true) ↔
          n ≤ 2 * (ones (if d then x i else origin m) + (ones (p i) + ones (q k z))) := by
        apply delta_agree e hp _ _ _ _ hy
        · rw [hw]; have := hmin z; omega
        · intro c
          have h' := h (i,d,c,z)
          simp only [score_subst C b, map_sub, sub_add_cancel, zero_add] at h'
          exact h'
      let D (i : Fin t) (z : ι) (y : Cube m) :=
        delta e C b (x i) (p i) (q k z) y - delta e C b (origin m) (p i) (q k z) y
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
        have hk' := (agree k true z₀ le_rfl).mpr (by simp only [if_true, hw]; have := ones_pos hk; omega)
        have hne := mt (agree k false z₀ le_rfl).mp (by simp only [Bool.false_eq_true, if_false, h₀, hw]; omega)
        simp only [if_true] at hk'
        unfold D at eq
        rw [sub_eq_zero, hk', sub_right_inj] at eq
        exact hne eq
      · intro i _ hi
        by_cases he : x i = origin m
        · simp [D, he]
        have hki : k < i := lt_of_le_of_ne (min'_le S i (mem_filter.mpr ⟨mem_univ _,he⟩)) (Ne.symm hi)
        exact sum_eq_zero fun z _ => vanish i z hki.le (Or.inl hi)
      · simp)
  have hc : Fintype.card (Fin t × Bool × Bool × ι) = 4*t*Fintype.card ι := by
    simp; ring
  rw [hc] at H
  exact not_le.mpr hs H

/-- Test only the gates that survive a sum over extra control settings. -/
theorem survivor_price {ι : Type} [Fintype ι] (z₀ : ι) (q : Fin t → ι → Cube a)
    (e : Layout n m t a) {C : Fin s → MOD6 n} {b : ZMod 6} (hp : IsPair C C b b)
    (ht : 0 < t) (hn : 2*t ≤ n)
    (hq : ∀ i, ones (q i z₀) = (n-1)/2 - i.val)
    (hmore : ∀ i z, z ≠ z₀ → ones (q i z₀) < ones (q i z))
    (hs : ((2*s+2)^2)^(4*t*Fintype.card ι) * (2*m+1)^(4*(4*t*Fintype.card ι)+1) < 2^m)
    (S : Finset (Fin s))
    (dead : ∀ l ∈ incident C (e.symm none), l ∉ S → ∀ k p y x,
      ∑ z, feature e (C l) p (offset e (C l) (q k z) y) x = 0)
    (hr : (S.card * 6 * 3 + 1)^r * ((2*m+1)^(r+1) * 2^m) < 3^m) :
    t * (r+1) ≤ S.card * 6 := by
  choose p hw using fun i : Fin t => weight_exists i.isLt.le
  let F (i : Fin t) (j : S × ZMod 6) := feature e (C j.1.val) (p i) j.2
  have eq : Fintype.card (S × ZMod 6) = S.card * 6 := by simp [ZMod.card]
  rw [← eq] at hr ⊢
  rw [← show Fintype.card Trit = 3 from ZMod.card 3, ← Fintype.card_prod] at hr
  refine product_price ht F ?_ (by simp [F, feature])
    (fun l => l.2 • (to3 ∘ rowX e (C l.1.1.val))) ?_ hr
  · intro x hx
    apply unique_family z₀ q e hp p hw hn hq hmore hs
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
  · intro i l c
    obtain ⟨P,hP,hE⟩ := feature_expansion e (C l.1.val) (p i) l.2 c
    refine ⟨fun z => if z.1 = l then P z.2 else 0, fun z => ?_, fun x => ?_⟩
    · by_cases hz : z.1 = l
      · simpa only [if_pos hz] using hP z.2
      · simp [hz]
    · rw [Fintype.sum_prod_type, sum_eq_single l]
      · simpa only [if_true, F] using hE x
      · intro l' _ hn
        simp [hn]
      · simp

/-- Finite tradeoff. Each chosen input has many incident gates with odd top
weight. The two budgets can be chosen independently. -/
theorem incident_bound {C : Fin s → MOD6 n} {b : ZMod 6}
    (hp : IsPair C C b b) (j : Fin n) (ht : 0 < t) (hn : 4*m + 2*t + 2 ≤ n)
    (hs : ((2*s+2)^2)^(4*t) * (2*m+1)^(4*(4*t)+1) < 2^m)
    (hr : ((incident C j).card * 6 * 3 + 1)^r * ((2*m+1)^(r+1) * 2^m) < 3^m) :
    t * (r+1) ≤ (incident C j).card * 6 := by
  let a := n - (2*m + t + 1)
  have hc : Fintype.card (Fin n) =
      Fintype.card (Option (Fin m ⊕ Fin t ⊕ Fin a ⊕ Fin m)) := by
    simp [a]; omega
  let e₀ := Fintype.equivOfCardEq hc
  let e : Layout n m t a := (Equiv.swap j (e₀.symm none)).trans e₀
  have ej : e.symm none = j := by simp [e]
  choose q hq using fun i : Fin t => weight_exists (d := a) (k := (n-1)/2 - i.val)
    (by unfold a; omega)
  rw [← ej] at hr ⊢
  exact survivor_price () (fun i _ => q i) e hp ht (by omega) hq
    (by simp) (by simpa using hs) _ (fun _ hl h => (h hl).elim) hr
end CC2.Problems.Majority.Direct
end
