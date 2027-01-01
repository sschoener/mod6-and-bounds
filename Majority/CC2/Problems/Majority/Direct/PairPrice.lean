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
import CC2.Majority
import CC2.Model
import CC2.Problems.Majority.Direct.Controls
import CC2.Problems.Majority.Direct.NearQuadratic
import CC2.Problems.Majority.Direct.Unique
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Direct
open CC2.Majority
variable {n m t a s d : ℕ}

/-- The two inputs have a nonzero mixed difference in the gate's binary
table at some residue. The residue need not be attainable. -/
def interacts (g : MOD6 n) (j k : Fin n) : Prop :=
  ∃ v, tableBit g (g.wire j + (v + g.wire k)) - tableBit g (v + g.wire k) ≠
    tableBit g (g.wire j + v) - tableBit g v

def pairsAt (C : Fin s → MOD6 n) (j k : Fin n) :=
  (incident C j).filter fun l => interacts (C l) j k

def crossAt (C : Fin s → MOD6 n) (j : Fin n) :=
  (incident C j).filter fun l => to3 ((C l).wire j) ≠ 0

theorem pair_subset (C : Fin s → MOD6 n) (j k : Fin n) :
    pairsAt C j k ⊆ incident C j ∩ incident C k ∩ (crossAt C j ∪ crossAt C k) := by
  intro l hl
  obtain ⟨hj,v,hv⟩ := mem_filter.mp hl
  have hk : (C l).wire k ≠ 0 := by intro h; simp [h] at hv
  have hi : l ∈ incident C k :=
    mem_filter.mpr ⟨mem_univ _, hk, (mem_filter.mp hj).2.2⟩
  refine mem_inter.mpr ⟨mem_inter.mpr ⟨hj,hi⟩, mem_union.mpr ?_⟩
  by_cases h : to3 ((C l).wire j) = 0
  · right
    refine mem_filter.mpr ⟨hi, fun h' => hv ?_⟩
    have H : ∀ w : ZMod 6, w ≠ 0 → to3 w = 0 → w = 3 := by decide
    rw [H _ (mem_filter.mp hj).2.1 h, H _ hk h',
      show (3 : ZMod 6) + (v + 3) = v by clear hv; revert v; decide, add_comm v]
    exact (show ∀ x y : Bit, x - y = y - x by decide) _ _
  · exact Or.inl (mem_filter.mpr ⟨hj,h⟩)

def auxPos (e : Layout n m t a) (u : Fin a) :=
  e.symm (some (.inr (.inr (.inl u))))

theorem feature_same (e : Layout n m t a) (u : Fin a) (g : MOD6 n)
    (h : ¬ interacts g (e.symm none) (auxPos e u))
    (q : Cube a) (hu : q u = false) (p : Cube t) (y x : Cube m) :
    feature e g p (offset e g (raise {u} q) y) x = feature e g p (offset e g q y) x := by
  have E : offset e g (raise {u} q) y = offset e g q y + g.wire (auxPos e u) := by
    unfold offset auxPos
    rw [dot_raise _ _ _ (by simpa),sum_singleton]
    ring
  have H (v : ZMod 6) : change e g (v + g.wire (auxPos e u)) = change e g v :=
    by_contra fun hn => h ⟨v,hn⟩
  rw [E,feature,feature,← add_assoc, H, ← add_assoc _ _ (g.wire (auxPos e u)), H]

/-- Every distinct pair needs many genuinely interacting gates. -/
theorem pair_price {C : Fin s → MOD6 n} (hc : ComputesMAJ C) (hs : s ≤ (n+2)^d)
    (j k : Fin n) (hjk : j ≠ k) :
    quota (2*d+4) n ^ 2 ≤ (pairsAt C j k).card * 3 := by
  let t := quota (2*d+4) n
  by_cases ht : t = 0
  · change t^2 ≤ _
    simp [ht]
  have budget : 2*t * (64 * (d+4) * (Nat.log 2 n + 2)) ≤ n := by
    rw [show 2*t * (64 * (d+4) * (Nat.log 2 n + 2)) =
      t * (64 * (2*d+4+4) * (Nat.log 2 n + 2)) by ring]
    exact Nat.div_mul_le_self _ _
  let m := n/5
  obtain ⟨small,hn,h₃,h₂⟩ := budgets hs (by omega : 0 < 2*t) budget (m := m) rfl
  obtain ⟨b,A,hb⟩ := hc
  obtain ⟨_,hp⟩ := canonical_channels (C := C) (bias := b) (A := A) hb small (by omega)
  let a := n - (2*m + t + 1)
  let u : Fin a := ⟨0, by unfold a; omega⟩
  have H : Fintype.card (Fin n) =
      Fintype.card (Option (Fin m ⊕ Fin t ⊕ Fin a ⊕ Fin m)) := by simp [a]; omega
  let e₀ := Fintype.equivOfCardEq H
  let e₁ : Layout n m t a := (Equiv.swap j (e₀.symm none)).trans e₀
  have hj : e₁.symm none = j := by simp [e₁]
  let e : Layout n m t a := (Equiv.swap k (auxPos e₁ u)).trans e₁
  have ej : e.symm none = j := by
    have hne : j ≠ auxPos e₁ u := by rw [← hj]; simp [auxPos]
    simp [e,hj,Equiv.swap_apply_of_ne_of_ne hjk hne]
  have ek : auxPos e u = k := by simp [auxPos,e]
  have hq (i : Fin t) : ∃ q : Cube a, ones q = (n-1)/2 - i.val ∧ q u = false := by
    obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (s := univ.erase u)
      (n := (n-1)/2 - i.val) (by
        rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
        unfold a; omega)
    exact ⟨ind S, (ones_ind _).trans hcard, by simp [ind,show u ∉ S from
      fun hm => (mem_erase.mp (hS hm)).1 rfl]⟩
  choose q hwt hu using hq
  let Q (i : Fin t) (z : Bool) := if z then raise {u} (q i) else q i
  have hl : (pairsAt C j k).card ≤ s := (card_le_univ _).trans (by simp)
  have he := survivor_price false Q e hp (by omega) (by omega) hwt
    (by
      intro i z hz
      have ez : z = true := by simpa using hz
      simp only [ez,Q,if_true,Bool.false_eq_true,if_false]
      rw [ones_raise _ _ (by simpa using hu i),card_singleton]; omega)
    (by rw [Fintype.card_bool,show 4*t*2 = 4*(2*t) by ring]; exact h₃)
    (pairsAt C j k) (by
      intro l hl hn i p y x
      rw [ej] at hl
      have h : ¬ interacts (C l) (e.symm none) (auxPos e u) := by
        rw [ej,ek]; exact fun h => hn (mem_filter.mpr ⟨hl,h⟩)
      simp only [Fintype.sum_bool,Q,if_true,Bool.false_eq_true,if_false,
        feature_same e u _ h _ (hu i)]
      exact CharTwo.add_self_eq_zero _)
    (r := 2*t) (lt_of_le_of_lt (by gcongr) h₂)
  change t^2 ≤ _
  rw [sq]
  nlinarith

/-- If one input has few crossing wires, every other input has many. -/
theorem crossing_pair {C : Fin s → MOD6 n} (hc : ComputesMAJ C) (hs : s ≤ (n+2)^d)
    (j k : Fin n) (hjk : j ≠ k) :
    quota (2*d+4) n ^ 2 ≤ ((crossAt C j).card + (crossAt C k).card) * 3 := by
  have H : pairsAt C j k ⊆ crossAt C j ∪ crossAt C k :=
    fun _ h => (mem_inter.mp (pair_subset C j k h)).2
  exact (pair_price hc hs j k hjk).trans
    (Nat.mul_le_mul_right _ ((card_le_card H).trans (card_union_le _ _)))

/-- Near-cubic count even when only odd-weight gates and coefficients
nonzero modulo three count. -/
theorem crossing_total {C : Fin s → MOD6 n} (hc : ComputesMAJ C) (hs : s ≤ (n+2)^d) :
    (n-1) * quota (2*d+4) n ^ 2 ≤ (∑ j, (crossAt C j).card) * 6 := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨j,_,hj⟩ := exists_min_image (univ : Finset (Fin n)) (fun k => (crossAt C k).card)
    ⟨⟨0,Nat.pos_of_ne_zero hn⟩,mem_univ _⟩
  have H := sum_le_sum (s := univ.erase j) (fun k hk =>
    show quota (2*d+4) n ^ 2 ≤ (crossAt C k).card * 6 from by
      have := crossing_pair hc hs k j (mem_erase.mp hk).1
      have := hj k (mem_univ _)
      omega)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    smul_eq_mul,← sum_mul] at H
  exact H.trans (Nat.mul_le_mul_right _ (sum_le_sum_of_subset (subset_univ _)))
end CC2.Problems.Majority.Direct
end
