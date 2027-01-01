import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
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
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliSign
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {M μ n : ℕ}
namespace Over2

/-- A family of gates indexed by a finite set I is a circuit with |I| gates. -/
theorem computes_of_finset {ι : Type} (I : Finset ι) (G : ι → MGate M μ n) (bias : ZMod M)
    (accept : Set (ZMod M))
    (h : ∀ x, (∑ t ∈ I, (G t).eval x) + bias ∈ accept ↔ ∀ i, x i = true)
    {s : ℕ} (hs : I.card = s) :
    ∃ C : Fin s → MGate M μ n, MGate.ComputesAND C := by
  subst hs
  refine ⟨fun i => G (I.equivFin.symm i).1, bias, accept, fun x => ?_⟩
  rw [← h x]
  have e : ∑ i : Fin I.card, (G (I.equivFin.symm i).1).eval x = ∑ t ∈ I, (G t).eval x := by
    rw [← Finset.sum_coe_sort I (fun t => (G t).eval x)]
    exact Equiv.sum_comp I.equivFin.symm (fun t : I => (G t.1).eval x)
  rw [e]

/-- The MOD2 gate of weight w that accepts when an odd number of the inputs in T are false. -/
def parityGate (T : Finset (Fin n)) (w : ZMod 6) : MGate 6 2 n where
  wire := fun j => if j ∈ T then 1 else 0
  bias := (T.card : ZMod 2)
  accept := {1}
  weight := w

/-- The sign of the input j: 1 when it is true and −1 when it is false. -/
def sgn (x : Cube n) (j : Fin n) : ZMod 6 := if x j then 1 else -1

theorem sgn_true {x : Cube n} {j : Fin n} (h : x j = true) : sgn x j = 1 := if_pos h

theorem sgn_false {x : Cube n} {j : Fin n} (h : ¬ x j = true) : sgn x j = -1 := if_neg h

/-- The form of the gate on T counts the false inputs in T modulo 2. -/
theorem parity_form (T : Finset (Fin n)) (w : ZMod 6) (x : Cube n) :
    dot (parityGate T w).wire x + (parityGate T w).bias
      = ∑ j ∈ T, if x j then (0 : ZMod 2) else 1 := by
  have h1 : dot (parityGate T w).wire x = ∑ j ∈ T, if x j then (1 : ZMod 2) else 0 := by
    unfold dot parityGate
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => by simp [hj])]
    exact Finset.sum_congr rfl (fun j hj => by simp [hj])
  have h2 : (parityGate T w).bias = ∑ _j ∈ T, (1 : ZMod 2) := by
    show ((T.card : ℕ) : ZMod 2) = _
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : x j = true
  · rw [if_pos h, if_pos h]; decide
  · rw [if_neg h, if_neg h, zero_add]

/-- The parity of the false inputs in T and the product of the signs over T. -/
theorem parity_sign (T : Finset (Fin n)) (x : Cube n) :
    ((∑ j ∈ T, if x j then (0 : ZMod 2) else 1) = 1 ∧ ∏ j ∈ T, sgn x j = -1) ∨
    ((∑ j ∈ T, if x j then (0 : ZMod 2) else 1) = 0 ∧ ∏ j ∈ T, sgn x j = 1) := by
  refine Finset.induction_on T ?_ ?_
  · right; simp
  · intro a S ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    by_cases h : x a = true
    · rw [if_pos h, zero_add, sgn_true h, one_mul]; exact ih
    · rw [if_neg h, sgn_false h]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; rw [h1, h2]; exact ⟨by decide, by decide⟩
      · left; rw [h1, h2]; exact ⟨by decide, by decide⟩

/-- A parity gate of even weight 2v contributes v·(1 − the product of the signs over T). -/
theorem parityGate_eval (T : Finset (Fin n)) (v : ZMod 6) (x : Cube n) :
    (parityGate T (2*v)).eval x = v * (1 - ∏ j ∈ T, sgn x j) := by
  unfold MGate.eval
  rw [parity_form]
  have hacc : (parityGate T (2*v)).accept = {1} := rfl
  have hw : (parityGate T (2*v)).weight = 2*v := rfl
  rw [hacc, hw]
  rcases parity_sign T x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, if_pos (Set.mem_singleton _)]; ring
  · rw [h1, h2, if_neg (fun h => absurd (Set.mem_singleton_iff.mp h) (by decide))]; ring

/-- The gates on the nonempty subsets of A, with weight 2v, sum to
v·(2^|A| − ∏_{j ∈ A} (1 + sgn)). -/
theorem part_sum (A : Finset (Fin n)) (v : ZMod 6) (x : Cube n) :
    ∑ T ∈ A.powerset.erase ∅, (parityGate T (2*v)).eval x
      = v * (2^A.card - ∏ j ∈ A, (1 + sgn x j)) := by
  have h0 : (parityGate (∅ : Finset (Fin n)) (2*v)).eval x = 0 := by
    rw [parityGate_eval]; simp
  have hc : (∑ _T ∈ A.powerset, (1 : ZMod 6)) = 2^A.card := by
    rw [Finset.sum_const, Finset.card_powerset]; simp
  rw [Finset.sum_erase (f := fun T => (parityGate T (2*v)).eval x) A.powerset h0,
    Finset.prod_one_add, ← hc, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun T _ => parityGate_eval T v x)

theorem prod_all (A : Finset (Fin n)) (x : Cube n) (h : ∀ j ∈ A, x j = true) :
    ∏ j ∈ A, (1 + sgn x j) = 2^A.card := by
  rw [Finset.prod_congr rfl (fun j hj => by rw [sgn_true (h j hj)] :
    ∀ j ∈ A, 1 + sgn x j = (1 + 1 : ZMod 6)), Finset.prod_const]
  norm_num

theorem prod_some (A : Finset (Fin n)) (x : Cube n) (j : Fin n) (hj : j ∈ A)
    (h : ¬ x j = true) : ∏ j ∈ A, (1 + sgn x j) = 0 :=
  Finset.prod_eq_zero hj (by rw [sgn_false h]; ring)

/-- An odd power of 2 is 2 modulo 6. -/
theorem two_odd (m : ℕ) : (2 : ZMod 6)^(2*m+1) = 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by ring, pow_add, ih]; decide

/-- With weight 2·2^(|A|+1) the gates on A sum to 0 when every input of A is true, and to 2
otherwise. -/
theorem part_value (A : Finset (Fin n)) (x : Cube n) :
    ∑ T ∈ A.powerset.erase ∅, (parityGate T (2 * 2^(A.card+1))).eval x
      = if ∀ j ∈ A, x j = true then 0 else 2 := by
  rw [part_sum]
  split_ifs with h
  · rw [prod_all A x h, sub_self, mul_zero]
  · push_neg at h
    obtain ⟨j, hj, hx⟩ := h
    rw [prod_some A x j hj hx, sub_zero, ← pow_add,
      show A.card + 1 + A.card = 2*A.card+1 by ring, two_odd]

/-- The gate on one input adds its weight when that input is false. -/
theorem single_eval (j : Fin n) (w : ZMod 6) (x : Cube n) :
    (parityGate {j} w).eval x = if x j = true then 0 else w := by
  unfold MGate.eval
  rw [parity_form, Finset.sum_singleton]
  have hacc : (parityGate ({j} : Finset (Fin n)) w).accept = {1} := rfl
  have hw : (parityGate ({j} : Finset (Fin n)) w).weight = w := rfl
  rw [hacc, hw]
  by_cases h : x j = true
  · rw [if_pos h, if_pos h,
      if_neg (fun h' => absurd (Set.mem_singleton_iff.mp h') (by decide))]
  · rw [if_neg h, if_neg h, if_pos (Set.mem_singleton _)]

/-- The weight of a parity gate enters its value additively. -/
theorem eval_add (T : Finset (Fin n)) (w₁ w₂ : ZMod 6) (x : Cube n) :
    (parityGate T (w₁ + w₂)).eval x = (parityGate T w₁).eval x + (parityGate T w₂).eval x := by
  unfold MGate.eval
  by_cases h : dot (parityGate T w₁).wire x + (parityGate T w₁).bias ∈ (parityGate T w₁).accept
  · have h' : dot (parityGate T (w₁ + w₂)).wire x + (parityGate T (w₁ + w₂)).bias
        ∈ (parityGate T (w₁ + w₂)).accept := h
    have h'' : dot (parityGate T w₂).wire x + (parityGate T w₂).bias
        ∈ (parityGate T w₂).accept := h
    rw [if_pos h, if_pos h', if_pos h'']; rfl
  · have h' : ¬ dot (parityGate T (w₁ + w₂)).wire x + (parityGate T (w₁ + w₂)).bias
        ∈ (parityGate T (w₁ + w₂)).accept := h
    have h'' : ¬ dot (parityGate T w₂).wire x + (parityGate T w₂).bias
        ∈ (parityGate T w₂).accept := h
    rw [if_neg h, if_neg h', if_neg h'', add_zero]

/-- The gate on two inputs adds its weight when exactly one of them is false. -/
theorem pair_eval (a b : Fin n) (hab : a ≠ b) (w : ZMod 6) (x : Cube n) :
    (parityGate {a, b} w).eval x = if (x a = true ↔ x b = true) then 0 else w := by
  unfold MGate.eval
  rw [parity_form, Finset.sum_pair hab]
  have hacc : (parityGate ({a, b} : Finset (Fin n)) w).accept = {1} := rfl
  have hw : (parityGate ({a, b} : Finset (Fin n)) w).weight = w := rfl
  rw [hacc, hw]
  by_cases ha : x a = true <;> by_cases hb : x b = true
  · rw [if_pos ha, if_pos hb, if_pos (iff_of_true ha hb),
      if_neg (fun h' => absurd (Set.mem_singleton_iff.mp h') (by decide))]
  · have e1 : (0 : ZMod 2) + 1 ∈ ({1} : Set (ZMod 2)) := by
      rw [zero_add]; exact Set.mem_singleton _
    have e2 : ¬ (x a = true ↔ x b = true) := fun h => hb (h.mp ha)
    rw [if_pos ha, if_neg hb, if_pos e1, if_neg e2]
  · have e1 : (1 : ZMod 2) + 0 ∈ ({1} : Set (ZMod 2)) := by
      rw [add_zero]; exact Set.mem_singleton _
    have e2 : ¬ (x a = true ↔ x b = true) := fun h => ha (h.mpr hb)
    rw [if_neg ha, if_pos hb, if_pos e1, if_neg e2]
  · rw [if_neg ha, if_neg hb, if_pos (iff_of_false ha hb),
      if_neg (fun h' => absurd (Set.mem_singleton_iff.mp h') (by decide))]

/-- The values of the merged circuit: P and Q say that the two parts are true, p₁ and p₂ that
two inputs of the first part are true and p₀ that the remaining input is true. -/
theorem merged_sum (P Q p₁ p₂ p₀ : Prop) [Decidable P] [Decidable Q] [Decidable p₁]
    [Decidable p₂] [Decidable p₀] (v : ZMod 6) :
    ((if P then (0 : ZMod 6) else 2)
        + ((if (p₁ ↔ p₀) then 0 else 2*v) - (if p₁ then 0 else 2*v))
        + ((if (p₁ ↔ p₀) then 0 else 3) + (if p₂ then 0 else 3) + (if (p₁ ↔ p₂) then 0 else 3))
        + (if Q then 0 else 2) = 0) ↔ (p₀ ∧ P ∧ Q) := by
  by_cases h1 : p₁ <;> by_cases h2 : p₂ <;> by_cases h0 : p₀ <;> by_cases hP : P <;>
    by_cases hQ : Q <;> simp only [h1, h2, h0, hP, hQ, if_true, if_false, iff_true, iff_false,
      true_iff, false_iff, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
      true_and, false_and, iff_self] <;> revert v <;> decide

/-- The three sets that carry the odd weights are nonempty subsets of A. -/
theorem three_subset (A : Finset (Fin n)) (a₁ a₂ : Fin n) (h1 : a₁ ∈ A) (h2 : a₂ ∈ A) :
    ({{a₁}, {a₂}, {a₁, a₂}} : Finset (Finset (Fin n))) ⊆ A.powerset.erase ∅ := by
  intro T hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  rw [Finset.mem_erase, Finset.mem_powerset]
  rcases hT with rfl | rfl | rfl
  · exact ⟨Finset.singleton_ne_empty _, Finset.singleton_subset_iff.mpr h1⟩
  · exact ⟨Finset.singleton_ne_empty _, Finset.singleton_subset_iff.mpr h2⟩
  · exact ⟨Finset.insert_ne_empty _ _,
      Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2)⟩

/-- Splitting off three sets from the sum over the nonempty subsets of A. -/
theorem sum_three (A : Finset (Fin n)) (a₁ a₂ : Fin n) (h1 : a₁ ∈ A) (h2 : a₂ ∈ A)
    (hne : a₁ ≠ a₂) (f : Finset (Fin n) → ZMod 6) :
    ∑ T ∈ (A.powerset.erase ∅) \ {{a₁}, {a₂}, {a₁, a₂}}, f T
      = ∑ T ∈ A.powerset.erase ∅, f T - (f {a₁} + f {a₂} + f {a₁, a₂}) := by
  have hsub := three_subset A a₁ a₂ h1 h2
  have h3 : ∑ T ∈ ({{a₁}, {a₂}, {a₁, a₂}} : Finset (Finset (Fin n))), f T
      = f {a₁} + f {a₂} + f {a₁, a₂} := by
    have n1 : ({a₁} : Finset (Fin n)) ∉ ({{a₂}, {a₁, a₂}} : Finset (Finset (Fin n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hne (Finset.singleton_injective h), fun h => ?_⟩
      have : a₂ ∈ ({a₁} : Finset (Fin n)) := by rw [h]; simp
      exact hne (Finset.mem_singleton.mp this).symm
    have n2 : ({a₂} : Finset (Fin n)) ∉ ({{a₁, a₂}} : Finset (Finset (Fin n))) := by
      simp only [Finset.mem_singleton]
      intro h
      have : a₁ ∈ ({a₂} : Finset (Fin n)) := by rw [h]; simp
      exact hne (Finset.mem_singleton.mp this)
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton, add_assoc]
  rw [← Finset.sum_sdiff hsub, h3, add_sub_cancel_right]

/-- The number of the remaining nonempty subsets of A. -/
theorem card_three (A : Finset (Fin n)) (a₁ a₂ : Fin n) (h1 : a₁ ∈ A) (h2 : a₂ ∈ A)
    (hne : a₁ ≠ a₂) :
    ((A.powerset.erase ∅) \ {{a₁}, {a₂}, {a₁, a₂}}).card + 4 = 2^A.card := by
  have hsub := three_subset A a₁ a₂ h1 h2
  have hc : ({{a₁}, {a₂}, {a₁, a₂}} : Finset (Finset (Fin n))).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨{a₁}, {a₂}, {a₁, a₂}, fun h => hne (Finset.singleton_injective h), fun h => ?_,
      fun h => ?_, rfl⟩
    · have : a₂ ∈ ({a₁} : Finset (Fin n)) := by rw [h]; simp
      exact hne (Finset.mem_singleton.mp this).symm
    · have : a₁ ∈ ({a₂} : Finset (Fin n)) := by rw [h]; simp
      exact hne (Finset.mem_singleton.mp this)
  have hle := Finset.card_le_card hsub
  have hp : (A.powerset.erase ∅).card + 1 = 2^A.card := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
    exact Nat.sub_add_cancel Nat.one_le_two_pow
  rw [Finset.card_sdiff hsub, hc]
  omega
end Over2
end CC2.Moduli
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {M μ n : ℕ}
open Over2

/-- **MOD6 over MOD2 gates, two parts and one merged input.** Let j₀ be an input and A a set
of inputs without j₀ that contains two inputs a₁ ≠ a₂. Take the parity gates of even weight on
the nonempty subsets of A and of the remaining inputs, add 3 to the weights of the gates on
{a₁}, {a₂} and {a₁, a₂}, and let the first of these also read j₀. This circuit computes AND
under a MOD6 gate. It has 2^|A| + 2^(n−1−|A|) − 2 gates. -/
theorem mod2_merged_parts (j₀ a₁ a₂ : Fin n) (A : Finset (Fin n)) (hj : j₀ ∉ A)
    (h1 : a₁ ∈ A) (h2 : a₂ ∈ A) (hne : a₁ ≠ a₂) {s : ℕ}
    (hs : 2^A.card + 2^(n - (A.card + 1)) - 2 = s) :
    ∃ C : Fin s → MGate 6 2 n, MGate.ComputesAND C := by
  have h10 : a₁ ≠ j₀ := fun h => hj (h ▸ h1)
  refine computes_of_finset ((univ : Finset (Fin 3)).disjSum
      (((A.powerset.erase ∅) \ {{a₁}, {a₂}, {a₁, a₂}}).disjSum
        ((insert j₀ A)ᶜ.powerset.erase ∅)))
    (Sum.elim ![parityGate {a₁, j₀} (2 * 2^(A.card+1) + 3),
        parityGate {a₂} (2 * 2^(A.card+1) + 3), parityGate {a₁, a₂} (2 * 2^(A.card+1) + 3)]
      (Sum.elim (fun T => parityGate T (2 * 2^(A.card+1)))
        (fun T => parityGate T (2 * 2^((insert j₀ A)ᶜ.card+1))))) 0 {0} (fun x => ?_) ?_
  · rw [Finset.sum_disj_sum, Finset.sum_disj_sum, Fin.sum_univ_three]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    rw [sum_three A a₁ a₂ h1 h2 hne, part_value A x, part_value (insert j₀ A)ᶜ x,
      eval_add, eval_add, eval_add, pair_eval a₁ j₀ h10, pair_eval a₁ j₀ h10,
      pair_eval a₁ a₂ hne, pair_eval a₁ a₂ hne, single_eval, single_eval, single_eval,
      Set.mem_singleton_iff, add_zero]
    have key := merged_sum (∀ j ∈ A, x j = true) (∀ j ∈ (insert j₀ A)ᶜ, x j = true)
      (x a₁ = true) (x a₂ = true) (x j₀ = true) (2^(A.card+1))
    have e : (if (x a₁ = true ↔ x j₀ = true) then (0 : ZMod 6) else 2 * 2^(A.card+1))
          + (if (x a₁ = true ↔ x j₀ = true) then 0 else 3)
          + ((if x a₂ = true then 0 else 2 * 2^(A.card+1)) + if x a₂ = true then 0 else 3)
          + ((if (x a₁ = true ↔ x a₂ = true) then 0 else 2 * 2^(A.card+1))
            + if (x a₁ = true ↔ x a₂ = true) then 0 else 3)
          + (((if ∀ j ∈ A, x j = true then 0 else 2)
              - ((if x a₁ = true then 0 else 2 * 2^(A.card+1))
                + (if x a₂ = true then 0 else 2 * 2^(A.card+1))
                + if (x a₁ = true ↔ x a₂ = true) then 0 else 2 * 2^(A.card+1)))
            + if ∀ j ∈ (insert j₀ A)ᶜ, x j = true then 0 else 2)
        = (if ∀ j ∈ A, x j = true then (0 : ZMod 6) else 2)
          + ((if (x a₁ = true ↔ x j₀ = true) then 0 else 2 * 2^(A.card+1))
            - (if x a₁ = true then 0 else 2 * 2^(A.card+1)))
          + ((if (x a₁ = true ↔ x j₀ = true) then 0 else 3) + (if x a₂ = true then 0 else 3)
            + (if (x a₁ = true ↔ x a₂ = true) then 0 else 3))
          + (if ∀ j ∈ (insert j₀ A)ᶜ, x j = true then 0 else 2) := by ring
    rw [e, key]
    constructor
    · rintro ⟨h0, hA, hB⟩ i
      by_cases hi : i ∈ insert j₀ A
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h0
        · exact hA i hi
      · exact hB i (Finset.mem_compl.mpr hi)
    · exact fun h => ⟨h j₀, fun j _ => h j, fun j _ => h j⟩
  · have hc := card_three A a₁ a₂ h1 h2 hne
    have hB : ((insert j₀ A)ᶜ.powerset.erase ∅).card + 1 = 2^(n - (A.card + 1)) := by
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
        Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_not_mem hj]
      exact Nat.sub_add_cancel Nat.one_le_two_pow
    rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    omega

/-- **MOD6 over MOD2 gates: an upper bound.** For n ≥ 4, 2^⌊(n−1)/2⌋ + 2^⌈(n−1)/2⌉ − 2
weighted MOD2 gates under a MOD6 gate compute AND on n inputs. -/
theorem mod6_over_mod2_upper (n : ℕ) (hn : 4 ≤ n) :
    ∃ C : Fin (2^((n-1)/2) + 2^(n-1-(n-1)/2) - 2) → MGate 6 2 n, MGate.ComputesAND C := by
  have h0 : 0 < n := by omega
  obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq
    (show n-1-(n-1)/2 ≤ ((univ : Finset (Fin n)).erase ⟨0, h0⟩).card by
      rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  obtain ⟨a₁, h1, a₂, h2, hne⟩ := Finset.one_lt_card.mp (show 1 < A.card by rw [hc]; omega)
  refine mod2_merged_parts ⟨0, h0⟩ a₁ a₂ A (fun h => Finset.not_mem_erase _ _ (hA h)) h1 h2 hne ?_
  rw [hc, show n - (n-1-(n-1)/2 + 1) = (n-1)/2 by omega]
  omega

/-- **MOD6 over MOD2 gates: counting.** For n ≤ 5 the n gates that read one input each compute
AND under a MOD6 gate: the number of false inputs is 0 modulo 6 only when it is 0. -/
theorem mod6_over_mod2_count (hn : n ≤ 5) :
    ∃ C : Fin n → MGate 6 2 n, MGate.ComputesAND C := by
  refine ⟨fun j => parityGate {j} 1, 0, {0}, fun x => ?_⟩
  have e : ∑ j, (parityGate ({j} : Finset (Fin n)) 1).eval x
      = ((univ.filter fun j => ¬ x j = true).card : ZMod 6) := by
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl (fun j _ => by rw [single_eval, ite_not])
  rw [e, add_zero, Set.mem_singleton_iff, CharP.cast_eq_zero_iff (ZMod 6) 6]
  have hle : (univ.filter fun j => ¬ x j = true).card ≤ 5 :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hn)
  constructor
  · intro hd i
    have h0 : (univ.filter fun j => ¬ x j = true).card = 0 :=
      Nat.eq_zero_of_dvd_of_lt hd (by omega)
    by_contra hi
    exact Finset.not_mem_empty i
      (Finset.card_eq_zero.mp h0 ▸ Finset.mem_filter.mpr ⟨mem_univ _, hi⟩)
  · intro h
    have h0 : (univ.filter fun j => ¬ x j = true) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun j _ hj => hj (h j))
    rw [h0, Finset.card_empty]
    exact dvd_zero 6

/-- **Five inputs.** Five MOD2 gates under a MOD6 gate compute AND on five inputs and four do
not. Here the bound 2ⁿ ≤ s² + s + 2 of `mod6_over_mod2_sharp` holds with equality. -/
theorem mod6_over_mod2_five :
    (∃ C : Fin 5 → MGate 6 2 5, MGate.ComputesAND C) ∧
    ∀ (s : ℕ) (C : Fin s → MGate 6 2 5), MGate.ComputesAND C → 5 ≤ s := by
  refine ⟨mod6_over_mod2_count le_rfl, fun s C hC => ?_⟩
  have h := mod6_over_mod2_sharp C hC
  by_contra hlt
  have hle : s ≤ 4 := by omega
  nlinarith [Nat.mul_le_mul hle hle]

/-- **An even number of inputs.** On 2m inputs with m ≥ 2, the least number of MOD2 gates under
a MOD6 gate that compute AND lies between 2^m and 3·2^(m−1) − 2. -/
theorem mod6_over_mod2_even (m : ℕ) (hm : 2 ≤ m) :
    (∃ C : Fin (2^(m-1) + 2^m - 2) → MGate 6 2 (2*m), MGate.ComputesAND C) ∧
    ∀ (s : ℕ) (C : Fin s → MGate 6 2 (2*m)), MGate.ComputesAND C → 2^m ≤ s := by
  constructor
  · obtain ⟨C, hC⟩ := mod6_over_mod2_upper (2*m) (by omega)
    have e : 2^((2*m-1)/2) + 2^(2*m-1-(2*m-1)/2) - 2 = 2^(m-1) + 2^m - 2 := by
      rw [show (2*m-1)/2 = m-1 by omega, show 2*m-1-(m-1) = m by omega]
    exact e ▸ ⟨C, hC⟩
  · intro s C hC
    have h := mod6_over_mod2_sharp C hC
    rw [pow_mul'] at h
    have h4 : 4 ≤ 2^m :=
      calc 4 = 2^2 := by norm_num
        _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hm
    by_contra hlt
    have h2 : s + 1 ≤ 2^m := by omega
    nlinarith [Nat.mul_le_mul h2 h2, Nat.mul_le_mul h4 h4]

/-- **An odd number of inputs.** On 2m+1 inputs with m ≥ 2, 2^(m+1) − 2 MOD2 gates under a
MOD6 gate compute AND, and every such circuit with s gates has 2·4^m ≤ s² + s + 2. -/
theorem mod6_over_mod2_odd (m : ℕ) (hm : 2 ≤ m) :
    (∃ C : Fin (2^(m+1) - 2) → MGate 6 2 (2*m+1), MGate.ComputesAND C) ∧
    ∀ (s : ℕ) (C : Fin s → MGate 6 2 (2*m+1)), MGate.ComputesAND C →
      2 * 4^m ≤ s^2 + s + 2 := by
  constructor
  · obtain ⟨C, hC⟩ := mod6_over_mod2_upper (2*m+1) (by omega)
    have e : 2^((2*m+1-1)/2) + 2^(2*m+1-1-(2*m+1-1)/2) - 2 = 2^(m+1) - 2 := by
      rw [show (2*m+1-1)/2 = m by omega, show 2*m+1-1-m = m by omega, pow_succ]
      omega
    exact e ▸ ⟨C, hC⟩
  · intro s C hC
    have h := mod6_over_mod2_sharp C hC
    rw [pow_succ, pow_mul] at h
    norm_num at h
    linarith
end CC2.Moduli
end
