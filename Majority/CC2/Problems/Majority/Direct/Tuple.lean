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
import CC2.HalfExceptions
import CC2.HalfSymmetric
import CC2.Majority
import CC2.Model
import CC2.Subexp
import CC2.TopSet
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Direct
open CC2 CC2.Majority
open CC2.HalfSymmetric (indicator_bound)
open CC2.HalfTernary (F4 psi ι2 indicator_bound4 char_two ι2_cases coef interp split_bit2
  dot_smul_trit ι2_dot psi_zero const4_mem dot4_mem)
open CC2.HalfExceptions (Rep chi_sum low_prod psi_sum low4_prod)
variable {n s k d e : ℕ}

/-- A reading of the ternary channel of c gates is a sum of (2c+2)² characters times quartics. -/
theorem reading_rep {M c : ℕ} (F : Fin c → Gate M) (g : Trit → Trit) :
    Rep (Option (Option (Fin c × Bool)) × Option (Option (Fin c × Bool))) 4
      (fun y => g (to3 (score F y))) := by
  obtain ⟨v, q, hq, f⟩ := channel_expansion F
  obtain ⟨u, p, hp, e⟩ := function_expansion v q hq g
  refine ⟨u, p, hp, fun y => ?_⟩
  show _ = g (to3 (score F y))
  rw [f y]; exact (e y).symm

theorem rep_prod_fintype {κ ι : Type} [Fintype κ] [Fintype ι] {M d : ℕ} (f : κ → Cube M → Trit)
    (hf : ∀ i, Rep ι d (f i)) : Rep (κ → ι) (d * Fintype.card κ) (fun y => ∏ i, f i y) := by
  choose u p hp hu using hf
  refine ⟨fun x => ∑ i, u i (x i), fun x => ∏ i, p i (x i), fun x => ?_, fun y => ?_⟩
  · have := low_prod (M := M) univ (d := d) (fun i => p i (x i))
      (fun i => hp i (x i))
    rw [card_univ] at this
    convert this using 1
  · simp only [← hu]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    apply sum_congr rfl; intro x _
    rw [← chi_sum, Finset.prod_apply, ← prod_mul_distrib]

theorem score_origin {M c : ℕ} (F : Fin c → Gate M) : score F (origin M) = 0 := by
  show (∑ i, (F i).eval (fun _ => false)) - ∑ i, (F i).eval (fun _ => false) = 0
  exact sub_self _

/-- **A tuple of ternary channels cannot isolate a point.** Let F_j be circuits of c gates on a
cube of dimension M, one for each j in a finite set of size m, and let g_j be any reading of the
ternary residue. If the origin is the only input at which every reading agrees with its value at
the origin, then 2ᴹ ≤ (2c+2)^(2m)·(2M+1)^(4m+1). -/
theorem tuple3_exp {κ γ : Type} [Fintype κ] {M c : ℕ} (F : κ → Fin c → Gate M)
    (g : κ → Trit → γ)
    (h : ∀ y, (∀ j, g j (to3 (score (F j) y)) = g j 0) → y = origin M) :
    2 ^ M ≤ ((2 * c + 2) ^ 2) ^ Fintype.card κ * (2 * M + 1) ^ (4 * Fintype.card κ + 1) := by
  have hrep := rep_prod_fintype
    (ι := Option (Option (Fin c × Bool)) × Option (Option (Fin c × Bool))) (d := 4)
    (fun j y => (fun v => if g j v = g j 0 then (1 : Trit) else 0) (to3 (score (F j) y)))
    (fun j => reading_rep (F j) (fun v => if g j v = g j 0 then (1 : Trit) else 0))
  obtain ⟨u, p, hp, hu⟩ := hrep
  have key := indicator_bound u p hp (fun y => ?_)
  · rw [Fintype.card_fun] at key
    have hcard : Fintype.card
        (Option (Option (Fin c × Bool)) × Option (Option (Fin c × Bool))) = (2 * c + 2) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
      ring
    rw [hcard] at key
    exact key
  · rw [hu y]
    by_cases hy : y = origin M
    · subst hy
      rw [if_pos rfl]
      refine prod_eq_one fun j _ => ?_
      show (if g j (to3 (score (F j) (origin M))) = g j 0 then (1 : Trit) else 0) = 1
      rw [score_origin, map_zero, if_pos rfl]
    · rw [if_neg hy]
      have : ¬ ∀ j, g j (to3 (score (F j) y)) = g j 0 := fun hall => hy (h y hall)
      push_neg at this
      obtain ⟨j, hj⟩ := this
      exact prod_eq_zero (mem_univ j) (if_neg hj)

/-- D and E form a pair: majority accepts x exactly when (P(x) = 1 ⇔ Q(x) = 0), where P is the
binary residue of the value tested in D and Q the ternary residue of the value tested in E. -/
def IsPair (D : Fin d → MOD6 n) (E : Fin e → MOD6 n) (b b' : ZMod 6) : Prop :=
  ∀ x, n ≤ 2 * ones x ↔ (to2 (top D b x) = 1 ↔ to3 (top E b' x) = 0)

theorem score_subst (C : Fin s → MOD6 n) (bias : ZMod 6) (σ : Fin n → Src k) (y : Cube k) :
    score (translate ∘ fun i => subst (C i) σ) y =
      top C bias (sub σ (flipInput y)) - top C bias (sub σ fun _ => true) := by
  rw [TopSet.score_translate _ bias y]
  simp only [eval_subst]
  rfl

theorem bit_eq_of_iff : ∀ a c : Bit, (a = 1 ↔ c = 1) → a = c := by decide
end CC2.Problems.Majority.Direct
end
