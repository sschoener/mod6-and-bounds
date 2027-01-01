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
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Direct
open CC2.Majority HalfTernary
variable {n m t a s : ℕ}

abbrev Layout (n m t a : ℕ) := Fin n ≃ Option (Fin m ⊕ Fin t ⊕ Fin a ⊕ Fin m)

def frame (e : Layout n m t a) (b : Bool) (x : Cube m) (p : Cube t) (q : Cube a) :
    Fin n → Src m := fun j => match e j with
  | none => .const b
  | some (.inl i) => .const (x i)
  | some (.inr (.inl i)) => .const (p i)
  | some (.inr (.inr (.inl i))) => .const (q i)
  | some (.inr (.inr (.inr i))) => .neg i

theorem frame_ones (e : Layout n m t a) (b : Bool) (x : Cube m) (p : Cube t)
    (q : Cube a) (y : Cube m) :
    ones (sub (frame e b x p q) y) =
      (if b then 1 else 0) + (ones x + (ones p + (ones q + ones (flipInput y)))) := by
  unfold ones
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, sub, frame, Equiv.apply_symm_apply, Src.val, flipInput]

def rowX (e : Layout n m t a) (g : MOD6 n) (i : Fin m) :=
  g.wire (e.symm (some (.inl i)))

def rowP (e : Layout n m t a) (g : MOD6 n) (i : Fin t) :=
  g.wire (e.symm (some (.inr (.inl i))))

def offset (e : Layout n m t a) (g : MOD6 n) (q : Cube a) (y : Cube m) :=
  dot (fun i => g.wire (e.symm (some (.inr (.inr (.inl i)))))) q +
  dot (fun i => g.wire (e.symm (some (.inr (.inr (.inr i)))))) (flipInput y) + g.bias

def tableBit (g : MOD6 n) (v : ZMod 6) := to2 (if v ∈ g.accept then g.weight else 0)

def change (e : Layout n m t a) (g : MOD6 n) (v : ZMod 6) :=
  tableBit g (g.wire (e.symm none) + v) - tableBit g v

theorem eval_change (e : Layout n m t a) (g : MOD6 n) (x : Cube m) (p : Cube t)
    (q : Cube a) (y : Cube m) :
    to2 (g.eval (sub (frame e true x p q) y)) - to2 (g.eval (sub (frame e false x p q) y)) =
    change e g (dot (rowX e g) x + dot (rowP e g) p + offset e g q y) := by
  have E (b : Bool) : dot g.wire (sub (frame e b x p q) y) + g.bias =
      (if b then g.wire (e.symm none) else 0) +
      (dot (rowX e g) x + dot (rowP e g) p + offset e g q y) := by
    unfold offset dot
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, sub, frame, Equiv.apply_symm_apply,
      Src.val, rowX, rowP, flipInput]
    ring
  simp [CC2.MOD6.eval, E, change, tableBit]

def incident (C : Fin s → MOD6 n) (j : Fin n) :=
  univ.filter fun l => (C l).wire j ≠ 0 ∧ to2 (C l).weight ≠ 0

def feature (e : Layout n m t a) (g : MOD6 n) (p : Cube t) (v : ZMod 6) (x : Cube m) :=
  change e g (dot (rowX e g) x + dot (rowP e g) p + v) -
  change e g (dot (rowX e g) (origin m) + dot (rowP e g) p + v)

theorem table_expansion (w : Fin m → ZMod 6) (T : ZMod 6 → F4) :
    ∃ p : Trit → Cube m → F4, (∀ a, p a ∈ Low4 m 1) ∧
      ∀ x, T (dot w x) = ∑ a, psi (a • (to3 ∘ w)) x * p a x := by
  let f (b : Bit) (v : Trit) := T (pack b v)
  let L (x : Cube m) := dot (fun j => ι2 (to2 (w j))) x
  refine ⟨fun k x => coef (f 0) k + (coef (f 0) k + coef (f 1) k) * L x, ?_, ?_⟩
  · intro k
    exact add_mem (const4_mem _ _) (Submodule.smul_mem _ (coef (f 0) k + coef (f 1) k)
      (dot4_mem (fun j => ι2 (to2 (w j)))))
  · intro x
    have H : T (dot w x) = f (dot (to2 ∘ w) x) (dot (to3 ∘ w) x) := by
      simp [f, dot_map, repack]
    rw [H, split_bit2 (fun b => f b (dot (to3 ∘ w) x)) (dot (to2 ∘ w) x),
      interp (f 0), interp (f 1), mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro k _
    simp only [psi, dot_smul_trit, L, ι2_dot, Function.comp_apply]
    ring

theorem feature_expansion (e : Layout n m t a) (g : MOD6 n) (p : Cube t) (v : ZMod 6)
    (c : F4) :
    ∃ P : Trit → Cube m → F4, (∀ l, P l ∈ Low4 m 1) ∧
      ∀ x, c + ι2 (feature e g p v x) =
        ∑ l, psi (l • (to3 ∘ rowX e g)) x * P l x :=
  table_expansion (rowX e g) (fun d => c + ι2 (change e g (d + dot (rowP e g) p + v) -
    change e g (dot (rowX e g) (origin m) + dot (rowP e g) p + v)))

def delta (e : Layout n m t a) (C : Fin s → MOD6 n) (b : ZMod 6)
    (x : Cube m) (p : Cube t) (q : Cube a) (y : Cube m) :=
  to2 (top C b (sub (frame e true x p q) y)) -
  to2 (top C b (sub (frame e false x p q) y))

theorem delta_eq (e : Layout n m t a) (C : Fin s → MOD6 n) (b : ZMod 6)
    (x : Cube m) (p : Cube t) (q : Cube a) (y : Cube m) :
    delta e C b x p q y - delta e C b (origin m) p q y =
      ∑ l ∈ incident C (e.symm none), feature e (C l) p (offset e (C l) q y) x := by
  simp only [delta, top, map_add, map_sum, add_sub_add_right_eq_sub,
    ← sum_sub_distrib, eval_change]
  symm
  apply sum_subset (filter_subset _ _)
  intro l _ hl
  simp [incident] at hl
  by_cases hw : (C l).wire (e.symm none) = 0
  · simp [feature, change, hw]
  · simp [feature, change, tableBit, apply_ite to2, hl hw]
end CC2.Problems.Majority.Direct
end
