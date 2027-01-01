import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.Model
import CC2.Quotient
open Finset
open scoped Classical
noncomputable section
namespace CC2
variable {K J : Type} [Field K] [Field J] [Fintype J] {n s d k m : ℕ}

theorem Expansion.sum {I : Type} (S : Finset I) (f : I → Cube n → K)
    (h : ∀ i ∈ S, Expansion m d (f i)) : Expansion (S.card*m) d (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨Empty,inferInstance,fun _ => 1,fun _ => 0,by simp,by simp,by simp⟩
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_not_mem hi,Nat.succ_mul,add_comm]
    exact (h i (by simp)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Phase.lookup (p : Phase J K) (a : Fin k → Fin n → J)
    (v : (Fin k → J) → Cube n → K) (hv : ∀ y, Low d (v y)) :
    Expansion (Fintype.card J ^ k) d (fun x => v (fun i => dot (a i) x) x) := by
  induction k with
  | zero =>
    rw [pow_zero]
    convert (hv 0).expand using 1
    funext x; exact congrArg (fun y => v y x) (Subsingleton.elim _ _)
  | succ k ih =>
    let coeff (b y : J) := (p.χ (-(b*y)) : K) / (Fintype.card J : K)
    let w (b : J) (z : Fin k → J) := ∑ y, coeff b y • v (Fin.cons y z)
    let u (b : J) := fun x => w b (fun i => dot (a i.succ) x) x
    let h (b : J) := tensor (fun i => (p.χ (b*a 0 i) : K))
    have low (b z) : Low d (w b z) := Low.sum _ _ (fun y _ => (hv _).scale _)
    have spec (b) : Expansion (Fintype.card J ^ k) d (u b * h b) := by
      have hh : Expansion 1 0 (h b) := by
        refine ⟨Unit,inferInstance,fun _ i => p.χ (b*a 0 i),fun _ _ => 1,by simp,fun _ => Low.const 1,?_⟩
        intro x; simp [h]
      simpa only [mul_one,add_zero] using (ih (a ∘ Fin.succ) (w b) (low b)).mul hh
    have hs := Expansion.sum univ (fun b => u b * h b) (fun b _ => spec b)
    rw [card_univ,← pow_succ'] at hs
    convert hs using 1
    funext x
    have eq (b) : u b x = ∑ y, v (Fin.cons y (fun i => dot (a i.succ) x)) x *
        (p.χ (-(b*y)) : K) / (Fintype.card J : K) := by
      simp only [u,w,sum_apply,Pi.smul_apply,smul_eq_mul,coeff]
      apply sum_congr rfl
      intro y _; rw [mul_comm,← mul_div_assoc]
    simp only [sum_apply,Pi.mul_apply,eq,h,← p.tensor_dot]
    have hi := p.invert (fun y => v (Fin.cons y (fun i => dot (a i.succ) x)) x) (dot (a 0) x)
    refine Eq.trans ?_ hi
    apply congrArg (fun z => v z x)
    funext i; cases i using Fin.cases <;> simp
end CC2
end
