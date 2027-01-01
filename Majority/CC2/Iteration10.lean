import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Degree
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2.Iteration10
variable {n t l s : ℕ}

def crosses (a : Fin t → Bit) (b : Fin t → Trit) :=
  ∀ w : Cube t, dot a w = 0 → (∀ i, w i = true → b i = 0) → w = origin t

def foldTable (a : Fin t → Bit) (b : Fin t → Trit) (p : Bit → Trit → Bit)
    (c : Bit) (d : Trit) := ∑ u, p (dot a u + c) (dot b u + d)

theorem cancels (a : Fin t → Bit) (b : Fin t → Trit) (p : Bit → Trit → Bit)
    (h : ¬ crosses a b) (c : Bit) (d : Trit) : foldTable a b p c d = 0 := by
  unfold crosses at h
  push_neg at h
  obtain ⟨w,ha,hb,hw⟩ := h
  let flip (u : Cube t) (i : Fin t) := xor (u i) (w i)
  apply sum_involution (fun u _ => flip u)
  · intro u _
    have h1 : dot a (flip u) = dot a u := by
      conv => rhs; rw [← add_zero (dot a u),← ha]
      unfold dot
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases hu : u i <;> cases hv : w i <;>
        simp [flip,hu,hv,show ∀ z : Bit, z+z=0 by decide]
    have h2 : dot b (flip u) = dot b u := by
      apply sum_congr rfl; intro i _
      cases hv : w i
      · simp [flip,hv]
      · simp [hb i hv]
    rw [h1,h2]
    exact (show ∀ z : Bit, z+z=0 by decide) _
  · intro u _ _ h
    apply hw
    funext i
    have e := congrFun h i
    cases hu : u i <;> cases hv : w i <;> simp [flip,hu,hv,origin] at *
  · exact fun _ _ => mem_univ _
  · intro u _; funext i; simp [flip]

theorem silent (a : Fin t → Bit) (b : Fin t → Trit) (h : crosses a b) :
    (∀ i, b i = 0 → a i = 1) ∧ ∀ i j, b i = 0 → b j = 0 → i = j := by
  have hh (i : Fin t) (hi : b i = 0) : a i = 1 := by
    by_contra hn
    have hz : a i = 0 := (show ∀ z : Bit, z ≠ 1 → z = 0 by decide) _ hn
    have he := h (fun k => decide (k = i)) (by simp [dot,hz]) (by simpa using hi)
    have hf := congrFun he i
    simp [origin] at hf
  refine ⟨hh,fun i j hi hj => ?_⟩
  by_contra hn
  let w (k : Fin t) := decide (k = i ∨ k = j)
  have he : dot a w = 0 := by
    have aux (k : Fin t) : (if w k then a k else 0) =
        (if k=i then a i else 0) + (if k=j then a j else 0) := by
      by_cases hki : k=i
      · subst k; simp [w,hn]
      by_cases hkj : k=j
      · subst k; simp [w,Ne.symm hn]
      simp [w,hki,hkj]
    simp_rw [dot,aux,sum_add_distrib]
    simp [hh i hi,hh j hj,show (1:Bit)+1=0 by decide]
  have e := h w he (by intro k hk; simp [w] at hk; rcases hk with rfl|rfl <;> assumption)
  have hf := congrFun e i
  simp [w,origin] at hf
end CC2.Iteration10
end
