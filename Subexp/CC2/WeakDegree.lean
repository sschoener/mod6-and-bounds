import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Model
open Finset
open scoped Classical Pointwise
noncomputable section
namespace CC2.WeakDegree
variable {n k : ℕ}
section Degree
variable (K : Type) [CommRing K]

/-- The monomial ∏_{j ∈ T} xⱼ. -/
def mono (T : Finset (Fin n)) (x : Cube n) : K :=
  ∏ j, if j ∈ T then (if x j then 1 else 0) else 1

/-- Functions on the cube of degree at most d. -/
def Deg (n d : ℕ) : Submodule K (Cube n → K) :=
  Submodule.span K {f | ∃ T : Finset (Fin n), T.card ≤ d ∧ f = mono K T}

theorem mono_mul (T T' : Finset (Fin n)) : mono K T * mono K T' = mono K (T ∪ T') := by
  funext x
  simp only [Pi.mul_apply, mono, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : j ∈ T <;> by_cases h' : j ∈ T' <;> cases x j <;> simp [h, h']

theorem mono_single (i : Fin n) (x : Cube n) : mono K {i} x = if x i then 1 else 0 := by
  simp [mono]

theorem mono_mem {T : Finset (Fin n)} {d : ℕ} (h : T.card ≤ d) : mono K T ∈ Deg K n d :=
  Submodule.subset_span ⟨T, h, rfl⟩

theorem deg_mono {d d' : ℕ} (h : d ≤ d') : Deg K n d ≤ Deg K n d' :=
  Submodule.span_mono fun _ ⟨T, hT, e⟩ => ⟨T, hT.trans h, e⟩

theorem const_mem (c : K) (d : ℕ) : (fun _ : Cube n => c) ∈ Deg K n d := by
  have e : (fun _ : Cube n => c) = c • mono K (∅ : Finset (Fin n)) := by
    funext x; simp [mono]
  rw [e]
  exact Submodule.smul_mem _ c (mono_mem K (by simp))

theorem one_mem (d : ℕ) : (1 : Cube n → K) ∈ Deg K n d := const_mem K 1 d

theorem deg_mul {d d' : ℕ} {f g : Cube n → K} (hf : f ∈ Deg K n d) (hg : g ∈ Deg K n d') :
    f * g ∈ Deg K n (d + d') := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Deg, Deg, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, ⟨T, hT, rfl⟩, v, ⟨T', hT', rfl⟩, rfl⟩
  exact ⟨T ∪ T', (card_union_le _ _).trans (Nat.add_le_add hT hT'), mono_mul K T T'⟩
end Degree
end CC2.WeakDegree
end
