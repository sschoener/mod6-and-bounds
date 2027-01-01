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
import CC2.Degree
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

/-- A function that depends only on the coordinates in A. -/
def Local (f : Cube n → K) (A : Finset (Fin n)) : Prop :=
  ∀ x y : Cube n, (∀ j ∈ A, x j = y j) → f x = f y

/-- A function of the coordinates in A has degree at most |A|. -/
theorem deg_local (A : Finset (Fin n)) : ∀ f : Cube n → K, Local K f A → f ∈ Deg K n A.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro f hf
    have e : f = fun _ => f (fun _ => false) := funext fun x => hf x _ (by simp)
    rw [e]
    exact const_mem K _ _
  | @insert i A hi ih =>
    intro f hf
    let g (b : Bool) : Cube n → K := fun x => f (Function.update x i b)
    have hg (b : Bool) : Local K (g b) A := by
      intro x y hxy
      apply hf
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hxy j ((mem_insert.mp hj).resolve_left hji)
    have e : f = mono K {i} * g true + (1 - mono K {i}) * g false := by
      funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, mono_single, g]
      cases hx : x i
      · have e1 : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
        simp [hx, e1]
      · have e1 : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
        simp [hx, e1]
    rw [e, card_insert_of_not_mem hi, add_comm]
    apply add_mem
    · exact deg_mul K (mono_mem K (by simp)) (ih _ (hg true))
    · exact deg_mul K (sub_mem (one_mem K 1) (mono_mem K (by simp))) (ih _ (hg false))

/-- The sign character x ↦ ∏ⱼ (−1)^(xⱼ). -/
def sgn (x : Cube n) : K := ∏ j, if x j then -1 else 1

/-- Pairing with the sign character. It kills every monomial that misses a coordinate. -/
def alt : (Cube n → K) →ₗ[K] K where
  toFun f := ∑ x, sgn K x * f x
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' c f := by simp [mul_sum, mul_left_comm]

theorem alt_mono {T : Finset (Fin n)} {j : Fin n} (hj : j ∉ T) : alt K (mono K T) = 0 := by
  change ∑ x, sgn K x * mono K T x = 0
  simp only [sgn, mono, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (if b then (-1 : K) else 1) * (if i ∈ T then (if b then 1 else 0) else 1))]
  exact prod_eq_zero (mem_univ j) (by simp [hj])

/-- The point mass at the origin. -/
def delta (n : ℕ) : Cube n → K := fun x => if x = origin n then 1 else 0

theorem alt_delta : alt K (delta K n) = 1 := by
  change ∑ x, sgn K x * delta K n x = 1
  simp [delta, sgn, origin]

/-- The point mass needs full degree. -/
theorem delta_not_mem [Nontrivial K] {d : ℕ} (hd : d < n) : delta K n ∉ Deg K n d := by
  intro h
  have hle : Deg K n d ≤ LinearMap.ker (alt K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
      by_contra! hall
      have : T = univ := eq_univ_of_forall hall
      rw [this, card_univ, Fintype.card_fin] at hT
      omega
    exact alt_mono K hj
  have h0 := hle h
  rw [LinearMap.mem_ker, alt_delta] at h0
  exact one_ne_zero h0
end Degree
end CC2.WeakDegree
end
