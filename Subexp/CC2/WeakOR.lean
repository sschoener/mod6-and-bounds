import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Circuit
import CC2.Degree
import CC2.Model
import CC2.WeakDegree
open Finset
open scoped Classical
noncomputable section
namespace CC2.WeakOR
open CC2.WeakDegree
variable {n : ℕ}

/-- The polynomial with coefficients c, evaluated on the cube. -/
def eval (c : Finset (Fin n) → ZMod 6) (x : Cube n) : ZMod 6 := ∑ T, c T * mono (ZMod 6) T x

/-- The polynomial vanishes exactly at the origin: a weak representation of OR. -/
def Represents (c : Finset (Fin n) → ZMod 6) : Prop := ∀ x, eval c x = 0 ↔ x = origin n

/-- Coefficients that depend only on the number of variables. -/
def Symmetric (c : Finset (Fin n) → ZMod 6) : Prop := ∀ S S', S.card = S'.card → c S = c S'

theorem mono_apply (K : Type) [CommRing K] (T : Finset (Fin n)) (x : Cube n) :
    mono K T x = if ∀ j ∈ T, x j = true then 1 else 0 := by
  unfold mono
  split_ifs with h
  · exact prod_eq_one fun j _ => by by_cases hj : j ∈ T <;> simp [hj, h j]
  · push_neg at h
    obtain ⟨j, hj, hx⟩ := h
    exact prod_eq_zero (mem_univ j) (by simp [hj, hx])

theorem map_mono {K L : Type} [CommRing K] [CommRing L] (π : K →+* L) (T : Finset (Fin n))
    (x : Cube n) : π (mono K T x) = mono L T x := by
  rw [mono_apply, mono_apply]
  split_ifs <;> simp

theorem map_eval {K : Type} [CommRing K] (π : ZMod 6 →+* K) (c : Finset (Fin n) → ZMod 6)
    (x : Cube n) : π (eval c x) = ∑ T, π (c T) * mono K T x := by
  simp [eval, map_sum, map_mul, map_mono]

theorem crt_maps (t : ZMod 6) : to2 t = 0 ∧ to3 t = 0 ↔ t = 0 := crt_zero t

theorem choose_dvd {p : ℕ} [hp : Fact p.Prime] :
    ∀ r w k : ℕ, 0 < k → k < p ^ r → p ∣ (p ^ r * w).choose k := by
  intro r
  induction r with
  | zero => intro w k h0 h1; simp at h1; omega
  | succ r ih =>
    intro w k h0 h1
    have hp0 : 0 < p := hp.out.pos
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := p ^ (r + 1) * w) (k := k) (p := p)
    have e1 : p ^ (r + 1) * w % p = 0 := by
      rw [pow_succ, mul_assoc, mul_comm p, ← mul_assoc]; exact Nat.mul_mod_left _ _
    have e2 : p ^ (r + 1) * w / p = p ^ r * w := by
      rw [pow_succ, mul_assoc, mul_comm p, ← mul_assoc]; exact Nat.mul_div_cancel _ hp0
    rw [e1, e2] at hmod
    apply (Nat.modEq_zero_iff_dvd).mp
    refine hmod.trans ((Nat.modEq_zero_iff_dvd).mpr ?_)
    by_cases hk : k % p = 0
    · have hk1 : 0 < k / p := Nat.div_pos (Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero hk)) hp0
      have hk2 : k / p < p ^ r := by
        rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]; exact h1
      exact Dvd.dvd.mul_left (ih w _ hk1 hk2) _
    · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk), zero_mul]
      exact dvd_zero p

/-- After a ring map, the value is the sum of the coefficients of the monomials inside the
support. -/
theorem eval_powerset {K : Type} [CommRing K] (π : ZMod 6 →+* K) (c : Finset (Fin n) → ZMod 6)
    (x : Cube n) : π (eval c x) = ∑ S ∈ (univ.filter fun j => x j = true).powerset, π (c S) := by
  rw [map_eval]
  simp only [mono_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext S
  simp [subset_iff]

/-- Coefficients of a function of degree at most d over any commutative ring. -/
theorem coeffs_of_deg {K : Type} [CommRing K] {d : ℕ} {f : Cube n → K} (hf : f ∈ Deg K n d) :
    ∃ c : Finset (Fin n) → K, (∀ T, c T ≠ 0 → T.card ≤ d) ∧ ∀ x, f x = ∑ T, c T * mono K T x := by
  obtain ⟨m, a, g, hg⟩ := Submodule.mem_span_set'.mp hf
  have hmem := fun i => (g i).2
  simp only [Set.mem_setOf_eq] at hmem
  choose T hT he using hmem
  refine ⟨fun S => ∑ i ∈ univ.filter (fun i => T i = S), a i, fun S hS => ?_, fun x => ?_⟩
  · obtain ⟨i, hi, -⟩ := exists_ne_zero_of_sum_ne_zero hS
    rw [← (mem_filter.mp hi).2]
    exact hT i
  · rw [← hg]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he]
    calc ∑ i, a i * mono K (T i) x
        = ∑ S, ∑ i ∈ univ.filter (fun i => T i = S), a i * mono K (T i) x :=
          (sum_fiberwise univ T _).symm
      _ = _ := by
          apply sum_congr rfl
          intro S _
          rw [sum_mul]
          apply sum_congr rfl
          intro i hi
          rw [(mem_filter.mp hi).2]
end CC2.WeakOR
end
