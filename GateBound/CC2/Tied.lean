import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.Model
import CC2.Rank
import CC2.Switch
open Finset
open scoped Classical
noncomputable section
namespace CC2
variable {n h t N s d : ℕ} {K : Type} [Field K]

def Tied (f : Cube h → Cube n) :=
  ∀ i, (∀ x, f x i = false) ∨ ∃ j, ∀ x, f x i = x j

theorem Tied.zero {f : Cube h → Cube n} (hf : Tied f) : f (origin h) = origin n := by
  ext i
  rcases hf i with hz|⟨j,hj⟩
  · exact hz _
  · rw [hj]; rfl

theorem Tied.comp {f : Cube h → Cube n} {g : Cube t → Cube h} (hf : Tied f) (hg : Tied g) :
    Tied (f ∘ g) := by
  intro i
  rcases hf i with hz|⟨j,hj⟩
  · exact Or.inl (fun _ => hz _)
  · simpa only [Function.comp_apply,hj] using hg j

theorem Tied.linear {f : Cube h → Cube n} (hf : Tied f) (a : Fin n → K) :
    ∃ b : Fin h → K, ∀ y, dot a (f y) = dot b y := by
  have he (i : Fin n) : ∃ v : Fin h → K, ∀ y,
      (if f y i then a i else 0) = dot v y := by
    rcases hf i with hz|⟨j,hj⟩
    · exact ⟨0,fun y => by simp [hz,dot]⟩
    refine ⟨fun k => if k = j then a i else 0, fun y => ?_⟩
    rw [hj,dot,sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  choose v hv using he
  refine ⟨fun j => ∑ i, v i j, fun y => ?_⟩
  unfold dot
  simp_rw [hv, dot]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases y i <;> simp

theorem blocks_left (y : Cube N) : Tied (blocks t N |>.send y) := by
  intro i
  by_cases h : y i.modNat = true
  · right; exact ⟨i.divNat,fun x => by simp [blocks,h]⟩
  · left; intro x; simp [blocks,h]

theorem blocks_right (u : Cube t) : Tied (fun y => (blocks t N).send y u) := by
  intro i
  by_cases h : u i.divNat = true
  · right; exact ⟨i.modNat,fun x => by simp [blocks,h]⟩
  · left; intro x; simp [blocks,h]

theorem Tied.ternary {f : Cube h → Cube n} (hf : Tied f)
    (a : Fin s → Fin n → Bit) (b : Fin s → Fin n → Trit) (v : Fin s → Bit → Trit → Trit) :
    Expansion (s*2) 2 (ternarySum a b v ∘ f) := by
  choose a' ha using fun i => hf.linear (a i)
  choose b' hb using fun i => hf.linear (b i)
  simpa [Function.comp_def,ternarySum,ha,hb] using ternary_expansion a' b' v
end CC2
end
