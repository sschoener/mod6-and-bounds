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
import CC2.Degree
import CC2.Model
import CC2.Sampling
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

theorem Tied.low {f : Cube h → Cube n} {g : Cube n → K} (hf : Tied f)
    (hg : Low d g) : Low d (g ∘ f) := by
  induction hg with
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | atom a S hs v hv =>
    let w (i : Fin n) (x : Cube h) := v i (f x i)
    have h1 (i : Fin n) : Low 1 (w i) := by
      rcases hf i with hz|⟨j,hj⟩
      · simpa [w,hz] using (Low.const (n := h) (d := 1) (v i false))
      · apply (local_degree {j} (w i) ?_).mono (by simp)
        intro x y he
        simp [w,hj,he j (by simp)]
    have h2 (i : Fin n) (hi : i ∈ Sᶜ) : Low 0 (w i) := by
      have hh : w i = fun _ => v i false := by
        ext x
        unfold w; cases f x i <;> simp [hv i (mem_compl.mp hi)]
      rw [hh]; exact Low.const _
    have ha := ((Low.const (n := h) (d := 0) a).mul
      (Low.prod S w (fun i _ => h1 i))).mul (Low.prod Sᶜ w h2)
    simp only [Nat.mul_zero,mul_one,zero_add,add_zero] at ha
    rw [mul_assoc,prod_mul_prod_compl] at ha
    simpa [Function.comp_def,Pi.mul_def,prod_fn,w] using ha.mono hs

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
end CC2
end
