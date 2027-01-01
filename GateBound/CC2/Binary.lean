import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Degree
import CC2.Fourier
import CC2.Model
open Finset
open scoped Classical
noncomputable section
namespace CC2

abbrev Four := GaloisField 2 2
local instance : Fintype Four := Fintype.ofFinite _
theorem units_four : Fintype.card Fourˣ = 3 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_units, GaloisField.card _ _ (by decide)]
  decide

theorem phase_exists : Nonempty (Phase Trit Four) := by
  have hex : ∃ w : Fourˣ, w ≠ 1 := by
    by_contra! h
    have := Fintype.card_le_one_iff.mpr (fun x y : Fourˣ => (h x).trans (h y).symm)
    rw [units_four] at this
    omega
  obtain ⟨w, hw⟩ := hex
  have hw3 : w^3 = 1 := by rw [← units_four]; exact pow_card_eq_one
  have hw2 : w^2 ≠ 1 := by
    intro he
    rw [pow_succ, he, one_mul] at hw3
    exact hw hw3
  have hn : w^2 ≠ w := by
    rw [sq]; exact fun he => hw (mul_left_cancel (he.trans (mul_one w).symm))
  refine ⟨⟨fun x => w^x.val, by simp, ?_, ?_, ?_⟩⟩
  · intro a b
    change w ^ (a+b).val = w^a.val * w^b.val
    rw [← pow_add]
    by_cases h : a.val+b.val < 3
    · rw [ZMod.val_add_of_lt h]
    · have h' := Nat.le_of_not_gt h
      rw [ZMod.val_add_of_le h']
      conv => rhs; rw [← Nat.sub_add_cancel h', pow_add, hw3, mul_one]
  · intro a b
    have h : ∀ t : Trit, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    have hv : (2 : Trit).val = 2 := by decide
    have hv1 : (1 : Trit).val = 1 := by decide
    rcases h a with rfl|rfl|rfl <;> rcases h b with rfl|rfl|rfl <;>
      simp [hv1,hv,hw,hw2,hn, Ne.symm hw,Ne.symm hw2,Ne.symm hn]
  · rw [Ne, CharP.cast_eq_zero_iff Four 2]
    decide

def cubic : Phase Trit Four := Classical.choice phase_exists
def liftBit : Bit →+* Four := algebraMap Bit Four

theorem lift_low {n d : ℕ} {f : Cube n → Bit} (h : Low d f) :
    Low d (liftBit ∘ f) := by
  induction h with
  | atom a S hs v hv =>
    have h := Low.atom (liftBit a) S hs (fun j y => liftBit (v j y))
      (by intro j hj; simp only [hv j hj])
    simpa [Function.comp_def, map_prod] using h
  | add _ _ h₁ h₂ =>
    convert h₁.add h₂ using 1
    ext x; simp

def binarySum {n s : ℕ} (a : Fin s → Fin n → Bit) (b : Fin s → Fin n → Trit)
    (v : Fin s → Bit → Trit → Bit) (x : Cube n) :=
  ∑ i, v i (dot (a i) x) (dot (b i) x)
end CC2
end
