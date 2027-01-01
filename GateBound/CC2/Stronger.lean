import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Degree
import CC2.GateBound
import CC2.Model
import CC2.Rank
open Finset
open scoped Classical
noncomputable section
namespace CC2.GateBound.Growth
variable {n m t w s a r k : ℕ}
namespace Weighted
variable {d : ℕ}

def cost (D : ℕ) (b : Freq n) (f : Cube k → Cube n) : ℕ :=
  if twiceSilent b f then 0 else if ∀ j, dot b (f (single j)) ≠ 0 then D else 1

def price (d c : ℕ) (z : Trit) := if z = 0 then c / d else c

theorem cost_join (hd : 2 ≤ d) {m : ℕ} (b : Freq (n+m)) {f : Cube k → Cube n} {g : Cube 1 → Cube m}
    (hf : Face f) (hg : Face g) :
    cost d b (joinMask f g) ≤ price d (cost d (b ∘ Fin.castAdd m) f)
      (dot (b ∘ Fin.natAdd n) (g (single 0))) := by
  let L := b ∘ Fin.castAdd m
  have old (h : twiceSilent L f) : twiceSilent b (joinMask f g) := by
    obtain ⟨j,l,hjl,hj,hl⟩ := h
    exact ⟨Fin.castAdd 1 j,Fin.castAdd 1 l,by simpa using hjl,
      (dot_join_left hg.tied _ _).trans hj,(dot_join_left hg.tied _ _).trans hl⟩
  have both (j) (hj : dot L (f (single j)) = 0)
      (h : dot (b ∘ Fin.natAdd n) (g (single 0)) = 0) : twiceSilent b (joinMask f g) :=
    ⟨Fin.castAdd 1 j,Fin.natAdd k 0,by simp [Fin.ext_iff]; omega,
      (dot_join_left hg.tied _ _).trans hj,(dot_join_right hf.tied _ _).trans h⟩
  by_cases ho : twiceSilent L f
  · simp [cost,old ho]
  by_cases hn : ∀ j, dot L (f (single j)) ≠ 0
  · by_cases h : dot (b ∘ Fin.natAdd n) (g (single 0)) = 0
    · have he := (dot_join_right hf.tied b 0).trans h
      have hh : ¬∀ j, dot b (joinMask f g (single j)) ≠ 0 := fun u => u _ he
      simp only [cost,price,show b ∘ Fin.castAdd m = L from rfl,ho,hn,h,hh,if_false,if_true]
      split <;> simp [Nat.div_self (show 0 < d by omega)]
    simp only [cost,price,show b ∘ Fin.castAdd m = L from rfl,ho,hn,h,if_false,if_true]
    split_ifs <;> simp; omega
  push_neg at hn
  obtain ⟨j,hj⟩ := hn
  have hh : ¬∀ j, dot b (joinMask f g (single j)) ≠ 0 :=
    fun u => u _ ((dot_join_left hg.tied b j).trans hj)
  have he : ¬∀ j, dot L (f (single j)) ≠ 0 := fun u => u j hj
  by_cases h : dot (b ∘ Fin.natAdd n) (g (single 0)) = 0
  · simp [cost,both j hj h]
  simp only [cost,price,show b ∘ Fin.castAdd m = L from rfl,ho,he,h,hh,if_false]
  split <;> simp [Nat.div_self (show 0 < d by omega)]

theorem remaining (hd : 2 ≤ d) (B : Fin s → Freq n) (f : Cube k → Cube n) :
    (univ.filter fun i => ¬ twiceSilent (B i) f).card ≤ ∑ i, cost d (B i) f := by
  rw [card_filter]
  apply sum_le_sum; intro i _
  unfold cost; split_ifs <;> omega
end Weighted
end CC2.GateBound.Growth
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.GateBound.Growth
variable {n m t w s a r k : ℕ}

theorem prefix_sum (A : Fin s → Fin (m+n) → Bit) (B : Fin s → Freq (m+n))
    (q : Fin s → Bit → Trit → Trit) (x : Cube m) :
    ternarySum A B q (Fin.append x (origin n)) =
      ternarySum (fun i => A i ∘ Fin.castAdd n) (fun i => B i ∘ Fin.castAdd n) q x := by
  simp [ternarySum,Fin.sum_univ_add,dot,origin]
end CC2.GateBound.Growth
end
