import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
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
import CC2.Model
import CC2.Subexp
import CC2.WeakDegree
import CC2.WeakExact
import CC2.WeakFamily
open Finset
open scoped Classical
noncomputable section
namespace CC2.Direct.PartialDigit
open WeakOR WeakDegree Subexp
variable {n : ℕ} (t u : ℕ)

def slope (z : ℕ) : Trit := ((u + (3^t-1)*z).choose u : Trit)

def bias (z : ℕ) : Trit :=
  if z = 0 then 0 else if slope t u z = 0 then 1 else slope t u z

def price (z : ℕ) : Trit :=
  bias t u (z % 3^t) + slope t u z * (z.choose (3^t) : Trit)

theorem low (hu : u < 3^t) (z : ℕ) :
    slope t u z = slope t u (z % 3^t) := by
  rw [slope,slope,choose_mod_pow 3 t _ _ hu,choose_mod_pow 3 t (u+(3^t-1)*(z%3^t)) _ hu]
  have h : (u + (3^t-1)*z) % 3^t = (u + (3^t-1)*(z%3^t)) % 3^t :=
    ((Nat.mod_modEq z (3^t)).symm.mul_left (3^t-1)).add_left u
  rw [h]

theorem vanish (hu : u < 3^t) {z : ℕ} (hp : 0 < z) (le : z ≤ u) :
    slope t u z = 0 := by
  have E : u + (3^t-1)*z = 3^t*z + (u-z) := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left z (show 0 < 3^t by positivity)
    omega
  rw [slope,E,choose_prime_pow _ _ _ _ hu,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

theorem zero : price t u 0 = 0 := by
  simp [price,bias,Nat.choose_eq_zero_of_lt (show 0 < 3^t by positivity)]

theorem positive (hu : u < 3^t) {z : ℕ} (hz : 0 < z) (le : z ≤ 2*3^t+u) :
    price t u z ≠ 0 := by
  rw [price,low t u hu z,choose_pow_digit]
  have E := Nat.mod_add_div z (3^t)
  have L : z / 3^t < 3 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  by_cases h : z % 3^t = 0
  · have ne : z / 3^t ≠ 0 := by
      intro he
      rw [he,mul_zero] at E
      omega
    rw [h]
    simp only [bias,if_true,slope,mul_zero,add_zero,Nat.choose_self,Nat.cast_one,one_mul,zero_add]
    exact fun e => (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) L)
      ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp e)
  rw [bias,if_neg h]
  by_cases e : slope t u (z%3^t) = 0
  · simp [e]
  rw [if_neg e]
  have v : z / 3^t ≠ 2 := by
    intro ht
    rw [ht] at E
    apply e
    exact vanish t u hu (by omega) (by omega)
  rcases (show ∀ a : ℕ, a < 3 → a ≠ 2 → a = 0 ∨ a = 1 by omega) _ L v with h0|h1
  · simpa [h0] using e
  · rw [h1,Nat.cast_one,mul_one]
    exact (show ∀ x : Trit, x ≠ 0 → x+x ≠ 0 by decide) _ e

theorem periodic (hu : u < 3^t) {v z : ℕ} (e : v ≡ z [MOD 3^(t+1)]) :
    price t u v = price t u z := by
  have lo : v % 3^t = z % 3^t := e.of_dvd (pow_dvd_pow _ (Nat.le_succ _))
  have hi : 3^t < 3^(t+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  rw [price,price,low t u hu v,low t u hu z,lo,choose_mod_pow 3 (t+1) v _ hi,
    choose_mod_pow 3 (t+1) z _ hi,show v % 3^(t+1) = z % 3^(t+1) from e]

theorem degree (c : ℕ) :
    (fun x : Cube n => price t u (c*ones x)) ∈ Deg Trit n (u+3^t) := by
  have bl : (fun x : Cube n => bias t u (c*ones x % 3^t)) ∈ Deg Trit n (u+3^t) := by
    have e : (fun x : Cube n => bias t u (c*ones x % 3^t)) =
        ∑ j ∈ range (3^t), coef (bias t u) j •
          (fun x : Cube n => ((0+c*ones x).choose j : Trit)) := by
      funext x
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,zero_add,symmetric_rep]
    rw [e]
    apply sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (deg_mono Trit (by have := mem_range.mp hj; omega)
      (choose_ones_deg Trit c j 0))
  have hl : (fun x : Cube n => slope t u (c*ones x)) ∈ Deg Trit n u := by
    simpa [slope,mul_assoc] using (choose_ones_deg (n := n) Trit ((3^t-1)*c) u u)
  have hd : (fun x : Cube n => ((c*ones x).choose (3^t) : Trit)) ∈ Deg Trit n (3^t) := by
    simpa using (choose_ones_deg (n := n) Trit c (3^t) 0)
  exact add_mem bl (deg_mul Trit hl hd)
end CC2.Direct.PartialDigit
end
