import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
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
import CC2.Cover
import CC2.Degree
import CC2.Direct.Elimination
import CC2.Direct.Gate
import CC2.Family
import CC2.GateBound
import CC2.Goal
import CC2.Intervals
import CC2.Isolation
import CC2.Model
import CC2.Rank
import CC2.Replace
import CC2.Stronger
import CC2.Tied
import CC2.VolumeSharp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Direct.Elimination
open GateBound GateBound.Growth GateBound.Growth.Intervals VolumeSharp
variable {k s p n : ℕ}

private theorem stepBound (b : ℕ) (hb : 0 < b) :
    (b+1)^(2*b) ≤ 2^3*b^(2*b) := by
  have he : (((b:ℝ)+1)/b)^(2*b) ≤ 2^3 := by
    have e : ((b:ℝ)+1)/b ≤ Real.exp (b:ℝ)⁻¹ := by
      rw [add_div,div_self (by positivity),one_div,add_comm]
      exact Real.add_one_le_exp _
    apply (pow_le_pow_left₀ (by positivity) e _).trans
    rw [← Real.exp_nat_mul,show ((2*b:ℕ):ℝ)*(b:ℝ)⁻¹ = 2*1 by
      push_cast; field_simp,← Nat.cast_ofNat (R := ℝ) (n := 2),Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _).trans (by norm_num)
  rw [div_pow,div_le_iff₀ (by positivity)] at he
  exact_mod_cast he

def bits (s p k : ℕ) := p*(2*2^k) + 3*s/(2*2^p) + 1

theorem centers (s p k : ℕ) : volume Trit s (2*2^k) ≤ 2^bits s p k := by
  let b := 2^p
  let d := 2*2^k
  have hb : 0 < b := by unfold b; positivity
  have h := Nat.pow_le_pow_left (volume_weighted hb s d) (2*b)
  rw [mul_pow,mul_pow ((b+1)^s),← pow_mul b s,← pow_mul (b+1) s,mul_comm s (2*b),pow_mul (b+1)] at h
  have t := (h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (stepBound b hb) s)))
  rw [mul_pow (2^3),← pow_mul (2:ℕ) 3,← pow_mul b (2*b),mul_right_comm (2^(3*s)),← pow_mul b d] at t
  have u := Nat.le_of_mul_le_mul_right t (by positivity : 0 < b^(2*b*s))
  apply (Nat.pow_le_pow_iff_left (by positivity : 2*b ≠ 0)).mp
  apply u.trans
  rw [show b^(d*(2*b)) = 2^(p*(d*(2*b))) by rw [pow_mul 2 p],← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have he := Nat.mod_add_div (3*s) (2*b)
  have hm := Nat.mod_lt (3*s) (by positivity : 0 < 2*b)
  change 3*s + p*(d*(2*b)) ≤ (p*d + 3*s/(2*b) + 1)*(2*b)
  nlinarith only [he,hm]

def block (s p k : ℕ) := 100*(bits s p k+12*2^k)/83 + 1

def width (s p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => width s (p+1) k + block s (p+1) k

theorem grow (s p k : ℕ) (A : Fin s → Fin (width s p k) → Bit)
    (B : Fin s → Freq (width s p k)) (q : Fin s → Bit → Trit → Trit)
    (hz : ternarySum A B q (origin _) = 0) :
    ∃ f : Cube k → Cube (width s p k), Face f ∧ ∀ x, ternarySum A B q (f x) = 0 := by
  induction k generalizing p with
  | zero => exact ⟨id,⟨fun i => Fin.elim0 i,fun _ h => h⟩,fun x => by
      rw [Subsingleton.elim (id x) (origin 0)]; exact hz⟩
  | succ k ih =>
    let w := block s (p+1) k
    simp only [width] at A B hz ⊢
    obtain ⟨f,hf,hq⟩ := ih (p+1) (fun i => A i ∘ Fin.castAdd w)
      (fun i => B i ∘ Fin.castAdd w) (by simpa [ternarySum,dot,origin] using hz)
    obtain ⟨M,hm,em⟩ := qmask A B q f (centers s (p+1) k)
    have h0 (x) : ternarySum A B q (Fin.append (f x) (origin w)) = 0 := by
      rw [prefix_sum]; exact hq _
    have ex : ∃ y, y ≠ origin w ∧ M y ≠ 0 := by
      by_contra! h
      have iso (y) : M y ≠ 0 ↔ y = origin w :=
        ⟨fun hy => Classical.byContradiction fun hn => hy (h y hn),by rintro rfl; exact (em _).mpr h0⟩
      have ht := tradeoff_pow 3 100 83 le_rfl (single_support hm _ iso) (by decide +kernel)
      unfold block at ht
      omega
    obtain ⟨y,hy,hy'⟩ := ex
    refine ⟨joinMask f (toggle y),hf.join (Chain.switch hy),fun x => ?_⟩
    unfold joinMask toggle
    split
    · exact (em _).mp hy' _
    exact h0 _

theorem width_le (s p k : ℕ) :
    83*width s p k*2^p ≤ (100*(2*p+16)*2^k+183*k)*2^p + 150*s := by
  induction k generalizing p with
  | zero => simp [width]
  | succ k ih =>
    rw [width]
    have h := ih (p+1)
    have h₁ := Nat.div_mul_le_self (3*s) (2*2^(p+1))
    have h₂ := Nat.mul_le_mul_right (2^(p+1)) (Nat.div_mul_le_self
      (100*(bits s (p+1) k+12*2^k)) 83)
    unfold block bits at *
    simp only [pow_succ] at *
    nlinarith only [h,h₁,h₂,Nat.zero_le (k*2^p)]

/-- The survivor term may be replaced by any upper bound on the minimum
price of a test on the face produced by growth. -/
theorem finite (C : Fin s → MOD6 n) (hc : ComputesAND C) (p k : ℕ) :
    83*n*2^p*3^k ≤ ((100*(6*p+24)*2^k+183*k+1600)*2^p + 450*s)*3^k +
      200*s*((k+3)*2^k)*2^p := by
  have hw := width_le s p k
  by_cases h : width s p k ≤ n
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
    let A (i) := Search.rows₂ C i ∘ Fin.castAdd w
    let B (i) := Search.rows₃ C i ∘ Fin.castAdd w
    have hz : ternarySum A B (Search.tables₃ C) (origin _) = 0 := by
      simpa [Search.Q,ternarySum,origin,dot] using (Search.centered C).2
    obtain ⟨f,hf,hq⟩ := grow s p k A B (Search.tables₃ C) hz
    have hq' (x) : Search.Q C (Fin.append (f x) (origin w)) = 0 := by
      unfold Search.Q; rw [prefix_sum]; exact hq _
    choose V hv using fun i => hf.tied.linear (B i)
    obtain ⟨u,hu⟩ := cheapTest V
    have ht := Nat.mul_le_mul_right (2^p) (profile C hc hf hq' V hv (centers s p k) u)
    unfold bits at ht
    have hb : 83*(width s p k+w)*2^p ≤ (100*(6*p+24)*2^k+183*k+1600)*2^p +
        450*s + 100*price V u*2^p := by
      nlinarith only [hw,ht,Nat.div_mul_le_self (3*s) (2*2^p)]
    nlinarith only [Nat.mul_le_mul_right (3^k) hb,Nat.mul_le_mul_right (2^p) hu]
  have hb : 83*n*2^p ≤ (100*(6*p+24)*2^k+183*k+1600)*2^p+450*s := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 83 (le_of_not_ge h))).trans
    apply hw.trans
    apply Nat.add_le_add _ (by gcongr; omega)
    apply Nat.mul_le_mul_right
    apply le_add_right
    gcongr <;> omega
  exact le_add_right (Nat.mul_le_mul_right _ hb)

theorem crossover (C : Fin s → MOD6 n) (hc : ComputesAND C) (hn : 196126 ≤ n) : n < s := by
  have h := finite C hc 8 9
  norm_num at h
  omega

theorem gain (C : Fin s → MOD6 n) (hc : ComputesAND C) (hn : 13392140368594 ≤ n) :
    8192*n < s := by
  have h := finite C hc 21 35
  norm_num at h
  omega
end CC2.Direct.Elimination
end
