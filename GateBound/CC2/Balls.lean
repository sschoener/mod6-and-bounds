import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.Frequencies
import CC2.Model
import CC2.Tail
namespace CC2.Search.Guard

abbrev Mode (t : ℕ) := Fin t → Bit
end CC2.Search.Guard

open Finset Submodule
open scoped Classical
noncomputable section
namespace CC2.Search
variable {g n d k s b l : ℕ} {J K : Type} [Field J] [Fintype J] [Field K]

theorem binomial_upper (hg : 0 < g) : (2*g+1)^g ≤ (2*g)^g*2 := by
  have aux (k : ℕ) (hk : k ≤ g) : (2*g+1)^k*(2*g-k) ≤ (2*g)^k*(2*g) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_right (2*g) (ih (by omega)))
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      rw [show 2*g-k = 2*g-(k+1)+1 by omega]
      nlinarith [show 2*g-(k+1) ≤ 2*g by omega]
  apply Nat.le_of_mul_le_mul_right _ hg
  simpa only [mul_assoc,show 2*g-g = g by omega] using aux g le_rfl

theorem dyadic_ball (hb : 1 ≤ b) (size : n ≤ 2^b*l) :
    volume Trit n d ≤ 2^(b*d+2*l) := by
  let z := (2:ℝ)^b
  have pos : 0 < z := by unfold z; positivity
  have lo : 1 ≤ z := one_le_pow₀ (by norm_num)
  have step : (1+z⁻¹)^(2^b) ≤ (2:ℝ)^2 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb
    let g := 2^j
    have eq : 2^b = 2*g := by rw [hj,pow_add,pow_one]
    rw [eq,mul_comm,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [show 1+z⁻¹ = (z+1)/z by field_simp,div_pow,div_le_iff₀ (by positivity),mul_comm 2]
    have ez : z = ↑(2*g) := by unfold z; exact_mod_cast eq
    rw [ez]
    exact_mod_cast binomial_upper (show 0 < g by unfold g; positivity)
  have cost : (1+z⁻¹)^n ≤ (2:ℝ)^(2*l) := by
    apply (pow_le_pow_right₀ (by simp [pos.le] : 1 ≤ 1+z⁻¹) size).trans
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) step _
  have hw := weighted Trit n d (t := Real.log z) (Real.log_nonneg lo)
  rw [show Fintype.card Tritˣ = 2 by decide,Real.exp_neg,Real.exp_log pos,
    show -(Real.log z) * (d:ℝ) = -((d:ℝ)*Real.log z) by ring,
    Real.exp_neg,Real.exp_nat_mul,Real.exp_log pos] at hw
  norm_num at hw
  have hh := hw.trans cost
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm,show z = (2:ℝ)^b by rfl,
    ← pow_mul,← pow_add] at hh
  exact_mod_cast hh

theorem simple_rows (p : Phase J K) {f : Cube n → K} (low : Low d f) :
    OnRows p {0} d f := by
  refine ⟨fun _ => f,fun _ _ => low,?_⟩
  intro x; simp [dot,p.zero]

theorem OnRows.extend {V : Finset (Fin n → J)} {f : Cube n → K}
    (h : OnRows p S d f) (sub : S ⊆ V) (le : d ≤ k) : OnRows p V k f := by
  obtain ⟨a,ha,eq⟩ := h
  refine ⟨fun z => if z ∈ S then a z else 0,fun z _ => ?_,fun x => ?_⟩
  · dsimp only; split
    · next hz => exact (ha z hz).mono le
    exact Low.const _
  rw [eq]
  calc
    _ = ∑ z ∈ S, (if z ∈ S then a z else 0) x * (p.χ (dot z x) : K) :=
      sum_congr rfl fun z hz => by rw [if_pos hz]
    _ = _ := sum_subset sub (fun z _ hz => by simp [hz])

def smallSums (A : Fin s → Fin n → Bit) (l : ℕ) :=
  (univ.powerset.filter (fun T : Finset (Fin s) => T.card ≤ l)).image (fun T => ∑ i ∈ T, A i)

theorem smallSums_ball (A : Fin s → Fin n → Bit) (l : ℕ) :
    (smallSums A l).card ≤ volume Trit s l := by
  apply card_image_le.trans
  let code (T : Finset (Fin s)) (i : Fin s) : Tritˣ := if i ∈ T then 1 else -1
  have inv (T : Finset (Fin s)) : (univ.filter fun i => code T i = 1) = T := by
    ext i
    by_cases h : i ∈ T <;> simp [code,h,show (-1:Tritˣ) ≠ 1 by decide]
  apply card_le_card_of_injOn code
  · intro T ht
    refine mem_filter.mpr ⟨mem_univ _,le_trans (card_le_card ?_) (mem_filter.mp ht).2⟩
    intro i hi
    by_contra hn
    simp [code,hn,show (-1:Tritˣ) ≠ 1 by decide] at hi
  intro T _ U _ eq
  rw [← inv T,← inv U,eq]
end CC2.Search
end
