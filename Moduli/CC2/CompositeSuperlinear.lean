import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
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
import CC2.CompositeModel
import CC2.CompositePower
import CC2.CompositeZeros
open Filter Topology
noncomputable section
namespace CC2.Composite
variable {q n s : ℕ}

/-- A polynomial times uᴸ is eventually below vᴸ when u < v. -/
theorem eventually_poly (C : ℕ) {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    ∃ L₀, ∀ L ≥ L₀, C*(L+1)^6*u^L < v^L := by
  set r : ℝ := (v:ℝ)/u with hr
  have hr1 : 1 < r := by
    rw [hr, one_lt_div (by exact_mod_cast hu)]; exact_mod_cast huv
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 6 hr1
  have hε : (0:ℝ) < 1/(64*C+1) := by positivity
  obtain ⟨L₁,hL₁⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 _ hε)
  refine ⟨max L₁ 1,fun L hL => ?_⟩
  have h := hL₁ L (le_of_max_le_left hL)
  have hL1 : 1 ≤ L := le_of_max_le_right hL
  have hrL : 0 < r^L := pow_pos (by linarith) L
  rw [div_lt_div_iff₀ hrL (by positivity), one_mul] at h
  have hshift : ((L:ℝ)+1)^6 ≤ 64*(L:ℝ)^6 := by
    have h1L : (1:ℝ) ≤ L := by exact_mod_cast hL1
    have : (L:ℝ)+1 ≤ 2*L := by linarith
    calc ((L:ℝ)+1)^6 ≤ (2*L)^6 := pow_le_pow_left₀ (by positivity) this 6
      _ = 64*(L:ℝ)^6 := by ring
  have key : (C:ℝ)*((L:ℝ)+1)^6 < r^L := by
    calc (C:ℝ)*((L:ℝ)+1)^6 ≤ C*(64*(L:ℝ)^6) := mul_le_mul_of_nonneg_left hshift (by positivity)
      _ ≤ (64*C+1)*(L:ℝ)^6 := by nlinarith [pow_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) 6]
      _ < r^L := by linarith [h]
  have hvu : r^L*(u:ℝ)^L = (v:ℝ)^L := by
    rw [hr, ← mul_pow, div_mul_cancel₀ _ (by exact_mod_cast hu.ne')]
  have : (C:ℝ)*((L:ℝ)+1)^6*(u:ℝ)^L < (v:ℝ)^L := by
    rw [← hvu]; exact mul_lt_mul_of_pos_right key (pow_pos (by exact_mod_cast hu) L)
  exact_mod_cast this

theorem BB_le (hq : 1 ≤ q) (L : ℕ) : BB q L ≤ 710*q^3*(L+1)^5 := by
  have ha : aa q L + q ≤ 5*q*(L+1) := by
    unfold aa; have := Nat.mul_le_mul_right (3*L+4) (Nat.sub_le q 1); nlinarith
  have hc : cc q L ≤ 10*q^3*(L+1) := by
    unfold cc
    have h1 : (q-1)^2 ≤ q^2 := Nat.pow_le_pow_left (Nat.sub_le q 1) 2
    calc 2*(q-1)^2*(aa q L+q) ≤ 2*q^2*(5*q*(L+1)) := by gcongr
      _ = 10*q^3*(L+1) := by ring
  have hd : (dd L)^3 + 8 ≤ 35*(L+1)^3 := by
    unfold dd; have : 1 ≤ (L+1)^3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  unfold BB
  have hL : 1 ≤ L+1 := by omega
  have hq3 : 1 ≤ q^3 := Nat.one_le_pow _ _ hq
  have e1 : cc q L*((dd L)^3+8) ≤ 10*q^3*(L+1)*(35*(L+1)^3) := Nat.mul_le_mul hc hd
  have e2 : dd L*L ≤ 3*(L+1)^5 := by
    unfold dd
    have : (L+1)^2 ≤ (L+1)^5 := Nat.pow_le_pow_right hL (by norm_num)
    nlinarith
  have e3 : 2 ≤ 2*(q^3*(L+1)^5) := by
    have := Nat.one_le_pow 5 (L+1) hL; nlinarith
  have e4 : (L+1)*(L+1)^3 ≤ (L+1)^5 := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right hL (by norm_num)
  have e5 : 3*(L+1)^5 ≤ 3*(q^3*(L+1)^5) := by
    have := Nat.le_mul_of_pos_left ((L+1)^5) (show 0 < q^3 by omega); omega
  nlinarith [Nat.mul_le_mul_left (350*q^3) e4]

theorem KK_le (hq : 1 ≤ q) (L : ℕ) : KK q L ≤ 2^18*q^5*(L+1)^6 := by
  unfold KK dd
  have h1 := BB_le hq L
  have h2 : (q-1)^2 ≤ q^2 := Nat.pow_le_pow_left (Nat.sub_le q 1) 2
  calc 64*BB q L*(q-1)^2*(3*(L+1)) ≤ 64*(710*q^3*(L+1)^5)*q^2*(3*(L+1)) := by gcongr
    _ = 136320*q^5*(L+1)^6 := by ring
    _ ≤ 2^18*q^5*(L+1)^6 := by gcongr; norm_num
variable [Fact q.Prime]

/-- **Quantitative form.** For every odd prime q there is N such that for every n ≥ N every
depth-two MOD(2q) circuit for AND has n·qᴸ < 2·KK(q,L)·(q−1)ᴸ·s gates, L = ⌊log₂ n⌋, where
KK(q,L) ≤ 2¹⁸q⁵(L+1)⁶. -/
theorem quantitative (h2 : q ≠ 2) : ∃ N, ∀ n ≥ N, ∀ s (C : Fin s → Gate (2*q) n),
    ComputesAND C → n*q^(Nat.log 2 n) < 2*KK q (Nat.log 2 n)*(q-1)^(Nat.log 2 n)*s := by
  have hq3 := three_le h2
  obtain ⟨L₀,hL₀⟩ := eventually_poly (710*q^3) (u := 1) (v := 2) (by norm_num) (by norm_num)
  refine ⟨2^L₀,fun n hn s C hC => ?_⟩
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := L₀); omega
  set L := Nat.log 2 n
  have hL : L₀ ≤ L := Nat.le_log_of_pow_le (by norm_num) hn
  have hB : BB q L ≤ 2^L := by
    have := hL₀ L hL
    simp only [one_pow, mul_one] at this
    have h56 : (L+1)^5 ≤ (L+1)^6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact (BB_le (by omega) L).trans ((Nat.mul_le_mul_left _ h56).trans this.le)
  have h : (2*q)^L < KK q L*(q-1)^L*s := gate_bound h2 C hC hB
  have hi : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  calc n*q^L < 2^(L+1)*q^L := Nat.mul_lt_mul_of_pos_right hi (pow_pos (by omega) L)
    _ = 2*(2*q)^L := by rw [mul_pow, pow_succ]; ring
    _ < 2*(KK q L*(q-1)^L*s) := by omega
    _ = 2*KK q L*(q-1)^L*s := by ring

/-- **Superlinear gate bound for MOD(2q).** For every odd prime q and every c, all sufficiently
long inputs force more than c·n bottom gates in every depth-two MOD(2q) circuit computing AND. -/
theorem superlinear (h2 : q ≠ 2) (c : ℕ) : ∃ N, ∀ n ≥ N, ∀ s (C : Fin s → Gate (2*q) n),
    ComputesAND C → c*n < s := by
  have hq3 := three_le h2
  obtain ⟨N₁,hN₁⟩ := quantitative h2
  obtain ⟨L₀,hL₀⟩ := eventually_poly (2*c*2^18*q^5) (u := q-1) (v := q) (by omega) (by omega)
  refine ⟨max N₁ (2^L₀),fun n hn s C hC => ?_⟩
  have h := hN₁ n (le_of_max_le_left hn) s C hC
  set L := Nat.log 2 n
  have hL : L₀ ≤ L := Nat.le_log_of_pow_le (by norm_num) (le_of_max_le_right hn)
  have hn0 : 0 < n := by have := Nat.one_le_two_pow (n := L₀); have := le_of_max_le_right hn; omega
  have hp := hL₀ L hL
  have hK := KK_le (q := q) (by omega) L
  by_contra! hs
  have h1 : n*q^L < n*(2*c*KK q L*(q-1)^L) := by
    calc n*q^L < 2*KK q L*(q-1)^L*s := h
      _ ≤ 2*KK q L*(q-1)^L*(c*n) := Nat.mul_le_mul_left _ hs
      _ = n*(2*c*KK q L*(q-1)^L) := by ring
  have h3 := Nat.lt_of_mul_lt_mul_left h1
  have h4 : 2*c*KK q L*(q-1)^L ≤ 2*c*2^18*q^5*(L+1)^6*(q-1)^L := by
    calc 2*c*KK q L*(q-1)^L ≤ 2*c*(2^18*q^5*(L+1)^6)*(q-1)^L := by gcongr
      _ = _ := by ring
  exact absurd (h3.trans_le h4) (not_lt.mpr hp.le)

/-- **Explicit gate bound for MOD(2q).** For every odd prime q, with L = ⌊log₂ n⌋: if
710·q³·(L+1)⁵ ≤ 2ᴸ, every depth-two MOD(2q) circuit computing AND satisfies
(2q)ᴸ < 2¹⁸·q⁵·(L+1)⁶·(q−1)ᴸ·s. No auxiliary function appears in the statement. -/
theorem explicit (h2 : q ≠ 2) (C : Fin s → Gate (2*q) n) (hC : ComputesAND C)
    (hL : 710*q^3*(Nat.log 2 n+1)^5 ≤ 2^Nat.log 2 n) :
    (2*q)^Nat.log 2 n < 2^18*q^5*(Nat.log 2 n+1)^6*(q-1)^Nat.log 2 n*s := by
  have hq3 := three_le h2
  have h := gate_bound h2 C hC ((BB_le (by omega) _).trans hL)
  calc _ < _ := h
    _ ≤ _ := by gcongr; exact KK_le (by omega) _

/-- **MOD10.** Every c·n bound fails for depth-two MOD10 circuits computing AND at all large n.
The quantitative exponent is log₂(5/2) ≈ 1.32. -/
theorem mod10_superlinear (c : ℕ) : ∃ N, ∀ n ≥ N, ∀ s (C : Fin s → Gate 10 n),
    ComputesAND C → c*n < s :=
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  superlinear (q := 5) (by norm_num) c

/-- **MOD14.** The same for depth-two MOD14 circuits, with exponent log₂(7/3) ≈ 1.22. -/
theorem mod14_superlinear (c : ℕ) : ∃ N, ∀ n ≥ N, ∀ s (C : Fin s → Gate 14 n),
    ComputesAND C → c*n < s :=
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  superlinear (q := 7) (by norm_num) c
end CC2.Composite
end
