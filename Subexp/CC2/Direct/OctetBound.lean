import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.MinimalAxioms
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CC2.BlockSubexp
import CC2.Direct.BlockPrices
import CC2.Direct.Octet
import CC2.Direct.SimulDigit
import CC2.Goal
open Finset
namespace CC2.Direct.OctetBound
open BlockSubexp

/-- One channel of the cost, with no condition relating D and m. -/
theorem channel (m c D e : ℕ) (hD : 0 < D) (he : 0 < e) (room : 3*c*m ≤ D*2^e) :
    ∑ j ∈ range D, m.choose j * c^j ≤ D * 2^(e*D) := by
  rcases le_or_gt D (c*m) with fits | small
  · have h := BlockPrices.bill m c D fits
    have h2 : D * (3*c*m)^D ≤ D * (D*2^e)^D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room D)
    have h3 : D * (D*2^e)^D = (D * 2^(e*D)) * D^D := by
      rw [mul_pow,← pow_mul]
      ring
    rw [h3] at h2
    exact Nat.le_of_mul_le_mul_right (h.trans h2) (by positivity)
  · have term : ∀ j ∈ range D, m.choose j * c^j ≤ 2^(e*D) := by
      intro j _
      have h1 : m.choose j * c^j ≤ (c+1)^m := by
        rw [add_pow]
        simp only [one_pow,mul_one]
        by_cases hj : j ≤ m
        · have s := Finset.single_le_sum (f := fun k => c^k * m.choose k)
            (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
          simp only [Nat.cast_id] at s ⊢
          rw [Nat.mul_comm]
          exact s
        · simp [Nat.choose_eq_zero_of_lt (not_le.mp hj)]
      have h2 : (c+1)^m ≤ 2^(c*m) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self m
      have h3 : 2^(c*m) ≤ 2^(e*D) :=
        Nat.pow_le_pow_right (by norm_num) (small.le.trans (Nat.le_mul_of_pos_left D he))
      exact h1.trans (h2.trans h3)
    calc
      _ ≤ ∑ _j ∈ range D, 2^(e*D) := sum_le_sum term
      _ = D * 2^(e*D) := by simp

theorem cube_le : ∀ k, 10 ≤ k → k*k*k ≤ 2^k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul hk hk]

/-- The scale M = ⌊√(n/ℓ)⌋ for ℓ = ⌊log₂ n⌋. -/
theorem scale (n : ℕ) (h : 10 ≤ Nat.log 2 n) :
    Nat.sqrt (n / Nat.log 2 n) * Nat.sqrt (n / Nat.log 2 n) * Nat.log 2 n ≤ n ∧
    n < (Nat.sqrt (n / Nat.log 2 n) + 1) * (Nat.sqrt (n / Nat.log 2 n) + 1) * Nat.log 2 n ∧
    2^Nat.log 2 n ≤ n ∧ n < 2^(Nat.log 2 n + 1) ∧
    Nat.log 2 n ≤ Nat.sqrt (n / Nat.log 2 n) := by
  generalize hl : Nat.log 2 n = ℓ at *
  generalize hM : Nat.sqrt (n / ℓ) = M
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at hl
    omega
  have lp : 0 < ℓ := by omega
  have f1 : M*M*ℓ ≤ n := by
    rw [← hM]
    exact (Nat.mul_le_mul_right ℓ (Nat.sqrt_le _)).trans (Nat.div_mul_le_self n ℓ)
  have f2 : n < (M+1)*(M+1)*ℓ := by
    rw [← hM]
    exact (Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_sqrt _)
  have f3 : 2^ℓ ≤ n := by
    rw [← hl]
    exact Nat.pow_log_le_self 2 n0
  have f4 : n < 2^(ℓ+1) := by
    rw [← hl]
    exact Nat.lt_pow_succ_log_self (by norm_num) n
  refine ⟨f1,f2,f3,f4,?_⟩
  by_contra hlt
  have le : M + 1 ≤ ℓ := by omega
  have c := cube_le ℓ h
  have : (M+1)*(M+1)*ℓ ≤ ℓ*ℓ*ℓ := Nat.mul_le_mul_right _ (Nat.mul_le_mul le le)
  exact absurd (lt_of_lt_of_le f2 (this.trans (c.trans f3))) (lt_irrefl _)

theorem nb_le (x b : ℕ) (hb : 0 < b) : ((nb x b : ℕ) : ℚ) ≤ (x + b - 1)/b := by
  unfold nb
  calc
    (((x + b - 1) / b : ℕ) : ℚ) ≤ ((x + b - 1 : ℕ) : ℚ) / (b : ℚ) := Nat.cast_div_le
    _ = (x + b - 1)/b := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl

/-- Blocks of b octets. -/
theorem blocks (n b : ℕ) (hb : 0 < b) : ((nb (nb n 8) b : ℕ) : ℚ) ≤ n/(8*b) + 2 := by
  have bq : (0:ℚ) < b := by exact_mod_cast hb
  have h8 : ((nb n 8 : ℕ) : ℚ) ≤ (n + 7)/8 := by
    have h := nb_le n 8 (by norm_num)
    norm_num at h
    linarith
  have h := nb_le (nb n 8) b hb
  have e : (n:ℚ)/(8*b) + 2 = ((n:ℚ)/8 + 2*b)/b := by
    field_simp
    ring
  rw [e]
  apply h.trans
  apply div_le_div_of_nonneg_right _ bq.le
  have b1 : (1:ℚ) ≤ b := by exact_mod_cast hb
  linarith

/-- A rectangle of normalized powers with its binary cut ξ and ternary slope μ. -/
structure Leaf where
  x₁ : ℚ
  x₂ : ℚ
  q₁ : ℚ
  q₂ : ℚ
  ξ : ℚ
  μ : ℚ

/-- Normalized number of blocks available on the rectangle. -/
def kap (L : Leaf) : ℚ := L.x₁ * (3*L.ξ - L.q₂*(1-L.μ))

/-- The finite inequalities for one rectangle. -/
def Good (δ C : ℚ) (Λ G : ℕ) (L : Leaf) : Prop :=
  0 < L.x₁ ∧ 0 < L.ξ ∧ L.ξ ≤ L.q₁ ∧ 0 ≤ L.μ ∧ L.μ < 1 ∧ 0 < kap L ∧
  L.ξ*(1/2 + 3/4*(kap L)⁻¹)*(1+δ)^4 ≤ C ∧
  (1+L.μ)*L.x₂*(1/2 + (kap L)⁻¹)*(1+δ)^4 ≤ C ∧
  3*kap L + 4 ≤ δ*kap L*Λ ∧ 288*(L.x₂+L.ξ+1)^2 ≤ 2^G ∧ 17 + (G:ℚ) ≤ 2*δ*Λ ∧
  4 ≤ δ*L.ξ*Λ ∧ 4 ≤ δ*L.x₂*Λ

instance (δ C : ℚ) (Λ G : ℕ) (L : Leaf) : Decidable (Good δ C Λ G L) := by
  unfold Good
  infer_instance

set_option maxHeartbeats 1600000 in
/-- **One rectangle.** -/
theorem leaf_bound (δ C : ℚ) (Λ G : ℕ) (L : Leaf) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (good : Good δ C Λ G L) (hΛ : 10 ≤ Λ) (n t r : ℕ) (hn : Λ ≤ Nat.log 2 n)
    (hP1 : L.x₁ * (Nat.sqrt (n / Nat.log 2 n) : ℚ) ≤ 3^t)
    (hP2 : (3:ℚ)^t ≤ L.x₂ * Nat.sqrt (n / Nat.log 2 n))
    (hQ1 : L.q₁ * (Nat.sqrt (n / Nat.log 2 n) : ℚ) ≤ 2^r)
    (hQ2 : (2:ℚ)^r ≤ L.q₂ * Nat.sqrt (n / Nat.log 2 n)) :
    ∃ s E : ℕ, (∃ D : Fin s → MOD6 n, ComputesAND D) ∧ s ≤ 2^E ∧
      (E : ℚ) ≤ C * Nat.sqrt (n / Nat.log 2 n) * Nat.log 2 n := by
  obtain ⟨hx1,hξ,hξq,hμ0,hμ1,hκ,hbin,hter,T1,T2,T3,T4,T5⟩ := good
  obtain ⟨F1,F2,F3,F4,F5⟩ := scale n (hΛ.trans hn)
  generalize Nat.log 2 n = ℓ at *
  generalize Nat.sqrt (n / ℓ) = M at *
  obtain ⟨x₁,x₂,q₁,q₂,ξ,μ⟩ := L
  simp only at hx1 hξ hξq hμ0 hμ1 hbin hter T2 T4 T5 hP1 hP2 hQ1 hQ2
  generalize hκe : kap ⟨x₁,x₂,q₁,q₂,ξ,μ⟩ = κ at *
  have κdef : κ = x₁*(3*ξ - q₂*(1-μ)) := by rw [← hκe]; rfl
  set ι := κ⁻¹ with hι
  have ιpos : 0 < ι := inv_pos.mpr hκ
  have κι : κ * ι = 1 := mul_inv_cancel₀ hκ.ne'
  -- sizes of the scale
  have ΛM : (Λ:ℚ) ≤ M := by exact_mod_cast hn.trans F5
  have Λℓ : (Λ:ℚ) ≤ ℓ := by exact_mod_cast hn
  have Λ10 : (10:ℚ) ≤ Λ := by exact_mod_cast hΛ
  have M1 : (1:ℚ) ≤ M := by linarith
  have Mp : (0:ℚ) < M := by linarith
  have ℓp : (0:ℚ) < ℓ := by linarith
  have x2p : 0 < x₂ := by
    have : (0:ℚ) < 3^t := by positivity
    by_contra hneg
    have : x₂ * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) Mp.le
    linarith
  have Pp : (0:ℚ) < 3^t := by positivity
  have δξM : 4 ≤ δ*ξ*M := T4.trans (mul_le_mul_of_nonneg_left ΛM (by positivity))
  have δxM : 4 ≤ δ*x₂*M := T5.trans (mul_le_mul_of_nonneg_left ΛM (by positivity))
  have δℓ : 17 + (G:ℚ) ≤ 2*δ*ℓ := T3.trans (mul_le_mul_of_nonneg_left Λℓ (by positivity))
  -- the parameters
  have ha1 : ξ*M ≤ (⌈ξ*M⌉₊ : ℚ) := Nat.le_ceil _
  have ha2 : (⌈ξ*M⌉₊ : ℚ) < ξ*M + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu1 : (⌊μ*3^t⌋₊ : ℚ) ≤ μ*3^t := Nat.floor_le (by positivity)
  have hu2 : μ*3^t < (⌊μ*3^t⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one _
  have hb1 : (1+δ)*ℓ*ι/8 ≤ (⌈(1+δ)*ℓ*ι/8⌉₊ : ℚ) := Nat.le_ceil _
  have hb2 : (⌈(1+δ)*ℓ*ι/8⌉₊ : ℚ) < (1+δ)*ℓ*ι/8 + 1 := Nat.ceil_lt_add_one (by positivity)
  have apos : 0 < ⌈ξ*M⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have bpos : 0 < ⌈(1+δ)*ℓ*ι/8⌉₊ := Nat.ceil_pos.mpr (by positivity)
  generalize ⌈ξ*M⌉₊ = a at *
  generalize ⌈(1+δ)*ℓ*ι/8⌉₊ = b at *
  have haQ : a ≤ 2^r := by
    have h : (a:ℚ) < 2^r + 1 := by linarith [mul_le_mul_of_nonneg_right hξq Mp.le]
    have h' : ((a:ℕ):ℚ) < ((2^r + 1 : ℕ) : ℚ) := by push_cast; exact h
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp h')
  have huP : ⌊μ*3^t⌋₊ < 3^t := by
    have h : (⌊μ*3^t⌋₊ : ℚ) < 3^t := by linarith [mul_lt_of_lt_one_left Pp hμ1]
    have h' : ((⌊μ*3^t⌋₊ : ℕ) : ℚ) < ((3^t : ℕ) : ℚ) := by push_cast; exact h
    exact Nat.cast_lt.mp h'
  generalize ⌊μ*3^t⌋₊ = u at *
  -- the room
  have aq : (0:ℚ) < a := by exact_mod_cast apos
  have bq : (1:ℚ) ≤ b := by exact_mod_cast bpos
  have wpos : 0 < 3*ξ - q₂*(1-μ) := by
    by_contra hneg
    have : x₁*(3*ξ - q₂*(1-μ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx1.le (not_lt.mp hneg)
    rw [κdef] at hκ
    linarith
  have hm := blocks n b bpos
  generalize hmm : nb (nb n 8) b = m at *
  obtain ⟨v,hv⟩ : ∃ v, v + u + 1 = 3^t := ⟨3^t - 1 - u,by omega⟩
  have hvq : (v:ℚ) + u + 1 = 3^t := by exact_mod_cast hv
  have nlt : (n:ℚ) < (M+1)*(M+1)*ℓ := by exact_mod_cast F2
  have X : (n:ℚ)/(8*b) < (M+1)*(M+1)*κ/(1+δ) := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (M+1)*(M+1)*κ/(1+δ)*(8*b) = (M+1)*(M+1)*(κ*(8*b/(1+δ))) := by
      field_simp
      ring
    rw [h1]
    have h2 : ℓ*ι ≤ 8*b/(1+δ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : (ℓ:ℚ) ≤ κ*(8*b/(1+δ)) := by
      calc
        (ℓ:ℚ) = κ*(ℓ*ι) := by rw [mul_comm (ℓ:ℚ),← mul_assoc,κι,one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hκ.le
    calc
      (n:ℚ) < (M+1)*(M+1)*ℓ := nlt
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have Y : (M+1)*(M+1)*κ/(1+δ) + 2 ≤ κ*M*M := by
    rw [div_add' _ _ _ (by positivity : (1+δ) ≠ 0),div_le_iff₀ (by positivity)]
    have s1 : (3*κ+4)*M ≤ δ*κ*M*M := by
      have := mul_le_mul_of_nonneg_right (T1.trans (mul_le_mul_of_nonneg_left ΛM (by positivity)))
        Mp.le
      linarith
    have s2 : κ ≤ κ*M := le_mul_of_one_le_right hκ.le M1
    linarith
  have room : m + 2^r * (3^t - 1 - u) < 3^(t+1) * a := by
    have e : 3^t - 1 - u = v := by omega
    rw [e]
    have goal : ((m + 2^r*v : ℕ) : ℚ) < ((3^(t+1)*a : ℕ) : ℚ) := by
      push_cast
      have v1 : (v:ℚ) ≤ 3^t*(1-μ) := by linarith
      have v2 : (2:ℚ)^r*v ≤ q₂*M*(3^t*(1-μ)) :=
        mul_le_mul hQ2 v1 (by positivity) (le_trans (by positivity) hQ2)
      have p1 : κ*M*M ≤ 3^t*M*(3*ξ - q₂*(1-μ)) := by
        rw [κdef]
        have := mul_le_mul_of_nonneg_right hP1 (mul_nonneg Mp.le wpos.le)
        linarith
      have p2 : (3:ℚ)^t*(ξ*M) ≤ 3^t*a := mul_le_mul_of_nonneg_left ha1 Pp.le
      rw [pow_succ]
      linarith
    exact Nat.cast_lt.mp goal
  obtain ⟨s,hs,D,hD⟩ := SimulDigit.circuits n b r t a u bpos apos haQ huP (hmm ▸ room)
  rw [hmm] at hs
  -- the common logarithm g
  obtain ⟨g,hg1,hg2⟩ : ∃ g, ℓ + G ≤ 2*g ∧ 2*g ≤ ℓ + G + 1 := ⟨(ℓ+G+1)/2,by omega,by omega⟩
  have Kb : ∀ z : ℚ, 0 ≤ z → z ≤ (x₂+ξ+1)*M → 12*z < 2^g := by
    intro z z0 hz
    have K0 : 0 < x₂+ξ+1 := by positivity
    have sq : (12*z)^2 < ((2:ℚ)^g)^2 := by
      have n1 : (M:ℚ)*M ≤ n := by
        have : ((M*M*ℓ : ℕ) : ℚ) ≤ n := by exact_mod_cast F1
        push_cast at this
        have : (M:ℚ)*M ≤ M*M*ℓ := le_mul_of_one_le_right (by positivity) (by linarith)
        linarith
      have n2 : (n:ℚ) < 2*2^ℓ := by
        have : ((n:ℕ):ℚ) < ((2^(ℓ+1) : ℕ) : ℚ) := by exact_mod_cast F4
        push_cast at this
        rw [pow_succ] at this
        linarith
      have e : ((2:ℚ)^g)^2 = 2^(2*g) := by rw [← pow_mul,Nat.mul_comm]
      have big : (2:ℚ)^G * 2^ℓ ≤ 2^(2*g) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [e]
      have z2 : z^2 ≤ ((x₂+ξ+1)*M)^2 := pow_le_pow_left₀ z0 hz 2
      have c1 : ((x₂+ξ+1)*M)^2 = (x₂+ξ+1)^2*(M*M) := by ring
      have c2 : (x₂+ξ+1)^2*(M*M) ≤ (x₂+ξ+1)^2*n := mul_le_mul_of_nonneg_left n1 (by positivity)
      have c3 : 288*(x₂+ξ+1)^2*2^ℓ ≤ (2:ℚ)^G*2^ℓ := mul_le_mul_of_nonneg_right T2 (by positivity)
      have c4 : (x₂+ξ+1)^2*n < (x₂+ξ+1)^2*(2*2^ℓ) := mul_lt_mul_of_pos_left n2 (by positivity)
      have c5 : (12*z)^2 = 144*z^2 := by ring
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) sq
  have bigP : 12 * 3^t ≤ 2^g := by
    have h := Kb (3^t) Pp.le (hP2.trans (mul_le_mul_of_nonneg_right (by linarith) Mp.le))
    have h' : ((12*3^t : ℕ) : ℚ) < ((2^g : ℕ) : ℚ) := by push_cast; exact h
    exact (Nat.cast_lt.mp h').le
  have biga : 12 * a ≤ 2^g := by
    have h := Kb a aq.le (by linarith [mul_pos x2p Mp])
    have h' : ((12*a : ℕ) : ℚ) < ((2^g : ℕ) : ℚ) := by push_cast; exact h
    exact (Nat.cast_lt.mp h').le
  -- the two channels
  have mlt : m < 3^(t+1)*a := by omega
  have e3 : 3^(t+1) = 3*3^t := by rw [pow_succ,Nat.mul_comm]
  have Dd : u + 3^t + 1 ≤ 2*3^t := by omega
  have Dp : 3^t ≤ u + 3^t + 1 := by omega
  have r2 : 3*m ≤ a*2^g := by
    have : a*(12*3^t) ≤ a*2^g := Nat.mul_le_mul_left a bigP
    have e : a*(12*3^t) = 4*(3^(t+1)*a) := by rw [e3]; ring
    omega
  have r3 : 3*m ≤ (u+3^t+1)*2^g := by
    have h1 : 3^t*(12*a) ≤ (u+3^t+1)*2^g := Nat.mul_le_mul Dp biga
    have e : 3^t*(12*a) = 4*(3^(t+1)*a) := by rw [e3]; ring
    omega
  have S2 : ∑ j ∈ range a, m.choose j * 63^(b*j) ≤ a * 2^((6*b+g)*a) := by
    refine le_trans (sum_le_sum fun j _ => ?_)
      (channel m (2^(6*b)) a (6*b+g) apos (by omega) ?_)
    · apply Nat.mul_le_mul_left
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) b) j
    · rw [pow_add]
      calc
        3*2^(6*b)*m = 2^(6*b)*(3*m) := by ring
        _ ≤ 2^(6*b)*(a*2^g) := Nat.mul_le_mul_left _ r2
        _ = a*(2^(6*b)*2^g) := by ring
  have S3 : ∑ j ∈ range (u+3^t+1), m.choose j * 2^(8*b*j) ≤
      (u+3^t+1) * 2^((8*b+g)*(u+3^t+1)) := by
    refine le_trans (sum_le_sum fun j _ => ?_)
      (channel m (2^(8*b)) (u+3^t+1) (8*b+g) (by omega) (by omega) ?_)
    · rw [pow_mul]
    · rw [pow_add]
      calc
        3*2^(8*b)*m = 2^(8*b)*(3*m) := by ring
        _ ≤ 2^(8*b)*((u+3^t+1)*2^g) := Nat.mul_le_mul_left _ r3
        _ = (u+3^t+1)*(2^(8*b)*2^g) := by ring
  refine ⟨s,g + max ((6*b+g)*a) ((8*b+g)*(u+3^t+1)),⟨D,hD⟩,?_,?_⟩
  · apply hs.trans
    unfold Octet.cost
    have m2 : 2^((6*b+g)*a) ≤ 2^(max ((6*b+g)*a) ((8*b+g)*(u+3^t+1))) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have m3 : 2^((8*b+g)*(u+3^t+1)) ≤ 2^(max ((6*b+g)*a) ((8*b+g)*(u+3^t+1))) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    rw [pow_add]
    generalize 2^(max ((6*b+g)*a) ((8*b+g)*(u+3^t+1))) = Z at *
    calc
      3 * (∑ j ∈ range a, m.choose j * 63^(b*j) +
          ∑ j ∈ range (u+3^t+1), m.choose j * 2^(8*b*j))
          ≤ 3 * (a*Z + (u+3^t+1)*Z) :=
        Nat.mul_le_mul_left 3 (Nat.add_le_add (S2.trans (Nat.mul_le_mul_left a m2))
          (S3.trans (Nat.mul_le_mul_left _ m3)))
      _ = (3*(a + (u+3^t+1)))*Z := by ring
      _ ≤ 2^g*Z := Nat.mul_le_mul_right Z (by omega)
  · -- the exponent
    have gq : (g:ℚ) ≤ (ℓ+G+1)/2 := by
      have : ((2*g : ℕ) : ℚ) ≤ ((ℓ+G+1 : ℕ) : ℚ) := by exact_mod_cast hg2
      push_cast at this
      linarith
    have g2 : (g:ℚ) ≤ 2*ℓ := by linarith [mul_le_mul_of_nonneg_right hδ1 ℓp.le]
    have bub : (b:ℚ) ≤ (1+δ)*ℓ*ι/8 + 1 := hb2.le
    have d3 : (1:ℚ) ≤ (1+δ)^3 := one_le_pow₀ (by linarith)
    have hk : 0 ≤ (1+δ)^4 - (1+δ)^3 - δ := by
      have h0 : 0 ≤ δ*((1+δ)^3 - 1) := mul_nonneg hδ.le (by linarith)
      have h1 : (1+δ)^4 - (1+δ)^3 - δ = δ*((1+δ)^3 - 1) := by ring
      rw [h1]
      exact h0
    have Mℓ : (0:ℚ) ≤ M*ℓ := by positivity
    push_cast
    rw [← max_add_add_left,max_le_iff]
    constructor
    · set W := ξ*(1/2 + 3/4*ι)*(M*ℓ) with hW
      have W0 : 0 ≤ W := by positivity
      have hA : (a:ℚ) ≤ (1+δ)*(ξ*M) := by linarith
      have hB : (6*b + g : ℚ) ≤ (1+δ)^2*(ℓ*(1/2 + 3/4*ι)) := by
        have i0 : 0 ≤ 3/4*ι*δ*(1+δ)*ℓ := by positivity
        have i1 : 0 ≤ δ^2*ℓ := by positivity
        linarith
      have prod : (6*b+g : ℚ)*a ≤ (1+δ)^3*W := by
        calc
          (6*b+g : ℚ)*a ≤ ((1+δ)^2*(ℓ*(1/2 + 3/4*ι)))*((1+δ)*(ξ*M)) :=
            mul_le_mul hB hA aq.le (by positivity)
          _ = (1+δ)^3*W := by rw [hW]; ring
      have hG : (g:ℚ) ≤ δ*W := by
        have w1 : ξ*(1/2)*(M*ℓ) ≤ W := by
          rw [hW]
          apply mul_le_mul_of_nonneg_right _ Mℓ
          apply mul_le_mul_of_nonneg_left _ hξ.le
          linarith [mul_pos (by norm_num : (0:ℚ) < 3/4) ιpos]
        have w2 : 2*ℓ ≤ δ*(ξ*(1/2)*(M*ℓ)) := by
          have := mul_le_mul_of_nonneg_right δξM ℓp.le
          linarith
        have := mul_le_mul_of_nonneg_left w1 hδ.le
        linarith
      have fin : (1+δ)^4*W ≤ C*M*ℓ := by
        have := mul_le_mul_of_nonneg_right hbin Mℓ
        calc
          (1+δ)^4*W = ξ*(1/2 + 3/4*ι)*(1+δ)^4*(M*ℓ) := by rw [hW]; ring
          _ ≤ C*(M*ℓ) := this
          _ = C*M*ℓ := by ring
      linarith [mul_nonneg hk W0]
    · set W := (1+μ)*x₂*(1/2 + ι)*(M*ℓ) with hW
      have W0 : 0 ≤ W := by positivity
      have uq : ((u:ℚ) + 3^t + 1) ≤ (1+δ)*((1+μ)*x₂*M) := by
        have h1 : (u:ℚ) + 3^t + 1 ≤ (1+μ)*3^t + 1 := by linarith
        have h2 : (1+μ)*3^t ≤ (1+μ)*(x₂*M) := mul_le_mul_of_nonneg_left hP2 (by linarith)
        have h3 : 1 ≤ δ*((1+μ)*x₂*M) := by
          linarith [mul_nonneg hμ0 (mul_nonneg hδ.le (mul_nonneg x2p.le Mp.le))]
        linarith
      have hB : (8*b + g : ℚ) ≤ (1+δ)^2*(ℓ*(1/2 + ι)) := by
        have i0 : 0 ≤ ι*δ*(1+δ)*ℓ := by positivity
        have i1 : 0 ≤ δ^2*ℓ := by positivity
        linarith
      have prod : (8*b+g : ℚ)*(u+3^t+1) ≤ (1+δ)^3*W := by
        calc
          (8*b+g : ℚ)*(u+3^t+1) ≤ ((1+δ)^2*(ℓ*(1/2 + ι)))*((1+δ)*((1+μ)*x₂*M)) :=
            mul_le_mul hB uq (by positivity) (by positivity)
          _ = (1+δ)^3*W := by rw [hW]; ring
      have hG : (g:ℚ) ≤ δ*W := by
        have w1 : x₂*(1/2)*(M*ℓ) ≤ W := by
          rw [hW]
          apply mul_le_mul_of_nonneg_right _ Mℓ
          have a1 : x₂*(1/2) ≤ x₂*(1/2 + ι) := mul_le_mul_of_nonneg_left (by linarith) x2p.le
          have a2 : x₂*(1/2 + ι) ≤ (1+μ)*x₂*(1/2 + ι) := by
            have : 0 ≤ μ*(x₂*(1/2 + ι)) := by positivity
            linarith
          linarith
        have w2 : 2*ℓ ≤ δ*(x₂*(1/2)*(M*ℓ)) := by
          have := mul_le_mul_of_nonneg_right δxM ℓp.le
          linarith
        have := mul_le_mul_of_nonneg_left w1 hδ.le
        linarith
      have fin : (1+δ)^4*W ≤ C*M*ℓ := by
        have := mul_le_mul_of_nonneg_right hter Mℓ
        calc
          (1+δ)^4*W = (1+μ)*x₂*(1/2 + ι)*(1+δ)^4*(M*ℓ) := by rw [hW]; ring
          _ ≤ C*(M*ℓ) := this
          _ = C*M*ℓ := by ring
      linarith [mul_nonneg hk W0]
end CC2.Direct.OctetBound
