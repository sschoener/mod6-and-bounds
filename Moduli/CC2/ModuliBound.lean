import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Active
import CC2.CompositeChannels
import CC2.Cover
import CC2.Degree
import CC2.GateBound
import CC2.Model
import CC2.ModuliGrowth
import CC2.ModuliRounds
import CC2.ModuliRows
import CC2.ModuliShift
import CC2.Subexp
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
open CC2.GateBound CC2.GateBound.Growth.Intervals
variable {μ ρ α n t s a a₂ k d c e S S₂ d₁ d₂ : ℕ} {K : Type} [Field K] [Fintype Kˣ]

/-- The binary channel: a sum of tables of one form modulo μ per row. -/
def pSum (W : Fin s → Fin n → ZMod μ) (p : Fin s → ZMod μ → Bit) (x : Cube n) : Bit :=
  ∑ i, p i (dot (W i) x)

omit [Fintype Kˣ] in
/-- **Parity contradiction.** No cube with Ψ ≠ 0 throughout can have 2^α silent switches in
every row. -/
theorem impossible [NeZero μ] (hm : 2^α * ρ = μ) (hρ : ρ ∣ μ)
    (W : Fin s → Fin n → ZMod μ) (p : Fin s → ZMod μ → Bit) (Ψ : (Fin s → ZMod μ) → K)
    (iso : ∀ x, (pSum W p x = 0 ∧ Ψ (reading W x) ≠ 0) ↔ x = origin n)
    {f : Cube t → Cube n} (hf : Face f) (ht : 0 < t)
    (hz : ∀ x, Ψ (reading W (f x)) ≠ 0)
    (hs : ∀ i, 2^α ≤ silent (fun j => ZMod.castHom hρ (ZMod ρ) (W i j)) f) : False := by
  choose U hu using fun i => tied_linear hf.tied (W i)
  have hc : ∑ x, pSum W p (f x) = 0 := by
    unfold pSum
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    obtain ⟨T,hT,hmem⟩ := silent_spec (fun j => ZMod.castHom hρ (ZMod ρ) (W i j)) f
    have hcan := cancel hm (U i) (p i) 0 T (hT ▸ hs i) (by
      intro j hj
      have h0 := hmem j hj
      have h1 : dot (fun l => ZMod.castHom hρ (ZMod ρ) (W i l)) (f (single j)) =
          ZMod.castHom hρ (ZMod ρ) (U i j) := by
        have hd := Composite.dot_hom (ZMod.castHom hρ (ZMod ρ)) (W i) (f (single j))
        rw [show (fun l => ZMod.castHom hρ (ZMod ρ) (W i l)) =
          (ZMod.castHom hρ (ZMod ρ)) ∘ W i from rfl, hd, hu]
        congr 1
        simp [dot, single]
      rw [h1] at h0
      exact (cast_eq_zero_iff hρ _).mp h0)
    simp only [hu]
    simpa [dot] using hcan
  have he (x) : pSum W p (f x) = 1 - (if x = origin t then 1 else 0) := by
    by_cases h : x = origin t
    · subst x
      simpa [hf.tied.zero] using ((iso (origin n)).mpr rfl).1
    simp only [h,if_false,sub_zero]
    apply (show ∀ z : Bit, z ≠ 0 → z = 1 by decide)
    exact fun e => h (hf.detects _ ((iso _).mp ⟨e,hz x⟩))
  have hzero : (Fintype.card (Cube t) : Bit) = 0 := by
    rw [CharP.cast_eq_zero_iff Bit 2]
    simp [Cube,Fintype.card_fun,dvd_pow_self _ ht.ne']
  simp_rw [he] at hc
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hzero,zero_mul,
    sum_ite_eq',mem_univ,if_true,zero_sub,neg_eq_zero,one_ne_zero] at hc

/-- **Finite gate bound.** Let μ = 2^α·ρ and let K have c nonzero elements. Suppose the top
condition Ψ has S ≤ 2ᵃ frequencies and degree d₁ along every family of forms, and the test of
divisibility by ρ of one form has S₂ ≤ 2^a₂ frequencies and degree d₂. For every number of rounds
k, every d ≥ 2 and every weight e ≥ c·a + d₁ the length n is bounded as stated. -/
theorem finite_bound [NeZero μ] [NeZero ρ] (hm : 2^α * ρ = μ) (hρ : ρ ∣ μ)
    (hc : Fintype.card Kˣ = c) (he : c*a+d₁ ≤ e) (hd : 2 ≤ d)
    (W : Fin s → Fin n → ZMod μ) (p : Fin s → ZMod μ → Bit) (Ψ : (Fin s → ZMod μ) → K)
    (hΨ : Spread S d₁ Ψ)
    (check : ∀ (w : ℕ) (b : Fin w → ZMod μ), Expansion S₂ d₂
      (fun y : Cube w => if ZMod.castHom hρ (ZMod ρ) (dot b y) = 0 then (1:K) else 0))
    (iso : ∀ x, (pSum W p x = 0 ∧ Ψ (reading W x) ≠ 0) ↔ x = origin n)
    (hs : S ≤ 2^a) (hs₂ : S₂ ≤ 2^a₂) (k : ℕ) :
    n < used c e d k + 2^α*(2*c*(e*(2^k*2^(2^α)))+1) +
      2*c*(c*a₂+d₂)*(2^α*2^α)*((((ρ-1)*d+ρ)^k*(s*d^(2^α-1)))/(ρ*d)^k) := by
  by_contra! hroom
  have pos : 0 < (ρ*d)^k := by
    have := NeZero.pos ρ
    positivity
  have hN1 : 1 ≤ 2^α := Nat.one_le_two_pow
  generalize hN : 2^α = N at hroom hN1
  generalize hX : (((ρ-1)*d+ρ)^k*(s*d^(N-1)))/(ρ*d)^k = X at hroom
  let z := 2*c*(e*(2^k*2^N)) + 1 + 2*c*(c*a₂+d₂)*N*X
  have space : used c e d k + N*z ≤ n := by
    have : N*z = N*(2*c*(e*(2^k*2^N))+1) + 2*c*(c*a₂+d₂)*(N*N)*X := by unfold z; ring
    omega
  have ht := pad_tied space
  choose W' hW' using fun i => tied_linear ht (W i)
  have hi : ∀ x : Cube (used c e d k + N*z),
      (pSum W' p x = 0 ∧ Ψ (reading W' x) ≠ 0) ↔ x = origin _ := by
    intro x
    have h1 : pSum W' p x = pSum W p (pad space x) := by simp [pSum,hW']
    have h2 : reading W' x = reading W (pad space x) := by funext i; simp [reading,hW']
    rw [h1,h2,iso,← ht.zero,(pad_inj space).eq_iff]
  have hr (b : ℕ) (hb : (ρ*d)^k*b ≤ ((ρ-1)*d+ρ)^k*(s*d^(N-1))) :
      2*c*((c*a+d₁)*(2^k*2^N) + (c*a₂+d₂)*(N*b)) < z := by
    have hh := (Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_comm b _).le.trans hb)
    rw [hX] at hh
    have e1 : (c*a+d₁)*(2^k*2^N) ≤ e*(2^k*2^N) := Nat.mul_le_mul_right _ he
    have e2 : (c*a₂+d₂)*(N*b) ≤ (c*a₂+d₂)*(N*X) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    have e3 := Nat.mul_le_mul_left (2*c) (Nat.add_le_add e1 e2)
    have e4 : 2*c*(e*(2^k*2^N) + (c*a₂+d₂)*(N*X)) =
        2*c*(e*(2^k*2^N)) + 2*c*(c*a₂+d₂)*N*X := by ring
    unfold z
    omega
  subst hN
  obtain ⟨f,hf,hz,hsil⟩ := finish hc he hd (ZMod.castHom hρ (ZMod ρ)) W' Ψ hΨ (check _)
    ((hi _).mpr rfl).2 hs hs₂ hr
  exact impossible hm hρ W' p Ψ hi hf (by omega) hz hsil
end CC2.Moduli
end
