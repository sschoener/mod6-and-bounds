import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Degree
import CC2.Fourier
import CC2.GateBound
import CC2.Goal
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliField
import CC2.ModuliPrimePower
import CC2.ModuliSharp
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
open CC2.GateBound
variable {p n s : ℕ} {K : Type} [Field K]
variable {R : Finset K} {a : ℕ} {f : Cube n → K}

/-- **A multiple of the indicator of the origin.** A function with a frequencies with factors in
R that is nonzero exactly at the origin has |R|ⁿ ≤ (|R|−1)ⁿ·a. -/
theorem thin_delta (h1 : (1:K) ∈ R) (h0 : (0:K) ∉ R) (hmul : ∀ x ∈ R, ∀ y ∈ R, x*y ∈ R)
    (hf : Thin R a f) (hiso : ∀ x, f x ≠ 0 ↔ x = origin n) :
    R.card ^ n ≤ (R.card - 1) ^ n * a := by
  have key := thin_bound (D := 0) h1 h0 hmul hf ((hiso _).mpr rfl) (fun g hg => by
    refine ⟨fun _ => true,fun h => ?_,?_⟩
    · have := congrFun h 0
      simp [origin] at this
    · by_contra hne
      have h := hg.detects _ ((hiso _).mp hne)
      have := congrFun h 0
      simp [origin] at this)
  simpa using key

theorem trit_cases : ∀ v : ZMod 3, v = 0 ∨ v * v = 1 := by decide
section Signs
variable (ω : Wave (ZMod 2) K)

theorem sign_sq (u : ZMod 2) : (ω.χ u : K) * (ω.χ u : K) = 1 := by
  have h : u + u = 0 := CharTwo.add_self_eq_zero u
  rw [← Units.val_mul,← ω.add,h,ω.zero,Units.val_one]

theorem sign_ne : (ω.χ 1 : K) ≠ 1 := by
  intro h
  have h1 : ω.χ 1 = ω.χ 0 := by rw [ω.zero]; exact Units.ext h
  exact one_ne_zero (ω.inj h1)

theorem sign_neg : (1:K) + (ω.χ 1 : K) = 0 := by
  have h := sign_sq ω 1
  have h2 : ((ω.χ 1 : K) - 1) * ((ω.χ 1 : K) + 1) = 0 := by ring_nf; rw [sq,h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) (sign_ne ω)
  · rw [add_comm]; exact h3

/-- A function of a bit is a constant plus a multiple of its sign. -/
theorem sign_table (t : ZMod 2 → K) (u : ZMod 2) :
    t u = (t 0 - ((ω.χ 1 : K) - 1)⁻¹ * (t 1 - t 0)) +
      ((ω.χ 1 : K) - 1)⁻¹ * (t 1 - t 0) * (ω.χ u : K) := by
  have hz : (ω.χ 1 : K) - 1 ≠ 0 := sub_ne_zero.mpr (sign_ne ω)
  rcases bit_cases u with rfl | rfl
  · rw [ω.zero,Units.val_one]; ring
  · field_simp
    ring

/-- The sign of a parity is a frequency. -/
theorem sign_dot (w : Fin n → ZMod 2) (x : Cube n) :
    (ω.χ (dot w x) : K) = tensor (fun j => (ω.χ (w j) : K)) x := by
  have h := ω.tensor_dot 1 w x
  simp only [one_mul] at h
  exact h

/-- **The square of a constant plus s signs.** It is a constant plus at most s(s+1)/2
frequencies. -/
theorem thin_square : ∀ (s : ℕ) (c : K) (e : Fin s → K) (w : Fin s → Fin n → ZMod 2),
    ∃ c₀ : K, Thin ω.roots ((s+1).choose 2)
      (fun x => (c + ∑ i, e i * (ω.χ (dot (w i) x) : K))^2 - c₀) := by
  intro s
  induction s with
  | zero =>
    intro c e w
    refine ⟨c^2,?_⟩
    have e0 : (fun x : Cube n => (c + ∑ i : Fin 0, e i * (ω.χ (dot (w i) x) : K))^2 - c^2) =
        fun _ => (0:K) := by
      funext x
      simp
    rw [e0]
    exact Thin.zero
  | succ s ih =>
    intro c e w
    obtain ⟨c₀,hc⟩ := ih c (fun i => e i.castSucc) (fun i => w i.castSucc)
    refine ⟨c₀ + e (Fin.last s)^2,?_⟩
    have hlin : Thin ω.roots (1 + s*1)
        (fun x => c + ∑ i : Fin s, e i.castSucc * (ω.χ (dot (w i.castSucc) x) : K)) := by
      have hsum := Thin.sum (univ : Finset (Fin s))
        (fun i x => e i.castSucc * (ω.χ (dot (w i.castSucc) x) : K))
        (fun i _ => by
          have h := Thin.atom (R := ω.roots) (fun j => (ω.χ (w i.castSucc j) : K))
            (fun j => ω.roots_mem _) (e i.castSucc)
          have e1 : (fun x : Cube n => e i.castSucc * (ω.χ (dot (w i.castSucc) x) : K)) =
              fun x => e i.castSucc * tensor (fun j => (ω.χ (w i.castSucc j) : K)) x := by
            funext x; rw [sign_dot]
          show Thin ω.roots 1 (fun x : Cube n => e i.castSucc * (ω.χ (dot (w i.castSucc) x) : K))
          rw [e1]; exact h)
      rw [Finset.card_univ,Fintype.card_fin] at hsum
      exact (Thin.const (n := n) ω.roots_one c).add hsum
    have hlast : Thin ω.roots 1
        (fun x : Cube n => 2 * e (Fin.last s) * (ω.χ (dot (w (Fin.last s)) x) : K)) := by
      have h := Thin.atom (R := ω.roots) (fun j => (ω.χ (w (Fin.last s) j) : K))
        (fun j => ω.roots_mem _) (2 * e (Fin.last s))
      have e1 : (fun x : Cube n => 2 * e (Fin.last s) * (ω.χ (dot (w (Fin.last s)) x) : K)) =
          fun x => 2 * e (Fin.last s) * tensor (fun j => (ω.χ (w (Fin.last s) j) : K)) x := by
        funext x; rw [sign_dot]
      rw [e1]; exact h
    have htot := hc.add (hlast.mul ω.roots_mul hlin)
    have hfun : (fun x : Cube n =>
        (c + ∑ i : Fin (s+1), e i * (ω.χ (dot (w i) x) : K))^2 - (c₀ + e (Fin.last s)^2)) =
        fun x => ((c + ∑ i : Fin s, e i.castSucc * (ω.χ (dot (w i.castSucc) x) : K))^2 - c₀) +
          (2 * e (Fin.last s) * (ω.χ (dot (w (Fin.last s)) x) : K)) *
            (c + ∑ i : Fin s, e i.castSucc * (ω.χ (dot (w i.castSucc) x) : K)) := by
      funext x
      rw [Fin.sum_univ_castSucc]
      have hsq := sign_sq ω (dot (w (Fin.last s)) x)
      generalize (ω.χ (dot (w (Fin.last s)) x) : K) = X at hsq
      generalize (∑ i : Fin s, e i.castSucc * (ω.χ (dot (w i.castSucc) x) : K)) = T
      have h2 : X^2 = 1 := by rw [sq]; exact hsq
      linear_combination (e (Fin.last s))^2 * h2
    rw [hfun]
    refine htot.mono ?_
    have hch : (s+2).choose 2 = (s+1) + (s+1).choose 2 := by
      rw [Nat.choose_succ_succ' (s+1) 1,Nat.choose_one_right]
    rw [hch]
    omega
end Signs
end CC2.Moduli
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
open CC2.GateBound
variable {p n s : ℕ} {K : Type} [Field K]
variable {R : Finset K} {a : ℕ} {f : Cube n → K}

/-- **The binary side.** Over a field of odd characteristic with a sign character, there is a
function with at most two frequencies that is nonzero exactly where a sum modulo 2 of tables of
parities vanishes. -/
theorem sign_thin (ω : Wave (ZMod 2) K) (h2 : (2:K) ≠ 0) {t : ℕ} (V : Fin t → Fin n → ZMod 2)
    (Q : Fin t → ZMod 2 → ZMod 2) :
    ∃ g : Cube n → K, Thin ω.roots 2 g ∧ ∀ x, g x ≠ 0 ↔ (∑ j, Q j (dot (V j) x)) = 0 := by
  let A : Fin n → ZMod 2 := fun k => ∑ j, (Q j 1 - Q j 0) * V j k
  let c : ZMod 2 := ∑ j, Q j 0
  have haff (x : Cube n) : (∑ j, Q j (dot (V j) x)) = c + dot A x := by
    have h1 (j : Fin t) : Q j (dot (V j) x) = Q j 0 + (Q j 1 - Q j 0) * dot (V j) x := by
      rcases bit_cases (dot (V j) x) with h | h
      · rw [h]; ring
      · rw [h]; ring
    have h3 : dot A x = ∑ j, (Q j 1 - Q j 0) * dot (V j) x := by
      unfold dot
      simp only [A,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rfl
      · simp
    rw [h3,Finset.sum_congr rfl fun j _ => h1 j,Finset.sum_add_distrib]
  have hatom := Thin.atom (R := ω.roots) (fun k => (ω.χ (A k) : K)) (fun k => ω.roots_mem _)
    (ω.χ c : K)
  have hthin := (Thin.const (n := n) ω.roots_one (1:K)).add hatom
  refine ⟨_,hthin,fun x => ?_⟩
  rw [haff x,← sign_dot,← Units.val_mul,← ω.add]
  rcases bit_cases (c + dot A x) with h | h
  · rw [h,ω.zero,Units.val_one]
    have e : (1:K) + 1 = 2 := by norm_num
    rw [e]
    exact ⟨fun _ => rfl,fun _ => h2⟩
  · rw [h,sign_neg ω]
    exact ⟨fun hh => absurd rfl hh,fun hh => absurd hh one_ne_zero⟩

/-- **Two channels of parities, prime p.** Let p be an odd prime. If a sum modulo p of s tables of
parities and a sum modulo 2 of tables of parities vanish together only at the origin, then
2ⁿ ≤ 2·(1+s)^(p−1). -/
theorem sign_two_channel [Fact p.Prime] (hp : p ≠ 2) {t : ℕ} (W : Fin s → Fin n → ZMod 2)
    (P : Fin s → ZMod 2 → ZMod p) (V : Fin t → Fin n → ZMod 2) (Q : Fin t → ZMod 2 → ZMod 2)
    (iso : ∀ x, ((∑ i, P i (dot (W i) x)) = 0 ∧ (∑ j, Q j (dot (V j) x)) = 0) ↔ x = origin n) :
    2^n ≤ 2 * (1+s)^(p-1) := by
  have hpp : p.Prime := Fact.out
  have hco : Nat.Coprime p 2 := (Nat.coprime_primes hpp Nat.prime_two).mpr hp
  obtain ⟨F,_,_,_,_,⟨ω⟩⟩ := exists_wave hco
  have h2 : (2:F) ≠ 0 := by
    intro h
    have h' : ((2:ℕ):F) = 0 := by exact_mod_cast h
    have hd := (CharP.cast_eq_zero_iff F p 2).mp h'
    exact hp ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hd)
  obtain ⟨f,hf,hfv⟩ := prime_thin ω W P
  obtain ⟨g,hg,hgv⟩ := sign_thin ω h2 V Q
  have key := thin_delta ω.roots_one ω.roots_zero ω.roots_mul (hf.mul ω.roots_mul hg)
    (fun x => by rw [mul_ne_zero_iff,hfv x,hgv x]; exact iso x)
  rw [ω.roots_card] at key
  have e : (1 + s*(2-1))^(p-1) * 2 = 2 * (1+s)^(p-1) := by
    rw [Nat.mul_one,Nat.mul_comm]
  rw [← e]
  simpa using key

/-- A field of characteristic 3 has 2 ≠ 0. -/
theorem three_field (F : Type) [Field F] [CharP F 3] : (2:F) ≠ 0 := by
  have h3 : (3:F) = 0 := by
    have h := CharP.cast_eq_zero F 3
    exact_mod_cast h
  intro h
  have h1 : (1:F) = 0 := by linear_combination h3 - h
  exact one_ne_zero h1

/-- **The ternary side, p = 3.** Over a field of characteristic 3 with a sign character, there
is a function with at most 1 + s(s+1)/2 frequencies that is nonzero exactly where a constant plus
a sum modulo 3 of s tables of parities vanishes. -/
theorem sign_square_const [CharP K 3] (ω : Wave (ZMod 2) K) (W : Fin s → Fin n → ZMod 2)
    (P : Fin s → ZMod 2 → ZMod 3) (c : ZMod 3) :
    ∃ f : Cube n → K, Thin ω.roots (1 + (s+1).choose 2) f ∧
      ∀ x, f x ≠ 0 ↔ c + (∑ i, P i (dot (W i) x)) = 0 := by
  let lift : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  -- the sum modulo 3 is a constant plus s signs
  have hS (x : Cube n) : lift (c + ∑ i, P i (dot (W i) x)) =
      (lift c + ∑ i, ((fun u => lift (P i u)) 0 - ((ω.χ 1 : K) - 1)⁻¹ *
        ((fun u => lift (P i u)) 1 - (fun u => lift (P i u)) 0))) +
      ∑ i, (((ω.χ 1 : K) - 1)⁻¹ * ((fun u => lift (P i u)) 1 - (fun u => lift (P i u)) 0)) *
        (ω.χ (dot (W i) x) : K) := by
    rw [map_add,map_sum,add_assoc,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => sign_table ω (fun u => lift (P i u)) _
  obtain ⟨c₀,hc⟩ := thin_square ω s
    (lift c + ∑ i, ((fun u => lift (P i u)) 0 - ((ω.χ 1 : K) - 1)⁻¹ *
      ((fun u => lift (P i u)) 1 - (fun u => lift (P i u)) 0)))
    (fun i => ((ω.χ 1 : K) - 1)⁻¹ * ((fun u => lift (P i u)) 1 - (fun u => lift (P i u)) 0)) W
  have hf := (Thin.const (n := n) ω.roots_one ((1:K) - c₀)).add
    ((Thin.const (n := n) ω.roots_one (-1:K)).mul ω.roots_mul hc)
  refine ⟨_,hf.mono (by omega),fun x => ?_⟩
  beta_reduce
  rw [← hS x]
  have e : ((1:K) - c₀) + (-1) * ((lift (c + ∑ i, P i (dot (W i) x)))^2 - c₀) =
      1 - (lift (c + ∑ i, P i (dot (W i) x)))^2 := by ring
  rw [e]
  generalize (c + ∑ i, P i (dot (W i) x)) = v
  rcases trit_cases v with h | h
  · rw [h,map_zero]
    simp
  · have hv : v ≠ 0 := by
      rintro rfl
      simp at h
    have hl : (lift v)^2 = 1 := by rw [sq,← map_mul,h,map_one]
    rw [hl,sub_self]
    exact ⟨fun hh => absurd rfl hh,fun hh => absurd hh hv⟩

/-- `sign_square_const` without the constant. -/
theorem sign_square_thin [CharP K 3] (ω : Wave (ZMod 2) K) (W : Fin s → Fin n → ZMod 2)
    (P : Fin s → ZMod 2 → ZMod 3) :
    ∃ f : Cube n → K, Thin ω.roots (1 + (s+1).choose 2) f ∧
      ∀ x, f x ≠ 0 ↔ (∑ i, P i (dot (W i) x)) = 0 := by
  obtain ⟨f,hf,h⟩ := sign_square_const ω W P 0
  exact ⟨f,hf,fun x => by rw [h x,zero_add]⟩

/-- **Two channels of parities, p = 3.** If a sum modulo 3 of s tables of parities and a sum
modulo 2 of tables of parities vanish together only at the origin, then 2ⁿ ≤ s² + s + 2. -/
theorem sign_two_channel_three {t : ℕ} (W : Fin s → Fin n → ZMod 2)
    (P : Fin s → ZMod 2 → ZMod 3) (V : Fin t → Fin n → ZMod 2) (Q : Fin t → ZMod 2 → ZMod 2)
    (iso : ∀ x, ((∑ i, P i (dot (W i) x)) = 0 ∧ (∑ j, Q j (dot (V j) x)) = 0) ↔ x = origin n) :
    2^n ≤ s^2 + s + 2 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F,_,_,_,_,⟨ω⟩⟩ := exists_wave (q := 3) (m₀ := 2) (by decide)
  obtain ⟨f,hf,hfv⟩ := sign_square_thin ω W P
  obtain ⟨g,hg,hgv⟩ := sign_thin ω (three_field F) V Q
  have key := thin_delta ω.roots_one ω.roots_zero ω.roots_mul (hf.mul ω.roots_mul hg)
    (fun x => by rw [mul_ne_zero_iff,hfv x,hgv x]; exact iso x)
  rw [ω.roots_card] at key
  have hch : 2 * (s+1).choose 2 = s^2 + s := by
    have hd : 2 ∣ (s+1) * s := by
      rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self s).two_dvd
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_div_cancel' hd]
    ring
  have hfin : (1 + (s+1).choose 2) * 2 = s^2 + s + 2 := by omega
  rw [← hfin]
  simpa using key

/-- **Top modulus 2p over MOD2 rows.** Let p be an odd prime. Every circuit for AND on n inputs
with top modulus 2p and s rows modulo 2 satisfies 2ⁿ ≤ 2·(1+s)^(p−1). -/
theorem two_p_over_mod2 [Fact p.Prime] (hp : p ≠ 2) {M : ℕ} (hM : p * 2 = M)
    (C : Fin s → Row M 2 n) (hC : Computes C) : 2^n ≤ 2 * (1+s)^(p-1) := by
  subst hM
  have hpp : p.Prime := Fact.out
  have hAB : Nat.Coprime p 2 := (Nat.coprime_primes hpp Nat.prime_two).mpr hp
  have hA : p ∣ p * 2 := Dvd.intro _ rfl
  have hB : 2 ∣ p * 2 := Dvd.intro_left _ rfl
  refine sign_two_channel hp (fun i => (C i).wire)
    (fun i z => ZMod.castHom hA (ZMod p) ((C i).table ((∑ j, (C i).wire j) - z))
      - ZMod.castHom hA (ZMod p) ((C i).table (∑ j, (C i).wire j)))
    (fun i => (C i).wire)
    (fun i z => ZMod.castHom hB (ZMod 2) ((C i).table ((∑ j, (C i).wire j) - z))
      - ZMod.castHom hB (ZMod 2) ((C i).table (∑ j, (C i).wire j)))
    (fun x => ?_)
  beta_reduce
  rw [shifted_sum (ZMod.castHom hA (ZMod p)) C x,shifted_sum (ZMod.castHom hB (ZMod 2)) C x,
    crt_zero hAB hA hB,score_zero C hC]

/-- **MOD6 over MOD2 rows.** Every circuit with a MOD6 output gate over s rows modulo 2 that
computes AND on n inputs satisfies 2ⁿ ≤ s² + s + 2. -/
theorem mod6_over_mod2_rows (C : Fin s → Row (3*2) 2 n) (hC : Computes C) :
    2^n ≤ s^2 + s + 2 := by
  have hAB : Nat.Coprime 3 2 := by decide
  have hA : 3 ∣ 3 * 2 := Dvd.intro _ rfl
  have hB : 2 ∣ 3 * 2 := Dvd.intro_left _ rfl
  refine sign_two_channel_three (fun i => (C i).wire)
    (fun i z => ZMod.castHom hA (ZMod 3) ((C i).table ((∑ j, (C i).wire j) - z))
      - ZMod.castHom hA (ZMod 3) ((C i).table (∑ j, (C i).wire j)))
    (fun i => (C i).wire)
    (fun i z => ZMod.castHom hB (ZMod 2) ((C i).table ((∑ j, (C i).wire j) - z))
      - ZMod.castHom hB (ZMod 2) ((C i).table (∑ j, (C i).wire j)))
    (fun x => ?_)
  beta_reduce
  rw [shifted_sum (ZMod.castHom hA (ZMod 3)) C x,shifted_sum (ZMod.castHom hB (ZMod 2)) C x,
    crt_zero hAB hA hB,score_zero C hC]

/-- **MOD6 over MOD2, sharp form.** Every MOD6 gate over s weighted MOD2 gates with arbitrary
accepting sets that computes AND on n inputs satisfies 2ⁿ ≤ s² + s + 2. -/
theorem mod6_over_mod2_sharp (C : Fin s → MGate 6 2 n) (hC : MGate.ComputesAND C) :
    2^n ≤ s^2 + s + 2 :=
  mod6_over_mod2_rows (fun i => MGate.toRow (C i)) (MGate.computes C hC)
end CC2.Moduli
end
