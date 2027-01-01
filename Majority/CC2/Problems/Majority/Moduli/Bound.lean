import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.ChevalleyWarning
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
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.Majority
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliField
import CC2.Problems.Majority.Moduli.Product
import CC2.Problems.Majority.Moduli.Reading
import CC2.Problems.Majority.Moduli.Unique
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Moduli
open CC2.Majority CC2.Moduli
variable {M μ n k s d q β γ m₀ α' m₂ : ℕ}

/-- The channel modulo q^β of a circuit is blind at (k, N) once k > 2c·(c·a + (q^β−1)(q^γ−1))·N,
where c = q^φ(m₀) − 1 and 2ᵃ bounds (1 + s·q^β·m₀)^(q^β−1). -/
theorem blind_sumQ [Fact q.Prime] [NeZero m₀] (hμ : q^γ * m₀ = μ) (hco : Nat.Coprime q m₀)
    (C : Fin s → Row (2*q^β) μ n) {a N : ℕ} (ha : (1 + s*(q^β*m₀))^(q^β-1) ≤ 2^a)
    (hk : 2*unitCount q m₀*((unitCount q m₀*a + (q^β-1)*(q^γ-1))*N) < k) :
    Blind (sumQ C) k N := by
  obtain ⟨K,_,_,_,hcard,⟨ω⟩⟩ := exists_wave hco
  rw [sumQ_eq]
  exact blind_field hμ (hco.pow_left γ) ω hcard (fun i z => homQ (q^β) ((C i).table z))
    (fun i => (C i).wire) ha hk

theorem unitCount_pos {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) : 1 ≤ unitCount p m := by
  unfold unitCount
  have he : 1 ≤ Nat.totient m := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
  have h1 : p^1 ≤ p^(Nat.totient m) := Nat.pow_le_pow_right hp.pos he
  rw [pow_one] at h1
  have := hp.two_le
  omega

/-- The number of frequencies of the channel modulo q^β in bits. -/
theorem freq_bits {X e L : ℕ} (hs : s ≤ (n+2)^d) (hn : n+2 ≤ 2^L) (hL : 1 ≤ L) :
    (1 + s*X)^e ≤ 2^(L*(e*(d+X))) := by
  have h1 : 1 + s*X ≤ (n+2)^d * (1+X) := by
    have hp : 1 ≤ (n+2)^d := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_right X hs]
  have h2 : (n+2)^d ≤ 2^(L*d) := by rw [pow_mul]; exact Nat.pow_le_pow_left hn d
  have h3 : 1 + X ≤ 2^X := by have := Nat.lt_two_pow_self (n := X); omega
  have h4 : 1 + s*X ≤ 2^(L*(d+X)) := by
    calc 1 + s*X ≤ (n+2)^d * (1+X) := h1
      _ ≤ 2^(L*d) * 2^X := Nat.mul_le_mul h2 h3
      _ = 2^(L*d + X) := (pow_add _ _ _).symm
      _ ≤ 2^(L*(d+X)) := Nat.pow_le_pow_right (by norm_num) (by
          rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left X hL) _)
  calc (1 + s*X)^e ≤ (2^(L*(d+X)))^e := Nat.pow_le_pow_left h4 e
    _ = 2^(L*(e*(d+X))) := by rw [← pow_mul]; congr 1; ring

theorem blind_budget {c a₃ d₃ L t : ℕ} (hL : 1 ≤ L)
    (h : 100*((c*(c*a₃ + d₃))*(t*L)) ≤ n) (hn : 100 ≤ n) :
    2*c*((c*(L*a₃) + d₃)*(4*t)) < n/5 := by
  have h1 : c*(L*a₃) + d₃ ≤ L*(c*a₃ + d₃) := by
    have := Nat.le_mul_of_pos_left d₃ hL
    calc c*(L*a₃) + d₃ ≤ c*(L*a₃) + L*d₃ := by omega
      _ = L*(c*a₃ + d₃) := by ring
  have h2 : 2*c*((c*(L*a₃) + d₃)*(4*t)) ≤ 8*((c*(c*a₃ + d₃))*(t*L)) := by
    calc 2*c*((c*(L*a₃) + d₃)*(4*t)) ≤ 2*c*((L*(c*a₃ + d₃))*(4*t)) := by gcongr
      _ = 8*((c*(c*a₃ + d₃))*(t*L)) := by ring
  generalize (c*(c*a₃ + d₃))*(t*L) = Y at h h2
  omega

theorem product_budget {c m₂ δ L t : ℕ} (hL : 1 ≤ L) (ht : 1 ≤ t)
    (h : 100*((c*(c*(m₂+3) + δ))*(t*L)) ≤ n) (hn : 100 ≤ n) :
    2*c*(c*(L + (2*L*t + m₂*t)) + t*δ) < n/5 := by
  have a1 : L ≤ t*L := Nat.le_mul_of_pos_left L ht
  have a2 : m₂*t ≤ m₂*(t*L) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right t hL)
  have a3 : t*δ ≤ δ*(t*L) := by
    calc t*δ = δ*t := Nat.mul_comm _ _
      _ ≤ δ*(t*L) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right t hL)
  have h1 : L + (2*L*t + m₂*t) ≤ (m₂+3)*(t*L) := by
    calc L + (2*L*t + m₂*t) ≤ t*L + (2*(t*L) + m₂*(t*L)) := by
          have e : 2*L*t = 2*(t*L) := by ring
          omega
      _ = (m₂+3)*(t*L) := by ring
  have h2 : 2*c*(c*(L + (2*L*t + m₂*t)) + t*δ) ≤ 2*((c*(c*(m₂+3) + δ))*(t*L)) := by
    calc 2*c*(c*(L + (2*L*t + m₂*t)) + t*δ) ≤ 2*c*(c*((m₂+3)*(t*L)) + δ*(t*L)) := by gcongr
      _ = 2*((c*(c*(m₂+3) + δ))*(t*L)) := by ring
  generalize (c*(c*(m₂+3) + δ))*(t*L) = Y at h h2
  omega

/-- The number of products tested, in bits. -/
theorem total_bits {t I m₂ L : ℕ} (hn : n + 2 ≤ 2^L) (htn : t + 1 ≤ n)
    (hI : I + 1 ≤ t*(t+1)) :
    t * ((I + 1)^t * (1+m₂)^t) ≤ 2^(L + (2*L*t + m₂*t)) := by
  have h1 : t ≤ 2^L := by omega
  have h1' : t + 1 ≤ 2^L := by omega
  have h2 : I + 1 ≤ 2^(2*L) := by
    calc I + 1 ≤ t*(t+1) := hI
      _ ≤ 2^L * 2^L := Nat.mul_le_mul h1 h1'
      _ = 2^(2*L) := by rw [← pow_add]; congr 1; ring
  have h3 : 1 + m₂ ≤ 2^m₂ := by have := Nat.lt_two_pow_self (n := m₂); omega
  calc t * ((I + 1)^t * (1+m₂)^t) ≤ 2^L * ((2^(2*L))^t * (2^m₂)^t) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.pow_le_pow_left h2 t) (Nat.pow_le_pow_left h3 t))
    _ = 2^(L + (2*L*t + m₂*t)) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]

/-- The cost of blindness of the channel modulo q^β over the field with q^φ(m₀) elements. -/
def costQ (q β γ m₀ d : ℕ) : ℕ :=
  unitCount q m₀ * (unitCount q m₀ * ((q^β-1)*(d + q^β*m₀)) + (q^β-1)*(q^γ-1))

/-- The cost of the product test over the field with 2^φ(m₂) elements. -/
def cost2 (α' m₂ : ℕ) : ℕ :=
  unitCount 2 m₂ * (unitCount 2 m₂ * (m₂+3) + (2^α'-1))

/-- The constant in the list length for circuits with at most (n+2)ᵈ rows. -/
def cost (q β γ m₀ α' m₂ d : ℕ) : ℕ := 100 * (costQ q β γ m₀ d + cost2 α' m₂)

/-- The list length. -/
def quota (D n : ℕ) : ℕ := n / (D * (Nat.log 2 n + 2))

theorem quota_le (D n : ℕ) : quota D n ≤ n := Nat.div_le_self _ _

theorem cost2_pos (α' : ℕ) (hm : m₂ ≠ 0) : 1 ≤ cost2 α' m₂ := by
  unfold cost2
  have hc := unitCount_pos Nat.prime_two hm
  exact Nat.mul_pos hc (Nat.add_pos_left (Nat.mul_pos hc (by omega)) _)

set_option maxHeartbeats 1600000 in
/-- **Each input.** Let q be an odd prime, μ = q^γ·m₀ = 2^α·m₂ with m₀ prime to q and m₂ odd.
In every circuit for Majority with top modulus 2q^β and at most (n+2)ᵈ rows modulo μ, each
input has at least k²/μ incident rows, k = ⌊n/(cost·(⌊log₂ n⌋+2))⌋. -/
theorem per_input [Fact q.Prime] [NeZero m₀] [NeZero m₂] [NeZero μ] (hq2 : q ≠ 2)
    (hμq : q^γ * m₀ = μ) (hcoq : Nat.Coprime q m₀) (hμ2 : 2^α' * m₂ = μ)
    (hco2 : Nat.Coprime 2 m₂) {C : Fin s → Row (2*q^β) μ n} (hC : ComputesMAJ C)
    (hs : s ≤ (n+2)^d) (j : Fin n) :
    quota (cost q β γ m₀ α' m₂ d) n ^ 2 ≤ (incident C j).card * μ := by
  obtain ⟨L, hLd⟩ : ∃ L, L = Nat.log 2 n + 2 := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t, t = quota (cost q β γ m₀ α' m₂ d) n := ⟨_, rfl⟩
  rw [← htd]
  by_cases ht0 : t = 0
  · simp [ht0]
  have ht : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have hL : 1 ≤ L := by omega
  have hn2 : n + 2 ≤ 2^L := by
    have H := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [hLd, pow_succ]; omega
  have hD : t * (cost q β γ m₀ α' m₂ d * L) ≤ n := by
    rw [htd, hLd]; exact Nat.div_mul_le_self _ _
  have hbud : 100*(costQ q β γ m₀ d*(t*L)) + 100*(cost2 α' m₂*(t*L)) ≤ n := by
    have e : 100*(costQ q β γ m₀ d*(t*L)) + 100*(cost2 α' m₂*(t*L)) =
        t * (cost q β γ m₀ α' m₂ d * L) := by unfold cost; ring
    rw [e]; exact hD
  have hc2 := cost2_pos α' (NeZero.ne m₂)
  have htL : t ≤ cost2 α' m₂ * (t*L) :=
    (Nat.le_mul_of_pos_right t hL).trans (Nat.le_mul_of_pos_left _ hc2)
  have h100t : 100*t ≤ n := by omega
  have h100 : 100 ≤ n := by omega
  have hbQ : 100*(costQ q β γ m₀ d*(t*L)) ≤ n := by omega
  have hb2 : 100*(cost2 α' m₂*(t*L)) ≤ n := by omega
  have hblind : Blind (sumQ C) (n/5) (4*t) :=
    blind_sumQ hμq hcoq C (a := L*((q^β-1)*(d + q^β*m₀))) (freq_bits hs hn2 hL)
      (blind_budget hL hbQ h100)
  haveI : NeZero (q^β) := ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩
  have hQ : Nat.Coprime 2 (q^β) :=
    ((Nat.coprime_primes Nat.prime_two Fact.out).mpr (Ne.symm hq2)).pow_right β
  obtain ⟨α, hp⟩ := normal_form hQ hC (hblind.mono (by omega)) (by omega)
  refine le_of_not_lt fun hlt => ?_
  obtain ⟨K,_,_,_,hcard,⟨ω⟩⟩ := exists_wave (q := 2) hco2
  have hI : (incident C j).card * μ + 1 ≤ t*(t+1) := by nlinarith
  have hv := volume_lt (K := K) hcard
    (M := t * (((incident C j).card * μ + 1)^t * (1+m₂)^t))
    (A := L + (2*L*t + m₂*t)) (D := t*(2^α'-1)) (w := n/5)
    (total_bits hn2 (by omega) hI) (product_budget hL ht hb2 h100)
  have hr : t * (((incident C j).card * μ + 1)^t *
      ((1+m₂)^t * volume K (n/5) (t*(2^α'-1)))) < Fintype.card Kˣ ^ (n/5) := by
    rw [hcard]
    calc t * (((incident C j).card * μ + 1)^t * ((1+m₂)^t * volume K (n/5) (t*(2^α'-1))))
        = t * (((incident C j).card * μ + 1)^t * (1+m₂)^t) * volume K (n/5) (t*(2^α'-1)) := by
          ring
      _ < _ := hv
  have key := incident_bound hμ2 (hco2.pow_left α') ω hp j ht (m := n/5) (by omega) hblind hr
  nlinarith

/-- The inputs with a nonzero coefficient. -/
def supp (g : Row M μ n) : Finset (Fin n) := univ.filter fun j => g.wire j ≠ 0

/-- Count each nonzero input coefficient once. -/
def inputWires (C : Fin s → Row M μ n) : ℕ := ∑ i, (supp (C i)).card

theorem incident_wire {Q : ℕ} {C : Fin s → Row (2*Q) μ n} {j : Fin n} {l : Fin s}
    (h : l ∈ incident C j) : (C l).wire j ≠ 0 := by
  obtain ⟨v, hv⟩ := (mem_filter.mp h).2
  intro h0
  exact hv (by rw [h0, zero_add])

theorem poly_wires [Fact q.Prime] [NeZero m₀] [NeZero m₂] [NeZero μ] (hq2 : q ≠ 2)
    (hμq : q^γ * m₀ = μ) (hcoq : Nat.Coprime q m₀) (hμ2 : 2^α' * m₂ = μ)
    (hco2 : Nat.Coprime 2 m₂) {C : Fin s → Row (2*q^β) μ n} (hC : ComputesMAJ C)
    (hs : s ≤ (n+2)^d) :
    n * quota (cost q β γ m₀ α' m₂ d) n ^ 2 ≤ inputWires C * μ := by
  have H := sum_le_sum (s := univ)
    (fun j _ => per_input hq2 hμq hcoq hμ2 hco2 hC hs j)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul] at H
  refine H.trans (Nat.mul_le_mul_right _ ?_)
  have hsub (j : Fin n) : (incident C j).card ≤
      (univ.filter fun i => (C i).wire j ≠ 0).card :=
    card_le_card fun l hl => mem_filter.mpr ⟨mem_univ _, incident_wire hl⟩
  refine (sum_le_sum fun j _ => hsub j).trans (le_of_eq ?_)
  simp only [inputWires, supp, card_filter]
  exact sum_comm

/-- Rows with no input coefficient are constants and move into the accepting set. -/
theorem discard_empty (C : Fin s → Row M μ n) (hc : ComputesMAJ C) :
    ∃ (l : ℕ) (D : Fin l → Row M μ n), ComputesMAJ D ∧ l ≤ inputWires C ∧
      inputWires D ≤ inputWires C := by
  let T := univ.filter (fun i => 0 < (supp (C i)).card)
  let D (l : Fin T.card) := C (T.equivFin.symm l)
  have E {B : Type} [AddCommMonoid B] (f : Row M μ n → B) :
      ∑ l, f (D l) = ∑ i ∈ T, f (C i) :=
    (Equiv.sum_comp T.equivFin.symm (fun i : T => f (C i))).trans
      (sum_attach T (fun i => f (C i)))
  have le : ∑ i ∈ T, (supp (C i)).card ≤ inputWires C :=
    sum_le_sum_of_subset (subset_univ T)
  refine ⟨_,D,?_,?_,(E (fun g => (supp g).card)).le.trans le⟩
  · obtain ⟨A,h⟩ := hc
    refine ⟨{z | (∑ i ∈ Tᶜ, (C i).eval (origin n)) + z ∈ A}, fun x => ?_⟩
    have H : ∑ i ∈ Tᶜ, (C i).eval (origin n) = ∑ i ∈ Tᶜ, (C i).eval x := by
      apply sum_congr rfl; intro i hi
      have hz : supp (C i) = ∅ := by simpa [T] using hi
      have hw : (C i).wire = 0 := by
        funext j
        have hj : j ∉ supp (C i) := by simp [hz]
        simpa [supp] using hj
      simp [Row.eval, hw, dot]
    have e : total D x = ∑ i ∈ T, (C i).eval x := E (fun g => g.eval x)
    show (∑ i ∈ Tᶜ, (C i).eval (origin n)) + total D x ∈ A ↔ _
    rw [e, H, add_comm, sum_add_sum_compl]
    exact h x
  · refine le_trans ?_ le
    simpa using sum_le_sum (s := T) (fun i hi =>
      show 1 ≤ (supp (C i)).card from (mem_filter.mp hi).2)

/-- **Near-cubic input coefficients at every size.** -/
theorem near_cubic_wires [Fact q.Prime] [NeZero m₀] [NeZero m₂] [NeZero μ] (hq2 : q ≠ 2)
    (hμq : q^γ * m₀ = μ) (hcoq : Nat.Coprime q m₀) (hμ2 : 2^α' * m₂ = μ)
    (hco2 : Nat.Coprime 2 m₂) {C : Fin s → Row (2*q^β) μ n} (hC : ComputesMAJ C) :
    n * quota (cost q β γ m₀ α' m₂ 3) n ^ 2 ≤ inputWires C * μ := by
  obtain ⟨l,D,hD,hl,hw⟩ := discard_empty C hC
  by_cases hs : l ≤ (n+2)^3
  · exact (poly_wires hq2 hμq hcoq hμ2 hco2 hD hs).trans (Nat.mul_le_mul_right _ hw)
  have H : n * quota (cost q β γ m₀ α' m₂ 3) n ^ 2 ≤ (n+2)^3 := by
    rw [pow_succ' (n+2) 2]
    have := quota_le (cost q β γ m₀ α' m₂ 3) n
    gcongr <;> omega
  have hμ1 : 1 ≤ μ := NeZero.one_le
  calc n * quota (cost q β γ m₀ α' m₂ 3) n ^ 2 ≤ (n+2)^3 := H
    _ ≤ inputWires C := by omega
    _ ≤ inputWires C * μ := Nat.le_mul_of_pos_right _ hμ1

/-- **Near-quadratic rows at every size.** Let q be an odd prime and μ = q^γ·m₀ = 2^α·m₂ with m₀
prime to q and m₂ odd. Every circuit for Majority on n inputs with top modulus 2q^β and s rows
modulo μ has s·μ ≥ k², k = ⌊n/(cost·(⌊log₂ n⌋+2))⌋ with the constant at d = 3. -/
theorem near_quadratic_gates [Fact q.Prime] [NeZero m₀] [NeZero m₂] [NeZero μ] (hq2 : q ≠ 2)
    (hμq : q^γ * m₀ = μ) (hcoq : Nat.Coprime q m₀) (hμ2 : 2^α' * m₂ = μ)
    (hco2 : Nat.Coprime 2 m₂) {C : Fin s → Row (2*q^β) μ n} (hC : ComputesMAJ C) :
    quota (cost q β γ m₀ α' m₂ 3) n ^ 2 ≤ s * μ := by
  by_cases hn : n = 0
  · simp [hn, quota]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  have H : inputWires C ≤ n*s := by
    rw [Nat.mul_comm n s]
    unfold inputWires
    simpa using sum_le_sum (s := univ) (fun i _ =>
      show (supp (C i)).card ≤ n from (card_le_univ _).trans (by simp))
  rw [← mul_assoc]
  exact (near_cubic_wires hq2 hμq hcoq hμ2 hco2 hC).trans (Nat.mul_le_mul_right _ H)

theorem cost_pos (q β γ m₀ α' d : ℕ) (hm : m₂ ≠ 0) : 0 < cost q β γ m₀ α' m₂ d := by
  have := cost2_pos α' hm
  unfold cost
  omega

/-- The decompositions μ = q^γ·m₀ = 2^α·m₂ used by the constant. -/
theorem exists_parts (q μ : ℕ) [Fact q.Prime] [NeZero μ] :
    ∃ γ m₀ α' m₂, m₀ ≠ 0 ∧ m₂ ≠ 0 ∧ q^γ * m₀ = μ ∧ Nat.Coprime q m₀ ∧ 2^α' * m₂ = μ ∧
      Nat.Coprime 2 m₂ := by
  have hp : q.Prime := Fact.out
  obtain ⟨γ, m₀, hnd, hμ⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne μ) q hp.ne_one
  obtain ⟨α', m₂, hnd2, hμ2⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne μ) 2 Nat.prime_two.ne_one
  exact ⟨γ, m₀, α', m₂, by rintro rfl; exact hnd (dvd_zero q), by rintro rfl; exact hnd2 (dvd_zero 2),
    hμ.symm, (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd, hμ2.symm,
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2⟩

/-- **Top modulus 2q^β over any bottom modulus.** For an odd prime q, every β and every bottom
modulus μ ≥ 1 there is D ≥ 1 such that every circuit for Majority on n inputs with top modulus
2q^β and s rows modulo μ has s·μ ≥ k² and at least n·k²/μ nonzero input coefficients, where
k = ⌊n/(D·(⌊log₂ n⌋+2))⌋. -/
theorem near_quadratic [Fact q.Prime] (hq2 : q ≠ 2) (β μ : ℕ) [NeZero μ] :
    ∃ D, 0 < D ∧ ∀ n s (C : Fin s → Row (2*q^β) μ n), ComputesMAJ C →
      (n / (D * (Nat.log 2 n + 2)))^2 ≤ s * μ ∧
      n * (n / (D * (Nat.log 2 n + 2)))^2 ≤ inputWires C * μ := by
  obtain ⟨γ, m₀, α', m₂, h0, h2, hμ, hco, hμ2, hco2⟩ := exists_parts q μ
  haveI : NeZero m₀ := ⟨h0⟩
  haveI : NeZero m₂ := ⟨h2⟩
  exact ⟨cost q β γ m₀ α' m₂ 3, cost_pos q β γ m₀ α' 3 h2, fun n s C hC =>
    ⟨near_quadratic_gates hq2 hμ hco hμ2 hco2 hC, near_cubic_wires hq2 hμ hco hμ2 hco2 hC⟩⟩

/-- **Each input at polynomial size.** For an odd prime q, every β, μ ≥ 1 and d there is D ≥ 1
such that in every circuit for Majority with top modulus 2q^β and s ≤ (n+2)ᵈ rows modulo μ, each
input has at least k²/μ incident rows, k = ⌊n/(D·(⌊log₂ n⌋+2))⌋. -/
theorem near_quadratic_input [Fact q.Prime] (hq2 : q ≠ 2) (β μ d : ℕ) [NeZero μ] :
    ∃ D, 0 < D ∧ ∀ n s (C : Fin s → Row (2*q^β) μ n), ComputesMAJ C → s ≤ (n+2)^d →
      ∀ j, (n / (D * (Nat.log 2 n + 2)))^2 ≤ (incident C j).card * μ := by
  obtain ⟨γ, m₀, α', m₂, h0, h2, hμ, hco, hμ2, hco2⟩ := exists_parts q μ
  haveI : NeZero m₀ := ⟨h0⟩
  haveI : NeZero m₂ := ⟨h2⟩
  exact ⟨cost q β γ m₀ α' m₂ d, cost_pos q β γ m₀ α' d h2, fun n s C hC hs j =>
    per_input hq2 hμ hco hμ2 hco2 hC hs j⟩

/-- **A MOD10 sum over rows modulo 6.** Every circuit for Majority with s rows modulo 6 below a
sum modulo 10 has 6·s ≥ ⌊n/(7608900·(⌊log₂ n⌋+2))⌋². -/
theorem ten_over_six {C : Fin s → Row 10 6 n} (hC : ComputesMAJ C) :
    (n / (7608900 * (Nat.log 2 n + 2)))^2 ≤ s * 6 := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := near_quadratic_gates (q := 5) (β := 1) (γ := 0) (m₀ := 6) (α' := 1) (m₂ := 3)
    (by decide) rfl (by decide) rfl (by decide) (C := C) hC
  have h6 : Nat.totient 6 = 2 := by decide
  have hc : cost 5 1 0 6 1 3 3 = 7608900 := by
    simp [cost, costQ, cost2, unitCount, h6, Nat.totient_prime Nat.prime_three]
  rw [quota, hc] at h
  exact h

/-- The MOD_M output gate tests the biased sum of weighted MOD_μ gates against an accepting set,
and accepts exactly the inputs with at least n/2 ones. -/
def GatesMAJ (C : Fin s → MGate M μ n) :=
  ∃ (bias : ZMod M) (accept : Set (ZMod M)), ∀ x,
    (∑ i, (C i).eval x) + bias ∈ accept ↔ n ≤ 2 * ones x

theorem computes_gates (C : Fin s → MGate M μ n) (h : GatesMAJ C) :
    ComputesMAJ (MGate.toRow ∘ C) := by
  obtain ⟨b, S, hS⟩ := h
  exact ⟨{z | z + b ∈ S}, fun x => hS x⟩

/-- **Weighted gates.** The bounds of `near_quadratic` for s weighted MOD_μ gates with arbitrary
accepting sets below a MOD_{2q^β} output gate: s·μ ≥ k², and the gates have at least n·k²/μ
nonzero input weights. -/
theorem near_quadratic_mgate [Fact q.Prime] (hq2 : q ≠ 2) (β μ : ℕ) [NeZero μ] :
    ∃ D, 0 < D ∧ ∀ n s (C : Fin s → MGate (2*q^β) μ n), GatesMAJ C →
      (n / (D * (Nat.log 2 n + 2)))^2 ≤ s * μ ∧
      n * (n / (D * (Nat.log 2 n + 2)))^2 ≤
        (∑ i, (univ.filter fun j => (C i).wire j ≠ 0).card) * μ := by
  obtain ⟨D, hD, h⟩ := near_quadratic (q := q) hq2 β μ
  exact ⟨D, hD, fun n s C hC => h n s _ (computes_gates C hC)⟩
end CC2.Problems.Majority.Moduli
end
