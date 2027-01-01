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
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.CompositeChannels
import CC2.CompositeModel
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.Goal
import CC2.Model
import CC2.ModuliBound
import CC2.ModuliField
import CC2.ModuliPower
import CC2.ModuliRounds
import CC2.ModuliRows
import CC2.ModuliSpread
import CC2.ModuliZeros
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {M μ Q q β γ α ρ m₀ n s c : ℕ}

/-- A row: an arbitrary function of one linear form modulo μ, with values modulo M. -/
structure Row (M μ n : ℕ) where
  wire : Fin n → ZMod μ
  table : ZMod μ → ZMod M

def Row.eval (g : Row M μ n) (x : Cube n) : ZMod M := g.table (dot g.wire x)

/-- The sum of the rows modulo M lies in the accepting set exactly on the all-ones input. -/
def Computes (C : Fin s → Row M μ n) :=
  ∃ accept : Set (ZMod M), ∀ x, (∑ i, (C i).eval x) ∈ accept ↔ ∀ i, x i = true

/-- A weighted MOD_μ gate below a MOD_M output gate: it adds `weight` modulo M when the biased
weighted sum of its inputs modulo μ lies in `accept`. -/
structure MGate (M μ n : ℕ) where
  wire : Fin n → ZMod μ
  bias : ZMod μ
  accept : Set (ZMod μ)
  weight : ZMod M

def MGate.eval (g : MGate M μ n) (x : Cube n) : ZMod M :=
  if dot g.wire x + g.bias ∈ g.accept then g.weight else 0

/-- The MOD_M output gate tests the biased sum of the bottom gates against an accepting set. -/
def MGate.ComputesAND (C : Fin s → MGate M μ n) :=
  ∃ (bias : ZMod M) (accept : Set (ZMod M)), ∀ x,
    (∑ i, (C i).eval x) + bias ∈ accept ↔ ∀ i, x i = true

def MGate.toRow (g : MGate M μ n) : Row M μ n :=
  ⟨g.wire, fun z => if z + g.bias ∈ g.accept then g.weight else 0⟩

theorem MGate.computes (C : Fin s → MGate M μ n) (h : MGate.ComputesAND C) :
    Computes (MGate.toRow ∘ C) := by
  obtain ⟨b,S,hS⟩ := h
  exact ⟨{z | z + b ∈ S}, fun x => hS x⟩

/-- A gate of [CompositeModel](CompositeModel.lean) as a row with top modulus equal to the bottom
modulus. -/
def ofGate (g : Composite.Gate μ n) : Row μ μ n :=
  ⟨g.wire, fun z => if z + g.bias ∈ g.accept then g.weight else 0⟩

theorem computes_ofGate (C : Fin s → Composite.Gate μ n) (h : Composite.ComputesAND C) :
    Computes (ofGate ∘ C) := by
  obtain ⟨b,S,hS⟩ := h
  exact ⟨{z | z + b ∈ S}, fun x => hS x⟩

/-- **Channels.** A circuit for AND with top modulus 2Q, Q odd, gives forms modulo μ and tables
such that the binary sum and the sum modulo Q vanish together only at the origin (after
negating the inputs). -/
theorem channels (hQ : Nat.Coprime 2 Q) (C : Fin s → Row (2*Q) μ n) (h : Computes C) :
    ∃ (W : Fin s → Fin n → ZMod μ) (p : Fin s → ZMod μ → Bit) (u : Fin s → ZMod μ → ZMod Q),
      ∀ x, (pSum W p x = 0 ∧ ∑ i, u i (dot (W i) x) = 0) ↔ x = origin n := by
  obtain ⟨S,hS⟩ := h
  let W (i : Fin s) := (C i).wire
  let T (i : Fin s) (z : ZMod μ) : ZMod (2*Q) := (C i).table ((∑ j, (C i).wire j) - z)
  let score (x : Cube n) := (∑ i, T i (dot (W i) x)) - ∑ i, T i 0
  refine ⟨W,fun i z => Composite.half hQ (T i z) - Composite.half hQ (T i 0),
    fun i z => Composite.part hQ (T i z) - Composite.part hQ (T i 0),fun x => ?_⟩
  have hp : pSum W (fun i z => Composite.half hQ (T i z) - Composite.half hQ (T i 0)) x =
      Composite.half hQ (score x) := by
    simp [pSum,score,map_sum,sum_sub_distrib]
  have hv : (∑ i, (Composite.part hQ (T i (dot (W i) x)) - Composite.part hQ (T i 0))) =
      Composite.part hQ (score x) := by
    simp [score,map_sum,sum_sub_distrib]
  rw [hp,hv,Composite.crt_zero]
  have hf (y : Cube n) : (∑ i, (C i).eval (flipInput y)) = ∑ i, T i (dot (W i) y) :=
    sum_congr rfl fun i _ => by simp only [Row.eval,T,W,Composite.flip_dot']
  have h0 : (∑ i, T i 0) = ∑ i, (C i).eval (flipInput (origin n)) := by
    rw [hf]; simp [dot,origin]
  constructor
  · intro hx
    have he : (∑ i, (C i).eval (flipInput x)) = ∑ i, (C i).eval (flipInput (origin n)) := by
      rw [hf,← h0]; exact sub_eq_zero.mp hx
    have hm := (hS (flipInput (origin n))).mpr (fun i => by simp [flipInput,origin])
    rw [← he,hS] at hm
    funext i
    simpa [flipInput,origin] using hm i
  · rintro rfl
    simp [score,dot,origin]

/-- The weight of the top condition: c·a + d₁ for a = (Q−1)(3L+3+Q·m₀) and d₁ = (Q−1)(P−1),
where Q = q^β is the odd part of the top modulus and P·m₀ the bottom modulus. -/
def wTop (c Q P m₀ L : ℕ) := c*((Q-1)*(3*L+3+Q*m₀)) + (Q-1)*(P-1)
/-- The weight of one divisibility test. -/
def wCheck (c P m₀ : ℕ) := c*m₀ + (P-1)

theorem size_bits {Q m₀ : ℕ} (hQ : 1 ≤ Q*m₀) (hs : s ≤ n^3) :
    (1 + s*(Q*m₀))^(Q-1) ≤ 2^((Q-1)*(3*Nat.log 2 n+3+Q*m₀)) := by
  have hi : n < 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by decide) _
  generalize Nat.log 2 n = L at hi ⊢
  have h3 : n^3 < 2^(3*L+3) := by
    rw [show 3*L+3 = (L+1)*3 by ring,pow_mul]; exact Nat.pow_lt_pow_left hi (by decide)
  have h1 : 1 + s*(Q*m₀) ≤ 2^(3*L+3+Q*m₀) := by
    rw [pow_add]
    have ha : s + 1 ≤ 2^(3*L+3) := by omega
    have hb : Q*m₀ ≤ 2^(Q*m₀) := Nat.lt_two_pow_self.le
    calc 1 + s*(Q*m₀) ≤ (s+1)*(Q*m₀) := by nlinarith
      _ ≤ 2^(3*L+3) * 2^(Q*m₀) := Nat.mul_le_mul ha hb
  calc (1 + s*(Q*m₀))^(Q-1) ≤ (2^(3*L+3+Q*m₀))^(Q-1) := Nat.pow_le_pow_left h1 _
    _ = 2^((Q-1)*(3*L+3+Q*m₀)) := by rw [← pow_mul,mul_comm]

/-- **Gate bound over a field.** Let q be an odd prime, μ = q^γ·m₀ = 2^α·ρ with m₀ prime to q and
ρ ≥ 3, and let K be a field of characteristic q with c nonzero elements and a faithful character
of ℤ/m₀. Every circuit for AND with top modulus 2q^β and s rows modulo μ satisfies
(2ρ)ᴸ < KK·(ρ−1)ᴸ·s for L = ⌊log₂ n⌋, as soon as the allowance BB is at most 2ᴸ. -/
theorem gate_bound_field {K : Type} [Field K] [Fintype Kˣ] [Fact q.Prime] [CharP K q]
    [NeZero m₀] (hq2 : q ≠ 2) (hμq : q^γ * m₀ = μ) (hco : Nat.Coprime (q^γ) m₀)
    (ω : Wave (ZMod m₀) K) (hμ2 : 2^α * ρ = μ) (hρ : 3 ≤ ρ) (hc : Fintype.card Kˣ = c)
    (C : Fin s → Row (2*q^β) μ n) (hC : Computes C)
    (hB : BB c (wTop c (q^β) (q^γ) m₀ (Nat.log 2 n)) (2^α) (Nat.log 2 n) ≤ 2^(Nat.log 2 n)) :
    (2*ρ)^(Nat.log 2 n) <
      KK c (wTop c (q^β) (q^γ) m₀ (Nat.log 2 n)) (wCheck c (q^γ) m₀) (2^α) (Nat.log 2 n) *
        (ρ-1)^(Nat.log 2 n) * s := by
  have hq : q.Prime := Fact.out
  have hQ : Nat.Coprime 2 (q^β) := (Composite.coprime_two hq2).pow_right β
  obtain ⟨W,p,u,iso⟩ := channels hQ C hC
  haveI : NeZero μ := ⟨by
    rw [← hμq]; exact Nat.mul_ne_zero (pow_ne_zero _ hq.ne_zero) (NeZero.ne m₀)⟩
  haveI : NeZero ρ := ⟨by omega⟩
  have hρμ : ρ ∣ μ := Dvd.intro_left _ hμ2
  have hΨ := spread_of_tables (K := K) hμq hco ω β u (fun z => if z = 0 then 1 else 0)
  have iso' : ∀ x, (pSum W p x = 0 ∧
      (fun r : Fin s → ZMod μ => if ∑ i, u i (r i) = 0 then (1:K) else 0) (reading W x) ≠ 0) ↔
      x = origin n := by
    intro x
    rw [← iso x]
    simp [reading]
  have check : ∀ (w : ℕ) (b : Fin w → ZMod μ), Expansion m₀ (q^γ-1)
      (fun y : Cube w => if ZMod.castHom hρμ (ZMod ρ) (dot b y) = 0 then (1:K) else 0) :=
    fun w b => row_expansion hμq hco ω b
      (fun t => if ZMod.castHom hρμ (ZMod ρ) t = 0 then 1 else 0)
  have hc1 : 1 ≤ c := hc ▸ card_units_pos
  have hm₀ : 1 ≤ m₀ := NeZero.one_le
  have hce : 1 ≤ c*wCheck c (q^γ) m₀ := by
    unfold wCheck
    have : 1 ≤ c*m₀ := Nat.mul_pos hc1 hm₀
    nlinarith
  apply power_bound hρ Nat.one_le_two_pow hce hB
  intro hs k _
  have hQm : 1 ≤ q^β*m₀ := Nat.mul_pos (pow_pos hq.pos β) hm₀
  have hd : 2 ≤ dd (Nat.log 2 n) := by unfold dd; omega
  exact finite_bound (K := K) hμ2 hρμ hc (e := wTop c (q^β) (q^γ) m₀ (Nat.log 2 n)) le_rfl hd
    W p _ hΨ check iso' (size_bits hQm hs) Nat.lt_two_pow_self.le k

/-- The polynomial allowance for top modulus 2q^β and bottom modulus μ with 2^α silent
switches. The field has q^φ(m₀) elements, m₀ the part of μ prime to q. -/
def allowance (q β μ α L : ℕ) : ℕ :=
  BB (unitCount q (ordCompl[q] μ))
    (wTop (unitCount q (ordCompl[q] μ)) (q^β) (ordProj[q] μ) (ordCompl[q] μ) L) (2^α) L

/-- The polynomial loss for top modulus 2q^β and bottom modulus μ with 2^α silent switches. -/
def loss (q β μ α L : ℕ) : ℕ :=
  KK (unitCount q (ordCompl[q] μ))
    (wTop (unitCount q (ordCompl[q] μ)) (q^β) (ordProj[q] μ) (ordCompl[q] μ) L)
    (wCheck (unitCount q (ordCompl[q] μ)) (ordProj[q] μ) (ordCompl[q] μ)) (2^α) L

/-- **Gate bound for top modulus 2q^β over any bottom modulus.** Let q be an odd prime and
μ = 2^α·ρ with ρ ≥ 3. Every circuit for AND on n inputs with top modulus 2q^β and s rows modulo μ
satisfies (2ρ)ᴸ < loss·(ρ−1)ᴸ·s, L = ⌊log₂ n⌋, as soon as the allowance is at most 2ᴸ. -/
theorem gate_bound [Fact q.Prime] (hq2 : q ≠ 2) (hμ2 : 2^α * ρ = μ) (hρ : 3 ≤ ρ)
    (C : Fin s → Row (2*q^β) μ n) (hC : Computes C)
    (hB : allowance q β μ α (Nat.log 2 n) ≤ 2^(Nat.log 2 n)) :
    (2*ρ)^(Nat.log 2 n) < loss q β μ α (Nat.log 2 n) * (ρ-1)^(Nat.log 2 n) * s := by
  have hq : q.Prime := Fact.out
  have hμ0 : μ ≠ 0 := by
    rw [← hμ2]; exact Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)
  haveI : NeZero (ordCompl[q] μ) := ⟨(Nat.ordCompl_pos q hμ0).ne'⟩
  have hco : Nat.Coprime q (ordCompl[q] μ) := Nat.coprime_ordCompl hq hμ0
  obtain ⟨K,_,_,_,hcard,⟨ω⟩⟩ := exists_wave hco
  exact gate_bound_field hq2 (Nat.ordProj_mul_ordCompl_eq_self μ q)
    (hco.pow_left _) ω hμ2 hρ hcard C hC hB
end CC2.Moduli
end
