import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
import CC2.Goal
import CC2.Majority
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliRows
import CC2.ModuliSpread
import CC2.ModuliZeros
import CC2.Subexp
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Moduli
open CC2.Majority CC2.Moduli
variable {M μ Q n k s : ℕ}

/-- The sum of the rows modulo M. -/
def total (C : Fin s → Row M μ n) (x : Cube n) : ZMod M := ∑ i, (C i).eval x

/-- The circuit accepts exactly the inputs with at least half of the bits true. -/
def ComputesMAJ (C : Fin s → Row M μ n) :=
  ∃ accept : Set (ZMod M), ∀ x, total C x ∈ accept ↔ n ≤ 2 * ones x
section Affine
variable {R : Type} [CommRing R]

def shiftOf : Src k → R → R
  | .const c, w => if c = true then w else 0
  | .pos _, _ => 0
  | .neg _, w => w

def coefOf : Src k → Fin k → R → R
  | .const _, _, _ => 0
  | .pos u, t, w => if u = t then w else 0
  | .neg u, t, w => if u = t then -w else 0

theorem sum_switch (y : Cube k) (u : Fin k) (v : R) :
    (∑ t, if y t = true then (if u = t then v else 0) else 0) = if y u = true then v else 0 := by
  rw [Finset.sum_eq_single u]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · intro h
    exact absurd (mem_univ u) h

theorem term_of (σ : Src k) (w : R) (y : Cube k) :
    (if σ.val y = true then w else 0) =
      shiftOf σ w + ∑ t, if y t = true then coefOf σ t w else 0 := by
  cases σ with
  | const c => simp [Src.val, shiftOf, coefOf]
  | pos u => simp only [Src.val, shiftOf, coefOf, sum_switch, zero_add]
  | neg u =>
    simp only [Src.val, shiftOf, coefOf, sum_switch]
    by_cases h : y u = true <;> simp [h]

/-- A linear form on a substituted input is an affine form in the switches. -/
theorem dot_sub (w : Fin n → R) (σ : Fin n → Src k) (y : Cube k) :
    dot w (sub σ y) =
      (∑ j, shiftOf (σ j) (w j)) + dot (fun t => ∑ j, coefOf (σ j) t (w j)) y := by
  unfold dot sub
  simp only [term_of]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : y t = true <;> simp [h]
end Affine
end CC2.Problems.Majority.Moduli
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Moduli
open CC2.Majority CC2.Moduli
variable {M μ Q n k s : ℕ}

/-- Exchange a switch with its negation. -/
def flipSrc : Src k → Src k
  | .const c => .const c
  | .pos t => .neg t
  | .neg t => .pos t

theorem sub_flip (σ : Fin n → Src k) (y : Cube k) :
    sub (fun j => flipSrc (σ j)) y = sub σ (flipInput y) := by
  funext j
  unfold sub
  cases h : σ j <;> simp [h, flipSrc, Src.val, flipInput]

/-- Every function of a sum modulo q^β of tables of forms modulo μ, on a substituted input, has
an expansion with (1 + s·q^β·m₀)^(q^β−1) frequencies and degree (q^β−1)(q^γ−1). -/
theorem reading_expansion {K : Type} [Field K] {q γ m₀ β : ℕ} [Fact q.Prime] [CharP K q]
    [NeZero m₀] (hμ : q^γ * m₀ = μ) (hco : Nat.Coprime (q^γ) m₀) (ω : Wave (ZMod m₀) K)
    (u : Fin s → ZMod μ → ZMod (q^β)) (W : Fin s → Fin n → ZMod μ) (σ : Fin n → Src k)
    (h : ZMod (q^β) → K) :
    Expansion ((1 + s*(q^β*m₀))^(q^β-1)) ((q^β-1)*(q^γ-1))
      (fun y : Cube k => h (∑ i, u i (dot (W i) (sub σ y)))) := by
  have key := spread_of_tables (K := K) hμ hco ω β u h
    (fun i => ∑ j, shiftOf (σ j) (W i j)) k (fun i t => ∑ j, coefOf (σ j) t (W i j))
  have he : (fun y : Cube k => h (∑ i, u i (dot (W i) (sub σ y)))) =
      fun y : Cube k => (fun r : Fin s → ZMod μ => h (∑ i, u i (r i)))
        (fun i => (∑ j, shiftOf (σ j) (W i j)) +
          dot (fun t => ∑ j, coefOf (σ j) t (W i j)) y) := by
    funext y
    simp only [dot_sub]
  rw [he]
  exact key

/-- A reading ρ is blind at (k, N): for any family of at most N substitutions into a k-cube, some
setting with a false switch has the readings of the all-true setting in every member. -/
def Blind {γ' : Type} (ρ : Cube n → γ') (k N : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ N → ∀ σ : κ → Fin n → Src k,
    ∃ y : Cube k, (∃ t, y t = false) ∧ ∀ j, ρ (sub (σ j) y) = ρ (sub (σ j) fun _ => true)

theorem Blind.mono {γ' : Type} {ρ : Cube n → γ'} {N N' : ℕ} (h : Blind ρ k N) (hN : N' ≤ N) :
    Blind ρ k N' := fun κ _ hκ σ => h κ (hκ.trans hN) σ

/-- **Sums modulo q^β are blind.** Let K have characteristic q, c nonzero elements and a
faithful character of ℤ/m₀, where μ = q^γ·m₀. A sum modulo q^β of s tables of forms modulo μ
is blind at (k, N) as soon as k > 2c·(c·a + (q^β−1)(q^γ−1))·N, where 2ᵃ bounds the number
(1 + s·q^β·m₀)^(q^β−1) of frequencies. -/
theorem blind_field {K : Type} [Field K] [Fintype Kˣ] {q γ m₀ β c a N : ℕ} [Fact q.Prime]
    [CharP K q] [NeZero m₀] (hμ : q^γ * m₀ = μ) (hco : Nat.Coprime (q^γ) m₀)
    (ω : Wave (ZMod m₀) K) (hc : Fintype.card Kˣ = c)
    (u : Fin s → ZMod μ → ZMod (q^β)) (W : Fin s → Fin n → ZMod μ)
    (ha : (1 + s*(q^β*m₀))^(q^β-1) ≤ 2^a)
    (hk : 2*c*((c*a + (q^β-1)*(q^γ-1))*N) < k) :
    Blind (fun x : Cube n => ∑ i, u i (dot (W i) x)) k N := by
  intro κ _ hκ σ
  let F (j : κ) (y : Cube k) : K :=
    if ∑ i, u i (dot (W i) (sub (σ j) (flipInput y))) =
      ∑ i, u i (dot (W i) (sub (σ j) fun _ => true)) then 1 else 0
  have hF (j : κ) : Expansion ((1 + s*(q^β*m₀))^(q^β-1)) ((q^β-1)*(q^γ-1)) (F j) := by
    have h := reading_expansion hμ hco ω u W (fun l => flipSrc (σ j l))
      (fun v => if v = ∑ i, u i (dot (W i) (sub (σ j) fun _ => true)) then (1:K) else 0)
    simpa only [sub_flip] using h
  have hflip : flipInput (origin k) = fun _ => true := by
    funext i; simp [flipInput, origin]
  have h0 (j : κ) : F j (origin k) ≠ 0 := by
    simp [F, hflip]
  have hw : 2*c*((c*a + (q^β-1)*(q^γ-1))*Fintype.card κ + (c*0+0)*Fintype.card (Fin 0)) < k := by
    refine lt_of_le_of_lt ?_ hk
    simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hκ)
  obtain ⟨y, hy, hne, -⟩ := nonvanishing hc F h0 hF (fun _ : Fin 0 => fun _ => (1:K))
    (fun j => j.elim0) (S₂ := 1) (d₂ := 0) (fun j => j.elim0) ha (le_refl (2^0)) hw
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hy
  refine ⟨flipInput y, ⟨t, ?_⟩, fun j => ?_⟩
  · have : y t = true := by simpa [origin] using ht
    simp [flipInput, this]
  · by_contra hcon
    exact hne j (if_neg hcon)
section Descent
variable {γ' : Type} {ρ : Cube n → γ'}

/-- A blind reading at an input with at least k true bits recurs at a smaller weight. -/
theorem lower (hb : Blind ρ k 1) (x : Cube n) (hx : k ≤ ones x) :
    ∃ y, ones y < ones x ∧ ρ y = ρ x := by
  obtain ⟨β, hβ, hsize⟩ := exists_blocks (univ.filter fun j => x j = true) k 1
    (by rw [← ones_eq_card]; omega)
  have hβ' : ∀ j t, β j = some t → x j = true := fun j t h => by simpa using hβ j t h
  obtain ⟨y, ⟨t, ht⟩, hy⟩ := hb Unit (by simp) (fun _ => down β x)
  have hy := hy ()
  rw [down_top β x hβ'] at hy
  have h1 := down_le β x hβ' y t ht
  have h3 := hsize t
  exact ⟨_, by omega, hy⟩

/-- A blind reading at an input with at least k false bits recurs at a larger weight. -/
theorem upper (hb : Blind ρ k 1) (z : Cube n) (hz : ones z + k ≤ n) :
    ∃ y, ones z < ones y ∧ ρ y = ρ z := by
  obtain ⟨β, hβ, hsize⟩ := exists_blocks (univ.filter fun j => z j = false) k 1
    (by have := zeros_card z; omega)
  have hβ' : ∀ j t, β j = some t → z j = false := fun j t h => by simpa using hβ j t h
  obtain ⟨y, ⟨t, ht⟩, hy⟩ := hb Unit (by simp) (fun _ => up β z)
  have hy := hy ()
  rw [up_top β z hβ'] at hy
  have h1 := up_ge β z hβ' y t ht
  have h3 := hsize t
  exact ⟨_, by omega, hy⟩

/-- Every blind reading occurs at weight below k. -/
theorem low (hb : Blind ρ k 1) (x : Cube n) : ∃ y, ones y < k ∧ ρ y = ρ x := by
  induction h : ones x using Nat.strong_induction_on generalizing x with
  | _ w ih =>
    by_cases hw : ones x < k
    · exact ⟨x, hw, rfl⟩
    · obtain ⟨y, hy, he⟩ := lower hb x (by omega)
      obtain ⟨y', hy', he'⟩ := ih (ones y) (by omega) y rfl
      exact ⟨y', hy', he'.trans he⟩

/-- Every blind reading occurs at weight above n − k. -/
theorem high (hb : Blind ρ k 1) (x : Cube n) : ∃ y, n < ones y + k ∧ ρ y = ρ x := by
  induction h : n - ones x using Nat.strong_induction_on generalizing x with
  | _ w ih =>
    by_cases hw : n < ones x + k
    · exact ⟨x, hw, rfl⟩
    · obtain ⟨y, hy, he⟩ := upper hb x (by omega)
      have hy' := ones_le y
      obtain ⟨y', hy'', he'⟩ := ih (n - ones y) (by omega) y rfl
      exact ⟨y', hy'', he'.trans he⟩
end Descent
end CC2.Problems.Majority.Moduli
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Moduli
open CC2.Majority CC2.Moduli
variable {M μ Q n k s : ℕ}

/-- Reduction of the top sum modulo 2. -/
def hom2 (Q : ℕ) : ZMod (2*Q) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 Q) (ZMod 2)

/-- Reduction of the top sum modulo Q. -/
def homQ (Q : ℕ) : ZMod (2*Q) →+* ZMod Q := ZMod.castHom (dvd_mul_left Q 2) (ZMod Q)

/-- The binary channel. -/
def sum2 (C : Fin s → Row (2*Q) μ n) (x : Cube n) : ZMod 2 := hom2 Q (total C x)

/-- The channel modulo Q. -/
def sumQ (C : Fin s → Row (2*Q) μ n) (x : Cube n) : ZMod Q := homQ Q (total C x)

theorem sumQ_eq (C : Fin s → Row (2*Q) μ n) :
    sumQ C = fun x => ∑ i, (fun z => homQ Q ((C i).table z)) (dot (C i).wire x) := by
  funext x
  simp [sumQ, total, Row.eval, map_sum]

/-- **Normal form.** If the channel modulo Q is blind at some k ≤ ⌈n/2⌉, Majority holds exactly
when the binary channel equals a fixed function α of the channel modulo Q. -/
theorem normal_form [NeZero Q] (hQ : Nat.Coprime 2 Q) {C : Fin s → Row (2*Q) μ n}
    (hC : ComputesMAJ C) (hb : Blind (sumQ C) k 1) (hk : 2*k ≤ n+1) :
    ∃ α : ZMod Q → ZMod 2, ∀ x, n ≤ 2 * ones x ↔ sum2 C x = α (sumQ C x) := by
  haveI : NeZero (2*Q) := ⟨by have := NeZero.ne Q; omega⟩
  obtain ⟨A, hA⟩ := hC
  have inj : ∀ x y, sum2 C x = sum2 C y → sumQ C x = sumQ C y → total C x = total C y :=
    fun x y h1 h2 => cast_pair_injective rfl hQ (dvd_mul_right 2 Q) (dvd_mul_left Q 2) _ _ h1 h2
  have acc : ∀ x, ∃ y, n ≤ 2 * ones y ∧ sumQ C y = sumQ C x := fun x => by
    obtain ⟨y, hy, he⟩ := high hb x
    exact ⟨y, by omega, he⟩
  have rej : ∀ x, ∃ y, ¬ n ≤ 2 * ones y ∧ sumQ C y = sumQ C x := fun x => by
    obtain ⟨y, hy, he⟩ := low hb x
    exact ⟨y, by omega, he⟩
  let α (v : ZMod Q) : ZMod 2 :=
    if h : ∃ y, n ≤ 2 * ones y ∧ sumQ C y = v then sum2 C h.choose else 0
  refine ⟨α, fun x => ?_⟩
  have hex : ∃ y, n ≤ 2 * ones y ∧ sumQ C y = sumQ C x := acc x
  have hα : α (sumQ C x) = sum2 C hex.choose := dif_pos hex
  obtain ⟨hva, hvq⟩ := hex.choose_spec
  obtain ⟨r, hr, hrq⟩ := rej x
  have ne (y : Cube n) (hy : n ≤ 2 * ones y) (hq : sumQ C y = sumQ C x) :
      sum2 C y ≠ sum2 C r := by
    intro h2
    have e := inj y r h2 (hq.trans hrq.symm)
    exact hr ((hA r).mp (e ▸ (hA y).mpr hy))
  have two : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b := by decide
  rw [hα]
  constructor
  · intro hx
    exact two _ _ _ (ne x hx rfl) (ne _ hva hvq)
  · intro h2
    have e := inj x _ h2 hvq.symm
    exact (hA x).mp (e ▸ (hA _).mpr hva)
end CC2.Problems.Majority.Moduli
end
