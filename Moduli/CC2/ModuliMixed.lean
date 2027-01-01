import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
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
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.CompositeChannels
import CC2.CompositeModel
import CC2.CompositeZeros
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliSuperlinear
open Finset
noncomputable section
namespace CC2.Moduli
variable {M μ μ' q β α ρ n s : ℕ}

/-- A row modulo a divisor μ of μ' as a row modulo μ'. -/
def Row.lift (h : μ ∣ μ') (g : Row M μ n) : Row M μ' n :=
  ⟨fun j => ((g.wire j).cast : ZMod μ'), fun z => g.table (ZMod.castHom h (ZMod μ) z)⟩

theorem Row.lift_eval (h : μ ∣ μ') (g : Row M μ n) (x : Cube n) :
    (g.lift h).eval x = g.eval x := by
  have hw : (ZMod.castHom h (ZMod μ)) ∘ (fun j => ((g.wire j).cast : ZMod μ')) = g.wire := by
    funext j
    exact ZMod.ringHom_rightInverse (ZMod.castHom h (ZMod μ)) (g.wire j)
  change g.table (ZMod.castHom h (ZMod μ) (dot (fun j => ((g.wire j).cast : ZMod μ')) x)) =
    g.table (dot g.wire x)
  rw [← Composite.dot_hom,hw]

/-- A row with its own bottom modulus. -/
structure AnyRow (M n : ℕ) where
  modulus : ℕ
  wire : Fin n → ZMod modulus
  table : ZMod modulus → ZMod M

def AnyRow.eval (g : AnyRow M n) (x : Cube n) : ZMod M := g.table (dot g.wire x)

/-- The sum of the rows modulo M lies in the accepting set exactly on the all-ones input. -/
def ComputesAny (C : Fin s → AnyRow M n) :=
  ∃ accept : Set (ZMod M), ∀ x, (∑ i, (C i).eval x) ∈ accept ↔ ∀ i, x i = true

def AnyRow.toRow (g : AnyRow M n) (h : g.modulus ∣ μ) : Row M μ n :=
  (⟨g.wire,g.table⟩ : Row M g.modulus n).lift h

theorem AnyRow.toRow_eval (g : AnyRow M n) (h : g.modulus ∣ μ) (x : Cube n) :
    (g.toRow h).eval x = g.eval x := Row.lift_eval h _ x

theorem computes_any (C : Fin s → AnyRow M n) (hC : ComputesAny C)
    (h : ∀ i, (C i).modulus ∣ μ) : Computes (fun i => (C i).toRow (h i)) := by
  obtain ⟨S,hS⟩ := hC
  refine ⟨S,fun x => ?_⟩
  rw [← hS x]
  simp only [AnyRow.toRow_eval]
section Mixed
variable [Fact q.Prime]

/-- **Mixed bottom moduli, quantitative form.** Let q be an odd prime and μ = 2^α·ρ with ρ ≥ 3.
For all large n, every circuit for AND with top modulus 2q^β whose s rows have moduli dividing μ
satisfies n·ρᴸ < D·(L+1)^(2^α+3)·(ρ−1)ᴸ·s, L = ⌊log₂ n⌋. -/
theorem any_quantitative (hq2 : q ≠ 2) (hμ2 : 2^α * ρ = μ) (hρ : 3 ≤ ρ) (β : ℕ) :
    ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → AnyRow (2*q^β) n), (∀ i, (C i).modulus ∣ μ) →
      ComputesAny C →
      n*ρ^(Nat.log 2 n) < D*(Nat.log 2 n+1)^(2^α+3)*(ρ-1)^(Nat.log 2 n)*s := by
  obtain ⟨D,N₀,h⟩ := quantitative hq2 hμ2 hρ β
  exact ⟨D,N₀,fun n hn s C hd hC => h n hn s _ (computes_any C hC hd)⟩

/-- **Mixed bottom moduli.** If all row moduli divide one μ ≥ 3, circuits for AND with top modulus
2q^β need superlinearly many rows. -/
theorem any_superlinear (hq2 : q ≠ 2) (hμ : 3 ≤ μ) (β c₀ : ℕ) :
    ∃ N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → AnyRow (2*q^β) n), (∀ i, (C i).modulus ∣ μ) →
      ComputesAny C → c₀*n < s := by
  obtain ⟨N₀,h⟩ := superlinear_any hq2 hμ β c₀
  exact ⟨N₀,fun n hn s C hd hC => h n hn s _ (computes_any C hC hd)⟩

/-- **Bounded bottom moduli.** If every row modulus lies between 1 and B, circuits for AND with
top modulus 2q^β need superlinearly many rows. -/
theorem bounded_superlinear (hq2 : q ≠ 2) (B β c₀ : ℕ) :
    ∃ N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → AnyRow (2*q^β) n),
      (∀ i, 1 ≤ (C i).modulus ∧ (C i).modulus ≤ B) → ComputesAny C → c₀*n < s := by
  have h3 : 3 ≤ (B+3).factorial := (Nat.le_add_left 3 B).trans (Nat.self_le_factorial _)
  obtain ⟨N₀,h⟩ := any_superlinear hq2 h3 β c₀
  exact ⟨N₀,fun n hn s C hb hC => h n hn s C
    (fun i => Nat.dvd_factorial (hb i).1 ((hb i).2.trans (Nat.le_add_right B 3))) hC⟩

/-- **MOD(2q^β) over MOD_μ gates, quantitative form.** -/
theorem mgate_quantitative (hq2 : q ≠ 2) (hμ2 : 2^α * ρ = μ) (hρ : 3 ≤ ρ) (β : ℕ) :
    ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → MGate (2*q^β) μ n), MGate.ComputesAND C →
      n*ρ^(Nat.log 2 n) < D*(Nat.log 2 n+1)^(2^α+3)*(ρ-1)^(Nat.log 2 n)*s := by
  obtain ⟨D,N₀,h⟩ := quantitative hq2 hμ2 hρ β
  exact ⟨D,N₀,fun n hn s C hC => h n hn s _ (MGate.computes C hC)⟩

/-- **The odd part of the bottom modulus.** Let ρ be the odd part of μ and 2^α its power of two.
If ρ ≥ 3 then n·ρᴸ < D·(L+1)^(2^α+3)·(ρ−1)ᴸ·s for all large n. -/
theorem odd_part_quantitative (hq2 : q ≠ 2) (hρ : 3 ≤ ordCompl[2] μ) (β : ℕ) :
    ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Row (2*q^β) μ n), Computes C →
      n*(ordCompl[2] μ)^(Nat.log 2 n) <
        D*(Nat.log 2 n+1)^(ordProj[2] μ+3)*(ordCompl[2] μ-1)^(Nat.log 2 n)*s :=
  quantitative hq2 (Nat.ordProj_mul_ordCompl_eq_self μ 2) hρ β

/-- **MOD(2q^β), quantitative form.** For every odd prime q and β ≥ 1, all large n satisfy
n·(q^β)ᴸ < D·(L+1)⁵·(q^β−1)ᴸ·s for depth-two MOD(2q^β) circuits computing AND. -/
theorem prime_power_quantitative (hq2 : q ≠ 2) (hβ : β ≠ 0) :
    ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Composite.Gate (2*q^β) n), Composite.ComputesAND C →
      n*(q^β)^(Nat.log 2 n) < D*(Nat.log 2 n+1)^5*(q^β-1)^(Nat.log 2 n)*s := by
  have hq3 : 3 ≤ q := Composite.three_le hq2
  have hρ : 3 ≤ q^β := hq3.trans (Nat.le_self_pow hβ q)
  obtain ⟨D,N₀,h⟩ := quantitative (α := 1) (ρ := q^β) (μ := 2*q^β) hq2 (by ring) hρ β
  exact ⟨D,N₀,fun n hn s C hC => h n hn s _ (computes_ofGate C hC)⟩
end Mixed
end CC2.Moduli
end

open Finset
noncomputable section
namespace CC2.Moduli
variable {M μ μ' q β α ρ n s : ℕ}

/-- **MOD18, quantitative form.** For all large n, n·9ᴸ < D·(L+1)⁵·8ᴸ·s, so the exponent is
log₂(9/4) ≈ 1.17. -/
theorem mod18_quantitative : ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Composite.Gate 18 n),
    Composite.ComputesAND C → n*9^(Nat.log 2 n) < D*(Nat.log 2 n+1)^5*8^(Nat.log 2 n)*s :=
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  prime_power_quantitative (q := 3) (β := 2) (by norm_num) (by norm_num)

/-- **MOD6 over MOD5, quantitative form.** For all large n, n·5ᴸ < D·(L+1)⁴·4ᴸ·s, so the
exponent is log₂(5/2) ≈ 1.32. -/
theorem mod6_over_mod5_quantitative : ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → MGate 6 5 n),
    MGate.ComputesAND C → n*5^(Nat.log 2 n) < D*(Nat.log 2 n+1)^4*4^(Nat.log 2 n)*s :=
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  mgate_quantitative (q := 3) (α := 0) (ρ := 5) (μ := 5) (by norm_num) (by norm_num)
    (by norm_num) 1
end CC2.Moduli
end
