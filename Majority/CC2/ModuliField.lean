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
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Fourier
import CC2.ModuliRows
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {q m₀ : ℕ}

/-- The number of nonzero elements of the field with q^φ(m₀) elements. -/
def unitCount (q m₀ : ℕ) := q^(Nat.totient m₀) - 1

/-- **A field for every modulus.** For a prime q and m₀ ≥ 1 prime to q, the field with q^φ(m₀)
elements has characteristic q and carries a faithful character of ℤ/m₀. -/
theorem exists_wave [Fact q.Prime] [NeZero m₀] (hco : Nat.Coprime q m₀) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K q) (_ : Fintype Kˣ),
      Fintype.card Kˣ = unitCount q m₀ ∧ Nonempty (Wave (ZMod m₀) K) := by
  have hq : q.Prime := Fact.out
  have he : Nat.totient m₀ ≠ 0 := (Nat.totient_pos.mpr (NeZero.pos m₀)).ne'
  haveI : Fintype (GaloisField q (Nat.totient m₀))ˣ := Fintype.ofFinite _
  have hcard : Nat.card (GaloisField q (Nat.totient m₀)) = q^(Nat.totient m₀) :=
    GaloisField.card q _ he
  have hunits : Fintype.card (GaloisField q (Nat.totient m₀))ˣ = q^(Nat.totient m₀) - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, hcard]
  refine ⟨GaloisField q (Nat.totient m₀), inferInstance, inferInstance, inferInstance, hunits, ?_⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField q (Nat.totient m₀))ˣ)
  have hord : orderOf g = q^(Nat.totient m₀) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hunits]
  have hone : 1 ≤ q^(Nat.totient m₀) := Nat.one_le_pow _ _ hq.pos
  have hdvd : m₀ ∣ q^(Nat.totient m₀) - 1 :=
    (Nat.modEq_iff_dvd' hone).mp (Nat.ModEq.pow_totient hco).symm
  have hqe : q^(Nat.totient m₀) - 1 ≠ 0 := by
    have h2 : 2^1 ≤ q^(Nat.totient m₀) :=
      (Nat.pow_le_pow_left hq.two_le 1).trans
        (Nat.pow_le_pow_right hq.pos (Nat.pos_of_ne_zero he))
    omega
  have hquot : (q^(Nat.totient m₀) - 1)/m₀ ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hqe) hdvd) (NeZero.pos m₀)
    omega
  have hζ : orderOf (g ^ ((q^(Nat.totient m₀) - 1)/m₀)) = m₀ := by
    rw [orderOf_pow_of_dvd hquot (by rw [hord]; exact Nat.div_dvd_of_dvd hdvd), hord,
      Nat.div_div_self hdvd hqe]
  have hne : ((m₀ : ℕ) : GaloisField q (Nat.totient m₀)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (GaloisField q (Nat.totient m₀)) q]
    intro hd
    exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hco hd)
  exact ⟨Wave.ofRoot _ hζ hne⟩
end CC2.Moduli
end
