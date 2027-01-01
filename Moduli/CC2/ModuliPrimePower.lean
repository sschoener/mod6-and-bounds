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
import CC2.Degree
import CC2.Goal
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliShift
import CC2.WeakDegree
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CC2.Moduli
open CC2.GateBound
variable {μ Q p q α β γ n w s d a c S d₁ N : ℕ} {K : Type} [Field K]

/-- A function killed by (X−1)^(k+1), composed with a sum of rows modulo Q, has degree at most
k·d₀ when every function of a single row has degree at most d₀. -/
theorem sum_low [NeZero Q] {ι : Type} {d₀ : ℕ} (r : ι → Cube w → ZMod Q)
    (hr : ∀ i (g : ZMod Q → K), Low d₀ (fun y => g (r i y))) (T : Finset ι) :
    ∀ (k : ℕ) (h : ZMod Q → K) (z : ZMod Q), act ((X - 1 : K[X])^(k+1)) h = 0 →
      Low (k*d₀) (fun y => h (z + ∑ i ∈ T, r i y)) := by
  induction T using Finset.induction_on with
  | empty =>
    intro k h z _
    simp only [sum_empty,add_zero]
    exact Low.const (h z)
  | @insert i T hi ih =>
    intro k h z hk
    let lamp (t : ZMod Q) : Cube w → K := fun y => if r i y = t then 1 else 0
    let h' (t : ZMod Q) : ZMod Q → K := act (X^t.val - 1 : K[X]) h
    have split : (fun y => h (z + ∑ j ∈ insert i T, r j y)) =
        (fun y => h (z + ∑ j ∈ T, r j y)) +
          ∑ t : ZMod Q, lamp t * (fun y => h' t (z + ∑ j ∈ T, r j y)) := by
      funext y
      simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,lamp,h',act_diff,sum_insert hi]
      rw [Finset.sum_eq_single (r i y)]
      · rw [if_pos rfl,one_mul,ZMod.natCast_zmod_val,add_sub_cancel]
        congr 1; ring
      · intro t _ ht; rw [if_neg (Ne.symm ht),zero_mul]
      · intro hn; exact absurd (mem_univ _) hn
    rw [split]
    cases k with
    | zero =>
      have hz (t : ZMod Q) : h' t = 0 := by
        change act (X^t.val - 1 : K[X]) h = 0
        obtain ⟨P,hP⟩ := sub_one_dvd_pow_sub_one (X : K[X]) t.val
        rw [hP,mul_comm,act_mul]
        simp only [zero_add,pow_one] at hk
        rw [hk,act_zero]
      have hz0 : (∑ t : ZMod Q, lamp t * (fun y => h' t (z + ∑ j ∈ T, r j y))) = 0 := by
        apply Finset.sum_eq_zero; intro t _; funext y; simp [hz]
      rw [hz0,add_zero]
      exact ih 0 h z hk
    | succ k =>
      have hk' (t : ZMod Q) : act ((X - 1 : K[X])^(k+1)) (h' t) = 0 := by
        change act ((X - 1 : K[X])^(k+1)) (act (X^t.val - 1 : K[X]) h) = 0
        obtain ⟨P,hP⟩ := sub_one_dvd_pow_sub_one (X : K[X]) t.val
        rw [← act_mul,hP,
          show (X - 1 : K[X])^(k+1) * ((X - 1) * P) = P * (X - 1)^(k+1+1) by ring,
          act_mul,hk,act_zero]
      have e1 := ih (k+1) h z hk
      have e2 (t : ZMod Q) : Low ((k+1)*d₀)
          (lamp t * (fun y => h' t (z + ∑ j ∈ T, r j y))) := by
        have hm := (hr i (fun a => if a = t then 1 else 0)).mul (ih k (h' t) z (hk' t))
        exact hm.mono (by have : (k+1)*d₀ = d₀ + k*d₀ := by ring
                          omega)
      exact e1.add (Low.sum univ _ (fun t _ => e2 t))

/-- **Bounded degree.** Over a field of characteristic q, suppose every function of a single row
modulo q^β has degree at most d₀. Then every function of the sum of the rows has degree at most
(q^β−1)·d₀. -/
theorem rows_low [Fact q.Prime] [CharP K q] {ι : Type} [Fintype ι] {d₀ : ℕ} (β : ℕ)
    (r : ι → Cube n → ZMod (q^β)) (hr : ∀ i (g : ZMod (q^β) → K), Low d₀ (fun x => g (r i x)))
    (h : ZMod (q^β) → K) : Low ((q^β-1)*d₀) (fun x : Cube n => h (∑ i, r i x)) := by
  haveI : NeZero (q^β) := ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩
  have hpos : 0 < q^β := Nat.pos_of_ne_zero (NeZero.ne _)
  have hkill : act ((X - 1 : K[X])^(q^β - 1 + 1)) h = 0 := by
    rw [Nat.sub_add_cancel hpos]
    apply act_of_dvd
    rw [sub_pow_char_pow_of_commute q β (Commute.all _ _),one_pow]
  have key := sum_low (K := K) r hr univ (q^β-1) h 0 hkill
  simpa using key

/-- Negating the inputs keeps the degree. -/
theorem low_flip {f : Cube n → K} (h : Low d f) : Low d (fun x => f (flipInput x)) := by
  induction h with
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | atom a S hs v hv =>
    exact Low.atom a S hs (fun i b => v i (!b)) (fun i hi => (hv i hi).symm)

/-- Sums of pure tensors with at most d nonconstant factors are spanned by the monomials of
degree at most d. -/
theorem deg_of_low {f : Cube n → K} (h : Low d f) : f ∈ WeakDegree.Deg K n d := by
  induction h with
  | add _ _ h₁ h₂ => exact add_mem h₁ h₂
  | atom a S hs v hv =>
    refine WeakDegree.deg_mono K hs (WeakDegree.deg_local K S _ ?_)
    intro x y hxy
    show a * ∏ i, v i (x i) = a * ∏ i, v i (y i)
    congr 1
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · rw [hxy i hi]
    · cases x i <;> cases y i <;> simp [hv i hi]

/-- The point mass at the origin of a cube of dimension N has degree N. -/
theorem delta_not_low (hd : d < N) : ¬ Low d (WeakDegree.delta K N) :=
  fun h => WeakDegree.delta_not_mem K hd (deg_of_low h)

/-- **Score.** For a circuit computing AND, the sum of the rows on negated inputs takes its value
at the origin only at the origin. -/
theorem score_zero {M : ℕ} (C : Fin s → Row M μ n) (h : Computes C) (x : Cube n) :
    (∑ i, ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))) = 0 ↔ x = origin n := by
  obtain ⟨S,hS⟩ := h
  rw [sum_sub_distrib]
  constructor
  · intro hx
    have he := sub_eq_zero.mp hx
    have hm := (hS (flipInput (origin n))).mpr (fun i => by simp [flipInput,origin])
    rw [← he,hS] at hm
    funext i
    simpa [flipInput,origin] using hm i
  · rintro rfl
    exact sub_self _

/-- The rows on negated inputs, normalized at the origin and read through φ, are tables of the
forms. -/
theorem shifted_sum {M : ℕ} {R : Type} [CommRing R] (φ : ZMod M →+* R) (C : Fin s → Row M μ n)
    (x : Cube n) :
    (∑ i, (φ ((C i).table ((∑ j, (C i).wire j) - dot (C i).wire x))
      - φ ((C i).table (∑ j, (C i).wire j)))) =
      φ (∑ i, ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))) := by
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  have h0 : dot (C i).wire (origin n) = 0 := by simp [dot,origin]
  rw [map_sub]
  simp only [Row.eval,Composite.flip_dot',h0,sub_zero]

/-- The first component of the Chinese remainder isomorphism is reduction modulo A. -/
theorem crt_fst {A B : ℕ} (hAB : Nat.Coprime A B) (hA : A ∣ A*B) (r : ZMod (A*B)) :
    (ZMod.chineseRemainder hAB r).1 = ZMod.castHom hA (ZMod A) r := by
  have h1 : (RingHom.fst (ZMod A) (ZMod B)).comp (ZMod.chineseRemainder hAB).toRingHom =
      ZMod.castHom hA (ZMod A) := Subsingleton.elim _ _
  rw [← h1]; rfl

/-- The second component of the Chinese remainder isomorphism is reduction modulo B. -/
theorem crt_snd {A B : ℕ} (hAB : Nat.Coprime A B) (hB : B ∣ A*B) (r : ZMod (A*B)) :
    (ZMod.chineseRemainder hAB r).2 = ZMod.castHom hB (ZMod B) r := by
  have h1 : (RingHom.snd (ZMod A) (ZMod B)).comp (ZMod.chineseRemainder hAB).toRingHom =
      ZMod.castHom hB (ZMod B) := Subsingleton.elim _ _
  rw [← h1]; rfl

/-- A residue modulo A·B, A and B coprime, vanishes exactly when both reductions vanish. -/
theorem crt_zero {A B : ℕ} (hAB : Nat.Coprime A B) (hA : A ∣ A*B) (hB : B ∣ A*B)
    (r : ZMod (A*B)) :
    (ZMod.castHom hA (ZMod A) r = 0 ∧ ZMod.castHom hB (ZMod B) r = 0) ↔ r = 0 := by
  constructor
  · rintro ⟨ha,hb⟩
    apply (ZMod.chineseRemainder hAB).injective
    rw [map_zero]
    exact Prod.ext ((crt_fst hAB hA r).trans ha) ((crt_snd hAB hB r).trans hb)
  · rintro rfl; exact ⟨map_zero _,map_zero _⟩
end CC2.Moduli
end
