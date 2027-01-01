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
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.Model
import CC2.ModuliRounds
import CC2.ModuliRows
import CC2.ModuliShift
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CC2.Moduli
variable {μ Q q γ m₀ n w s d d' M M' : ℕ} {K : Type} [Field K]

theorem expansion_mono {f : Cube n → K} (h : Expansion M d f) (hM : M ≤ M') (hd : d ≤ d') :
    Expansion M' d' f := by
  obtain ⟨I,fi,z,a,hc,ha,hf⟩ := h
  exact ⟨I,fi,z,a,hc.trans hM,fun i => (ha i).mono hd,hf⟩

theorem expansion_zero : Expansion 0 d (0 : Cube n → K) :=
  ⟨Fin 0,inferInstance,fun i => i.elim0,fun i => i.elim0,by simp,fun i => i.elim0,
    fun x => by simp⟩

theorem expansion_sum {ι : Type} (T : Finset ι) (v : ι → Cube n → K)
    (h : ∀ i ∈ T, Expansion M d (v i)) : Expansion (T.card*M) d (∑ i ∈ T, v i) := by
  induction T using Finset.induction_on with
  | empty => simpa using expansion_zero (K := K) (n := n) (d := d)
  | @insert i T hi ih =>
    rw [sum_insert hi,card_insert_of_not_mem hi,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact (h i (mem_insert_self i T)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- A function killed by (X−1)^(k+1), composed with a sum of rows modulo Q, is a polynomial of
degree at most k in functions of single rows. -/
theorem sum_expansion [NeZero Q] {ι : Type} {S₀ d₀ : ℕ} (r : ι → Cube w → ZMod Q)
    (hr : ∀ i (g : ZMod Q → K), Expansion S₀ d₀ (fun y => g (r i y))) (T : Finset ι) :
    ∀ (k : ℕ) (h : ZMod Q → K) (z : ZMod Q), act ((X - 1 : K[X])^(k+1)) h = 0 →
      Expansion ((1 + T.card*(Q*S₀))^k) (k*d₀) (fun y => h (z + ∑ i ∈ T, r i y)) := by
  induction T using Finset.induction_on with
  | empty =>
    intro k h z _
    simp only [sum_empty,add_zero,card_empty,zero_mul,one_pow]
    exact (Low.const (h z)).expand
  | @insert i T hi ih =>
    intro k h z hk
    have hx : 1 + (insert i T).card*(Q*S₀) = (1 + T.card*(Q*S₀)) + Q*S₀ := by
      rw [card_insert_of_not_mem hi]; ring
    rw [hx]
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
      simpa using ih 0 h z hk
    | succ k =>
      have hk' (t : ZMod Q) : act ((X - 1 : K[X])^(k+1)) (h' t) = 0 := by
        change act ((X - 1 : K[X])^(k+1)) (act (X^t.val - 1 : K[X]) h) = 0
        obtain ⟨P,hP⟩ := sub_one_dvd_pow_sub_one (X : K[X]) t.val
        rw [← act_mul,hP,
          show (X - 1 : K[X])^(k+1) * ((X - 1) * P) = P * (X - 1)^(k+1+1) by ring,
          act_mul,hk,act_zero]
      have e1 := ih (k+1) h z hk
      have e2 (t : ZMod Q) : Expansion (S₀*(1 + T.card*(Q*S₀))^k) ((k+1)*d₀)
          (lamp t * (fun y => h' t (z + ∑ j ∈ T, r j y))) := by
        have hm := (hr i (fun a => if a = t then 1 else 0)).mul (ih k (h' t) z (hk' t))
        exact expansion_mono hm le_rfl
          (by have : (k+1)*d₀ = d₀ + k*d₀ := by ring
              omega)
      have e3 := expansion_sum univ _ (fun t _ => e2 t)
      have e4 := e1.add e3
      refine expansion_mono e4 ?_ le_rfl
      rw [card_univ,ZMod.card]
      calc (1 + T.card*(Q*S₀))^(k+1) + Q*(S₀*(1 + T.card*(Q*S₀))^k)
          = ((1 + T.card*(Q*S₀)) + Q*S₀)*(1 + T.card*(Q*S₀))^k := by ring
        _ ≤ ((1 + T.card*(Q*S₀)) + Q*S₀)*((1 + T.card*(Q*S₀)) + Q*S₀)^k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) k)
        _ = ((1 + T.card*(Q*S₀)) + Q*S₀)^(k+1) := by ring

/-- **Spread of the top channel.** Let μ = q^γ·m₀ with m₀ prime to q and let K have
characteristic q and a faithful character of ℤ/m₀. Every function h of the sum of tables modulo
q^β has an expansion with (1 + s·q^β·m₀)^(q^β−1) frequencies and degree (q^β−1)(q^γ−1) along
every affine family of forms modulo μ. -/
theorem spread_of_tables [Fact q.Prime] [CharP K q] [NeZero m₀] (hμ : q^γ * m₀ = μ)
    (hco : Nat.Coprime (q^γ) m₀) (ω : Wave (ZMod m₀) K) (β : ℕ)
    (u : Fin s → ZMod μ → ZMod (q^β)) (h : ZMod (q^β) → K) :
    Spread ((1 + s*(q^β*m₀))^(q^β-1)) ((q^β-1)*(q^γ-1)) (fun r => h (∑ i, u i (r i))) := by
  haveI : NeZero (q^β) := ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩
  have hpos : 0 < q^β := Nat.pos_of_ne_zero (NeZero.ne _)
  have hkill : act ((X - 1 : K[X])^(q^β - 1 + 1)) h = 0 := by
    rw [Nat.sub_add_cancel hpos]
    apply act_of_dvd
    rw [sub_pow_char_pow_of_commute q β (Commute.all _ _),one_pow]
  intro z w V
  have key := sum_expansion (K := K) (S₀ := m₀) (d₀ := q^γ-1)
    (fun i (y : Cube w) => u i (z i + dot (V i) y))
    (fun i g => row_expansion hμ hco ω (V i) (fun t => g (u i (z i + t)))) univ (q^β-1) h 0 hkill
  simpa [card_univ] using key
end CC2.Moduli
end
