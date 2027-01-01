import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Active
import CC2.CompositeChannels
import CC2.CompositeGrowth
import CC2.CompositeRounds
import CC2.CompositeZeros
import CC2.Degree
import CC2.GateBound
import CC2.Model
import CC2.Rigidity
import CC2.Subexp
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
open CC2.GateBound CC2.GateBound.Growth.Intervals
variable {q n m t w s a r k l d : ℕ} {K : Type} [Field K]

def Crosses (a : Fin t → Bit) (b : Fin t → K) :=
  ∀ w : Cube t, dot a w = 0 → (∀ i, w i = true → b i = 0) → w = origin t

def fold (a : Fin t → Bit) (b : Fin t → K) (p : Bit → K → Bit) (c : Bit) (z : K) :=
  ∑ u, p (dot a u + c) (dot b u + z)

theorem cancels_q (a : Fin t → Bit) (b : Fin t → K) (p : Bit → K → Bit)
    (h : ¬ Crosses a b) (c : Bit) (z : K) : fold a b p c z = 0 := by
  unfold Crosses at h
  push_neg at h
  obtain ⟨w,ha,hb,hw⟩ := h
  let flip (u : Cube t) (i : Fin t) := xor (u i) (w i)
  apply sum_involution (fun u _ => flip u)
  · intro u _
    have h1 : dot a (flip u) = dot a u := by
      conv => rhs; rw [← add_zero (dot a u),← ha]
      unfold dot
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases hu : u i <;> cases hv : w i <;>
        simp [flip,hu,hv,show ∀ z : Bit, z+z=0 by decide]
    have h2 : dot b (flip u) = dot b u := by
      apply sum_congr rfl; intro i _
      cases hv : w i
      · simp [flip,hv]
      · simp [hb i hv]
    rw [h1,h2]
    exact (show ∀ z : Bit, z+z=0 by decide) _
  · intro u _ _ h
    apply hw
    funext i
    have e := congrFun h i
    cases hu : u i <;> cases hv : w i <;> simp [flip,hu,hv,origin] at *
  · exact fun _ _ => mem_univ _
  · intro u _; funext i; simp [flip]

theorem silent_q (a : Fin t → Bit) (b : Fin t → K) (h : Crosses a b) :
    ∀ i j, b i = 0 → b j = 0 → i = j := by
  have hh (i : Fin t) (hi : b i = 0) : a i = 1 := by
    by_contra hn
    have hz : a i = 0 := (show ∀ z : Bit, z ≠ 1 → z = 0 by decide) _ hn
    have he := h (fun k => decide (k = i)) (by simp [dot,hz]) (by simpa using hi)
    have hf := congrFun he i
    simp [origin] at hf
  intro i j hi hj
  by_contra hn
  let w (k : Fin t) := decide (k = i ∨ k = j)
  have he : dot a w = 0 := by
    have aux (k : Fin t) : (if w k then a k else 0) =
        (if k=i then a i else 0) + (if k=j then a j else 0) := by
      by_cases hki : k=i
      · subst k; simp [w,hn]
      by_cases hkj : k=j
      · subst k; simp [w,Ne.symm hn]
      simp [w,hki,hkj]
    simp_rw [dot,aux,sum_add_distrib]
    simp [hh i hi,hh j hj,show (1:Bit)+1=0 by decide]
  have e := h w he (by intro k hk; simp [w] at hk; rcases hk with rfl|rfl <;> assumption)
  have hf := congrFun e i
  simp [w,origin] at hf

/-- **Parity contradiction.** No isolating pair can vanish in Q on a cube on which every row
has two silent switches. -/
theorem impossible_q (A : Fin s → Fin n → Bit) (B : Fin s → Fin n → K)
    (p : Fin s → Bit → K → Bit) {Q : Cube n → K}
    (iso : Isolates (origin n) (pSum A B p) Q)
    {f : Cube t → Cube n} (hf : Face f) (ht : 0 < t)
    (hz : ∀ x, Q (f x) = 0) (hs : ∀ i, Twice (B i) f) : False := by
  choose U hu using fun i => hf.tied.linear (A i)
  choose V hv using fun i => hf.tied.linear (B i)
  have hc : ∑ x, pSum A B p (f x) = 0 := by
    unfold pSum
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    have hn : ¬ Crosses (U i) (V i) := by
      intro h
      obtain ⟨j,l,hne,hj,hl⟩ := hs i
      rw [hv] at hj hl
      simp [dot,single] at hj hl
      exact hne (silent_q _ _ h j l hj hl)
    simpa only [fold,hu,hv,add_zero] using cancels_q _ _ (p i) hn 0 0
  have he (x) : pSum A B p (f x) = 1 - (if x = origin t then 1 else 0) := by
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

theorem pSum_tied {f : Cube l → Cube n} (hf : Tied f) (A : Fin s → Fin n → Bit)
    (B : Fin s → Fin n → K) (p : Fin s → Bit → K → Bit) :
    ∃ (A' : Fin s → Fin l → Bit) (B' : Fin s → Fin l → K),
      pSum A B p ∘ f = pSum A' B' p ∧ ∀ v : Fin s → Bit → K → K, qSum A B v ∘ f = qSum A' B' v := by
  choose A' ha using fun i => hf.linear (A i)
  choose B' hb using fun i => hf.linear (B i)
  exact ⟨A',B',by funext x; simp [pSum,ha,hb],fun v => by funext x; simp [qSum,ha,hb]⟩
variable [Fact q.Prime]

/-- **Finite gate bound for isolating channels over 𝔽₂ and 𝔽_q.** For every number of rounds k
and every d ≥ 2, with 1 + (2s)^(q−1) ≤ 2ᵃ. -/
theorem finite_bound_q (h2 : q ≠ 2) (hd : 2 ≤ d) (A : Fin s → Fin n → Bit)
    (B : Fin s → Fin n → ZMod q) (p : Fin s → Bit → ZMod q → Bit)
    (v : Fin s → Bit → ZMod q → ZMod q)
    (iso : Isolates (origin n) (pSum A B p) (qSum A B v))
    (hs : 1+(s*2)^(q-1) ≤ 2^a) (k : ℕ) :
    n < used q d a k + 2*(2*(q-1)^2*((a+q)*(2^k*4))+1) +
      8*(q-1)^2*((((q-1)*d+q)^k*(s*d))/(q*d)^k) := by
  by_contra! hroom
  have pos : 0 < (q*d)^k := by
    have := (prime_q (q := q)).pos
    positivity
  generalize hX : (((q-1)*d+q)^k*(s*d))/(q*d)^k = X at hroom
  let z := 2*(q-1)^2*((a+q)*(2^k*4)) + 1 + 4*(q-1)^2*X
  have space : used q d a k + 2*z ≤ n := by
    have : 2*z = 2*(2*(q-1)^2*((a+q)*(2^k*4))+1) + 8*(q-1)^2*X := by
      unfold z; ring
    omega
  have ht := pad_tied space
  have hi := iso.tie ht (pad_inj space)
  obtain ⟨A',B',hp,hq⟩ := pSum_tied ht A B p
  rw [hp,hq v] at hi
  have hr (b : ℕ) (hb : (q*d)^k*b ≤ ((q-1)*d+q)^k*(s*d)) :
      2*(q-1)^2*((a+q)*(2^k*4) + 2*b) < z := by
    have hh := (Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_comm b _).le.trans hb)
    rw [hX] at hh
    unfold z
    have : 2*(q-1)^2*((a+q)*(2^k*4) + 2*b) = 2*(q-1)^2*((a+q)*(2^k*4)) + 4*(q-1)^2*b := by ring
    rw [this]
    have := Nat.mul_le_mul_left (4*(q-1)^2) hh
    omega
  obtain ⟨f,hf,hz,htw⟩ := finish_q h2 hd A' B' v ((hi _).mpr rfl).2 hs hr
  exact impossible_q A' B' p hi hf (by omega) hz htw
end CC2.Composite
end
