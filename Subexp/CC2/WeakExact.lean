import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Circuit
import CC2.Degree
import CC2.Model
import CC2.Subexp
import CC2.WeakDegree
import CC2.WeakOR
open Finset
open scoped Classical
namespace CC2.WeakOR
open CC2.WeakDegree
variable {n : ℕ}

/-- The number of true inputs. -/
def ones (x : Cube n) : ℕ := (univ.filter fun j => x j = true).card

theorem ones_origin : ones (origin n) = 0 := by
  simp [ones, origin]

theorem ones_le (x : Cube n) : ones x ≤ n := by
  simpa [ones] using card_le_univ (univ.filter fun j => x j = true)

theorem ones_eq_zero {x : Cube n} (h : ones x = 0) : x = origin n := by
  funext j
  have := filter_eq_empty_iff.mp (card_eq_zero.mp h) (mem_univ j)
  simpa [origin] using this

theorem choose_tele (M c k : ℕ) :
    (M + c).choose (k + 1) = M.choose (k + 1) + ∑ t ∈ range c, (M + t).choose k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← add_assoc, Nat.choose_succ_succ, ih, sum_range_succ]
    omega

/-- **Binomials of the weight.** For naturals N₀, c and k and a set S of inputs, the function
x ↦ C(N₀ + c·|x ∩ S|, k) has degree at most k. Adding an input raises the argument by c, and
C(M + c, k+1) − C(M, k+1) = Σ_{t<c} C(M + t, k) has degree at most k by induction. -/
theorem choose_affine_deg (K : Type) [CommRing K] (c : ℕ) (S : Finset (Fin n)) :
    ∀ (k N₀ : ℕ), (fun x : Cube n =>
      (((N₀ + c * (S.filter fun j => x j = true).card).choose k : ℕ) : K)) ∈ Deg K n k := by
  induction S using Finset.induction_on with
  | empty =>
    intro k N₀
    simpa using const_mem K ((N₀.choose k : ℕ) : K) k
  | @insert j S hj ih =>
    intro k N₀
    cases k with
    | zero => simpa using const_mem K (1 : K) 0
    | succ k =>
      have e : (fun x : Cube n =>
          (((N₀ + c * ((insert j S).filter fun i => x i = true).card).choose (k + 1) : ℕ) : K)) =
          (fun x : Cube n =>
            (((N₀ + c * (S.filter fun i => x i = true).card).choose (k + 1) : ℕ) : K)) +
          mono K {j} * ∑ t ∈ range c, (fun x : Cube n =>
            (((N₀ + t + c * (S.filter fun i => x i = true).card).choose k : ℕ) : K)) := by
        funext x
        simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, mono_single]
        rw [filter_insert]
        cases hx : x j
        · simp
        · have hjn : j ∉ S.filter fun i => x i = true := fun h => hj (mem_filter.mp h).1
          simp only [if_true]
          rw [card_insert_of_not_mem hjn, mul_add, mul_one, ← add_assoc, choose_tele]
          push_cast
          rw [one_mul]
          congr 1
          apply sum_congr rfl
          intro t _
          congr 2
          omega
      rw [e]
      refine add_mem (ih (k + 1) N₀) ?_
      have h1 : mono K {j} ∈ Deg K n 1 := mono_mem K (by simp)
      have h2 : (∑ t ∈ range c, (fun x : Cube n =>
          (((N₀ + t + c * (S.filter fun i => x i = true).card).choose k : ℕ) : K))) ∈ Deg K n k :=
        sum_mem fun t _ => ih k (N₀ + t)
      have h3 := deg_mul K h1 h2
      rwa [Nat.add_comm] at h3

/-- The binomial C(N₀ + c·|x|, k) of the weight has degree at most k. -/
theorem choose_ones_deg (K : Type) [CommRing K] (c k N₀ : ℕ) :
    (fun x : Cube n => (((N₀ + c * ones x).choose k : ℕ) : K)) ∈ Deg K n k :=
  choose_affine_deg K c univ k N₀

/-- The residue modulo 6 with given residues modulo 2 and 3. -/
def lift (u : Bit) (v : Trit) : ZMod 6 := 3 * (u.val : ZMod 6) + 4 * (v.val : ZMod 6)

theorem lift_two : ∀ (u : Bit) (v : Trit), to2 (lift u v) = u := by decide

theorem lift_three : ∀ (u : Bit) (v : Trit), to3 (lift u v) = v := by decide

/-- **Channels suffice.** A binary function of degree at most a and a ternary function of degree
at most b are the two channels of one polynomial over ℤ/6 with binary coefficients of size at most
a and ternary coefficients of size at most b. -/
theorem exists_channels {a b : ℕ} {P : Cube n → Bit} {Q : Cube n → Trit} (hP : P ∈ Deg Bit n a)
    (hQ : Q ∈ Deg Trit n b) :
    ∃ c : Finset (Fin n) → ZMod 6, (∀ T, to2 (c T) ≠ 0 → T.card ≤ a) ∧
      (∀ T, to3 (c T) ≠ 0 → T.card ≤ b) ∧ ∀ x, to2 (eval c x) = P x ∧ to3 (eval c x) = Q x := by
  obtain ⟨p, hp, hpx⟩ := coeffs_of_deg hP
  obtain ⟨q, hq, hqx⟩ := coeffs_of_deg hQ
  refine ⟨fun T => lift (p T) (q T), fun T h => hp T (by rwa [lift_two] at h),
    fun T h => hq T (by rwa [lift_three] at h), fun x => ⟨?_, ?_⟩⟩
  · rw [map_eval, hpx]
    simp only [lift_two]
  · rw [map_eval, hqx]
    simp only [lift_three]

/-- **Functions of the weight have symmetric coefficients.** If the value of a polynomial over ℤ/6
depends only on the number of true inputs, then its coefficients depend only on the size of the
monomial. By induction on the size: the value at the indicator of S is the sum of the coefficients
of the subsets of S, and the proper subsets are already known to depend on their size only. -/
theorem symmetric_of_weight {c : Finset (Fin n) → ZMod 6} (g : ℕ → ZMod 6)
    (h : ∀ x, eval c x = g (ones x)) : Symmetric c := by
  have key : ∀ k, ∃ γ : ℕ → ZMod 6, ∀ S : Finset (Fin n), S.card < k → c S = γ S.card := by
    intro k
    induction k with
    | zero => exact ⟨0, fun S hS => absurd hS (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨γ, hγ⟩ := ih
      refine ⟨Function.update γ k (g k - (∑ m ∈ range (k + 1), k.choose m • γ m - γ k)),
        fun S hS => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hS with hlt | heq
      · rw [Function.update_of_ne hlt.ne]
        exact hγ S hlt
      · rw [heq, Function.update_self]
        have hx : (univ.filter fun j => (fun j : Fin n => decide (j ∈ S)) j = true) = S := by
          ext j
          simp
        have h1 := eval_powerset (RingHom.id (ZMod 6)) c (fun j => decide (j ∈ S))
        simp only [RingHom.id_apply] at h1
        rw [h, hx] at h1
        have ho : ones (fun j : Fin n => decide (j ∈ S)) = k := by
          unfold ones
          rw [hx, heq]
        rw [ho] at h1
        have h2 : ∑ U ∈ S.powerset.erase S, c U =
            ∑ m ∈ range (k + 1), k.choose m • γ m - γ k := by
          rw [sum_congr rfl fun U hU => hγ U (by
            have hU' := mem_erase.mp hU
            rw [← heq]
            exact card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp hU'.2) hU'.1)),
            eq_sub_iff_add_eq', ← heq, ← Finset.sum_powerset_apply_card γ]
          exact Finset.add_sum_erase _ (fun U => γ U.card) (mem_powerset_self S)
        rw [← Finset.add_sum_erase _ _ (mem_powerset_self S), h2] at h1
        exact eq_sub_of_add_eq h1.symm
  intro S S' hS
  obtain ⟨γ, hγ⟩ := key (S.card + 1)
  rw [hγ S (Nat.lt_succ_self _), hγ S' (by omega), hS]

/-- Channels that depend only on the weight give symmetric coefficients. -/
theorem symmetric_of_channels {c : Finset (Fin n) → ZMod 6} (p : ℕ → Bit) (q : ℕ → Trit)
    (h : ∀ x, to2 (eval c x) = p (ones x) ∧ to3 (eval c x) = q (ones x)) : Symmetric c := by
  refine symmetric_of_weight (fun w => lift (p w) (q w)) fun x => ?_
  have h0 : eval c x - lift (p (ones x)) (q (ones x)) = 0 :=
    (crt_maps _).mp ⟨by rw [map_sub, (h x).1, lift_two, sub_self],
      by rw [map_sub, (h x).2, lift_three, sub_self]⟩
  exact sub_eq_zero.mp h0

/-- **Symmetric representations from weight channels.** Let p and q be functions of the weight
whose compositions with the weight have binary degree at most a and ternary degree at most b. If
both vanish at weight 0 and have no other common zero weight up to n, then some polynomial over
ℤ/6 with symmetric coefficients and these channel degrees weakly represents OR on n inputs. -/
theorem weights_design {a b : ℕ} (p : ℕ → Bit) (q : ℕ → Trit)
    (hP : (fun x : Cube n => p (ones x)) ∈ Deg Bit n a)
    (hQ : (fun x : Cube n => q (ones x)) ∈ Deg Trit n b) (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hpq : ∀ w, w ≤ n → p w = 0 → q w = 0 → w = 0) :
    ∃ c : Finset (Fin n) → ZMod 6, Represents c ∧ (∀ T, to2 (c T) ≠ 0 → T.card ≤ a) ∧
      (∀ T, to3 (c T) ≠ 0 → T.card ≤ b) ∧ Symmetric c := by
  obtain ⟨c, h2, h3, hc⟩ := exists_channels hP hQ
  refine ⟨c, fun x => ?_, h2, h3, symmetric_of_channels p q hc⟩
  rw [← crt_maps, (hc x).1, (hc x).2]
  constructor
  · rintro ⟨h, h'⟩
    exact ones_eq_zero (hpq _ (ones_le x) h h')
  · rintro rfl
    rw [ones_origin]
    exact ⟨hp0, hq0⟩

/-- Lucas for the lowest block of binary digits: for a < 2^m, C(2^m·q + r, a) ≡ C(r, a) mod 2. -/
theorem choose_two_pow (m q r a : ℕ) (ha : a < 2 ^ m) :
    (((2 ^ m * q + r).choose a : ℕ) : ZMod 2) = ((r.choose a : ℕ) : ZMod 2) := by
  rw [Nat.add_choose_eq, Nat.cast_sum, sum_eq_single (0, a)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = a := by simpa using hij
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        exact absurd (by simp at hsum; simp [hsum]) hne
      · exact h0
    obtain ⟨u, hu⟩ := @choose_dvd 2 ⟨Nat.prime_two⟩ m q i hi0 (by omega)
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
    simp only [hu, Nat.cast_mul, h2, zero_mul]
  · intro hmem
    exact absurd (by simp) hmem

/-- C(2^m − 1, a) is odd for a < 2^m. -/
theorem choose_pred_two_pow (m : ℕ) :
    ∀ a, a < 2 ^ m → (((2 ^ m - 1).choose a : ℕ) : ZMod 2) = 1 := by
  intro a
  induction a with
  | zero => intro _; simp
  | succ a ih =>
    intro ha
    have h1 := ih (by omega)
    have hp : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
    have hs := Nat.choose_succ_succ' (2 ^ m - 1) a
    rw [hp] at hs
    obtain ⟨u, hu⟩ := @choose_dvd 2 ⟨Nat.prime_two⟩ m 1 (a + 1) (Nat.succ_pos a) ha
    rw [mul_one] at hu
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
    have hc : (((2 ^ m).choose (a + 1) : ℕ) : ZMod 2) = 0 := by
      simp only [hu, Nat.cast_mul, h2, zero_mul]
    rw [hs, Nat.cast_add, h1] at hc
    have key : ∀ y : ZMod 2, 1 + y = 0 → y = 1 := by decide
    exact key _ hc
end CC2.WeakOR
