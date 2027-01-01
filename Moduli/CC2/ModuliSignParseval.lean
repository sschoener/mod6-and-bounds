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
import Mathlib.Data.Sym.Card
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
import CC2.Circuit
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliSign
import CC2.ModuliSignUpper
import CC2.Subexp
open Finset
open scoped Classical
namespace CC2.Moduli.Over2
variable {n s : ℕ}

/-- The sign of an input over 𝔽₃: 1 for a true input and −1 for a false one. -/
def sg (x : Cube n) (j : Fin n) : ZMod 3 := if x j then 1 else -1

theorem sg_mul_self (x : Cube n) (j : Fin n) : sg x j * sg x j = 1 := by
  unfold sg; split_ifs <;> decide

/-- The character of a set of inputs. -/
def chi (u : Finset (Fin n)) (x : Cube n) : ZMod 3 := ∏ j ∈ u, sg x j

theorem chi_eq (u : Finset (Fin n)) (x : Cube n) :
    chi u x = ∏ j, if j ∈ u then sg x j else 1 := by
  unfold chi
  rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem chi_mul (u v : Finset (Fin n)) (x : Cube n) :
    chi u x * chi v x = chi (symmDiff u v) x := by
  rw [chi_eq, chi_eq, chi_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hu : j ∈ u <;> by_cases hv : j ∈ v <;>
    simp [Finset.mem_symmDiff, hu, hv, sg_mul_self]

theorem chi_sum (u : Finset (Fin n)) :
    ∑ x : Cube n, chi u x = if u = ∅ then 2^n else 0 := by
  have h : ∑ x : Cube n, chi u x
      = ∏ j : Fin n, ∑ b : Bool, (if j ∈ u then (if b then (1:ZMod 3) else -1) else 1) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [chi_eq]
    rfl
  rw [h]
  by_cases hu : u = ∅
  · subst hu
    simp
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hu
    rw [if_neg hu]
    refine Finset.prod_eq_zero (mem_univ j) ?_
    simp [hj]

/-- The coefficient of a character in the square of a combination of characters. -/
theorem coeff (d : Finset (Fin n) → ZMod 3) (w : Finset (Fin n)) :
    ∑ x : Cube n, (∑ u, d u * chi u x) * (∑ u, d u * chi u x) * chi w x
      = 2^n * ∑ u, d u * d (symmDiff u w) := by
  have e : ∀ x : Cube n, (∑ u, d u * chi u x) * (∑ u, d u * chi u x) * chi w x
      = ∑ u, ∑ v, d u * d v * chi (symmDiff (symmDiff u v) w) x := by
    intro x
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← chi_mul, ← chi_mul]
    ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  have e2 : ∀ v : Finset (Fin n), ∑ x : Cube n, d u * d v * chi (symmDiff (symmDiff u v) w) x
      = if v = symmDiff u w then 2^n * (d u * d (symmDiff u w)) else 0 := by
    intro v
    rw [← Finset.mul_sum, chi_sum]
    by_cases hv : v = symmDiff u w
    · subst hv
      have : symmDiff (symmDiff u (symmDiff u w)) w = ∅ := by
        rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff, symmDiff_self]; rfl
      rw [if_pos this, if_pos rfl]; ring
    · have : symmDiff (symmDiff u v) w ≠ ∅ := by
        intro h0
        apply hv
        have h1 : symmDiff u v = w := by
          rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at h0; exact h0
        rw [← h1, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
      rw [if_neg this, if_neg hv, mul_zero]
  rw [Finset.sum_congr rfl (fun v _ => e2 v), Finset.sum_ite_eq' univ (symmDiff u w),
    if_pos (mem_univ _)]

theorem chi_empty (x : Cube n) : chi (∅ : Finset (Fin n)) x = 1 := Finset.prod_empty

theorem chi_true (u : Finset (Fin n)) : chi u (fun _ => true) = 1 := by
  unfold chi sg; simp

theorem chi_sq (u : Finset (Fin n)) (x : Cube n) : chi u x * chi u x = 1 := by
  rw [chi_mul, symmDiff_self, Finset.bot_eq_empty]; exact chi_empty x

theorem sq_cases : ∀ v : ZMod 3, v * v = 1 → v = 1 ∨ v = -1 := by decide

theorem chi_cases (u : Finset (Fin n)) (x : Cube n) : chi u x = 1 ∨ chi u x = -1 :=
  sq_cases _ (chi_sq u x)

/-- The point mass at the all-ones input contains every character with coefficient 1. -/
theorem delta_sum (w : Finset (Fin n)) :
    ∑ x : Cube n, (if ∀ i, x i = true then (1:ZMod 3) else 0) * chi w x = 1 := by
  rw [Finset.sum_eq_single (fun _ => true)]
  · rw [if_pos (fun _ => rfl), chi_true, mul_one]
  · intro x _ hx
    rw [if_neg (fun h => hx (funext h)), zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- The coefficients of the square of a combination of characters that is ±1 on a hyperplane
through the all-ones input, except at that input, and 0 elsewhere. -/
theorem sq_sum (d : Finset (Fin n) → ZMod 3) (h w : Finset (Fin n))
    (hΦ : ∀ x : Cube n, (∑ u, d u * chi u x) * (∑ u, d u * chi u x)
      = 2 + 2 * chi h x - (if ∀ i, x i = true then 1 else 0)) :
    2^n * ∑ u, d u * d (symmDiff u w)
      = (if w = ∅ then 2 * 2^n else 0) + (if h = w then 2 * 2^n else 0) - 1 := by
  rw [← coeff]
  have e : ∀ x : Cube n, (∑ u, d u * chi u x) * (∑ u, d u * chi u x) * chi w x
      = 2 * chi w x + 2 * chi (symmDiff h w) x
        - (if ∀ i, x i = true then (1:ZMod 3) else 0) * chi w x := by
    intro x; rw [hΦ x, ← chi_mul]; ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, chi_sum, chi_sum, delta_sum]
  have hw : symmDiff h w = ∅ ↔ h = w := by rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  simp only [hw, mul_ite, mul_zero]

/-- The number of nonzero coefficients, read modulo 3. -/
theorem sum_sq_card (d : Finset (Fin n) → ZMod 3) :
    ∑ u, d u * d u = ((univ.filter fun u => d u ≠ 0).card : ZMod 3) := by
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases trit_cases (d u) with h0 | h1
  · rw [h0, if_neg (fun h => h rfl), mul_zero]
  · rw [h1, if_pos (fun h => by rw [h] at h1; exact absurd h1 (by decide))]

/-- Sets that are symmetric differences of two distinct members of S. -/
theorem pairs_cover (S W : Finset (Finset (Fin n)))
    (hW : ∀ w ∈ W, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ symmDiff a b = w) :
    W.card ≤ S.card.choose 2 := by
  rw [← Sym2.card_image_offDiag]
  refine (Finset.card_le_card (t := (S.offDiag.image Sym2.mk).image
    (Sym2.lift ⟨fun a b => symmDiff a b, fun a b => symmDiff_comm a b⟩)) ?_).trans
    Finset.card_image_le
  intro w hw
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hW w hw
  rw [Finset.mem_image]
  refine ⟨Sym2.mk (a, b),
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩, ?_⟩
  rfl

/-- **A combination of characters over 𝔽₃ that vanishes only at the all-ones input.** With σ
nonzero coefficients, σ·2ⁿ ≡ 2ⁿ − 1 modulo 3 and 2ⁿ ≤ 1 + C(σ,2). -/
theorem full_core (c : Finset (Fin n) → ZMod 3)
    (iso : ∀ x : Cube n, (∑ u, c u * chi u x = 0) ↔ ∀ i, x i = true) :
    2^n ≤ 1 + (univ.filter fun u => c u ≠ 0).card.choose 2 ∧
    ((univ.filter fun u => c u ≠ 0).card : ZMod 3) * 2^n = 2^n - 1 := by
  have hΦ : ∀ x : Cube n, (∑ u, c u * chi u x) * (∑ u, c u * chi u x)
      = 2 + 2 * chi ∅ x - (if ∀ i, x i = true then 1 else 0) := by
    intro x
    rw [chi_empty]
    by_cases hx : ∀ i, x i = true
    · rw [if_pos hx, (iso x).mpr hx]; decide
    · rw [if_neg hx]
      rcases trit_cases (∑ u, c u * chi u x) with h0 | h1
      · exact absurd ((iso x).mp h0) hx
      · rw [h1]; decide
  have h3 : (3 : ZMod 3) = 0 := by decide
  constructor
  · have hcov : ((univ : Finset (Finset (Fin n))).erase ∅).card
        ≤ (univ.filter fun u => c u ≠ 0).card.choose 2 := by
      refine pairs_cover _ _ (fun w hw => ?_)
      have hw0 : w ≠ ∅ := Finset.ne_of_mem_erase hw
      have e := sq_sum c ∅ w hΦ
      rw [if_neg hw0, if_neg (fun h => hw0 h.symm), zero_add, zero_sub] at e
      have hne : ∑ u, c u * c (symmDiff u w) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at e; exact absurd e (by decide)
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      refine ⟨u, Finset.mem_filter.mpr ⟨mem_univ _, left_ne_zero_of_mul hu⟩, symmDiff u w,
        Finset.mem_filter.mpr ⟨mem_univ _, right_ne_zero_of_mul hu⟩, ?_, ?_⟩
      · intro h
        apply hw0
        have : symmDiff u (symmDiff u w) = symmDiff u u := by rw [← h]
        rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff] at this
        rw [this]; rfl
      · rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin] at hcov
    have := Nat.one_le_two_pow (n := n)
    omega
  · have e := sq_sum c ∅ ∅ hΦ
    rw [if_pos rfl] at e
    have e2 : ∑ u, c u * c (symmDiff u ∅) = ∑ u, c u * c u :=
      Finset.sum_congr rfl (fun u _ => by rw [← Finset.bot_eq_empty, symmDiff_bot])
    rw [e2, sum_sq_card] at e
    linear_combination e + 2^n * h3

theorem sd_both {a : Fin n} {s t : Finset (Fin n)} (hs : a ∈ s) (ht : a ∈ t) :
    a ∉ symmDiff s t := fun hm => by
  rcases Finset.mem_symmDiff.mp hm with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact h2 ht
  · exact h2 hs

theorem sd_none {a : Fin n} {s t : Finset (Fin n)} (hs : a ∉ s) (ht : a ∉ t) :
    a ∉ symmDiff s t := fun hm => by
  rcases Finset.mem_symmDiff.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hs h1
  · exact ht h1

theorem sd_left {a : Fin n} {s t : Finset (Fin n)} (hs : a ∈ s) (ht : a ∉ t) :
    a ∈ symmDiff s t := Finset.mem_symmDiff.mpr (Or.inl ⟨hs, ht⟩)

theorem sd_right {a : Fin n} {s t : Finset (Fin n)} (hs : a ∉ s) (ht : a ∈ t) :
    a ∈ symmDiff s t := Finset.mem_symmDiff.mpr (Or.inr ⟨ht, hs⟩)

/-- Multiplying by 1 + χ_h adds to every coefficient the one shifted by h. -/
theorem twist_sum (c : Finset (Fin n) → ZMod 3) (h : Finset (Fin n)) (x : Cube n) :
    ∑ u, (c u + c (symmDiff u h)) * chi u x = (1 + chi h x) * ∑ u, c u * chi u x := by
  have e1 : ∑ u, c (symmDiff u h) * chi u x = chi h x * ∑ u, c u * chi u x := by
    rw [Finset.mul_sum, ← Equiv.sum_comp (Function.Involutive.toPerm
      (fun u : Finset (Fin n) => symmDiff u h) (symmDiff_left_involutive h))
      (fun v => chi h x * (c v * chi v x))]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    show c (symmDiff u h) * chi u x = chi h x * (c (symmDiff u h) * chi (symmDiff u h) x)
    rw [← chi_mul u h x]
    have := chi_sq h x
    linear_combination (- c (symmDiff u h) * chi u x) * this
  simp only [add_mul]
  rw [Finset.sum_add_distrib, e1]; ring

/-- The square of the twisted combination. -/
theorem twist_sq (c : Finset (Fin n) → ZMod 3) (h : Finset (Fin n))
    (iso : ∀ x : Cube n, (chi h x = 1 ∧ ∑ u, c u * chi u x = 0) ↔ ∀ i, x i = true)
    (x : Cube n) :
    (∑ u, (c u + c (symmDiff u h)) * chi u x) * (∑ u, (c u + c (symmDiff u h)) * chi u x)
      = 2 + 2 * chi h x - (if ∀ i, x i = true then 1 else 0) := by
  rw [twist_sum]
  by_cases hx : ∀ i, x i = true
  · obtain ⟨h1, h2⟩ := (iso x).mpr hx
    rw [if_pos hx, h1, h2]; decide
  · rw [if_neg hx]
    rcases chi_cases h x with h1 | h1
    · rcases trit_cases (∑ u, c u * chi u x) with g0 | g1
      · exact absurd ((iso x).mp ⟨h1, g0⟩) hx
      · rw [h1]
        linear_combination (4 : ZMod 3) * g1
    · rw [h1]; ring

/-- A set of frequencies that is invariant under the shift by h splits into two halves. -/
theorem twist_card (d : Finset (Fin n) → ZMod 3) (h : Finset (Fin n)) (j₀ : Fin n)
    (hj : j₀ ∈ h) (hd : ∀ u, d (symmDiff u h) = d u) :
    (univ.filter fun u => d u ≠ 0).card
      = 2 * ((univ.filter fun u => d u ≠ 0).filter fun u => j₀ ∉ u).card := by
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := univ.filter fun u => d u ≠ 0) (fun u => j₀ ∉ u)
  have hbij : ((univ.filter fun u => d u ≠ 0).filter fun u => j₀ ∉ u).card
      = ((univ.filter fun u => d u ≠ 0).filter fun u => ¬ j₀ ∉ u).card := by
    refine Finset.card_bij (fun u _ => symmDiff u h) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huD, huj⟩ := Finset.mem_filter.mp hu
      have hdu : d u ≠ 0 := (Finset.mem_filter.mp huD).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, by rw [hd]; exact hdu⟩, ?_⟩
      rw [not_not]; exact sd_right huj hj
    · intro u₁ _ u₂ _ he
      exact symmDiff_left_injective h he
    · intro v hv
      obtain ⟨hvD, hvj⟩ := Finset.mem_filter.mp hv
      rw [not_not] at hvj
      have hdv : d v ≠ 0 := (Finset.mem_filter.mp hvD).2
      exact ⟨symmDiff v h, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_univ _, by rw [hd]; exact hdv⟩, sd_both hvj hj⟩,
        symmDiff_symmDiff_cancel_right h v⟩
  omega

/-- Every nonempty set without j₀ is a symmetric difference of two frequencies without j₀. -/
theorem twist_cover (d : Finset (Fin n) → ZMod 3) (h w : Finset (Fin n)) (j₀ : Fin n)
    (hj : j₀ ∈ h) (hd : ∀ u, d (symmDiff u h) = d u) (hw0 : w ≠ ∅) (hwj : j₀ ∉ w)
    (hne : ∑ u, d u * d (symmDiff u w) ≠ 0) :
    ∃ a ∈ (univ.filter fun u => d u ≠ 0).filter fun u => j₀ ∉ u,
      ∃ b ∈ (univ.filter fun u => d u ≠ 0).filter fun u => j₀ ∉ u,
        a ≠ b ∧ symmDiff a b = w := by
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hu1 : d u ≠ 0 := left_ne_zero_of_mul hu
  have hu2 : d (symmDiff u w) ≠ 0 := right_ne_zero_of_mul hu
  have mem : ∀ v, d v ≠ 0 → j₀ ∉ v →
      v ∈ (univ.filter fun u => d u ≠ 0).filter fun u => j₀ ∉ u := fun v h1 h2 =>
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩
  by_cases huj : j₀ ∈ u
  · have key : symmDiff (symmDiff u h) (symmDiff (symmDiff u w) h) = w := by
      rw [symmDiff_comm (symmDiff u w) h, ← symmDiff_assoc, symmDiff_symmDiff_cancel_right,
        symmDiff_symmDiff_cancel_left]
    refine ⟨symmDiff u h, mem _ (by rw [hd]; exact hu1) (sd_both huj hj),
      symmDiff (symmDiff u w) h, mem _ (by rw [hd]; exact hu2) (sd_both (sd_left huj hwj) hj),
      ?_, key⟩
    intro hab; apply hw0
    rw [← key, hab, symmDiff_self]; rfl
  · have key : symmDiff u (symmDiff u w) = w := symmDiff_symmDiff_cancel_left u w
    refine ⟨u, mem _ hu1 huj, symmDiff u w, mem _ hu2 (sd_none huj hwj), ?_, key⟩
    intro hab; apply hw0
    rw [← key, ← hab, symmDiff_self]; rfl

/-- **A combination of characters over 𝔽₃ that vanishes only at the all-ones input of a
hyperplane.** Let h be a nonempty set of inputs. Suppose the combination with coefficients c
vanishes at the all-ones input and nowhere else on the hyperplane χ_h = 1. Then some σ, at
most the number of nonzero coefficients, has σ·2^(n+1) ≡ 2^(n+1) − 1 modulo 3 and
2^(n−1) ≤ 1 + C(σ,2). Here σ is the number of characters of the hyperplane with a nonzero
coefficient. -/
theorem hyperplane_core (c : Finset (Fin n) → ZMod 3) (h : Finset (Fin n)) (j₀ : Fin n)
    (hj : j₀ ∈ h)
    (iso : ∀ x : Cube n, (chi h x = 1 ∧ ∑ u, c u * chi u x = 0) ↔ ∀ i, x i = true) :
    ∃ σ, σ ≤ (univ.filter fun u => c u ≠ 0).card ∧ 2^(n-1) ≤ 1 + σ.choose 2 ∧
      (σ : ZMod 3) * 2^(n+1) = 2^(n+1) - 1 := by
  have hd : ∀ u, c (symmDiff u h) + c (symmDiff (symmDiff u h) h) = c u + c (symmDiff u h) := by
    intro u; rw [symmDiff_symmDiff_cancel_right, add_comm]
  have hΦ := twist_sq c h iso
  refine ⟨((univ.filter fun u => c u + c (symmDiff u h) ≠ 0).filter fun u => j₀ ∉ u).card,
    ?_, ?_, ?_⟩
  · refine (Finset.card_le_card (t := (univ.filter fun u => c u ≠ 0).image
      (fun u => if j₀ ∈ u then symmDiff u h else u)) ?_).trans Finset.card_image_le
    intro a ha
    obtain ⟨haD, haj⟩ := Finset.mem_filter.mp ha
    have had : c a + c (symmDiff a h) ≠ 0 := (Finset.mem_filter.mp haD).2
    rw [Finset.mem_image]
    by_cases hca : c a ≠ 0
    · exact ⟨a, Finset.mem_filter.mpr ⟨mem_univ _, hca⟩, if_neg haj⟩
    · have hca' : c a = 0 := not_not.mp hca
      have hc2 : c (symmDiff a h) ≠ 0 := by
        intro h0; apply had; rw [hca', h0, add_zero]
      refine ⟨symmDiff a h, Finset.mem_filter.mpr ⟨mem_univ _, hc2⟩, ?_⟩
      show (if j₀ ∈ symmDiff a h then symmDiff (symmDiff a h) h else symmDiff a h) = a
      rw [if_pos (sd_right haj hj), symmDiff_symmDiff_cancel_right]
  · have hcov : (((univ : Finset (Fin n)).erase j₀).powerset.erase ∅).card
        ≤ ((univ.filter fun u => c u + c (symmDiff u h) ≠ 0).filter
            fun u => j₀ ∉ u).card.choose 2 := by
      refine pairs_cover _ _ (fun w hw => ?_)
      have hw0 : w ≠ ∅ := Finset.ne_of_mem_erase hw
      have hwj : j₀ ∉ w := fun hmem =>
        Finset.not_mem_erase j₀ univ (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hw) hmem)
      have hwh : h ≠ w := fun e => hwj (e ▸ hj)
      have e := sq_sum (fun u => c u + c (symmDiff u h)) h w hΦ
      rw [if_neg hw0, if_neg hwh, zero_add, zero_sub] at e
      refine twist_cover (fun u => c u + c (symmDiff u h)) h w j₀ hj hd hw0 hwj ?_
      intro h0; rw [h0, mul_zero] at e; exact absurd e (by decide)
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
      Finset.card_erase_of_mem (mem_univ j₀), Finset.card_univ, Fintype.card_fin] at hcov
    have := Nat.one_le_two_pow (n := n - 1)
    omega
  · have e := sq_sum (fun u => c u + c (symmDiff u h)) h ∅ hΦ
    have hh : h ≠ ∅ := Finset.ne_empty_of_mem hj
    rw [if_pos rfl, if_neg hh, add_zero] at e
    have e2 : ∑ u, (c u + c (symmDiff u h)) * (c (symmDiff u ∅) + c (symmDiff (symmDiff u ∅) h))
        = ∑ u, (c u + c (symmDiff u h)) * (c u + c (symmDiff u h)) :=
      Finset.sum_congr rfl (fun u _ => by rw [← Finset.bot_eq_empty, symmDiff_bot])
    rw [e2, sum_sq_card (fun u => c u + c (symmDiff u h)),
      twist_card (fun u => c u + c (symmDiff u h)) h j₀ hj hd] at e
    push_cast at e
    linear_combination e

/-- The character of T in terms of the number of false inputs in T. -/
theorem chi_false (T : Finset (Fin n)) (x : Cube n) :
    chi T x = if (∑ j ∈ T, (if x j then (0 : ZMod 2) else 1)) = 0 then 1 else -1 := by
  refine Finset.induction_on T ?_ ?_
  · rw [chi_empty, Finset.sum_empty, if_pos rfl]
  · intro a s ha ih
    have hF : ∀ F : ZMod 2, (-1 : ZMod 3) * (if F = 0 then 1 else -1)
        = if 1 + F = 0 then 1 else -1 := by decide
    unfold chi at ih ⊢
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    unfold sg
    by_cases hx : x a = true
    · rw [if_pos hx, if_pos hx, one_mul, zero_add]
    · rw [if_neg hx, if_neg hx]; exact hF _

/-- A linear form modulo 2 in terms of the number of false inputs on its support. -/
theorem dot_false (a : Fin n → ZMod 2) (x : Cube n) :
    dot a x = ∑ j, a j
      + ∑ j ∈ univ.filter (fun j => a j = 1), (if x j then (0 : ZMod 2) else 1) := by
  have h2 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  unfold dot
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases h2 (a j) with h0 | h1
  · rw [h0, if_neg (show ¬ (0 : ZMod 2) = 1 by decide), add_zero, ite_self]
  · rw [h1, if_pos rfl]
    by_cases hx : x j = true
    · rw [if_pos hx, if_pos hx, add_zero]
    · rw [if_neg hx, if_neg hx]; decide

/-- The residue modulo 3 of a MOD2 gate is a constant plus a multiple of one character. -/
theorem gate_three (g : MGate 6 2 n) :
    ∃ α β : ZMod 3, ∀ x : Cube n,
      to3 (g.eval x) = α + β * chi (univ.filter fun j => g.wire j = 1) x := by
  have h2 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨2 * ((if (∑ j, g.wire j + 0) + g.bias ∈ g.accept then to3 g.weight else 0)
        + (if (∑ j, g.wire j + 1) + g.bias ∈ g.accept then to3 g.weight else 0)),
      2 * ((if (∑ j, g.wire j + 0) + g.bias ∈ g.accept then to3 g.weight else 0)
        - (if (∑ j, g.wire j + 1) + g.bias ∈ g.accept then to3 g.weight else 0)), fun x => ?_⟩
  unfold MGate.eval
  rw [dot_false, chi_false, apply_ite to3, map_zero]
  rcases h2 (∑ j ∈ univ.filter (fun j => g.wire j = 1), (if x j then (0 : ZMod 2) else 1))
    with h0 | h1
  · rw [h0, if_pos rfl]
    linear_combination (-(if (∑ j, g.wire j + 0) + g.bias ∈ g.accept
      then to3 g.weight else 0)) * h3
  · rw [h1, if_neg (show ¬ (1 : ZMod 2) = 0 by decide)]
    linear_combination (-(if (∑ j, g.wire j + 1) + g.bias ∈ g.accept
      then to3 g.weight else 0)) * h3

/-- The residue modulo 2 of a MOD2 gate is affine in the number of false inputs. -/
theorem gate_two (g : MGate 6 2 n) :
    ∃ γ ρ : ZMod 2, ∀ x : Cube n,
      to2 (g.eval x) = γ + ρ * ∑ j ∈ univ.filter (fun j => g.wire j = 1),
        (if x j then (0 : ZMod 2) else 1) := by
  have h2 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  refine ⟨if (∑ j, g.wire j + 0) + g.bias ∈ g.accept then to2 g.weight else 0,
      (if (∑ j, g.wire j + 1) + g.bias ∈ g.accept then to2 g.weight else 0)
        - (if (∑ j, g.wire j + 0) + g.bias ∈ g.accept then to2 g.weight else 0), fun x => ?_⟩
  unfold MGate.eval
  rw [dot_false, apply_ite to2, map_zero]
  rcases h2 (∑ j ∈ univ.filter (fun j => g.wire j = 1), (if x j then (0 : ZMod 2) else 1))
    with h0 | h1
  · rw [h0, mul_zero]; exact (add_zero _).symm
  · rw [h1]; ring

/-- A sum modulo 2 of multiples of counts of false inputs is one such count. -/
theorem affine_two (ρ : Fin s → ZMod 2) (T : Fin s → Finset (Fin n)) :
    ∃ h : Finset (Fin n), ∀ x : Cube n,
      ∑ i, ρ i * ∑ j ∈ T i, (if x j then (0 : ZMod 2) else 1)
        = ∑ j ∈ h, (if x j then (0 : ZMod 2) else 1) := by
  have h2 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  refine ⟨univ.filter fun j => (∑ i, if j ∈ T i then ρ i else 0) = 1, fun x => ?_⟩
  have e : ∀ i, ρ i * ∑ j ∈ T i, (if x j then (0 : ZMod 2) else 1)
      = ∑ j, (if j ∈ T i then ρ i else 0) * (if x j then (0 : ZMod 2) else 1) := by
    intro i
    rw [Finset.mul_sum]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_mul]
  rcases h2 (∑ i, if j ∈ T i then ρ i else 0) with h0 | h1
  · rw [h0, zero_mul, if_neg (show ¬ (0 : ZMod 2) = 1 by decide)]
  · rw [h1, one_mul, if_pos rfl]

/-- A constant plus multiples of characters as a combination of distinct characters. -/
theorem gates_sum (A : ZMod 3) (β : Fin s → ZMod 3) (T : Fin s → Finset (Fin n)) (x : Cube n) :
    ∑ u, ((if u = ∅ then A else 0) + ∑ i, if u = T i then β i else 0) * chi u x
      = A + ∑ i, β i * chi (T i) x := by
  simp only [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single ∅]
    · rw [if_pos rfl, chi_empty, mul_one]
    · intro u _ hu; rw [if_neg hu, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single (T i)]
    · rw [if_pos rfl]
    · intro u _ hu; rw [if_neg hu, zero_mul]
    · intro h; exact absurd (mem_univ _) h

/-- The combination has at most s + 1 nonzero coefficients. -/
theorem gates_card (A : ZMod 3) (β : Fin s → ZMod 3) (T : Fin s → Finset (Fin n)) :
    (univ.filter fun u => (if u = ∅ then A else 0) + ∑ i, (if u = T i then β i else 0) ≠ 0).card
      ≤ s + 1 := by
  refine (Finset.card_le_card (t := insert ∅ (univ.image T)) ?_).trans
    ((Finset.card_insert_le _ _).trans ?_)
  · intro u hu
    have hne := (Finset.mem_filter.mp hu).2
    by_contra hmem
    rw [Finset.mem_insert, not_or] at hmem
    apply hne
    rw [if_neg hmem.1, zero_add]
    refine Finset.sum_eq_zero (fun i _ => if_neg (fun e => hmem.2 ?_))
    exact Finset.mem_image.mpr ⟨i, mem_univ _, e.symm⟩
  · have := Finset.card_image_le (s := (univ : Finset (Fin s))) (f := T)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega

/-- Powers of 2 modulo 3. -/
theorem pow_two_three (m : ℕ) : (2 : ZMod 3)^m = if Even m then 1 else 2 := by
  induction m with
  | zero => rw [pow_zero, if_pos (by decide)]
  | succ m ih =>
    rw [pow_succ, ih]
    by_cases hm : Even m
    · rw [if_pos hm, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr hm), one_mul]
    · rw [if_neg hm, if_pos (by rw [Nat.even_add_one]; exact hm)]; decide

/-- The congruence σ·2^m ≡ 2^m − 1 modulo 3 as a residue of σ. -/
theorem residue_of (σ m : ℕ) (e : (σ : ZMod 3) * 2^m = 2^m - 1) :
    σ % 3 = if Even m then 0 else 2 := by
  rw [pow_two_three] at e
  by_cases hm : Even m
  · rw [if_pos hm] at e ⊢
    have h0 : (σ : ZMod 3) = 0 := by linear_combination e
    have := (CharP.cast_eq_zero_iff (ZMod 3) 3 σ).mp h0
    omega
  · rw [if_neg hm] at e ⊢
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h0 : ((σ + 1 : ℕ) : ZMod 3) = 0 := by
      push_cast
      linear_combination 2 * e + (1 - (σ : ZMod 3)) * h3
    have := (CharP.cast_eq_zero_iff (ZMod 3) 3 (σ + 1)).mp h0
    omega

/-- The residues modulo 2 and modulo 3 determine a residue modulo 6. -/
theorem crt6 : ∀ a b : ZMod 6, a = b ↔ (to2 a = to2 b ∧ to3 a = to3 b) := by decide
end CC2.Moduli.Over2

open Finset
open scoped Classical
namespace CC2.Moduli
open Over2
variable {n s : ℕ}

/-- **MOD6 over MOD2 gates: the count of characters and its residue modulo 3.** Let a MOD6
gate over s weighted MOD2 gates compute AND on n inputs. The residue modulo 2 of the sum is
affine. On the set where it takes its value at the all-ones input, the residue modulo 3 is a
combination of σ ≤ s + 1 distinct characters that vanishes only at that input. If the set is a
hyperplane, then 2^(n−1) ≤ 1 + C(σ,2) and σ·2^(n+1) ≡ 2^(n+1) − 1 modulo 3. If it is the whole
cube, then 2ⁿ ≤ 1 + C(σ,2) and σ·2ⁿ ≡ 2ⁿ − 1 modulo 3. -/
theorem mod6_over_mod2_parseval (C : Fin s → MGate 6 2 n) (hC : MGate.ComputesAND C) :
    ∃ σ, σ ≤ s + 1 ∧
      ((2^(n-1) ≤ 1 + σ.choose 2 ∧ σ % 3 = if Even n then 2 else 0) ∨
       (2^n ≤ 1 + σ.choose 2 ∧ σ % 3 = if Even n then 0 else 2)) := by
  obtain ⟨bias, acc, hacc⟩ := hC
  have hV : ∀ x : Cube n,
      (∑ i, (C i).eval x = ∑ i, (C i).eval (fun _ => true)) ↔ ∀ i, x i = true := by
    intro x
    constructor
    · intro e
      refine (hacc x).mp ?_
      rw [e]
      exact (hacc (fun _ => true)).mpr (fun _ => rfl)
    · intro hx
      have : x = fun _ => true := funext hx
      rw [this]
  obtain ⟨T, hT⟩ : ∃ T : Fin s → Finset (Fin n),
      ∀ i, T i = univ.filter fun j => (C i).wire j = 1 := ⟨_, fun _ => rfl⟩
  have g3 : ∀ i, ∃ α β : ZMod 3, ∀ x : Cube n, to3 ((C i).eval x) = α + β * chi (T i) x :=
    fun i => by rw [hT i]; exact gate_three (C i)
  have g2 : ∀ i, ∃ γ ρ : ZMod 2, ∀ x : Cube n,
      to2 ((C i).eval x) = γ + ρ * ∑ j ∈ T i, (if x j then (0 : ZMod 2) else 1) :=
    fun i => by rw [hT i]; exact gate_two (C i)
  choose α β hαβ using g3
  choose γ ρ hγρ using g2
  obtain ⟨h, hh⟩ := affine_two ρ T
  have h2 : ∀ x : Cube n, to2 (∑ i, (C i).eval x)
      = ∑ i, γ i + ∑ j ∈ h, (if x j then (0 : ZMod 2) else 1) := by
    intro x
    rw [map_sum, Finset.sum_congr rfl (fun i _ => hγρ i x), Finset.sum_add_distrib, hh x]
  have h2one : to2 (∑ i, (C i).eval (fun _ => true)) = ∑ i, γ i := by
    rw [h2, Finset.sum_eq_zero (fun j _ => if_pos rfl), add_zero]
  have h3 : ∀ x : Cube n, to3 (∑ i, (C i).eval x)
      = ∑ i, α i + ∑ i, β i * chi (T i) x := by
    intro x
    rw [map_sum, Finset.sum_congr rfl (fun i _ => hαβ i x), Finset.sum_add_distrib]
  obtain ⟨A, hA⟩ : ∃ A : ZMod 3, A = ∑ i, α i - to3 (∑ i, (C i).eval (fun _ => true)) :=
    ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : Finset (Fin n) → ZMod 3,
      ∀ u, c u = (if u = ∅ then A else 0) + ∑ i, if u = T i then β i else 0 :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ x : Cube n, ∑ u, c u * chi u x
      = to3 (∑ i, (C i).eval x) - to3 (∑ i, (C i).eval (fun _ => true)) := by
    intro x
    rw [Finset.sum_congr rfl (fun u _ => by rw [hcdef u]), gates_sum A β T x, h3 x, hA]; ring
  have hcard : (univ.filter fun u => c u ≠ 0).card ≤ s + 1 := by
    rw [Finset.filter_congr (fun u _ => by rw [hcdef u])]
    exact gates_card A β T
  have iso : ∀ x : Cube n, (chi h x = 1 ∧ ∑ u, c u * chi u x = 0) ↔ ∀ i, x i = true := by
    intro x
    rw [← hV x, crt6, hc x, sub_eq_zero, h2 x, h2one, chi_false]
    constructor
    · rintro ⟨e1, e2⟩
      refine ⟨?_, e2⟩
      by_cases hz : (∑ j ∈ h, (if x j then (0 : ZMod 2) else 1)) = 0
      · rw [hz, add_zero]
      · rw [if_neg hz] at e1; exact absurd e1 (by decide)
    · rintro ⟨e1, e2⟩
      refine ⟨?_, e2⟩
      have hz : (∑ j ∈ h, (if x j then (0 : ZMod 2) else 1)) = 0 :=
        add_left_cancel (a := ∑ i, γ i) (by rw [add_zero]; exact e1)
      rw [if_pos hz]
  by_cases hh0 : h = ∅
  · have iso' : ∀ x : Cube n, (∑ u, c u * chi u x = 0) ↔ ∀ i, x i = true := by
      intro x
      rw [← iso x, hh0, chi_empty]
      exact ⟨fun e => ⟨rfl, e⟩, fun e => e.2⟩
    obtain ⟨r1, r2⟩ := full_core c iso'
    exact ⟨_, hcard, Or.inr ⟨r1, residue_of _ n r2⟩⟩
  · obtain ⟨j₀, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hh0
    obtain ⟨σ, hσ, r1, r2⟩ := hyperplane_core c h j₀ hj iso
    refine ⟨σ, hσ.trans hcard, Or.inl ⟨r1, ?_⟩⟩
    rw [residue_of σ (n+1) r2]
    by_cases hn : Even n
    · rw [if_pos hn, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr hn)]
    · rw [if_neg hn, if_pos (by rw [Nat.even_add_one]; exact hn)]

/-- **Six inputs need ten gates.** The counting bound allows 9 or 10 characters on the
hyperplane, and neither number is 2 modulo 3. -/
theorem mod6_over_mod2_six_lower (C : Fin s → MGate 6 2 6) (hC : MGate.ComputesAND C) :
    10 ≤ s := by
  obtain ⟨σ, hσ, h | h⟩ := mod6_over_mod2_parseval C hC
  · obtain ⟨hb, hc⟩ := h
    rw [if_pos (by decide)] at hc
    by_contra hlt
    have h10 : σ ≤ 10 := by omega
    interval_cases σ <;> first | exact absurd hb (by decide) | exact absurd hc (by decide)
  · obtain ⟨hb, _⟩ := h
    by_contra hlt
    have h10 : σ ≤ 10 := by omega
    interval_cases σ <;> exact absurd hb (by decide)

/-- **Six inputs.** Ten MOD2 gates under a MOD6 gate compute AND on six inputs and nine do
not. -/
theorem mod6_over_mod2_six :
    (∃ C : Fin 10 → MGate 6 2 6, MGate.ComputesAND C) ∧
    ∀ (s : ℕ) (C : Fin s → MGate 6 2 6), MGate.ComputesAND C → 10 ≤ s := by
  refine ⟨?_, fun s C hC => mod6_over_mod2_six_lower C hC⟩
  obtain ⟨C, hC⟩ := mod6_over_mod2_upper 6 (by norm_num)
  have e : 2^((6-1)/2) + 2^(6-1-(6-1)/2) - 2 = 10 := by norm_num
  exact e ▸ ⟨C, hC⟩

/-- **Ten inputs need 34 gates.** The counting bound `mod6_over_mod2_sharp` gives 32. -/
theorem mod6_over_mod2_ten_lower (C : Fin s → MGate 6 2 10) (hC : MGate.ComputesAND C) :
    34 ≤ s := by
  obtain ⟨σ, hσ, h | h⟩ := mod6_over_mod2_parseval C hC
  · obtain ⟨hb, hc⟩ := h
    rw [if_pos (by decide)] at hc
    by_contra hlt
    have h34 : σ ≤ 34 := by omega
    interval_cases σ <;> first | exact absurd hb (by decide) | exact absurd hc (by decide)
  · obtain ⟨hb, _⟩ := h
    by_contra hlt
    have h34 : σ ≤ 34 := by omega
    interval_cases σ <;> exact absurd hb (by decide)
end CC2.Moduli
