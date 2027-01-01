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
import CC2.CompositeChannels
import CC2.Degree
import CC2.Fourier
import CC2.Model
import CC2.ModuliShift
open Finset Polynomial
open scoped Classical Pointwise
noncomputable section
namespace CC2.Moduli.Spectrum
variable {n d e s k : ℕ} {J K : Type} [CommRing J] [Fintype J] [Field K]

/-- The character x ↦ ω(⟨b,x⟩) of the cube. -/
def wave (ω : Wave J K) (b : Fin n → J) (x : Cube n) : K :=
  tensor (fun j => (ω.χ (b j) : K)) x

theorem wave_zero (ω : Wave J K) (x : Cube n) : wave ω (0 : Fin n → J) x = 1 := by
  simp [wave, tensor, ω.zero]

theorem wave_add (ω : Wave J K) (b c : Fin n → J) (x : Cube n) :
    wave ω (b + c) x = wave ω b x * wave ω c x := by
  unfold wave tensor
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  cases x j <;> simp [ω.add]

theorem wave_smul (ω : Wave J K) (c : J) (a : Fin n → J) (x : Cube n) :
    wave ω (c • a) x = (ω.χ (c * dot a x) : K) := by
  rw [ω.tensor_dot]
  rfl

/-- Spectrum in B with coefficients of degree at most d. -/
def Spec (ω : Wave J K) (B : Finset (Fin n → J)) (d : ℕ) (f : Cube n → K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : I → Fin n → J) (a : I → Cube n → K),
    (∀ i, b i ∈ B) ∧ (∀ i, Low d (a i)) ∧ ∀ x, f x = ∑ i, a i x * wave ω (b i) x
variable {ω : Wave J K} {B B' : Finset (Fin n → J)} {f g : Cube n → K}

theorem Spec.mono (h : Spec ω B d f) (hB : B ⊆ B') (hd : d ≤ e) : Spec ω B' e f := by
  obtain ⟨I, fi, b, a, hb, ha, hf⟩ := h
  exact ⟨I, fi, b, a, fun i => hB (hb i), fun i => (ha i).mono hd, hf⟩

theorem Spec.of_low (h : Low d f) (h0 : (0 : Fin n → J) ∈ B) : Spec ω B d f :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => f, fun _ => h0, fun _ => h, fun x => by
    simp [wave_zero]⟩

theorem Spec.zero : Spec ω B d (0 : Cube n → K) :=
  ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun x => by simp⟩

theorem Spec.add (hf : Spec ω B d f) (hg : Spec ω B d g) : Spec ω B d (f + g) := by
  obtain ⟨I, fi, b, a, hb, ha, hf⟩ := hf
  obtain ⟨I', fi', b', a', hb', ha', hg⟩ := hg
  refine ⟨I ⊕ I', inferInstance, Sum.elim b b', Sum.elim a a', ?_, ?_, ?_⟩
  · rintro (i|i)
    · exact hb i
    · exact hb' i
  · rintro (i|i)
    · exact ha i
    · exact ha' i
  · intro x; simp [Fintype.sum_sum_type, hf, hg]

theorem Spec.sum {ι : Type} (S : Finset ι) (v : ι → Cube n → K)
    (h : ∀ i ∈ S, Spec ω B d (v i)) : Spec ω B d (∑ i ∈ S, v i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Spec.zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i S)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Spec.mul (hf : Spec ω B d f) (hg : Spec ω B' e g) : Spec ω (B + B') (d + e) (f * g) := by
  obtain ⟨I, fi, b, a, hb, ha, hf⟩ := hf
  obtain ⟨I', fi', b', a', hb', ha', hg⟩ := hg
  refine ⟨I × I', inferInstance, fun i => b i.1 + b' i.2, fun i => a i.1 * a' i.2,
    fun i => add_mem_add (hb _) (hb' _), fun i => (ha _).mul (ha' _), ?_⟩
  intro x
  rw [Pi.mul_apply, hf, hg, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Pi.mul_apply, wave_add]
  ring

/-- The k-fold sumset of B. -/
def sums (B : Finset (Fin n → J)) : ℕ → Finset (Fin n → J)
  | 0 => {0}
  | k+1 => B + sums B k

omit [Fintype J] in
theorem zero_mem_sums (h0 : (0 : Fin n → J) ∈ B) (k : ℕ) : (0 : Fin n → J) ∈ sums B k := by
  induction k with
  | zero => simp [sums]
  | succ k ih =>
    have := add_mem_add h0 ih
    rwa [zero_add] at this

omit [Fintype J] in
theorem sums_succ_subset (h0 : (0 : Fin n → J) ∈ B) (k : ℕ) : sums B k ⊆ sums B (k+1) := by
  intro b hb
  have := add_mem_add h0 hb
  rwa [zero_add] at this

omit [Fintype J] in
theorem sums_mono (h0 : (0 : Fin n → J) ∈ B) {k l : ℕ} (h : k ≤ l) : sums B k ⊆ sums B l := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact ih.trans (sums_succ_subset h0 _)

omit [Fintype J] in
theorem card_sums (B : Finset (Fin n → J)) (k : ℕ) : (sums B k).card ≤ B.card ^ k := by
  induction k with
  | zero => simp [sums]
  | succ k ih =>
    rw [pow_succ']
    exact (card_add_le (s := B) (t := sums B k)).trans (Nat.mul_le_mul_left _ ih)

theorem Spec.prod {ι : Type} (S : Finset ι) (v : ι → Cube n → K)
    (h : ∀ i ∈ S, Spec ω B d (v i)) :
    Spec ω (sums B S.card) (S.card * d) (∏ i ∈ S, v i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty]
    exact Spec.of_low (Low.const 1) (by simp [sums])
  | @insert i S hi ih =>
    rw [prod_insert hi, card_insert_of_not_mem hi, Nat.add_mul, one_mul,
      Nat.add_comm (S.card * d) d]
    exact (h i (mem_insert_self i S)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The number of coordinates in which two vectors agree. -/
def agree (b w : Fin n → J) : ℕ := (univ.filter fun j => b j = w j).card

theorem Spec.kill (h : Spec ω B d f) (w : Fin n → J) (hw : ∀ b ∈ B, d < agree b w) :
    ∑ x, test (fun j => (ω.χ (w j) : K)) x * f x = 0 := by
  obtain ⟨I, fi, b, a, hb, ha, hf⟩ := h
  simp_rw [hf, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  apply annihilation (ha i)
  refine lt_of_lt_of_le (hw (b i) (hb i)) (card_le_card ?_)
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  rw [hj]

theorem card_small (n d : ℕ) :
    (univ.filter fun T : Finset (Fin n) => T.card ≤ d).card ≤ (n+1)^d := by
  induction d with
  | zero =>
    have : (univ.filter fun T : Finset (Fin n) => T.card ≤ 0) = {∅} := by
      ext T; simp
    rw [this]; simp
  | succ d ih =>
    let F (p : Option (Fin n) × Finset (Fin n)) : Finset (Fin n) :=
      match p.1 with
      | none => p.2
      | some a => insert a p.2
    have hsub : (univ.filter fun T : Finset (Fin n) => T.card ≤ d+1) ⊆
        ((univ : Finset (Option (Fin n))) ×ˢ
          (univ.filter fun T : Finset (Fin n) => T.card ≤ d)).image F := by
      intro T hT
      have hT' : T.card ≤ d+1 := (mem_filter.mp hT).2
      rw [mem_image]
      by_cases hne : T.Nonempty
      · obtain ⟨a, ha⟩ := hne
        refine ⟨(some a, T.erase a), ?_, insert_erase ha⟩
        rw [mem_product]
        refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rw [card_erase_of_mem ha]; omega
      · rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨(none, ∅), ?_, hne.symm⟩
        rw [mem_product]
        exact ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, card_univ, Fintype.card_option, Fintype.card_fin, pow_succ']
    exact Nat.mul_le_mul_left _ ih

theorem card_near [Nontrivial J] (b : Fin n → J) (d : ℕ) :
    (univ.filter fun w : Fin n → J => agree b w ≤ d).card ≤
      (n+1)^d * (Fintype.card J - 1)^n := by
  let G (w : Fin n → J) : Finset (Fin n) × (Fin n → {x : J // x ≠ 0}) :=
    (univ.filter fun j => b j = w j,
      fun j => if h : b j = w j then ⟨1, one_ne_zero⟩ else ⟨w j - b j, fun h' => h
        (sub_eq_zero.mp h').symm⟩)
  have hc : Fintype.card {x : J // x ≠ 0} = Fintype.card J - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have key : (univ.filter fun w : Fin n → J => agree b w ≤ d).card ≤
      ((univ.filter fun T : Finset (Fin n) => T.card ≤ d) ×ˢ
        (univ : Finset (Fin n → {x : J // x ≠ 0}))).card := by
    apply card_le_card_of_injOn G
    · intro w hw
      have hw' : agree b w ≤ d := (mem_filter.mp hw).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw'⟩, mem_univ _⟩
    · intro w _ w' _ hG
      have h1 : (univ.filter fun j => b j = w j) = univ.filter fun j => b j = w' j :=
        congrArg Prod.fst hG
      have h2 := congrArg Prod.snd hG
      funext j
      have hj : b j = w j ↔ b j = w' j := by
        have := congrArg (fun T => j ∈ T) h1
        simpa using this
      by_cases h : b j = w j
      · rw [← h, hj.mp h]
      · have h' : ¬ b j = w' j := fun h'' => h (hj.mpr h'')
        have e := congrArg Subtype.val (congrFun h2 j)
        simp only [G, dif_neg h, dif_neg h'] at e
        exact sub_left_injective e
  refine key.trans ?_
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, hc]
  exact Nat.mul_le_mul_right _ (card_small n d)

/-- A vector agreeing with every member of B in more than d coordinates. -/
theorem far_exists [Nontrivial J] (B : Finset (Fin n → J)) (d : ℕ)
    (h : B.card * ((n+1)^d * (Fintype.card J - 1)^n) < Fintype.card J ^ n) :
    ∃ w : Fin n → J, ∀ b ∈ B, d < agree b w := by
  let bad := B.biUnion fun b => univ.filter fun w : Fin n → J => agree b w ≤ d
  have hbad : bad.card < (univ : Finset (Fin n → J)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) h
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun b _ => card_near b d
  obtain ⟨w, -, hw⟩ := exists_mem_not_mem_of_card_lt_card hbad
  refine ⟨w, fun b hb => ?_⟩
  by_contra hn
  exact hw (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨mem_univ _, not_lt.mp hn⟩⟩)

/-- **An isolated point.** If the indicator of the origin has spectrum B and degree d, then
|J|ⁿ ≤ |B|·(n+1)ᵈ·(|J|−1)ⁿ. -/
theorem Spec.spike [Nontrivial J] (h : Spec ω B d (spike n K)) :
    Fintype.card J ^ n ≤ B.card * ((n+1)^d * (Fintype.card J - 1)^n) := by
  by_contra hn
  obtain ⟨w, hw⟩ := far_exists B d (not_le.mp hn)
  exact test_spike (fun j => (ω.χ (w j) : K)) (fun _ => Units.ne_zero _) (h.kill w hw)

/-- A table of one reading in J, with coefficients of degree d in the remaining readings. -/
theorem Spec.table (ω : Wave J K) (a : Fin n → J) (v : J → Cube n → K)
    (hv : ∀ y, Low d (v y)) (hB : ∀ c : J, c • a ∈ B) :
    Spec ω B d (fun x => v (dot a x) x) := by
  let c (b y : J) := (ω.χ (-(b*y)) : K) / (Fintype.card J : K)
  refine ⟨J, inferInstance, fun b => b • a, fun b => ∑ y, v y * (fun _ => c b y),
    hB, ?_, ?_⟩
  · intro b
    apply Low.sum
    intro y _
    exact (hv _).mul (Low.const (d := 0) _)
  · intro x
    show v (dot a x) x = _
    rw [ω.invert (fun y => v y x) (dot a x)]
    apply sum_congr rfl
    intro b _
    simp only [wave_smul, sum_apply, Pi.mul_apply, c, mul_div_assoc]

/-- **A table of one form.** Let π₀ and π₁ be the two projections of ℤ/m onto J and ℤ/p^γ,
jointly injective, and let K have characteristic p. A function of a linear form modulo m has
spectrum in every set that contains the multiples of the form modulo J, and degree at most p^γ − 1. -/
theorem row_spec {m p γ : ℕ} [Fact p.Prime] [CharP K p] (ω : Wave J K)
    (π₀ : ZMod m →+* J) (π₁ : ZMod m →+* ZMod (p^γ))
    (hinj : ∀ z z', π₀ z = π₀ z' → π₁ z = π₁ z' → z = z')
    (W : Fin n → ZMod m) (g : ZMod m → K) (hB : ∀ c : J, c • (π₀ ∘ W) ∈ B) :
    Spec ω B (p^γ - 1) (fun x => g (dot W x)) := by
  let g' (y : J) (u : ZMod (p^γ)) : K :=
    if h : ∃ z, π₁ z = u ∧ π₀ z = y then g h.choose else 0
  have hg' (z : ZMod m) : g' (π₀ z) (π₁ z) = g z := by
    have h : ∃ z', π₁ z' = π₁ z ∧ π₀ z' = π₀ z := ⟨z, rfl, rfl⟩
    simp only [g', dif_pos h]
    congr 1
    exact hinj _ _ h.choose_spec.2 h.choose_spec.1
  have key := Spec.table ω (π₀ ∘ W) (fun y x => g' y (dot (π₁ ∘ W) x))
    (fun y => table_low_pow (π₁ ∘ W) (g' y)) hB
  convert key using 2
  rename_i x
  beta_reduce
  rw [Composite.dot_hom π₁ W x, Composite.dot_hom π₀ W x, hg']

/-- A function killed by (X−1)^(k+1), composed with a sum of rows modulo Q, has spectrum in the
k-fold sumset and degree k·d₀. -/
theorem sum_spec {Q w : ℕ} [NeZero Q] {ι : Type} {d₀ : ℕ} {B : Finset (Fin w → J)}
    (h0 : (0 : Fin w → J) ∈ B) (r : ι → Cube w → ZMod Q)
    (hr : ∀ i (g : ZMod Q → K), Spec ω B d₀ (fun y => g (r i y))) (T : Finset ι) :
    ∀ (k : ℕ) (h : ZMod Q → K) (z : ZMod Q), act ((X - 1 : K[X])^(k+1)) h = 0 →
      Spec ω (sums B k) (k*d₀) (fun y => h (z + ∑ i ∈ T, r i y)) := by
  induction T using Finset.induction_on with
  | empty =>
    intro k h z _
    simp only [sum_empty, add_zero]
    exact Spec.of_low (Low.const (h z)) (zero_mem_sums h0 k)
  | @insert i T hi ih =>
    intro k h z hk
    let lamp (t : ZMod Q) : Cube w → K := fun y => if r i y = t then 1 else 0
    let h' (t : ZMod Q) : ZMod Q → K := act (X^t.val - 1 : K[X]) h
    have split : (fun y => h (z + ∑ j ∈ insert i T, r j y)) =
        (fun y => h (z + ∑ j ∈ T, r j y)) +
          ∑ t : ZMod Q, lamp t * (fun y => h' t (z + ∑ j ∈ T, r j y)) := by
      funext y
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, lamp, h', act_diff, sum_insert hi]
      rw [Finset.sum_eq_single (r i y)]
      · rw [if_pos rfl, one_mul, ZMod.natCast_zmod_val, add_sub_cancel]
        congr 1; ring
      · intro t _ ht; rw [if_neg (Ne.symm ht), zero_mul]
      · intro hn; exact absurd (mem_univ _) hn
    rw [split]
    cases k with
    | zero =>
      have hz (t : ZMod Q) : h' t = 0 := by
        change act (X^t.val - 1 : K[X]) h = 0
        obtain ⟨P, hP⟩ := sub_one_dvd_pow_sub_one (X : K[X]) t.val
        rw [hP, mul_comm, act_mul]
        simp only [zero_add, pow_one] at hk
        rw [hk, act_zero]
      have hz0 : (∑ t : ZMod Q, lamp t * (fun y => h' t (z + ∑ j ∈ T, r j y))) = 0 := by
        apply Finset.sum_eq_zero; intro t _; funext y; simp [hz]
      rw [hz0, add_zero]
      exact ih 0 h z hk
    | succ k =>
      have hk' (t : ZMod Q) : act ((X - 1 : K[X])^(k+1)) (h' t) = 0 := by
        change act ((X - 1 : K[X])^(k+1)) (act (X^t.val - 1 : K[X]) h) = 0
        obtain ⟨P, hP⟩ := sub_one_dvd_pow_sub_one (X : K[X]) t.val
        rw [← act_mul, hP,
          show (X - 1 : K[X])^(k+1) * ((X - 1) * P) = P * (X - 1)^(k+1+1) by ring,
          act_mul, hk, act_zero]
      have e1 := ih (k+1) h z hk
      have e2 (t : ZMod Q) : Spec ω (sums B (k+1)) ((k+1)*d₀)
          (lamp t * (fun y => h' t (z + ∑ j ∈ T, r j y))) := by
        have hm := (hr i (fun a => if a = t then 1 else 0)).mul (ih k (h' t) z (hk' t))
        exact hm.mono (Subset.refl _) (by rw [Nat.add_mul, one_mul, Nat.add_comm])
      exact e1.add (Spec.sum univ _ (fun t _ => e2 t))

/-- A function on ℤ/q^β with values in characteristic q is killed by (X−1)^(q^β). -/
theorem kill_prime_pow {q β : ℕ} [Fact q.Prime] [CharP K q] (h : ZMod (q^β) → K) :
    act ((X - 1 : K[X])^(q^β - 1 + 1)) h = 0 := by
  have hpos : 0 < q^β := pow_pos (Fact.out : q.Prime).pos _
  rw [Nat.sub_add_cancel hpos]
  apply act_of_dvd
  rw [sub_pow_char_pow_of_commute q β (Commute.all _ _), one_pow]
end CC2.Moduli.Spectrum
end
