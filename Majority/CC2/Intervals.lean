import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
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
import CC2.Degree
import CC2.GateBound
import CC2.Model
import CC2.Rank
import CC2.Stronger
import CC2.Switch
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.GateBound.Growth.Intervals
variable {n s a k d : ℕ}

def segment (i j : Fin d) : Cube d := fun t => decide (i ≤ t ∧ t < j)
def interval (p : Fin d × Fin d) : Cube d := segment (min p.1 p.2) (max p.1 p.2)
def pref (b : Freq d) (i : Fin d) := ∑ t, if t < i then b t else 0

theorem segment_sum (b : Freq d) {i j : Fin d} (h : i ≤ j) :
    dot b (segment i j) + pref b i = pref b j := by
  unfold pref dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [segment,decide_eq_true_eq]
  split_ifs <;> first | omega | simp_all

theorem collision (b : Freq d) (i j : Fin d) :
    dot b (interval (i,j)) = 0 ↔ pref b i = pref b j := by
  rcases le_total i j with h|h
  · simp only [interval,min_eq_left h,max_eq_right h]
    exact ⟨fun hz => by simpa [hz] using segment_sum b h,
      fun he => add_right_cancel ((segment_sum b h).trans (by rw [zero_add,he]))⟩
  simp only [interval,min_eq_right h,max_eq_left h]
  exact ⟨fun hz => by simpa [hz] using (segment_sum b h).symm,
    fun he => add_right_cancel ((segment_sum b h).trans (by rw [zero_add,he]))⟩

theorem collisions (f : Fin d → Trit) :
    d^2 ≤ 3 * ∑ i, ∑ j, if f i = f j then 1 else (0 : ℕ) := by
  let N (z : Trit) := (univ.filter fun i => f i = z).card
  have ht : ∑ z, N z = d := by
    simpa [N] using sum_fiberwise univ f (fun _ => (1:ℕ))
  have he : (∑ i, ∑ j, if f i = f j then 1 else (0:ℕ)) = ∑ z, (N z)^2 := by
    rw [← sum_fiberwise univ f]
    apply sum_congr rfl
    intro z _
    rw [pow_two,show N z * N z = ∑ _i ∈ univ.filter (fun i => f i = z), N z by simp [N]]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp only [N,card_filter,eq_comm]
  rw [he]
  simpa [ht,show Fintype.card Trit = 3 by decide] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Trit => (1:ℕ)) N

def pairs (d : ℕ) := univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2)

theorem count_pairs (d : ℕ) : (pairs d).card + d = d^2 := by
  have h := filter_card_add_filter_neg_card_eq_card (s := univ)
    (fun p : Fin d × Fin d => p.1 ≠ p.2)
  have he : (univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d := by
    rw [card_filter,Fintype.sum_prod_type]; simp
  simpa [pairs,he,pow_two] using h

theorem zeros (b : Freq d) :
    d^2 ≤ 3 * (((pairs d).filter fun p => dot b (interval p) = 0).card + d) := by
  have he : (∑ i, ∑ j, if pref b i = pref b j then 1 else (0:ℕ)) =
      ((pairs d).filter fun p => dot b (interval p) = 0).card + d := by
    rw [card_filter,pairs,sum_filter,Fintype.sum_prod_type]
    conv => rhs; arg 2; rw [show d = ∑ _i : Fin d, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show (1:ℕ) = ∑ j, if i = j then 1 else 0 by simp,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h,collision]
  rw [← he]; exact collisions _
export Weighted (cost price)

theorem weighted (b : Freq d) (c : ℕ) (hd : 2 ≤ d) :
    3*d*(∑ p ∈ pairs d, price d c (dot b (interval p))) ≤ (pairs d).card*((2*d+3)*c) := by
  let Z := ((pairs d).filter fun p => dot b (interval p) = 0).card
  let N := ((pairs d).filter fun p => ¬dot b (interval p) = 0).card
  have hp := count_pairs d
  have he : Z + N = (pairs d).card := filter_card_add_filter_neg_card_eq_card _
  have hz : d^2 ≤ 3*(Z+d) := zeros b
  have hn : 3*N ≤ 2*d^2 := by omega
  have hb : 3*(Z+d*N) ≤ (pairs d).card*(2*d+3) := by
    have hh := Nat.mul_le_mul_right (d-1) hn
    have h1 : (d-1)+1 = d := by omega
    nlinarith only [hh,congrArg (fun x => x*N) h1,congrArg (fun x => x*d^2) h1,
      he,hp,congrArg (fun x => x*d) hp]
  have hs : (∑ p ∈ pairs d, price d c (dot b (interval p))) = Z*(c/d)+N*c := by
    simp [price,sum_ite,← sum_filter,Z,N]
  rw [hs]
  nlinarith only [Nat.mul_le_mul_right c hb,Nat.mul_le_mul_left Z (Nat.div_mul_le_self c d)]

theorem select_mask (B : Fin s → Freq d) (c : Fin s → ℕ) (hd : 2 ≤ d) :
    ∃ p ∈ pairs d, 3*d*(∑ i, price d (c i) (dot (B i) (interval p))) ≤ (2*d+3)*∑ i, c i := by
  have hp : (pairs d).Nonempty :=
    ⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_univ _,by simp [Fin.ext_iff]⟩⟩
  by_contra! h
  have hh := sum_lt_sum_of_nonempty hp h
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at hh
  have hr := sum_le_sum (s := univ) (fun i _ => weighted (B i) (c i) hd)
  rw [← mul_sum,← mul_sum,← mul_sum] at hr
  exact (not_lt_of_ge hr) hh

def toggle (u : Cube d) (x : Cube 1) := if x 0 then u else origin d

theorem toggle_face {p : Fin d × Fin d} (hp : p ∈ pairs d) : Face (toggle (interval p)) := by
  have h : min p.1 p.2 < max p.1 p.2 := by
    have := (mem_filter.mp hp).2
    rcases lt_or_gt_of_ne this with h|h
    · rwa [min_eq_left h.le,max_eq_right h.le]
    rwa [min_eq_right h.le,max_eq_left h.le]
  constructor
  · intro j
    by_cases hj : interval p j = true
    · exact Or.inr ⟨0,fun x => by cases hx : x 0 <;> simp [toggle,hx,hj,origin]⟩
    exact Or.inl (fun x => by cases hx : x 0 <;> simp [toggle,hx,hj,origin])
  intro x hx
  have he := congrFun hx (min p.1 p.2)
  funext i; fin_cases i
  cases hu : x 0 <;> simp [toggle,interval,segment,origin,h,hu] at *

theorem cost_join (hd : 2 ≤ d) {m : ℕ} (b : Freq (n+m)) {f : Cube k → Cube n} {g : Cube 1 → Cube m}
    (hf : Face f) (hg : Face g) :
    cost d b (joinMask f g) ≤ price d (cost d (b ∘ Fin.castAdd m) f)
      (dot (b ∘ Fin.natAdd n) (g (single 0))) := by
  exact Weighted.cost_join (d := d) hd b hf hg

def used (d a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => used d a k + d*(4*((a+4)*(2^k*(d*d)))+1)

/-- The first t switches may occupy any number b of coordinates. -/
def runWidth (d a t b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => runWidth d a t b k + d*(4*((a+4)*(2^(t+k)*(d*d)))+1)

theorem runWidth_eq (d a t b k : ℕ) :
    runWidth d a t b k + used d a t = b + used d a (t+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,runWidth,used]
    omega

/-- Only the chosen starting face needs the initial cost bound. -/
theorem continueFrom (hd : 2 ≤ d) (t b k : ℕ) {R : ℕ}
    (A : Fin s → Fin (runWidth d a t b k) → Bit) (B E : Fin s → Freq (runWidth d a t b k))
    (q : Fin s → Bit → Trit → Trit) (hs : 1+(s*2)^2 ≤ 2^a)
    (start : ∀ le : b ≤ runWidth d a t b k,
      ∃ f : Cube t → Cube b, Face f ∧
        (∀ x, ternarySum (fun i => A i ∘ Fin.castLE le) (fun i => B i ∘ Fin.castLE le) q (f x) = 0) ∧
        (∑ i, cost d (E i ∘ Fin.castLE le) f) ≤ R) :
    ∃ f : Cube (t+k) → Cube (runWidth d a t b k), Face f ∧ (∀ x, ternarySum A B q (f x) = 0) ∧
      (3*d)^k * (∑ i, cost d (E i) f) ≤ (2*d+3)^k * R := by
  induction k with
  | zero =>
    obtain ⟨f,hf,hq,hc⟩ := start le_rfl
    refine ⟨f,hf,hq,?_⟩
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact hc
  | succ k ih =>
    let w := 4*((a+4)*(2^(t+k)*(d*d)))+1
    let m := runWidth d a t b k
    let L (i) := E i ∘ Fin.castAdd (d*w)
    have hw' : 4*((a+4)*(2^(t+k)*(d*d))) < w := Nat.lt_succ_self _
    obtain ⟨f,hf,hq,hc⟩ := ih (fun i => A i ∘ Fin.castAdd (d*w)) (fun i => B i ∘ Fin.castAdd (d*w)) L
      (fun le => start (le.trans (Nat.le_add_right _ _)))
    let F (z : Cube (t+k) × (Fin d × Fin d)) (y : Cube w) :=
      ternarySum A B q (Fin.append (f z.1) ((blocks d w).send y (interval z.2)))
    have h0 (z) : F z (origin w) = 0 := by
      unfold F; rw [(blocks d w).zero,prefix_sum]; exact hq _
    obtain ⟨y,hy,hu,_⟩ := simultaneous F h0 (fun z =>
      append_expansion A B q (f z.1) (blocks_right (interval z.2))) (r := 0) 0 hs
      (by simpa [Cube,Fintype.card_fun] using hw')
    have hy' := Face.copies hy d
    choose D hD using fun i => hy'.tied.linear (E i ∘ Fin.natAdd m)
    obtain ⟨p,hne,hcost⟩ := select_mask D (fun i => cost d (L i) f) hd
    let u := interval p
    let g := (blocks d w).send y ∘ toggle u
    have hg : Face g := hy'.comp (toggle_face hne)
    refine ⟨joinMask (k := t+k) (l := 1) f g,hf.join hg,?_,?_⟩
    · intro x
      let v : Cube (t+k) := fun i => x (Fin.castAdd 1 i)
      let bit : Cube 1 := fun i => x (Fin.natAdd (t+k) i)
      change ternarySum A B q (Fin.append (f v) ((blocks d w).send y (toggle u bit))) = 0
      unfold toggle
      split
      · exact hu (v,p)
      rw [(blocks d w).off,prefix_sum]
      exact hq _
    have eq : toggle u (single 0) = u := by simp [toggle,single]
    have ed (i) : dot (E i ∘ Fin.natAdd (runWidth d a t b k)) (g (single 0)) = dot (D i) u := by
      unfold g
      rw [Function.comp_apply,eq]
      exact hD i u
    have hh : (∑ i, cost d (E i) (joinMask f g)) ≤ ∑ i, price d (cost d (L i) f) (dot (D i) u) := by
      apply sum_le_sum
      intro i _
      rw [← ed]
      exact cost_join hd (E i) hf hg
    rw [pow_succ,pow_succ',mul_assoc]
    apply le_trans (Nat.mul_le_mul_left ((3*d)^k) (le_trans (Nat.mul_le_mul_left (3*d) hh) hcost))
    rw [mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul_left (2*d+3) hc

/-- Start at a prescribed dimension and charge any family of ternary rows. -/
theorem grow_from (hd : 2 ≤ d) (t k : ℕ) {R : ℕ}
    (A : Fin s → Fin (used d a (t+k)) → Bit) (B E : Fin s → Freq (used d a (t+k)))
    (q : Fin s → Bit → Trit → Trit) (hz : ternarySum A B q (origin _) = 0)
    (hs : 1+(s*2)^2 ≤ 2^a)
    (start : ∀ (A' : Fin s → Fin (used d a t) → Bit) (B' : Fin s → Freq (used d a t)),
      ternarySum A' B' q (origin _) = 0 →
      ∃ f : Cube t → Cube (used d a t), Face f ∧ (∀ x, ternarySum A' B' q (f x) = 0))
    (base : ∀ (le : used d a t ≤ used d a (t+k)) (f : Cube t → Cube (used d a t)), Face f →
      (∑ i, cost d (E i ∘ Fin.castLE le) f) ≤ R) :
    ∃ f : Cube (t+k) → Cube (used d a (t+k)), Face f ∧ (∀ x, ternarySum A B q (f x) = 0) ∧
      (3*d)^k * (∑ i, cost d (E i) f) ≤ (2*d+3)^k * R := by
  have eq : used d a (t+k) = runWidth d a t (used d a t) k := by
    have := runWidth_eq d a t (used d a t) k
    omega
  revert A B E
  rw [eq]
  intro A B E hz base
  apply continueFrom hd t _ k A B E q hs
  intro le
  obtain ⟨f,hf,hq⟩ := start (fun i => A i ∘ Fin.castLE le) (fun i => B i ∘ Fin.castLE le)
    (by simpa [ternarySum,dot,origin] using hz)
  exact ⟨f,hf,hq,base le f hf⟩

theorem grow (hd : 2 ≤ d) (k : ℕ) (A : Fin s → Fin (used d a k) → Bit) (B : Fin s → Freq (used d a k))
    (q : Fin s → Bit → Trit → Trit) (hz : ternarySum A B q (origin _) = 0)
    (hs : 1+(s*2)^2 ≤ 2^a) :
    ∃ f : Cube k → Cube (used d a k), Face f ∧ (∀ x, ternarySum A B q (f x) = 0) ∧
      (3*d)^k * (∑ i, cost d (B i) f) ≤ (2*d+3)^k * (s*d) := by
  have h := grow_from hd 0 k (s := s) (a := a) (R := s*d)
  rw [zero_add] at h
  apply h A B B q hz hs
  · intro A' B' hz'
    refine ⟨id,⟨fun i => Fin.elim0 i,fun _ h => h⟩,fun x => ?_⟩
    rw [Subsingleton.elim x (origin 0)]; exact hz'
  intro le f _
  apply le_trans (sum_le_card_nsmul _ _ d ?_) (by simp)
  intro i _
  unfold cost; split_ifs <;> omega

def overhead (d a k : ℕ) := used d a k + 2*(16*(a+4)*2^k+1)

theorem used_eq (d a k : ℕ) : used d a k + (4*d*d*d)*(a+4) = (4*d*d*d)*(a+4)*2^k+d*k := by
  induction k with
  | zero => simp [used]
  | succ k ih => rw [used,pow_succ]; nlinarith only [ih]
end CC2.GateBound.Growth.Intervals
end
