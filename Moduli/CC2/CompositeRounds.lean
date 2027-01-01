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
import CC2.CompositeChannels
import CC2.CompositeGrowth
import CC2.CompositeZeros
import CC2.Cover
import CC2.Degree
import CC2.GateBound
import CC2.Intervals
import CC2.Model
import CC2.Quotient
import CC2.Response
import CC2.Subexp
import CC2.Switch
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.Composite
open CC2.GateBound CC2.GateBound.Growth.Intervals
variable {q n m t w s a r k l d : ℕ} [Fact q.Prime]

theorem prefix_sum_q (A : Fin s → Fin (m+n) → Bit) (B : Fin s → Fin (m+n) → ZMod q)
    (v : Fin s → Bit → ZMod q → ZMod q) (x : Cube m) :
    qSum A B v (Fin.append x (origin n)) =
      qSum (fun i => A i ∘ Fin.castAdd n) (fun i => B i ∘ Fin.castAdd n) v x := by
  simp [qSum,Fin.sum_univ_add,dot,origin]

theorem append_expansion_q (h2 : q ≠ 2) (A : Fin s → Fin (m+n) → Bit)
    (B : Fin s → Fin (m+n) → ZMod q) (v : Fin s → Bit → ZMod q → ZMod q) (x : Cube m)
    {f : Cube w → Cube n} (hf : Tied f) :
    Expansion (s*2) (q-1) (fun y => qSum A B v (Fin.append x (f y))) := by
  let v' (i : Fin s) (u : Bit) (z : ZMod q) :=
    v i (dot (A i ∘ Fin.castAdd n) x + u) (dot (B i ∘ Fin.castAdd n) x + z)
  convert Tied.qexp h2 hf (fun i => A i ∘ Fin.natAdd m) (fun i => B i ∘ Fin.natAdd m) v' using 1
  funext y
  simp [qSum,Fin.sum_univ_add,dot,v']

/-- Width of a round with 2ʲ old settings and d blocks. -/
def roundWidth (q d a j : ℕ) := 2*(q-1)^2*((a+q)*(2^j*(d*d)))+1

def used (q d a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => used q d a k + d*roundWidth q d a k

def runWidth (q d a t b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => runWidth q d a t b k + d*roundWidth q d a (t+k)

theorem runWidth_eq (q d a t b k : ℕ) :
    runWidth q d a t b k + used q d a t = b + used q d a (t+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,runWidth,used]
    omega

theorem continueFrom (h2 : q ≠ 2) (hd : 2 ≤ d) (t b k : ℕ) {R : ℕ}
    (A : Fin s → Fin (runWidth q d a t b k) → Bit) (B E : Fin s → Fin (runWidth q d a t b k) → ZMod q)
    (v : Fin s → Bit → ZMod q → ZMod q) (hs : 1+(s*2)^(q-1) ≤ 2^a)
    (start : ∀ le : b ≤ runWidth q d a t b k,
      ∃ f : Cube t → Cube b, Face f ∧
        (∀ x, qSum (fun i => A i ∘ Fin.castLE le) (fun i => B i ∘ Fin.castLE le) v (f x) = 0) ∧
        (∑ i, cost d (E i ∘ Fin.castLE le) f) ≤ R) :
    ∃ f : Cube (t+k) → Cube (runWidth q d a t b k), Face f ∧ (∀ x, qSum A B v (f x) = 0) ∧
      (q*d)^k * (∑ i, cost d (E i) f) ≤ ((q-1)*d+q)^k * R := by
  induction k with
  | zero =>
    obtain ⟨f,hf,hq,hc⟩ := start le_rfl
    refine ⟨f,hf,hq,?_⟩
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact hc
  | succ k ih =>
    let w := roundWidth q d a (t+k)
    let m := runWidth q d a t b k
    let L (i) := E i ∘ Fin.castAdd (d*w)
    have hw' : 2*(q-1)^2*((a+q)*(2^(t+k)*(d*d)) + 0) < w := by
      simp only [add_zero]; exact Nat.lt_succ_self _
    obtain ⟨f,hf,hq,hc⟩ := ih (fun i => A i ∘ Fin.castAdd (d*w))
      (fun i => B i ∘ Fin.castAdd (d*w)) L
      (fun le => start (le.trans (Nat.le_add_right _ _)))
    let F (z : Cube (t+k) × (Fin d × Fin d)) (y : Cube w) :=
      qSum A B v (Fin.append (f z.1) ((blocks d w).send y (interval z.2)))
    have h0 (z) : F z (origin w) = 0 := by
      unfold F; rw [(blocks d w).zero,prefix_sum_q]; exact hq _
    obtain ⟨y,hy,hu,_⟩ := simultaneous h2 F h0 (fun z =>
      append_expansion_q h2 A B v (f z.1) (blocks_right (interval z.2))) (r := 0) 0 hs
      (by simpa [Cube,Fintype.card_fun] using hw')
    have hy' := Face.copies hy d
    choose D hD using fun i => hy'.tied.linear (E i ∘ Fin.natAdd m)
    obtain ⟨p,hne,hcost⟩ := select_mask_q D (fun i => cost d (L i) f) hd
    let u := interval p
    let g := (blocks d w).send y ∘ toggle u
    have hg : Face g := hy'.comp (toggle_face hne)
    refine ⟨joinMask (k := t+k) (l := 1) f g,hf.join hg,?_,?_⟩
    · intro x
      let v0 : Cube (t+k) := fun i => x (Fin.castAdd 1 i)
      let bit : Cube 1 := fun i => x (Fin.natAdd (t+k) i)
      change qSum A B v (Fin.append (f v0) ((blocks d w).send y (toggle u bit))) = 0
      unfold toggle
      split
      · exact hu (v0,p)
      rw [(blocks d w).off,prefix_sum_q]
      exact hq _
    have eq : toggle u (single 0) = u := by simp [toggle,single]
    have ed (i) : dot (E i ∘ Fin.natAdd (runWidth q d a t b k)) (g (single 0)) = dot (D i) u := by
      unfold g
      rw [Function.comp_apply,eq]
      exact hD i u
    have hh : (∑ i, cost d (E i) (joinMask f g)) ≤ ∑ i, price d (cost d (L i) f) (dot (D i) u) := by
      apply sum_le_sum
      intro i _
      rw [← ed]
      exact cost_join hd (E i) hf hg
    rw [pow_succ,pow_succ',mul_assoc]
    apply le_trans (Nat.mul_le_mul_left ((q*d)^k)
      (le_trans (Nat.mul_le_mul_left (q*d) hh) hcost))
    rw [mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul_left ((q-1)*d+q) hc

theorem grow (h2 : q ≠ 2) (hd : 2 ≤ d) (k : ℕ) (A : Fin s → Fin (used q d a k) → Bit)
    (B : Fin s → Fin (used q d a k) → ZMod q) (v : Fin s → Bit → ZMod q → ZMod q)
    (hz : qSum A B v (origin _) = 0) (hs : 1+(s*2)^(q-1) ≤ 2^a) :
    ∃ f : Cube k → Cube (used q d a k), Face f ∧ (∀ x, qSum A B v (f x) = 0) ∧
      (q*d)^k * (∑ i, cost d (B i) f) ≤ ((q-1)*d+q)^k * (s*d) := by
  have eq : used q d a k = runWidth q d a 0 (used q d a 0) k := by
    have := runWidth_eq q d a 0 (used q d a 0) k
    rw [zero_add] at this
    omega
  revert A B
  rw [eq]
  intro A B hz
  have h := continueFrom h2 hd 0 (used q d a 0) k (R := s*d) A B B v hs
  rw [zero_add] at h
  apply h
  intro le
  refine ⟨id,⟨fun i => Fin.elim0 i,fun _ h => h⟩,fun x => ?_,?_⟩
  · rw [Subsingleton.elim x (origin 0)]
    simpa [qSum,dot,origin] using hz
  apply le_trans (sum_le_card_nsmul _ _ d ?_) (by simp)
  intro i _
  unfold cost; split_ifs <;> omega

/-- Two final blocks on which every listed row has zero q-ary coefficients. -/
theorem extend_box_q (h2 : q ≠ 2) (A : Fin s → Fin (m+2*w) → Bit) (B : Fin s → Fin (m+2*w) → ZMod q)
    (v : Fin s → Bit → ZMod q → ZMod q) (f : Cube t → Cube m)
    (hz : ∀ x, qSum A B v (Fin.append (f x) (origin (2*w))) = 0)
    (R : Finset (Fin s)) (hs : 1+(s*2)^(q-1) ≤ 2^a)
    (hw : 2*(q-1)^2*((a+q)*(2^t*4) + 2*R.card) < w) :
    ∃ g : Cube 2 → Cube (2*w), Face g ∧
      (∀ x u, qSum A B v (Fin.append (f x) (g u)) = 0) ∧
      ∀ i ∈ R, ∀ u, dot (B i ∘ Fin.natAdd m) (g u) = 0 := by
  let F (z : Cube t × Cube 2) (y : Cube w) :=
    qSum A B v (Fin.append (f z.1) ((blocks 2 w).send y z.2))
  have h0 (z) : F z (origin w) = 0 := by unfold F; rw [(blocks 2 w).zero,hz]
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let V (j : Fin R.card) : Fin (2*w) → ZMod q := B (e j).val ∘ Fin.natAdd m
  obtain ⟨y,hy,hq,hb⟩ := simultaneous h2 F h0 (fun z =>
    append_expansion_q h2 A B v (f z.1) (blocks_right z.2)) (bank V) hs
    (by simpa [Cube,Fintype.card_fun,mul_comm] using hw)
  refine ⟨_,Face.copies hy 2,fun x u => hq (x,u),?_⟩
  intro i hi u
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have h := blocks_zero (V j) y (fun l => by simpa only [bank_eval] using hb (finProdFinEquiv (l,j))) u
  simpa only [V,hj] using h

theorem finish_q (h2 : q ≠ 2) (hd : 2 ≤ d) {z : ℕ} (A : Fin s → Fin (used q d a k+2*z) → Bit)
    (B : Fin s → Fin (used q d a k+2*z) → ZMod q)
    (v : Fin s → Bit → ZMod q → ZMod q) (hz : qSum A B v (origin _) = 0)
    (hs : 1+(s*2)^(q-1) ≤ 2^a)
    (hr : ∀ b : ℕ, (q*d)^k*b ≤ ((q-1)*d+q)^k*(s*d) →
      2*(q-1)^2*((a+q)*(2^k*4) + 2*b) < z) :
    ∃ f : Cube (k+2) → Cube (used q d a k+2*z), Face f ∧
      (∀ x, qSum A B v (f x) = 0) ∧ ∀ i, Twice (B i) f := by
  let L (i) := B i ∘ Fin.castAdd (2*z)
  obtain ⟨f,hf,hq,hc⟩ := grow h2 hd k (fun i => A i ∘ Fin.castAdd (2*z)) L v
    (by simpa [L,qSum,dot,origin] using hz) hs
  let R := univ.filter (fun i => ¬ Twice (L i) f)
  have he := remaining (d := d) (by omega) L f
  have hb := hr R.card ((Nat.mul_le_mul_left _ he).trans hc)
  obtain ⟨g,hg,ho,hv⟩ := extend_box_q h2 A B v f (fun x => by rw [prefix_sum_q]; exact hq x) R hs hb
  refine ⟨joinMask f g,hf.join hg,fun x => ho _ _,?_⟩
  intro i
  by_cases hi : i ∈ R
  · refine ⟨Fin.natAdd k 0,Fin.natAdd k 1,by simp,?_,?_⟩
    all_goals rw [dot_join_right' hf.tied,hv i hi]
  have hi' : Twice (L i) f := by simpa [R] using hi
  obtain ⟨j,l,hjl,hj,hl⟩ := hi'
  exact ⟨Fin.castAdd 2 j,Fin.castAdd 2 l,by simpa using hjl,
    (dot_join_left' hg.tied _ _).trans hj,(dot_join_left' hg.tied _ _).trans hl⟩
end CC2.Composite
end
