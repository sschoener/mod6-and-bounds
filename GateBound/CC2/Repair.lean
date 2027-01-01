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
import CC2.Active
import CC2.Binary
import CC2.Circuit
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.GateBound
import CC2.Goal
import CC2.Intervals
import CC2.Iteration10
import CC2.Model
import CC2.Rank
import CC2.Rigidity
import CC2.Stronger
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.GateBound.Repair
open Iteration10
variable {n m s w k r a : ℕ}

theorem affine (f : Bit → Bit) (x : Bit) :
    f x = f 0 + (f 1 - f 0)*x := by
  rcases (show ∀ z : Bit, z = 0 ∨ z = 1 by decide) x with h|h <;> simp [h]

theorem aggregate (A : Fin s → Fin w → Bit) (F : Fin s → Bit → Trit → Bit) :
    ∃ v : Fin w → Bit, ∀ y : Cube w, ∀ z : Fin s → Trit,
      (∀ i c, F i c (z i) = F i c 0) →
      ∑ i, F i (dot (A i) y) (z i) = (∑ i, F i 0 0) + dot v y := by
  let c i := F i 1 0 - F i 0 0
  refine ⟨fun j => ∑ i, c i * A i j,fun y z hz => ?_⟩
  have he (i) : F i (dot (A i) y) (z i) = F i 0 0 + c i * dot (A i) y := by
    rw [hz]; exact affine (fun b => F i b 0) _
  simp_rw [he,sum_add_distrib,dot,mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  cases hy : y j <;> simp

theorem fold_eq (A : Fin s → Fin (m+w) → Bit) (B : Fin s → Freq (m+w))
    (p : Fin s → Bit → Trit → Bit) (f : Cube k → Cube m)
    (U : Fin s → Fin k → Bit) (V : Fin s → Freq k)
    (hu : ∀ i x, dot (A i ∘ Fin.castAdd w) (f x) = dot (U i) x)
    (hv : ∀ i x, dot (B i ∘ Fin.castAdd w) (f x) = dot (V i) x) (y : Cube w) :
    (∑ x, binarySum A B p (Fin.append (f x) y)) =
      ∑ i, foldTable (U i) (V i) (p i) (dot (A i ∘ Fin.natAdd m) y)
        (dot (B i ∘ Fin.natAdd m) y) := by
  unfold binarySum foldTable
  rw [sum_comm]
  simp_rw [← hu,← hv]
  simp [dot,Fin.sum_univ_add]

theorem fold_change {P : Cube (m+w) → Bit} {Q : Cube (m+w) → Trit}
    (iso : Isolates (origin _) P Q) {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Q (Fin.append (f x) (origin w)) = 0)
    {y : Cube w} (hy : y ≠ origin w) (hq : ∀ x, Q (Fin.append (f x) y) = 0) :
    (∑ x, P (Fin.append (f x) y)) ≠ ∑ x, P (Fin.append (f x) (origin w)) := by
  have h1 (x) : P (Fin.append (f x) y) = 1 := by
    apply (show ∀ z : Bit, z ≠ 0 → z = 1 by decide)
    intro h
    have e := (iso _).mp ⟨h,hq x⟩
    exact hy (funext fun j => by simpa [origin] using congrFun e (Fin.natAdd m j))
  have h0 (x) : P (Fin.append (f x) (origin w)) = 1 - (if x = origin k then 1 else 0) := by
    by_cases h : x = origin k
    · subst x
      simp only [hf.tied.zero,if_true,sub_self]
      apply ((iso _).mpr _).1
      funext i; cases i using Fin.addCases <;> simp [origin]
    simp only [h,if_false,sub_zero]
    apply (show ∀ z : Bit, z ≠ 0 → z = 1 by decide)
    intro he
    have e := (iso _).mp ⟨he,hz x⟩
    exact h (hf.detects _ (funext fun j => by simpa [origin] using congrFun e (Fin.castAdd w j)))
  simp_rw [h1,h0,sum_sub_distrib]
  simp
  exact fun h => one_ne_zero (sub_eq_self.mp h.symm)

theorem parity_zero (v : Fin w → Bit) (hs : 0 < s) :
    Expansion (s*2) 2 (fun y => if dot v y = 0 then (0:Trit) else 1) := by
  have he := ternary_expansion (fun _ : Fin 1 => v) (fun _ => 0)
    (fun _ b _ => if b = 0 then 0 else 1)
  simp only [Fin.sum_univ_one] at he
  obtain ⟨I,fi,z,g,hg,hl,hf⟩ := he
  exact ⟨I,fi,z,g,hg.trans (Nat.mul_le_mul_right _ hs),hl,hf⟩

/-- Only the ternary tests needed to keep the folded gate tables
unchanged are charged. The binary part costs one equation in total. -/
theorem rank_basis (A : Fin s → Fin (m+w) → Bit) (B : Fin s → Freq (m+w))
    (p : Fin s → Bit → Trit → Bit) (q : Fin s → Bit → Trit → Trit)
    (iso : Isolates (origin _) (binarySum A B p) (ternarySum A B q))
    (hs : 1+(s*2)^2 ≤ 2^a) (sp : 0 < s)
    {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, ternarySum A B q (Fin.append (f x) (origin w)) = 0)
    (U : Fin s → Fin k → Bit) (V : Fin s → Freq k)
    (hu : ∀ i x, dot (A i ∘ Fin.castAdd w) (f x) = dot (U i) x)
    (hv : ∀ i x, dot (B i ∘ Fin.castAdd w) (f x) = dot (V i) x)
    {I : Type} [Fintype I] (sel : I → Cube k)
    (suff : ∀ y, (∀ i, ternarySum A B q (Fin.append (f (sel i)) y) = 0) →
      ∀ x, ternarySum A B q (Fin.append (f x) y) = 0)
    (T : Fin r → Freq w)
    (dep : ∀ y, (∀ j, dot (T j) y = 0) → ∀ i c,
      foldTable (U i) (V i) (p i) c (dot (B i ∘ Fin.natAdd m) y) =
      foldTable (U i) (V i) (p i) c 0) :
    w ≤ (8*a+10)*(Fintype.card I+1)+5*r := by
  let F i := foldTable (U i) (V i) (p i)
  obtain ⟨v,hv'⟩ := aggregate (fun i => A i ∘ Fin.natAdd m) F
  let G (j : Option I) (y : Cube w) : Trit :=
    match j with
    | none => if dot v y = 0 then 0 else 1
    | some x => ternarySum A B q (Fin.append (f (sel x)) y)
  have h0 (j) : G j (origin w) = 0 := by
    cases j with
    | none => simp [G,dot,origin]
    | some x => exact hz (sel x)
  have he (j) : Expansion (s*2) 2 (G j) := by
    cases j with
    | none => exact parity_zero v sp
    | some x => exact append_expansion A B q (f (sel x)) (f := id) (fun i => Or.inr ⟨i,fun _ => rfl⟩)
  by_contra! h
  obtain ⟨y,hy,hg,ht⟩ := simultaneous_tight G h0 he T hs
    (Or.inr (by simpa [Cube,Fintype.card_fun] using h))
  have hpar : dot v y = 0 := by simpa [G] using hg none
  apply fold_change iso hf hz hy (suff y (fun x => hg (some x)))
  rw [fold_eq A B p f U V hu hv,fold_eq A B p f U V hu hv]
  have hsum := hv' y _ (dep y ht)
  rw [hpar,add_zero] at hsum
  simpa [F,dot,origin] using hsum

theorem rank_bound (A : Fin s → Fin (m+w) → Bit) (B : Fin s → Freq (m+w))
    (p : Fin s → Bit → Trit → Bit) (q : Fin s → Bit → Trit → Trit)
    (iso : Isolates (origin _) (binarySum A B p) (ternarySum A B q))
    (hs : 1+(s*2)^2 ≤ 2^a) (sp : 0 < s)
    {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, ternarySum A B q (Fin.append (f x) (origin w)) = 0)
    (U : Fin s → Fin k → Bit) (V : Fin s → Freq k)
    (hu : ∀ i x, dot (A i ∘ Fin.castAdd w) (f x) = dot (U i) x)
    (hv : ∀ i x, dot (B i ∘ Fin.castAdd w) (f x) = dot (V i) x)
    (T : Fin r → Freq w)
    (dep : ∀ y, (∀ j, dot (T j) y = 0) → ∀ i c,
      foldTable (U i) (V i) (p i) c (dot (B i ∘ Fin.natAdd m) y) =
      foldTable (U i) (V i) (p i) c 0) :
    w ≤ (8*a+10)*(2^k+1)+5*r := by
  simpa [Cube,Fintype.card_fun] using
    rank_basis A B p q iso hs sp hf hz U V hu hv id (fun _ h => h) T dep
open Growth

theorem count_basis (A : Fin s → Fin (m+w) → Bit) (B : Fin s → Freq (m+w))
    (p : Fin s → Bit → Trit → Bit) (q : Fin s → Bit → Trit → Trit)
    (iso : Isolates (origin _) (binarySum A B p) (ternarySum A B q))
    (hs : 1+(s*2)^2 ≤ 2^a) (sp : 0 < s)
    {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, ternarySum A B q (Fin.append (f x) (origin w)) = 0)
    {I : Type} [Fintype I] (sel : I → Cube k)
    (suff : ∀ y, (∀ i, ternarySum A B q (Fin.append (f (sel i)) y) = 0) →
      ∀ x, ternarySum A B q (Fin.append (f x) y) = 0) :
    w ≤ (8*a+10)*(Fintype.card I+1)+5*(univ.filter fun i => ¬ twiceSilent (B i ∘ Fin.castAdd w) f).card := by
  choose U hu using fun i => hf.tied.linear (A i ∘ Fin.castAdd w)
  choose V hv using fun i => hf.tied.linear (B i ∘ Fin.castAdd w)
  let R := univ.filter fun i => ¬ twiceSilent (B i ∘ Fin.castAdd w) f
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  apply rank_basis A B p q iso hs sp hf hz U V hu hv sel suff (fun j : Fin R.card => B (e j).val ∘ Fin.natAdd m)
  intro y h i c
  by_cases hi : i ∈ R
  · obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    rw [show dot (B i ∘ Fin.natAdd m) y = 0 by simpa [hj] using h j]
  have hn : ¬ crosses (U i) (V i) := by
    have ht : twiceSilent (B i ∘ Fin.castAdd w) f := by simpa [R] using hi
    obtain ⟨j,l,hne,hj,hl⟩ := ht
    intro hh
    rw [hv] at hj hl
    simp [dot,single] at hj hl
    exact hne ((silent _ _ hh).2 j l hj hl)
  rw [cancels _ _ _ hn,cancels _ _ _ hn]

theorem count_bound (A : Fin s → Fin (m+w) → Bit) (B : Fin s → Freq (m+w))
    (p : Fin s → Bit → Trit → Bit) (q : Fin s → Bit → Trit → Trit)
    (iso : Isolates (origin _) (binarySum A B p) (ternarySum A B q))
    (hs : 1+(s*2)^2 ≤ 2^a) (sp : 0 < s)
    {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, ternarySum A B q (Fin.append (f x) (origin w)) = 0) :
    w ≤ (8*a+10)*(2^k+1)+5*(univ.filter fun i => ¬ twiceSilent (B i ∘ Fin.castAdd w) f).card := by
  simpa [Cube,Fintype.card_fun] using
    count_basis A B p q iso hs sp hf hz id (fun _ h => h)

theorem cost_bound (C : Fin s → MOD6 n) (h : ComputesAND C)
    (hs : 1+(s*2)^2 ≤ 2^a) (k m R : ℕ)
    (grow : ∀ (A : Fin s → Fin m → Bit) (B : Fin s → Freq m) (q : Fin s → Bit → Trit → Trit),
      ternarySum A B q (origin _) = 0 → ∃ f : Cube k → Cube m, Face f ∧
        (∀ x, ternarySum A B q (f x)=0) ∧ (univ.filter fun i => ¬ twiceSilent (B i) f).card ≤ R) :
    n ≤ m + ((8*a+10)*(2^k+1)+5*R) := by
  by_contra! hroom
  let z := (8*a+10)*(2^k+1)+5*R+1
  have space : m+z ≤ n := by omega
  have sp : 0 < s := by
    by_contra! h0
    have e : s = 0 := by omega
    subst s
    obtain ⟨b,S,hS⟩ := h
    have hx := (hS (fun _ => true)).mpr (fun _ => rfl)
    have hy := hS (fun _ => false)
    simp at hx hy
    exact hy.mp hx ⟨0,by omega⟩
  have iso := translate_and C h
  unfold Solves at iso
  rw [(channels _).1,(channels _).2] at iso
  have ht := pad_tied space
  have hi := iso.tie ht (pad_inj space)
  choose A ha using fun i => ht.linear ((translate (C i)).a)
  choose B hb using fun i => ht.linear ((translate (C i)).b)
  simp only [Function.comp_def,binarySum,ternarySum,ha,hb] at hi
  obtain ⟨f,hf,hq,hr⟩ := grow (fun i => A i ∘ Fin.castAdd z) (fun i => B i ∘ Fin.castAdd z)
    (channel to3 (translate ∘ C)) (by simpa [ternarySum,dot,origin] using ((hi _).mpr rfl).2)
  have hh := count_bound A B (channel to2 (translate ∘ C)) (channel to3 (translate ∘ C))
    hi hs sp hf (fun x => by rw [prefix_sum]; exact hq x)
  exact (Nat.not_succ_le_self _) (hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hr) _))
open Intervals in

theorem interval_bound {d : ℕ} (hd : 2 ≤ d) (C : Fin s → MOD6 n) (h : ComputesAND C)
    (hs : 1+(s*2)^2 ≤ 2^a) (k : ℕ) :
    n ≤ used d a k + ((8*a+10)*(2^k+1)+5*((2*d+3)^k*(s*d)/(3*d)^k)) := by
  apply cost_bound C h hs k
  intro A B q hz
  obtain ⟨f,hf,hq,hc⟩ := Intervals.grow hd k A B q hz hs
  refine ⟨f,hf,hq,?_⟩
  apply (Nat.le_div_iff_mul_le (show 0 < (3*d)^k by positivity)).mpr
  rw [mul_comm]
  refine le_trans (Nat.mul_le_mul_left _ ?_) hc
  exact Weighted.remaining hd B f
end CC2.GateBound.Repair
end
