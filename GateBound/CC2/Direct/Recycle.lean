import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Lucas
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
import CC2.Circuit
import CC2.Degree
import CC2.Direct.Gate
import CC2.Family
import CC2.GateBound
import CC2.Goal
import CC2.Intervals
import CC2.Model
import CC2.Rank
import CC2.Stronger
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.Direct.Recycle
open GateBound GateBound.Growth GateBound.Growth.Intervals Paired
variable {s n m k w j d a : ℕ}

def permute (C : Fin s → MOD6 n) (e : Fin m ≃ Fin n) (i : Fin s) : MOD6 m :=
  ⟨(C i).wire ∘ e, (C i).bias, (C i).accept, (C i).weight⟩

theorem computes (C : Fin s → MOD6 n) (hc : ComputesAND C) (e : Fin m ≃ Fin n) :
    ComputesAND (permute C e) := by
  obtain ⟨b,S,h⟩ := hc
  refine ⟨b,S,fun x => ?_⟩
  have he (i) : (permute C e i).eval x = (C i).eval (x ∘ e.symm) := by
    have hh : dot ((C i).wire ∘ e) x = dot (C i).wire (x ∘ e.symm) := by
      unfold dot
      conv_rhs => rw [← Equiv.sum_comp e]
      simp
    simp only [ MOD6.eval,permute,hh]
  simp_rw [he,h]
  exact (e.symm.surjective.forall (p := fun i => x i = true)).symm

theorem tables (C : Fin s → MOD6 n) (e : Fin m ≃ Fin n) :
    Search.tables₃ (permute C e) = Search.tables₃ C := by
  funext i u v
  simp [Search.tables₃,channel,Search.gates,Gate.eval,translate,permute,dot,origin,
    Equiv.sum_comp e]

def billSum (j : ℕ) (C : Fin s → MOD6 (m+w)) (f : Cube k → Cube m) :=
  ∑ i, charge j (Search.rows₂ C i ∘ Fin.castAdd w) (Search.rows₃ C i ∘ Fin.castAdd w) f

def Bound (s k j D R A : ℕ) := ∀ (m w : ℕ) (C : Fin s → MOD6 (m+w)), ComputesAND C →
    ∀ {f : Cube k → Cube m}, Face f →
    (∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0) →
    D*w ≤ R + A*billSum j C f
variable {D R A : ℕ}

theorem Bound.reorder (h : Bound s k j D R A) (C : Fin s → MOD6 n)
    (hc : ComputesAND C) {f : Cube k → Cube n} (hf : Face f)
    (hz : ∀ x, Search.Q C (f x) = 0) (S : Finset (Fin n))
    (hoff : ∀ i, i ∉ S → ∀ x, f x i = false) :
    D*n ≤ D*S.card + R + A*∑ i, charge j (Search.rows₂ C i) (Search.rows₃ C i) f := by
  let p := fun i => i ∈ S
  let u := Fintype.card {i // p i}
  let v := Fintype.card {i // ¬p i}
  let e : Fin (u+v) ≃ Fin n := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans (Equiv.sumCompl p))
  let g (x) := f x ∘ e ∘ Fin.castAdd v
  have he (x) : Fin.append (g x) (origin v) = f x ∘ e := by
    funext i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i =>
      rw [Fin.append_right,Function.comp_apply]
      exact (hoff _ (by simp [e]; exact ((Fintype.equivFin {i // ¬p i}).symm i).property) x).symm
  have hg : Face g := by
    refine ⟨fun i => hf.tied (e (Fin.castAdd v i)),fun x hx => hf.detects x ?_⟩
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    change (f x ∘ e) i = false
    rw [← he,hx]
    cases i using Fin.addCases <;> simp [origin]
  have dot_eq {K : Type} [Field K] (b : Fin n → K) (x) :
      dot (b ∘ e ∘ Fin.castAdd v) (g x) = dot b (f x) := by
    have hh : dot (b ∘ e) (Fin.append (g x) (origin v)) = dot b (f x) := by
      rw [he]; exact Equiv.sum_comp e (fun i => if f x i then b i else 0)
    simpa [dot,Fin.sum_univ_add,origin] using hh
  have hq (x) : Search.Q (permute C e) (Fin.append (g x) (origin v)) = 0 := by
    unfold Search.Q
    rw [tables,prefix_sum]
    change ternarySum (fun i => Search.rows₂ C i ∘ e ∘ Fin.castAdd v)
      (fun i => Search.rows₃ C i ∘ e ∘ Fin.castAdd v) (Search.tables₃ C) (g x) = 0
    simp only [ternarySum,dot_eq]
    exact hz x
  have ht := h _ _ _ (computes C hc e) hg hq
  have eq : billSum j (permute C e) g =
      ∑ i, charge j (Search.rows₂ C i) (Search.rows₃ C i) f := by
    apply sum_congr rfl
    intro i _
    change charge j (Search.rows₂ C i ∘ e ∘ Fin.castAdd v)
      (Search.rows₃ C i ∘ e ∘ Fin.castAdd v) g = _
    simp only [charge,clean,live,twiceSilent,dot_eq]
    split_ifs <;> rfl
  rw [eq] at ht
  have hn : n = S.card+v := by
    have hh := Fintype.card_congr e
    simpa [u,p] using hh.symm
  calc
    D*n = D*(S.card+v) := congrArg (D*·) hn
    _ ≤ _ := by rw [mul_add]; omega

def weight (u : Cube w) := ∑ i, if u i then 1 else (0 : ℕ)

theorem Bound.extend (h : Bound s (k+1) j D R A) (C : Fin s → MOD6 (m+w))
    (hc : ComputesAND C) {f : Cube k → Cube m} (hf : Face f)
    {u : Cube w} (hu : u ≠ origin w)
    (hz : ∀ x, Search.Q C (joinMask f (toggle u) x) = 0) :
    D*w ≤ D*weight u + R + A*∑ i, bill
      (risk j (Search.rows₂ C i ∘ Fin.castAdd w) (Search.rows₃ C i ∘ Fin.castAdd w) f)
      (fee (Search.rows₃ C i ∘ Fin.castAdd w) f)
      (dot (Search.rows₂ C i ∘ Fin.natAdd m) u) (dot (Search.rows₃ C i ∘ Fin.natAdd m) u) := by
  let S := univ.filter fun i => Fin.append (fun _ : Fin m => true) u i = true
  have he : S.card = m + weight u := by
    unfold S weight
    rw [card_filter,Fin.sum_univ_add]
    simp
  have hg := Chain.switch hu
  have hb := h.reorder C hc (hf.join hg) hz S (by
    intro i hi x
    cases i using Fin.addCases with
    | left i => simp [S] at hi
    | right i =>
      simp [S] at hi
      simp only [joinMask,toggle,Fin.append_right]; split <;> simp [hi,origin])
  have hs := sum_le_sum (s := univ) (fun i _ =>
    advance j (Search.rows₂ C i) (Search.rows₃ C i) hf hg)
  rw [show toggle u (single 0) = u by simp [toggle,single]] at hs
  rw [he,mul_add,mul_add] at hb
  have := Nat.mul_le_mul_left A hs
  omega

theorem hits (t : Fin d) :
    2*(∑ p ∈ pairs d, if interval p t then 1 else (0:ℕ)) ≤ d*d := by
  let L : Fin d → ℕ := fun i => if i ≤ t then 1 else 0
  let H : Fin d → ℕ := fun i => if i ≤ t then 0 else 1
  have h : (∑ i, L i) + (∑ i, H i) = d := by
    rw [← sum_add_distrib]
    have hh (i) : L i + H i = 1 := by unfold L H; split <;> rfl
    simp [hh]
  have e (i l : Fin d) :
      (if i ≠ l then (if interval (i,l) t then 1 else 0) else 0) =
        L i * H l + H i * L l := by
    simp only [interval,Intervals.segment,decide_eq_true_eq,L,H]
    rcases le_total i l with h|h
    · rw [min_eq_left h,max_eq_right h]; split_ifs <;> omega
    rw [min_eq_right h,max_eq_left h]; split_ifs <;> omega
  rw [pairs,sum_filter,Fintype.sum_prod_type]
  simp_rw [e,sum_add_distrib,← mul_sum,← sum_mul]
  conv_rhs => rw [← h]
  generalize (∑ i, L i) = x, (∑ i, H i) = y
  rcases le_total x y with h|h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith

theorem occupied {g : Cube d → Cube n} (hg : Tied g) :
    2*(d-1)*(∑ p ∈ pairs d, weight (g (interval p))) ≤ (pairs d).card*(d*n) := by
  have hh (i : Fin n) : 2*(∑ p ∈ pairs d, if g (interval p) i then 1 else (0:ℕ)) ≤ d*d := by
    rcases hg i with hi|⟨t,ht⟩
    · simp [hi]
    simpa only [ht] using hits t
  have hb := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [← mul_sum,sum_comm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hb
  have hp : (pairs d).card = (d-1)*d := by
    have := count_pairs d
    rw [Nat.sub_mul,one_mul,← pow_two]; omega
  unfold weight
  rw [hp]
  nlinarith only [Nat.mul_le_mul_left (d-1) hb]

theorem menu (_hd : 2 ≤ d) (ha : 1 ≤ a) (hs : s ≤ 2^a*2^k)
    (hw : Reduced.length a k (d-1) ≤ w)
    (C : Fin s → MOD6 (m+w)) {f : Cube k → Cube m}
    (hz : ∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0) :
    ∃ g : Cube d → Cube w, Tied g ∧
      2*(d-1)*(∑ p ∈ pairs d, weight (g (interval p))) ≤
        (pairs d).card*(d*Reduced.length a k (d-1)) ∧
      ∀ p ∈ pairs d, g (interval p) ≠ origin w ∧
        ∀ x, Search.Q C (joinMask f (toggle (g (interval p))) x) = 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hw
  let l := Reduced.length a k (d-1)
  let A := Search.rows₂ C
  let B := Search.rows₃ C
  let T (x : Cube k) (i : Fin s) (u : Bit) (v : Trit) :=
    Search.tables₃ C i (dot (A i ∘ Fin.castAdd (l+t)) (f x) + u)
      (dot (B i ∘ Fin.castAdd (l+t)) (f x) + v)
  have he (x : Cube k) (y : Cube l) :
      Search.Q C (Fin.append (f x) (Fin.append y (origin t))) =
      ternarySum (fun i => A i ∘ Fin.natAdd m ∘ Fin.castAdd t)
        (fun i => B i ∘ Fin.natAdd m ∘ Fin.castAdd t) (T x) y := by
    simp [Search.Q,T,A,B,l,ternarySum,dot,Fin.sum_univ_add,origin]
  have ho : Fin.append (origin l) (origin t) = origin (l+t) := by
    funext i; cases i using Fin.addCases <;> simp [origin]
  obtain ⟨G,hG,hz'⟩ := Reduced.chain (d-1) _ _ T
    (fun x => by rw [← he,ho]; exact hz x) ha hs
  let J (i : Fin (d-1)) : Fin d := ⟨i.val,by omega⟩
  let F (x : Cube d) := G (x ∘ J)
  have ht : Tied F := hG.tied.comp (show Tied (fun x : Cube d => x ∘ J) from
    fun i => Or.inr ⟨J i,fun _ => rfl⟩)
  let g (x) := Fin.append (F x) (origin t)
  refine ⟨g,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa only [g,Fin.append_left] using ht i
    | right i => exact Or.inl (fun x => by simp [g,origin])
  · have eq (x) : weight (g x) = weight (F x) := by
      unfold weight g; rw [Fin.sum_univ_add]; simp [origin]
    simp_rw [eq]
    exact occupied ht
  intro p hp
  let u := min p.1 p.2
  let v := max p.1 p.2
  have huv : u < v := by
    have := (mem_filter.mp hp).2
    unfold u v
    rcases lt_or_gt_of_ne this with h|h
    · rwa [min_eq_left h.le,max_eq_right h.le]
    rwa [min_eq_right h.le,max_eq_left h.le]
  have eq : interval p ∘ J = Chain.part (d-1) u v := by funext i; rfl
  constructor
  · intro h
    have hh : F (interval p) = origin l := by
      funext i; simpa [g,origin] using congrFun h (Fin.castAdd t i)
    unfold F at hh
    have h' := congrFun (hG.detects _ hh) (⟨u.val,by omega⟩ : Fin (d-1))
    rw [eq] at h'
    simp [Chain.part,origin,show u.val < v.val from huv] at h'
  intro x
  unfold joinMask toggle
  split
  · unfold g F; rw [he,eq]; exact hz' _ _ _ (by omega)
  exact hz _

theorem combine {u b : ℕ} (hd : 2 ≤ d) (W P : Fin d × Fin d → ℕ)
    (hw : 2*(d-1)*(∑ p ∈ pairs d, W p) ≤ (pairs d).card*(d*u))
    (hp : 3*(d-1)*(∑ p ∈ pairs d, P p) ≤ (pairs d).card*(2*d*b))
    (h : ∀ p ∈ pairs d, D*w ≤ D*W p + R + A*P p) :
    6*(d-1)*D*w ≤ 3*d*D*u + 6*(d-1)*R + 4*d*A*b := by
  have hn : (pairs d).Nonempty :=
    ⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_univ _,by simp [Fin.ext_iff]⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hn)
  have he := sum_le_sum h
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at he
  nlinarith only [Nat.mul_le_mul_left (6*(d-1)) he,
    Nat.mul_le_mul_left (3*D) hw,Nat.mul_le_mul_left (2*A) hp]

def reserve (D R d u : ℕ) :=
  max (6*(d-1)*D*u) (3*d*D*u + 6*(d-1)*R)

/-- A single backwards step. The first entry in the maximum pays for a
short suffix. The other pays the expected support of the new switch. -/
theorem Bound.step (h : Bound s (k+1) j D R A) (hd : 2 ≤ d)
    (ha : 1 ≤ a) (hs : s ≤ 2^a*2^k) :
    Bound s k (j+1) (6*(d-1)*D) (reserve D R d (Reduced.length a k (d-1))) (4*d*A) := by
  intro m w C hc f hf hz
  let l := Reduced.length a k (d-1)
  by_cases hw : l ≤ w
  · obtain ⟨g,hg,hW,hg'⟩ := menu hd ha hs hw C hz
    let r (i) := risk j (Search.rows₂ C i ∘ Fin.castAdd w) (Search.rows₃ C i ∘ Fin.castAdd w) f
    let t (i) := fee (Search.rows₃ C i ∘ Fin.castAdd w) f
    let X (i) := Search.rows₂ C i ∘ Fin.natAdd m
    let Y (i) := Search.rows₃ C i ∘ Fin.natAdd m
    choose V hV using fun i => hg.linear (X i)
    choose U hU using fun i => hg.linear (Y i)
    let P (p) := ∑ i, bill (r i) (t i) (dot (X i) (g (interval p))) (dot (Y i) (g (interval p)))
    have hp : 3*(d-1)*(∑ p ∈ pairs d, P p) ≤ (pairs d).card*(2*d*billSum (j+1) C f) := by
      have hh := sum_le_sum (s := univ) (fun i _ => average (V i) (U i) (r i) (t i))
      rw [← mul_sum,← mul_sum,← mul_sum] at hh
      unfold P
      rw [sum_comm]
      simp_rw [hV,hU]
      simp only [r,t,split_cost] at hh
      exact hh
    exact (combine hd _ _ hW hp (fun p h₁ => h.extend C hc hf (hg' p h₁).1 (hg' p h₁).2)).trans
      (Nat.add_le_add_right (le_max_right _ _) _)
  exact (Nat.mul_le_mul_left _ (not_le.mp hw).le).trans
    ((le_max_left _ _).trans (Nat.le_add_right _ _))

theorem Bound.root (h : Bound s 0 j D R A) (C : Fin s → MOD6 n) (hc : ComputesAND C) :
    D*n ≤ R + A*(s*(j+4)) := by
  let f : Cube 0 → Cube n := fun _ => origin n
  have hf : Face f := ⟨fun _ => Or.inl (fun _ => rfl),fun _ _ => Subsingleton.elim _ _⟩
  have hb := h.reorder C hc hf (fun _ => (Search.centered C).2) ∅ (fun _ _ _ => rfl)
  have he (i) : charge j (Search.rows₂ C i) (Search.rows₃ C i) f = j+4 :=
    if_pos (fun i => Fin.elim0 i)
  simpa only [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,card_empty,mul_zero,
    zero_add] using hb

structure Budget where
  scale : ℕ
  space : ℕ
  price : ℕ

def Budget.push (b : Budget) (d u : ℕ) : Budget :=
  ⟨6*(d-1)*b.scale, reserve b.scale b.space d u, 4*d*b.price⟩

/-- Index the schedule by the number of switches still to come after a round. -/
def budget (d u : ℕ → ℕ) (initial : Budget) : ℕ → Budget
  | 0 => initial
  | j+1 => (budget d u initial j).push (d j) (u j)

theorem iterate (z : ℕ) (ha : 1 ≤ a) (hs : s ≤ 2^(a+k-1))
    (d : ℕ → ℕ) (hd : ∀ i < k, 2 ≤ d i) (u : ℕ → ℕ)
    (hu : ∀ i < k, Reduced.length (a+i) (k-(i+1)) (d i-1) ≤ u i) (initial : Budget)
    (h : Bound s k z initial.scale initial.space initial.price) (hj : j ≤ k) :
    let b := budget d u initial j
    Bound s (k-j) (z+j) b.scale b.space b.price := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have hh := ih (by omega)
    dsimp only at hh
    rw [show k-j = k-(j+1)+1 by omega] at hh
    have ht := hh.step (hd j hj) (by omega : 1 ≤ a+j) (by
      rw [← pow_add,show a+j+(k-(j+1)) = a+k-1 by omega]; exact hs)
    dsimp only
    intro m w C hc f hf hz
    apply (ht m w C hc hf hz).trans
    apply Nat.add_le_add_right
    simp only [budget,Budget.push,reserve]
    have he := hu j hj
    gcongr
end CC2.Direct.Recycle
end
