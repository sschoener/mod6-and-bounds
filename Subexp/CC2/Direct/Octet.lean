import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Pi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.BlockSubexp
import CC2.Circuit
import CC2.Degree
import CC2.Direct.OctetField
import CC2.Direct.WeakBlocks
import CC2.Goal
import CC2.Model
import CC2.Subexp
import CC2.SubexpSharp
import CC2.WeakOR
open Finset
open scoped Classical
noncomputable section
namespace CC2.Direct.Octet
open Subexp SubexpSharp BlockSubexp

theorem chi_sum {ι : Type} (s : Finset ι) (f : ι → Trit) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert _ _ h ih => rw [sum_insert h,prod_insert h,chi_add,ih]

/-- **The octet identity.** Sixty-three characters sum to the indicator
of the empty octet in characteristic two. -/
theorem octet (y : Cube 8) :
    ∑ k : Y, chi (dot (row k) y) = if ∀ q, y q = false then 1 else 0 := by
  have e : y = ![y 0,y 1,y 2,y 3,y 4,y 5,y 6,y 7] := by
    funext q
    fin_cases q <;> rfl
  have h := octet8 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)
  rw [← e] at h
  rw [h]
  by_cases z : ∀ q, y q = false
  · simp [z]
  · rw [if_neg z,if_pos]
    by_contra hc
    apply z
    intro q
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at hc
    fin_cases q <;> simp_all
variable {n p m : ℕ} (oct : Fin n → Fin p) (pos : Fin n → Fin 8)

/-- The ternary row reading octet o through the local row κ o. -/
def form (κ : Fin p → Y) (i : Fin n) : Trit := row (κ (oct i)) (pos i)

/-- The octet o of an input, padded by zeros. -/
def loc (x : Cube n) (o : Fin p) : Cube 8 :=
  fun q => decide (∃ i, oct i = o ∧ pos i = q ∧ x i = true)
variable (inj : ∀ i j, oct i = oct j → pos i = pos j → i = j)

include inj in
theorem dot_form (κ : Fin p → Y) (x : Cube n) :
    dot (form oct pos κ) x = ∑ o, dot (row (κ o)) (loc oct pos x o) := by
  unfold dot
  rw [← Finset.sum_fiberwise (univ : Finset (Fin n)) oct]
  apply sum_congr rfl
  intro o _
  have e1 : ∑ i ∈ univ.filter (fun i => oct i = o), (if x i = true then form oct pos κ i else 0) =
      ∑ i ∈ univ.filter (fun i => oct i = o ∧ x i = true), row (κ o) (pos i) := by
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases ho : oct i = o <;> by_cases hx : x i = true <;> simp [ho,hx,form]
  have e2 : ∑ q, (if loc oct pos x o q = true then row (κ o) q else 0) =
      ∑ q ∈ (univ.filter (fun i => oct i = o ∧ x i = true)).image pos, row (κ o) q := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [mem_filter,mem_univ,true_and,loc,decide_eq_true_eq,mem_image]
    constructor
    · rintro ⟨i,h1,h2,h3⟩
      exact ⟨i,⟨h1,h3⟩,h2⟩
    · rintro ⟨i,⟨h1,h3⟩,h2⟩
      exact ⟨i,h1,h2,h3⟩
  rw [e1,e2,sum_image]
  intro i hi j hj h
  simp only [mem_filter,mem_univ,true_and] at hi hj
  exact inj i j (hi.1.trans hj.1.symm) h

include inj in
/-- The characters supported on the octets of S sum to the indicator
that these octets are empty. -/
theorem table (S : Finset (Fin p)) (x : Cube n) :
    ∑ κ ∈ supp Y S, chi (dot (form oct pos κ) x) =
      if ∀ i, oct i ∈ S → x i = false then 1 else 0 := by
  simp only [dot_form oct pos inj,chi_sum]
  unfold supp
  rw [← Finset.prod_univ_sum (fun i => if i ∈ S then (univ : Finset Y) else {0})
    (fun o k => chi (dot (row k) (loc oct pos x o)))]
  by_cases h : ∀ i, oct i ∈ S → x i = false
  · rw [if_pos h]
    apply prod_eq_one
    intro o _
    by_cases ho : o ∈ S
    · rw [if_pos ho,octet,if_pos]
      intro q
      simp only [loc,decide_eq_false_iff_not]
      rintro ⟨i,h1,_,h3⟩
      rw [h i (h1 ▸ ho)] at h3
      exact Bool.false_ne_true h3
    · rw [if_neg ho,sum_singleton,dot_zero_of _ _ (fun q _ => row_zero q),chi_zero]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi,hx⟩ := h
    apply prod_eq_zero (mem_univ (oct i))
    rw [if_pos hi,octet,if_neg]
    intro hq
    have := hq (pos i)
    simp only [loc,decide_eq_false_iff_not,not_exists,not_and] at this
    exact this i rfl rfl (by simpa using hx)
variable (c : Finset (Fin m) → ZMod 6) (blk : Fin p → Fin m) (A B : ℕ)

abbrev Idx := ↥(bindex blk Y A) ⊕ ↥(bindex (blk ∘ oct) Bit B)

def gate : Idx oct blk A B → Gate n
  | Sum.inl t => ⟨0,form oct pos t.val.2.2,
      fun _ q => lift2 (WeakBlocks.blank to2 c t.val.2.1 * (chi q).re)⟩
  | Sum.inr t => ⟨t.val.2.2,0,fun u _ => lift3 (WeakBlocks.blank to3 c t.val.2.1 *
      2^(pre (blk ∘ oct) t.val.2.1).card * hB u)⟩

def bank : Fin (Fintype.card (Idx oct blk A B)) → Gate n :=
  gate oct pos c blk A B ∘ (Fintype.equivFin _).symm
variable (ha : ∀ S, to2 (c S) ≠ 0 → S.card < A)
  (hb : ∀ S, to3 (c S) ≠ 0 → S.card < B)

include inj ha hb in
theorem evaluate (x : Cube n) :
    ∑ i, (bank oct pos c blk A B i).eval x = WeakOR.eval c (bor (blk ∘ oct) x) := by
  have E : ∑ i, (bank oct pos c blk A B i).eval x = ∑ i, (gate oct pos c blk A B i).eval x :=
    Equiv.sum_comp (Fintype.equivFin (Idx oct blk A B)).symm
      (fun i => (gate oct pos c blk A B i).eval x)
  rw [E,← sub_eq_zero,← WeakOR.crt_maps,map_sub,map_sub,sub_eq_zero,sub_eq_zero]
  constructor
  · simp only [Idx,Fintype.sum_sum_type,gate,Gate.eval,map_add,map_sum,to2_lift2,
      to2_lift3,sum_const_zero,add_zero]
    rw [Finset.sum_coe_sort (bindex blk Y A)
        (fun t => WeakBlocks.blank to2 c t.2.1 * (chi (dot (form oct pos t.2.2) x)).re),
      sum_bindex,← WeakBlocks.cut to2 c ha]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro S _
    dsimp only
    rw [← mul_sum]
    have r : ∑ κ ∈ supp Y (pre blk S), (chi (dot (form oct pos κ) x)).re =
        F4.reHom (∑ κ ∈ supp Y (pre blk S), chi (dot (form oct pos κ) x)) := by
      rw [map_sum]
      rfl
    rw [r,table oct pos inj]
    have e : (∀ i, oct i ∈ pre blk S → x i = false) ↔
        ∀ i ∈ S, bor (blk ∘ oct) x i = false := by
      rw [← pre_false]
      simp [pre]
    simp only [e]
    split_ifs <;> rfl
  · simp only [Idx,Fintype.sum_sum_type,gate,Gate.eval,map_add,map_sum,to3_lift2,
      to3_lift3,sum_const_zero,zero_add]
    rw [Finset.sum_coe_sort (bindex (blk ∘ oct) Bit B)
        (fun t => WeakBlocks.blank to3 c t.2.1 * 2^(pre (blk ∘ oct) t.2.1).card *
          hB (dot t.2.2 x)),
      sum_bindex,← WeakBlocks.cut to3 c hb]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro S _
    simp only [← mul_sum,sumB]
    simp only [pre_false]
    split_ifs
    · rw [mul_assoc,← pow_add,← two_mul,pow_mul,show (2:Trit)^2 = 1 by decide,one_pow,mul_one]
    · simp

include inj ha hb in
theorem solves (hc : WeakOR.Represents c) : Solves (bank oct pos c blk A B) := by
  unfold Solves Isolates
  intro x
  rw [Function.comp_apply,Function.comp_apply,crt_zero]
  unfold score
  change _ - (∑ i, (bank oct pos c blk A B i).eval (origin n)) = 0 ↔ _
  rw [evaluate oct pos inj c blk A B ha hb,evaluate oct pos inj c blk A B ha hb,
    bor_origin,(hc (origin m)).mpr rfl,sub_zero,hc]
  exact ⟨eq_origin_of_bor (blk ∘ oct),by rintro rfl; exact bor_origin _⟩

/-- Gates for m blocks of b octets, binary degree below A and ternary degree below B. -/
def cost (m b A B : ℕ) :=
  3 * ((∑ j ∈ range A, m.choose j * 63^(b*j)) +
       (∑ j ∈ range B, m.choose j * 2^(8*b*j)))

include inj ha hb in
theorem transfer (hc : WeakOR.Represents c) (eight : ∀ o, (pre oct {o}).card ≤ 8)
    (b : ℕ) (size : ∀ S, (pre blk S).card ≤ b * S.card) :
    ∃ s ≤ cost m b A B, ∃ C : Fin s → MOD6 n, ComputesAND C := by
  have raw (S : Finset (Fin m)) : (pre (blk ∘ oct) S).card ≤ 8*b*S.card := by
    have sub : pre (blk ∘ oct) S ⊆ (pre blk S).biUnion (fun j => pre oct {j}) := by
      intro i hi
      apply mem_biUnion.mpr
      exact ⟨oct i,by simpa [pre] using hi,by simp [pre]⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    have bound := sum_le_sum (s := pre blk S) (fun j _ => eight j)
    apply bound.trans
    rw [sum_const,smul_eq_mul,Nat.mul_comm _ 8,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 8 (size S)
  obtain ⟨D,hD⟩ := encode3 (bank oct pos c blk A B) (solves oct pos inj c blk A B ha hb hc)
  refine ⟨_,?_,D,hD⟩
  have h2 := card_bindex_le blk Y A b (by simp) size
  have h3 := card_bindex_le (blk ∘ oct) Bit B (8*b) (by simp) raw
  rw [card_Y] at h2
  simp only [ZMod.card] at h3
  simp only [cost,Idx,Fintype.card_sum,Fintype.card_coe]
  omega

/-- Octet and position of a raw bit in consecutive order. -/
def coct (n : ℕ) : Fin n → Fin (nb n 8) := cblk n 8 (by decide)
def cpos (n : ℕ) (i : Fin n) : Fin 8 := ⟨i.val % 8,Nat.mod_lt _ (by decide)⟩

theorem cinj (n : ℕ) (i j : Fin n) (h : coct n i = coct n j) (e : cpos n i = cpos n j) :
    i = j := by
  have h1 : i.val / 8 = j.val / 8 := congrArg Fin.val h
  have h2 : i.val % 8 = j.val % 8 := congrArg Fin.val e
  apply Fin.ext
  omega

/-- Consecutive octets grouped into blocks of b octets carry any weak polynomial. -/
theorem consecutive (n b A B : ℕ) (pos : 0 < b) (c : Finset (Fin (nb (nb n 8) b)) → ZMod 6)
    (hc : WeakOR.Represents c) (ha : ∀ S, to2 (c S) ≠ 0 → S.card < A)
    (hb : ∀ S, to3 (c S) ≠ 0 → S.card < B) :
    ∃ s ≤ cost (nb (nb n 8) b) b A B, ∃ C : Fin s → MOD6 n, ComputesAND C :=
  transfer (coct n) (cpos n) (cinj n) c (cblk (nb n 8) b pos) A B ha hb hc
    (fun o => by simpa [coct] using cblk_pre n 8 (by decide) {o}) b (cblk_pre _ _ pos)
end CC2.Direct.Octet
end
