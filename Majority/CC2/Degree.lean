import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Model
open scoped Classical
open Finset
namespace CC2
variable {n d e : ℕ} {K : Type} [Field K]

/-- Sums of pure tensors with at most d nonconstant factors. -/
inductive Low (d : ℕ) : (Cube n → K) → Prop
| atom (a : K) (S : Finset (Fin n)) (h : S.card ≤ d) (v : Fin n → Bool → K)
    (hv : ∀ i, i ∉ S → v i true = v i false) :
    Low d (fun x => a * ∏ i, v i (x i))
| add {f g} : Low d f → Low d g → Low d (f + g)
variable {f g : Cube n → K}

theorem Low.const (a : K) : Low (n := n) d (fun _ => a) := by
  simpa using Low.atom (d := d) a (∅ : Finset (Fin n)) (by simp) (fun _ _ => 1) (by simp)

theorem Low.mono (h : Low d f) (hle : d ≤ e) : Low e f := by
  induction h with
  | atom a S hs v hv => exact .atom a S (hs.trans hle) v hv
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem Low.mul (hf : Low d f) (hg : Low e g) : Low (d+e) (f*g) := by
  induction hf with
  | add _ _ h₁ h₂ => rw [add_mul]; exact h₁.add h₂
  | atom a S hs v hv =>
    induction hg with
    | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂
    | atom b T ht w hw =>
      have h := Low.atom (n := n) (d := d+e) (a*b) (S ∪ T)
        ((card_union_le S T).trans (Nat.add_le_add hs ht)) (fun i y => v i y * w i y)
        (by intro i hi; simp only [mem_union, not_or] at hi; simp only [hv i hi.1, hw i hi.2])
      convert h using 1
      ext x
      simp only [Pi.mul_apply, prod_mul_distrib]
      ring

theorem Low.sub (hf : Low d f) (hg : Low d g) : Low d (f-g) := by
  have hn := (Low.const (n := n) (d := 0) (-1 : K)).mul hg
  rw [zero_add] at hn
  have he : (fun _ : Cube n => (-1 : K)) * g = -g := by ext; simp
  rw [he] at hn
  rw [sub_eq_add_neg]
  exact hf.add hn

theorem Low.sum {I : Type} (s : Finset I) (v : I → Cube n → K)
    (h : ∀ i ∈ s, Low d (v i)) : Low d (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Low.const 0
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Low.prod {I : Type} (s : Finset I) (v : I → Cube n → K)
    (h : ∀ i ∈ s, Low d (v i)) : Low (s.card*d) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Low.const 1
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_not_mem hi, Nat.add_mul, one_mul, Nat.add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Low.dot (a : Fin n → K) : Low 1 (CC2.dot a) := by
  let v (i : Fin n) (x : Cube n) : K := if x i then a i else 0
  have he : CC2.dot a = ∑ i, v i := by ext x; simp [CC2.dot, sum_apply, v]
  rw [he]
  apply Low.sum
  intro i _
  have h := Low.atom (d := 1) (1 : K) {i} (by simp)
    (fun j y => if j = i then if y then a i else 0 else 1)
    (by intro j hj; simp_all)
  convert h using 1
  ext x
  simp [v, prod_ite_eq']

def origin (n : ℕ) : Cube n := fun _ => false
def spike (n : ℕ) (K : Type) [Field K] (x : Cube n) : K := if x = origin n then 1 else 0

def tensor (z : Fin n → K) (x : Cube n) : K := ∏ i, if x i then z i else 1
def test (w : Fin n → K) (x : Cube n) : K := ∏ i, if x i then 1 else -w i

theorem annihilation (h : Low d f) (z w : Fin n → K)
    (hm : d < (univ.filter fun i => z i = w i).card) :
    ∑ x, test w x * (f x * tensor z x) = 0 := by
  induction h with
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, add_mul, mul_add, sum_add_distrib, h₁, h₂, add_zero]
  | atom a S hs v hv =>
    obtain ⟨i,hi,hn⟩ := Finset.exists_mem_not_mem_of_card_lt_card (hs.trans_lt hm)
    have hz := (mem_filter.mp hi).2
    let u (j : Fin n) (y : Bool) :=
      (if y then (1 : K) else -w j) * (v j y * (if y then z j else 1))
    have hz' : ∏ j, ∑ y, u j y = 0 := by
      apply Finset.prod_eq_zero (mem_univ i)
      simp [Fintype.sum_bool, u, hv i hn, hz]
      ring
    rw [Fintype.prod_sum (κ := fun _ => Bool) u] at hz'
    rw [← mul_zero a, ← hz', mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [u, test, tensor, prod_mul_distrib]
    ring

theorem test_spike (w : Fin n → K) (hw : ∀ i, w i ≠ 0) :
    ∑ x, test w x * spike n K x ≠ 0 := by
  simp [spike, test, origin, Finset.prod_ne_zero_iff, hw]
end CC2
