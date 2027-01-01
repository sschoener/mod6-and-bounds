import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Degree
import CC2.Model
open Finset
open scoped Classical
namespace CC2
variable {n d e m l : ℕ} {K : Type} [Field K]

/-- At most m multiplicative frequencies with coefficient degree at most d. -/
def Expansion (m d : ℕ) (f : Cube n → K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → Fin n → Kˣ) (a : I → Cube n → K),
    Fintype.card I ≤ m ∧ (∀ i, Low d (a i)) ∧
    ∀ x, f x = ∑ i, a i x * tensor (fun j => (z i j : K)) x
variable {f g : Cube n → K}

theorem Low.expand (h : Low d f) : Expansion 1 d f := by
  refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => f, by simp, fun _ => h, ?_⟩
  simp [tensor]

theorem Expansion.add (hf : Expansion m d f) (hg : Expansion l d g) :
    Expansion (m+l) d (f+g) := by
  obtain ⟨I,fi,z,a,hc,ha,hf⟩ := hf
  obtain ⟨J,fj,w,b,hd,hb,hg⟩ := hg
  refine ⟨I ⊕ J, inferInstance, Sum.elim z w, Sum.elim a b, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hc hd
  · rintro (i|j)
    · exact ha i
    · exact hb j
  · intro x; simp [Fintype.sum_sum_type, hf, hg]

theorem Expansion.mul (hf : Expansion m d f) (hg : Expansion l e g) :
    Expansion (m*l) (d+e) (f*g) := by
  obtain ⟨I,fi,z,a,hc,ha,hf⟩ := hf
  obtain ⟨J,fj,w,b,hd,hb,hg⟩ := hg
  refine ⟨I × J, inferInstance, fun ij k => z ij.1 k * w ij.2 k,
    fun ij => a ij.1 * b ij.2, ?_, fun ij => (ha _).mul (hb _), ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hc hd
  · intro x
    rw [Pi.mul_apply, hf, hg, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have ht : tensor (fun k => ((z i k * w j k : Kˣ) : K)) x =
        tensor (fun k => (z i k : K)) x * tensor (fun k => (w j k : K)) x := by
      unfold tensor
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro k _
      cases x k <;> simp
    simp only [Pi.mul_apply, ht]; ring

theorem Expansion.prod {I : Type} (s : Finset I) (v : I → Cube n → K)
    (h : ∀ i ∈ s, Expansion m d (v i)) :
    Expansion (m^s.card) (s.card*d) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, card_empty, pow_zero]; exact (Low.const 1).expand
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_not_mem hi, pow_succ', Nat.add_mul, one_mul, Nat.add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Expansion.pow (h : Expansion m d f) (k : ℕ) :
    Expansion (m^k) (k*d) (f^k) := by
  simpa using Expansion.prod (univ : Finset (Fin k)) (fun _ => f) (fun _ _ => h)

theorem Expansion.compl (h : Expansion m d f) : Expansion (1+m) d (1-f) := by
  have hn := (Low.const (n := n) (d := 0) (-1 : K)).expand.mul h
  have he : (fun _ : Cube n => (-1 : K)) * f = -f := by ext; simp
  rw [zero_add, one_mul, he] at hn
  rw [sub_eq_add_neg]
  exact (Low.const 1).expand.add hn

/-- Number of words with at most d matches against the all-one word. -/
noncomputable def volume (K : Type) [Field K] [Fintype Kˣ] (n d : ℕ) :=
  (univ.filter (fun v : Fin n → Kˣ => (univ.filter (fun j => v j = 1)).card ≤ d)).card

theorem support_bound [Fintype Kˣ] (h : Expansion m d f) :
    (univ.filter (fun w : Fin n → Kˣ => ∑ x, test (fun j => (w j : K)) x * f x ≠ 0)).card
    ≤ m * volume K n d := by
  obtain ⟨I,fi,z,a,hc,ha,h⟩ := h
  let B (i : I) := univ.filter (fun w : Fin n → Kˣ =>
    (univ.filter (fun j => (z i j : K) = (w j : K))).card ≤ d)
  have covers : (univ.filter (fun w : Fin n → Kˣ => ∑ x, test (fun j => (w j : K)) x * f x ≠ 0)) ⊆ univ.biUnion B := by
    intro w hw
    by_contra hn
    apply (mem_filter.mp hw).2
    simp_rw [h, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    apply annihilation (ha i)
    apply lt_of_not_ge
    intro hm
    exact hn (mem_biUnion.mpr ⟨i,hi, mem_filter.mpr ⟨mem_univ _,hm⟩⟩)
  have size (i : I) : (B i).card ≤ volume K n d := by
    apply card_le_card_of_injOn (fun w => w / z i)
    · intro w hw
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa only [Pi.div_apply, div_eq_one, Units.ext_iff.symm, eq_comm] using (mem_filter.mp hw).2
    · intro u _ v _ h; exact div_left_injective h
  have bound := (card_le_card covers).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ (fun i _ => size i)))
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at bound
  exact bound.trans (Nat.mul_le_mul_right _ hc)
end CC2
