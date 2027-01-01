import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.Model
import CC2.Rank
import CC2.Replace
open Finset
open scoped Classical
noncomputable section
namespace CC2.Search
variable {n s d e k t N : ℕ} {J K : Type} [Field J] [Fintype J] [Field K]
variable {p : Phase J K} {S T : Finset (Fin n → J)} {f g : Cube n → K}

/-- A frequency is indexed by the additive row before applying the character. -/
def OnRows (p : Phase J K) (S : Finset (Fin n → J)) (d : ℕ) (f : Cube n → K) :=
  ∃ a : (Fin n → J) → Cube n → K, (∀ z ∈ S, Low d (a z)) ∧
    ∀ x, f x = ∑ z ∈ S, a z x * (p.χ (dot z x) : K)

theorem OnRows.expand (h : OnRows p S d f) {m : ℕ} (hm : S.card ≤ m) : Expansion m d f := by
  obtain ⟨a,ha,eq⟩ := h
  refine ⟨S, inferInstance,fun z j => p.χ (z.val j),fun z => a z.val,
    by simpa using hm, fun z => ha _ z.property, ?_⟩
  intro x
  rw [eq,← sum_subtype S (fun _ => Iff.rfl) (fun z => a z x * tensor (fun j => (p.χ (z j) : K)) x)]
  apply sum_congr rfl
  intro z _
  simpa using congrArg (fun y => a z x * y) (p.tensor_dot 1 z x)

/-- Group a finite expansion by the row actually used, including collisions. -/
theorem collect_rows {I : Type} (U : Finset I) (z : I → Fin n → J)
    (a : I → Cube n → K) (ha : ∀ i ∈ U, Low d (a i))
    (hz : ∀ i ∈ U, z i ∈ S)
    (eq : ∀ x, f x = ∑ i ∈ U, a i x * (p.χ (dot (z i) x) : K)) : OnRows p S d f := by
  refine ⟨fun w => ∑ i ∈ U.filter (fun j => z j = w), a i,
    fun _ _ => Low.sum _ _ (fun i hi => ha i (mem_filter.mp hi).1),?_⟩
  intro x
  rw [eq,← sum_fiberwise_of_maps_to hz]
  apply sum_congr rfl
  intro w _
  dsimp only
  rw [sum_apply,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem OnRows.product (h : OnRows p S d f) (h' : OnRows p T e g)
    {U : Finset (Fin n → J)} (sub : ∀ a ∈ S, ∀ b ∈ T, a+b ∈ U) :
    OnRows p U (d+e) (f*g) := by
  obtain ⟨a,ha,eq⟩ := h
  obtain ⟨b,hb,eq'⟩ := h'
  apply collect_rows (S ×ˢ T) (fun i => i.1+i.2) (fun i => a i.1 * b i.2)
  · intro i hi
    obtain ⟨hu,hv⟩ := mem_product.mp hi
    exact (ha _ hu).mul (hb _ hv)
  · intro i hi
    obtain ⟨hu,hv⟩ := mem_product.mp hi
    exact sub _ hu _ hv
  intro x
  rw [Pi.mul_apply,eq,eq',sum_product,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  have sum : dot (u+v) x = dot u x + dot v x := by
    unfold dot
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x i <;> simp
  rw [sum,p.add,Units.val_mul,Pi.mul_apply]
  ring

theorem OnRows.complement (h : OnRows p S d f) (hz : 0 ∈ S) : OnRows p S d (1-f) := by
  obtain ⟨a,ha,eq⟩ := h
  refine ⟨fun w => (fun _ => if w = 0 then 1 else 0) - a w,
    fun z h => (Low.const _).sub (ha z h),?_⟩
  intro x
  simp only [Pi.sub_apply,Pi.one_apply,sub_mul,sum_sub_distrib,eq,ite_mul,one_mul,zero_mul]
  simp [hz,dot,p.zero]

theorem phase_rows (p : Phase J K) (A : Fin s → Fin n → J)
    (v : Fin s → J → Cube n → K) (hv : ∀ i y, Low d (v i y))
    (sub : ∀ i (b : J), (fun j => b*A i j) ∈ S) :
    OnRows p S d (fun x => ∑ i, v i (dot (A i) x) x) := by
  let c (i : Fin s) (b y : J) := (p.χ (-(b*y)) : K) / (Fintype.card J : K)
  apply collect_rows (univ : Finset (Fin s × J)) (fun ib j => ib.2 * A ib.1 j)
    (fun ib => ∑ y, v ib.1 y * (fun _ => c ib.1 ib.2 y))
  · intro ib _
    exact Low.sum _ _ (fun y _ => (hv _ _).mul (Low.const (d := 0) _))
  · exact fun ib _ => sub _ _
  intro x
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [p.invert (fun y => v i y x) (dot (A i) x)]
  have he (b : J) : dot (fun j => b*A i j) x = b*dot (A i) x := by
    unfold dot
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    cases x j <;> simp
  simp only [he,sum_apply,Pi.mul_apply,c,mul_div_assoc]

def signs (A : Fin s → Fin n → Bit) := insert (0 : Fin n → Bit) (univ.image A)
variable (A : Fin s → Fin n → Bit) (B : Fin s → Freq n)
    (v : Fin s → Bit → Trit → Bit) (w : Fin s → Bit → Trit → Trit)

theorem ternary_rows : OnRows parity (signs A) 2 (ternarySum A B w) := by
  apply phase_rows parity A (fun i y x => w i y (dot (B i) x))
    (fun i y => table_low (e := 2) (B i) (w i y) (by decide) (by decide))
  intro i b
  rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) b with rfl|rfl
  · simp [signs,show (fun _ : Fin n => (0:Bit)) = 0 from rfl]
  · simp only [one_mul]
    exact mem_insert.mpr (.inr (mem_image_of_mem A (mem_univ i)))

theorem trit_test : ∀ x : Trit, 1 - x^2 ≠ 0 ↔ x = 0 := by decide
end CC2.Search
end
