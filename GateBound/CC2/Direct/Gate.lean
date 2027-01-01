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
import CC2.Balls
import CC2.Binary
import CC2.Cover
import CC2.Degree
import CC2.Family
import CC2.Fourier
import CC2.Frequencies
import CC2.GateBound
import CC2.Goal
import CC2.Intervals
import CC2.Isolation
import CC2.Iteration10
import CC2.Model
import CC2.PowerBound
import CC2.Rank
import CC2.Repair
import CC2.Replace
import CC2.Stronger
import CC2.Switch
import CC2.Tied
import CC2.VolumeSharp
open Finset Submodule Module
open scoped Classical
noncomputable section
namespace CC2.Direct.Adaptive
open GateBound GateBound.Growth GateBound.Growth.Intervals
variable {n m k j d a s : ℕ}
variable {L : ℕ}

/-- One step of the induction that absorbs the logarithm into the power. -/
theorem absorb_step {x y u v b c A : ℕ}
    (h : x^95*y^96 ≤ A*b^60) (g : u*v ≤ c*y) (hu : 0 < u)
    (hc : 2^95*c^96 ≤ u^96*3^60) :
    (x*2)^95*v^96 ≤ A*(b*3)^60 := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 96) hu)
  calc
    _ = 2^95*x^95*(u*v)^96 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 96)
    _ = (2^95*c^96)*(x^95*y^96) := by ring
    _ ≤ _ := Nat.mul_le_mul hc h
    _ = _ := by ring
end CC2.Direct.Adaptive
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Dense
open GateBound
open Search.Guard (Mode)
variable {s n k a m w u r t e d h z b : ℕ}

theorem dot_sum (E : Fin s → Mode n) (I : Finset (Fin s)) (x : Cube n) :
    dot (∑ i ∈ I, E i) x = ∑ i ∈ I, dot (E i) x := by
  unfold dot
  rw [sum_comm (f := fun i j => if x j then E i j else 0)]
  apply sum_congr rfl
  intro i _
  cases x i <;> simp [sum_apply]

theorem dot_add (a b : Mode n) (x : Cube n) : dot (a+b) x = dot a x + dot b x := by
  simp only [dot,Pi.add_apply,ite_add_zero,sum_add_distrib]

theorem xor (E : Fin s → Mode n) (I J : Finset (Fin s)) (x : Cube n) :
    ∑ i ∈ I ∆ J, dot (E i) x = dot (∑ i ∈ I, E i) x + dot (∑ i ∈ J, E i) x := by
  have he (S : Finset (Fin s)) :
      ∑ i ∈ S, dot (E i) x = ∑ i, if i ∈ S then dot (E i) x else 0 := by simp [← sum_filter]
  rw [dot_sum,dot_sum,he,he I,he J,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ I <;> by_cases g : i ∈ J <;>
    simp [Finset.mem_symmDiff,h,g,show ∀ x : Bit, x+x = 0 by decide]
end CC2.Direct.Dense
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Dense
open GateBound
open Search.Guard (Mode)
variable {s n k a m w u r t e d h z b : ℕ}

theorem xor_row (E : Fin s → Mode n) (I J : Finset (Fin s)) :
    ∑ i ∈ I ∆ J, E i = (∑ i ∈ I, E i) + ∑ i ∈ J, E i := by
  funext l
  have he := xor E I J (single l)
  rw [← dot_sum,← dot_add] at he
  simpa [dot,single] using he
end CC2.Direct.Dense
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Compact
open GateBound GateBound.Growth GateBound.Growth.Intervals
variable {d n m k a j s L : ℕ}

def arity (j : ℕ) := ((j+2)*(j+9)+5)/6 + 1

def price (c : ℕ) (z : Trit) := if z = 0 then 0 else c

theorem weighted (b : Freq d) (c : ℕ) :
    3*(d-1)*(∑ p ∈ pairs d, price c (dot b (interval p))) ≤ (pairs d).card*(2*d*c) := by
  let Z := ((pairs d).filter fun p => dot b (interval p) = 0).card
  let N := ((pairs d).filter fun p => ¬dot b (interval p) = 0).card
  have hp := count_pairs d
  have he : Z + N = (pairs d).card := filter_card_add_filter_neg_card_eq_card _
  have hz : d^2 ≤ 3*(Z+d) := zeros b
  have hn : 3*N ≤ 2*d^2 := by omega
  have hc : (pairs d).card = (d-1)*d := by rw [Nat.sub_mul,one_mul,← pow_two]; omega
  have hs : (∑ p ∈ pairs d, price c (dot b (interval p))) = N*c := by
    simp [price,sum_ite,← sum_filter,N]
  rw [hs,hc]
  nlinarith only [Nat.mul_le_mul_right ((d-1)*c) hn]

theorem telescope {X Y S : ℕ} (h : 3*(arity j-1)*X ≤ 2*arity j*Y)
    (ih : 3^k*(j+3)*Y ≤ 2^k*(j+9)*S) :
    3^(k+1)*(j+2)*X ≤ 2^(k+1)*(j+8)*S := by
  have hd : (j+2)*(j+9) ≤ 6*(arity j-1) := by unfold arity; omega
  have hp : 0 < arity j-1 := by nlinarith only [hd,Nat.zero_le j]
  have hw : arity j*((j+2)*(j+9)) ≤ (arity j-1)*((j+3)*(j+8)) := by
    have e : arity j = (arity j-1)+1 := by omega
    nlinarith only [hd,congrArg (fun x => x*((j+2)*(j+9))) e]
  have aux : 3*(j+2)*(j+9)*X ≤ 2*(j+3)*(j+8)*Y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [Nat.mul_le_mul_right ((j+2)*(j+9)) h,Nat.mul_le_mul_right (2*Y) hw]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j+9 by omega)
  calc
    _ = 3^k*(3*(j+2)*(j+9)*X) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ aux
    _ = 2*(j+8)*(3^k*(j+3)*Y) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ih
    _ = _ := by ring
end CC2.Direct.Compact
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Chain
open GateBound GateBound.Growth GateBound.Growth.Intervals
variable {d n m k a j s L w : ℕ}

def length (a k : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => length a k d + ((2*a+16)*(2^k*(d+1))+1)

def part (d i j : ℕ) : Cube d := fun t => decide (i ≤ t.val ∧ t.val < j)

theorem switch {y : Cube n} (hy : y ≠ origin n) : Face (toggle y) := by
  constructor
  · intro j
    by_cases hj : y j = true
    · exact Or.inr ⟨0,fun x => by cases hx : x 0 <;> simp [toggle,hx,hj,origin]⟩
    exact Or.inl (fun x => by cases hx : x 0 <;> simp [toggle,hx,hj,origin])
  intro x hx
  funext i; fin_cases i
  cases hu : x 0 <;> simp [toggle,origin,hu] at *
  exact hy hx

theorem chain (d : ℕ) (A : Fin s → Fin (length a k d) → Bit) (B : Fin s → Freq (length a k d))
    (q : Cube k → Fin s → Bit → Trit → Trit) (hz : ∀ x, ternarySum A B (q x) (origin _) = 0)
    (hs : 1+(s*2)^2 ≤ 2^a) :
    ∃ f : Cube d → Cube (length a k d), Face f ∧
      ∀ x i j, j ≤ d → ternarySum A B (q x) (f (part d i j)) = 0 := by
  induction d with
  | zero =>
    exact ⟨id,⟨fun i => Fin.elim0 i,fun _ h => h⟩,fun x i j _ => by
      rw [Subsingleton.elim (id (part 0 i j)) (origin 0)]; exact hz x⟩
  | succ d ih =>
    let w := (2*a+16)*(2^k*(d+1))+1
    let m := length a k d
    obtain ⟨f,hf,hu⟩ := ih (fun i => A i ∘ Fin.castAdd w) (fun i => B i ∘ Fin.castAdd w)
      (by intro x; simpa [ternarySum,dot,origin] using hz x)
    let F (z : Cube k × Fin (d+1)) (y : Cube w) :=
      ternarySum A B (q z.1) (Fin.append (f (part d z.2 d)) y)
    have h0 (z) : F z (origin w) = 0 := by
      unfold F; rw [prefix_sum]; exact hu _ _ _ le_rfl
    obtain ⟨y,hy,hw,_⟩ := simultaneous_tight F h0 (fun z =>
      append_expansion A B (q z.1) (f (part d z.2 d)) (f := id) (fun i => Or.inr ⟨i,fun _ => rfl⟩))
      (r := 0) 0 hs (Or.inl (by simp [Cube,Fintype.card_fun,w]))
    refine ⟨joinMask f (toggle y),hf.join (switch hy),fun x i j hj => ?_⟩
    have eq : (fun t : Fin d => part (d+1) i j (Fin.castAdd 1 t)) = part d i (min j d) := by
      ext t; simp [part]
    unfold joinMask
    rw [eq]
    by_cases h : i ≤ d ∧ d < j
    · have he : toggle y (fun t => part (d+1) i j (Fin.natAdd d t)) = y := by
        simp [toggle,part,h]
      rw [he,min_eq_right (by omega : d ≤ j)]
      exact hw (x,⟨i,by omega⟩)
    have he : toggle y (fun t => part (d+1) i j (Fin.natAdd d t)) = origin w := by
      simp [toggle,part,h]
    rw [he,prefix_sum]
    exact hu _ _ _ (min_le_right _ _)
end CC2.Direct.Chain
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Chain
open GateBound GateBound.Growth GateBound.Growth.Intervals
variable {d n m k a j s L w : ℕ}
open Compact (price)

theorem length_le (k d : ℕ) :
    length a k d ≤ (d*(d+1))*((a+8)*2^k)+d := by
  induction d with
  | zero => simp [length]
  | succ d ih =>
    rw [length]
    apply (Nat.add_le_add_right ih _).trans
    exact le_of_eq (by ring)

theorem cost (k d : ℕ) (hd : 1 ≤ d) :
    length a k (d-1) ≤ d^2*((a+8)*2^k) := by
  have hp : 1 ≤ (a+8)*2^k := Nat.succ_le_of_lt (by positivity)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left]
  exact (length_le k j).trans (by nlinarith only [hp,Nat.mul_le_mul_left j hp])
end CC2.Direct.Chain
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Compact
open GateBound GateBound.Growth GateBound.Growth.Intervals
variable {d n m k a j s L : ℕ}

def width (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, j => width a k (j+1) + Chain.length a k (arity j-1)

def poly (j : ℕ) :=
  2377 + 1246*j + 263*j^2 + 26*j^3 + j^4

theorem poly_step (j : ℕ) :
    poly (j+1) + 36*arity j^2 ≤ 2*poly j := by
  have hh : 6*arity j ≤ (j+2)*(j+9)+11 := by unfold arity; omega
  have he := Nat.pow_le_pow_left hh 2
  rw [mul_pow] at he
  apply (Nat.add_le_add_left he _).trans
  unfold poly; exact le_of_eq (by ring)

theorem width_le (k j : ℕ) : 36*width a k j ≤ poly j*((a+8)*2^k) := by
  induction k generalizing j with
  | zero => simp [width]
  | succ k ih =>
    let d := arity j
    let x := (a+8)*2^k
    have he : Chain.length a k (d-1) ≤ d^2*x := Chain.cost _ _ (by unfold d arity; omega)
    rw [width,mul_add]
    apply (Nat.add_le_add (ih (j+1)) (Nat.mul_le_mul_left 36 he)).trans
    calc
      _ = (poly (j+1)+36*arity j^2)*x := by unfold d x; ring
      _ ≤ _ := Nat.mul_le_mul_right x (poly_step j)
      _ = _ := by unfold x; ring
end CC2.Direct.Compact
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Hex
variable {n k t : ℕ}

abbrev Sym := Bit × Trit
end CC2.Direct.Hex
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Paired
open GateBound GateBound.Growth GateBound.Growth.Intervals
variable {d n m k a j s L : ℕ}

def pref (b : Fin d → Hex.Sym) (i : Fin d) := ∑ t, if t < i then b t else 0

theorem segment_sum (b : Fin d → Hex.Sym) {i j : Fin d} (h : i ≤ j) :
    dot b (segment i j) + pref b i = pref b j := by
  unfold pref dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [Intervals.segment,decide_eq_true_eq]
  split_ifs <;> first | omega | simp_all

theorem collision (b : Fin d → Hex.Sym) (i j : Fin d) :
    dot b (interval (i,j)) = 0 ↔ pref b i = pref b j := by
  rcases le_total i j with h|h
  · simp only [interval,min_eq_left h,max_eq_right h]
    exact ⟨fun hz => by simpa [hz] using segment_sum b h,
      fun he => add_right_cancel ((segment_sum b h).trans (by rw [zero_add,he]))⟩
  simp only [interval,min_eq_right h,max_eq_left h]
  exact ⟨fun hz => by simpa [hz] using (segment_sum b h).symm,
    fun he => add_right_cancel ((segment_sum b h).trans (by rw [zero_add,he]))⟩

theorem collisions (f : Fin d → Hex.Sym) :
    d^2 ≤ 6 * ∑ i, ∑ j, if f i = f j then 1 else (0 : ℕ) := by
  let N (z : Hex.Sym) := (univ.filter fun i => f i = z).card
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
  simpa [ht,show Fintype.card Hex.Sym = 6 by decide] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Hex.Sym => (1:ℕ)) N

theorem zeros (b : Fin d → Hex.Sym) :
    d^2 ≤ 6 * (((pairs d).filter fun p => dot b (interval p) = 0).card + d) := by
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

def toll (c : ℕ) (z : Hex.Sym) := if z = 0 then 0 else c

theorem weighted (b : Fin d → Hex.Sym) (c : ℕ) :
    6*(d-1)*(∑ p ∈ pairs d, toll c (dot b (interval p))) ≤ (pairs d).card*(5*d*c) := by
  let Z := ((pairs d).filter fun p => dot b (interval p) = 0).card
  let N := ((pairs d).filter fun p => ¬dot b (interval p) = 0).card
  have hp := count_pairs d
  have he : Z + N = (pairs d).card := filter_card_add_filter_neg_card_eq_card _
  have hz : d^2 ≤ 6*(Z+d) := zeros b
  have hn : 6*N ≤ 5*d^2 := by omega
  have hc : (pairs d).card = (d-1)*d := by rw [Nat.sub_mul,one_mul,← pow_two]; omega
  have hs : (∑ p ∈ pairs d, toll c (dot b (interval p))) = N*c := by
    simp [toll,sum_ite,← sum_filter,N]
  rw [hs,hc]
  nlinarith only [Nat.mul_le_mul_right ((d-1)*c) hn]

def bill (r t : ℕ) (x : Bit) (y : Trit) := Compact.price r y + toll (4*t) (x,y)

theorem average (A : Fin d → Bit) (B : Freq d) (r t : ℕ) :
    3*(d-1)*(∑ p ∈ pairs d, bill r t (dot A (interval p)) (dot B (interval p))) ≤
      (pairs d).card*(2*d*(r+5*t)) := by
  let E (i) : Hex.Sym := (A i,B i)
  have he (x) : dot E x = (dot A x,dot B x) := by
    apply Prod.ext <;> simp [E,dot,Prod.fst_sum,Prod.snd_sum,apply_ite]
  simp only [bill,sum_add_distrib,← he]
  nlinarith only [Compact.weighted B r,weighted E (4*t)]

theorem select (A : Fin s → Fin d → Bit) (B : Fin s → Freq d) (r t : Fin s → ℕ) (hd : 2 ≤ d) :
    ∃ p ∈ pairs d, 3*(d-1)*(∑ i, bill (r i) (t i) (dot (A i) (interval p)) (dot (B i) (interval p))) ≤
      2*d*∑ i, (r i+5*t i) := by
  have hp : (pairs d).Nonempty :=
    ⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_univ _,by simp [Fin.ext_iff]⟩⟩
  by_contra! h
  have hh := sum_lt_sum_of_nonempty hp h
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at hh
  have hr := sum_le_sum (s := univ) (fun i _ => average (A i) (B i) (r i) (t i))
  rw [← mul_sum,← mul_sum,← mul_sum] at hr
  exact (not_lt_of_ge hr) hh

def live (A : Fin n → Bit) (B : Freq n) (f : Cube k → Cube n) :=
  ¬ twiceSilent B f ∧ ∀ i, dot B (f (single i)) = 0 → dot A (f (single i)) ≠ 0

def clean (B : Freq n) (f : Cube k → Cube n) := ∀ i, dot B (f (single i)) ≠ 0

def charge (j : ℕ) (A : Fin n → Bit) (B : Freq n) (f : Cube k → Cube n) :=
  if clean B f then j+4 else if live A B f then 4 else 0

def risk (j : ℕ) (A : Fin n → Bit) (B : Freq n) (f : Cube k → Cube n) :=
  if clean B f then j else if live A B f then 4 else 0

def fee (B : Freq n) (f : Cube k → Cube n) := if clean B f then 1 else 0

theorem split_cost (j : ℕ) (A : Fin n → Bit) (B : Freq n) (f : Cube k → Cube n) :
    risk j A B f + 5*fee B f = charge (j+1) A B f := by
  unfold risk charge fee; split_ifs <;> omega
end CC2.Direct.Paired
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Paired
open GateBound GateBound.Growth GateBound.Growth.Intervals
variable {d n m k a j s L : ℕ}
variable {l : ℕ}

theorem bit_join_left {f : Cube k → Cube n} {g : Cube l → Cube m} (hg : Tied g)
    (b : Fin (n+m) → Bit) (j : Fin k) :
    dot b (joinMask f g (single (Fin.castAdd l j))) =
      dot (b ∘ Fin.castAdd m) (f (single j)) := by
  have he : (fun i => single (Fin.castAdd l j) (Fin.natAdd k i)) = origin l := by
    funext i; simp [single,origin,Fin.ext_iff]; omega
  rw [joinMask,he,hg.zero]
  unfold single
  simp [dot,Fin.sum_univ_add,origin]

theorem bit_join_right {f : Cube k → Cube n} {g : Cube l → Cube m} (hf : Tied f)
    (b : Fin (n+m) → Bit) (j : Fin l) :
    dot b (joinMask f g (single (Fin.natAdd k j))) =
      dot (b ∘ Fin.natAdd n) (g (single j)) := by
  have he : (fun i => single (Fin.natAdd k j) (Fin.castAdd l i)) = origin k := by
    funext i; simp [single,origin,Fin.ext_iff]; omega
  rw [joinMask,he,hf.zero]
  unfold single
  simp [dot,Fin.sum_univ_add,origin]

theorem advance (j : ℕ) (A : Fin (n+m) → Bit) (B : Freq (n+m))
    {f : Cube k → Cube n} {g : Cube 1 → Cube m} (hf : Face f) (hg : Face g) :
    charge j A B (joinMask f g) ≤
      bill (risk j (A ∘ Fin.castAdd m) (B ∘ Fin.castAdd m) f) (fee (B ∘ Fin.castAdd m) f)
        (dot (A ∘ Fin.natAdd n) (g (single 0))) (dot (B ∘ Fin.natAdd n) (g (single 0))) := by
  let L := B ∘ Fin.castAdd m
  let x := dot (A ∘ Fin.natAdd n) (g (single 0))
  let y := dot (B ∘ Fin.natAdd n) (g (single 0))
  have hl := dot_join_left (f := f) hg.tied B
  have hr := dot_join_right (g := g) hf.tied B 0
  unfold charge
  split
  · rename_i h
    have hc : clean L f := fun i h0 => h _ ((hl i).trans h0)
    have hy : y ≠ 0 := fun h0 => h _ (hr.trans h0)
    change j+4 ≤ bill (risk j _ L f) (fee L f) x y
    simp [bill,risk,fee,toll,Compact.price,hc,hy]
  split
  · rename_i h
    have hv : live (A ∘ Fin.castAdd m) L f := by
      constructor
      · rintro ⟨i,l,hne,hi,hj⟩
        exact h.1 ⟨Fin.castAdd 1 i,Fin.castAdd 1 l,by simpa using hne,(hl i).trans hi,(hl l).trans hj⟩
      intro i hi he
      exact h.2 _ ((hl i).trans hi) ((bit_join_left (f := f) hg.tied A i).trans he)
    have hp : (x,y) ≠ (0 : Hex.Sym) := by
      intro he
      exact h.2 _ (hr.trans (congrArg Prod.snd he)) ((bit_join_right (g := g) hf.tied A 0).trans (congrArg Prod.fst he))
    change 4 ≤ bill (risk j _ L f) (fee L f) x y
    by_cases hc : clean L f
    · simp [bill,fee,toll,hp,hc]
    have hy : y ≠ 0 := by
      intro hy
      unfold clean at hc
      push_neg at hc
      obtain ⟨i,hi⟩ := hc
      exact h.1 ⟨Fin.castAdd 1 i,Fin.natAdd k 0,by simp [Fin.ext_iff]; omega,(hl i).trans hi,hr.trans hy⟩
    simp [bill,risk,Compact.price,hy,hc,hv]
  exact Nat.zero_le _
end CC2.Direct.Paired
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Paired
open GateBound GateBound.Growth GateBound.Growth.Intervals
variable {d n m k a j s L : ℕ}
variable {l : ℕ}
open Chain (length part switch chain)

theorem round {b : ℕ} (hd : 2 ≤ d) (A : Fin s → Fin (m+length a k (d-1)) → Bit)
    (B : Fin s → Freq (m+length a k (d-1))) (q : Fin s → Bit → Trit → Trit)
    (f : Cube k → Cube m)
    (hz : ∀ x, ternarySum (fun i => A i ∘ Fin.castAdd (length a k (d-1)))
      (fun i => B i ∘ Fin.castAdd (length a k (d-1))) q (f x) = 0)
    (hs : 1+(s*2)^2 ≤ 2^a) (D : Fin b → Fin (length a k (d-1)) → Bit)
    (E : Fin b → Freq (length a k (d-1))) (c t : Fin b → ℕ) :
    ∃ g : Cube 1 → Cube (length a k (d-1)), Face g ∧
      (∀ x, ternarySum A B q (joinMask f g x) = 0) ∧
      3*(d-1)*(∑ i, bill (c i) (t i) (dot (D i) (g (single 0))) (dot (E i) (g (single 0)))) ≤ 2*d*∑ i, (c i+5*t i) := by
  let w := length a k (d-1)
  let T (x : Cube k) (i : Fin s) (u : Bit) (v : Trit) :=
    q i (dot (A i ∘ Fin.castAdd w) (f x) + u) (dot (B i ∘ Fin.castAdd w) (f x) + v)
  have he (x : Cube k) (y : Cube w) : ternarySum A B q (Fin.append (f x) y) =
      ternarySum (fun i => A i ∘ Fin.natAdd m) (fun i => B i ∘ Fin.natAdd m) (T x) y := by
    simp [T,w,ternarySum,dot,Fin.sum_univ_add]
  obtain ⟨G,hG,hz'⟩ := chain (d-1) _ _ T (fun x => by rw [← he,prefix_sum]; exact hz x) hs
  let J (i : Fin (d-1)) : Fin d := ⟨i.val,by omega⟩
  let R (x : Cube d) := G (x ∘ J)
  have ht : Tied R := hG.tied.comp (show Tied (fun x : Cube d => x ∘ J) from
    fun i => Or.inr ⟨J i,fun _ => rfl⟩)
  choose V hV using fun i => ht.linear (D i)
  choose U hU using fun i => ht.linear (E i)
  obtain ⟨p,hp,hc⟩ := select V U c t hd
  let u := min p.1 p.2
  let v := max p.1 p.2
  have huv : u < v := by
    have := (mem_filter.mp hp).2
    unfold u v
    rcases lt_or_gt_of_ne this with h|h
    · rwa [min_eq_left h.le,max_eq_right h.le]
    rwa [min_eq_right h.le,max_eq_left h.le]
  have eq : interval p ∘ J = Chain.part (d-1) u v := by
    funext i; rfl
  have hn : R (interval p) ≠ origin w := by
    intro h
    have hh := congrFun (hG.detects _ h) (⟨u.val,by omega⟩ : Fin (d-1))
    rw [eq] at hh
    simp [Chain.part,origin,show u.val < v.val from huv] at hh
  refine ⟨toggle (R (interval p)),switch hn,?_,?_⟩
  · intro x
    unfold joinMask toggle
    split
    · rw [he]; unfold R; rw [eq]; exact hz' _ _ _ (by omega)
    rw [prefix_sum]; exact hz _
  · have eq : toggle (R (interval p)) (single 0) = R (interval p) := by simp [toggle,single]
    simp_rw [eq,hV,hU]; exact hc

theorem grow (k j : ℕ) (A : Fin s → Fin (Compact.width a k j) → Bit)
    (B : Fin s → Freq (Compact.width a k j)) (q : Fin s → Bit → Trit → Trit)
    (hz : ternarySum A B q (origin _) = 0) (hs : 1+(s*2)^2 ≤ 2^a)
    (N S : ℕ) (start : (j+k+2)*(s*(j+k+4)*N) ≤ (j+k+8)*S) :
    ∃ f : Cube k → Cube (Compact.width a k j), Face f ∧ (∀ x, ternarySum A B q (f x) = 0) ∧
      3^k*(j+2)*((∑ i, charge j (A i) (B i) f)*N) ≤ 2^k*(j+8)*S := by
  induction k generalizing j with
  | zero =>
    refine ⟨id,⟨fun i => Fin.elim0 i,fun _ h => h⟩,fun x => ?_,?_⟩
    · rw [Subsingleton.elim x (origin 0)]; exact hz
    have hc : (∑ i, charge j (A i) (B i) id) ≤ s*(j+4) := by
      simpa using sum_le_card_nsmul (univ : Finset (Fin s))
        (fun i => charge j (A i) (B i) id) (j+4)
        (fun i _ => by simp only [charge]; split_ifs <;> omega)
    simp only [pow_zero,one_mul,add_zero]
    simp only [add_zero] at start
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)).trans start
  | succ k ih =>
    let d := Compact.arity j
    have hd : 2 ≤ d := by
      have : 18 ≤ (j+2)*(j+9) := by nlinarith
      unfold d Compact.arity; omega
    let w := Chain.length a k (d-1)
    let m := Compact.width a k (j+1)
    let U (i) := A i ∘ Fin.castAdd w
    let V (i) := B i ∘ Fin.castAdd w
    obtain ⟨f,hf,hq,hc⟩ := ih (j+1) (fun i => A i ∘ Fin.castAdd w) (fun i => B i ∘ Fin.castAdd w)
      (by simpa [ternarySum,dot,origin] using hz) (by simpa only [show j+1+k = j+k.succ by omega] using start)
    obtain ⟨g,hg,hz',hcost⟩ := round hd A B q f hq hs (fun i => A i ∘ Fin.natAdd m)
      (fun i => B i ∘ Fin.natAdd m) (fun i => risk j (U i) (V i) f) (fun i => fee (V i) f)
    refine ⟨joinMask f g,hf.join hg,hz',?_⟩
    apply Compact.telescope _ hc
    rw [← mul_assoc (3*_),← mul_assoc (2*_)]
    apply Nat.mul_le_mul_right
    simp_rw [split_cost] at hcost
    exact (Nat.mul_le_mul_left _ (sum_le_sum (s := univ) (fun i _ => advance j (A i) (B i) hf hg))).trans hcost
end CC2.Direct.Paired
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Paired
open GateBound GateBound.Growth GateBound.Growth.Intervals
variable {d n m k a j s L : ℕ}
variable {l : ℕ}
open Chain (length part switch chain)
variable {w : ℕ}

theorem finish (C : Fin s → MOD6 (m+w)) (hc : ComputesAND C)
    (hs : 1+(s*2)^2 ≤ 2^a) (sp : 0 < s) {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0) :
    w ≤ (8*a+10)*(2^k+1)+5*(univ.filter fun i =>
      live (Search.rows₂ C i ∘ Fin.castAdd w) (Search.rows₃ C i ∘ Fin.castAdd w) f).card := by
  let A := Search.rows₂ C
  let B := Search.rows₃ C
  choose U hu using fun i => hf.tied.linear (A i ∘ Fin.castAdd w)
  choose V hv using fun i => hf.tied.linear (B i ∘ Fin.castAdd w)
  let R := univ.filter fun i => live (A i ∘ Fin.castAdd w) (B i ∘ Fin.castAdd w) f
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  apply Repair.rank_bound A B (Search.tables₂ C) (Search.tables₃ C) ((Search.correct_iff C).mp hc)
    hs sp hf hz U V hu hv (fun j : Fin R.card => B (e j).val ∘ Fin.natAdd m)
  intro y h i c
  by_cases hi : i ∈ R
  · obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    rw [show dot (B i ∘ Fin.natAdd m) y = 0 by simpa [hj] using h j]
  have hn : ¬ Iteration10.crosses (U i) (V i) := by
    intro hh
    obtain ⟨h1,h2⟩ := Iteration10.silent _ _ hh
    apply hi
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · rintro ⟨j,l,hne,hj,hl⟩
      rw [hv] at hj hl; simp [dot,single] at hj hl
      exact hne (h2 j l hj hl)
    intro j hj
    rw [hv] at hj; simp [dot,single] at hj
    rw [hu]; simp [dot,single,h1 j hj]
  rw [Iteration10.cancels _ _ _ hn,Iteration10.cancels _ _ _ hn]

theorem finite (C : Fin s → MOD6 n) (hc : ComputesAND C)
    (hs : 1+(s*2)^2 ≤ 2^a) (k : ℕ) :
    n ≤ Compact.width a k 0 + ((8*a+10)*(2^k+1)+5*(2^k*((k+2)*(s*(k+4)))/(3^k*(k+8)))) := by
  by_cases h : Compact.width a k 0 < n
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h.le
    have sp : 0 < s := by
      by_contra! h0
      have e : s = 0 := by omega
      subst s
      obtain ⟨b,S,hS⟩ := hc
      have hx := (hS (fun _ => true)).mpr (fun _ => rfl)
      have hy := hS (fun _ => false)
      simp at hx hy
      exact hy.mp hx ⟨0,by omega⟩
    let A (i) := Search.rows₂ C i ∘ Fin.castAdd w
    let B (i) := Search.rows₃ C i ∘ Fin.castAdd w
    have hz : ternarySum A B (Search.tables₃ C) (origin _) = 0 := by
      simpa [Search.Q,ternarySum,origin,dot] using (Search.centered C).2
    obtain ⟨f,hf,hq,ht⟩ := grow k 0 A B (Search.tables₃ C) hz hs (k+8) ((k+2)*(s*(k+4)))
      (by simp only [zero_add]; exact le_of_eq (by ring))
    have hq' (x) : Search.Q C (Fin.append (f x) (origin w)) = 0 := by
      unfold Search.Q; rw [prefix_sum]; exact hq _
    apply Nat.add_le_add_left
    apply (finish C hc hs sp hf hq').trans
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 3^k*(k+8))).mpr
    have he : 4*(univ.filter fun i => live (A i) (B i) f).card ≤ ∑ i, charge 0 (A i) (B i) f := by
      rw [card_filter,mul_sum]
      apply sum_le_sum; intro i _
      unfold charge; split_ifs <;> omega
    simp only [zero_add] at ht
    change (univ.filter fun i => live (A i) (B i) f).card * _ ≤ _
    nlinarith only [ht,Nat.mul_le_mul_right (3^k*2*(k+8)) he]
  omega

def allowance (L : ℕ) := 864*(L+1)

theorem room (k L : ℕ) (hl : 13 ≤ L) :
    2*(Compact.width (4*L+6) k 0 + (8*(4*L+6)+10)*(2^k+1)) ≤ allowance L*2^k := by
  have hw : 36*Compact.width (4*L+6) k 0 ≤ 2377*((4*L+6+8)*2^k) := Compact.width_le k 0
  have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  unfold allowance
  nlinarith only [hw,hp,Nat.mul_le_mul_left L hp,hl,Nat.mul_le_mul_right (2^k) hl]

theorem window (lo : 2^L ≤ n) (hi : n < 2^(L+1)) (hl : 13 ≤ L) :
    ∃ k, k+2 ≤ L ∧ 2*(Compact.width (4*L+6) k 0 + (8*(4*L+6)+10)*(2^k+1)) ≤ n ∧ 2^(L-k) ≤ 2*allowance L := by
  have stop : n < allowance L*2^(L-2+1) := by
    apply hi.trans_le
    rw [show L+1 = 2+(L-2+1) by omega,pow_add]
    exact Nat.mul_le_mul_right _ (by unfold allowance; omega)
  have ex : ∃ k, n < allowance L*2^(k+1) := ⟨L-2,stop⟩
  let k := Nat.find ex
  have hk : k ≤ L-2 := Nat.find_min' ex stop
  refine ⟨k,by omega,?_,?_⟩
  · cases e : k with
    | zero =>
      apply le_trans _ lo
      simp only [Compact.width,zero_add,pow_zero]
      clear lo hi stop ex k hk e
      induction L,hl using Nat.le_induction with
      | base => decide
      | succ i _ ih => rw [pow_succ]; omega
    | succ j => exact (Paired.room _ _ hl).trans (le_of_not_gt (Nat.find_min ex (show j < k by omega)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  rw [← pow_add,Nat.sub_add_cancel (by omega : k ≤ L),mul_comm 2, mul_assoc,← pow_succ']
  exact lo.trans (Nat.find_spec ex).le

theorem step (C : Fin s → MOD6 n) (hc : ComputesAND C)
    (hs : s ≤ n^2) (lo : 2^L ≤ n) (hi : n < 2^(L+1)) (hl : 13 ≤ L) :
    ∃ k, k+2 ≤ L ∧ n*3^k < 10*(s*(L+1))*2^k ∧ 2^(L-k) ≤ 2*allowance L := by
  obtain ⟨k,hk,hr,ht⟩ := Paired.window lo hi hl
  have hw : 1+(s*2)^2 ≤ 2^(4*L+6) := by
    have hh : s*2 < 2^((L+1)*2+1) := by
      rw [pow_succ,pow_mul]
      exact Nat.mul_lt_mul_of_pos_right (hs.trans_lt (Nat.pow_lt_pow_left hi (by decide))) (by decide)
    rw [add_comm,show 4*L+6 = ((L+1)*2+1)*2 by omega,pow_mul]
    exact Nat.succ_le_of_lt (Nat.pow_lt_pow_left hh (by decide))
  have h := Paired.finite C hc hw k

  have hu : n ≤ 10*(2^k*((k+2)*(s*(k+4)))/(3^k*(k+8))) := by omega
  have hn : 0 < n := lt_of_lt_of_le (by positivity) lo
  apply Exists.intro k
  refine ⟨hk,?_,ht⟩
  apply Nat.lt_of_mul_lt_mul_right (a := k+8)
  calc
    _ ≤ 10*(2^k*((k+2)*(s*(k+4)))) := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_right _ hu).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    _ = 10*(s*(k+2))*2^k*(k+4) := by ring
    _ < _ := by
      have sp : 0 < s := by by_contra! h0; simp [show s = 0 by omega] at hu; omega
      exact Nat.mul_lt_mul_of_le_of_lt (by gcongr 10*(_*?_)*_; omega) (by omega) (by positivity)

theorem combine (hk : k ≤ L) (lo : 2^L ≤ n)
    (hu : n*3^k < 10*(s*(L+1))*2^k) (ht : 2^(L-k) ≤ 2*allowance L) :
    (3^L)^5 < 2^49*(L+1)^8*s^5 := by
  let m := L-k
  have he : k+m = L := Nat.add_sub_of_le hk
  have h : 2^m*3^k < 10*(s*(L+1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^k)
    rw [mul_right_comm,← pow_add,mul_comm,show m+k = L by omega,mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lo) hu
  have hh : 0 < 2*allowance L := by unfold allowance; positivity
  calc
    _ = (3^k)^5*(3^m)^5 := by rw [← mul_pow,← pow_add,he]
    _ ≤ _ := Nat.mul_le_mul_left _ (remainder m)
    _ = (2^m*3^k)^5*(2^m)^3 := by ring
    _ < _ := Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0))
      (Nat.pow_le_pow_left ht 3) (Nat.pow_pos hh)
    _ = (10^5*(2*864)^3)*((L+1)^8*s^5) := by unfold allowance; ring
    _ ≤ _ := by rw [mul_assoc (2^49)]; exact Nat.mul_le_mul_right _ (by decide : 10^5*(2*864)^3 ≤ 2^49)

/-- Unrestricted gates, with a round-dependent interval count. -/
theorem near_power (C : Fin s → MOD6 n) (hn : 0 < n) (hc : ComputesAND C) :
    (3^(Nat.log 2 n))^5 < 2^49*(Nat.log 2 n+1)^8*s^5 := by
  let L := Nat.log 2 n
  have lo : 2^L ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hi : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  by_cases hl : 13 ≤ L
  · by_cases hs : s ≤ n^2
    · obtain ⟨k,hk,h,ht⟩ := Paired.step C hc hs lo hi hl
      exact Paired.combine (by omega) lo h ht
    have h : 3^L < s := by
      apply lt_of_le_of_lt _ (lt_of_not_ge hs)
      apply le_trans _ (Nat.pow_le_pow_left lo 2)
      rw [← pow_mul,mul_comm L,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))
  have sp : 0 < s := by
    have old := Intervals.near_power C hn hc
    by_contra! h
    simp [show s = 0 by omega] at old
  by_cases hx : 9 ≤ L
  · have hs : 16 ≤ s := by
      by_contra! h
      have hh := Paired.finite C hc (by norm_num; nlinarith : 1+(s*2)^2 ≤ 2^10) 0
      have hn := (Nat.pow_le_pow_right (by decide : 0 < 2) hx).trans lo
      simp only [Compact.width,zero_add,pow_zero,add_zero,one_mul,Nat.div_one] at hh
      omega
    calc
      _ ≤ (3^12)^5 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (show L ≤ 12 by omega)) _
      _ < 2^49*10^8*16^5 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left hs _)
  by_cases hy : 3 ≤ L
  · calc
      _ ≤ (3^8)^5 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (show L ≤ 8 by omega)) _
      _ < 2^49*4^8*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (Nat.one_le_pow _ _ sp)
  calc
    _ ≤ (3^2)^5 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (show L ≤ 2 by omega)) _
    _ < 2^49 := by decide
    _ ≤ _ := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)

private theorem back {x y u v b c A : ℕ}
    (h : (x*2)^95*v^96 ≤ A*(b*3)^60) (g : u*y ≤ c*v) (hu : 0 < u)
    (hc : 3^60*c^96 ≤ 2^95*u^96) :
    x^95*y^96 ≤ A*b^60 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^60*u^96 by positivity)
  calc
    _ = x^95*(3^60*(u*y)^96) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 96))
    _ = x^95*((3^60*c^96)*v^96) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = ((x*2)^95*v^96)*u^96 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = _ := by ring

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
theorem absorb (L : ℕ) :
    (2^(L+1))^95 * (L+1)^96 ≤ 2^962 * (3^L)^60 := by
  have peak : (2^(1416+1))^95 * (1416+1)^96 ≤ 2^962 * (3^1416)^60 := by decide +kernel
  rcases le_total L 1416 with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact peak
    | of_succ j hj ih =>
      have step : 1417*(j+1) ≤ 1416*(j+1+1) := by omega
      rw [pow_succ 2 (j+1),pow_succ 3 j] at ih
      exact back ih step (by decide) (by decide +kernel)
  induction L,h using Nat.le_induction with
  | base => exact peak
  | succ j hj ih =>
    have step : 1417*(j+1+1) ≤ 1418*(j+1) := by omega
    rw [pow_succ 2 (j+1),pow_succ 3 j]
    exact Adaptive.absorb_step ih step (by decide) (by decide +kernel)
end CC2.Direct.Paired
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Shifts
open GateBound Search Dense
variable {n m k u d h b r s t a : ℕ}

theorem plus (A : Fin s → Fin n → Bit)
    {x y : Fin n → Bit} (hx : x ∈ smallSums A k) (hy : y ∈ smallSums A m) :
    x+y ∈ smallSums A (k+m) := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨U ∆ V,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩,xor_row _ _ _⟩
  have sub : U ∆ V ⊆ U ∪ V := by
    intro i hi
    rcases mem_symmDiff.mp hi with h|h
    · exact mem_union_left _ h.1
    exact mem_union_right _ h.1
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (mem_filter.mp hu).2 (mem_filter.mp hv).2))

def shift (x y : Cube n) : Cube n := fun i => Bool.xor (x i) (y i)
def twist (x : Cube n) (B : Freq n) : Freq n := fun i => if x i then -B i else B i

theorem bit (x y : Cube n) (A : Fin n → Bit) :
    dot A (shift x y) = dot A x + dot A y := by
  unfold dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (show ∀ a : Bit, ∀ b c : Bool, (if Bool.xor b c then a else 0) =
    (if b then a else 0)+(if c then a else 0) by decide) _ _ _

theorem trit (x y : Cube n) (B : Freq n) :
    dot B (shift x y) = dot B x + dot (twist x B) y := by
  unfold dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (show ∀ a : Trit, ∀ b c : Bool, (if Bool.xor b c then a else 0) =
    (if b then a else 0)+(if c then (if b then -a else a) else 0) by decide) _ _ _
end CC2.Direct.Shifts
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Combined
open GateBound Search VolumeSharp
variable {s n k a w m r d b : ℕ} {I : Type}

theorem one (A : Fin s → Fin w → Bit) (B : Fin s → Freq w)
    (q : Fin s → Bit → Trit → Trit) :
    OnRows parity (smallSums A 1) 2 (ternarySum A B q) := by
  apply (ternary_rows _ _ _).extend _ le_rfl
  intro v hv
  rcases mem_insert.mp hv with h|h
  · subst v
    exact mem_image.mpr ⟨∅,by simp,by simp⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨{i},by simp,by simp⟩

theorem product (A : Fin s → Fin w → Bit) (F : I → Cube w → Trit)
    (he : ∀ i, OnRows parity (smallSums A 1) 2 (F i)) (S : Finset I) :
    OnRows parity (smallSums A (2*S.card)) (4*S.card) (∏ i ∈ S, (1 - (F i)^2)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,card_empty,mul_zero]
    apply (simple_rows parity (Low.const (d := 0) (n := w) (1:Trit))).extend _ le_rfl
    exact singleton_subset_iff.mpr (mem_image.mpr ⟨∅,by simp,by simp⟩)
  | @insert x S hx ih =>
    rw [prod_insert hx,card_insert_of_not_mem hx,sq,mul_add,mul_add,mul_one,mul_one,
      add_comm (2*S.card),add_comm (4*S.card)]
    have H := he x
    have H' := (H.product H (fun _ hu _ hv => Shifts.plus _ hu hv)).complement
      (mem_image.mpr ⟨∅,by simp,by simp⟩)
    exact H'.product ih (fun _ hu _ hv => Shifts.plus _ hu hv)

theorem simultaneous {I : Type} [Fintype I] (A : Fin s → Fin w → Bit) (F : I → Cube w → Trit)
    (hz : ∀ i, F i (origin w) = 0) (he : ∀ i, OnRows parity (smallSums A 1) 2 (F i))
    (V : Fin r → Freq w) (hs : (smallSums A (2*Fintype.card I)).card ≤ 2^a)
    (hw : 10*a+160*Fintype.card I + 80*r < 9*w ∨ 5*a+60*Fintype.card I + 30*r < 4*w ∨
      5*a+20*Fintype.card I + 10*r < 2*w) :
    ∃ y, y ≠ origin w ∧ (∀ i, F i y = 0) ∧ ∀ j, dot (V j) y = 0 := by
  let G := ∏ i, (1 - (F i)^2)
  let H := ∏ j, (1 - (dot (V j))^2)
  have eg : Expansion (2^a) (4*Fintype.card I) G := by
    have hh := product A F he univ
    rw [card_univ] at hh
    exact hh.expand hs
  by_contra! h
  have eq (y : Cube w) : (G * H) y ≠ 0 ↔ y = origin w := by
    refine ⟨fun hy => ?_,by rintro rfl; simp [G,H,prod_apply,hz,dot,origin]⟩
    rw [Pi.mul_apply,mul_ne_zero_iff] at hy
    have ff (i) : F i y = 0 := by
      by_contra hn
      apply hy.1
      unfold G; rw [prod_apply]
      exact prod_eq_zero (mem_univ i)
        (by simp [(show ∀ z : Trit, z ≠ 0 → z^2 = 1 by decide) _ hn])
    by_contra hn
    obtain ⟨j,hj⟩ := h y hn ff
    apply hy.2
    unfold H; rw [prod_apply]
    exact prod_eq_zero (mem_univ j)
      (by simp [(show ∀ z : Trit, z ≠ 0 → z^2 = 1 by decide) _ hj])
  have bound := single_support (eg.mul (kernel_degree V 2).expand) _ eq
  have hh := volume_sharp (L := a) (by rw [mul_one]) bound
  rcases hw with hw|hw|hw <;> nlinarith [hh.1,hh.2.1,hh.2.2]

theorem reduced {I : Type} [Fintype I] (A : Fin s → Fin w → Bit) (F : I → Cube w → Trit)
    (hz : ∀ i, F i (origin w) = 0) (he : ∀ i, OnRows parity (smallSums A 1) 2 (F i))
    (V : Fin r → Freq w) (hb : 1 ≤ b) (hs : s ≤ 2^b*Fintype.card I)
    (hw : (20*b+180)*Fintype.card I + 80*r < 9*w ∨ (10*b+70)*Fintype.card I + 30*r < 4*w ∨
      (10*b+30)*Fintype.card I + 10*r < 2*w) :
    ∃ y, y ≠ origin w ∧ (∀ i, F i y = 0) ∧ ∀ j, dot (V j) y = 0 := by
  apply simultaneous A F hz he V ((smallSums_ball _ _).trans (dyadic_ball hb hs))
  rcases hw with hw|hw|hw
  · left; linarith
  · right; left; linarith
  · right; right; linarith
end CC2.Direct.Combined
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Reduced
open GateBound GateBound.Growth GateBound.Growth.Intervals Paired
open Chain (switch)
variable {d n m k a j s L w : ℕ}

def length (a k : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => length a k d + ((20*a+180)*(2^k*(d+1))/9+1)

theorem chain (d : ℕ) (A : Fin s → Fin (length a k d) → Bit) (B : Fin s → Freq (length a k d))
    (q : Cube k → Fin s → Bit → Trit → Trit) (hz : ∀ x, ternarySum A B (q x) (origin _) = 0)
    (ha : 1 ≤ a) (hs : s ≤ 2^a*2^k) :
    ∃ f : Cube d → Cube (length a k d), Face f ∧
      ∀ x i j, j ≤ d → ternarySum A B (q x) (f (Chain.part d i j)) = 0 := by
  induction d with
  | zero =>
    exact ⟨id,⟨fun i => Fin.elim0 i,fun _ h => h⟩,fun x i j _ => by
      rw [Subsingleton.elim (id (Chain.part 0 i j)) (origin 0)]; exact hz x⟩
  | succ d ih =>
    let w := (20*a+180)*(2^k*(d+1))/9+1
    let m := length a k d
    obtain ⟨f,hf,hu⟩ := ih (fun i => A i ∘ Fin.castAdd w) (fun i => B i ∘ Fin.castAdd w)
      (by intro x; simpa [ternarySum,dot,origin] using hz x)
    let F (z : Cube k × Fin (d+1)) (y : Cube w) :=
      ternarySum A B (q z.1) (Fin.append (f (Chain.part d z.2 d)) y)
    have h0 (z) : F z (origin w) = 0 := by
      unfold F; rw [prefix_sum]; exact hu _ _ _ le_rfl
    have onrows (z : Cube k × Fin (d+1)) :
        Search.OnRows parity (Search.smallSums (fun i => A i ∘ Fin.natAdd m) 1) 2 (F z) := by
      let T (i : Fin s) (u : Bit) (v : Trit) :=
        q z.1 i (dot (A i ∘ Fin.castAdd w) (f (Chain.part d z.2 d)) + u)
          (dot (B i ∘ Fin.castAdd w) (f (Chain.part d z.2 d)) + v)
      convert Combined.one (fun i => A i ∘ Fin.natAdd m) (fun i => B i ∘ Fin.natAdd m) T using 1
      funext y
      simp [F,T,ternarySum,dot,Fin.sum_univ_add,length,m,w]
    obtain ⟨y,hy,hw,_⟩ := Combined.reduced (fun i => A i ∘ Fin.natAdd m) F h0 onrows
      (r := 0) 0 ha (by
        simp [Cube,Fintype.card_fun,← mul_assoc]
        exact hs.trans (Nat.le_mul_of_pos_right _ (by omega)))
      (Or.inl (by simp [Cube,Fintype.card_fun,w]; omega))
    refine ⟨joinMask f (toggle y),hf.join (switch hy),fun x i j hj => ?_⟩
    have eq : (fun t : Fin d => Chain.part (d+1) i j (Fin.castAdd 1 t)) = Chain.part d i (min j d) := by
      ext t; simp [Chain.part]
    unfold joinMask
    rw [eq]
    by_cases h : i ≤ d ∧ d < j
    · have he : toggle y (fun t => Chain.part (d+1) i j (Fin.natAdd d t)) = y := by
        simp [toggle,Chain.part,h]
      rw [he,min_eq_right (by omega : d ≤ j)]
      exact hw (x,⟨i,by omega⟩)
    have he : toggle y (fun t => Chain.part (d+1) i j (Fin.natAdd d t)) = origin w := by
      simp [toggle,Chain.part,h,w]
    rw [he,prefix_sum]
    exact hu _ _ _ (min_le_right _ _)

def width (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, j => width a k (j+1) + length (a+j) k (Compact.arity j-1)

theorem round {b : ℕ} (hd : 2 ≤ d) (A : Fin s → Fin (m+length a k (d-1)) → Bit)
    (B : Fin s → Freq (m+length a k (d-1))) (q : Fin s → Bit → Trit → Trit)
    (f : Cube k → Cube m)
    (hz : ∀ x, ternarySum (fun i => A i ∘ Fin.castAdd (length a k (d-1)))
      (fun i => B i ∘ Fin.castAdd (length a k (d-1))) q (f x) = 0)
    (ha : 1 ≤ a) (hs : s ≤ 2^a*2^k) (D : Fin b → Fin (length a k (d-1)) → Bit)
    (E : Fin b → Freq (length a k (d-1))) (c t : Fin b → ℕ) :
    ∃ g : Cube 1 → Cube (length a k (d-1)), Face g ∧
      (∀ x, ternarySum A B q (joinMask f g x) = 0) ∧
      3*(d-1)*(∑ i, bill (c i) (t i) (dot (D i) (g (single 0))) (dot (E i) (g (single 0)))) ≤ 2*d*∑ i, (c i+5*t i) := by
  let w := length a k (d-1)
  let T (x : Cube k) (i : Fin s) (u : Bit) (v : Trit) :=
    q i (dot (A i ∘ Fin.castAdd w) (f x) + u) (dot (B i ∘ Fin.castAdd w) (f x) + v)
  have he (x : Cube k) (y : Cube w) : ternarySum A B q (Fin.append (f x) y) =
      ternarySum (fun i => A i ∘ Fin.natAdd m) (fun i => B i ∘ Fin.natAdd m) (T x) y := by
    simp [T,w,ternarySum,dot,Fin.sum_univ_add]
  obtain ⟨G,hG,hz'⟩ := chain (d-1) _ _ T (fun x => by rw [← he,prefix_sum]; exact hz x) ha hs
  let J (i : Fin (d-1)) : Fin d := ⟨i.val,by omega⟩
  let R (x : Cube d) := G (x ∘ J)
  have ht : Tied R := hG.tied.comp (show Tied (fun x : Cube d => x ∘ J) from
    fun i => Or.inr ⟨J i,fun _ => rfl⟩)
  choose V hV using fun i => ht.linear (D i)
  choose U hU using fun i => ht.linear (E i)
  obtain ⟨p,hp,hc⟩ := select V U c t hd
  let u := min p.1 p.2
  let v := max p.1 p.2
  have huv : u < v := by
    have := (mem_filter.mp hp).2
    unfold u v
    rcases lt_or_gt_of_ne this with h|h
    · rwa [min_eq_left h.le,max_eq_right h.le]
    rwa [min_eq_right h.le,max_eq_left h.le]
  have eq : interval p ∘ J = Chain.part (d-1) u v := by
    funext i; rfl
  have hn : R (interval p) ≠ origin w := by
    intro h
    have hh := congrFun (hG.detects _ h) (⟨u.val,by omega⟩ : Fin (d-1))
    rw [eq] at hh
    simp [Chain.part,origin,show u.val < v.val from huv] at hh
  refine ⟨toggle (R (interval p)),switch hn,?_,?_⟩
  · intro x
    unfold joinMask toggle
    split
    · rw [he]; unfold R; rw [eq]; exact hz' _ _ _ (by omega)
    rw [prefix_sum]; exact hz _
  · have eq : toggle (R (interval p)) (single 0) = R (interval p) := by simp [toggle,single]
    simp_rw [eq,hV,hU]; exact hc

theorem growWeighted (z k j : ℕ) (A : Fin s → Fin (width a k j) → Bit)
    (B : Fin s → Freq (width a k j)) (q : Fin s → Bit → Trit → Trit)
    (hz : ternarySum A B q (origin _) = 0) (ha : 1 ≤ a) (hs : s ≤ 2^(a+j+k-1))
    (N S : ℕ) (start : (j+k+2)*(s*(z+j+k+4)*N) ≤ (j+k+8)*S) :
    ∃ f : Cube k → Cube (width a k j), Face f ∧ (∀ x, ternarySum A B q (f x) = 0) ∧
      3^k*(j+2)*((∑ i, charge (z+j) (A i) (B i) f)*N) ≤ 2^k*(j+8)*S := by
  induction k generalizing j with
  | zero =>
    refine ⟨id,⟨fun i => Fin.elim0 i,fun _ h => h⟩,fun x => ?_,?_⟩
    · rw [Subsingleton.elim x (origin 0)]; exact hz
    have hc : (∑ i, charge (z+j) (A i) (B i) id) ≤ s*(z+j+4) := by
      simpa using sum_le_card_nsmul (univ : Finset (Fin s))
        (fun i => charge (z+j) (A i) (B i) id) (z+j+4)
        (fun i _ => by simp only [charge]; split_ifs <;> omega)
    simp only [pow_zero,one_mul,add_zero]
    simp only [add_zero] at start
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)).trans start
  | succ k ih =>
    let d := Compact.arity j
    have hd : 2 ≤ d := by
      have : 18 ≤ (j+2)*(j+9) := by nlinarith
      unfold d Compact.arity; omega
    let w := length (a+j) k (d-1)
    let m := width a k (j+1)
    let U (i) := A i ∘ Fin.castAdd w
    let V (i) := B i ∘ Fin.castAdd w
    obtain ⟨f,hf,hq,hc⟩ := ih (j+1) (fun i => A i ∘ Fin.castAdd w) (fun i => B i ∘ Fin.castAdd w)
      (by simpa [ternarySum,dot,origin] using hz) (by rwa [show a+(j+1)+k-1 = a+j+k.succ-1 by omega]) (by simpa only [show j+1+k = j+k.succ by omega,show z+(j+1)+k = z+j+k.succ by omega] using start)
    obtain ⟨g,hg,hz',hcost⟩ := round hd A B q f hq (by omega) (by rwa [← pow_add,show a+j+k = a+j+k.succ-1 by omega] ) (fun i => A i ∘ Fin.natAdd m)
      (fun i => B i ∘ Fin.natAdd m) (fun i => risk (z+j) (U i) (V i) f) (fun i => fee (V i) f)
    refine ⟨joinMask f g,hf.join hg,hz',?_⟩
    apply Compact.telescope _ hc
    rw [← mul_assoc (3*_),← mul_assoc (2*_)]
    apply Nat.mul_le_mul_right
    simp_rw [split_cost,show z+j+1 = z+(j+1) by omega] at hcost
    exact (Nat.mul_le_mul_left _ (sum_le_sum (s := univ) (fun i _ => advance (z+j) (A i) (B i) hf hg))).trans hcost

theorem grow (k j : ℕ) (A : Fin s → Fin (width a k j) → Bit)
    (B : Fin s → Freq (width a k j)) (q : Fin s → Bit → Trit → Trit)
    (hz : ternarySum A B q (origin _) = 0) (ha : 1 ≤ a) (hs : s ≤ 2^(a+j+k-1))
    (N S : ℕ) (start : (j+k+2)*(s*(j+k+4)*N) ≤ (j+k+8)*S) :
    ∃ f : Cube k → Cube (width a k j), Face f ∧ (∀ x, ternarySum A B q (f x) = 0) ∧
      3^k*(j+2)*((∑ i, charge j (A i) (B i) f)*N) ≤ 2^k*(j+8)*S := by
  simpa only [zero_add] using growWeighted 0 k j A B q hz ha hs N S (by simpa only [zero_add] using start)
end CC2.Direct.Reduced
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Reduced
open GateBound GateBound.Growth GateBound.Growth.Intervals Paired
open Chain (switch)
variable {d n m k a j s L w : ℕ}
open Iteration10 GateBound.Repair
variable {r : ℕ}

theorem rank (A : Fin s → Fin (m+w) → Bit) (B : Fin s → Freq (m+w))
    (p : Fin s → Bit → Trit → Bit) (q : Fin s → Bit → Trit → Trit)
    (iso : Isolates (origin _) (binarySum A B p) (ternarySum A B q))
    (ha : 1 ≤ a) (hs : s ≤ 2^a*2^k)
    {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, ternarySum A B q (Fin.append (f x) (origin w)) = 0)
    (U : Fin s → Fin k → Bit) (V : Fin s → Freq k)
    (hu : ∀ i x, dot (A i ∘ Fin.castAdd w) (f x) = dot (U i) x)
    (hv : ∀ i x, dot (B i ∘ Fin.castAdd w) (f x) = dot (V i) x)
    (T : Fin r → Freq w)
    (dep : ∀ y, (∀ j, dot (T j) y = 0) → ∀ i c,
      foldTable (U i) (V i) (p i) c (dot (B i ∘ Fin.natAdd m) y) =
      foldTable (U i) (V i) (p i) c 0) :
    w ≤ (5*a+15)*(2^k+1)+5*r := by
  let F i := foldTable (U i) (V i) (p i)
  obtain ⟨v,hv'⟩ := aggregate (fun i => A i ∘ Fin.natAdd m) F
  let G (j : Option (Cube k)) (y : Cube w) : Trit :=
    match j with
    | none => if dot v y = 0 then 0 else 1
    | some x => ternarySum A B q (Fin.append (f x) y)
  have h0 (j) : G j (origin w) = 0 := by
    cases j with
    | none => simp [G,dot,origin]
    | some x => exact hz x

  let D : Fin (s+1) → Fin w → Bit := Fin.cons v (fun i => A i ∘ Fin.natAdd m)
  have he (j) : Search.OnRows parity (Search.smallSums D 1) 2 (G j) := by
    cases j with
    | none =>
      have eq : G none = ternarySum (fun _ : Fin 1 => v) (fun _ => 0)
          (fun _ b _ => if b = 0 then 0 else 1) := by
        funext y; simp [G,ternarySum]
      rw [eq]
      apply (Search.ternary_rows _ _ _).extend _ le_rfl
      intro u hu
      rcases mem_insert.mp hu with h|h
      · subst u; exact mem_image.mpr ⟨∅,by simp,by simp⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨{0},by simp,by simp [D]⟩
    | some x =>
      let H (i : Fin s) (u : Bit) (t : Trit) :=
        q i (dot (A i ∘ Fin.castAdd w) (f x) + u) (dot (B i ∘ Fin.castAdd w) (f x) + t)
      have eq : G (some x) = ternarySum (fun i => A i ∘ Fin.natAdd m) (fun i => B i ∘ Fin.natAdd m) H := by
        funext y; simp [G,H,ternarySum,dot,Fin.sum_univ_add]
      rw [eq]
      apply (Search.ternary_rows _ _ _).extend _ le_rfl
      intro u hu
      rcases mem_insert.mp hu with h|h
      · subst u; exact mem_image.mpr ⟨∅,by simp,by simp⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨{i.succ},by simp,by simp [D]⟩
  apply le_of_not_gt; intro h
  obtain ⟨y,hy,hg,ht⟩ := Combined.reduced D G h0 he T ha (by
    simp [Cube,Fintype.card_fun,mul_add]
    have : 0 < 2^a := by positivity
    omega) (Or.inr (Or.inr (by simp [Cube,Fintype.card_fun]; nlinarith only [h])))
  have hpar : dot v y = 0 := by simpa [G] using hg none
  apply fold_change iso hf hz hy (fun x => hg (some x))
  rw [fold_eq A B p f U V hu hv,fold_eq A B p f U V hu hv]
  have hsum := hv' y _ (dep y ht)
  rw [hpar,add_zero] at hsum
  simpa [F,dot,origin] using hsum

theorem finish (C : Fin s → MOD6 (m+w)) (hc : ComputesAND C)
    (ha : 1 ≤ a) (hs : s ≤ 2^a*2^k) {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0) :
    w ≤ (5*a+15)*(2^k+1)+5*(univ.filter fun i =>
      live (Search.rows₂ C i ∘ Fin.castAdd w) (Search.rows₃ C i ∘ Fin.castAdd w) f).card := by
  let A := Search.rows₂ C
  let B := Search.rows₃ C
  choose U hu using fun i => hf.tied.linear (A i ∘ Fin.castAdd w)
  choose V hv using fun i => hf.tied.linear (B i ∘ Fin.castAdd w)
  let R := univ.filter fun i => live (A i ∘ Fin.castAdd w) (B i ∘ Fin.castAdd w) f
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  apply Reduced.rank A B (Search.tables₂ C) (Search.tables₃ C) ((Search.correct_iff C).mp hc)
    ha hs hf hz U V hu hv (fun j : Fin R.card => B (e j).val ∘ Fin.natAdd m)
  intro y h i c
  by_cases hi : i ∈ R
  · obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    rw [show dot (B i ∘ Fin.natAdd m) y = 0 by simpa [hj] using h j]
  have hn : ¬ Iteration10.crosses (U i) (V i) := by
    intro hh
    obtain ⟨h1,h2⟩ := Iteration10.silent _ _ hh
    apply hi
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · rintro ⟨j,l,hne,hj,hl⟩
      rw [hv] at hj hl; simp [dot,single] at hj hl
      exact hne (h2 j l hj hl)
    intro j hj
    rw [hv] at hj; simp [dot,single] at hj
    rw [hu]; simp [dot,single,h1 j hj]
  rw [Iteration10.cancels _ _ _ hn,Iteration10.cancels _ _ _ hn]

theorem finite (C : Fin s → MOD6 n) (hc : ComputesAND C)

    (ha : 1 ≤ a) (k : ℕ) (hs : s ≤ 2^(a+k-1)) :
    n ≤ width a k 0 + ((5*a+15)*(2^k+1)+5*(2^k*((k+2)*(s*(k+4)))/(3^k*(k+8)))) := by
  by_cases h : width a k 0 < n
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h.le
    let A (i) := Search.rows₂ C i ∘ Fin.castAdd w
    let B (i) := Search.rows₃ C i ∘ Fin.castAdd w
    have hz : ternarySum A B (Search.tables₃ C) (origin _) = 0 := by
      simpa [Search.Q,ternarySum,origin,dot] using (Search.centered C).2
    obtain ⟨f,hf,hq,ht⟩ := grow k 0 A B (Search.tables₃ C) hz ha (by simpa using hs) (k+8) ((k+2)*(s*(k+4)))
      (by simp only [zero_add]; exact le_of_eq (by ring))
    have hq' (x) : Search.Q C (Fin.append (f x) (origin w)) = 0 := by
      unfold Search.Q; rw [prefix_sum]; exact hq _
    apply Nat.add_le_add_left
    apply (Reduced.finish C hc ha (hs.trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))) hf hq').trans
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 3^k*(k+8))).mpr
    have he : 4*(univ.filter fun i => live (A i) (B i) f).card ≤ ∑ i, charge 0 (A i) (B i) f := by
      rw [card_filter,mul_sum]
      apply sum_le_sum; intro i _
      unfold charge; split_ifs <;> omega
    simp only [zero_add] at ht
    change (univ.filter fun i => live (A i) (B i) f).card * _ ≤ _
    nlinarith only [ht,Nat.mul_le_mul_right (3^k*2*(k+8)) he]
  omega

theorem length_le (a k d : ℕ) :
    18*length a k d ≤ (20*a+189)*2^k*(d*(d+1)) := by
  induction d with
  | zero => simp [length]
  | succ d ih =>
    rw [length]
    have h := Nat.div_mul_le_self ((20*a+180)*(2^k*(d+1))) 9
    have hu : 0 < 2^k*(d+1) := by positivity
    nlinarith only [ih,h,hu]

def P (j : ℕ) := 2119+1168*j+257*j^2+26*j^3+j^4
def R (j : ℕ) := 6823+2768*j+449*j^2+34*j^3+j^4

theorem poly (j : ℕ) :
    P (j+1) + 36*((Compact.arity j-1)*((Compact.arity j-1)+1)) ≤ 2*P j := by
  have h : 6*(Compact.arity j-1) ≤ j^2+11*j+23 := by
    rw [show j^2+11*j+23 = (j+2)*(j+9)+5 by ring]
    unfold Compact.arity; omega
  have h' := Nat.mul_le_mul h (Nat.add_le_add_right h 6)
  unfold P
  nlinarith only [h']

theorem width_le (a k j : ℕ) :
    648*width a k j ≤ ((20*(a+j)+189)*P j+20*R j)*2^k := by
  induction k generalizing j with
  | zero => simp [width]
  | succ k ih =>
    rw [width,pow_succ]
    have h := length_le (a+j) k (Compact.arity j-1)
    have h' : R (j+1)+P (j+1) = 2*R j := by unfold P R; ring
    nlinarith only [ih (j+1),h, Nat.mul_le_mul_right ((20*(a+j)+189)*2^k) (poly j),
      congrArg (· * (20*2^k)) h']

def budget (L : ℕ) := (3*L)/5+3

theorem room (hk : 4 ≤ k) (hl : 192 ≤ L) :
    width (budget L) k 0 + (5*budget L+15)*(2^k+1) ≤ 48*(L+1)*2^k := by
  have hw := width_le (budget L) k 0
  simp only [P,R,zero_pow,add_zero,mul_zero] at hw
  have hp : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have ha : 5*budget L ≤ 3*L+15 := by unfold budget; omega

  nlinarith only [hw,hp,Nat.mul_le_mul_right (2^k) ha,Nat.mul_le_mul_right (2^k+1) ha,
    Nat.mul_le_mul_left L hp, Nat.mul_le_mul_right (2^k) hl]

theorem window (lo : 2^L ≤ n) (hi : n < 2^(L+1)) (hl : 192 ≤ L) :
    ∃ k, 4 ≤ k ∧ k+2 ≤ L ∧ 128*(L+1)*2^k ≤ n ∧ 2^(L-k) ≤ 256*(L+1) := by
  have stop : n < 128*(L+1)*2^(L-2+1) := by
    apply hi.trans_le
    rw [show L+1 = 2+(L-2+1) by omega,pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have ex : ∃ k, n < 128*(L+1)*2^(k+1) := ⟨L-2,stop⟩
  let k := Nat.find ex
  have hk : k ≤ L-2 := Nat.find_min' ex stop
  have ht : n < 128*(L+1)*2^(k+1) := Nat.find_spec ex
  have h4 : 4 ≤ k := by
    by_contra! h
    have hu : 128*(L+1)*2^4 ≤ 2^L := by
      clear hi lo stop ex k hk ht h
      induction L,hl using Nat.le_induction with
      | base => decide
      | succ i _ ih => rw [pow_succ]; omega
    exact not_le.mpr ht ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < 2) (show k+1 ≤ 4 by omega))).trans (hu.trans lo))
  refine ⟨k,h4,by omega,?_,?_⟩
  · have := le_of_not_gt (Nat.find_min ex (show k-1 < k by omega))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  rw [← pow_add,Nat.sub_add_cancel (by omega : k ≤ L)]
  rw [pow_succ] at ht
  exact lo.trans (ht.le.trans (le_of_eq (by ring)))

theorem near_power (C : Fin s → MOD6 n) (hc : ComputesAND C)
    (lo : 2^L ≤ n) (hi : n < 2^(L+1)) (hl : 192 ≤ L) :
    (3^L)^5 < 2^39*(L+1)^8*s^5 := by
  obtain ⟨k,h4,hk,hr,ht⟩ := Reduced.window lo hi hl
  let m := L-k
  have he : k+m = L := Nat.add_sub_of_le (by omega)
  by_cases hs : s ≤ 2^(budget L+k-1)
  swap
  · have hb : 3^L ≤ 2^(budget L+k-1+m-1) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
      rw [← pow_mul,← pow_mul,mul_comm L,pow_mul 3]
      exact (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) L).trans (by
        rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide); unfold budget; omega)
    have hh : 3^L < s*(128*(L+1)) := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2)
      have hd : 2*3^L ≤ 2^(budget L+k-1)*2^m := by
        rw [← pow_add,show budget L+k-1+m = (budget L+k-1+m-1)+1 by omega,pow_succ']
        exact Nat.mul_le_mul_left _ hb
      exact hd.trans_lt ((Nat.mul_lt_mul_of_lt_of_le (lt_of_not_ge hs) ht (by positivity)).trans_eq (by ring))
    exact (Nat.pow_lt_pow_left hh (by decide : 5 ≠ 0)).trans_le (by
      rw [mul_pow,mul_pow, mul_comm (s^5)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 128^5 ≤ 2^39)
        (Nat.pow_le_pow_right (by omega) (by decide))))
  have hw := Reduced.room h4 hl
  have h := Reduced.finite C hc (by unfold budget; omega : 1 ≤ budget L) k hs
  have hu : n ≤ 8*(2^k*((k+2)*(s*(k+4)))/(3^k*(k+8))) := by
    rw [mul_assoc 128] at hr
    rw [mul_assoc 48] at hw
    omega
  have hn : 0 < n := lt_of_lt_of_le (by positivity) lo
  have bound : n*3^k < 8*(s*(L+1))*2^k := by
    apply Nat.lt_of_mul_lt_mul_right (a := k+8)
    calc
      _ ≤ 8*(2^k*((k+2)*(s*(k+4)))) := by
        rw [mul_assoc]
        exact (Nat.mul_le_mul_right _ hu).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      _ = 8*(s*(k+2))*2^k*(k+4) := by ring
      _ < _ := by
        have sp : 0 < s := by by_contra! h0; simp [show s = 0 by omega] at hu; omega
        exact Nat.mul_lt_mul_of_le_of_lt (by gcongr 8*(_*?_)*_; omega) (by omega) (by positivity)
  have h : 2^m*3^k < 8*(s*(L+1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^k)
    rw [mul_right_comm,← pow_add,mul_comm,show m+k = L by omega,mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lo) bound
  have hh : 0 < 256*(L+1) := by positivity
  calc
    _ = (3^k)^5*(3^m)^5 := by rw [← mul_pow,← pow_add,he]
    _ ≤ _ := Nat.mul_le_mul_left _ (remainder m)
    _ = (2^m*3^k)^5*(2^m)^3 := by ring
    _ < _ := Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0))
      (Nat.pow_le_pow_left ht 3) (Nat.pow_pos hh)
    _ = (8^5*256^3)*((L+1)^8*s^5) := by ring
    _ ≤ _ := by rw [mul_assoc (2^39)]; exact Nat.mul_le_mul_right _ (by decide : 8^5*256^3 ≤ 2^39)

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
theorem all_lengths (C : Fin s → MOD6 n) (hn : 0 < n) (hc : ComputesAND C) :
    n^19 < (2^24*s)^12 := by
  let L := Nat.log 2 n
  have hi : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have aux : ∃ a b : ℕ, a+b ≤ 1440 ∧
      (2^(L+1))^95*(L+1)^96 ≤ 2^a*(3^L)^60 ∧
      (3^L)^60 < 2^b*(L+1)^96*s^60 := by
    by_cases hl : 192 ≤ L
    · refine ⟨962,468,by decide,Paired.absorb L,?_⟩
      have lo : 2^L ≤ n := Nat.pow_log_le_self _ hn.ne'
      have hu := Nat.pow_lt_pow_left (Reduced.near_power C hc lo hi hl) (by decide : 12 ≠ 0)
      rw [← pow_mul (3^L),mul_pow,mul_pow,← pow_mul 2,← pow_mul (L+1),← pow_mul s] at hu
      exact hu
    refine ⟨852,588,by decide,?_,?_⟩
    · have h : (2^L)^95 ≤ (3^L)^60 := by
        rw [← pow_mul,← pow_mul,mul_comm L 95,mul_comm L 60,pow_mul,pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      rw [pow_succ 2 L,mul_pow,mul_comm ((2^L)^95),mul_right_comm]
      exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : L+1 ≤ 192) 96)).trans (by decide +kernel)) h
    have hu := Nat.pow_lt_pow_left (Paired.near_power C hn hc) (by decide : 12 ≠ 0)
    rw [← pow_mul (3^L),mul_pow,mul_pow,← pow_mul 2,← pow_mul (Nat.log 2 n+1),← pow_mul s] at hu
    exact hu
  obtain ⟨a,b,hab,h,hh⟩ := aux
  apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_right (a := (L+1)^96)
  calc
    _ ≤ (2^(L+1))^95 * (L+1)^96 := by
      rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi.le _)
    _ ≤ _ := h
    _ < _ := Nat.mul_lt_mul_of_pos_left hh (Nat.pow_pos (by decide : 0 < 2))
    _ = 2^(a+b) * (s^60*(L+1)^96) := by
      rw [pow_add]; exact (show ∀ a b c d : ℕ, a*(b*c*d) = a*b*(d*c) by intros; ring) _ _ _ _
    _ ≤ 2^1440 * (s^60*(L+1)^96) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hab)
    _ = _ := by rw [← pow_mul (2^24*s),mul_pow,← pow_mul,mul_assoc]

def estimate (a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,j => estimate a k (j+1) +
      (20*(a+j)+189)*2^k*((Compact.arity j-1)*((Compact.arity j-1)+1))

theorem estimate_le (a k j : ℕ) : 18*width a k j ≤ estimate a k j := by
  induction k generalizing j with
  | zero => simp [width]
  | succ k ih =>
    rw [width,estimate,mul_add]
    exact Nat.add_le_add (ih _) (length_le _ _ _)

def overhead (a k : ℕ) := estimate a k 0 + 18*((5*a+15)*(2^k+1))
end CC2.Direct.Reduced
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Halves
open GateBound GateBound.Growth GateBound.Growth.Intervals GateBound.Repair Iteration10 Paired VolumeSharp
variable {n s k a j w m d : ℕ}

theorem silent (U : Fin k → Bit) (V : Freq k) (p : Bit → Trit → Bit)
    (j : Fin k) (hj : V j = 0) (c : Bit) (z : Trit) :
    foldTable U V p c z = foldTable U V p 0 z := by
  by_cases hc : crosses U V
  swap
  · rw [cancels U V p hc,cancels U V p hc]
  have hu := (Iteration10.silent _ _ hc).1 j hj
  let b : Cube k := fun i => decide (i = j ∧ c = 1)
  have he : dot U b = c := by
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) c with h|h <;> simp [b,dot,h,hu]
  have hz : dot V b = 0 := by
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) c with h|h <;> simp [b,dot,h,hj]
  have ht : Shifts.twist b V = V := by
    funext i
    by_cases h : i = j <;> simp [Shifts.twist,b,h,hj]
  have hh : Function.Involutive (Shifts.shift b) := by
    intro x; funext i; simp [Shifts.shift]
  let e := hh.toPerm
  unfold foldTable
  apply Fintype.sum_equiv e
  intro x
  change _ = p (dot U (Shifts.shift b x) + 0) (dot V (Shifts.shift b x) + z)
  rw [Shifts.bit,Shifts.trit,hz,ht,he,zero_add,add_zero,add_comm c]

def sign (x : Bit) : Trit := parity.χ x

theorem signs (F : Fin s → Cube w → Bit) (c : Fin s → ℕ)
    (h : ∀ i, Expansion (2^(c i)) 2 (sign ∘ F i)) (S : Finset (Fin s)) :
    Expansion (2^(∑ i ∈ S, c i)) (2*S.card) (fun y => sign (∑ i ∈ S, F i y)) := by
  induction S using Finset.induction_on with
  | empty => simpa [sign,parity.zero] using (Low.const (n := w) (d := 0) (1:Trit)).expand
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_not_mem hi,pow_add,mul_add,mul_one,add_comm (2*S.card)]
    convert (h i).mul ih using 1
    funext y
    simp [sum_insert hi,sign,parity.add]

theorem balance (S : Finset (Fin s)) (c : Fin s → ℕ) (hc : ∀ i, c i ≤ 1) :
    ∃ L ⊆ S, 2*L.card ≤ S.card+2 ∧ 2*(S \ L).card ≤ S.card+2 ∧
      2*(∑ i ∈ L, c i) ≤ (∑ i, c i)+1 ∧ 2*(∑ i ∈ S \ L, c i) ≤ (∑ i, c i)+1 := by
  let A := S.filter fun i => c i = 1
  let B := S \ A
  have ha : A ⊆ S := filter_subset _ _
  have hb : B ⊆ S := sdiff_subset
  have hab : Disjoint A B := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have ca : B.card = S.card - A.card := card_sdiff ha
  have cA (T : Finset (Fin s)) (h : T ⊆ A) : ∑ i ∈ T, c i = T.card := by
    rw [sum_congr rfl (show ∀ i ∈ T, c i = 1 from fun i hi => (mem_filter.mp (h hi)).2)]
    simp
  have cB (T : Finset (Fin s)) (h : T ⊆ B) : ∑ i ∈ T, c i = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp (h hi)
    have hne : c i ≠ 1 := fun hh => hn (mem_filter.mpr ⟨hs,hh⟩)
    have := hc i
    omega
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq (show A.card/2 ≤ A.card by omega)
  obtain ⟨V,hv,hV⟩ := exists_subset_card_eq (show B.card/2 ≤ B.card by omega)
  have hlo := card_le_card ha
  have hL : U ∪ V ⊆ S := union_subset (hu.trans ha) (hv.trans hb)
  have cd := card_union_of_disjoint (hab.mono hu hv)
  have cs := card_sdiff hL
  have h1 : ∑ i ∈ U ∪ V, c i = U.card := by
    rw [sum_union (hab.mono hu hv),cA _ hu,cB _ hv,add_zero]
  have h2 := sum_sdiff hL (f := c)
  have h3 := sum_sdiff ha (f := c)
  rw [cA _ (Subset.refl _),cB _ (Subset.refl B)] at h3
  have h4 := sum_le_sum_of_subset (f := c) (subset_univ S)
  exact ⟨U ∪ V,hL,by omega,by omega,by omega,by omega⟩

theorem half (F : Fin s → Cube w → Bit) (c : Fin s → ℕ)
    (h : ∀ i, Expansion (2^(c i)) 2 (sign ∘ F i)) (S : Finset (Fin s))
    (hc : ∀ i, c i ≤ 1) (hf : ∀ i ∉ S, ∀ y, F i y = 0) :
    ∃ G : Cube w → Trit, Expansion (2^(((∑ i, c i)+1)/2+1)) (S.card+2) G ∧
      ∀ y, G y ≠ 0 ↔ (∑ i, F i y) = ∑ i, F i (origin w) := by
  obtain ⟨L,hL,h₁,h₂,h₃,h₄⟩ := balance S c hc
  let R := S \ L
  let H (T : Finset (Fin s)) (y : Cube w) := sign (∑ i ∈ T, F i y)
  let B (T : Finset (Fin s)) := fun y => H T (origin w) * H T y
  have exp (T : Finset (Fin s)) (ht : 2*T.card ≤ S.card+2)
      (hu : 2*(∑ i ∈ T, c i) ≤ (∑ i, c i)+1) :
      Expansion (2^(((∑ i, c i)+1)/2)) (S.card+2) (B T) := by
    have hu' := (Low.const (n := w) (d := 0) (H T (origin w))).expand.mul (signs F c h T)
    rw [one_mul,zero_add] at hu'
    obtain ⟨I,fi,z,g,hi,hg,eq⟩ := hu'
    exact ⟨I,fi,z,g,hi.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact hu))),fun i => (hg i).mono ht,eq⟩
  refine ⟨B L+B R,?_,fun y => ?_⟩
  · rw [pow_succ,mul_two]
    exact (exp L h₁ h₃).add (exp R h₂ h₄)
  have split (u) : ∑ i, F i u = (∑ i ∈ L, F i u) + ∑ i ∈ R, F i u := by
    rw [← sum_subset (subset_univ S) (fun i _ h => hf i h _),add_comm,sum_sdiff hL]
  rw [split,split (origin w)]
  exact (show ∀ a b c d : Bit, sign c * sign a + sign d * sign b ≠ 0 ↔ a+b = c+d by decide) _ _ _ _

theorem foldedCover (z : ℕ) (C : Fin s → MOD6 (m+w)) (hc : ComputesAND C)
    (ha : 1 ≤ a) (hs : s ≤ 2^a*2^k) {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0) :
    ∃ r b : ℕ, 4*r+z*b ≤ ∑ i, charge z (Search.rows₂ C i ∘ Fin.castAdd w)
      (Search.rows₃ C i ∘ Fin.castAdd w) f ∧
      Fintype.card Tritˣ ^ w ≤ 2^(a*(2*2^k)+2*2^k+((b+1)/2+1)) *
        volume Trit w (4*2^k+(r+2)) := by
  let A := Search.rows₂ C
  let B := Search.rows₃ C
  let p := Search.tables₂ C
  let D i := A i ∘ Fin.natAdd m
  let E i := B i ∘ Fin.natAdd m
  choose U hu using fun i => hf.tied.linear (A i ∘ Fin.castAdd w)
  choose V hv using fun i => hf.tied.linear (B i ∘ Fin.castAdd w)
  let F (i : Fin s) (y : Cube w) := foldTable (U i) (V i) (p i) (dot (D i) y) (dot (E i) y)
  let c (i : Fin s) := if clean (B i ∘ Fin.castAdd w) f then 1 else 0
  let R := univ.filter fun i => live (A i ∘ Fin.castAdd w) (B i ∘ Fin.castAdd w) f
  have off (i) (hi : i ∉ R) (y) : F i y = 0 := by
    apply cancels
    intro hh
    obtain ⟨h1,h2⟩ := Iteration10.silent _ _ hh
    apply hi
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · rintro ⟨j,l,hne,hj,hl⟩
      rw [hv] at hj hl; simp [dot,single] at hj hl
      exact hne (h2 j l hj hl)
    intro j hj
    rw [hv] at hj; simp [dot,single] at hj
    rw [hu]; simp [dot,single,h1 j hj]
  have cost (i) : Expansion (2^c i) 2 (sign ∘ F i) := by
    unfold c
    split
    · simpa [F,Function.comp_def] using ternary_expansion (fun _ : Fin 1 => D i)
        (fun _ => E i) (fun _ b t => sign (foldTable (U i) (V i) (p i) b t))
    rename_i hh
    unfold clean at hh
    push_neg at hh
    obtain ⟨j,hj⟩ := hh
    rw [hv] at hj; simp [dot,single] at hj
    convert (table_low (e := 2) (E i) (fun z => sign (foldTable (U i) (V i) (p i) 0 z))
      (by decide) (by decide)).expand using 1
    funext y
    exact congrArg sign (Halves.silent (U i) (V i) (p i) j hj (dot (D i) y) (dot (E i) y))
  obtain ⟨G,hG,eG⟩ := half F c cost R (fun i => by unfold c; split <;> omega) off
  let Q (x : Cube k) (y : Cube w) := Search.Q C (Fin.append (f x) y)
  have he (x) : Search.OnRows parity (Search.smallSums D 1) 2 (Q x) := by
    let H (i : Fin s) (u : Bit) (t : Trit) :=
      Search.tables₃ C i (dot (A i ∘ Fin.castAdd w) (f x) + u) (dot (B i ∘ Fin.castAdd w) (f x) + t)
    convert Combined.one D E H using 1
    funext y
    simp [Q,H,D,E,A,B,Search.Q,ternarySum,dot,Fin.sum_univ_add]
  let M := ∏ x, (1 - Q x ^ 2)
  have hM : Expansion (2^(a*(2*2^k)+2*2^k)) (4*2^k) M := by
    have hh := Combined.product D Q he univ
    rw [card_univ,show Fintype.card (Cube k) = 2^k by simp [Cube,Fintype.card_fun]] at hh
    exact hh.expand ((Search.smallSums_ball _ _).trans (Search.dyadic_ball ha hs))
  have iso (y) : (M*G) y ≠ 0 ↔ y = origin w := by
    rw [Pi.mul_apply,mul_ne_zero_iff,eG]
    refine ⟨fun h => ?_,by rintro rfl; simp [M,prod_apply,Q,hz]⟩
    apply Classical.byContradiction; intro hn
    have hq (x) : Q x y = 0 := by
      apply Classical.byContradiction; intro hx
      apply h.1
      unfold M; rw [prod_apply]
      exact prod_eq_zero (mem_univ x)
        (by simp [(show ∀ z : Trit, z ≠ 0 → z^2 = 1 by decide) _ hx])
    apply fold_change ((Search.correct_iff C).mp hc) hf hz hn hq
    unfold Search.P
    rw [fold_eq A B p f U V hu hv,fold_eq A B p f U V hu hv]
    exact h.2
  refine ⟨R.card,∑ i, c i,?_,?_⟩
  · unfold R
    rw [card_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro i _
    unfold c charge; split_ifs <;> omega
  · rw [pow_add]
    exact single_support (hM.mul hG) _ iso

theorem finish (C : Fin s → MOD6 (m+w)) (hc : ComputesAND C)
    (ha : 1 ≤ a) (hs : s ≤ 2^a*2^k) {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0) :
    8*w ≤ 8*((5*a+15)*2^k)+70+5*(∑ i, charge 2 (Search.rows₂ C i ∘ Fin.castAdd w)
      (Search.rows₃ C i ∘ Fin.castAdd w) f) := by
  obtain ⟨r,b,hh,hcvr⟩ := foldedCover 2 C hc ha hs hf hz
  have h := (volume_sharp le_rfl hcvr).2.2
  nlinarith only [h,hh,Nat.div_mul_le_self (b+1) 2]
end CC2.Direct.Halves
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Halves
open GateBound GateBound.Growth GateBound.Growth.Intervals GateBound.Repair Iteration10 Paired VolumeSharp
variable {n s k a j w m d : ℕ}
open Reduced

theorem finite (C : Fin s → MOD6 n) (hc : ComputesAND C)
    (ha : 1 ≤ a) (k : ℕ) (hs : s ≤ 2^(a+k-1)) :
    2*n*(3^k*(k+8)) ≤ 2*(Reduced.width a k 0 + (5*a+15)*2^k + 9)*(3^k*(k+8)) +
      5*2^k*((k+2)*(s*(k+6))) := by
  by_cases h : Reduced.width a k 0 < n
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h.le
    let A (i) := Search.rows₂ C i ∘ Fin.castAdd w
    let B (i) := Search.rows₃ C i ∘ Fin.castAdd w
    have hz : ternarySum A B (Search.tables₃ C) (origin _) = 0 := by
      simpa [Search.Q,ternarySum,origin,dot] using (Search.centered C).2
    obtain ⟨f,hf,hq,ht⟩ := growWeighted 2 k 0 A B (Search.tables₃ C) hz ha (by simpa using hs)
      (k+8) ((k+2)*(s*(k+6))) (by ring_nf; omega)
    have hq' (x) : Search.Q C (Fin.append (f x) (origin w)) = 0 := by
      unfold Search.Q; rw [prefix_sum]; exact hq _
    have hb := Halves.finish C hc ha (hs.trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))) hf hq'
    simp only [zero_add,add_zero,mul_one] at ht
    change 8*w ≤ 8*((5*a+15)*2^k)+70+5*(∑ i, charge 2 (A i) (B i) f) at hb
    nlinarith only [ht,Nat.mul_le_mul_right (3^k*(k+8)) hb,Nat.zero_le (3^k*(k+8))]
  exact le_add_right (by gcongr; omega)

theorem basic (C : Fin s → MOD6 n) (hc : ComputesAND C)
    (ha : 1 ≤ a) (k : ℕ) (hs : s ≤ 2^(a+k-1)) :
    2*n*3^k ≤ 2*(Reduced.width a k 0 + (5*a+15)*2^k + 9)*3^k + 5*2^k*((k+2)*s) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k+8 by omega)
  nlinarith only [Halves.finite C hc ha k hs, Nat.zero_le (2^k*((k+2)*s))]
end CC2.Direct.Halves
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Scale
open GateBound GateBound.Growth GateBound.Growth.Intervals Reduced
variable {n k s p q b c : ℕ}

def allowance (k : ℕ) := 3*k/5+8

theorem cost (k : ℕ) :
    Reduced.width (allowance k) k 0 + (5*allowance k+15)*(2^k+1) ≤ 48*(k+31)*2^k := by
  have hw := width_le (allowance k) k 0
  simp only [P,R,zero_pow,add_zero,mul_zero] at hw
  have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have ha : 5*allowance k ≤ 3*k+40 := by unfold allowance; omega
  nlinarith only [hw,hp,Nat.mul_le_mul_right (2^k) ha,Nat.mul_le_mul_right (2^k+1) ha,
    Nat.mul_le_mul_left k hp, Nat.zero_le (k*2^k)]

theorem scale (C : Fin s → MOD6 n) (hc : ComputesAND C) (hn : 3968 ≤ n) :
    ∃ k, 2^(k+11) ≤ n ∧ n < 256*(k+32)*2^k ∧ n*3^k < 4*(s*(k+32))*2^k := by
  have ex : ∃ k, n < 256*(k+32)*2^k :=
    ⟨n,(Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_left _ (by positivity))⟩
  let k := Nat.find ex
  have ht : n < 256*(k+32)*2^k := Nat.find_spec ex
  have hr : 128*(k+31)*2^k ≤ n := by
    cases he : k with
    | zero => exact hn
    | succ i =>
      have h := le_of_not_gt (Nat.find_min ex (show i < Nat.find ex by change i < k; omega))
      rw [pow_succ]
      exact le_trans (le_of_eq (by ring)) h
  refine ⟨k,?_,ht,?_⟩
  · rw [pow_add,mul_comm]; exact (Nat.mul_le_mul_right _ (by omega : 2^11 ≤ 128*(k+31))).trans hr
  by_cases hs : s ≤ 2^(allowance k+k-1)
  swap
  · have hb : 64*3^k ≤ 2^(allowance k+k-1) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm k,pow_mul 3]
      refine (Nat.mul_le_mul_left (64^5) (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) k)).trans ?_
      rw [show (64:ℕ)^5 = 2^30 by decide,← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide); unfold allowance; omega
    calc
      _ ≤ (256*(k+32)*2^k)*3^k := Nat.mul_le_mul_right _ ht.le
      _ = 4*((64*3^k)*(k+32))*2^k := by ring
      _ < _ := by gcongr; exact hb.trans_lt (lt_of_not_ge hs)
  have hw := cost k
  have h := Halves.basic C hc (by unfold allowance; omega : 1 ≤ allowance k) k hs
  have room : 8*(Reduced.width (allowance k) k 0 + (5*allowance k+15)*2^k + 9) ≤ 3*n := by
    rw [mul_assoc 128] at hr
    rw [mul_assoc 48] at hw
    rw [mul_add,mul_one] at hw
    omega
  have sp : 0 < s := by
    by_contra! h0
    simp [show s = 0 by omega] at h
    omega
  nlinarith only [h,Nat.mul_le_mul_right (3^k) room,
    show 0 < 2^k*s by positivity]

theorem envelope {A B D E : ℕ} (hA : 0 < A) (hB : 0 < B)
    (up : 0 < b → B*(b+31)^p ≤ A*(b+32)^p) (down : A*(b+33)^p ≤ B*(b+32)^p)
    (peak : D*(b+32)^p*A^b ≤ E*B^b) (k : ℕ) :
    D*(k+32)^p*A^k ≤ E*B^k := by
  rcases le_total b k with h|h
  · induction k,h using Nat.le_induction with
    | base => exact peak
    | succ i hi ih =>
      have step : A*(i+33)^p ≤ B*(i+32)^p := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < (b+32)^p by positivity)
        rw [mul_assoc,← mul_pow]
        calc
          _ ≤ A*((b+33)*(i+32))^p := by gcongr _ * ?_ ^ _; nlinarith
          _ = A*(b+33)^p*(i+32)^p := by rw [mul_pow,mul_assoc]
          _ ≤ _ := (Nat.mul_le_mul_right _ down).trans_eq (by ac_rfl)
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+32)^p by positivity)
      rw [pow_succ A,pow_succ B,show i+1+32 = i+33 by omega]
      calc
        _ = D*(i+32)^p*A^i*(A*(i+33)^p) := by ac_rfl
        _ ≤ _ := (Nat.mul_le_mul ih step).trans_eq (by ac_rfl)
  · induction h using Nat.decreasingInduction with
    | self => exact peak
    | of_succ i hi ih =>
      have step : B*(i+32)^p ≤ A*(i+33)^p := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < (b+32)^p by positivity)
        rw [mul_assoc,← mul_pow]
        calc
          _ ≤ B*((b+31)*(i+33))^p := by gcongr _ * ?_ ^ _; nlinarith
          _ = B*(b+31)^p*(i+33)^p := by rw [mul_pow,mul_assoc]
          _ ≤ _ := (Nat.mul_le_mul_right _ (up (by omega))).trans_eq (by ac_rfl)
      rw [pow_succ A,pow_succ B,show i+1+32 = i+33 by omega] at ih
      apply Nat.le_of_mul_le_mul_right _ (show 0 < B*(A*(i+33)^p) by positivity)
      calc
        _ = D*(i+33)^p*(A^i*A)*(B*(i+32)^p) := by ac_rfl
        _ ≤ _ := (Nat.mul_le_mul ih step).trans_eq (by ac_rfl)

theorem power (C : Fin s → MOD6 n) (hn : 0 < n) (hc : ComputesAND C)
    (hq : 0 < q) (hp : q ≤ p) (small : 3968^p ≤ (2^c)^q)
    (up : 0 < b → 3^q*(b+31)^p ≤ 2^p*(b+32)^p)
    (down : 2^p*(b+33)^p ≤ 3^q*(b+32)^p)
    (peak : 256^(p-q)*4^q*(b+32)^p*(2^p)^b ≤ (2^c)^q*(3^q)^b) :
    n^p < (2^c*s)^q := by
  by_cases h : 3968 ≤ n
  swap
  · have hs : 0 < s := by
      by_contra! hz
      have hh := Reduced.all_lengths C hn hc
      simp [show s = 0 by omega, Nat.zero_le] at hh
    exact (Nat.pow_lt_pow_left (lt_of_not_ge h) (by omega : p ≠ 0)).trans_le
      (small.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hs) _))
  obtain ⟨k,_,ht,hb⟩ := scale C hc h
  have he := envelope (by positivity) (by positivity) up down peak k
  apply Nat.lt_of_mul_lt_mul_right (a := (3^k)^q)
  calc
    _ = n^(p-q)*(n*3^k)^q := by rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hp]
    _ < (256*(k+32)*2^k)^(p-q)*(4*(s*(k+32))*2^k)^q :=
      Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left ht.le _)
        (Nat.pow_lt_pow_left hb hq.ne') (by positivity)
    _ = (256^(p-q)*4^q*(k+32)^p*(2^p)^k)*s^q := by
      simp only [mul_pow]
      rw [← pow_mul 2 p k,mul_comm p k,pow_mul 2 k]
      conv_rhs =>
        rw [← Nat.sub_add_cancel hp,pow_add (k+32),pow_add (2^k),Nat.sub_add_cancel hp]
      ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right (s^q) he).trans_eq (by
      rw [mul_pow,← pow_mul 3 q k,mul_comm q k,pow_mul 3 k]; ring)

set_option exponentiation.threshold 50000 in
set_option maxRecDepth 8192 in
theorem fraction (C : Fin s → MOD6 n) (hn : 0 < n) (hc : ComputesAND C) :
    n^19 < (2^21*s)^12 := by
  exact power (b := 1370) C hn hc (by decide) (by decide) (by decide +kernel)
    (by intro; decide +kernel) (by decide +kernel) (by decide +kernel)

set_option exponentiation.threshold 50000 in
set_option maxRecDepth 8192 in
theorem closer (C : Fin s → MOD6 n) (hn : 0 < n) (hc : ComputesAND C) :
    n^84 < (2^29*s)^53 := by
  exact power (b := 40195) C hn hc (by decide) (by decide) (by decide +kernel)
    (by intro; decide +kernel) (by decide +kernel) (by decide +kernel)

set_option exponentiation.threshold 50000 in
set_option maxRecDepth 8192 in
theorem middle (C : Fin s → MOD6 n) (hn : 0 < n) (hc : ComputesAND C) :
    n^141 < (2^23*s)^89 := by
  exact power (b := 3267) C hn hc (by decide) (by decide) (by decide +kernel)
    (by intro; decide +kernel) (by decide +kernel) (by decide +kernel)
end CC2.Direct.Scale
end

open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
open Finset Submodule Module
open scoped Classical
noncomputable section
open scoped symmDiff
namespace CC2.Direct.Secant
open Reduced
variable {n s k a x l h A B D : ℕ}

def good (A B D x : ℕ) :=
  B ≤ A*x ∧ D^2*x^3 < (2048*(A*x-B))^2

instance (A B D x : ℕ) : Decidable (good A B D x) := by unfold good; infer_instance

theorem endpt (hn : 0 < n) (hx : n ≤ 3*x)
    (hg : good A B D x) (hb : A*n ≤ B + D*s)
    (ht : 2*n*(A*x-B) ≤ (3*x-n)*(A*n-B)) :
    n^3 < (2048*s)^2 := by
  apply lt_of_not_ge; intro h
  have he : n*(3*x-n)^2 ≤ 4*x^3 := by
    have hv : 0 ≤ ((x:ℤ)-n)^2*(4*x-n) := mul_nonneg (sq_nonneg _) (by omega)
    have huv : 0 ≤ (4:ℤ)*x^3 - n*(3*x-n)^2 := by linarith only [hv]
    have hz : (3*(x:ℤ)-n) = ((3*x-n:ℕ):ℤ) := by omega
    rw [hz] at huv
    exact_mod_cast sub_nonneg.mp huv
  have h1 : (2*n)^2 * (2048*(A*x-B))^2 ≤ (3*x-n)^2 * D^2 * (2048*s)^2 := by
    rw [← mul_pow,← mul_pow,← mul_pow]
    apply Nat.pow_le_pow_left
    have hh : A*n-B ≤ D*s := by omega
    nlinarith only [ht,Nat.mul_le_mul_left (3*x-n) hh]
  have h2 := Nat.mul_le_mul_left ((3*x-n)^2*D^2) h
  have h3 := Nat.mul_le_mul_left (n^2*D^2) he
  nlinarith only [h1,h2,h3,Nat.mul_lt_mul_of_pos_left hg.2 (show 0 < (2*n)^2 by positivity)]

theorem between (hn : 0 < n) (lo : l ≤ n) (hi : n ≤ h) (hh : h ≤ 3*l)
    (gl : good A B D l) (gh : good A B D h) (hb : A*n ≤ B + D*s) :
    n^3 < (2048*s)^2 := by
  have hx := gl.1.trans (Nat.mul_le_mul_left A lo)
  by_cases hc : A*n ≤ 3*B
  · apply endpt hn (hi.trans hh) gl hb
    have ha := Nat.sub_add_cancel gl.1
    have hb' := Nat.sub_add_cancel hx
    have hf := Nat.sub_add_cancel (hi.trans hh)
    nlinarith only [
      congrArg (· * (2*n)) ha,
      congrArg (· * (A*n-B)) hf,
      congrArg (· * (3*l)) hb',congrArg (· * n) hb',
      Nat.mul_le_mul_left (n-l) hc,congrArg (· * (A*n)) (Nat.sub_add_cancel lo),
      congrArg (· * (3*B)) (Nat.sub_add_cancel lo)]
  apply endpt hn (by omega : n ≤ 3*h) gh hb
  have hb' := Nat.sub_add_cancel hx
  nlinarith only [congrArg (· * (2*n)) (Nat.sub_add_cancel gh.1),
    congrArg (· * (A*n-B)) (Nat.sub_add_cancel (by omega : n ≤ 3*h)),
    congrArg (· * (3*h)) hb',congrArg (· * n) hb',
    Nat.mul_le_mul_left (h-n) (le_of_not_ge hc),congrArg (· * (A*n)) (Nat.sub_add_cancel hi),
    congrArg (· * (3*B)) (Nat.sub_add_cancel hi)]

def lo (k : ℕ) := 112*(k+22)*2^k
def level (k : ℕ) := k/2+11+k/32
def factor (k : ℕ) := 3^k*(k+8)
def fee (k : ℕ) := 45*2^k*(k+2)*(k+6)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check : ∀ i : Fin 110, let k := i.val
    let a := level k
    let B := overhead a k * factor k
    lo (k+1) ≤ 3*lo k ∧ lo (k+1)^3 ≤ (2048*2^(a+k-1))^2 ∧
    good (18*factor k) B (fee k) (lo k) ∧ good (18*factor k) B (fee k) (lo (k+1)) := by
  decide +kernel

theorem power (C : Fin s → MOD6 n) (hn : 0 < n) (hc : ComputesAND C) :
    n^3 < (2048*s)^2 := by
  by_cases huge : 2^120 ≤ n
  · have hh := Scale.fraction C hn hc
    apply (Nat.pow_lt_pow_iff_left (by decide : 6 ≠ 0)).mp
    apply Nat.lt_of_mul_lt_mul_left (a := 2^120)
    calc
      _ ≤ n*(n^3)^6 := Nat.mul_le_mul_right _ huge
      _ = n^19 := by ring
      _ < _ := hh
      _ = _ := by ring
  by_cases tiny : n < lo 0
  · have sp : 0 < s := by
      by_contra! h0
      have hh := Scale.fraction C hn hc
      simp [show s = 0 by omega] at hh
    change n < 2464 at tiny
    by_cases h : n ≤ 160
    · exact (Nat.pow_le_pow_left h 3).trans_lt ((by decide : 160^3 < (2048*1)^2).trans_le (by gcongr; exact sp))
    have hb : n ≤ 40*s := by
      apply le_of_not_gt; intro hs
      have h' := Halves.basic C hc (by decide : 1 ≤ 7) 0 (by change s ≤ 64; omega)
      simp [Reduced.width] at h'
      omega
    calc
      _ = n*n^2 := by ring
      _ ≤ 2464*(40*s)^2 := Nat.mul_le_mul tiny.le (Nat.pow_le_pow_left hb 2)
      _ < _ := by nlinarith only [show 0 < s^2 by positivity]
  have stop : n < lo (109+1) := (lt_of_not_ge huge).trans_le (by decide)
  have ex : ∃ k, n < lo (k+1) := ⟨109,stop⟩
  let k := Nat.find ex
  have hk : k ≤ 109 := Nat.find_min' ex stop
  have hi : n < lo (k+1) := Nat.find_spec ex
  have hl : lo k ≤ n := by
    cases he : k with
    | zero => exact le_of_not_gt tiny
    | succ i => exact le_of_not_gt (Nat.find_min ex (show i < k by omega))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := check ⟨k,by omega⟩
  apply lt_of_not_ge; intro h
  have hs : s ≤ 2^(level k+k-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2048)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (h.trans ((Nat.pow_le_pow_left hi.le _).trans h₂))
  apply not_le.mpr (between hn hl hi.le h₁ h₃ h₄ ?_) h
  have ha : 1 ≤ level k := by unfold level; omega
  have hh := Halves.finite C hc ha k hs
  have ho := Reduced.estimate_le (level k) k 0
  change 18*factor k*n ≤ Reduced.overhead (level k) k * factor k + fee k*s
  unfold Reduced.overhead factor fee
  nlinarith only [hh,Nat.mul_le_mul_right (3^k*(k+8)) ho,Nat.zero_le (level k*3^k*(k+8)),
    Nat.zero_le (3^k*(k+8))]
end CC2.Direct.Secant
end
