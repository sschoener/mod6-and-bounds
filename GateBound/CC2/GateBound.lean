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
import CC2.Cover
import CC2.Degree
import CC2.Isolation
import CC2.Model
import CC2.Rank
import CC2.Switch
import CC2.Tail
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.GateBound
variable {n m t w s a r k l : ℕ}

abbrev Freq (n : ℕ) := Fin n → Trit
def single (i : Fin n) : Cube n := fun j => decide (j = i)

def joinMask (f : Cube k → Cube n) (g : Cube l → Cube m) (x : Cube (k+l)) :=
  Fin.append (f (fun i => x (Fin.castAdd l i))) (g (fun i => x (Fin.natAdd k i)))

structure Face (f : Cube k → Cube n) : Prop where
  tied : Tied f
  detects : ∀ x, f x = origin n → x = origin k

theorem Face.comp {f : Cube k → Cube n} {g : Cube l → Cube k} (hf : Face f) (hg : Face g) :
    Face (f ∘ g) := ⟨hf.tied.comp hg.tied,fun x h => hg.detects x (hf.detects _ h)⟩

theorem Face.join {f : Cube k → Cube n} {g : Cube l → Cube m} (hf : Face f) (hg : Face g) :
    Face (joinMask f g) := by
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rcases hf.tied i with h|⟨j,h⟩
      · exact Or.inl (fun _ => by simp [joinMask,h])
      exact Or.inr ⟨Fin.castAdd l j,fun _ => by simp [joinMask,h]⟩
    | right i =>
      rcases hg.tied i with h|⟨j,h⟩
      · exact Or.inl (fun _ => by simp [joinMask,h])
      exact Or.inr ⟨Fin.natAdd k j,fun _ => by simp [joinMask,h]⟩
  intro x hx
  have ha := hf.detects (fun i => x (Fin.castAdd l i))
    (by funext i; simpa [joinMask,origin] using congrFun hx (Fin.castAdd m i))
  have hb := hg.detects (fun i => x (Fin.natAdd k i))
    (by funext i; simpa [joinMask,origin] using congrFun hx (Fin.natAdd n i))
  funext i; cases i using Fin.addCases with
  | left i => exact congrFun ha i
  | right i => exact congrFun hb i

theorem Face.copies {y : Cube n} (hy : y ≠ origin n) (k : ℕ) :
    Face ((blocks k n).send y) :=
  ⟨blocks_left y,fun x h => ((blocks _ _).active y x h).resolve_left hy⟩

theorem dot_join_left {f : Cube k → Cube n} {g : Cube l → Cube m} (hg : Tied g)
    (b : Freq (n+m)) (j : Fin k) :
    dot b (joinMask f g (single (Fin.castAdd l j))) =
      dot (b ∘ Fin.castAdd m) (f (single j)) := by
  have he : (fun i => single (Fin.castAdd l j) (Fin.natAdd k i)) = origin l := by
    funext i; simp [single,origin,Fin.ext_iff]; omega
  rw [joinMask,he,hg.zero]
  unfold single
  simp [dot,Fin.sum_univ_add,origin]

theorem dot_join_right {f : Cube k → Cube n} {g : Cube l → Cube m} (hf : Tied f)
    (b : Freq (n+m)) (j : Fin l) :
    dot b (joinMask f g (single (Fin.natAdd k j))) =
      dot (b ∘ Fin.natAdd n) (g (single j)) := by
  have he : (fun i => single (Fin.natAdd k j) (Fin.castAdd l i)) = origin k := by
    funext i; simp [single,origin,Fin.ext_iff]; omega
  rw [joinMask,he,hf.zero]
  unfold single
  simp [dot,Fin.sum_univ_add,origin]
open Real in

theorem volume_tradeoff {M D L N : ℕ} (hm : M ≤ 2^L)
    (hc : Fintype.card Tritˣ ^ N ≤ M * volume Trit N D) : N ≤ 2*L+4*D ∧ 2*N ≤ 16*L+5*D := by
    have hn := hoeffding hc
    rw [show Fintype.card Tritˣ = 2 by decide] at hn
    have mp : 0 < M := Nat.pos_of_mul_pos_right ((pow_pos Fintype.card_pos _).trans_le hc)
    have hl : log (M:ℝ) ≤ L := by
      have hh := Real.log_le_log (show 0 < (M:ℝ) by positivity)
        (show (M:ℝ) ≤ 2^L by exact_mod_cast hm)
      rw [log_pow] at hh
      have := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have bl := Real.sq_sqrt (show 0 ≤ (N:ℝ)*log M/2 by
      have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast mp)
      positivity)
    push_cast at hn
    have he : (N:ℝ)/2-D ≤ √((N:ℝ)*log M/2) := by linarith
    constructor
    · by_contra! h
      have hN : 2*(L:ℝ)+4*D < N := by exact_mod_cast h
      have hp : (0:ℝ) < N := by linarith
      have hd : (0:ℝ) ≤ (N:ℝ)/2-D := by linarith
      nlinarith [pow_le_pow_left₀ hd he 2,mul_le_mul_of_nonneg_left hl hp.le,
        mul_lt_mul_of_pos_left hN hp,sq_nonneg (D:ℝ)]
    by_contra! h
    have hN : 16*(L:ℝ)+5*D < 2*N := by exact_mod_cast h
    have hp : (0:ℝ) < N := by linarith
    have hd : (0:ℝ) ≤ (N:ℝ)/2-D := by linarith
    nlinarith [pow_le_pow_left₀ hd he 2,mul_le_mul_of_nonneg_left hl hp.le,
      mul_lt_mul_of_pos_left hN hp,sq_nonneg (64*(D:ℝ)-27*N),sq_nonneg (N:ℝ)]

theorem simultaneous_tight {I : Type} [Fintype I] (F : I → Cube w → Trit)
    (hz : ∀ i, F i (origin w) = 0) (he : ∀ i, Expansion (s*2) 2 (F i))
    (V : Fin r → Freq w) (hs : 1+(s*2)^2 ≤ 2^a)
    (hw : (2*a+16)*Fintype.card I + 8*r < w ∨ (8*a+10)*Fintype.card I + 5*r < w) :
    ∃ y, y ≠ origin w ∧ (∀ i, F i y = 0) ∧ ∀ j, dot (V j) y = 0 := by
  let G := ∏ i, (1 - (F i)^2)
  let H := ∏ j, (1 - (dot (V j))^2)
  have eg : Expansion ((1+(s*2)^2)^Fintype.card I) (Fintype.card I*4) G := by
    simpa only [card_univ] using Expansion.prod univ (fun i => 1 - (F i)^2)
      (fun i _ => ((he i).pow 2).compl)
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
  have hm := Nat.pow_le_pow_left hs (Fintype.card I)
  rw [← pow_mul] at hm
  have hh := volume_tradeoff (L := a * Fintype.card I) (by rw [mul_one]; exact hm) bound
  rcases hw with hw|hw <;> nlinarith [hh.1,hh.2]

theorem simultaneous {I : Type} [Fintype I] (F : I → Cube w → Trit)
    (hz : ∀ i, F i (origin w) = 0) (he : ∀ i, Expansion (s*2) 2 (F i))
    (V : Fin r → Freq w) (hs : 1+(s*2)^2 ≤ 2^a)
    (hw : 4*((a+4)*Fintype.card I + 2*r) < w) :
    ∃ y, y ≠ origin w ∧ (∀ i, F i y = 0) ∧ ∀ j, dot (V j) y = 0 := by
  apply simultaneous_tight F hz he V hs
  left; nlinarith

theorem append_expansion (A : Fin s → Fin (m+n) → Bit) (B : Fin s → Freq (m+n))
    (q : Fin s → Bit → Trit → Trit) (x : Cube m) {f : Cube w → Cube n} (hf : Tied f) :
    Expansion (s*2) 2 (fun y => ternarySum A B q (Fin.append x (f y))) := by
  let v (i : Fin s) (u : Bit) (z : Trit) :=
    q i (dot (A i ∘ Fin.castAdd n) x + u) (dot (B i ∘ Fin.castAdd n) x + z)
  convert hf.ternary (fun i => A i ∘ Fin.natAdd m) (fun i => B i ∘ Fin.natAdd m) v using 1
  funext y
  simp [ternarySum,Fin.sum_univ_add,dot,v]

def twiceSilent (b : Freq n) (f : Cube t → Cube n) :=
  ∃ j l, j ≠ l ∧ dot b (f (single j)) = 0 ∧ dot b (f (single l)) = 0
end CC2.GateBound
end
