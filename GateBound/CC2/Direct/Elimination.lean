import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Bounds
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
import CC2.Direct.Gate
import CC2.Direct.PrefixRepair
import CC2.Family
import CC2.Fourier
import CC2.Frequencies
import CC2.GateBound
import CC2.Goal
import CC2.Isolation
import CC2.Model
import CC2.Rank
import CC2.Repair
import CC2.Replace
import CC2.Switch
import CC2.Tied
import CC2.VolumeSharp
open Finset Module
open scoped Classical
noncomputable section
namespace CC2.Direct.Elimination
open GateBound PrefixRepair

local instance : Fintype Four := Fintype.ofFinite _
variable {k s d w m : ℕ}

abbrev Test (k : ℕ) := Fin k → Fourˣ

def near (V : Freq k) (d : ℕ) (u : Test k) :=
  ∃ b : Trit, b ≠ 0 ∧ (univ.filter fun j => (cubic.χ (b * V j) : Four) = u j).card ≤ d

def count (V : Fin s → Freq k) (d : ℕ) (u : Test k) :=
  (univ.filter fun i => near (V i) d u).card

theorem total (V : Fin s → Freq k) (d : ℕ) :
    ∑ u, count V d u ≤ s * (2 * volume Four k d) := by
  have one (v : Freq k) : (univ.filter (near v d)).card ≤ 2 * volume Four k d := by
    let B (b : Trit) := univ.filter fun u : Test k =>
      (univ.filter fun j => (cubic.χ (b * v j) : Four) = u j).card ≤ d
    have size (b) : (B b).card ≤ volume Four k d := by
      apply card_le_card_of_injOn (fun u => u / fun j => cubic.χ (b * v j))
      · intro u hu
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        simp only [Pi.div_apply,div_eq_one]
        simpa only [Pi.div_apply, div_eq_one, Units.ext_iff.symm, eq_comm] using (mem_filter.mp hu).2
      · intro u _ z _ h; exact div_left_injective h
    have sub : univ.filter (near v d) ⊆ (univ.erase (0:Trit)).biUnion B := by
      intro u hu
      obtain ⟨b,hb,h⟩ := (mem_filter.mp hu).2
      exact mem_biUnion.mpr ⟨b,by simp [hb],mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_card_nsmul _ _ _ (fun b _ => size b)).trans_eq (by
        rw [smul_eq_mul,show (univ.erase (0:Trit)).card = 2 by decide])))
  simp only [count,card_filter]
  rw [sum_comm]
  simpa only [card_filter,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_card_nsmul univ (fun i => (univ.filter (near (V i) d)).card) _ (fun i _ => one (V i))

def price (V : Fin s → Freq k) (u : Test k) := 2 * count V 1 u + count V 0 u

theorem cheapTest (V : Fin s → Freq k) :
    ∃ u, price V u * 3^k ≤ 2 * s * ((k+3)*2^k) := by
  have zero : volume Four k 0 = 2^k := by
    unfold volume
    have e : (univ.filter fun v : Test k => (univ.filter fun j => v j = 1).card ≤ 0) =
        Fintype.piFinset (fun _ => univ.erase (1:Fourˣ)) := by
      ext v
      simp [filter_eq_empty_iff]
    rw [e,Fintype.card_piFinset]
    simp [units_four]
  have h := Nat.add_le_add (Nat.mul_le_mul_left 2 (total V 1)) (total V 0)
  rw [zero,PrefixRepair.ball] at h
  have hh : ∑ u, price V u ≤ 2 * s * ((k+3)*2^k) := by
    unfold price; rw [sum_add_distrib,← mul_sum]
    exact h.trans_eq (by ring)
  by_contra! hn
  have ht := sum_lt_sum_of_nonempty univ_nonempty (fun u _ => hn u)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,units_four,
    smul_eq_mul,mul_comm (3^k),← sum_mul] at ht
  exact (not_lt_of_ge (Nat.mul_le_mul_right _ hh)) ht

/-- All surviving dependence on the suffix trit disappears outside the indicated ball. -/
theorem kill (u : Test k) (V : Freq k) (h : ¬ near V d u)
    (g : Trit → Cube k → Four) (hg : ∀ t, Low d (g t)) (z : Trit) :
    ∑ x, weight u x * g (dot V x + z) x = ∑ x, weight u x * g (dot V x) x := by
  let c (b : Trit) := ∑ t, g t * (fun _ => (cubic.χ (-(b*t)) : Four) / (Fintype.card Trit : Four))
  have low (b) : Low d (c b) := Low.sum _ _ (fun t _ => (hg t).mul (Low.const (d := 0) _))
  have eq (a : Trit) : ∑ x, weight u x * g (dot V x + a) x =
      ∑ b, (∑ x, weight u x * (c b x * tensor (fun i => (cubic.χ (b*V i) : Four)) x)) *
        (cubic.χ (b*a) : Four) := by
    simp_rw [sum_mul]
    rw [sum_comm (s := (univ : Finset Trit))]
    apply sum_congr rfl
    intro x _
    rw [cubic.invert (fun t => g t x) (dot V x + a),mul_sum]
    apply sum_congr rfl
    intro b _
    simp only [mul_add,cubic.add,Units.val_mul,cubic.tensor_dot b V,c,sum_apply,Pi.mul_apply,
      mul_div_assoc,mul_assoc]
  have vanish (b : Trit) (hb : b ≠ 0) :
      ∑ x, weight u x * (c b x * tensor (fun i => (cubic.χ (b*V i) : Four)) x) = 0 :=
    annihilation (low b) _ _ (lt_of_not_ge fun he => h ⟨b,hb,he⟩)
  have e := eq 0
  simp only [add_zero] at e
  rw [eq,e]
  apply sum_congr rfl
  intro b _
  by_cases hb : b = 0
  · subst b; rw [zero_mul,zero_mul]
  rw [vanish b hb,zero_mul,zero_mul]

def readout (u : Test k) (φ : Dual Bit Four) (U : Fin k → Bit) (V : Freq k)
    (p : Bit → Trit → Bit) (a : Bit) (z : Trit) :=
  φ (∑ x, weight u x * liftBit (p (dot U x + a) (dot V x + z)))

def residual (u : Test k) (φ : Dual Bit Four) (U : Fin k → Bit) (V : Freq k)
    (p : Bit → Trit → Bit) (a : Bit) (z : Trit) :=
  readout u φ U V p a z - readout u φ U V p a 0
variable (u : Test k) (φ : Dual Bit Four) (U : Fin k → Bit) (V : Freq k)
    (p : Bit → Trit → Bit)

theorem inactive (h : ¬ near V 1 u) (a : Bit) (z : Trit) :
    residual u φ U V p a z = 0 := by
  have he := kill u V h (fun t x => liftBit (p (dot U x + a) t))
    (fun t => lift_low (table_low (e := 1) U (fun b => p (b+a) t) (by decide) (by decide))) z
  unfold residual readout
  simp only [add_zero,he,sub_self]

theorem pure (h : ¬ near V 0 u) (a : Bit) (z : Trit) :
    residual u φ U V p a z = residual u φ U V p 0 z := by
  let g (t : Trit) (_ : Cube k) := liftBit (p a t - p 0 t)
  have he := kill u V h g (fun _ => Low.const _) z
  have hd (t : Trit) (x : Cube k) :
      g t x = liftBit (p (dot U x + a) t) - liftBit (p (dot U x) t) := by
    unfold g
    rw [← map_sub]
    exact congrArg liftBit ((show ∀ (f : Bit → Bit) (b c : Bit), f (b+c) - f b = f c - f 0 by decide) (fun b => p b t) _ _).symm
  simp only [hd,mul_sub,sum_sub_distrib] at he
  unfold residual readout
  simp only [add_zero]
  rw [← map_sub,← map_sub]
  apply congrArg φ
  linear_combination he
open Halves GateBound.Repair
variable {u φ U V p}

def restricted (V : Fin s → Freq k) (d : ℕ) (u : Test k) (R : Finset (Fin s)) :=
  (R.filter fun i => near (V i) d u).card

def partialPrice (V : Fin s → Freq k) (u : Test k) (R : Finset (Fin s)) :=
  2 * restricted V 1 u R + restricted V 0 u R

theorem mask (offset : Fin w → Bit) (R : Finset (Fin s)) (u : Test k) (φ : Dual Bit Four) (U : Fin s → Fin k → Bit)
    (V : Fin s → Freq k) (p : Fin s → Bit → Trit → Bit)
    (D : Fin s → Fin w → Bit) (E : Fin s → Freq w) :
    ∃ G : Cube w → Trit, Expansion (2^(((restricted V 0 u R+1)/2+1)+1)) (restricted V 1 u R+2+2) G ∧
      G (origin w) ≠ 0 ∧ ∀ y, G y ≠ 0 →
        (∑ i, readout u φ (U i) (V i) (p i) (dot (D i) y) (dot (E i) y)) =
          (∑ i, readout u φ (U i) (V i) (p i) (dot (D i) y)
            (dot (if i ∈ R then E i else 0) y)) + dot offset y →
        (∑ i, readout u φ (U i) (V i) (p i) (dot (D i) y) (dot (E i) y)) =
        ∑ i, readout u φ (U i) (V i) (p i) (dot (D i) (origin w)) (dot (E i) (origin w)) := by
  let T i := readout u φ (U i) (V i) (p i)
  let Z (i : Fin s) := if i ∈ R then E i else 0
  let F (i : Fin s) (y : Cube w) := residual u φ (U i) (V i) (p i) (dot (D i) y) (dot (Z i) y)
  let c (i : Fin s) : ℕ := if i ∈ R ∧ near (V i) 0 u then 1 else 0
  let S := R.filter fun i => near (V i) 1 u
  have cost (i) : Expansion (2^c i) 2 (Halves.sign ∘ F i) := by
    unfold c
    split
    · simpa [F,Function.comp_def] using ternary_expansion (fun _ : Fin 1 => D i)
        (fun _ => Z i) (fun _ b t => Halves.sign (residual u φ (U i) (V i) (p i) b t))
    rename_i hh
    by_cases hr : i ∈ R
    swap
    · simpa [Function.comp_def,F,Z,hr,residual,dot] using
        (Low.const (n := w) (d := 2) (Halves.sign 0)).expand
    convert (table_low (e := 2) (Z i) (fun z => Halves.sign (residual u φ (U i) (V i) (p i) 0 z))
      (by decide) (by decide)).expand using 1
    funext y
    exact congrArg Halves.sign (pure u φ (U i) (V i) (p i) (fun h => hh ⟨hr,h⟩) _ _)
  obtain ⟨G,hG,eG⟩ := half F c cost S (fun i => by unfold c; split <;> omega)
    (fun i hi y => by
      by_cases hr : i ∈ R
      · exact inactive u φ (U i) (V i) (p i) (fun h => hi (mem_filter.mpr ⟨hr,h⟩)) _ _
      simp [F,residual,Z,hr,dot])
  obtain ⟨v,hv⟩ := aggregate D T
  have he (y : Cube w) : ∑ i, T i (dot (D i) y) (dot (Z i) y) =
      (∑ i, F i y) + ((∑ i, T i 0 0) + dot v y) := by
    rw [← hv y (fun _ => 0) (by simp)]
    simp only [F,residual,T,sum_sub_distrib,sub_add_cancel]
  let v' := v + offset
  let H (y : Cube w) : Trit := if dot v' y = 0 then 1 else 0
  have hH : Expansion 2 2 H := by
    simpa [H] using ternary_expansion (fun _ : Fin 1 => v') (fun _ => 0)
      (fun _ b _ => (if b = 0 then 1 else 0 : Trit))
  have ec : restricted V 0 u R = ∑ i, c i := by
    have e : R.filter (fun i => near (V i) 0 u) =
        univ.filter (fun i => i ∈ R ∧ near (V i) 0 u) := by ext; simp
    rw [restricted,e,card_filter]
  refine ⟨G*H,?_,?_,?_⟩
  · rw [ec,pow_succ]; exact hG.mul hH
  · simp [mul_ne_zero_iff,eG,H,dot,origin]
  intro y hy hyR
  rw [Pi.mul_apply,mul_ne_zero_iff,eG] at hy
  have h0 : dot v' y = 0 := by simpa [H] using hy.2
  have hadd : dot v y + dot offset y = 0 := by
    rw [← h0]
    unfold v' dot
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases y i <;> simp
  have ez (i) : dot (E i) (origin w) = dot (Z i) (origin w) := by simp [dot,origin]
  rw [hyR]
  simp_rw [ez]
  rw [he,he,hy.1,add_assoc,add_assoc,hadd]
  simp [dot,origin]

theorem change {P : Cube (m+w) → Bit} {Q : Cube (m+w) → Trit}
    (iso : Isolates (origin _) P Q) {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Q (Fin.append (f x) (origin w)) = 0)
    {y : Cube w} (hy : y ≠ origin w) (hq : ∀ x, Q (Fin.append (f x) y) = 0)
    (u : Test k) (φ : Dual Bit Four) (hφ : φ (weight u (origin k)) = 1) :
    φ (∑ x, weight u x * liftBit (P (Fin.append (f x) y))) ≠
      φ (∑ x, weight u x * liftBit (P (Fin.append (f x) (origin w)))) := by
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
  simp_rw [h1,h0,map_sub,map_one,mul_sub,sum_sub_distrib]
  simp [hφ]
  exact fun h => one_ne_zero (sub_eq_self.mp h.symm)

theorem read_sum (A : Fin s → Fin (m+w) → Bit) (B : Fin s → Freq (m+w))
    (p : Fin s → Bit → Trit → Bit) (f : Cube k → Cube m)
    (U : Fin s → Fin k → Bit) (V : Fin s → Freq k)
    (hu : ∀ i x, dot (A i ∘ Fin.castAdd w) (f x) = dot (U i) x)
    (hv : ∀ i x, dot (B i ∘ Fin.castAdd w) (f x) = dot (V i) x)
    (u : Test k) (φ : Dual Bit Four) (y : Cube w) :
    φ (∑ x, weight u x * liftBit (binarySum A B p (Fin.append (f x) y))) =
      ∑ i, readout u φ (U i) (V i) (p i) (dot (A i ∘ Fin.natAdd m) y)
        (dot (B i ∘ Fin.natAdd m) y) := by
  simp only [binarySum,readout,map_sum,mul_sum,← hu,← hv]
  rw [sum_comm]
  simp [dot,Fin.sum_univ_add]

theorem qmask (A : Fin s → Fin (m+w) → Bit) (B : Fin s → Freq (m+w))
    (q : Fin s → Bit → Trit → Trit) (f : Cube k → Cube m)
    {L : ℕ} (hl : volume Trit s (2*2^k) ≤ 2^L) :
    ∃ M : Cube w → Trit, Expansion (2^L) (4*2^k) M ∧
      ∀ y, M y ≠ 0 ↔ ∀ x, ternarySum A B q (Fin.append (f x) y) = 0 := by
  let D i := A i ∘ Fin.natAdd m
  let E i := B i ∘ Fin.natAdd m
  let Q (x : Cube k) (y : Cube w) := ternarySum A B q (Fin.append (f x) y)
  have he (x) : Search.OnRows parity (Search.smallSums D 1) 2 (Q x) := by
    let H (i : Fin s) (u : Bit) (t : Trit) :=
      q i (dot (A i ∘ Fin.castAdd w) (f x) + u) (dot (B i ∘ Fin.castAdd w) (f x) + t)
    convert Combined.one D E H using 1
    funext y
    simp [Q,H,D,E,ternarySum,dot,Fin.sum_univ_add]
  refine ⟨∏ x, (1 - Q x ^ 2),?_,?_⟩
  · have hh := Combined.product D Q he univ
    rw [card_univ,show Fintype.card (Cube k) = 2^k by simp [Cube,Fintype.card_fun]] at hh
    exact hh.expand ((Search.smallSums_ball _ _).trans hl)
  intro y
  simp only [prod_apply,prod_ne_zero_iff,mem_univ,true_implies,Pi.sub_apply,Pi.one_apply,
    Pi.pow_apply,Search.trit_test,Q]

/-- On simultaneous zeros passing the checks, freezing all discarded suffix
trits need only change the total projected readout by one parity. -/
theorem profileNet (C : Fin s → MOD6 (m+w)) (hc : ComputesAND C)
    {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0)
    (V : Fin s → Freq k)
    (hv : ∀ i x, dot (Search.rows₃ C i ∘ Fin.castAdd w) (f x) = dot (V i) x)
    {L : ℕ} (hl : volume Trit s (2*2^k) ≤ 2^L) (u : Test k)
    (R : Finset (Fin s)) {r : ℕ} (T : Fin r → Freq w)
    (U : Fin s → Fin k → Bit)
    (hu : ∀ i x, dot (Search.rows₂ C i ∘ Fin.castAdd w) (f x) = dot (U i) x)
    (φ : Dual Bit Four) (hφ : φ (weight u (origin k)) = 1) (offset : Fin w → Bit)
    (net : ∀ y, (∀ x, Search.Q C (Fin.append (f x) y) = 0) →
      (∀ j, dot (T j) y = 0) →
      let D i := Search.rows₂ C i ∘ Fin.natAdd m
      let E i := Search.rows₃ C i ∘ Fin.natAdd m
      let F i := readout u φ (U i) (V i) (Search.tables₂ C i) (dot (D i) y)
      (∑ i, F i (dot (E i) y)) =
        (∑ i, F i (dot (if i ∈ R then E i else 0) y)) + dot offset y) :
    83*w ≤ 200*(L+4*2^k+7) + 100*partialPrice V u R + 400*r := by
  let A := Search.rows₂ C
  let B := Search.rows₃ C
  let p := Search.tables₂ C
  obtain ⟨G,hG,h0,eG⟩ := mask offset R u φ U V p
    (fun i => A i ∘ Fin.natAdd m) (fun i => B i ∘ Fin.natAdd m)
  obtain ⟨M,hM,eM⟩ := qmask A B (Search.tables₃ C) f hl
  let H := ∏ j, (1 - dot (T j)^2)
  have eH (y) : H y ≠ 0 ↔ ∀ j, dot (T j) y = 0 := by
    simp only [H,prod_apply,prod_ne_zero_iff,mem_univ,true_implies,Pi.sub_apply,Pi.one_apply,
      Pi.pow_apply,Search.trit_test]
  have iso (y) : (M*(G*H)) y ≠ 0 ↔ y = origin w := by
    simp only [Pi.mul_apply,mul_ne_zero_iff,eM,eH]
    refine ⟨fun h => ?_,by rintro rfl; exact ⟨hz,h0,by simp [dot,origin]⟩⟩
    by_contra hn
    apply change ((Search.correct_iff C).mp hc) hf hz hn h.1 u φ hφ
    unfold Search.P
    rw [read_sum A B p f U V hu hv,read_sum A B p f U V hu hv]
    exact eG _ h.2.1 (net y h.1 h.2.2)
  have hh := single_support (hM.mul (hG.mul (kernel_degree T 2).expand)) _ iso
  rw [mul_one,← pow_add] at hh
  have t := VolumeSharp.tradeoff_pow 1 200 83 le_rfl hh (by decide +kernel)
  unfold partialPrice
  omega

/-- Every test, on every available zero face, must meet this lower bound. -/
theorem profileChecks (C : Fin s → MOD6 (m+w)) (hc : ComputesAND C)
    {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0)
    (V : Fin s → Freq k)
    (hv : ∀ i x, dot (Search.rows₃ C i ∘ Fin.castAdd w) (f x) = dot (V i) x)
    {L : ℕ} (hl : volume Trit s (2*2^k) ≤ 2^L) (u : Test k)
    (R : Finset (Fin s)) {r : ℕ} (T : Fin r → Freq w)
    (dep : ∀ y, (∀ x, Search.Q C (Fin.append (f x) y) = 0) →
      (∀ j, dot (T j) y = 0) → ∀ i ∉ R, near (V i) 1 u →
        dot (Search.rows₃ C i ∘ Fin.natAdd m) y = 0) :
    83*w ≤ 200*(L+4*2^k+7) + 100*partialPrice V u R + 400*r := by
  choose U hu using fun i => hf.tied.linear (Search.rows₂ C i ∘ Fin.castAdd w)
  obtain ⟨φ,hφ⟩ := functional u
  apply profileNet C hc hf hz V hv hl u R T U hu φ hφ 0
  intro y hq ht D E F
  rw [show dot (0 : Fin w → Bit) y = 0 by simp [dot],add_zero]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ R
  · rw [if_pos hi]
  rw [if_neg hi,show dot (0 : Freq w) y = 0 by simp [dot]]
  by_cases h : near (V i) 1 u
  · rw [show dot (E i) y = 0 from dep y hq ht i hi h]
  exact sub_eq_zero.mp (inactive u φ (U i) (V i) (Search.tables₂ C i) h _ _)

/-- Every test, on every available zero face, must meet this lower bound. -/
theorem profile (C : Fin s → MOD6 (m+w)) (hc : ComputesAND C)
    {f : Cube k → Cube m} (hf : Face f)
    (hz : ∀ x, Search.Q C (Fin.append (f x) (origin w)) = 0)
    (V : Fin s → Freq k)
    (hv : ∀ i x, dot (Search.rows₃ C i ∘ Fin.castAdd w) (f x) = dot (V i) x)
    {L : ℕ} (hl : volume Trit s (2*2^k) ≤ 2^L) (u : Test k) :
    83*w ≤ 200*(L+4*2^k+7) + 100*price V u := by
  simpa only [mul_zero,add_zero] using
    profileChecks C hc hf hz V hv hl u univ (r := 0) 0 (by simp)
end CC2.Direct.Elimination
end
