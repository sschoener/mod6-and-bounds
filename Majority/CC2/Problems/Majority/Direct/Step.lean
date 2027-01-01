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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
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
import CC2.Goal
import CC2.HalfTernary
import CC2.Majority
import CC2.Model
import CC2.Problems.Majority.Direct.Controls
import CC2.Problems.Majority.Direct.NearQuadratic
import CC2.Problems.Majority.Direct.Product
import CC2.Problems.Majority.Direct.Tuple
import CC2.Problems.Majority.Direct.Unique
import CC2.Subexp
import CC2.WeakDegree
open Finset
open scoped Classical
noncomputable section
namespace CC2.Problems.Majority.Direct
open CC2.Majority
open WeakDegree (supp)
variable {n m t a s r d w θ k : ℕ}

/-- The output test has an edge at θ. -/
structure Edge (C : Fin s → MOD6 n) (b : ZMod 6) (A : Set (ZMod 6)) (θ : ℕ) : Prop where
  acc : ∀ x, θ ≤ ones x → top C b x ∈ A
  rej : ∀ x, ones x + 1 = θ → top C b x ∉ A
  inj : ∀ x x', θ ≤ ones x → θ ≤ ones x' → to3 (top C b x) = to3 (top C b x') →
    to2 (top C b x) = to2 (top C b x')

/-- A step at θ with a rejecting margin of thickness w: the output test accepts every input
with at least θ true bits and rejects every input whose weight lies in [θ − w, θ − 1]. Nothing
is assumed about lighter inputs. -/
structure StepAt (C : Fin s → MOD6 n) (b : ZMod 6) (A : Set (ZMod 6)) (θ w : ℕ) : Prop where
  acc : ∀ x, θ ≤ ones x → top C b x ∈ A
  rej : ∀ x, ones x < θ → θ ≤ ones x + w → top C b x ∉ A

/-- Descent by at most w. -/
theorem lower_near {γ : Type} {f : ZMod 6 → γ} {C : Fin s → MOD6 n} {b : ZMod 6}
    (hb : Blind C b w f) (x : Cube n) (hx : w ≤ ones x) :
    ∃ y, ones y < ones x ∧ ones x ≤ ones y + w ∧ f (top C b y) = f (top C b x) := by
  obtain ⟨β, hβ, hsize⟩ := exists_blocks (univ.filter fun j => x j = true) w 1
    (by rw [← ones_eq_card]; omega)
  have hβ' : ∀ j t, β j = some t → x j = true := fun j t h => by simpa using hβ j t h
  obtain ⟨y, hy, t, ht⟩ := hb (down β x)
  rw [down_top β x hβ'] at hy
  have h1 := down_le β x hβ' y t ht
  have h2 := down_ge β x y
  have h3 := hsize t
  have h4 : ∑ t, (block β t).card = w := by simp [hsize]
  exact ⟨_, by omega, by omega, hy⟩

/-- A blind reading at weight at least θ recurs in the margin [θ − w, θ − 1]. -/
theorem reach_margin {γ : Type} {f : ZMod 6 → γ} {C : Fin s → MOD6 n} {b : ZMod 6}
    (hb : Blind C b w f) (hw : w ≤ θ) (x : Cube n) (hx : θ ≤ ones x) :
    ∃ y, ones y < θ ∧ θ ≤ ones y + w ∧ f (top C b y) = f (top C b x) := by
  induction h : ones x using Nat.strong_induction_on generalizing x with
  | _ v ih =>
    obtain ⟨y, hy, hy', he⟩ := lower_near hb x (by omega)
    by_cases hv : ones y < θ
    · exact ⟨y, hv, by omega, he⟩
    · obtain ⟨y', h1, h2, he'⟩ := ih (ones y) (by omega) y (by omega) rfl
      exact ⟨y', h1, h2, he'.trans he⟩

theorem crt_three : ∀ u v z : ZMod 6, to3 u = to3 v → to3 z = to3 u → z = u ∨ z = v ∨
    to2 u = to2 v := by decide

theorem StepAt.mono {C : Fin s → MOD6 n} {b : ZMod 6} {A : Set (ZMod 6)} (h : StepAt C b A θ w)
    {w' : ℕ} (hw : w' ≤ w) : StepAt C b A θ w' :=
  ⟨h.acc, fun x h1 h2 => h.rej x h1 (by omega)⟩

/-- **A thin rejecting margin gives an edge.** If the ternary inequality fails at w ≤ θ, no
ternary residue is shared by two accepted inputs of weight at least θ with different binary
residues: that residue would recur in the margin, at a value that is accepted. -/
theorem StepAt.edge {C : Fin s → MOD6 n} {b : ZMod 6} {A : Set (ZMod 6)} (h : StepAt C b A θ w)
    (hwθ : w ≤ θ) (hs : ¬ 2^w ≤ (1 + (2*s+1)^2) * (2*w+1)^7) : Edge C b A θ := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => hs (by subst h0; simp)
  refine ⟨h.acc, fun x hx => h.rej x (by omega) (by omega), fun x x' hx hx' h3 => ?_⟩
  obtain ⟨y, hy, hy', he⟩ := reach_margin (blind3 C b hs) hwθ x hx
  rcases crt_three _ _ _ h3 he with e | e | e
  · exact absurd (e ▸ h.acc x hx) (h.rej y hy hy')
  · exact absurd (e ▸ h.acc x' hx') (h.rej y hy hy')
  · exact e

theorem edge_agree (e : Layout n m t a) {C : Fin s → MOD6 n} {b : ZMod 6} {A : Set (ZMod 6)}
    (h : Edge C b A θ) (x : Cube m) (p : Cube t) (q : Cube a)
    (y : Cube m) (hy : y ≠ origin m)
    (hq : θ ≤ 1 + (ones x + (ones p + ones q)))
    (he : ∀ c, to3 (top C b (sub (frame e c x p q) (flipInput y))) =
      to3 (top C b (sub (frame e c x p q) fun _ => true))) :
    delta e C b x p q (flipInput y) = delta e C b x p q (fun _ => true) ↔
      θ ≤ ones x + (ones p + ones q) := by
  have H (c : Bool) :
      to2 (top C b (sub (frame e c x p q) (flipInput y))) =
        to2 (top C b (sub (frame e c x p q) fun _ => true)) ↔
        θ ≤ (if c then 1 else 0) + (ones x + (ones p + ones q)) := by
    have hy' : θ ≤ ones (sub (frame e c x p q) (flipInput y)) := by
      rw [frame_ones, show flipInput (flipInput y) = y by funext i; simp [flipInput]]
      have := ones_pos hy
      omega
    have ht : ones (sub (frame e c x p q) fun _ => true) =
        (if c then 1 else 0) + (ones x + (ones p + ones q)) := by
      rw [frame_ones, show ones (flipInput (fun _ : Fin m => true)) = 0 by simp [ones,flipInput],
        add_zero]
    constructor
    · intro h2
      by_contra hn
      have hrej := h.rej (sub (frame e c x p q) fun _ => true) (by rw [ht]; omega)
      exact hrej (crt_eq h2 (he c) ▸ h.acc _ hy')
    · intro hθ
      exact h.inj _ _ hy' (by rw [ht]; exact hθ) (he c)
  unfold delta
  rw [(H true).mpr hq, sub_right_inj, H false]
  simp

/-- The two comparison strings at the least changed index straddle the edge at the corner. All
higher indices are already accepted. Lower indices cancel, so nothing is assumed below θ − 1. -/
theorem edge_family {ι : Type} [Fintype ι] (z₀ : ι) (q : Fin t → ι → Cube a)
    (e : Layout n m t a) {C : Fin s → MOD6 n} {b : ZMod 6} {A : Set (ZMod 6)}
    (hp : Edge C b A θ) (p : Fin t → Cube t) (hw : ∀ i, ones (p i) = i.val)
    (ht : t ≤ θ) (hq : ∀ i, ones (q i z₀) = θ - 1 - i.val)
    (hmore : ∀ i z, z ≠ z₀ → ones (q i z₀) < ones (q i z))
    (hs : ((2*s+2)^2)^(4*t*Fintype.card ι) * (2*m+1)^(4*(4*t*Fintype.card ι)+1) < 2^m)
    (x : Fin t → Cube m)
    (hx : ∀ k y, ∑ i, ∑ z, (delta e C b (x i) (p i) (q k z) y -
      delta e C b (origin m) (p i) (q k z) y) = 0) :
    x = fun _ => origin m := by
  by_contra hn
  let S := univ.filter (fun i => x i ≠ origin m)
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let k := S.min' hS
  have hk : x k ≠ origin m := (mem_filter.mp (min'_mem S hS)).2
  have hbase := hq k
  have hkt := k.isLt
  have hmin (z : ι) : ones (q k z₀) ≤ ones (q k z) := by
    by_cases h : z = z₀
    · exact h ▸ le_rfl
    · exact (hmore k z h).le
  let σ (j : Fin t × Bool × Bool × ι) :=
    frame e j.2.2.1 (if j.2.1 then x j.1 else origin m) (p j.1) (q k j.2.2.2)
  have H := tuple3_exp (fun j => translate ∘ fun l => subst (C l) (σ j))
    (fun j v => v + to3 (top C b (sub (σ j) fun _ => true))) (by
      intro y h
      by_contra hy
      have agree (i : Fin t) (d : Bool) (z : ι) (hi : k ≤ i) :
          delta e C b (if d then x i else origin m) (p i) (q k z) (flipInput y) =
            delta e C b (if d then x i else origin m) (p i) (q k z) (fun _ => true) ↔
          θ ≤ ones (if d then x i else origin m) + (ones (p i) + ones (q k z)) := by
        apply edge_agree e hp _ _ _ _ hy
        · rw [hw]; have := hmin z; omega
        · intro c
          have h' := h (i,d,c,z)
          simp only [score_subst C b, map_sub, sub_add_cancel, zero_add] at h'
          exact h'
      let D (i : Fin t) (z : ι) (y : Cube m) :=
        delta e C b (x i) (p i) (q k z) y - delta e C b (origin m) (p i) (q k z) y
      have zero (y : Cube m) : ∑ i, ∑ z, D i z y = 0 := hx k y
      have eq : ∑ i, ∑ z, (D i z (flipInput y) - D i z (fun _ => true)) = 0 := by
        simp_rw [sum_sub_distrib, zero, sub_self]
      have h₀ : ones (origin m) = 0 := by simp [ones,origin]
      have vanish (i : Fin t) (z : ι) (hi : k ≤ i) (h : i ≠ k ∨ z ≠ z₀) :
          D i z (flipInput y) - D i z (fun _ => true) = 0 := by
        have H' (d : Bool) := (agree i d z hi).mpr (by
          rw [hw]; have := hmin z
          rcases h with h | h
          · omega
          · have := hmore k z h; omega)
        have h1 := H' true
        have h0 := H' false
        simp only [if_true, Bool.false_eq_true, if_false] at h1 h0
        unfold D
        rw [h1,h0,sub_self]
      rw [sum_eq_single k] at eq
      · rw [sum_eq_single z₀ (fun z _ hz => vanish k z le_rfl (Or.inr hz)) (by simp)] at eq
        have hk' := (agree k true z₀ le_rfl).mpr (by
          simp only [if_true, hw]; have := ones_pos hk; omega)
        have hne := mt (agree k false z₀ le_rfl).mp (by
          simp only [Bool.false_eq_true, if_false, h₀, hw]; omega)
        simp only [if_true] at hk'
        unfold D at eq
        rw [sub_eq_zero, hk', sub_right_inj] at eq
        exact hne eq
      · intro i _ hi
        by_cases he : x i = origin m
        · simp [D, he]
        have hki : k < i :=
          lt_of_le_of_ne (min'_le S i (mem_filter.mpr ⟨mem_univ _,he⟩)) (Ne.symm hi)
        exact sum_eq_zero fun z _ => vanish i z hki.le (Or.inl hi)
      · simp)
  have hc : Fintype.card (Fin t × Bool × Bool × ι) = 4*t*Fintype.card ι := by
    simp; ring
  rw [hc] at H
  exact not_le.mpr hs H

/-- Test only the gates that survive a sum over extra control settings. -/
theorem edge_survivor {ι : Type} [Fintype ι] (z₀ : ι) (q : Fin t → ι → Cube a)
    (e : Layout n m t a) {C : Fin s → MOD6 n} {b : ZMod 6} {A : Set (ZMod 6)}
    (hp : Edge C b A θ) (ht : 0 < t) (hn : t ≤ θ)
    (hq : ∀ i, ones (q i z₀) = θ - 1 - i.val)
    (hmore : ∀ i z, z ≠ z₀ → ones (q i z₀) < ones (q i z))
    (hs : ((2*s+2)^2)^(4*t*Fintype.card ι) * (2*m+1)^(4*(4*t*Fintype.card ι)+1) < 2^m)
    (S : Finset (Fin s))
    (dead : ∀ l ∈ incident C (e.symm none), l ∉ S → ∀ k p y x,
      ∑ z, feature e (C l) p (offset e (C l) (q k z) y) x = 0)
    (hr : (S.card * 6 * 3 + 1)^r * ((2*m+1)^(r+1) * 2^m) < 3^m) :
    t * (r+1) ≤ S.card * 6 := by
  choose p hw using fun i : Fin t => weight_exists i.isLt.le
  let F (i : Fin t) (j : S × ZMod 6) := feature e (C j.1.val) (p i) j.2
  have eq : Fintype.card (S × ZMod 6) = S.card * 6 := by simp [ZMod.card]
  rw [← eq] at hr ⊢
  rw [← show Fintype.card Trit = 3 from ZMod.card 3, ← Fintype.card_prod] at hr
  refine product_price ht F ?_ (by simp [F, feature])
    (fun l => l.2 • (to3 ∘ rowX e (C l.1.1.val))) ?_ hr
  · intro x hx
    apply edge_family z₀ q e hp p hw hn hq hmore hs
    intro k y
    simp_rw [delta_eq]
    rw [sum_comm]
    simp_rw [show ∀ z, (∑ i, ∑ l ∈ incident C (e.symm none),
      feature e (C l) (p i) (offset e (C l) (q k z) y) (x i)) =
      ∑ l ∈ incident C (e.symm none), ∑ i,
      feature e (C l) (p i) (offset e (C l) (q k z) y) (x i) from fun _ => sum_comm]
    rw [sum_comm]
    apply sum_eq_zero; intro l hl
    by_cases h : l ∈ S
    · exact sum_eq_zero fun z _ => hx (⟨l,h⟩,offset e (C l) (q k z) y)
    · rw [sum_comm]
      exact sum_eq_zero fun i _ => dead l hl h k (p i) y (x i)
  · intro i l c
    obtain ⟨P,hP,hE⟩ := feature_expansion e (C l.1.val) (p i) l.2 c
    refine ⟨fun z => if z.1 = l then P z.2 else 0, fun z => ?_, fun x => ?_⟩
    · by_cases hz : z.1 = l
      · simpa only [if_pos hz] using hP z.2
      · simp [hz]
    · rw [Fintype.sum_prod_type, sum_eq_single l]
      · simpa only [if_true, F] using hE x
      · intro l' _ hn
        simp [hn]
      · simp

/-- **Finite tradeoff at an edge.** With a ladder of t ≤ θ prefixes, a variable block and a
completion block of m inputs each, and θ − 1 further inputs to reach the edge, every input has
at least t(r+1)/6 incident gates with odd top weight. -/
theorem edge_incident {C : Fin s → MOD6 n} {b : ZMod 6} {A : Set (ZMod 6)}
    (hp : Edge C b A θ) (j : Fin n) (ht : 0 < t) (htθ : t ≤ θ) (hn : 2*m + t + θ ≤ n)
    (hs : ((2*s+2)^2)^(4*t) * (2*m+1)^(4*(4*t)+1) < 2^m)
    (hr : ((incident C j).card * 6 * 3 + 1)^r * ((2*m+1)^(r+1) * 2^m) < 3^m) :
    t * (r+1) ≤ (incident C j).card * 6 := by
  let a := n - (2*m + t + 1)
  have hc : Fintype.card (Fin n) =
      Fintype.card (Option (Fin m ⊕ Fin t ⊕ Fin a ⊕ Fin m)) := by
    simp [a]; omega
  let e₀ := Fintype.equivOfCardEq hc
  let e : Layout n m t a := (Equiv.swap j (e₀.symm none)).trans e₀
  have ej : e.symm none = j := by simp [e]
  choose q hq using fun i : Fin t => weight_exists (d := a) (k := θ - 1 - i.val)
    (by unfold a; omega)
  rw [← ej] at hr ⊢
  exact edge_survivor () (fun i _ => q i) e hp ht htθ hq
    (by simp) (by simpa using hs) _ (fun _ hl h => (h hl).elim) hr

/-- The ternary inequality fails at every w above (2d+9)·(⌊log₂ n⌋+2), for size (n+2)ᵈ. -/
theorem margin_budget (hs : s ≤ (n+2)^d) (hw : (2*d+9) * (Nat.log 2 n + 2) < w)
    (hwn : 2*w ≤ n+1) : ¬ 2^w ≤ (1 + (2*s+1)^2) * (2*w+1)^7 := by
  let L := Nat.log 2 n + 2
  have hn : n+2 ≤ 2^L := by
    have H := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    unfold L
    rw [pow_succ]; omega
  have h4 : 4 ≤ 2^L := by
    have := Nat.one_le_two_pow (n := Nat.log 2 n)
    unfold L
    rw [pow_succ, pow_succ]; omega
  have he : 2*s+2 ≤ (2^L)^(d+1) := by
    have hp : 1 ≤ (n+2)^d := Nat.one_le_pow _ _ (by omega)
    calc 2*s+2 ≤ (n+2)^d * 4 := by omega
         _ ≤ (2^L)^d * 2^L := Nat.mul_le_mul (Nat.pow_le_pow_left hn _) h4
         _ = _ := (pow_succ _ _).symm
  have E : 1+(2*s+1)^2 ≤ ((2^L)^(d+1))^2 := by
    have := Nat.mul_le_mul he he
    nlinarith
  have hk : 2*w+1 ≤ 2^L := by omega
  rw [not_le]
  calc (1 + (2*s+1)^2) * (2*w+1)^7 ≤ ((2^L)^(d+1))^2 * (2^L)^7 := by gcongr
    _ = 2^(L*(2*d+9)) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ < 2^w := Nat.pow_lt_pow_right (by decide) (by unfold L; linarith)

/-- **Each input at a step.** Polynomial size and a step at θ ≤ ⌈n/2⌉, with the margin and θ
above (2d+9)·(⌊log₂ n⌋+2). Every input has at least min(θ, k)·k/6 incident gates with odd top weight,
k = ⌊n/(64(d+4)(⌊log₂ n⌋+2))⌋. -/
theorem step_per_input {C : Fin s → MOD6 n} {b : ZMod 6} {A : Set (ZMod 6)}
    (h : StepAt C b A θ w) (hs : s ≤ (n+2)^d)
    (hw : (2*d+9) * (Nat.log 2 n + 2) < w) (hwθ : (2*d+9) * (Nat.log 2 n + 2) < θ)
    (hθ : 2*θ ≤ n+1) (j : Fin n) :
    min θ (quota d n) * quota d n ≤ (incident C j).card * 6 := by
  by_cases hq : quota d n = 0
  · simp [hq]
  have ht : 0 < min θ (quota d n) := lt_min (by omega) (Nat.pos_of_ne_zero hq)
  have hbt : min θ (quota d n) * (64 * (d+4) * (Nat.log 2 n + 2)) ≤ n :=
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  obtain ⟨-,hn,h₃,-⟩ := budgets hs ht hbt (m := n/5) rfl
  obtain ⟨-,-,-,h₂⟩ := budgets hs (Nat.pos_of_ne_zero hq)
    (Nat.div_mul_le_self _ _) (m := n/5) rfl
  have edge := (h.mono (min_le_left w θ)).edge (min_le_right w θ)
    (margin_budget hs (lt_min hw hwθ) (by have := min_le_right w θ; omega))
  have hl : (incident C j).card ≤ s := (card_le_univ _).trans (by simp)
  have H := edge_incident edge j ht (min_le_left _ _) (by omega) h₃
    (r := quota d n) (lt_of_le_of_lt (by gcongr) h₂)
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) H

theorem incident_sum (C : Fin s → MOD6 n) : ∑ j, (incident C j).card ≤ inputWires C := by
  simp only [incident, inputWires, supp, card_filter]
  rw [sum_comm]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  split_ifs <;> simp_all

/-- Gates without wires move into the bias. The tested value is unchanged. -/
theorem prune (C : Fin s → MOD6 n) (b : ZMod 6) :
    ∃ (l : ℕ) (D : Fin l → MOD6 n) (b' : ZMod 6), (∀ x, top D b' x = top C b x) ∧
      l ≤ inputWires C ∧ inputWires D ≤ inputWires C := by
  let T := univ.filter (fun i => 0 < (supp (C i)).card)
  let D (l : Fin T.card) := C (T.equivFin.symm l)
  have E {K : Type} [AddCommMonoid K] (f : MOD6 n → K) :
      ∑ l, f (D l) = ∑ i ∈ T, f (C i) :=
    (Equiv.sum_comp T.equivFin.symm (fun i : T => f (C i))).trans
      (sum_attach T (fun i => f (C i)))
  have le : ∑ i ∈ T, (supp (C i)).card ≤ inputWires C :=
    sum_le_sum_of_subset (subset_univ T)
  refine ⟨_,D,(∑ i ∈ Tᶜ, (C i).eval (origin n)) + b,fun x => ?_,?_,
    (E (fun g => (supp g).card)).le.trans le⟩
  · have H : ∑ i ∈ Tᶜ, (C i).eval (origin n) = ∑ i ∈ Tᶜ, (C i).eval x := by
      apply sum_congr rfl; intro i hi
      have hz : supp (C i) = ∅ := by simpa [T] using hi
      have hw : (C i).wire = 0 := by
        funext j
        have hj : j ∉ supp (C i) := by simp [hz]
        simpa [supp] using hj
      simp [CC2.MOD6.eval, hw, dot]
    unfold top
    rw [E (fun g => g.eval x), H, ← add_assoc, sum_add_sum_compl]
  · refine le_trans ?_ le
    simpa using sum_le_sum (s := T) (fun i hi =>
      show 1 ≤ (supp (C i)).card from (mem_filter.mp hi).2)

/-- **Wires at a step**, at every size. -/
theorem step_wires {C : Fin s → MOD6 n} {b : ZMod 6} {A : Set (ZMod 6)}
    (h : StepAt C b A θ w) (hw : 15 * (Nat.log 2 n + 2) < w)
    (hwθ : 15 * (Nat.log 2 n + 2) < θ) (hθ : 2*θ ≤ n+1) :
    n * (min θ (quota 3 n) * quota 3 n) ≤ inputWires C * 6 := by
  obtain ⟨l, D, b', hD, hl, hW⟩ := prune C b
  have hstep : StepAt D b' A θ w :=
    ⟨fun x hx => by rw [hD]; exact h.acc x hx, fun x h1 h2 => by rw [hD]; exact h.rej x h1 h2⟩
  by_cases hs : l ≤ (n+2)^3
  · have H := sum_le_sum (s := univ) (fun j _ => step_per_input hstep hs hw hwθ hθ j)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul] at H
    exact H.trans (Nat.mul_le_mul_right _ ((incident_sum D).trans hW))
  · have h1 := quota_le 3 n
    have h2 : min θ (quota 3 n) ≤ n := (min_le_right _ _).trans h1
    have H : n * (min θ (quota 3 n) * quota 3 n) ≤ (n+2)^3 := by
      calc n * (min θ (quota 3 n) * quota 3 n) ≤ (n+2) * ((n+2) * (n+2)) := by gcongr <;> omega
        _ = (n+2)^3 := by ring
    omega

/-- **Gates at a step**, at every size. -/
theorem step_gates {C : Fin s → MOD6 n} {b : ZMod 6} {A : Set (ZMod 6)}
    (h : StepAt C b A θ w) (hw : 15 * (Nat.log 2 n + 2) < w)
    (hwθ : 15 * (Nat.log 2 n + 2) < θ) (hθ : 2*θ ≤ n+1) :
    min θ (quota 3 n) * quota 3 n ≤ s * 6 := by
  by_cases hn : n = 0
  · simp [hn, quota]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  have H : inputWires C ≤ n*s := by
    rw [mul_comm]
    simpa using sum_le_sum (s := univ) (fun i _ =>
      show (supp (C i)).card ≤ n from (card_le_univ _).trans (by simp))
  calc n * (min θ (quota 3 n) * quota 3 n) ≤ inputWires C * 6 := step_wires h hw hwθ hθ
    _ ≤ n * s * 6 := Nat.mul_le_mul_right _ H
    _ = n * (s * 6) := mul_assoc _ _ _

/-- The circuit on complemented inputs. -/
def dual (C : Fin s → MOD6 n) : Fin s → MOD6 n := fun i => subst (C i) fun j => Src.neg j

theorem top_dual (C : Fin s → MOD6 n) (b : ZMod 6) (x : Cube n) :
    top (dual C) b x = top C b (flipInput x) := by
  unfold top dual
  simp only [eval_subst]
  rfl

theorem dual_wire (C : Fin s → MOD6 n) (i : Fin s) (j : Fin n) :
    (dual C i).wire j = -(C i).wire j := by
  simp [dual, subst, Src.coef]

theorem incident_dual (C : Fin s → MOD6 n) (j : Fin n) : incident (dual C) j = incident C j := by
  ext l
  simp only [incident, mem_filter, mem_univ, true_and, dual_wire, neg_ne_zero]
  rfl

theorem inputWires_dual (C : Fin s → MOD6 n) : inputWires (dual C) = inputWires C := by
  unfold inputWires
  apply sum_congr rfl; intro i _
  congr 1
  ext j
  simp [supp, dual_wire]

theorem ones_flip (x : Cube n) : ones (flipInput x) + ones x = n := by
  unfold ones
  rw [← sum_add_distrib]
  have : ∀ j : Fin n, ((if flipInput x j = true then 1 else 0) + if x j = true then 1 else 0) = 1 := by
    intro j
    cases h : x j <;> simp [flipInput, h]
  simp [this]

/-- The circuit accepts exactly the inputs with at least θ true bits, through some output
test. -/
def ComputesTh (C : Fin s → MOD6 n) (θ : ℕ) :=
  ∃ (bias : ZMod 6) (accept : Set (ZMod 6)), ∀ x, top C bias x ∈ accept ↔ θ ≤ ones x

theorem ComputesTh.dual {C : Fin s → MOD6 n} (h : ComputesTh C θ) :
    ComputesTh (dual C) (n+1-θ) := by
  obtain ⟨b, A, hA⟩ := h
  refine ⟨b, Aᶜ, fun x => ?_⟩
  rw [Set.mem_compl_iff, top_dual, hA]
  have := ones_flip x
  omega

theorem ComputesTh.step {C : Fin s → MOD6 n} (h : ComputesTh C θ) :
    ∃ b A, StepAt C b A θ θ := by
  obtain ⟨b, A, hA⟩ := h
  exact ⟨b, A, fun x hx => (hA x).mpr hx, fun x hx _ => mt (hA x).mp (by omega)⟩

/-- **Every threshold, each input.** μ = min(θ, n+1−θ) is the distance of the threshold from
the trivial ends. -/
theorem threshold_per_input {C : Fin s → MOD6 n} (hc : ComputesTh C θ) (hs : s ≤ (n+2)^d)
    (hμ : (2*d+9) * (Nat.log 2 n + 2) < min θ (n+1-θ)) (j : Fin n) :
    min (min θ (n+1-θ)) (quota d n) * quota d n ≤ (incident C j).card * 6 := by
  rcases le_total θ (n+1-θ) with h | h
  · rw [min_eq_left h] at hμ ⊢
    obtain ⟨b, A, hA⟩ := hc.step
    exact step_per_input hA hs hμ hμ (by omega) j
  · rw [min_eq_right h] at hμ ⊢
    obtain ⟨b, A, hA⟩ := hc.dual.step
    rw [← incident_dual]
    exact step_per_input hA hs hμ hμ (by omega) j

/-- **Every threshold, wires.** -/
theorem threshold_wires {C : Fin s → MOD6 n} (hc : ComputesTh C θ)
    (hμ : 15 * (Nat.log 2 n + 2) < min θ (n+1-θ)) :
    n * (min (min θ (n+1-θ)) (quota 3 n) * quota 3 n) ≤ inputWires C * 6 := by
  rcases le_total θ (n+1-θ) with h | h
  · rw [min_eq_left h] at hμ ⊢
    obtain ⟨b, A, hA⟩ := hc.step
    exact step_wires hA hμ hμ (by omega)
  · rw [min_eq_right h] at hμ ⊢
    obtain ⟨b, A, hA⟩ := hc.dual.step
    rw [← inputWires_dual]
    exact step_wires hA hμ hμ (by omega)

/-- Gates for a threshold with μ above the margin. `threshold_gates` removes the hypothesis. -/
theorem threshold_gates_margin {C : Fin s → MOD6 n} (hc : ComputesTh C θ)
    (hμ : 15 * (Nat.log 2 n + 2) < min θ (n+1-θ)) :
    min (min θ (n+1-θ)) (quota 3 n) * quota 3 n ≤ s * 6 := by
  rcases le_total θ (n+1-θ) with h | h
  · rw [min_eq_left h] at hμ ⊢
    obtain ⟨b, A, hA⟩ := hc.step
    exact step_gates hA hμ hμ (by omega)
  · rw [min_eq_right h] at hμ ⊢
    obtain ⟨b, A, hA⟩ := hc.dual.step
    exact step_gates hA hμ hμ (by omega)

/-- The circuit after a substitution of constants, switches and negated switches. -/
def project (C : Fin s → MOD6 n) (σ : Fin n → Src k) : Fin s → MOD6 k := fun i => subst (C i) σ

theorem top_project (C : Fin s → MOD6 n) (σ : Fin n → Src k) (b : ZMod 6) (y : Cube k) :
    top (project C σ) b y = top C b (sub σ y) := by
  unfold top project
  simp only [eval_subst]

/-- The switch that an input reads, if any. -/
def switchOf : Src k → Option (Fin k)
  | .const _ => none
  | .pos u => some u
  | .neg u => some u

theorem coef_ne {σ : Src k} {u : Fin k} {v : ZMod 6} (h : σ.coef u v ≠ 0) :
    switchOf σ = some u ∧ v ≠ 0 := by
  cases σ with
  | const c => simp [Src.coef] at h
  | pos u' =>
    by_cases e : u' = u
    · subst e; simpa [Src.coef, switchOf] using h
    · simp [Src.coef, e] at h
  | neg u' =>
    by_cases e : u' = u
    · subst e; simpa [Src.coef, switchOf] using h
    · simp [Src.coef, e] at h

/-- A substitution does not add wires: distinct switches are read through distinct inputs. -/
theorem supp_subst (g : MOD6 n) (σ : Fin n → Src k) :
    (supp (subst g σ)).card ≤ (supp g).card := by
  have H : (supp (subst g σ)).image some ⊆ (supp g).image fun j => switchOf (σ j) := by
    intro o ho
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ho
    have hne : ∑ j, (σ j).coef u (g.wire j) ≠ 0 := by simpa [supp, subst] using hu
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨h1, h2⟩ := coef_ne hj
    exact mem_image.mpr ⟨j, by simp [supp, h2], h1⟩
  calc (supp (subst g σ)).card = ((supp (subst g σ)).image some).card :=
        (card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ ((supp g).image fun j => switchOf (σ j)).card := card_le_card H
    _ ≤ (supp g).card := card_image_le

theorem inputWires_project (C : Fin s → MOD6 n) (σ : Fin n → Src k) :
    inputWires (project C σ) ≤ inputWires C :=
  sum_le_sum fun i _ => supp_subst (C i) σ

/-- The circuit computes the Boolean function f through some output test. -/
def ComputesFn (C : Fin s → MOD6 n) (f : Cube n → Prop) :=
  ∃ (bias : ZMod 6) (accept : Set (ZMod 6)), ∀ x, top C bias x ∈ accept ↔ f x

theorem ComputesFn.not {C : Fin s → MOD6 n} {f : Cube n → Prop} (h : ComputesFn C f) :
    ComputesFn C fun x => ¬ f x := by
  obtain ⟨b, A, hA⟩ := h
  exact ⟨b, Aᶜ, fun x => by rw [Set.mem_compl_iff, hA]⟩

theorem ComputesFn.project {C : Fin s → MOD6 n} {f : Cube n → Prop} (h : ComputesFn C f)
    (σ : Fin n → Src k) : ComputesFn (project C σ) fun y => f (sub σ y) := by
  obtain ⟨b, A, hA⟩ := h
  exact ⟨b, A, fun y => by rw [top_project, hA]⟩

/-- A Boolean function with a step at θ and a rejecting margin of thickness w. -/
def StepFn (g : Cube k → Prop) (θ w : ℕ) : Prop :=
  (∀ y, θ ≤ ones y → g y) ∧ ∀ y, ones y < θ → θ ≤ ones y + w → ¬ g y

theorem ComputesFn.step {C : Fin s → MOD6 n} {f : Cube n → Prop} (h : ComputesFn C f)
    (hf : StepFn f θ w) : ∃ b A, StepAt C b A θ w := by
  obtain ⟨b, A, hA⟩ := h
  exact ⟨b, A, fun x hx => (hA x).mpr (hf.1 x hx), fun x h1 h2 => mt (hA x).mp (hf.2 x h1 h2)⟩

/-- **Gates for every function with a step as a projection.** Let the circuit compute f on n
inputs with s gates, and let a substitution σ of constants, switches and negated switches into
k switches turn f into a function with a step at θ ≤ ⌈k/2⌉ and a rejecting margin above
15(⌊log₂ k⌋+2). Then min(θ, q)·q ≤ 6s with q = ⌊k/(448(⌊log₂ k⌋+2))⌋. -/
theorem project_gates {C : Fin s → MOD6 n} {f : Cube n → Prop} (hc : ComputesFn C f)
    (σ : Fin n → Src k) (hσ : StepFn (fun y => f (sub σ y)) θ w)
    (hw : 15 * (Nat.log 2 k + 2) < w) (hwθ : 15 * (Nat.log 2 k + 2) < θ) (hθ : 2*θ ≤ k+1) :
    min θ (quota 3 k) * quota 3 k ≤ s * 6 := by
  obtain ⟨b, A, hA⟩ := (hc.project σ).step hσ
  exact step_gates hA hw hwθ hθ

/-- **Wires for every function with a step as a projection.** -/
theorem project_wires {C : Fin s → MOD6 n} {f : Cube n → Prop} (hc : ComputesFn C f)
    (σ : Fin n → Src k) (hσ : StepFn (fun y => f (sub σ y)) θ w)
    (hw : 15 * (Nat.log 2 k + 2) < w) (hwθ : 15 * (Nat.log 2 k + 2) < θ) (hθ : 2*θ ≤ k+1) :
    k * (min θ (quota 3 k) * quota 3 k) ≤ inputWires C * 6 := by
  obtain ⟨b, A, hA⟩ := (hc.project σ).step hσ
  exact (step_wires hA hw hwθ hθ).trans (Nat.mul_le_mul_right _ (inputWires_project C σ))

theorem ComputesFn.dual {C : Fin s → MOD6 n} {f : Cube n → Prop} (h : ComputesFn C f) :
    ComputesFn (dual C) fun x => f (flipInput x) := by
  obtain ⟨b, A, hA⟩ := h
  exact ⟨b, A, fun x => by rw [top_dual, hA]⟩

/-- Each switch feeds c inputs, a inputs are true and the others false. -/
def windowSrc (k c a r : ℕ) : (Fin k × Fin c) ⊕ Fin a ⊕ Fin r → Src k
  | .inl i => .pos i.1
  | .inr (.inl _) => .const true
  | .inr (.inr _) => .const false

/-- Tie the inputs in k groups of c, fix a inputs to true and the others to false. -/
theorem exists_window (k c a : ℕ) (h : c * k + a ≤ n) :
    ∃ σ : Fin n → Src k, ∀ y, ones (sub σ y) = c * ones y + a := by
  have hc : Fintype.card (Fin n) =
      Fintype.card ((Fin k × Fin c) ⊕ Fin a ⊕ Fin (n - (c * k + a))) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [mul_comm k c]; omega
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun j => windowSrc k c a _ (e j), fun y => ?_⟩
  unfold ones
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_sum_type, sub, Equiv.apply_symm_apply, windowSrc, Src.val,
    Fintype.sum_prod_type]
  rw [mul_sum]
  congr 1
  · apply sum_congr rfl
    intro x _
    by_cases hx : y x = true <;> simp [hx]
  · simp

/-- **Symmetric functions with a long run next to a short opposite run.** Let the circuit
compute a symmetric function with weight profile g. Along the progression T + c·i suppose g has
the value v for 0 ≤ i ≤ U and the opposite value for −w ≤ i ≤ −1, where the margin w is above
15(⌊log₂ k⌋+2) with k = θ + U, and θ ≤ U + 1 counts further steps c·θ ≤ T below T. Nothing is
assumed about other weights. Then min(θ, q)·q ≤ 6s and k·min(θ, q)·q ≤ 6W with
q = ⌊k/(448(⌊log₂ k⌋+2))⌋. The case c = 1 is a run of U + 1 consecutive weights. -/
theorem symmetric_run {C : Fin s → MOD6 n} {g : ℕ → Prop} (hc : ComputesFn C fun x => g (ones x))
    {T U c : ℕ} (v : Prop) (hn : T + c * U ≤ n) (hθT : c * θ ≤ T) (hθU : θ ≤ U + 1)
    (hrun : ∀ i, i ≤ U → (g (T + c * i) ↔ v))
    (hmar : ∀ i, 1 ≤ i → i ≤ w → (g (T - c * i) ↔ ¬ v))
    (hw : 15 * (Nat.log 2 (θ + U) + 2) < w) (hwθ : w ≤ θ) :
    min θ (quota 3 (θ + U)) * quota 3 (θ + U) ≤ s * 6 ∧
    (θ + U) * (min θ (quota 3 (θ + U)) * quota 3 (θ + U)) ≤ inputWires C * 6 := by
  obtain ⟨σ, hσ⟩ := exists_window (n := n) (θ + U) c (T - c * θ) (by rw [mul_add]; omega)
  have key (f : Cube n → Prop) (hf : ComputesFn C f)
      (h1 : ∀ x i, i ≤ U → ones x = T + c * i → f x)
      (h2 : ∀ x i, 1 ≤ i → i ≤ w → ones x = T - c * i → ¬ f x) :
      min θ (quota 3 (θ + U)) * quota 3 (θ + U) ≤ s * 6 ∧
      (θ + U) * (min θ (quota 3 (θ + U)) * quota 3 (θ + U)) ≤ inputWires C * 6 := by
    have hstep : StepFn (fun y => f (sub σ y)) θ w := by
      refine ⟨fun y hy => h1 _ (ones y - θ) ?_ ?_, fun y hy hy' => h2 _ (θ - ones y) ?_ ?_ ?_⟩
      · have := ones_le y; omega
      · rw [hσ, Nat.mul_sub]
        have := Nat.mul_le_mul_left c hy
        omega
      · omega
      · omega
      · rw [hσ, Nat.mul_sub]
        have := Nat.mul_le_mul_left c hy.le
        omega
    exact ⟨project_gates hf σ hstep hw (hw.trans_le hwθ) (by omega),
      project_wires hf σ hstep hw (hw.trans_le hwθ) (by omega)⟩
  by_cases hv : v
  · exact key _ hc (fun x i hi e => by rw [e]; exact (hrun i hi).mpr hv)
      (fun x i h1 h2 e hg => by rw [e] at hg; exact (hmar i h1 h2).mp hg hv)
  · exact key _ hc.not (fun x i hi e hg => by rw [e] at hg; exact hv ((hrun i hi).mp hg))
      (fun x i h1 h2 e hg => by rw [e] at hg; exact hg ((hmar i h1 h2).mpr hv))

/-- **A long run below a short opposite run.** The mirror image of `symmetric_run` under
complementing the inputs: g has the value v at T − c·i for 0 ≤ i ≤ U and the opposite value at
T + c·i for 1 ≤ i ≤ w. -/
theorem symmetric_run_below {C : Fin s → MOD6 n} {g : ℕ → Prop}
    (hc : ComputesFn C fun x => g (ones x)) {T U c : ℕ} (v : Prop)
    (hU : c * U ≤ T) (hθT : T + c * θ ≤ n) (hθU : θ ≤ U + 1)
    (hrun : ∀ i, i ≤ U → (g (T - c * i) ↔ v))
    (hmar : ∀ i, 1 ≤ i → i ≤ w → (g (T + c * i) ↔ ¬ v))
    (hw : 15 * (Nat.log 2 (θ + U) + 2) < w) (hwθ : w ≤ θ) :
    min θ (quota 3 (θ + U)) * quota 3 (θ + U) ≤ s * 6 ∧
    (θ + U) * (min θ (quota 3 (θ + U)) * quota 3 (θ + U)) ≤ inputWires C * 6 := by
  have hd : ComputesFn (dual C) fun x => g (n - ones x) := by
    obtain ⟨b, A, hA⟩ := hc.dual
    refine ⟨b, A, fun x => (hA x).trans ?_⟩
    have e : ones (flipInput x) = n - ones x := by have := ones_flip x; omega
    show g (ones (flipInput x)) ↔ g (n - ones x)
    rw [e]
  have H := symmetric_run (g := fun u => g (n - u)) hd (T := n - T) (U := U) (c := c) v
    (by omega) (by omega) hθU
    (fun i hi => by
      have := Nat.mul_le_mul_left c hi
      show g (n - (n - T + c * i)) ↔ v
      rw [show n - (n - T + c * i) = T - c * i by omega]
      exact hrun i hi)
    (fun i h1 h2 => by
      have := Nat.mul_le_mul_left c (h2.trans hwθ)
      show g (n - (n - T - c * i)) ↔ ¬ v
      rw [show n - (n - T - c * i) = T + c * i by omega]
      exact hmar i h1 h2) hw hwθ
  rwa [inputWires_dual] at H

/-- **Majority XOR Parity** on 4k inputs. Its weight profile has no run longer than two, but
along the even weights it is a threshold: tie the inputs in pairs. -/
theorem majority_xor_parity {C : Fin s → MOD6 (4*k)}
    (hc : ComputesFn C fun x => Xor' (2*k ≤ ones x) (Odd (ones x)))
    (hk : 15 * (Nat.log 2 (2*k) + 2) < k) :
    min k (quota 3 (2*k)) * quota 3 (2*k) ≤ s * 6 ∧
    2*k * (min k (quota 3 (2*k)) * quota 3 (2*k)) ≤ inputWires C * 6 := by
  have h1 : ∀ i, i ≤ k → (Xor' (2*k ≤ 2*k + 2*i) (Odd (2*k + 2*i)) ↔ True) := by
    intro i _
    have h : ¬ Odd (2*k + 2*i) := by rw [Nat.not_odd_iff_even]; exact ⟨k + i, by ring⟩
    simp [Xor', h]
  have h2 : ∀ i, 1 ≤ i → i ≤ k → (Xor' (2*k ≤ 2*k - 2*i) (Odd (2*k - 2*i)) ↔ ¬ True) := by
    intro i hi hik
    have h : ¬ Odd (2*k - 2*i) := by
      rw [Nat.not_odd_iff_even]; exact ⟨k - i, by omega⟩
    have h' : ¬ 2*k ≤ 2*k - 2*i := by omega
    simp [Xor', h, h']
  have H := symmetric_run (g := fun v => Xor' (2*k ≤ v) (Odd v)) hc (T := 2*k) (U := k) (c := 2)
    (θ := k) (w := k) True (by omega) (by omega) (by omega) h1 h2
    (by rw [← two_mul]; exact hk) le_rfl
  rwa [← two_mul] at H

/-- A threshold contains AND on θ inputs: fix the other inputs to false. -/
theorem ComputesTh.and {C : Fin s → MOD6 n} (h : ComputesTh C θ) (hθ : θ ≤ n) :
    ∃ D : Fin s → MOD6 θ, ComputesAND D := by
  obtain ⟨σ, hσ⟩ := exists_window (n := n) θ 1 0 (by omega)
  obtain ⟨b, A, hA⟩ := h
  refine ⟨project C σ, b, A, fun y => ?_⟩
  show top (project C σ) b y ∈ A ↔ _
  rw [top_project, hA, hσ, ← ones_eq_iff]
  have := ones_le y
  omega

/-- **Every threshold, gates.** For every θ and n, every depth-two MOD6 circuit for the threshold
θ on n inputs has at least min(μ, q)·q/6 gates, with μ = min(θ, n+1−θ) and
q = ⌊n/(448(⌊log₂ n⌋+2))⌋. Majority is μ = ⌈n/2⌉. Above the margin 15(⌊log₂ n⌋+2) this is
`threshold_gates_margin`. Below it the claim is 6s ≥ X with X < n/29, and the threshold contains AND
on at least ⌈n/2⌉ inputs, for which `Direct.Secant.power` gives more. -/
theorem threshold_gates {C : Fin s → MOD6 n} (hc : ComputesTh C θ) :
    min (min θ (n+1-θ)) (quota 3 n) * quota 3 n ≤ s * 6 := by
  by_cases hμ : 15 * (Nat.log 2 n + 2) < min θ (n+1-θ)
  · exact threshold_gates_margin hc hμ
  by_cases hq : quota 3 n = 0
  · simp [hq]
  by_cases h0 : min θ (n+1-θ) = 0
  · simp [h0]
  have hk : ∃ k, n + 1 ≤ 2*k ∧ ∃ D : Fin s → MOD6 k, ComputesAND D := by
    rcases le_total θ (n+1-θ) with h | h
    · rw [min_eq_left h] at h0
      exact ⟨n+1-θ, by omega, hc.dual.and (by omega)⟩
    · rw [min_eq_right h] at h0
      exact ⟨θ, by omega, hc.and (by omega)⟩
  obtain ⟨k, hk, D, hD⟩ := hk
  have hL : quota 3 n * (64 * (3+4) * (Nat.log 2 n + 2)) ≤ n := Nat.div_mul_le_self _ _
  have hq1 : 1 ≤ quota 3 n := Nat.pos_of_ne_zero hq
  have h1 : 448 * (Nat.log 2 n + 2) ≤ n := le_trans (by nlinarith) hL
  have h9 : 9 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hX : 448 * (min (min θ (n+1-θ)) (quota 3 n) * quota 3 n) ≤ 15 * n := by
    have hm : min (min θ (n+1-θ)) (quota 3 n) ≤ 15 * (Nat.log 2 n + 2) :=
      (min_le_left _ _).trans (not_lt.mp hμ)
    calc 448 * (min (min θ (n+1-θ)) (quota 3 n) * quota 3 n)
        ≤ 448 * (15 * (Nat.log 2 n + 2) * quota 3 n) := by gcongr
      _ = 15 * (quota 3 n * (64 * (3+4) * (Nat.log 2 n + 2))) := by ring
      _ ≤ 15 * n := Nat.mul_le_mul_left _ hL
  by_contra hn
  have h2 : 2048 * s ≤ 23 * k := by omega
  have h3 : (2048 * s)^2 ≤ (23 * k)^2 := Nat.pow_le_pow_left h2 2
  have h4 : (23 * k)^2 ≤ k^3 := by
    calc (23 * k)^2 = 529 * (k * k) := by ring
      _ ≤ k * (k * k) := Nat.mul_le_mul_right _ (by omega)
      _ = k^3 := by ring
  exact absurd (Direct.Secant.power D (by omega) hD) (not_lt.mpr (h3.trans h4))
end CC2.Problems.Majority.Direct
end
