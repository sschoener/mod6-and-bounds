import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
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
import CC2.CompositeChannels
import CC2.CompositeGrowth
import CC2.Cover
import CC2.Degree
import CC2.GateBound
import CC2.Intervals
import CC2.Model
import CC2.ModuliGrowth
import CC2.ModuliZeros
import CC2.Switch
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
open CC2.GateBound CC2.GateBound.Growth.Intervals
variable {μ ρ n m t w s a a₂ k l d N c e S S₂ d₁ d₂ : ℕ} {K : Type} [Field K] [Fintype Kˣ]

/-- The values of all rows at a point. -/
def reading (W : Fin s → Fin n → ZMod μ) (x : Cube n) : Fin s → ZMod μ := fun i => dot (W i) x

/-- A condition on row values with a small expansion along every affine family of forms. -/
def Spread (S d₁ : ℕ) (Ψ : (Fin s → ZMod μ) → K) : Prop :=
  ∀ (z : Fin s → ZMod μ) (w : ℕ) (V : Fin s → Fin w → ZMod μ),
    Expansion S d₁ (fun y : Cube w => Ψ (fun i => z i + dot (V i) y))

omit [Field K] [Fintype Kˣ] in
theorem reading_origin (W : Fin s → Fin n → ZMod μ) : reading W (origin n) = fun _ => 0 := by
  funext i; simp [reading, dot, origin]

omit [Field K] [Fintype Kˣ] in
theorem reading_append (W : Fin s → Fin (m+n) → ZMod μ) (x : Cube m) (y : Cube n) :
    reading W (Fin.append x y) =
      fun i => dot (W i ∘ Fin.castAdd n) x + dot (W i ∘ Fin.natAdd m) y := by
  funext i; simp [reading, dot, Fin.sum_univ_add]

omit [Field K] [Fintype Kˣ] in
theorem reading_prefix (W : Fin s → Fin (m+n) → ZMod μ) (x : Cube m) :
    reading W (Fin.append x (origin n)) = reading (fun i => W i ∘ Fin.castAdd n) x := by
  funext i; simp [reading, dot, Fin.sum_univ_add, origin]

omit [Fintype Kˣ] in
theorem append_expansion {Ψ : (Fin s → ZMod μ) → K} (hΨ : Spread S d₁ Ψ)
    (W : Fin s → Fin (m+n) → ZMod μ) (x : Cube m) {f : Cube w → Cube n} (hf : Tied f) :
    Expansion S d₁ (fun y => Ψ (reading W (Fin.append x (f y)))) := by
  choose D hD using fun i => tied_linear hf (W i ∘ Fin.natAdd m)
  have h := hΨ (fun i => dot (W i ∘ Fin.castAdd n) x) w D
  have he : (fun y => Ψ (reading W (Fin.append x (f y)))) =
      fun y : Cube w => Ψ (fun i => dot (W i ∘ Fin.castAdd n) x + dot (D i) y) := by
    funext y
    rw [reading_append]
    simp only [hD]
  rw [he]; exact h

/-- The coefficients of a form on one block. -/
def piece {R : Type} (b : Fin (t*N) → R) (j : Fin t) (l : Fin N) : R := b (finProdFinEquiv (j,l))

/-- `blocks_zero` for forms over a commutative ring. -/
theorem blocks_null {R : Type} [CommRing R] (b : Fin (t*N) → R) (y : Cube N)
    (h : ∀ j, dot (piece b j) y = 0) (u : Cube t) :
    dot b ((blocks t N).send y u) = 0 := by
  unfold dot
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro j _
  have key (l : Fin N) : (blocks t N).send y u (finProdFinEquiv (j,l)) = (u j && y l) := by
    change (u (finProdFinEquiv.symm (finProdFinEquiv (j,l))).1 &&
      y (finProdFinEquiv.symm (finProdFinEquiv (j,l))).2) = _
    rw [Equiv.symm_apply_apply]
  cases hj : u j
  · simp [key,hj]
  · simpa [key,hj,piece,dot] using h j

/-- Width of a round with 2ʲ old settings and d blocks. The weight e of one condition is at
least c·a + d₁. -/
def roundWidth (c e d j : ℕ) := 2*c*(e*(2^j*(d*d)))+1

def used (c e d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => used c e d k + d*roundWidth c e d k

def runWidth (c e d t b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => runWidth c e d t b k + d*roundWidth c e d (t+k)

theorem runWidth_eq (c e d t b k : ℕ) :
    runWidth c e d t b k + used c e d t = b + used c e d (t+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,runWidth,used]
    omega

theorem continueFrom [NeZero ρ] (hc : Fintype.card Kˣ = c) (he : c*a+d₁ ≤ e) (hd : 2 ≤ d)
    (t b k : ℕ) {R : ℕ}
    (W : Fin s → Fin (runWidth c e d t b k) → ZMod μ)
    (E : Fin s → Fin (runWidth c e d t b k) → ZMod ρ)
    (Ψ : (Fin s → ZMod μ) → K) (hΨ : Spread S d₁ Ψ) (hs : S ≤ 2^a)
    (start : ∀ le : b ≤ runWidth c e d t b k,
      ∃ f : Cube t → Cube b, Face f ∧
        (∀ x, Ψ (reading (fun i => W i ∘ Fin.castLE le) (f x)) ≠ 0) ∧
        (∑ i, cost N d (E i ∘ Fin.castLE le) f) ≤ R) :
    ∃ f : Cube (t+k) → Cube (runWidth c e d t b k), Face f ∧
      (∀ x, Ψ (reading W (f x)) ≠ 0) ∧
      (ρ*d)^k * (∑ i, cost N d (E i) f) ≤ ((ρ-1)*d+ρ)^k * R := by
  induction k with
  | zero =>
    obtain ⟨f,hf,hq,hcost⟩ := start le_rfl
    refine ⟨f,hf,hq,?_⟩
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact hcost
  | succ k ih =>
    let w := roundWidth c e d (t+k)
    let m := runWidth c e d t b k
    let L (i) := E i ∘ Fin.castAdd (d*w)
    obtain ⟨f,hf,hq,hcost⟩ := ih (fun i => W i ∘ Fin.castAdd (d*w)) L
      (fun le => start (le.trans (Nat.le_add_right _ _)))
    let F (z : Cube (t+k) × (Fin d × Fin d)) (y : Cube w) : K :=
      Ψ (reading W (Fin.append (f z.1) ((blocks d w).send y (interval z.2))))
    have h0 (z) : F z (origin w) ≠ 0 := by
      unfold F; rw [(blocks d w).zero,reading_prefix]; exact hq _
    have hcard : Fintype.card (Cube (t+k) × (Fin d × Fin d)) = 2^(t+k)*(d*d) := by
      simp [Cube,Fintype.card_fun]
    have hw' : 2*c*((c*a+d₁)*Fintype.card (Cube (t+k) × (Fin d × Fin d)) +
        (c*0+0)*Fintype.card (Fin 0)) < w := by
      rw [hcard]
      have h1 : (c*a+d₁)*(2^(t+k)*(d*d)) ≤ e*(2^(t+k)*(d*d)) := Nat.mul_le_mul_right _ he
      have h2 := Nat.mul_le_mul_left (2*c) h1
      simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Fintype.card_fin]
      exact Nat.lt_succ_of_le h2
    obtain ⟨y,hy,hu,_⟩ := nonvanishing hc F h0 (fun z =>
      append_expansion hΨ W (f z.1) (blocks_right (interval z.2)))
      (fun _ : Fin 0 => (1 : Cube w → K)) (fun j => j.elim0) (S₂ := 1) (d₂ := 0)
      (fun j => j.elim0) hs (a₂ := 0) le_rfl hw'
    have hy' := Face.copies hy d
    choose D hD using fun i => tied_linear hy'.tied (E i ∘ Fin.natAdd m)
    obtain ⟨p,hne,hsel⟩ := select_mod D (fun i => cost N d (L i) f) hd
    let u := interval p
    let g := (blocks d w).send y ∘ toggle u
    have hg : Face g := hy'.comp (toggle_face hne)
    refine ⟨joinMask (k := t+k) (l := 1) f g,hf.join hg,?_,?_⟩
    · intro x
      let v0 : Cube (t+k) := fun i => x (Fin.castAdd 1 i)
      let bit : Cube 1 := fun i => x (Fin.natAdd (t+k) i)
      change Ψ (reading W (Fin.append (f v0) ((blocks d w).send y (toggle u bit)))) ≠ 0
      unfold toggle
      split
      · exact hu (v0,p)
      rw [(blocks d w).off,reading_prefix]
      exact hq _
    have eq : toggle u (single 0) = u := by simp [toggle,single]
    have ed (i) : dot (E i ∘ Fin.natAdd (runWidth c e d t b k)) (g (single 0)) = dot (D i) u := by
      unfold g
      rw [Function.comp_apply,eq]
      exact hD i u
    have hh : (∑ i, cost N d (E i) (joinMask f g)) ≤
        ∑ i, Composite.price d (cost N d (L i) f) (dot (D i) u) := by
      apply sum_le_sum
      intro i _
      rw [← ed]
      exact cost_join (by omega) (E i) hf hg
    rw [pow_succ,pow_succ',mul_assoc]
    apply le_trans (Nat.mul_le_mul_left ((ρ*d)^k)
      (le_trans (Nat.mul_le_mul_left (ρ*d) hh) hsel))
    rw [mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul_left ((ρ-1)*d+ρ) hcost

theorem grow [NeZero ρ] (hc : Fintype.card Kˣ = c) (he : c*a+d₁ ≤ e) (hd : 2 ≤ d) (k : ℕ)
    (W : Fin s → Fin (used c e d k) → ZMod μ) (E : Fin s → Fin (used c e d k) → ZMod ρ)
    (Ψ : (Fin s → ZMod μ) → K) (hΨ : Spread S d₁ Ψ)
    (hz : Ψ (reading W (origin _)) ≠ 0) (hs : S ≤ 2^a) :
    ∃ f : Cube k → Cube (used c e d k), Face f ∧ (∀ x, Ψ (reading W (f x)) ≠ 0) ∧
      (ρ*d)^k * (∑ i, cost N d (E i) f) ≤ ((ρ-1)*d+ρ)^k * (s*d^(N-1)) := by
  have eq : used c e d k = runWidth c e d 0 (used c e d 0) k := by
    have := runWidth_eq c e d 0 (used c e d 0) k
    rw [zero_add] at this
    omega
  revert W E
  rw [eq]
  intro W E hz
  have h := continueFrom (N := N) hc he hd 0 (used c e d 0) k (R := s*d^(N-1)) W E Ψ hΨ hs
  rw [zero_add] at h
  apply h
  intro le
  refine ⟨id,⟨fun i => Fin.elim0 i,fun _ h => h⟩,fun x => ?_,?_⟩
  · rw [Subsingleton.elim x (origin 0)]
    rw [reading_origin] at hz
    have h0 : reading (fun i => W i ∘ Fin.castLE le) (id (origin 0)) = fun _ => 0 := by
      funext i
      unfold reading dot
      exact Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
    rw [h0]; exact hz
  apply le_trans (sum_le_card_nsmul _ _ (d^(N-1)) ?_) (by simp)
  intro i _
  exact cost_le (by omega) _ _

/-- N final blocks on which every listed row is silent modulo ρ. -/
theorem extend_box (hc : Fintype.card Kˣ = c) (π : ZMod μ →+* ZMod ρ)
    (W : Fin s → Fin (m+N*w) → ZMod μ) (Ψ : (Fin s → ZMod μ) → K) (hΨ : Spread S d₁ Ψ)
    (check : ∀ b : Fin w → ZMod μ,
      Expansion S₂ d₂ (fun y : Cube w => if π (dot b y) = 0 then (1:K) else 0))
    (f : Cube t → Cube m)
    (hz : ∀ x, Ψ (reading W (Fin.append (f x) (origin (N*w)))) ≠ 0)
    (R : Finset (Fin s)) (hs : S ≤ 2^a) (hs₂ : S₂ ≤ 2^a₂)
    (hw : 2*c*((c*a+d₁)*(2^t*2^N) + (c*a₂+d₂)*(N*R.card)) < w) :
    ∃ g : Cube N → Cube (N*w), Face g ∧
      (∀ x u, Ψ (reading W (Fin.append (f x) (g u))) ≠ 0) ∧
      ∀ i ∈ R, ∀ u, dot (fun j => π (W i (Fin.natAdd m j))) (g u) = 0 := by
  let F (z : Cube t × Cube N) (y : Cube w) : K :=
    Ψ (reading W (Fin.append (f z.1) ((blocks N w).send y z.2)))
  have h0 (z) : F z (origin w) ≠ 0 := by unfold F; rw [(blocks N w).zero]; exact hz _
  let G (z : Fin N × R) (y : Cube w) : K :=
    if π (dot (piece (W z.2.val ∘ Fin.natAdd m) z.1) y) = 0 then 1 else 0
  have g0 (z) : G z (origin w) ≠ 0 := by
    have hd0 : dot (piece (W z.2.val ∘ Fin.natAdd m) z.1) (origin w) = 0 := by
      simp [dot,origin]
    simp [G,hd0]
  have hcard : Fintype.card (Cube t × Cube N) = 2^t*2^N := by simp [Cube,Fintype.card_fun]
  have hcard' : Fintype.card (Fin N × R) = N*R.card := by simp
  obtain ⟨y,hy,hq,hb⟩ := nonvanishing hc F h0 (fun z =>
    append_expansion hΨ W (f z.1) (blocks_right z.2)) G g0 (fun z => check _) hs hs₂
    (by rw [hcard,hcard']; exact hw)
  refine ⟨_,Face.copies hy N,fun x u => hq (x,u),?_⟩
  intro i hi u
  apply blocks_null
  intro j
  have hne := hb (j,⟨i,hi⟩)
  have hz0 : π (dot (piece (W i ∘ Fin.natAdd m) j) y) = 0 := by
    by_contra hn
    exact hne (by simp [G,hn])
  rw [← hz0, ← Composite.dot_hom]
  rfl

/-- **Finishing.** After k rounds and N final blocks every row has N silent switches. -/
theorem finish [NeZero ρ] (hc : Fintype.card Kˣ = c) (he : c*a+d₁ ≤ e) (hd : 2 ≤ d) {z : ℕ}
    (π : ZMod μ →+* ZMod ρ) (W : Fin s → Fin (used c e d k + N*z) → ZMod μ)
    (Ψ : (Fin s → ZMod μ) → K) (hΨ : Spread S d₁ Ψ)
    (check : ∀ b : Fin z → ZMod μ,
      Expansion S₂ d₂ (fun y : Cube z => if π (dot b y) = 0 then (1:K) else 0))
    (hz : Ψ (reading W (origin _)) ≠ 0) (hs : S ≤ 2^a) (hs₂ : S₂ ≤ 2^a₂)
    (hr : ∀ b : ℕ, (ρ*d)^k*b ≤ ((ρ-1)*d+ρ)^k*(s*d^(N-1)) →
      2*c*((c*a+d₁)*(2^k*2^N) + (c*a₂+d₂)*(N*b)) < z) :
    ∃ f : Cube (k+N) → Cube (used c e d k + N*z), Face f ∧
      (∀ x, Ψ (reading W (f x)) ≠ 0) ∧ ∀ i, N ≤ silent (fun j => π (W i j)) f := by
  let E (i : Fin s) : Fin (used c e d k + N*z) → ZMod ρ := fun j => π (W i j)
  let L (i : Fin s) := E i ∘ Fin.castAdd (N*z)
  have hz' : Ψ (reading (fun i => W i ∘ Fin.castAdd (N*z)) (origin _)) ≠ 0 := by
    rw [reading_origin] at hz ⊢; exact hz
  obtain ⟨f,hf,hq,hcost⟩ := grow (N := N) hc he hd k (fun i => W i ∘ Fin.castAdd (N*z)) L Ψ hΨ
    hz' hs
  let R := univ.filter (fun i => ¬ N ≤ silent (L i) f)
  have hrem := remaining (N := N) (d := d) (by omega) L f
  have hb := hr R.card ((Nat.mul_le_mul_left _ hrem).trans hcost)
  obtain ⟨g,hg,ho,hv⟩ := extend_box hc π W Ψ hΨ check f
    (fun x => by rw [reading_prefix]; exact hq x) R hs hs₂ hb
  refine ⟨joinMask f g,hf.join hg,fun x => ho _ _,?_⟩
  intro i
  change N ≤ silent (E i) (joinMask f g)
  rw [silent_join (E i) hf.tied hg.tied]
  by_cases hi : i ∈ R
  · have hall : ∀ j : Fin N, dot (E i ∘ Fin.natAdd (used c e d k)) (g (single j)) = 0 :=
      fun j => hv i hi _
    have hN : silent (E i ∘ Fin.natAdd (used c e d k)) g = N := by
      unfold silent
      rw [card_filter]
      simp [hall]
    omega
  · have hi' : N ≤ silent (L i) f := by simpa [R] using hi
    exact hi'.trans (Nat.le_add_right _ _)
end CC2.Moduli
end
