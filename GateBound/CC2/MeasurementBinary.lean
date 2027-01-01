import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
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
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import CC2.Active
import CC2.Circuit
import CC2.CompositeChannels
import CC2.CompositeZeros
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.GateBound
import CC2.Goal
import CC2.Lookup
import CC2.Model
import CC2.ModuliGrowth
import CC2.ModuliPower
import CC2.ModuliRounds
import CC2.ModuliSuperlinear
import CC2.Subexp
import CC2.Tied
open Finset
open scoped Classical
noncomputable section
namespace CC2.MeasurementBinary
open Moduli GateBound GateBound.Growth.Intervals
variable {n s a t k d e r N : ℕ}

def total {K : Type} [AddCommMonoid K] (A : Fin s → Fin a → Fin n → Bit)
    (B : Fin s → Fin n → Trit) (p : Fin s → (Fin a → Bit) → Trit → K) (x : Cube n) :=
  ∑ i, p i (fun j => dot (A i j) x) (dot (B i) x)

theorem xor_dot (v : Fin t → Bit) (x y : Cube t) :
    dot v (fun i => xor (x i) (y i)) = dot v x + dot v y := by
  unfold dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy,show ∀ z : Bit, z+z=0 by decide]

def dependency (A : Fin a → Fin t → Bit) (B : Fin t → Trit) :=
  ∃ w : Cube t, (∀ j, dot (A j) w = 0) ∧ (∀ i, w i = true → B i = 0) ∧ w ≠ origin t

theorem cancel_of_dependency (A : Fin a → Fin t → Bit) (B : Fin t → Trit)
    (p : (Fin a → Bit) → Trit → Bit) (h : dependency A B) :
    ∑ x, p (fun j => dot (A j) x) (dot B x) = 0 := by
  obtain ⟨w,ha,hb,hw⟩ := h
  let f (u : Cube t) (i : Fin t) := xor (u i) (w i)
  apply sum_involution (fun u _ => f u)
  · intro u _
    have h1 (j) : dot (A j) (f u) = dot (A j) u := by simp [f,xor_dot,ha]
    have h2 : dot B (f u) = dot B u := by
      apply sum_congr rfl
      intro i _
      cases hi : w i
      · simp [f,hi]
      · simp [hb i hi]
    simp_rw [h1,h2]
    exact (show ∀ z : Bit, z+z=0 by decide) _
  · intro u _ _ h
    apply hw
    funext i
    have e := congrFun h i
    cases hu : u i <;> cases hv : w i <;> simp [f,hu,hv,origin] at *
  · exact fun _ _ => mem_univ _
  · intro u _; funext i; simp [f]

/-- A collision on the silent coordinates supplies a translation preserving the entire table. -/
theorem cancel_row (A : Fin a → Fin t → Bit) (B : Fin t → Trit)
    (p : (Fin a → Bit) → Trit → Bit) (T : Finset (Fin t))
    (ht : a < T.card) (hb : ∀ i ∈ T, B i = 0) :
    ∑ x, p (fun j => dot (A j) x) (dot B x) = 0 := by
  let ext (x : T → Bool) (i : Fin t) := if h : i ∈ T then x ⟨i,h⟩ else false
  let F (x : T → Bool) (j : Fin a) := dot (A j) (ext x)
  have hn : ¬ Function.Injective F := by
    intro hi
    have hc := Fintype.card_le_of_injective F hi
    simp [Fintype.card_fun, Bit, ZMod.card] at hc
    exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) ht) hc
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨x,y,hxy,hne⟩ := hn
  let w (i : Fin t) := xor (ext x i) (ext y i)
  have ha (j) : dot (A j) w = 0 := by
    unfold w
    rw [xor_dot, show dot (A j) (ext x) = dot (A j) (ext y) from congrFun hxy j]
    exact (show ∀ z : Bit, z+z=0 by decide) _
  apply cancel_of_dependency
  refine ⟨w,ha,fun i hi => hb i ?_,?_⟩
  · by_contra hn
    simp [w,ext,hn] at hi
  · intro h
    apply hne
    funext i
    have hi := congrFun h i.val
    simpa [w,ext,i.property,origin] using hi

theorem impossible (A : Fin s → Fin a → Fin n → Bit) (B : Fin s → Fin n → Trit)
    (p : Fin s → (Fin a → Bit) → Trit → Bit) {Q : Cube n → Trit}
    (iso : Isolates (origin n) (total A B p) Q)
    {f : Cube t → Cube n} (hf : Face f) (ht : 0 < t)
    (hz : ∀ x, Q (f x) = 0) (hs : ∀ i, a < Moduli.silent (B i) f) : False := by
  choose U hu using fun i j => tied_linear hf.tied (A i j)
  choose V hv using fun i => tied_linear hf.tied (B i)
  have hc : ∑ x, total A B p (f x) = 0 := by
    unfold total
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    obtain ⟨T,hT,hmem⟩ := silent_spec (B i) f
    simp_rw [hu,hv]
    apply cancel_row _ _ _ T (hT ▸ hs i)
    intro j hj
    have h := hmem j hj
    rw [hv] at h
    simpa [dot,single] using h
  have he (x) : total A B p (f x) = 1 - (if x = origin t then 1 else 0) := by
    by_cases h : x = origin t
    · subst x
      simpa [hf.tied.zero] using ((iso (origin n)).mpr rfl).1
    simp only [h,if_false,sub_zero]
    apply (show ∀ z : Bit, z ≠ 0 → z = 1 by decide)
    exact fun e => h (hf.detects _ ((iso _).mp ⟨e,hz x⟩))
  have hzero : (Fintype.card (Cube t) : Bit) = 0 := by
    rw [CharP.cast_eq_zero_iff Bit 2]
    simp [Cube,Fintype.card_fun,dvd_pow_self _ ht.ne']
  simp_rw [he] at hc
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hzero,zero_mul,
    sum_ite_eq',mem_univ,if_true,zero_sub,neg_eq_zero,one_ne_zero] at hc

def index (i : Fin s) (j : Fin (a+1)) : Fin (s*(a+1)) := finProdFinEquiv (i,j)

def mask (q : Fin s → (Fin a → Bit) → Trit → Trit)
    (z : Fin (s*(a+1)) → ZMod 6) : Trit :=
  1 - (∑ i, q i (fun j => to2 (z (index i j.succ))) (to3 (z (index i 0))))^2

theorem spread (q : Fin s → (Fin a → Bit) → Trit → Trit) :
    Spread (1+(s*2^a)^2) 4 (mask q) := by
  intro z w V
  let g (i : Fin s) (x : Cube w) := q i
    (fun j => to2 (z (index i j.succ) + dot (V (index i j.succ)) x))
    (to3 (z (index i 0) + dot (V (index i 0)) x))
  have hg (i) : Expansion (2^a) 2 (g i) := by
    have h := parity.lookup (fun j : Fin a => to2 ∘ V (index i j.succ))
      (fun u x => q i (fun j => to2 (z (index i j.succ)) + u j)
        (to3 (z (index i 0)) + dot (to3 ∘ V (index i 0)) x))
      (d := 2) (fun u => table_low _ (fun b =>
        q i (fun j => to2 (z (index i j.succ)) + u j) (to3 (z (index i 0)) + b))
        (by decide) (by decide))
    simpa only [g,Bit,ZMod.card,map_add,Composite.dot_hom] using h
  have h := ((Expansion.sum univ g (fun i _ => hg i)).pow 2).compl
  simpa only [card_univ,Fintype.card_fin,show 2*2=4 by decide] using
    (show Expansion (1+((univ : Finset (Fin s)).card * 2^a)^2) (2*2) (fun x => mask q (fun i => z i + dot (V i) x)) from by
      convert h using 1
      funext x
      simp [mask,g,sum_apply])

/-- The box construction of Moduli.finite_bound, with an arbitrary silence threshold. -/
theorem finite_box {S : ℕ} (he : 2*r+4 ≤ e) (hd : 2 ≤ d)
    (W : Fin s → Fin n → ZMod 6) (Ψ : (Fin s → ZMod 6) → Trit)
    (hΨ : Spread S 4 Ψ) (hs : S ≤ 2^r) (hz : Ψ (reading W (origin n)) ≠ 0)
    (no : ∀ f : Cube (k+N) → Cube n, Face f → (∀ x, Ψ (reading W (f x)) ≠ 0) →
      (∀ i, N ≤ Moduli.silent (to3 ∘ W i) f) → False) :
    n < Moduli.used 2 e d k + N*(2*2*(e*(2^k*2^N))+1) +
      2*2*2*(N*N)*((((3-1)*d+3)^k*(s*d^(N-1)))/(3*d)^k) := by
  by_contra! hroom
  have pos : 0 < (3*d)^k := by positivity
  generalize hX : (((3-1)*d+3)^k*(s*d^(N-1)))/(3*d)^k = X at hroom
  let z := 2*2*(e*(2^k*2^N)) + 1 + 2*2*2*N*X
  have space : Moduli.used 2 e d k + N*z ≤ n := by
    have : N*z = N*(2*2*(e*(2^k*2^N))+1) + 2*2*2*(N*N)*X := by unfold z; ring
    omega
  have ht := pad_tied space
  choose W' hW' using fun i => tied_linear ht (W i)
  have hr (b : ℕ) (hb : (3*d)^k*b ≤ ((3-1)*d+3)^k*(s*d^(N-1))) :
      2*2*((2*r+4)*(2^k*2^N) + 2*(N*b)) < z := by
    have hh := (Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_comm b _).le.trans hb)
    rw [hX] at hh
    have e1 : (2*r+4)*(2^k*2^N) ≤ e*(2^k*2^N) := Nat.mul_le_mul_right _ he
    have e2 : 2*(N*b) ≤ 2*(N*X) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    have e3 := Nat.mul_le_mul_left (2*2) (Nat.add_le_add e1 e2)
    have e4 : 2*2*(e*(2^k*2^N) + 2*(N*X)) =
        2*2*(e*(2^k*2^N)) + 2*2*2*N*X := by ring
    unfold z
    omega
  have check (b : Fin z → ZMod 6) : Expansion 1 2
      (fun y : Cube z => if to3 (dot b y) = 0 then (1:Trit) else 0) := by
    simpa only [Composite.dot_hom] using
      (table_low (e := 2) (to3 ∘ b) (fun u => if u = 0 then 1 else 0) (by decide) (by decide)).expand
  have h0 : Ψ (reading W' (origin _)) ≠ 0 := by rw [reading_origin] at hz ⊢; exact hz
  obtain ⟨f,hf,hq,hsil⟩ := Moduli.finish (a₂ := 0) (k := k) (N := N)
    (Composite.card_units (q := 3)) he hd to3 W' Ψ hΨ check h0 hs (by decide) hr
  have hp : Face (pad space) := ⟨ht,fun x h => pad_inj space (h.trans ht.zero.symm)⟩
  apply no _ (hp.comp hf)
  · intro x
    convert hq x using 2
    funext i
    exact hW' i _
  · intro i
    simpa only [Moduli.silent,Function.comp_apply,← Function.comp_def to3 (W' i),
      Composite.dot_hom,hW'] using hsil i

def wires (A : Fin s → Fin a → Fin n → Bit) (B : Fin s → Fin n → Trit)
    (u : Fin (s*(a+1))) (l : Fin n) : ZMod 6 :=
  let ij := finProdFinEquiv.symm u
  pack (Fin.cases 0 (fun j => A ij.1 j l) ij.2) (B ij.1 l)

theorem finite (A : Fin s → Fin a → Fin n → Bit) (B : Fin s → Fin n → Trit)
    (p : Fin s → (Fin a → Bit) → Trit → Bit) (q : Fin s → (Fin a → Bit) → Trit → Trit)
    (iso : Isolates (origin n) (total A B p) (total A B q))
    (hs : 1+(s*2^a)^2 ≤ 2^r) (he : 2*r+4 ≤ e) (hd : 2 ≤ d) (k : ℕ) :
    n < Moduli.used 2 e d k + (a+1)*(2*2*(e*(2^k*2^(a+1)))+1) +
      2*2*2*((a+1)*(a+1))*((((3-1)*d+3)^k*(s*(a+1)*d^(a+1-1)))/(3*d)^k) := by
  have hA (i : Fin s) (j : Fin a) : to2 ∘ wires A B (index i j.succ) = A i j := by
    funext l; simp [wires,index,(unpack _ _).1]
  have hB (i : Fin s) : to3 ∘ wires A B (index i 0) = B i := by
    funext l; simp [wires,index,(unpack _ _).2]
  have hm (x) : mask q (reading (wires A B) x) ≠ 0 ↔ total A B q x = 0 := by
    simp only [mask,reading,← Composite.dot_hom,hA,hB,total]
    exact (show ∀ z : Trit, 1-z^2 ≠ 0 ↔ z = 0 by decide) _
  apply finite_box he hd (wires A B) _ (spread q) hs ((hm _).mpr ((iso _).mpr rfl).2)
  intro f hf hz hsil
  apply impossible A B p iso hf (by omega) (fun x => (hm _).mp (hz x))
  intro i
  rw [← hB i]
  exact hsil _

/-- The gate count loses only a polynomial in the logarithm for fixed binary width. -/
theorem quantitative (a : ℕ) :
    ∃ D n₀ : ℕ, ∀ n ≥ n₀, ∀ s (A : Fin s → Fin a → Fin n → Bit)
      (B : Fin s → Fin n → Trit) (p : Fin s → (Fin a → Bit) → Trit → Bit)
      (q : Fin s → (Fin a → Bit) → Trit → Trit),
      Isolates (origin n) (total A B p) (total A B q) →
      3^(Nat.log 2 n) < D*(Nat.log 2 n+1)^(a+4)*s := by
  let E := 18+4*a
  let C := 2*(2*2*E*(27+(a+1)*2^(a+1))+3+(a+1))
  let D := 16*2*2*((a+1)*(a+1))*C*3^a
  obtain ⟨L₀,hL₀⟩ := eventually_poly C 4 (u := 1) (v := 2) (by decide) (by decide)
  refine ⟨D*(a+1),2^L₀,fun n hn s A B p q iso => ?_⟩
  let L := Nat.log 2 n
  have hL : L₀ ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have hB : BB 2 (E*(L+1)) (a+1) L ≤ 2^L := by
    have hh := hL₀ L hL
    rw [one_pow,mul_one] at hh
    exact (BB_le (E := E) le_rfl).trans hh.le
  have hK : KK 2 (E*(L+1)) 2 (a+1) L ≤ D*(L+1)^(a+4) :=
    KK_le (E := E) (by omega) le_rfl
  have h := power_bound (ρ := 3) (e₂ := 2) (s := s*(a+1)) (n := n)
    (by decide) (by omega) (by decide) hB (by
      intro hs k _
      have hi : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
      have hs' : s ≤ (2^(L+1))^3 :=
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos a)).trans (hs.trans (Nat.pow_le_pow_left hi.le _))
      let r := ((L+1)*3+a)*2+1
      have hr : 1+(s*2^a)^2 ≤ 2^r := by
        have h1 := Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^a) hs') 2
        rw [← pow_mul,← pow_add,← pow_mul] at h1
        unfold r
        rw [pow_succ 2]
        have := Nat.one_le_two_pow (n := ((L+1)*3+a)*2)
        omega
      exact finite A B p q iso hr (by unfold E r; nlinarith)
        (by unfold dd; omega) k)
  apply Nat.lt_of_mul_lt_mul_left (a := 2^L)
  calc 2^L * 3^L = (2*3)^L := (mul_pow _ _ _).symm
    _ < KK 2 (E*(L+1)) 2 (a+1) L * 2^L * (s*(a+1)) := h
    _ ≤ D*(L+1)^(a+4)*2^L*(s*(a+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    _ = 2^L*(D*(a+1)*(L+1)^(a+4)*s) := by ring
end CC2.MeasurementBinary
end
