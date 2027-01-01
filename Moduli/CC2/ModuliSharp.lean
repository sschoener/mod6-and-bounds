import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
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
import CC2.Cover
import CC2.Degree
import CC2.Fourier
import CC2.GateBound
import CC2.Goal
import CC2.Model
import CC2.ModuliCircuit
import CC2.ModuliField
import CC2.ModuliPrimePower
import CC2.ModuliProduct
import CC2.ModuliRounds
import CC2.ModuliShift
import CC2.ModuliSpread
import CC2.Subexp
import CC2.Tied
import CC2.WeakDegree
open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
open CC2.GateBound
variable {μ p q α β γ n s a b d D : ℕ} {K : Type} [Field K]

/-- At most a frequencies with factors in R and constant coefficients. -/
def Thin (R : Finset K) (a : ℕ) (f : Cube n → K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (θ : I → Fin n → K) (c : I → K),
    Fintype.card I ≤ a ∧ (∀ i j, θ i j ∈ R) ∧ ∀ x, f x = ∑ i, c i * tensor (θ i) x
variable {R : Finset K} {f g : Cube n → K}

theorem tensor_one (x : Cube n) : tensor (fun _ : Fin n => (1:K)) x = 1 := by
  unfold tensor; simp

theorem tensor_mul (u v : Fin n → K) (x : Cube n) :
    tensor (fun j => u j * v j) x = tensor u x * tensor v x := by
  unfold tensor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases x j <;> simp

theorem Thin.mono (h : Thin R a f) (hab : a ≤ b) : Thin R b f := by
  obtain ⟨I,_,θ,c,hc,hθ,hf⟩ := h
  exact ⟨I,inferInstance,θ,c,hc.trans hab,hθ,hf⟩

theorem Thin.const (h1 : (1:K) ∈ R) (v : K) : Thin R 1 (fun _ : Cube n => v) :=
  ⟨Unit,inferInstance,fun _ _ => 1,fun _ => v,by simp,fun _ _ => h1,fun x => by
    simp [tensor_one]⟩

theorem Thin.zero : Thin R 0 (fun _ : Cube n => (0:K)) :=
  ⟨Empty,inferInstance,fun i => i.elim,fun i => i.elim,by simp,fun i => i.elim,fun x => by simp⟩

theorem Thin.atom (θ : Fin n → K) (hθ : ∀ j, θ j ∈ R) (c : K) :
    Thin R 1 (fun x => c * tensor θ x) :=
  ⟨Unit,inferInstance,fun _ => θ,fun _ => c,by simp,fun _ j => hθ j,fun x => by simp⟩

theorem Thin.add (hf : Thin R a f) (hg : Thin R b g) : Thin R (a+b) (fun x => f x + g x) := by
  obtain ⟨I,_,θ,c,hc,hθ,hf⟩ := hf
  obtain ⟨J,_,η,e,he,hη,hg⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim θ η,Sum.elim c e,?_,?_,fun x => ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hc he
  · rintro (i|j) k
    · exact hθ i k
    · exact hη j k
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    rw [hf,hg]

theorem Thin.sum {J : Type} (T : Finset J) (v : J → Cube n → K) (h : ∀ j ∈ T, Thin R a (v j)) :
    Thin R (T.card*a) (fun x => ∑ j ∈ T, v j x) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.zero_mul]
    exact Thin.zero
  | @insert j T hj ih =>
    simp only [Finset.sum_insert hj]
    rw [Finset.card_insert_of_not_mem hj,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

theorem Thin.mul (hmul : ∀ x ∈ R, ∀ y ∈ R, x*y ∈ R) (hf : Thin R a f) (hg : Thin R b g) :
    Thin R (a*b) (fun x => f x * g x) := by
  obtain ⟨I,_,θ,c,hc,hθ,hf⟩ := hf
  obtain ⟨J,_,η,e,he,hη,hg⟩ := hg
  refine ⟨I × J,inferInstance,fun ij k => θ ij.1 k * η ij.2 k,fun ij => c ij.1 * e ij.2,?_,
    fun ij k => hmul _ (hθ _ _) _ (hη _ _),fun x => ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hc he
  · beta_reduce
    rw [hf,hg,Finset.sum_mul_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [tensor_mul]; ring

theorem Thin.prod (h1 : (1:K) ∈ R) (hmul : ∀ x ∈ R, ∀ y ∈ R, x*y ∈ R) {J : Type} (T : Finset J)
    (v : J → Cube n → K) (h : ∀ j ∈ T, Thin R a (v j)) :
    Thin R (a^T.card) (fun x => ∏ j ∈ T, v j x) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero]
    exact Thin.const h1 1
  | @insert j T hj ih =>
    simp only [Finset.prod_insert hj]
    rw [Finset.card_insert_of_not_mem hj,pow_succ']
    exact (h j (by simp)).mul hmul (ih fun k hk => h k (by simp [hk]))

/-- The point of the cube with the inputs of U set to true. -/
def point (U : Finset (Fin n)) : Cube n := fun i => decide (i ∈ U)

theorem tensor_point (θ : Fin n → K) (U : Finset (Fin n)) :
    tensor θ (point U) = ∏ j ∈ U, θ j := by
  unfold tensor point
  simp only [decide_eq_true_eq]
  rw [Finset.prod_ite_mem,Finset.univ_inter]

theorem Thin.sparse (h : Thin R a f) : Product.Sparse R a (fun U => f (point U)) := by
  obtain ⟨I,_,θ,c,hc,hθ,hf⟩ := h
  exact ⟨I,inferInstance,θ,c,hc,hθ,fun U => by simp only [hf,tensor_point]⟩

/-- The merged cube of a family of blocks: the j-th switch sets the block C j. -/
def merge (C : Fin D → Finset (Fin n)) (y : Cube D) : Cube n :=
  fun i => decide (∃ j, y j = true ∧ i ∈ C j)

theorem merge_point (C : Fin D → Finset (Fin n)) (y : Cube D) :
    merge C y = point ((univ.filter fun j => y j = true).biUnion C) := by
  funext i
  unfold merge point
  rw [decide_eq_decide]
  simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]

theorem merge_face (C : Fin D → Finset (Fin n)) (hne : ∀ j, (C j).Nonempty)
    (hd : ∀ j k, j ≠ k → Disjoint (C j) (C k)) : Face (merge C) := by
  constructor
  · intro i
    by_cases h : ∃ j, i ∈ C j
    · obtain ⟨j,hj⟩ := h
      refine Or.inr ⟨j,fun y => ?_⟩
      have hiff : (∃ k, y k = true ∧ i ∈ C k) ↔ y j = true := by
        constructor
        · rintro ⟨k,hk,hik⟩
          have hkj : k = j := by
            by_contra hkj
            exact Finset.disjoint_left.mp (hd k j hkj) hik hj
          rwa [hkj] at hk
        · intro hy; exact ⟨j,hy,hj⟩
      show decide (∃ k, y k = true ∧ i ∈ C k) = y j
      cases hyj : y j with
      | false =>
        rw [decide_eq_false_iff_not,hiff,hyj]
        exact Bool.false_ne_true
      | true => rw [decide_eq_true_iff,hiff,hyj]
    · refine Or.inl fun y => ?_
      unfold merge
      rw [decide_eq_false_iff_not]
      rintro ⟨j,_,hj⟩
      exact h ⟨j,hj⟩
  · intro y hy
    funext j
    obtain ⟨i,hi⟩ := hne j
    have h := congrFun hy i
    unfold merge origin at h
    rw [decide_eq_false_iff_not] at h
    cases hyj : y j with
    | false => rfl
    | true => exact absurd ⟨j,hyj,hi⟩ h

/-- **Product over merged cubes.** Let R be a finite set of nonzero elements of K that contains 1
and is closed under multiplication, q = |R|. Let f have at most a frequencies with factors in R
and f ≠ 0 at the origin. If every face of dimension D+1 has a point other than the origin where f
vanishes, then q^(n−D) ≤ (q−1)^(n−D)·a^(2^(D+1)−1). -/
theorem thin_bound (h1 : (1:K) ∈ R) (h0 : (0:K) ∉ R) (hmul : ∀ x ∈ R, ∀ y ∈ R, x*y ∈ R)
    (hf : Thin R a f) (hne : f (origin n) ≠ 0)
    (hface : ∀ g : Cube (D+1) → Cube n, Face g → ∃ y, y ≠ origin (D+1) ∧ f (g y) = 0) :
    R.card ^ (n - D) ≤ (R.card - 1) ^ (n - D) * a ^ (2^(D+1) - 1) := by
  have hpt : point (∅ : Finset (Fin n)) = origin n := by
    funext i; simp [point,origin]
  have key := Product.bound h1 h0 hmul D a (fun U => f (point U)) (univ : Finset (Fin n))
    hf.sparse (by beta_reduce; rw [hpt]; exact hne)
    (fun C _ hCn hCd => by
      obtain ⟨y,hy,hz⟩ := hface (merge C) (merge_face C hCn hCd)
      refine ⟨univ.filter fun j => y j = true,?_,?_⟩
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty,Finset.filter_eq_empty_iff] at hemp
        apply hy
        funext j
        have hj := hemp (Finset.mem_univ j)
        simpa [origin] using hj
      · beta_reduce
        rw [← merge_point]; exact hz)
  rwa [Finset.card_univ,Fintype.card_fin] at key

/-- **Two channels, sharp form.** Let f have at most a frequencies with factors in R, and let Q be
a sum modulo q^β of functions such that every function of a single one has degree at most d₀ over
𝔽_q. If f ≠ 0 and Q = 0 hold together only at the origin, then with E = (q^β−1)·d₀ and r = |R|
we have r^(n−E) ≤ (r−1)^(n−E)·a^(2^(E+1)−1). -/
theorem sharp_two_channel [Fact q.Prime] (h1 : (1:K) ∈ R) (h0 : (0:K) ∉ R)
    (hmul : ∀ x ∈ R, ∀ y ∈ R, x*y ∈ R) {t d₀ : ℕ} (hf : Thin R a f)
    (r : Fin t → Cube n → ZMod (q^β))
    (hr : ∀ j (h : ZMod (q^β) → ZMod q), Low d₀ (fun x => h (r j x)))
    (iso : ∀ x, (f x ≠ 0 ∧ (∑ j, r j x) = 0) ↔ x = origin n) :
    R.card ^ (n - (q^β-1)*d₀) ≤
      (R.card - 1) ^ (n - (q^β-1)*d₀) * a ^ (2^((q^β-1)*d₀+1) - 1) := by
  have orig := (iso (origin n)).mpr rfl
  refine thin_bound h1 h0 hmul hf orig.1 (fun g hg => ?_)
  by_contra hcon
  push_neg at hcon
  have hlow := hg.tied.low
    (rows_low (K := ZMod q) β r hr (fun z => if z = 0 then 1 else 0))
  have hdelta : ((fun x : Cube n =>
      (fun z : ZMod (q^β) => if z = 0 then (1 : ZMod q) else 0) (∑ j, r j x)) ∘ g) =
      WeakDegree.delta (ZMod q) _ := by
    funext y
    simp only [Function.comp_apply,WeakDegree.delta]
    by_cases hy : y = origin _
    · subst hy
      rw [if_pos rfl,hg.tied.zero,if_pos orig.2]
    · rw [if_neg hy,if_neg]
      intro hQ
      exact hy (hg.detects y ((iso (g y)).mp ⟨hcon y hy,hQ⟩))
  rw [hdelta] at hlow
  exact delta_not_low (Nat.lt_succ_self _) hlow

/-- The frequency equal to z on T and to 1 elsewhere. -/
def mask (z : K) (T : Finset (Fin n)) : Fin n → K := fun j => if j ∈ T then z else 1

/-- The values of a faithful character. -/
def Wave.roots {m : ℕ} [NeZero m] (ω : Wave (ZMod m) K) : Finset K :=
  univ.image (fun b : ZMod m => (ω.χ b : K))
section Roots
variable {m : ℕ} [NeZero m] (ω : Wave (ZMod m) K)

theorem Wave.roots_mem (b : ZMod m) : (ω.χ b : K) ∈ ω.roots :=
  Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

theorem Wave.roots_one : (1:K) ∈ ω.roots := by
  have h := ω.roots_mem 0
  rwa [ω.zero,Units.val_one] at h

theorem Wave.roots_zero : (0:K) ∉ ω.roots := by
  intro h
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp h
  exact (ω.χ b).ne_zero hb

theorem Wave.roots_mul : ∀ x ∈ ω.roots, ∀ y ∈ ω.roots, x*y ∈ ω.roots := by
  intro x hx y hy
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
  have h := ω.roots_mem (u+v)
  rwa [ω.add,Units.val_mul] at h

theorem Wave.roots_card : ω.roots.card = m := by
  rw [Wave.roots,Finset.card_image_of_injective _
    (fun u v h => ω.inj (Units.ext h)),Finset.card_univ,ZMod.card]

/-- **Tables of forms share the constant frequency.** A constant plus a sum of s tables of forms
modulo m has at most 1 + s·(m−1) frequencies, all with factors among the m-th roots of unity. -/
theorem thin_tables (W : Fin s → Fin n → ZMod m) (t : Fin s → ZMod m → K) (v : K) :
    Thin ω.roots (1 + s*(m-1)) (fun x => v + ∑ i, t i (dot (W i) x)) := by
  let co (i : Fin s) (b : ZMod m) : K :=
    ∑ y : ZMod m, t i y * (ω.χ (-(b*y)) : K) / (Fintype.card (ZMod m) : K)
  have hinv (i : Fin s) (x : Cube n) : t i (dot (W i) x) =
      ∑ b : ZMod m, co i b * tensor (fun j => (ω.χ (b * W i j) : K)) x := by
    rw [ω.invert (t i) (dot (W i) x)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ω.tensor_dot]
  refine ⟨Option (Fin s × {b : ZMod m // b ≠ 0}),inferInstance,
    fun o j => o.elim 1 (fun ib => (ω.χ (ib.2.1 * W ib.1 j) : K)),
    fun o => o.elim (v + ∑ i, co i 0) (fun ib => co ib.1 ib.2.1),?_,?_,fun x => ?_⟩
  · have hsub : Fintype.card {b : ZMod m // b ≠ 0} = m - 1 := by
      rw [Fintype.card_subtype_compl,ZMod.card,Fintype.card_subtype_eq]
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,hsub]
    omega
  · rintro (_ | ib) j
    · exact ω.roots_one
    · exact ω.roots_mem _
  · rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [Option.elim_none,Option.elim_some]
    rw [tensor_one,mul_one,add_assoc,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinv i x,Fintype.sum_eq_add_sum_subtype_ne _ (0 : ZMod m)]
    congr 1
    simp only [zero_mul,ω.zero,Units.val_one]
    rw [tensor_one,mul_one]
end Roots
end CC2.Moduli
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
open CC2.GateBound
variable {μ p q α β γ n s a b d D : ℕ} {K : Type} [Field K]
variable {R : Finset K} {f g : Cube n → K}

/-- **A sum modulo a prime as a function with few frequencies.** Over a field of characteristic p
with a faithful character of ℤ/m₀, there is a function with at most (1 + s·(m₀−1))^(p−1)
frequencies that is nonzero exactly where a sum modulo p of s tables of forms modulo m₀
vanishes. -/
theorem prime_thin [Fact p.Prime] {m₀ : ℕ} [NeZero m₀] {F : Type} [Field F] [CharP F p]
    (ω : Wave (ZMod m₀) F) (W : Fin s → Fin n → ZMod m₀) (P : Fin s → ZMod m₀ → ZMod p) :
    ∃ f : Cube n → F, Thin ω.roots ((1 + s*(m₀-1))^(p-1)) f ∧
      ∀ x, f x ≠ 0 ↔ (∑ i, P i (dot (W i) x)) = 0 := by
  let lift : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hinj : Function.Injective lift := lift.injective
  let fac (c : {c : ZMod p // c ≠ 0}) (x : Cube n) : F :=
    -lift c.1 + ∑ i, lift (P i (dot (W i) x))
  have hfac (c : {c : ZMod p // c ≠ 0}) : Thin ω.roots (1 + s*(m₀-1)) (fac c) :=
    thin_tables ω W (fun i z => lift (P i z)) (-lift c.1)
  have hthin := Thin.prod ω.roots_one ω.roots_mul (univ : Finset {c : ZMod p // c ≠ 0}) fac
    (fun c _ => hfac c)
  have hcard : (univ : Finset {c : ZMod p // c ≠ 0}).card = p - 1 := by
    rw [Finset.card_univ,Fintype.card_subtype_compl,ZMod.card,Fintype.card_subtype_eq]
  rw [hcard] at hthin
  refine ⟨_,hthin,fun x => ?_⟩
  rw [Finset.prod_ne_zero_iff]
  have hsum (c : {c : ZMod p // c ≠ 0}) :
      fac c x = lift (∑ i, P i (dot (W i) x)) - lift c.1 := by
    simp only [fac,map_sum]; ring
  constructor
  · intro h
    by_contra hne
    exact h ⟨_,hne⟩ (Finset.mem_univ _) (by rw [hsum]; exact sub_self _)
  · intro h c _
    rw [hsum,h,map_zero,zero_sub,neg_ne_zero]
    intro hc
    exact c.2 (hinj (hc.trans (map_zero lift).symm))

/-- **Two channels for a prime p, sharp form.** Let p and q be primes and m₀ ≥ 1 prime to p. Let P
be a sum modulo p of s tables of forms modulo m₀, and let Q be a sum modulo q^β of functions such
that every function of a single one has degree at most d₀ over 𝔽_q. If P and Q vanish together
only at the origin, then with E = (q^β−1)·d₀

  m₀^(n−E) ≤ (m₀−1)^(n−E) · ((1 + s·(m₀−1))^(p−1))^(2^(E+1)−1). -/
theorem prime_two_channel [Fact p.Prime] [Fact q.Prime] {m₀ t d₀ : ℕ} [NeZero m₀]
    (hco : Nat.Coprime p m₀) (W : Fin s → Fin n → ZMod m₀) (P : Fin s → ZMod m₀ → ZMod p)
    (r : Fin t → Cube n → ZMod (q^β))
    (hr : ∀ j (h : ZMod (q^β) → ZMod q), Low d₀ (fun x => h (r j x)))
    (iso : ∀ x, ((∑ i, P i (dot (W i) x)) = 0 ∧ (∑ j, r j x) = 0) ↔ x = origin n) :
    m₀ ^ (n - (q^β-1)*d₀) ≤
      (m₀ - 1) ^ (n - (q^β-1)*d₀) * ((1 + s*(m₀-1))^(p-1)) ^ (2^((q^β-1)*d₀+1) - 1) := by
  obtain ⟨F,_,_,_,_,⟨ω⟩⟩ := exists_wave hco
  obtain ⟨f,hthin,hval⟩ := prime_thin ω W P
  have key := sharp_two_channel (q := q) (β := β) ω.roots_one ω.roots_zero ω.roots_mul hthin r hr
    (fun x => by rw [hval x]; exact iso x)
  rwa [ω.roots_card] at key

/-- **One-sided bound for a prime p, sharp form.** Let p ≠ q be primes, M = p·q^β, and let the
bottom modulus m₀ be prime to p. Suppose a circuit with top modulus M and s rows modulo m₀
computes AND, and every function of the residue modulo q^β of a single row has degree at most d₀
over 𝔽_q. Then with E = (q^β−1)·d₀

  m₀^(n−E) ≤ (m₀−1)^(n−E) · ((1 + s·(m₀−1))^(p−1))^(2^(E+1)−1). -/
theorem one_sided_prime [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) {M m₀ d₀ : ℕ} [NeZero m₀]
    (hco : Nat.Coprime p m₀) (hM : p * q^β = M) (hβ : q^β ∣ M) (C : Fin s → Row M m₀ n)
    (hC : Computes C)
    (hQ : ∀ i (h : ZMod (q^β) → ZMod q),
      Low d₀ (fun x => h (ZMod.castHom hβ (ZMod (q^β)) ((C i).eval x)))) :
    m₀ ^ (n - (q^β-1)*d₀) ≤
      (m₀ - 1) ^ (n - (q^β-1)*d₀) * ((1 + s*(m₀-1))^(p-1)) ^ (2^((q^β-1)*d₀+1) - 1) := by
  subst hM
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hAB : Nat.Coprime p (q^β) := ((Nat.coprime_primes hp hq).mpr hpq).pow_right β
  have hα : p ∣ p * q^β := Dvd.intro _ rfl
  refine prime_two_channel hco (fun i => (C i).wire)
    (fun i z => ZMod.castHom hα (ZMod p) ((C i).table ((∑ j, (C i).wire j) - z))
      - ZMod.castHom hα (ZMod p) ((C i).table (∑ j, (C i).wire j)))
    (fun i x => ZMod.castHom hβ (ZMod (q^β))
      ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n))))
    (fun i h => ?_) (fun x => ?_)
  · have e : (fun x => h (ZMod.castHom hβ (ZMod (q^β))
        ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n))))) =
        fun x => (fun y => (fun z => h (z - ZMod.castHom hβ (ZMod (q^β))
          ((C i).eval (flipInput (origin n))))) (ZMod.castHom hβ (ZMod (q^β)) ((C i).eval y)))
          (flipInput x) := by
      funext x; rw [map_sub]
    rw [e]
    exact low_flip (hQ i _)
  · have h1 := shifted_sum (ZMod.castHom hα (ZMod p)) C x
    have h2 : (∑ i, ZMod.castHom hβ (ZMod (q^β))
        ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))) =
        ZMod.castHom hβ (ZMod (q^β))
          (∑ i, ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))) :=
      (map_sum _ _ _).symm
    show ((∑ i, (ZMod.castHom hα (ZMod p) ((C i).table ((∑ j, (C i).wire j) - dot (C i).wire x))
      - ZMod.castHom hα (ZMod p) ((C i).table (∑ j, (C i).wire j)))) = 0 ∧
      (∑ i, ZMod.castHom hβ (ZMod (q^β))
        ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))) = 0) ↔ x = origin n
    rw [h1,h2,crt_zero hAB hα hβ,score_zero C hC]

/-- **A prime-power bottom modulus, sharp form.** Let p ≠ q be primes. Every circuit for AND on n
inputs with top modulus p·q^β and s rows modulo q^γ, γ ≥ 1, satisfies with E = (q^β−1)(q^γ−1)

  (q^γ)^(n−E) ≤ (q^γ−1)^(n−E) · ((1 + s·(q^γ−1))^(p−1))^(2^(E+1)−1). -/
theorem bottom_prime_sharp [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) {M : ℕ}
    (hM : p * q^β = M) (C : Fin s → Row M (q^γ) n) (hC : Computes C) :
    (q^γ) ^ (n - (q^β-1)*(q^γ-1)) ≤ (q^γ - 1) ^ (n - (q^β-1)*(q^γ-1)) *
      ((1 + s*(q^γ-1))^(p-1)) ^ (2^((q^β-1)*(q^γ-1)+1) - 1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  haveI : NeZero (q^γ) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hco : Nat.Coprime p (q^γ) := ((Nat.coprime_primes hp hq).mpr hpq).pow_right γ
  have hβ : q^β ∣ M := Dvd.intro_left p hM
  exact one_sided_prime hpq hco hM hβ C hC
    (fun i h => table_low_pow (K := ZMod q) (C i).wire
      (fun z => h (ZMod.castHom hβ (ZMod (q^β)) ((C i).table z))))

/-- **MOD6 over MOD3, sharp form.** Every circuit with a MOD6 output gate over s rows modulo 3
that computes AND on n inputs satisfies 3^(n−4) ≤ 2^(n−4)·(2s+1)^31. -/
theorem mod6_over_mod3_rows (C : Fin s → Row 6 3 n) (hC : Computes C) :
    3^(n-4) ≤ 2^(n-4) * (2*s+1)^31 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := bottom_prime_sharp (p := 2) (q := 3) (β := 1) (γ := 1) (by norm_num) (M := 6)
    (by norm_num) C hC
  have e : 1 + s*(3^1-1) = 2*s+1 := by norm_num; ring
  rw [e] at h
  norm_num at h
  exact h

/-- **MOD6 over MOD3, sharp form.** Every MOD6 gate over s weighted MOD3 gates with arbitrary
accepting sets that computes AND on n inputs satisfies 3^(n−4) ≤ 2^(n−4)·(2s+1)^31. -/
theorem mod6_over_mod3_sharp (C : Fin s → MGate 6 3 n) (hC : MGate.ComputesAND C) :
    3^(n-4) ≤ 2^(n-4) * (2*s+1)^31 :=
  mod6_over_mod3_rows _ (MGate.computes C hC)

theorem bit_cases : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide

/-- The nonzero elements of a field as a finite set. -/
def unitSet (K : Type) [Field K] [Fintype Kˣ] : Finset K := univ.image (fun u : Kˣ => (u : K))
section Units
variable [Fintype Kˣ]

theorem unitSet_mem (u : Kˣ) : (u : K) ∈ unitSet K :=
  Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩

theorem unitSet_one : (1:K) ∈ unitSet K := by simpa using unitSet_mem (1 : Kˣ)

theorem unitSet_zero : (0:K) ∉ unitSet K := by
  intro h
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
  exact u.ne_zero hu

theorem unitSet_mul : ∀ x ∈ unitSet K, ∀ y ∈ unitSet K, x*y ∈ unitSet K := by
  intro x hx y hy
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
  simpa using unitSet_mem (u*v)

theorem unitSet_card : (unitSet K).card = Fintype.card Kˣ := by
  rw [unitSet,Finset.card_image_of_injective _ Units.ext,Finset.card_univ]
end Units
end CC2.Moduli
end

open Finset
open scoped Classical
noncomputable section
namespace CC2.Moduli
open CC2.GateBound
variable {μ p q α β γ n s a b d D : ℕ} {K : Type} [Field K]
variable {R : Finset K} {f g : Cube n → K}

/-- The number of sets of at most d of n inputs. -/
def ball (n d : ℕ) : ℕ := Fintype.card {T : Finset (Fin n) // T.card ≤ d}

/-- There are at most (n+1)^d sets of at most d of n inputs. -/
theorem ball_le (n d : ℕ) : ball n d ≤ (n+1)^d := by
  let enc (T : {T : Finset (Fin n) // T.card ≤ d}) (k : Fin d) : Option (Fin n) :=
    if h : k.val < T.1.card then some (T.1.equivFin.symm ⟨k.val,h⟩).1 else none
  have char (T : {T : Finset (Fin n) // T.card ≤ d}) (j : Fin n) :
      j ∈ T.1 ↔ ∃ k, enc T k = some j := by
    constructor
    · intro hj
      refine ⟨⟨(T.1.equivFin ⟨j,hj⟩).val,lt_of_lt_of_le (T.1.equivFin ⟨j,hj⟩).isLt T.2⟩,?_⟩
      show (if h : (T.1.equivFin ⟨j,hj⟩).val < T.1.card then
        some (T.1.equivFin.symm ⟨(T.1.equivFin ⟨j,hj⟩).val,h⟩).1 else none) = some j
      rw [dif_pos (T.1.equivFin ⟨j,hj⟩).isLt]
      simp
    · rintro ⟨k,hk⟩
      have hk' : (if h : k.val < T.1.card then
          some (T.1.equivFin.symm ⟨k.val,h⟩).1 else none) = some j := hk
      by_cases h : k.val < T.1.card
      · rw [dif_pos h] at hk'
        rw [← Option.some.inj hk']
        exact (T.1.equivFin.symm ⟨k.val,h⟩).2
      · rw [dif_neg h] at hk'
        exact absurd hk' (by simp)
  have hinj : Function.Injective enc := by
    intro T T' hTT'
    apply Subtype.ext
    ext j
    rw [char T j,char T' j,hTT']
  have h := Fintype.card_le_of_injective enc hinj
  rwa [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_fin] at h

/-- **Coefficients of degree d.** Let z ≠ 1. A function of degree at most d on the cube is a
combination of the frequencies equal to z on a set of at most d inputs. -/
theorem deg_thin {z : K} (hz : z ≠ 1) {g : Cube n → K} (hg : g ∈ WeakDegree.Deg K n d) :
    ∃ e : {T : Finset (Fin n) // T.card ≤ d} → K,
      ∀ x, g x = ∑ T, e T * tensor (mask z T.1) x := by
  have hle : WeakDegree.Deg K n d ≤ Submodule.span K
      (Set.range fun T : {T : Finset (Fin n) // T.card ≤ d} => tensor (mask z T.1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨T,hT,rfl⟩
    have hmono : WeakDegree.mono K T = ∑ T' ∈ T.powerset,
        (((z-1)⁻¹)^T.card * (-1)^(T \ T').card) • tensor (mask z T') := by
      funext x
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply,smul_eq_mul]
      have e1 : WeakDegree.mono K T x =
          ∏ j ∈ T, ((z-1)⁻¹ * ((if x j then z else 1) + (-1))) := by
        unfold WeakDegree.mono
        rw [Finset.prod_ite_mem,Finset.univ_inter]
        refine Finset.prod_congr rfl fun j _ => ?_
        cases x j
        · simp
        · simp only [if_true]
          rw [← sub_eq_add_neg,inv_mul_cancel₀ (sub_ne_zero.mpr hz)]
      have e2 (T' : Finset (Fin n)) :
          tensor (mask z T') x = ∏ j ∈ T', (if x j then z else 1) := by
        have h := Finset.prod_ite_mem (Finset.univ : Finset (Fin n)) T'
          (fun j => if x j then z else 1)
        rw [Finset.univ_inter] at h
        rw [← h]
        unfold tensor mask
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j ∈ T' <;> cases x j <;> simp [hj]
      rw [e1,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_add,Finset.mul_sum]
      refine Finset.sum_congr rfl fun T' _ => ?_
      rw [e2,Finset.prod_const]
      ring
    rw [hmono]
    exact Submodule.sum_mem _ fun T' hT' => Submodule.smul_mem _ _
      (Submodule.subset_span
        ⟨⟨T',(Finset.card_le_card (Finset.mem_powerset.mp hT')).trans hT⟩,rfl⟩)
  obtain ⟨e,he⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hle hg)
  refine ⟨e,fun x => ?_⟩
  rw [← he,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]

/-- **Coefficients of positive degree cost a polynomial factor.** An expansion with S frequencies
and coefficients of degree at most d has at most S·(n+1)^d frequencies with constant
coefficients, as soon as the field has a unit other than 1. -/
theorem thin_of_expansion [Fintype Kˣ] {S : ℕ} (hf : Expansion S d f) (z : Kˣ) (hz : z ≠ 1) :
    Thin (unitSet K) (S * (n+1)^d) f := by
  obtain ⟨I,_,w,c,hc,hlow,hf⟩ := hf
  have hzK : (z : K) ≠ 1 := fun h => hz (Units.ext h)
  choose e he using fun i => deg_thin (d := d) hzK (deg_of_low (hlow i))
  refine Thin.mono ⟨I × {T : Finset (Fin n) // T.card ≤ d},inferInstance,
    fun iT j => (w iT.1 j : K) * mask (z:K) iT.2.1 j,fun iT => e iT.1 iT.2,le_rfl,?_,?_⟩ ?_
  · intro iT j
    show (w iT.1 j : K) * (if j ∈ iT.2.1 then (z:K) else 1) ∈ unitSet K
    split_ifs
    · simpa using unitSet_mem (w iT.1 j * z)
    · simpa using unitSet_mem (w iT.1 j)
  · intro x
    rw [hf,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i x,Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [tensor_mul]; ring
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hc (ball_le n d)

/-- **Two channels, sharp form for prime powers.** Let p and q be primes, μ = p^δ·m₀ with m₀
prime to p and c = p^φ(m₀) − 1 ≥ 2. Let P be a sum modulo p^α of s tables of forms modulo μ, and
let Q be a sum modulo q^β of functions such that every function of a single one has degree at most
d₀ over 𝔽_q. If P and Q vanish together only at the origin, then with E = (q^β−1)·d₀

  c^(n−E) ≤ (c−1)^(n−E) · ((1 + s·p^α·m₀)^(p^α−1) · (n+1)^((p^α−1)(p^δ−1)))^(2^(E+1)−1). -/
theorem two_channel_sharp [Fact p.Prime] [Fact q.Prime] {m₀ δ t d₀ : ℕ} [NeZero m₀]
    (hco : Nat.Coprime p m₀) (hc : 2 ≤ unitCount p m₀) (hμ : p^δ * m₀ = μ)
    (W : Fin s → Fin n → ZMod μ) (P : Fin s → ZMod μ → ZMod (p^α))
    (r : Fin t → Cube n → ZMod (q^β))
    (hr : ∀ j (h : ZMod (q^β) → ZMod q), Low d₀ (fun x => h (r j x)))
    (iso : ∀ x, ((∑ i, P i (dot (W i) x)) = 0 ∧ (∑ j, r j x) = 0) ↔ x = origin n) :
    unitCount p m₀ ^ (n - (q^β-1)*d₀) ≤ (unitCount p m₀ - 1) ^ (n - (q^β-1)*d₀) *
      ((1 + s*(p^α*m₀))^(p^α-1) * (n+1)^((p^α-1)*(p^δ-1))) ^ (2^((q^β-1)*d₀+1) - 1) := by
  obtain ⟨F,_,_,_,hcard,⟨ω⟩⟩ := exists_wave hco
  have hΦ := spread_of_tables (K := F) hμ (hco.pow_left δ) ω α P (fun z => if z = 0 then 1 else 0)
  have hexp : Expansion ((1 + s*(p^α*m₀))^(p^α-1)) ((p^α-1)*(p^δ-1))
      (fun x : Cube n => if (∑ i, P i (dot (W i) x)) = 0 then (1:F) else 0) := by
    have h := hΦ (fun _ => 0) n W
    simpa only [zero_add] using h
  obtain ⟨z,hz⟩ : ∃ z : Fˣ, z ≠ 1 := by
    haveI : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
    exact exists_ne 1
  have key := sharp_two_channel (q := q) (β := β) unitSet_one unitSet_zero unitSet_mul
    (thin_of_expansion hexp z hz) r hr (fun x => by
      rw [← iso x]
      simp)
  rwa [unitSet_card,hcard] at key

/-- **The two channels of a circuit.** Let A be prime to q^β and M = A·q^β. For a circuit with
top modulus M that computes AND, the residues modulo A and modulo q^β of the rows on negated
inputs, normalized at the origin, vanish together only at the origin, and a degree bound for the
residues modulo q^β of the rows passes to the normalized rows. -/
theorem circuit_channels [Fact q.Prime] {A M d₀ : ℕ} (hAB : Nat.Coprime A (q^β)) (hM : A * q^β = M)
    (hA : A ∣ M) (hβ : q^β ∣ M) (C : Fin s → Row M μ n) (hC : Computes C)
    (hQ : ∀ i (h : ZMod (q^β) → ZMod q),
      Low d₀ (fun x => h (ZMod.castHom hβ (ZMod (q^β)) ((C i).eval x)))) :
    (∀ i (h : ZMod (q^β) → ZMod q), Low d₀ (fun x => h (ZMod.castHom hβ (ZMod (q^β))
      ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))))) ∧
    ∀ x, ((∑ i, (ZMod.castHom hA (ZMod A) ((C i).table ((∑ j, (C i).wire j) - dot (C i).wire x))
      - ZMod.castHom hA (ZMod A) ((C i).table (∑ j, (C i).wire j)))) = 0 ∧
      (∑ i, ZMod.castHom hβ (ZMod (q^β))
        ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))) = 0) ↔ x = origin n := by
  subst hM
  refine ⟨fun i h => ?_,fun x => ?_⟩
  · have e : (fun x => h (ZMod.castHom hβ (ZMod (q^β))
        ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n))))) =
        fun x => (fun y => (fun z => h (z - ZMod.castHom hβ (ZMod (q^β))
          ((C i).eval (flipInput (origin n))))) (ZMod.castHom hβ (ZMod (q^β)) ((C i).eval y)))
          (flipInput x) := by
      funext x; rw [map_sub]
    rw [e]
    exact low_flip (hQ i _)
  · have h1 := shifted_sum (ZMod.castHom hA (ZMod A)) C x
    have h2 : (∑ i, ZMod.castHom hβ (ZMod (q^β))
        ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))) =
        ZMod.castHom hβ (ZMod (q^β))
          (∑ i, ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))) :=
      (map_sum _ _ _).symm
    rw [h1,h2,crt_zero hAB hA hβ,score_zero C hC]

/-- **One-sided bound, sharp form.** Let p ≠ q be primes, M = p^α·q^β and μ = p^δ·m₀ with m₀
prime to p and c = p^φ(m₀) − 1 ≥ 2. Suppose a circuit with top modulus M and s rows modulo μ
computes AND, and every function of the residue modulo q^β of a single row has degree at most d₀
over 𝔽_q. Then with E = (q^β−1)·d₀

  c^(n−E) ≤ (c−1)^(n−E) · ((1 + s·p^α·m₀)^(p^α−1) · (n+1)^((p^α−1)(p^δ−1)))^(2^(E+1)−1).

The hypotheses are those of `one_sided_low`. -/
theorem one_sided_sharp [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) {M m₀ δ d₀ : ℕ} [NeZero m₀]
    (hco : Nat.Coprime p m₀) (hc : 2 ≤ unitCount p m₀) (hμ : p^δ * m₀ = μ)
    (hM : p^α * q^β = M) (hβ : q^β ∣ M) (C : Fin s → Row M μ n) (hC : Computes C)
    (hQ : ∀ i (h : ZMod (q^β) → ZMod q),
      Low d₀ (fun x => h (ZMod.castHom hβ (ZMod (q^β)) ((C i).eval x)))) :
    unitCount p m₀ ^ (n - (q^β-1)*d₀) ≤ (unitCount p m₀ - 1) ^ (n - (q^β-1)*d₀) *
      ((1 + s*(p^α*m₀))^(p^α-1) * (n+1)^((p^α-1)*(p^δ-1))) ^ (2^((q^β-1)*d₀+1) - 1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hAB : Nat.Coprime (p^α) (q^β) := Nat.Coprime.pow α β ((Nat.coprime_primes hp hq).mpr hpq)
  have hα : p^α ∣ M := Dvd.intro _ hM
  obtain ⟨hlow,iso⟩ := circuit_channels hAB hM hα hβ C hC hQ
  exact two_channel_sharp hco hc hμ (fun i => (C i).wire)
    (fun i z => ZMod.castHom hα (ZMod (p^α)) ((C i).table ((∑ j, (C i).wire j) - z))
      - ZMod.castHom hα (ZMod (p^α)) ((C i).table (∑ j, (C i).wire j)))
    (fun i x => ZMod.castHom hβ (ZMod (q^β))
      ((C i).eval (flipInput x) - (C i).eval (flipInput (origin n)))) hlow iso

/-- **A prime-power bottom modulus below a prime-power top, sharp form.** Let p ≠ q be primes
and c = p^φ(q^γ) − 1 ≥ 2. Every circuit for AND on n inputs with top modulus p^α·q^β and s rows
modulo q^γ satisfies with E = (q^β−1)(q^γ−1)

  c^(n−E) ≤ (c−1)^(n−E) · ((1 + s·p^α·q^γ)^(p^α−1))^(2^(E+1)−1). -/
theorem bottom_power_sharp [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) {M : ℕ}
    (hc : 2 ≤ unitCount p (q^γ)) (hM : p^α * q^β = M) (C : Fin s → Row M (q^γ) n)
    (hC : Computes C) :
    unitCount p (q^γ) ^ (n - (q^β-1)*(q^γ-1)) ≤
      (unitCount p (q^γ) - 1) ^ (n - (q^β-1)*(q^γ-1)) *
        ((1 + s*(p^α*q^γ))^(p^α-1)) ^ (2^((q^β-1)*(q^γ-1)+1) - 1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  haveI : NeZero (q^γ) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hco : Nat.Coprime p (q^γ) := ((Nat.coprime_primes hp hq).mpr hpq).pow_right γ
  have hβ : q^β ∣ M := Dvd.intro_left (p^α) hM
  have h := one_sided_sharp (δ := 0) hpq hco hc (by simp) hM hβ C hC
    (fun i h => table_low_pow (K := ZMod q) (C i).wire
      (fun z => h (ZMod.castHom hβ (ZMod (q^β)) ((C i).table z))))
  simpa using h

/-- **MOD12 over MOD3, sharp form.** The output modulus may have a prime power factor: every
MOD12 gate over s weighted MOD3 gates that computes AND on n inputs satisfies
3^(n−4) ≤ 2^(n−4)·((1+12s)^3)^31. -/
theorem mod12_over_mod3_sharp (C : Fin s → MGate 12 3 n) (hC : MGate.ComputesAND C) :
    3^(n-4) ≤ 2^(n-4) * ((1+12*s)^3)^31 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu : unitCount 2 (3^1) = 3 := by
    norm_num [unitCount,Nat.totient_prime Nat.prime_three]
  have h := bottom_power_sharp (p := 2) (q := 3) (α := 2) (β := 1) (γ := 1) (by norm_num)
    (M := 12) (by rw [hu]; norm_num) (by norm_num) _ (MGate.computes C hC)
  have e : 1 + s*(2^2*3^1) = 1+12*s := by norm_num; ring
  rw [hu,e] at h
  norm_num at h
  exact h
end CC2.Moduli
end
