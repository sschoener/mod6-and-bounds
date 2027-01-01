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
import CC2.CompositeModel
import CC2.CompositeZeros
import CC2.ModuliCircuit
import CC2.ModuliField
import CC2.ModuliPower
open Filter Topology
noncomputable section
namespace CC2.Moduli
variable {μ q β α ρ n s c e e₂ N L : ℕ}

/-- A polynomial of any degree times uᴸ is eventually below vᴸ when u < v. -/
theorem eventually_poly (C D : ℕ) {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    ∃ L₀, ∀ L ≥ L₀, C*(L+1)^D*u^L < v^L := by
  set r : ℝ := (v:ℝ)/u with hr
  have hr1 : 1 < r := by
    rw [hr, one_lt_div (by exact_mod_cast hu)]; exact_mod_cast huv
  have ht := tendsto_pow_const_div_const_pow_of_one_lt D hr1
  have hε : (0:ℝ) < 1/(2^D*C+1) := by positivity
  obtain ⟨L₁,hL₁⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 _ hε)
  refine ⟨max L₁ 1,fun L hL => ?_⟩
  have h := hL₁ L (le_of_max_le_left hL)
  have hL1 : 1 ≤ L := le_of_max_le_right hL
  have hrL : 0 < r^L := pow_pos (by linarith) L
  rw [div_lt_div_iff₀ hrL (by positivity), one_mul] at h
  have hshift : ((L:ℝ)+1)^D ≤ 2^D*(L:ℝ)^D := by
    have h1L : (1:ℝ) ≤ L := by exact_mod_cast hL1
    have : (L:ℝ)+1 ≤ 2*L := by linarith
    calc ((L:ℝ)+1)^D ≤ (2*L)^D := pow_le_pow_left₀ (by positivity) this D
      _ = 2^D*(L:ℝ)^D := by rw [mul_pow]
  have key : (C:ℝ)*((L:ℝ)+1)^D < r^L := by
    calc (C:ℝ)*((L:ℝ)+1)^D ≤ C*(2^D*(L:ℝ)^D) := mul_le_mul_of_nonneg_left hshift (by positivity)
      _ ≤ (2^D*C+1)*(L:ℝ)^D := by nlinarith [pow_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) D]
      _ < r^L := by linarith [h]
  have hvu : r^L*(u:ℝ)^L = (v:ℝ)^L := by
    rw [hr, ← mul_pow, div_mul_cancel₀ _ (by exact_mod_cast hu.ne')]
  have : (C:ℝ)*((L:ℝ)+1)^D*(u:ℝ)^L < (v:ℝ)^L := by
    rw [← hvu]; exact mul_lt_mul_of_pos_right key (pow_pos (by exact_mod_cast hu) L)
  exact_mod_cast this

theorem wTop_le (c Q P m₀ L : ℕ) :
    wTop c Q P m₀ L ≤ (c*((Q-1)*(3+Q*m₀)) + (Q-1)*(P-1))*(L+1) := by
  unfold wTop
  generalize Q-1 = A
  generalize P-1 = B
  generalize Q*m₀ = T
  have h1 : c*(A*(3*L+3+T)) ≤ c*(A*(3+T))*(L+1) := by
    have : A*(3*L+3+T) ≤ A*(3+T)*(L+1) := by nlinarith [Nat.zero_le (A*T*L)]
    calc c*(A*(3*L+3+T)) ≤ c*(A*(3+T)*(L+1)) := Nat.mul_le_mul_left _ this
      _ = c*(A*(3+T))*(L+1) := by ring
  have h2 : A*B ≤ A*B*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
  calc c*(A*(3*L+3+T)) + A*B ≤ c*(A*(3+T))*(L+1) + A*B*(L+1) := Nat.add_le_add h1 h2
    _ = (c*(A*(3+T)) + A*B)*(L+1) := by ring

theorem BB_le {E : ℕ} (he : e ≤ E*(L+1)) :
    BB c e N L ≤ 2*(2*c*E*(27+N*2^N)+3+N)*(L+1)^4 := by
  unfold BB dd
  have hX : 1 ≤ L+1 := by omega
  have h3 : 1 ≤ (L+1)^3 := Nat.one_le_pow _ _ hX
  have h2 : (L+1)^2 ≤ (L+1)^4 := Nat.pow_le_pow_right hX (by norm_num)
  have ea : (3*(L+1))^3 + N*2^N ≤ (27+N*2^N)*(L+1)^3 := by
    have e1 : (3*(L+1))^3 = 27*(L+1)^3 := by ring
    have e2 := Nat.le_mul_of_pos_right (N*2^N) h3
    calc (3*(L+1))^3 + N*2^N ≤ 27*(L+1)^3 + N*2^N*(L+1)^3 := by omega
      _ = (27+N*2^N)*(L+1)^3 := by ring
  have eb : 2*c*e*((3*(L+1))^3 + N*2^N) ≤ 2*c*(E*(L+1))*((27+N*2^N)*(L+1)^3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ he) ea
  have ec : 3*(L+1)*L ≤ 3*(L+1)^4 := by
    calc 3*(L+1)*L = 3*((L+1)*L) := by ring
      _ ≤ 3*(L+1)^2 := by nlinarith
      _ ≤ 3*(L+1)^4 := Nat.mul_le_mul_left _ h2
  have ed : N ≤ N*(L+1)^4 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hX)
  calc 2*(2*c*e*((3*(L+1))^3 + N*2^N) + 3*(L+1)*L + N)
      ≤ 2*(2*c*(E*(L+1))*((27+N*2^N)*(L+1)^3) + 3*(L+1)^4 + N*(L+1)^4) := by omega
    _ = 2*(2*c*E*(27+N*2^N)+3+N)*(L+1)^4 := by ring

theorem KK_le {E : ℕ} (hN : 1 ≤ N) (he : e ≤ E*(L+1)) :
    KK c e e₂ N L ≤ 16*c*e₂*(N*N)*(2*(2*c*E*(27+N*2^N)+3+N))*3^(N-1)*(L+1)^(N+3) := by
  unfold KK
  have h1 := BB_le (c := c) (N := N) he
  have h2 : (dd L)^(N-1) = 3^(N-1)*(L+1)^(N-1) := by unfold dd; rw [mul_pow]
  have h3 : (L+1)^4*(L+1)^(N-1) = (L+1)^(N+3) := by
    rw [← pow_add]; congr 1; omega
  rw [h2]
  calc 16*c*e₂*(N*N)*BB c e N L*(3^(N-1)*(L+1)^(N-1))
      ≤ 16*c*e₂*(N*N)*(2*(2*c*E*(27+N*2^N)+3+N)*(L+1)^4)*(3^(N-1)*(L+1)^(N-1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = 16*c*e₂*(N*N)*(2*(2*c*E*(27+N*2^N)+3+N))*3^(N-1)*((L+1)^4*(L+1)^(N-1)) := by ring
    _ = _ := by rw [h3]

/-- The allowance of `gate_bound` is a polynomial of degree four in L. -/
theorem allowance_le (q β μ α : ℕ) : ∃ D, ∀ L, allowance q β μ α L ≤ D*(L+1)^4 :=
  ⟨_,fun L => BB_le (wTop_le _ _ _ _ L)⟩

/-- The loss of `gate_bound` is a polynomial of degree 2^α + 3 in L. -/
theorem loss_le (q β μ α : ℕ) : ∃ D, ∀ L, loss q β μ α L ≤ D*(L+1)^(2^α+3) :=
  ⟨_,fun L => KK_le Nat.one_le_two_pow (wTop_le _ _ _ _ L)⟩
variable [Fact q.Prime]

/-- **Quantitative form.** Let q be an odd prime and μ = 2^α·ρ with ρ ≥ 3. There are D and N₀
such that for every n ≥ N₀ every circuit for AND with top modulus 2q^β and s rows modulo μ has
n·ρᴸ < D·(L+1)^(2^α+3)·(ρ−1)ᴸ·s, where L = ⌊log₂ n⌋. -/
theorem quantitative (hq2 : q ≠ 2) (hμ2 : 2^α * ρ = μ) (hρ : 3 ≤ ρ) (β : ℕ) :
    ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Row (2*q^β) μ n), Computes C →
      n*ρ^(Nat.log 2 n) < D*(Nat.log 2 n+1)^(2^α+3)*(ρ-1)^(Nat.log 2 n)*s := by
  obtain ⟨A,hA⟩ := allowance_le q β μ α
  obtain ⟨D,hD⟩ := loss_le q β μ α
  obtain ⟨L₀,hL₀⟩ := eventually_poly A 4 (u := 1) (v := 2) (by norm_num) (by norm_num)
  refine ⟨2*D,2^L₀,fun n hn s C hC => ?_⟩
  have hL : L₀ ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hi : n < 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hB : allowance q β μ α (Nat.log 2 n) ≤ 2^(Nat.log 2 n) := by
    have := hL₀ _ hL
    simp only [one_pow, mul_one] at this
    exact (hA _).trans this.le
  have h := gate_bound hq2 hμ2 hρ C hC hB
  generalize Nat.log 2 n = L at h hi ⊢
  calc n*ρ^L < 2^(L+1)*ρ^L := Nat.mul_lt_mul_of_pos_right hi (pow_pos (by omega) L)
    _ = 2*(2*ρ)^L := by rw [mul_pow, pow_succ]; ring
    _ ≤ 2*(loss q β μ α L*(ρ-1)^L*s) := by omega
    _ ≤ 2*(D*(L+1)^(2^α+3)*(ρ-1)^L*s) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hD L)))
    _ = 2*D*(L+1)^(2^α+3)*(ρ-1)^L*s := by ring

/-- **Superlinear gate bound.** Let q be an odd prime and μ = 2^α·ρ with ρ ≥ 3. For every c₀,
all sufficiently long inputs force more than c₀·n rows in every circuit for AND with top modulus
2q^β over arbitrary functions of linear forms modulo μ. -/
theorem superlinear (hq2 : q ≠ 2) (hμ2 : 2^α * ρ = μ) (hρ : 3 ≤ ρ) (β c₀ : ℕ) :
    ∃ N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Row (2*q^β) μ n), Computes C → c₀*n < s := by
  obtain ⟨D,N₁,hN₁⟩ := quantitative hq2 hμ2 hρ β
  obtain ⟨L₀,hL₀⟩ := eventually_poly (c₀*D) (2^α+3) (u := ρ-1) (v := ρ) (by omega) (by omega)
  refine ⟨max N₁ (2^L₀),fun n hn s C hC => ?_⟩
  have h := hN₁ n (le_of_max_le_left hn) s C hC
  have hL : L₀ ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (le_of_max_le_right hn)
  have hp := hL₀ _ hL
  generalize Nat.log 2 n = L at h hp
  by_contra! hs
  have h1 : n*ρ^L < n*(c₀*D*(L+1)^(2^α+3)*(ρ-1)^L) := by
    calc n*ρ^L < D*(L+1)^(2^α+3)*(ρ-1)^L*s := h
      _ ≤ D*(L+1)^(2^α+3)*(ρ-1)^L*(c₀*n) := Nat.mul_le_mul_left _ hs
      _ = n*(c₀*D*(L+1)^(2^α+3)*(ρ-1)^L) := by ring
  exact absurd (Nat.lt_of_mul_lt_mul_left h1) (not_lt.mpr hp.le)

/-- **Every bottom modulus at least three.** For an odd prime q, every β and every μ ≥ 3, circuits
for AND with top modulus 2q^β over rows modulo μ need superlinearly many rows. -/
theorem superlinear_any (hq2 : q ≠ 2) (hμ : 3 ≤ μ) (β c₀ : ℕ) :
    ∃ N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Row (2*q^β) μ n), Computes C → c₀*n < s :=
  superlinear (α := 0) hq2 (by simp) hμ β c₀

/-- **MOD(2q^β) over MOD_μ gates.** The same for weighted MOD_μ gates with arbitrary accepting
sets below a MOD(2q^β) output gate. -/
theorem mgate_superlinear (hq2 : q ≠ 2) (hμ : 3 ≤ μ) (β c₀ : ℕ) :
    ∃ N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → MGate (2*q^β) μ n), MGate.ComputesAND C → c₀*n < s := by
  obtain ⟨N₀,h⟩ := superlinear_any hq2 hμ β c₀
  exact ⟨N₀,fun n hn s C hC => h n hn s _ (MGate.computes C hC)⟩

/-- **Gate bound for MOD(2q^β).** Let q be an odd prime, β ≥ 1 and L = ⌊log₂ n⌋. Every depth-two
MOD(2q^β) circuit computing AND on n inputs with s bottom gates satisfies
(2q^β)ᴸ < loss·(q^β−1)ᴸ·s, as soon as the allowance is at most 2ᴸ. -/
theorem prime_power_bound (hq2 : q ≠ 2) (hβ : β ≠ 0) (C : Fin s → Composite.Gate (2*q^β) n)
    (hC : Composite.ComputesAND C)
    (hB : allowance q β (2*q^β) 1 (Nat.log 2 n) ≤ 2^(Nat.log 2 n)) :
    (2*q^β)^(Nat.log 2 n) <
      loss q β (2*q^β) 1 (Nat.log 2 n) * (q^β-1)^(Nat.log 2 n) * s := by
  have hq : q.Prime := Fact.out
  have hq3 : 3 ≤ q := Composite.three_le hq2
  have hρ : 3 ≤ q^β :=
    hq3.trans (Nat.le_self_pow hβ q)
  exact gate_bound hq2 (by ring) hρ _ (computes_ofGate C hC) hB

/-- **Superlinear gate bound for MOD(2q^β).** For every odd prime q, every β ≥ 1 and every c₀,
all sufficiently long inputs force more than c₀·n bottom gates in every depth-two MOD(2q^β)
circuit computing AND. The quantitative exponent is 1 + log₂(q^β/(q^β−1)). -/
theorem prime_power_superlinear (hq2 : q ≠ 2) (hβ : β ≠ 0) (c₀ : ℕ) :
    ∃ N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Composite.Gate (2*q^β) n),
      Composite.ComputesAND C → c₀*n < s := by
  have hq3 : 3 ≤ q := Composite.three_le hq2
  have hρ : 3 ≤ q^β := hq3.trans (Nat.le_self_pow hβ q)
  obtain ⟨N₀,h⟩ := superlinear (α := 1) (ρ := q^β) (μ := 2*q^β) hq2 (by ring) hρ β c₀
  exact ⟨N₀,fun n hn s C hC => h n hn s _ (computes_ofGate C hC)⟩

omit [Fact q.Prime] in
/-- **MOD18.** Every c₀·n bound fails for depth-two MOD18 circuits computing AND at all large n.
The quantitative exponent is log₂(9/4) ≈ 1.17. -/
theorem mod18_superlinear (c₀ : ℕ) : ∃ N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Composite.Gate 18 n),
    Composite.ComputesAND C → c₀*n < s :=
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  prime_power_superlinear (q := 3) (β := 2) (by norm_num) (by norm_num) c₀

omit [Fact q.Prime] in
/-- **MOD6 over MOD5.** A MOD6 gate over weighted MOD5 gates needs superlinearly many gates for
AND. Here ρ = 5 and the quantitative exponent is log₂(5/2) ≈ 1.32. -/
theorem mod6_over_mod5_superlinear (c₀ : ℕ) : ∃ N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → MGate 6 5 n),
    MGate.ComputesAND C → c₀*n < s :=
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  mgate_superlinear (q := 3) (β := 1) (by norm_num) (by norm_num) c₀

omit [Fact q.Prime] in
/-- **MOD6 over MOD12.** A MOD6 gate over rows modulo 12 keeps the MOD6 exponent log₂ 3: here
12 = 2²·3, so ρ = 3 and four silent switches cancel a row. For all large n,
n·3ᴸ < D·(L+1)⁷·2ᴸ·s. -/
theorem mod6_over_mod12 : ∃ D N₀, ∀ n ≥ N₀, ∀ s (C : Fin s → Row 6 12 n), Computes C →
    n*3^(Nat.log 2 n) < D*(Nat.log 2 n+1)^7*2^(Nat.log 2 n)*s :=
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  quantitative (q := 3) (α := 2) (ρ := 3) (μ := 12) (by norm_num) (by norm_num) (by norm_num) 1
end CC2.Moduli
end
