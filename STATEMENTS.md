# Statements

The main theorems of the four [packages](README.md), stated asymptotically, with the definitions they need. The Lean declarations named with each theorem prove explicit inequalities with concrete constants, valid at every n unless a range is given. Constants in O, Ω and Θ may depend on the moduli, but not on n. All theorems use only the axioms propext, Classical.choice and Quot.sound. The [README](README.md) sketches the proof ideas.

## Notation and definitions

𝔹 = {0, 1}, an input is x ∈ 𝔹ⁿ, 𝟙 is the all-ones input and |x| the number of ones. ℤₘ = ℤ/mℤ, and ⟨a, x⟩ = ∑_{j : xⱼ = 1} aⱼ ∈ ℤₘ for a ∈ ℤₘⁿ.

**Definition 1 (MODₘ gate).** A tuple g = (a, b, A, c) with wires a ∈ ℤₘⁿ, bias b ∈ ℤₘ, an arbitrary accepting set A ⊆ ℤₘ and output weight c ∈ ℤₘ. It computes g(x) = c if ⟨a, x⟩ + b ∈ A, and g(x) = 0 otherwise.

**Definition 2 (depth-two circuit).** Gates g₁, …, gₛ *compute* f : 𝔹ⁿ → {0, 1} if for some b₀ ∈ ℤₘ and A₀ ⊆ ℤₘ

  g₁(x) + ⋯ + gₛ(x) + b₀ ∈ A₀ ⟺ f(x) = 1 for every x ∈ 𝔹ⁿ.

The size s is the number of bottom gates. Everything may depend on n. In Lean: `CC2.MOD6` with `ComputesAND` and `ComputesMAJ` for m = 6, and `CC2.Composite.Gate m n` in general.

*Direct input wires.* Here the output gate reads only the bottom gates. If it also reads a weighted sum ⟨a, x⟩ of the inputs, m extra gates replace these wires (n extra rows for Definition 3), so the bounds of Theorems 1.1, 2.1, 2.2, 4.1 and 4.4 also hold with direct wires (`DirectWires`).

**Definition 3 (separate moduli).** For an output modulus M and a bottom modulus μ, a row (a, τ) has a ∈ ℤ_μⁿ and an arbitrary table τ : ℤ_μ → ℤ_M, and computes τ(⟨a, x⟩). Rows compute f if τ₁(⟨a₁, x⟩) + ⋯ + τₛ(⟨aₛ, x⟩) ∈ A₀ ⟺ f(x) = 1 for some A₀ ⊆ ℤ_M. A MOD_μ gate with output weight in ℤ_M is a row, so bounds for rows apply to MOD_M ∘ MOD_μ circuits (`Moduli.Row`, `Moduli.MGate`).

**Definition 4 (symmetric circuit).** MOD6 gates g₁, …, gₛ are *symmetric* if every permutation of the inputs permutes the gates (`SymmetricBound.SymmetricMOD`). Given a partition of the inputs into blocks, they are *block-symmetric* if every permutation of the inputs that maps each block onto a block permutes the gates (`BlockSymmetry.BlockSymmetricMOD`). With blocks of equal size b these permutations form the wreath product Sym_b ≀ Sym_(n/b), the automorphism group of a tree with two levels.

## 1. Lower bounds for AND in MOD6 ∘ MOD6

Package [GateBound](GateBound/README.md).

**Theorem 1.1** (`Direct.Recycle.near_power`, `Direct.Scale.rational`). Every depth-two MOD6 circuit for AND on n inputs has

  s = Ω(n^(log₂ 3) / (log n)^(8/5)) gates,

and s = Ω(nᵉ) without logarithmic loss for every rational e < log₂ 3 ≈ 1.585.

Before this, the known bounds were Ω(n) gates (Thérien 1994) and Ω(n log n) wires (Chattopadhyay, Goyal, Pudlák and Thérien 2006).

## 2. Other moduli for AND

Package [Moduli](Moduli/README.md). Here q is an odd prime and Q = q^β with β ≥ 1.

**Theorem 2.1** (`Moduli.prime_power_quantitative`). Every depth-two MOD(2Q) circuit for AND has s = n^(1 + log₂(Q/(Q−1)) − o(1)) gates. In particular it is superlinear for MOD10, MOD14, MOD18, MOD50, …

**Theorem 2.2** (`Moduli.quantitative`, `Moduli.any_quantitative`, `Moduli.mod6_over_mod12`). Consider an output gate of modulus 2q^β (β ≥ 0) over bottom gates of modulus μ ≥ 3, and write μ = 2^α·ρ with ρ ≥ 3. Every such circuit computing AND has

  s = n^(1 + log₂(ρ/(ρ−1)) − o(1)) bottom gates.

This holds for rows (Definition 3), which apply an arbitrary table to one linear form modulo μ, and also when different bottom gates use different moduli dividing μ.

The exponent is best for the smallest admissible ρ. This is the odd part of μ, that is μ with all factors 2 removed, when it is at least 3, and ρ = 4 when μ is a power of 2:

| bottom modulus μ | best ρ | exponent |
|---|---|---|
| 3, 6, 12, 24, … | 3 | log₂ 3 ≈ 1.58 |
| 4, 8, 16, … | 4 | log₂(8/3) ≈ 1.42 |
| 5, 10, 20, … | 5 | log₂(5/2) ≈ 1.32 |
| 7, 14, 28, … | 7 | log₂(7/3) ≈ 1.22 |

So only the output modulus needs the form 2q^β. For example, a MOD6 gate over MOD12 gates needs n^(log₂ 3 − o(1)) of them, as many as Theorem 1.1 gives for MOD6 over MOD6. Theorem 2.1 is the case μ = 2Q.

**Theorem 2.3** (`Moduli.bottom_power_sharp`). Let p ≠ q be primes (q = 2 allowed) and α, β, γ ≥ 1. Every circuit of rows with output modulus p^α·q^β and bottom modulus q^γ that computes AND has s = 2^(Ω(n)), for example MOD12 over MOD3.

MOD6 over MOD3 is due to Wittcop (2026). Tomar (2026) independently proves 2^(Ω(n^(1/D))) with D = q^(β−1)(q^γ−1) for this setting, which is 2^(Ω(n^(1/2))) for MOD6 over MOD3 and MOD12 over MOD3; Theorem 2.3 gives the exponent Ω(n) in all cases. MOD12 over MOD12 remains open.

**Theorem 2.4** (`Moduli.mod6_over_mod2_sharp`, `Moduli.mod6_over_mod2_upper`). The least size of a MOD6 gate over MOD2 gates computing AND on n inputs is Θ(2^(n/2)), determined up to a factor 3/2.

## 3. Upper bounds for AND and the cost of symmetry

Package [Subexp](Subexp/README.md). All circuits consist of MOD6 gates.

**Theorem 3.1** (`Direct.OctetUniform.uniform_real`, `BlockSubexp.and_log_blocks`). AND on n inputs has depth-two MOD6 circuits with

  s = 2^(O(√(n log n))) gates.

The best previous construction had 2^(O(√n · log n)) gates (Idziak, Kawałek and Krzaczkowski 2022). The Lean statements give the exponent 1.096·√(n log₂ n) for n ≥ 2^(10⁷), and an explicit bound for every n ≥ 2.

**Theorem 3.2** (`SymmetricBound.standard_lower`, `SymmetryGap.symmetry_gap`). Every symmetric circuit for AND on n inputs has 2^(Ω(√n · log n)) gates. For every k there are arbitrarily large n at which some circuit for AND with s gates beats every symmetric one by more than sᵏ.

The symmetric lower bound is the depth-two case of Pago (2026), reproved here. Comparing it with Theorem 3.1 shows that for all large n the circuits of Theorem 3.1 are smaller than every symmetric circuit, so they are not symmetric. This comparison is not itself a Lean statement. So circuits for AND cannot be symmetrized at polynomial cost, and lower bounds for symmetric circuits do not transfer to general ones by symmetrization. Pago asks whether circuits for AND can be symmetrized at small cost. When the depth may grow, the depth-three circuits of Idziak, Kawałek and Krzaczkowski (2022) together with Pago's bound already rule this out; Theorem 3.2 shows that it fails already among depth-two circuits.

**Theorem 3.3** (`BlockSymmetry.and_log_blocks_symmetric`, `and_blocks_symmetric`). The circuits of Theorem 3.1 with 2^(O(√(n log n))) gates can be chosen block-symmetric for the partition of the inputs into blocks of b = ⌊log₂ n⌋ consecutive inputs.

So the circuits of Theorem 3.1 give up full symmetry but keep the symmetry of their blocks. Pago (2026, Theorem 1.2) also treats such block symmetry: when the inputs are the leaves of a tree with h levels, circuits invariant under all automorphisms of the tree need 2^(Ω(√k · log k)) gates, where k is the largest number of children of a node, and a construction of depth 2h attains this. For two levels with blocks of size b this is 2^(Ω(√(n/b) · log(n/b))), which for b = ⌊log₂ n⌋ is 2^(Ω(√(n log n))). So Theorem 3.1 is optimal among circuits with its symmetry, up to the constant in the exponent, and it reaches this optimum at depth two instead of four. This bears on Pago's question whether block-symmetric circuits have a tradeoff between size and depth. The optimality uses Pago's lower bound, which is not reproved here.

## 4. Majority and thresholds

Package [Majority](Majority/README.md). Majority accepts exactly the x with 2·|x| ≥ n, and the threshold Th_θ accepts exactly the x with |x| ≥ θ. W is the number of nonzero wires.

**Theorem 4.1** (`Problems.Majority.Direct.near_quadratic_gates`, `near_cubic_wires`). Every depth-two MOD6 circuit for Majority has s = Ω(n²/log² n) gates and W = Ω(n³/log² n) wires.

Song (2026) independently proves Ω(n²/log⁴ n) gates and Ω(n³/log⁴ n) wires for weight tests modulo d with d prime to 6, which do not include Majority.

**Theorem 4.2** (`threshold_gates`, `threshold_wires`). Let μ = min(θ, n+1−θ) be the distance of θ from the ends, and t = min(μ, n/log n). Every depth-two MOD6 circuit for Th_θ has s = Ω(t·n/log n). If μ = Ω(log n) with a suitable constant, it also has W = Ω(t·n²/log n).

**Theorem 4.3** (`project_gates`, `project_wires`, `majority_xor_parity`). Suppose that fixing, tying and negating inputs turns f into a function on k inputs that accepts every weight ≥ θ and rejects the w weights just below θ, where θ ≤ (k+1)/2 and θ, w = Ω(log k). Then every depth-two MOD6 circuit for f satisfies the bounds of Theorem 4.2 with k in place of n and θ in place of μ. An example is Majority XOR Parity.

**Theorem 4.4** (`Moduli.Threshold.near_quadratic_gates`, `Problems.Majority.Moduli.near_quadratic`). For every output modulus 2Q and every bottom modulus μ, circuits of rows that compute Majority have s = Ω(n²/log² n). In particular this holds for depth-two MOD(2Q) circuits.

Output moduli such as 12 or 30 remain open.
