# Lower bounds for AND under other composite moduli

Standalone Lean package. It depends on Mathlib only (Lean and Mathlib v4.19.0) and contains exactly the declarations that its theorems use. Statements with all definitions: [STATEMENTS.md](../STATEMENTS.md). The Lean theorems are explicit inequalities; the tables give what they say asymptotically. All use only the axioms propext, Classical.choice and Quot.sound.

## Models

* [`CC2.Composite.Gate m n`](CC2/CompositeModel.lean): a weighted MODₘ gate with wires `Fin n → ZMod m`, a bias, an arbitrary accepting set and an output weight. `Composite.ComputesAND C` says that some output bias and accepting set applied to the sum of the gate outputs computes AND. For m = 6 this is the model of the gate bound.
* [`CC2.Moduli.Row M μ n`](CC2/ModuliCircuit.lean): a bottom row that reads a linear form modulo μ and feeds an arbitrary table `ZMod μ → ZMod M` into a MOD_M output. `Moduli.Computes C` says that some accepting set of the output sum computes AND. A weighted MOD_μ gate (`Moduli.MGate M μ n`) is a special row.
* `Moduli.AnyRow M n`: each row carries its own modulus.

The count s is the number of bottom gates or rows.

## Superlinear bounds

Here q is an odd prime and Q = q^β with β ≥ 1.

| Lean name | Statement |
|---|---|
| `Moduli.prime_power_quantitative`, `prime_power_bound`, `prime_power_superlinear` | MOD(2Q) ∘ MOD(2Q): s = n^(1 + log₂(Q/(Q−1)) − o(1)) |
| `Composite.gate_bound`, `explicit`, `quantitative`, `superlinear`, `mod10_superlinear`, `mod14_superlinear` | the case β = 1, with explicit constants |
| `Moduli.mod18_quantitative`, `mod18_superlinear` | MOD18 ∘ MOD18: exponent log₂(9/4) |
| `Moduli.gate_bound`, `quantitative`, `odd_part_quantitative` | output modulus 2q^β (β ≥ 0) over rows modulo μ = 2^α·ρ with ρ ≥ 3: s = n^(1 + log₂(ρ/(ρ−1)) − o(1)); the best ρ is the odd part of μ (μ with all factors 2 removed), or 4 if μ is a power of 2 |
| `Moduli.superlinear`, `superlinear_any`, `mgate_superlinear`, `mgate_quantitative`, `any_quantitative`, `any_superlinear`, `bounded_superlinear` | superlinear for every bottom modulus μ ≥ 3, for weighted gates, and for rows with different moduli |
| `Moduli.mod6_over_mod5_quantitative`, `mod6_over_mod5_superlinear` | MOD6 over MOD5: exponent log₂(5/2) |
| `Moduli.mod6_over_mod12` | MOD6 over rows modulo 12: exponent log₂ 3 |
| `DirectWires.prime_power_quantitative_wired`, `odd_part_quantitative_wired` | the same when the output gate also reads the inputs directly |

The proofs port the interval construction of the MOD6 gate bound from 𝔽₃ to 𝔽_q and to ℤ/μ. The last step uses the prime 2 as the second channel, so nothing here is superlinear for MOD15 ∘ MOD15 or MOD12 ∘ MOD12.

## Exponential bounds over a prime-power bottom modulus

Here p ≠ q are any primes.

| Lean name | Statement |
|---|---|
| `Moduli.bottom_prime_sharp`, `bottom_power_sharp` | output modulus p^α·q^β over rows modulo q^γ: s = 2^(Ω(n)) |
| `Moduli.mod12_over_mod3_sharp`, `mod6_over_mod3_sharp` | MOD12 and MOD6 over MOD3 (the latter is Wittcop's Theorem 1.1) |
| `Moduli.two_p_over_mod2`, `mod6_over_mod2_sharp`, `mod6_over_mod2_upper`, `mod6_over_mod2_even`, `mod6_over_mod2_odd` | MOD(2p) over MOD2: s = 2^(Ω(n)); MOD6 over MOD2: the least size is Θ(2^(n/2)), determined up to a factor 3/2 |
| `Moduli.mod6_over_mod2_five`, `mod6_over_mod2_six`, `mod6_over_mod2_ten_lower` | MOD6 over MOD2: exact least sizes on five and six inputs, and a lower bound on ten |

These use the product over merged cubes (Wittcop).

## Checking

    lake exe cache get   # or link .lake/packages to a Mathlib v4.19.0 checkout
    lake build
    lake env lean Axioms.lean   # prints the axioms of the main theorems
