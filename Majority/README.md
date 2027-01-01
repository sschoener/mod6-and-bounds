# Near-quadratic lower bounds for Majority and thresholds in depth-two MOD6 and MOD(2q^β) circuits

Standalone Lean package. It depends on Mathlib only (Lean and Mathlib v4.19.0) and contains exactly the declarations that its theorems use. Statements with all definitions: [STATEMENTS.md](../STATEMENTS.md). The Lean theorems are explicit inequalities; the tables give what they say asymptotically. All use only the axioms propext, Classical.choice and Quot.sound.

## Model

[`CC2.MOD6`](CC2/Goal.lean) is the weighted MOD6 gate of the gate bound. [`ComputesMAJ C`](CC2/Majority.lean) says that some output bias and accepting set applied to the sum of the gate outputs accepts exactly the inputs x with n ≤ 2·|x|. `ComputesTh C θ` accepts exactly the inputs with at least θ ones. Wires, weights, biases and accepting sets are unrestricted. W is the number of nonzero wires (`inputWires`).

## MOD6

Namespace `CC2.Problems.Majority.Direct`.

| Lean name | Statement |
|---|---|
| `near_quadratic_gates`, `near_cubic_wires` | Majority: s = Ω(n²/log² n) and W = Ω(n³/log² n) |
| `per_input`, `pair_price`, `crossing_pair`, `crossing_total` | for polynomial size, every input and every pair of inputs is read by Ω(n²/log² n) gates of odd output weight; similar counts for wires nonzero modulo 3 |
| `threshold_gates`, `threshold_wires`, `threshold_per_input` | Th_θ with μ = min(θ, n+1−θ) and t = min(μ, n/log n): s = Ω(t·n/log n); the wire and per-input bounds for μ = Ω(log n) |
| `step_gates`, `step_wires`, `step_per_input` | the same for any output test that accepts every weight ≥ θ and rejects the Ω(log n) weights just below θ, for Ω(log n) ≤ θ ≤ (n+1)/2 |
| `project_gates`, `project_wires` | the same for every function that becomes such a step after fixing, tying and negating inputs |
| `symmetric_run`, `symmetric_run_below` | the same for symmetric functions whose profile has a long arithmetic run next to a margin of Ω(log n) |
| `majority_xor_parity` | Majority XOR Parity: the bounds of Majority |

## Other moduli

Here q is an odd prime and Q = q^β with β ≥ 1. In `CC2.Moduli.Threshold` the circuits are `Fin s → Composite.Gate (2*Q) n`; for MOD6 its `ComputesMAJ` agrees with the one above (`computesMAJ_six`). In `CC2.Problems.Majority.Moduli` they are rows with output modulus 2q^β over any bottom modulus μ.

| Lean name | Statement |
|---|---|
| `Moduli.Threshold.near_quadratic_gates`, `near_cubic_wires`, `per_input` | MOD(2Q): s = Ω(n²/log² n), W = Ω(n³/log² n), and the per-input form |
| `Moduli.Threshold.threshold_gates`, `threshold_per_input` | thresholds at distance Ω(log n) from the ends |
| `Moduli.Threshold.mod6_gates`, `mod10_gates` | MOD6 and MOD10 with better constants |
| `Problems.Majority.Moduli.near_quadratic`, `near_quadratic_input`, `near_quadratic_mgate` | rows over any bottom modulus, and weighted gates: s = Ω(n²/log² n), W = Ω(n³/log² n), and the per-input form |
| `Problems.Majority.Moduli.ten_over_six` | MOD10 over rows modulo 6 |
| `DirectWires.majority_wired`, `majority_prime_power_wired`, `majority_rows_wired` | the gate bounds when the output gate also reads the inputs directly |

## Checking

    lake exe cache get   # or link .lake/packages to a Mathlib v4.19.0 checkout
    lake build
    lake env lean Axioms.lean   # prints the axioms of the main theorems
