# Depth-two MOD6 circuits for AND of size 2^(O(√(n log n))), and the cost of symmetry

Standalone Lean package. It depends on Mathlib only (Lean and Mathlib v4.19.0) and contains exactly the declarations that its theorems use. Statements with all definitions: [STATEMENTS.md](../STATEMENTS.md). The Lean theorems are explicit inequalities; the tables give what they say asymptotically. All use only the axioms propext, Classical.choice and Quot.sound.

## Model

[`CC2.MOD6`](CC2/Goal.lean) and `ComputesAND` are the weighted depth-two MOD6 model: arbitrary wires, biases, accepting sets and output weights. `SymmetricMOD C` says that every permutation of the inputs permutes the gates. `BlockSymmetricMOD blk C` says the same for every permutation that maps each block of the partition `blk` onto a block.

## Theorems

| Lean name | Statement |
|---|---|
| `CC2.BlockSubexp.and_log_blocks` | for every n ≥ 2, some circuit computes AND with 2^(O(√(n log n))) gates |
| `CC2.Direct.OctetUniform.uniform`, `uniform_real` | the exponent 1.096·√(n log₂ n) for n ≥ 2^(10⁷) |
| `CC2.Direct.OctetUniform.aligned` | the exponent 0.937·√(n log₂ n) at lengths where suitable powers of 2 and 3 exist |
| `CC2.BlockSymmetry.and_log_blocks_symmetric`, `and_blocks_symmetric` | the circuits of `and_log_blocks` and `and_blocks` are block-symmetric: every permutation of the inputs that maps blocks onto blocks permutes the gates; `symmetric_of_id` says that with one input per block this is `SymmetricMOD` |
| `CC2.BlockSubexp.and_blocks`, `CC2.Direct.SimulDigit.circuits`, `CC2.Direct.Octet.octet` | the general block construction and its ingredients |
| `CC2.SymmetricBound.standard_lower` | every symmetric circuit for AND has 2^(Ω(√n · log n)) gates (depth-two case of Pago 2026) |
| `CC2.SymmetryGap.symmetry_gap` | for every k there are arbitrarily large n at which some circuit for AND with s gates beats every symmetric one by more than sᵏ |

## Checking

    lake exe cache get   # or link .lake/packages to a Mathlib v4.19.0 checkout
    lake build
    lake env lean Axioms.lean   # prints the axioms of the main theorems
