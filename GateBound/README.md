# A superlinear gate bound for depth-two MOD6 circuits computing AND

Standalone Lean package. It depends on Mathlib only (Lean and Mathlib v4.19.0) and contains exactly the declarations that its theorems use. Statements with all definitions: [STATEMENTS.md](../STATEMENTS.md). The Lean theorems are explicit inequalities; the tables give what they say asymptotically. All use only the axioms propext, Classical.choice and Quot.sound.

## Model

[`CC2.MOD6`](CC2/Goal.lean) is a weighted MOD6 gate: wires `Fin n → ZMod 6`, a bias, an arbitrary accepting set of residues and an output weight. `ComputesAND C` says that some output bias and accepting set applied to the sum of the gate outputs computes AND on all 2ⁿ inputs. The count s excludes the output gate. There is no restriction on wires, weights, symmetry or uniformity.

## Theorems

Every circuit `C : Fin s → MOD6 n` with `ComputesAND C` satisfies:

| Lean name | Statement |
|---|---|
| `CC2.Direct.Recycle.near_power` | s = Ω(n^(log₂ 3)/(log n)^(8/5)) |
| `CC2.Direct.Scale.rational` | s = Ω(nᵉ) for every rational e < log₂ 3 |
| `CC2.Direct.Secant.power`, `Scale.fraction`, `Scale.middle`, `Scale.closer` | the cases e = 3/2, 19/12, 141/89 and 84/53 with explicit constants |
| `CC2.Direct.Elimination.crossover`, `gain` | s exceeds n, and 8192·n, from explicit lengths on |
| `CC2.DirectWires.near_power_wired`, `power_wired`, `crossover_wired`, `and_wired` | the same when the output gate also reads the inputs directly (six extra gates) |
| `CC2.MeasurementBinary.quantitative` | the near-power bound for gates that each read a fixed number of binary linear forms and one ternary form |

## Checking

    lake exe cache get   # or link .lake/packages to a Mathlib v4.19.0 checkout
    lake build
    lake env lean Axioms.lean   # prints the axioms of the main theorems
