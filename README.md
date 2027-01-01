# Depth-two MOD6 circuits for AND and Majority: lower bounds in Lean

## A note from the author

This repository contains an extract of AI-supported research results and prose from my research repository. They formalize some lower bounds that came up in my interactions with GPT Astra 6.3. *This is a preliminary release, and it is work-in-progress. It has not undergone peer review but the main results are formalized and checked in Lean.* I hope to follow up with some more easily human-readable proofs of the lower bounds. The AND lower bound in particular is quite approachable in its simplest form, and most of the work is essentially combinatorial in nature. The formalizations here are "strong" versions in the sense that they try to give the optimum that this particular approach can get you, and simpler versions still give you meaningful lower bounds.

I have some notes that are more about the process of working on this with AI [on my blog](https://blog.s-schoener.com/2027-01-01-circuit-lowerbounds), including some light ablation studies.

Everything below this has been touched by an AI in some form. - Sebastian

## On with the text

This repository holds machine-checked lower and upper bounds for depth-two MOD6∘MOD6 circuits (CC₂[6]) for AND and Majority. Each directory is a standalone Lake package that depends on Mathlib only (Lean and Mathlib v4.19.0) and contains exactly the declarations that its theorems use. All theorems use only the axioms propext, Classical.choice and Quot.sound.

[STATEMENTS.md](STATEMENTS.md) states the main theorems in mathematical notation, with the definitions they need.

| Package | Result |
|---|---|
| [GateBound](GateBound/README.md) | every depth-two MOD6 circuit for AND needs n^(log₂ 3 − o(1)) gates |
| [Subexp](Subexp/README.md) | depth-two MOD6 circuits for AND with 2^(O(√(n log n))) gates. Symmetric circuits need 2^(Ω(√n · log n)) gates, so symmetrizing costs more than any polynomial |
| [Moduli](Moduli/README.md) | superlinear bounds for AND under every output modulus 2q^β (MOD10, MOD14, MOD18, …), over any bottom modulus; exponential bounds over a prime-power bottom modulus, such as MOD12 over MOD3; MOD6 over MOD2 determined up to a factor 3/2 |
| [Majority](Majority/README.md) | Majority needs Ω(n²/log² n) gates and Ω(n³/log² n) wires in depth-two MOD6 circuits. The same holds for thresholds away from the ends, for functions that become such thresholds after fixing, tying or negating inputs, and for every output modulus 2q^β |

## Building

    cd GateBound                # or Subexp, Moduli, Majority
    lake exe cache get          # download the Mathlib build
    lake build
    lake env lean Axioms.lean   # prints the axioms of the main theorems

## Proof ideas and prior work

**GateBound.** For unrestricted depth-two MOD6∘MOD6 circuits the known lower bounds for AND were Ω(n) gates [Thé94] and Ω(n log n) wires [CGPT06]; no superlinear bound on the number of gates was known [CW09, IKK22, Pag26]. With a prime output modulus AND needs exponential size [BST90, GT00], and so it does for any output modulus when the output gate accepts exactly the nonzero residues [Cau96].

By ℤ₆ ≅ ℤ₂ × ℤ₃ the circuit splits into a binary and a ternary channel, which for AND (with negated inputs) vanish together only at the all-false input. The proof grows a cube of k disjoint blocks of inputs on which the ternary channel vanishes, a device of [TB98, Lemma 3]. On this cube the binary channel has odd sum, and correctness forces the sum to change when a nonzero word is switched on outside the cube. The new step is the choice of blocks: each is chosen from an interval of candidates so that about a third of all gates become silent on it (pigeonhole on prefix sums mod 3), with no restriction on the gates, which leaves s·(2/3)ᵏ live gates. A counting argument over 𝔽₃ shows that the live gates can force the change only if s·(2/3)ᵏ = Ω(n). Keeping the ternary channel zero costs about 2ᵏ inputs, so 2ᵏ can be n/polylog n, and then s = Ω(n·(3/2)ᵏ), which is about 3ᵏ = n^(log₂ 3)/polylog n. The package also proves explicit thresholds (s > n from n ≥ 196 126); only these use the cancellation of cube-root characters over 𝔽₄ [Wit26, Lemma 2.1 and §6].

**Moduli.** The same argument with 𝔽₃ replaced by a field of characteristic q and prefix sums taken mod ρ, where μ = 2^α·ρ. Each round keeps a fraction (ρ−1)/ρ of the gates, which gives the exponent 1 + log₂(ρ/(ρ−1)). Over a prime-power bottom modulus one channel is sparse and the other has bounded degree, and the product over merged cubes forces exponential size. For MOD6 over MOD3 this is due to Wittcop [Wit26], whose method the general case extends to prime-power output and bottom moduli. Tomar [Tom26, Theorem 3.49] independently proves 2^(Ω(n^(1/D))) for an output modulus r^a·p^b over bottom modulus r^c, with D = r^(a−1)(r^c−1): 2^(Ω(n)) for MOD6 over MOD2 and 2^(Ω(√n)) for MOD6 over MOD3. Over MOD2 the binary channel is affine, and counting characters gives 2ⁿ ≤ s² + s + 2, against Wittcop's bound of about 2^(n/4).

**Subexp.** The best depth-two construction was of size 2^(O(√n · log n)) [IKK22, ChW22]. The construction of [IKK22] writes the two channels as functions of the number V of false inputs, [V ≢ 0 mod 2ʳ] and [V ≢ 0 mod 3ᵗ] with 2ʳ·3ᵗ > n, expands them in binomials C(V, k), and realizes each monomial by gates. This compiles a polynomial over ℤ/6 that is zero exactly at the all-false input; degree O(√n) suffices [BBR94] and degree Ω(log n) is necessary [TB98]. Applying the scheme to n/log n blocks of log n inputs, instead of to single inputs, balances the number of monomials against their cost and gives 2^(O(√(n log n))). Symmetric circuits need size 2^(Ω(√n · log n)) [Pag26], reproved here: a small symmetric circuit has gates whose wires are constant outside few positions, and such gates cancel in orbits of permutations of order 2ʳ and 3ᵗ. The non-symmetric constructions are smaller, so symmetrization cannot transfer that bound to general circuits. They keep the symmetry of their blocks, however: every permutation of the inputs that maps blocks onto blocks permutes the gates. [Pag26, Theorem 1.2] bounds circuits with such two-level block symmetry by 2^(Ω(√(n/b) · log(n/b))) for blocks of size b, so with b = log n the construction is optimal for its symmetry, at depth two where the matching construction of [Pag26] has depth four.

**Majority.** Before this, the bounds for Majority that follow from the literature were Ω(n) gates and Ω(n log n) wires, by restriction to OR [Thé94, CGPT06]. Fix an input j and count the gates of odd output weight that read it. A ladder of t settings that reuse the same bits makes the effect of flipping j unique. Counting characters of the ternary channel allows t of order n/log n, and a product test over 𝔽₄ shows that Ω(t·r) gates read j, with r of order n/log n. So every input is read by Ω(n²/log² n) gates, which bounds s and, summed over the inputs, the wires. Thresholds and projections need only the step of the output test at θ. Other output moduli replace 𝔽₃ and 𝔽₄ by fields of characteristic q and 2. Song [Son26] independently obtained Ω(n²/log⁴ n) gates and Ω(n³/log⁴ n) wires, also by fixing one input, for weight tests modulo d with d prime to 6, which do not cover Majority.

## References

- [BST90] D. A. Mix Barrington, H. Straubing, D. Thérien. Non-uniform automata over groups. *Information and Computation* 89(2):109–132, 1990. [doi:10.1016/0890-5401(90)90007-5](https://doi.org/10.1016/0890-5401(90)90007-5).
- [Thé94] D. Thérien. Circuits constructed with MOD_q gates cannot compute AND in sublinear size. *Computational Complexity* 4(4):383–388, 1994. [doi:10.1007/BF01263425](https://doi.org/10.1007/BF01263425).
- [BBR94] D. A. Mix Barrington, R. Beigel, S. Rudich. Representing Boolean functions as polynomials modulo composite numbers. *Computational Complexity* 4(4):367–382, 1994. [doi:10.1007/BF01263424](https://doi.org/10.1007/BF01263424).
- [Cau96] H. Caussinus. A note on a theorem of Barrington, Straubing and Thérien. *Information Processing Letters* 58(1):31–33, 1996. [doi:10.1016/0020-0190(96)00029-4](https://doi.org/10.1016/0020-0190(96)00029-4).
- [TB98] G. Tardos, D. A. Mix Barrington. A lower bound on the MOD 6 degree of the OR function. *Computational Complexity* 7(2):99–108, 1998. [doi:10.1007/PL00001597](https://doi.org/10.1007/PL00001597), [PDF](https://www.renyi.hu/~tardos/david.pdf).
- [GT00] V. Grolmusz, G. Tardos. Lower bounds for (MOD p − MOD m) circuits. *SIAM Journal on Computing* 29(4):1209–1222, 2000. [doi:10.1137/S0097539798340850](https://doi.org/10.1137/S0097539798340850).
- [CGPT06] A. Chattopadhyay, N. Goyal, P. Pudlák, D. Thérien. Lower bounds for circuits with MOD_m gates. *FOCS* 2006, 709–718. [doi:10.1109/FOCS.2006.46](https://doi.org/10.1109/FOCS.2006.46).
- [CW09] A. Chattopadhyay, A. Wigderson. Linear systems over composite moduli. *FOCS* 2009, 43–52. [doi:10.1109/FOCS.2009.17](https://doi.org/10.1109/FOCS.2009.17).
- [ChW22] B. Chapman, R. R. Williams. Smaller ACC0 circuits for symmetric functions. *ITCS* 2022, LIPIcs 215, 38:1–38:19. [doi:10.4230/LIPIcs.ITCS.2022.38](https://doi.org/10.4230/LIPIcs.ITCS.2022.38).
- [IKK22] P. M. Idziak, P. Kawałek, J. Krzaczkowski. Complexity of modular circuits. *LICS* 2022, 32:1–32:11. [doi:10.1145/3531130.3533350](https://doi.org/10.1145/3531130.3533350), [arXiv:2106.02947](https://arxiv.org/abs/2106.02947).
- [Pag26] B. Pago. Optimal lower bounds for symmetric modular circuits. *ICALP* 2026, LIPIcs 374, 187:1–187:20. [doi:10.4230/LIPIcs.ICALP.2026.187](https://doi.org/10.4230/LIPIcs.ICALP.2026.187), [arXiv:2604.04760](https://arxiv.org/abs/2604.04760).
- [Wit26] J. A. Wittcop. Composite top, prime bottom: AND in depth-two MOD 6 circuits. Manuscript, November 2026. [academia.edu](https://www.academia.edu/181370153/Composite_Top_Prime_Bottom_AND_in_Depth_Two_MOD_6_Circuits).
- [Tom26] T. S. Tomar. Lower bounds for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth. Preprint, December 2026. [arXiv:2612.00720](https://arxiv.org/abs/2612.00720).
- [Son26] X. Song. Near-quadratic gate and near-cubic wire lower bounds for depth-two modulo-six circuits. Unrefereed, December 2026. [doi:10.5281/zenodo.25721206](https://doi.org/10.5281/zenodo.25721206).

## Contributions

The proofs and their Lean formalizations were produced by AI systems (GPT Astra 6.3), directed by the author, who chose the problems, set the acceptance criteria and reviewed the statements. Every theorem is checked by Lean's kernel.

## Citing

[CITATION.bib](CITATION.bib):

```bibtex
@misc{schoener2027mod6,
  author       = {Sch{\"o}ner, Sebastian},
  title        = {Depth-Two {MOD6} Circuits for {AND} and {Majority}: Lower Bounds in {Lean}},
  year         = {2027},
  howpublished = {\url{https://github.com/sschoener/mod6-and-bounds}},
  note         = {Lean 4 formalization, Mathlib v4.19.0}
}
```
