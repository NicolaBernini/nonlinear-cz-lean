# A Lean formalization of a conditional Calderón–Zygmund estimate

This independent Lean 4 pilot formalizes estimate (3.3) in Proposition 3.2 of
Cristiana De Filippis, Tuomo Kuusi, and Giuseppe Mingione,
[*Nonlinear Calderón–Zygmund theorems*](https://arxiv.org/abs/2612.00590v1),
at **δ = 2 and s > 0**, under explicit regularity and structural hypotheses.

Start with [`NonlinearCZ.conditionalQuadratic33`](NonlinearCZ/QuadraticEstimate.lean).
It derives the Sobolev test calculation and the Caccioppoli inequality (3.10)
from the weak equation and the stated hypotheses, then proves the concentric
ball estimate (3.3). The [paper-to-Lean map](CORRESPONDENCE.md) lists each
checked step and the hypotheses left as inputs. This is not a formalization
of the full proposition or paper.

## Reproduce

Install [elan](https://github.com/leanprover/elan), then run from the project root:

```sh
lake exe cache get  # optional, to reuse Mathlib build products
lake build
bash scripts/check-axioms.sh
```

The Lean toolchain and exact dependency revisions are pinned. The axiom
check covers the main estimate and the standalone finite-input weak
Sobolev chain rule. It rejects dependencies outside Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`.

## Reusable lemma

[`weakChainRuleVectorInput`](NonlinearCZ/WeakChainRule.lean) treats a finite
family of H¹ inputs on an open bounded convex domain with a C¹ outer map
whose derivative is globally bounded. The same file provides vector-output
and bounded-input variants. It builds on CoarseGraining's approximation and
weak-gradient infrastructure and does not depend on the PDE calculation.

## Credits and citation

The original analysis is due to De Filippis, Kuusi, and Mingione. This
independent formalization uses [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining)
by Scott N. Armstrong and Tuomo Kuusi and the Lean community's
[Mathlib](https://github.com/leanprover-community/mathlib4).
See [dependency credits](THIRD_PARTY.md) and [citation metadata](CITATION.cff).
Cite the original paper for the mathematics and the tagged software release
for the Lean artifact.

AI tools assisted with drafting and implementing the formalization.
The checked result is the Lean theorem as stated, with its explicit hypotheses.

## License

The pilot is released under the [Apache License 2.0](LICENSE).
Copyright 2026 Nicola Bernini. Dependencies retain their own licenses.
