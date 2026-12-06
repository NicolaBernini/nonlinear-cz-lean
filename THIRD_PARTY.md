# Source and dependency credits

- **Mathematical source:** Cristiana De Filippis, Tuomo Kuusi, and Giuseppe
  Mingione, *Nonlinear Calderón–Zygmund theorems*, [arXiv:2612.00590v1](https://arxiv.org/abs/2612.00590v1).
  Proposition 3.2 and its proof supply the mathematical argument. The paper
  itself is not included in this repository.
- **CoarseGraining:** Scott N. Armstrong and Tuomo Kuusi.
  [Pinned revision and license](https://github.com/scottnarmstrong/CoarseGraining/blob/310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be/LICENSE)
  (Apache-2.0). The pilot uses its domain, Sobolev, smooth approximation,
  weak-gradient and quantitative-cutoff infrastructure. The
  [scalar chain rule](https://github.com/scottnarmstrong/CoarseGraining/blob/310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be/Homogenization/Sobolev/Truncation/Approx.lean#L146-L154)
  is a precedent for the finite-input version here.
- **Mathlib:** Lean mathematical library contributors.
  [Pinned revision and license](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/LICENSE)
  (Apache-2.0); resolved through CoarseGraining and pinned in the manifest.

The dependencies are fetched by Lake; their source trees and caches are not
bundled. Their licenses do not by themselves license the pilot's code.

**Related formalization, not a dependency:** Armstrong, Kuusi and Amélie
Loher's [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean/tree/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002)
includes a [scalar-input weak chain rule in W¹,ᵖ](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Sobolev/W1p/Composition.lean#L143-L155).
The pilot's rule instead treats finitely many H¹ input components; it makes
no claim for arbitrary Sobolev exponents or priority.
