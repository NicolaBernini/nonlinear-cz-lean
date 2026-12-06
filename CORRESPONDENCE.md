# Paper-to-Lean map: quadratic estimate

Source: De Filippis–Kuusi–Mingione, *Nonlinear Calderón–Zygmund theorems*,
[arXiv:2612.00590v1, Proposition 3.2 and proof](https://arxiv.org/pdf/2612.00590v1#page=13).

The entry point is [`conditionalQuadratic33`](NonlinearCZ/QuadraticEstimate.lean).
It proves the ball inequality (3.3) at **δ = 2 and s > 0** under the
explicit regularity and structural inputs listed below. No cutoff inequality
is assumed. The constant depends only on dimension and the numerical
structural constants, not on the solution, radii, shift or regularization.

| Paper step | Lean |
| --- | --- |
| Identify the weak derivative of the composed flux | [`weakChainRuleVector_boundedInput_entries`](NonlinearCZ/WeakChainRule.lean) and [`weakFluxJacobian_hasWeakGradient`](NonlinearCZ/QuadraticEstimate.lean) |
| The Jacobian of the regularized power map, (3.4) | [`regularizedPower_derivative_entries`](NonlinearCZ/TraceBalance.lean) |
| Differentiate the weak equation and use the exact zero-trace Sobolev test, (3.7) | [`testEquation37`](NonlinearCZ/SobolevTest.lean) |
| Sum the tested equations and identify the principal trace | [`testBalanceWithTrace37`](NonlinearCZ/TraceBalance.lean) |
| Trace coercivity and the two bounds in (3.8) | [`pointwiseCoercivity38`](NonlinearCZ/MatrixCoercivity.lean), [`integratedCoercivity38`](NonlinearCZ/IntegratedCoercivity.lean) |
| Bound the residual terms and absorb them, (3.9)–(3.10) | [`pointwiseResidualBounds` and `caccioppoli310`](NonlinearCZ/Caccioppoli.lean) |
| Quantitative cutoff and concentric volume scaling, δ = 2 in (3.3) | [`localizeQuadratic`](NonlinearCZ/Localization.lean), composed with (3.10) in [`conditionalQuadratic33`](NonlinearCZ/QuadraticEstimate.lean) |

## What remains an input

- The original weak equation on the outer ball, bounded H¹ components for
  Du from (3.2), an L² datum, and a.e. symmetry of the supplied weak Hessian.
  The local regularity argument yielding (3.2) is not formalized here.
- The coercivity and upper bounds on the flux derivative from (2.1),
  the lower bound on B from (3.5), and the shifted-power and Jacobian
  comparisons (2.9) and (3.6), with explicit constants `M` and `B₀`.
  The final theorem retains these comparisons as hypotheses; it does not
  derive all of them from the constitutive assumptions.
- A vector ξ such that a(ξ) = a₀. Surjectivity of the constitutive map is
  not formalized here.

No claim is made for δ ≠ 2, s = 0, the measure-data case or the full paper.

## Verify

Run `lake build` with the pinned toolchain and dependencies. For the axiom
audit, import `NonlinearCZ` in Lean and run
`#print axioms NonlinearCZ.conditionalQuadratic33`.
