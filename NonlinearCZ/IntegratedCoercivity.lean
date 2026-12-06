module

public import NonlinearCZ.MatrixCoercivity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Matrix

namespace NonlinearCZ

/-- Integrated form of (3.8) once the differential quantities have been
identified. For the paper, take `μ` to be volume restricted to the outer
ball, `A` the pointwise Jacobian of the constitutive map evaluated at
`Du`, `H` the weak Hessian, `J` the weak Jacobian of the composed flux,
and `B` the linearizing matrix. The identity `J = A * H` is an explicit
a.e. hypothesis: this theorem does not prove the weak chain rule. -/
theorem integratedCoercivity38 {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [DecidableEq ι] (μ : Measure X) {p L : ℝ} (hp : 1 < p) (hL : 0 < L)
    (η w : X → ℝ) (A H B J : X → Matrix ι ι ℝ)
    (hstruct : ∀ᵐ x ∂μ,
      0 ≤ w x ∧ (H x)ᵀ = H x ∧ J x = A x * H x ∧
      (symmetricPart (A x) - (w x / L) • (1 : Matrix ι ι ℝ)).PosSemidef ∧
      (B x - (min 1 (p - 1) * w x) • (1 : Matrix ι ι ℝ)).PosSemidef ∧
      (∀ v, coordinateSq (A x *ᵥ v) ≤ (L * w x) ^ 2 * coordinateSq v))
    (iTrace : Integrable (fun x => η x ^ 2 * (A x * H x * B x * H x).trace) μ)
    (iHessian : Integrable (fun x => η x ^ 2 * w x ^ 2 * frobeniusSq (H x)) μ)
    (iFlux : Integrable (fun x => η x ^ 2 * frobeniusSq (J x)) μ) :
    (min 1 (p - 1) / L ^ 3 * ∫ x, η x ^ 2 * frobeniusSq (J x) ∂μ) ≤
      (min 1 (p - 1) / L * ∫ x, η x ^ 2 * w x ^ 2 * frobeniusSq (H x) ∂μ) ∧
    (min 1 (p - 1) / L * ∫ x, η x ^ 2 * w x ^ 2 * frobeniusSq (H x) ∂μ) ≤
      ∫ x, η x ^ 2 * (A x * H x * B x * H x).trace ∂μ := by
  let cF := min 1 (p - 1) / L ^ 3
  let cH := min 1 (p - 1) / L
  have pointwise : ∀ᵐ x ∂μ,
      cF * (η x ^ 2 * frobeniusSq (J x)) ≤ cH * (η x ^ 2 * w x ^ 2 * frobeniusSq (H x)) ∧
      cH * (η x ^ 2 * w x ^ 2 * frobeniusSq (H x)) ≤ η x ^ 2 * (A x * H x * B x * H x).trace := by
    filter_upwards [hstruct] with x hx
    obtain ⟨hw, hH, hJ, hA, hB, hOp⟩ := hx
    obtain ⟨hFH, hHT⟩ := pointwiseCoercivity38 (A x) (H x) (B x) hp hL hw hH hA hB hOp
    constructor
    · calc
        _ = η x ^ 2 * (cF * frobeniusSq (A x * H x)) := by rw [hJ]; ring
        _ ≤ η x ^ 2 * (cH * w x ^ 2 * frobeniusSq (H x)) :=
          mul_le_mul_of_nonneg_left hFH (sq_nonneg _)
        _ = _ := by ring
    · calc
        _ = η x ^ 2 * (cH * w x ^ 2 * frobeniusSq (H x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hHT (sq_nonneg _)
  have heF := integral_mono_ae (iFlux.const_mul cF) (iHessian.const_mul cH)
    (pointwise.mono fun _ hx => hx.1)
  have heH := integral_mono_ae (iHessian.const_mul cH) iTrace
    (pointwise.mono fun _ hx => hx.2)
  simpa only [integral_const_mul, cF, cH] using And.intro heF heH

end NonlinearCZ
