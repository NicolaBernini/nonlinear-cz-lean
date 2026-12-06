module

public import NonlinearCZ.Caccioppoli

@[expose] public section

open Homogenization MeasureTheory Matrix
open scoped ENNReal

namespace NonlinearCZ

/-- The project uses a sup norm on the carrier and an explicit Euclidean ball.
Compactness of the Euclidean closed ball gives boundedness in that carrier. -/
theorem euclideanBall_isOpenBoundedConvex {d : ℕ} (x₀ : Vec d) (R : ℝ) :
    IsOpenBoundedConvexDomain (euclideanBall x₀ R) := by
  refine ⟨isOpen_euclideanBall _ _, ?_, convex_euclideanBall _ _⟩
  obtain ⟨Q, hQ⟩ := (isCompact_euclideanClosedBall x₀ (abs_nonneg R)).isBounded.exists_norm_le
  refine ⟨max Q 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx i => ?_⟩
  calc
    |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x‖ := norm_le_pi_norm x i
    _ ≤ Q := hQ x (euclideanBall_subset_euclideanClosedBall_abs x₀ R hx)
    _ ≤ _ := le_max_left _ _

/-- Matrix J with flux-component rows and spatial weak-derivative columns. -/
noncomputable def weakFluxJacobian {d : ℕ} {U : Set (Vec d)}
    (v : Fin d → H1Function U) (a : Vec d → Vec d) (x : Vec d) :
    Matrix (Fin d) (Fin d) ℝ :=
  let H : Matrix (Fin d) (Fin d) ℝ := fun j i => (v j).grad x i
  derivativeMatrix (fderiv ℝ a (fun j => v j x)) * H

theorem weakFluxJacobian_apply {d : ℕ} {U : Set (Vec d)}
    (v : Fin d → H1Function U) (a : Vec d → Vec d) (x : Vec d) (i k : Fin d) :
    weakFluxJacobian v a x i k =
      (fderiv ℝ a (fun j => v j x) (fun j => (v j).grad x k)) i := by
  let H : Matrix (Fin d) (Fin d) ℝ := fun j i => (v j).grad x i
  exact derivativeMatrix_mul_apply (fderiv ℝ a (fun j => v j x)) H i k

theorem weakFluxJacobian_hasWeakGradient {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v : Fin d → H1Function U)
    {a : Vec d → Vec d} (ha : ContDiff ℝ 1 a) {r : ℝ} (hr : 0 < r)
    (hRange : ∀ᵐ x ∂volumeMeasureOn U,
      (fun j => (v j).toFun x) ∈ euclideanBall (0 : Vec d) r) (i : Fin d) :
    HasWeakGradientOn U (fun x => a (fun j => v j x) i) (fun x k => weakFluxJacobian v a x i k) := by
  simp only [weakFluxJacobian_apply]
  exact weakChainRuleVector_boundedInput hU v ha hr hRange i

/-- One constant for both terms of the quadratic ball estimate. -/
noncomputable def quadraticBallConstant (d : ℕ) (p L M B₀ : ℝ) : ℝ :=
  (2 : ℝ) ^ d * caccioppoliConstant d p L M B₀ *
    max ((d : ℝ) * quantitativeBallCutoffGradientConst d ^ 2) 1

/-- Conditional form of (3.3) at δ = 2 for s > 0. No cutoff or
Caccioppoli estimate is assumed: (3.10) is proved from the weak
equation and fed into quantitative localization. The regularity
of Du, the weak Hessian symmetry and the structural comparisons
used by the paper are explicit inputs. The flux shift is any a₀
for which a preimage ξ is supplied. -/
theorem conditionalQuadratic33 {d : ℕ} (x₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (v : Fin d → H1Function (euclideanBall x₀ (2 * R)))
    {a : Vec d → Vec d} (ha : ContDiff ℝ 1 a) {r : ℝ} (hr : 0 < r)
    (hRange : ∀ᵐ x ∂volumeMeasureOn (euclideanBall x₀ (2 * R)),
      (fun j => (v j).toFun x) ∈ euclideanBall (0 : Vec d) r)
    {f : Vec d → ℝ} (hf : MemL2On (euclideanBall x₀ (2 * R)) f)
    (h : let U := euclideanBall x₀ (2 * R)
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin d, ∫ x in U, (fderiv ℝ φ x) (basisVec i) * a (fun j => v j x) i) =
        ∫ x in U, f x * φ x)
    {p L M B₀ : ℝ} (hp : 1 < p) (hL : 0 < L) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    {s : ℝ} (hs : 0 < s) (ξ a₀ : Vec d) (hξ : a ξ = a₀) (w : Vec d → ℝ)
    (hstruct :
      let V : Vec d → Vec d := fun x j => v j x
      let G := regularizedPower (d := d) p s
      let H : Vec d → Matrix (Fin d) (Fin d) ℝ := fun x j i => (v j).grad x i
      let A := fun x => derivativeMatrix (fderiv ℝ a (V x))
      let B := fun x => derivativeMatrix (fderiv ℝ G (V x))
      ∀ᵐ x ∂volumeMeasureOn (euclideanBall x₀ (2 * R)), 0 ≤ w x ∧ (H x)ᵀ = H x ∧
        (symmetricPart (A x) - (w x / L) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
        (B x - (min 1 (p - 1) * w x) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
        (∀ z, coordinateSq (A x *ᵥ z) ≤ (L * w x) ^ 2 * coordinateSq z) ∧
        coordinateSq (G (V x) - G ξ) ≤ M ^ 2 * coordinateSq (a (V x) - a ξ) ∧
        frobeniusSq (B x * H x) ≤ B₀ ^ 2 * frobeniusSq (A x * H x)) :
    let V : Vec d → Vec d := fun x j => v j x
    let C := quadraticBallConstant d p L M B₀
    0 ≤ C ∧
    ballAverage x₀ R (fun x => frobeniusSq (weakFluxJacobian v a x)) ≤
      C / R ^ 2 * ballAverage x₀ (2 * R) (fun x => coordinateSq (a (V x) - a₀)) +
      C * ballAverage x₀ (2 * R) (fun x => f x ^ 2) := by
  let U := euclideanBall x₀ (2 * R)
  let μ := volumeMeasureOn U
  let V : Vec d → Vec d := fun x j => v j x
  let F : Vec d → ℝ := fun x => frobeniusSq (weakFluxJacobian v a x)
  let G : Vec d → ℝ := fun x => coordinateSq (a (V x) - a₀)
  let D : Vec d → ℝ := fun x => f x ^ 2
  let C := caccioppoliConstant d p L M B₀
  have hU := euclideanBall_isOpenBoundedConvex x₀ (2 * R)
  have : IsFiniteMeasure μ := hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hC : 0 ≤ C := by
    have hc : 0 < min 1 (p - 1) / L ^ 3 :=
      div_pos (lt_min zero_lt_one (sub_pos.mpr hp)) (by positivity)
    dsimp [C, caccioppoliConstant]
    positivity
  have iJ (i k : Fin d) : MemLp (fun x => weakFluxJacobian v a x i k) 2 μ := by
    simp only [weakFluxJacobian_apply]
    exact (boundedCompositionH1 hU v ha hr hRange i).gradMemL2 k
  have ig (i : Fin d) : MemLp (fun x => (a (V x) - a₀) i) 2 μ :=
    (boundedCompositionH1 hU v ha hr hRange i).memL2.sub (memLp_const (a₀ i))
  have hsquare {g : Vec d → ℝ} (hg : MemLp g 2 μ) :
      Integrable (fun x => g x ^ 2) μ := by
    simpa only [pow_two] using (memLp_one_iff_integrable.mp (hg.fun_mul (r := 1) hg))
  have iF : IntegrableOn F U := by
    simp_rw [F, frobeniusSq_eq_sum_columns, coordinateSq]
    exact integrable_finsetSum Finset.univ (fun k _ =>
      integrable_finsetSum Finset.univ (fun i _ => hsquare (iJ i k)))
  have iG : IntegrableOn G U := by
    simp_rw [G, coordinateSq]
    exact integrable_finsetSum Finset.univ (fun i _ => hsquare (ig i))
  have iD : IntegrableOn D U := hsquare hf
  have hF (x : Vec d) : 0 ≤ F x := by
    simp_rw [F, frobeniusSq_eq_sum_columns, coordinateSq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG (x : Vec d) : 0 ≤ G x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by positivity) hC) ((by positivity : 0 ≤ (1 : ℝ)).trans (le_max_right _ _))
  · exact localizeQuadratic x₀ hR hC F G D hF hG (fun _ => sq_nonneg _) iF iG iD (fun η => by
      have hh := (caccioppoli310 hU v ha hr hRange hf h hp hL hM hB₀ hs ξ w
        hstruct η.smooth η.hasCompactSupport η.support_subset η.nonneg).2
      simpa only [hξ, F, G, D, C, V, weakFluxJacobian] using hh)

end NonlinearCZ
