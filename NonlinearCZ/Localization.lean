module

public import Homogenization.Sobolev.Foundations.QuantitativeCutoff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open Homogenization MeasureTheory Set
open scoped Pointwise

namespace NonlinearCZ

/-- Average with respect to Lebesgue measure in the paper's coordinates. -/
noncomputable def ballAverage {n : ℕ} (x₀ : Vec n) (r : ℝ) (f : Vec n → ℝ) : ℝ :=
  (∫ x in euclideanBall x₀ r, f x) / volume.real (euclideanBall x₀ r)

private theorem ballVolume_finite {n : ℕ} (x₀ : Vec n) (r : ℝ) :
    volume (euclideanBall x₀ r) ≠ ⊤ :=
  ne_top_of_le_ne_top
    ((isCompact_euclideanClosedBall x₀ (abs_nonneg r)).measure_ne_top (μ := volume))
    (measure_mono (euclideanBall_subset_euclideanClosedBall_abs x₀ r))

private theorem ballVolume_pos {n : ℕ} (x₀ : Vec n) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (euclideanBall x₀ r) :=
  ENNReal.toReal_pos
    (ne_of_gt ((isOpen_euclideanBall x₀ r).measure_pos volume (euclideanBall_nonempty x₀ hr)))
    (ballVolume_finite x₀ r)

private theorem ballVolume_scale {n : ℕ} (x₀ : Vec n) {r : ℝ} (hr : 0 < r) :
    volume.real (euclideanBall x₀ r) =
      r ^ n * volume.real (euclideanBall (0 : Vec n) 1) := by
  have hdim : Module.finrank ℝ (Vec n) = n := by
    change Module.finrank ℝ (Fin n → ℝ) = n
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  unfold Measure.real
  rw [euclideanBall_eq_translateSet_smul_unit_of_pos x₀ hr,
    ← preimage_subRight_eq_translateSet]
  simp [sub_eq_add_neg, Measure.addHaar_smul, hdim, abs_of_nonneg (pow_nonneg hr.le n),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)]

/-- Euclidean squared norm of the cutoff gradient, expressed in coordinates.
The ambient type `Vec n` has the sup norm, so its derivative operator norm
must not be identified with the Euclidean gradient norm. -/
noncomputable def cutoffGradientSq {n : ℕ} (η : Vec n → ℝ) (x : Vec n) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ η x (basisVec i)) ^ 2

private theorem basisVec_norm_le_one {n : ℕ} (i : Fin n) : ‖basisVec i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 ?_
  intro j
  by_cases h : j = i <;> simp [basisVec, h]

private theorem cutoffGradientSq_le {n : ℕ} (η : Vec n → ℝ) (x : Vec n) :
    cutoffGradientSq η x ≤ (n : ℝ) * ‖fderiv ℝ η x‖ ^ 2 := by
  calc
    cutoffGradientSq η x ≤ ∑ _i : Fin n, ‖fderiv ℝ η x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := (fderiv ℝ η x).le_opNorm (basisVec i)
      have hm := mul_le_mul_of_nonneg_left (basisVec_norm_le_one i)
        (norm_nonneg (fderiv ℝ η x))
      have hh : ‖fderiv ℝ η x (basisVec i)‖ ≤ ‖fderiv ℝ η x‖ :=
        h.trans (by simpa only [mul_one] using hm)
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hh 2
    _ = _ := by simp [nsmul_eq_mul]

private theorem cutoffGradientSq_nonneg {n : ℕ} (η : Vec n → ℝ) (x : Vec n) :
    0 ≤ cutoffGradientSq η x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Abstract form of (3.10) ⇒ (3.3) at δ = 2. Here F, G, H stand for the
nonnegative squared flux derivative, shifted flux, and datum, respectively.
The cutoff inequality (3.10) is an explicit hypothesis, not a result of
this theorem. The output constant depends only on n and the input C. -/
theorem localizeQuadratic {n : ℕ} (x₀ : Vec n) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (F G H : Vec n → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) (hH : ∀ x, 0 ≤ H x)
    (iF : IntegrableOn F (euclideanBall x₀ (2 * R)) volume)
    (iG : IntegrableOn G (euclideanBall x₀ (2 * R)) volume)
    (iH : IntegrableOn H (euclideanBall x₀ (2 * R)) volume)
    (hCut : ∀ η : QuantitativeBallCutoff x₀ R (2 * R),
      (∫ x in euclideanBall x₀ (2 * R), η x ^ 2 * F x) ≤
        C * (∫ x in euclideanBall x₀ (2 * R), cutoffGradientSq η.toFun x * G x) +
        C * (∫ x in euclideanBall x₀ (2 * R), η x ^ 2 * H x)) :
    ballAverage x₀ R F ≤
      ((2 : ℝ) ^ n * C * max ((n : ℝ) * quantitativeBallCutoffGradientConst n ^ 2) 1) / R ^ 2 *
        ballAverage x₀ (2 * R) G +
      ((2 : ℝ) ^ n * C * max ((n : ℝ) * quantitativeBallCutoffGradientConst n ^ 2) 1) *
        ballAverage x₀ (2 * R) H := by
  let S := euclideanBall x₀ R
  let T := euclideanBall x₀ (2 * R)
  have hRT : R < 2 * R := by linarith
  have hST : S ⊆ T := euclideanBall_subset_euclideanBall hR.le hRT
  have hS : MeasurableSet S := (isOpen_euclideanBall _ _).measurableSet
  let η := QuantitativeBallCutoff.canonical x₀ R (2 * R) hR hRT
  let D := (n : ℝ) * quantitativeBallCutoffGradientConst n ^ 2 / R ^ 2
  have hη : ∀ x, η x ^ 2 ≤ 1 := fun x => by
    nlinarith [η.nonneg x, η.le_one x, mul_nonneg (η.nonneg x) (sub_nonneg.mpr (η.le_one x))]
  have hd : ∀ x, cutoffGradientSq η.toFun x ≤ D := by
    intro x
    have hh := η.gradient_bound x
    rw [show 2 * R - R = R by ring] at hh
    dsimp [D]
    rw [mul_div_assoc, ← div_pow]
    exact (cutoffGradientSq_le η.toFun x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) (Nat.cast_nonneg n))
  have hmη : AEStronglyMeasurable (fun x => η x ^ 2) (volume.restrict T) :=
    (η.smooth.continuous.pow 2).aestronglyMeasurable
  have hmd : AEStronglyMeasurable (cutoffGradientSq η.toFun) (volume.restrict T) := by
    apply Continuous.aestronglyMeasurable
    unfold cutoffGradientSq
    exact continuous_finsetSum _ fun i _ =>
      ((η.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have iweighted {f : Vec n → ℝ} (hf : IntegrableOn f T volume) (hf₀ : ∀ x, 0 ≤ f x) :
      IntegrableOn (fun x => η x ^ 2 * f x) T :=
    Integrable.mono_nonneg (f := fun x => η x ^ 2 * f x) hf
      (hmη.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hf₀ x))
      (ae_of_all _ fun x => by simpa using mul_le_mul_of_nonneg_right (hη x) (hf₀ x))
  have idG : IntegrableOn (fun x => D * G x) T := iG.const_mul _
  have idweighted : IntegrableOn (fun x => cutoffGradientSq η.toFun x * G x) T :=
    idG.mono_nonneg (hmd.mul iG.aestronglyMeasurable)
      (ae_of_all _ fun x => mul_nonneg (cutoffGradientSq_nonneg _ x) (hG x))
      (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (hd x) (hG x))
  have hI : (∫ x in S, F x) ≤ ∫ x in T, η x ^ 2 * F x := by
    have hi := iweighted iF hF
    calc
      (∫ x in S, F x) = ∫ x in S, η x ^ 2 * F x := by
        apply setIntegral_congr_fun hS
        intro x hx
        change F x = η x ^ 2 * F x
        rw [η.eq_one_on_inner x hx, one_pow, one_mul]
      _ ≤ ∫ x in T, η x ^ 2 * F x :=
        setIntegral_mono_set hi
          (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hF x)) (ae_of_all _ hST)
  have hII : (∫ x in T, cutoffGradientSq η.toFun x * G x) ≤ D * ∫ x in T, G x := by
    rw [← integral_const_mul]
    exact setIntegral_mono idweighted idG fun x => mul_le_mul_of_nonneg_right (hd x) (hG x)
  have hIII : (∫ x in T, η x ^ 2 * H x) ≤ ∫ x in T, H x :=
    setIntegral_mono (iweighted iH hH) iH fun x => by
      simpa using mul_le_mul_of_nonneg_right (hη x) (hH x)
  have hraw : (∫ x in S, F x) ≤ C * (D * ∫ x in T, G x) + C * ∫ x in T, H x :=
    hI.trans ((hCut η).trans (add_le_add
      (mul_le_mul_of_nonneg_left hII hC) (mul_le_mul_of_nonneg_left hIII hC)))
  have vS : 0 < volume.real S := ballVolume_pos x₀ hR
  have vT : 0 < volume.real T := ballVolume_pos x₀ (by linarith)
  have scale : volume.real T = (2 : ℝ) ^ n * volume.real S := by
    dsimp [S, T]
    rw [ballVolume_scale x₀ (show 0 < 2 * R by linarith), ballVolume_scale x₀ hR, mul_pow]
    ring
  change (∫ x in S, F x) / volume.real S ≤ _
  have eG : (∫ x in T, G x) = volume.real T * ballAverage x₀ (2 * R) G := by
    unfold ballAverage
    change _ = volume.real T * ((∫ x in T, G x) / volume.real T)
    field_simp [vT.ne']
  have eH : (∫ x in T, H x) = volume.real T * ballAverage x₀ (2 * R) H := by
    unfold ballAverage
    change _ = volume.real T * ((∫ x in T, H x) / volume.real T)
    field_simp [vT.ne']
  have hGavg : 0 ≤ ballAverage x₀ (2 * R) G :=
    div_nonneg (setIntegral_nonneg (isOpen_euclideanBall _ _).measurableSet fun x _ => hG x) vT.le
  have hHavg : 0 ≤ ballAverage x₀ (2 * R) H :=
    div_nonneg (setIntegral_nonneg (isOpen_euclideanBall _ _).measurableSet fun x _ => hH x) vT.le
  refine (div_le_div_of_nonneg_right hraw vS.le).trans ?_
  rw [eG, eH, scale]
  have hEq :
      (C * (D * (2 ^ n * volume.real S * ballAverage x₀ (2 * R) G)) +
        C * (2 ^ n * volume.real S * ballAverage x₀ (2 * R) H)) / volume.real S =
      ((2 : ℝ) ^ n * C * ((n : ℝ) * quantitativeBallCutoffGradientConst n ^ 2)) / R ^ 2 *
        ballAverage x₀ (2 * R) G + ((2 : ℝ) ^ n * C) * ballAverage x₀ (2 * R) H := by
    dsimp [D]
    field_simp [vS.ne', hR.ne']
  rw [hEq]
  have hcoef : 0 ≤ (2 : ℝ) ^ n * C := mul_nonneg (by positivity) hC
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hGavg)
    (mul_le_mul_of_nonneg_right ?_ hHavg)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hcoef) (sq_nonneg _)
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (le_max_right ((n : ℝ) * quantitativeBallCutoffGradientConst n ^ 2) 1) hcoef

end NonlinearCZ
