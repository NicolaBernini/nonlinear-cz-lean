module

public import NonlinearCZ.WeakChainRule
public import Homogenization.Sobolev.H1.Algebra.Membership
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open Homogenization MeasureTheory Filter Topology
open scoped ENNReal

namespace NonlinearCZ

/-- Distributional identities with L² coefficients extend from smooth tests
to zero-trace H¹ tests. This uses actual smooth compactly supported approximants
and continuity of the L² pairings, not pointwise differentiability of the test. -/
theorem extendGradientTest {d : ℕ} {U : Set (Vec d)}
    {A : Vec d → Vec d} (hA : ∀ i, MemL2On U (fun x => A x i))
    (h : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin d, ∫ x in U, (fderiv ℝ φ x) (basisVec i) * A x i) = 0)
    (v : H10Function U) :
    (∑ i : Fin d, ∫ x in U, v.grad x i * A x i) = 0 := by
  have hc (i : Fin d) : Tendsto
      (fun n => ∫ x in U, (fderiv ℝ (v.approx n) x) (basisVec i) * A x i)
      atTop (𝓝 (∫ x in U, v.grad x i * A x i)) := by
    refine tendsto_setIntegral_mul_of_tendsto_eLpNorm_two (hA i) (fun n => ?_)
      (v.gradMemL2 i) (v.tendsto_approx_grad i)
    exact (((v.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
      |>.memLp_of_hasCompactSupport
        ((v.approx_hasCompactSupport n).fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict U
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => hc i)
  have he (n : ℕ) := h (v.approx n) (v.approx_smooth n) (v.approx_hasCompactSupport n)
    (v.approx_support_subset n)
  exact tendsto_nhds_unique hs (tendsto_const_nhds.congr (fun n => (he n).symm))

private theorem grad_ae_eq_of_toFun_eq {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v w : H1Function U) (h : v.toFun = w.toFun)
    (i : Fin d) : ∀ᵐ x ∂volumeMeasureOn U, v.grad x i = w.grad x i := by
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  let f : Vec d → ℝ := fun x => v.grad x i - w.grad x i
  have hf : IntegrableOn f U := ((v.gradMemL2 i).sub (w.gradMemL2 i)).integrable (by norm_num)
  have hz := hU.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    hf.locallyIntegrableOn (fun φ hs hc hsub => by
      have hv := v.hasWeakGradient i φ hs hc hsub
      have hw := w.hasWeakGradient i φ hs hc hsub
      rw [h, hw] at hv
      have hφ := (hs.continuous.memLp_of_hasCompactSupport (μ := volume) hc).restrict U
        (p := (2 : ℝ≥0∞))
      have hi (z : H1Function U) : IntegrableOn (fun x => z.grad x i * φ x) U :=
        memLp_one_iff_integrable.mp ((z.gradMemL2 i).fun_mul (r := 1) hφ)
      have hr : (fun x => φ x • f x) =ᵐ[volume]
          U.indicator (fun x => v.grad x i * φ x - w.grad x i * φ x) := by
        filter_upwards with x
        by_cases hx : x ∈ U
        · simp [hx, f, smul_eq_mul]; ring
        · have hzφ : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hsub hm))
          simp [hx, hzφ]
      rw [integral_congr_ae hr, integral_indicator hU.isOpen.measurableSet,
        integral_sub (hi v) (hi w)]
      linarith)
  rw [volumeMeasureOn, ae_restrict_iff' hU.isOpen.measurableSet]
  filter_upwards [hz] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

/-- A squared spatial cutoff times any H¹ difference is a zero-trace test.
The returned gradient is identified a.e., so it can be substituted into
integrals. -/
theorem squaredCutoffTest {d : ℕ} {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (v : H1Function U) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U) :
    ∃ φ : H10Function U, φ.toFun = (fun x => η x ^ 2 * v x) ∧
      ∀ i, ∀ᵐ x ∂volumeMeasureOn U,
        φ.grad x i = η x ^ 2 * v.grad x i +
          2 * η x * (fderiv ℝ η x) (basisVec i) * v x := by
  let ψ : Vec d → ℝ := fun x => η x ^ 2
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hη.pow 2
  have hψsub : tsupport ψ ⊆ tsupport η := by
    apply closure_mono
    intro x hx hn
    exact hx (by simp [ψ, hn])
  have hψc : HasCompactSupport ψ := hηc.of_isClosed_subset isClosed_closure hψsub
  obtain ⟨φ, hφ⟩ := memH10_mul_of_contDiff_hasCompactSupport hU hψ hψc
    (hψsub.trans hηs) v.memH1
  let w := v.mulContDiffHasCompactSupport hψ hψc
  have he : φ.toH1Function.toFun = w.toFun := by
    rw [hφ, H1Function.mulContDiffHasCompactSupport_toFun]
  refine ⟨φ, hφ, fun i => ?_⟩
  filter_upwards [grad_ae_eq_of_toFun_eq hU φ.toH1Function w he i] with x hx
  rw [hx, H1Function.mulContDiffHasCompactSupport_grad]
  have hfd : HasFDerivAt ψ
      ((2 * η x) • fderiv ℝ η x) x := by
    convert ((hη.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)).pow 2 using 1
    norm_num
  dsimp only
  rw [hfd.fderiv]
  simp [ψ, smul_eq_mul]
  ring


/-- Package the bounded-input chain rule and its L² estimates as actual
H¹ representatives. With G = a these are the flux components; with G
the regularized power map they supply the nonlinear test. -/
noncomputable def boundedCompositionH1 {d m l : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v : Fin m → H1Function U)
    {G : Vec m → Vec l} (hG : ContDiff ℝ 1 G) {r : ℝ} (hr : 0 < r)
    (hRange : ∀ᵐ x ∂volumeMeasureOn U,
      (fun k => (v k).toFun x) ∈ euclideanBall (0 : Vec m) r)
    (j : Fin l) : H1Function U := by
  let μ := volumeMeasureOn U
  have : IsFiniteMeasure μ := hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  let V : Vec d → Vec m := fun x k => (v k).toFun x
  let η := QuantitativeBallCutoff.canonical (0 : Vec m) r (2 * r) hr (by linarith)
  let F : Vec m → Vec l := fun z => η z • G z
  have hF : ContDiff ℝ 1 F := (η.smooth.of_le (by simp)).smul hG
  have hc : HasCompactSupport F := η.hasCompactSupport.smul_right
  have hEq : Set.EqOn F G (euclideanBall (0 : Vec m) r) := by
    intro z hz
    dsimp [F]
    rw [η.eq_one_on_inner z hz, one_smul]
  have hae : ∀ᵐ x ∂μ, F (V x) = G (V x) ∧ fderiv ℝ F (V x) = fderiv ℝ G (V x) := by
    filter_upwards [hRange] with x hx
    refine ⟨hEq hx, Filter.EventuallyEq.fderiv_eq ?_⟩
    exact Filter.eventually_of_mem ((isOpen_euclideanBall _ _).mem_nhds hx) hEq
  have hV : MemLp V 2 μ := MemLp.of_eval (fun k => (v k).memL2)
  refine ⟨fun x => G (V x) j,
    fun x i => (fderiv ℝ G (V x) (fun k => (v k).grad x i)) j, ?_, ?_,
    weakChainRuleVector_boundedInput hU v hG hr hRange j⟩
  · obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hF.continuous
    have hm : MemLp (fun x => F (V x) j) 2 μ := by
      refine MemLp.of_le (memLp_const (max M 0))
        (((continuous_apply j).comp hF.continuous).comp_aestronglyMeasurable hV.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs (max M 0), abs_of_nonneg (le_max_right M 0)]
      exact (norm_le_pi_norm _ _).trans ((hM _).trans (le_max_left M 0))
    refine (memLp_congr_ae ?_).mp hm
    filter_upwards [hae] with x hx
    rw [hx.1]
  · intro i
    obtain ⟨C, hC⟩ :=
      (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hF.continuous_fderiv (by norm_num))
    let Z : Vec d → Vec m := fun x k => (v k).grad x i
    have hZ : MemLp Z 2 μ := MemLp.of_eval (fun k => (v k).gradMemL2 i)
    have hD : AEStronglyMeasurable (fun x => fderiv ℝ F (V x)) μ :=
      (hF.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hV.aestronglyMeasurable
    have hm : MemLp (fun x => (fderiv ℝ F (V x) (Z x)) j) 2 μ := by
      refine MemLp.of_le ((hZ.const_smul (max C 0)).norm) ?_ ?_
      · exact ((continuous_apply j).comp (continuous_fst.clm_apply continuous_snd :
          Continuous (fun t : (Vec m →L[ℝ] Vec l) × Vec m => t.1 t.2))).comp_aestronglyMeasurable
          (hD.prodMk hZ.aestronglyMeasurable)
      · filter_upwards with x
        rw [norm_norm, Pi.smul_apply, norm_smul, Real.norm_eq_abs (max C 0), abs_of_nonneg (le_max_right C 0)]
        exact (norm_le_pi_norm _ _).trans (((fderiv ℝ F (V x)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left C 0)) (norm_nonneg _)))
    refine (memLp_congr_ae ?_).mp hm
    filter_upwards [hae] with x hx
    rw [hx.2]

/-- The admissible test for (3.7): a squared cutoff times a component of
the regularized power map of the weak gradient, shifted by a constant.
The map G is kept general; its smoothness and the bounded range of the
input remain explicit. -/
theorem nonlinearSobolevTest {d m l : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v : Fin m → H1Function U)
    {G : Vec m → Vec l} (hG : ContDiff ℝ 1 G) {r : ℝ} (hr : 0 < r)
    (hRange : ∀ᵐ x ∂volumeMeasureOn U,
      (fun k => (v k).toFun x) ∈ euclideanBall (0 : Vec m) r)
    (j : Fin l) (ξ : Vec m) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U) :
    let V : Vec d → Vec m := fun x k => (v k).toFun x
    ∃ φ : H10Function U, φ.toFun = (fun x => η x ^ 2 * (G (V x) j - G ξ j)) ∧
      ∀ i, ∀ᵐ x ∂volumeMeasureOn U,
        φ.grad x i = η x ^ 2 * (fderiv ℝ G (V x) (fun k => (v k).grad x i)) j +
          2 * η x * (fderiv ℝ η x) (basisVec i) * (G (V x) j - G ξ j) := by
  dsimp only
  let c : H1Function U := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
    (f := fun _ : Vec d => G ξ j) contDiff_const
  let w := boundedCompositionH1 hU v hG hr hRange j - c
  obtain ⟨φ, hφ, hd⟩ := squaredCutoffTest hU w hη hηc hηs
  refine ⟨φ, ?_, fun i => ?_⟩
  · simpa [w, c, boundedCompositionH1, H1Function.ofContDiffOnIsOpenBoundedConvexDomain,
      H1Function.ofContDiffOnIsSobolevRegularDomain] using hφ
  filter_upwards [hd i] with x hx
  simpa [w, c, boundedCompositionH1, H1Function.ofContDiffOnIsOpenBoundedConvexDomain,
    H1Function.ofContDiffOnIsSobolevRegularDomain] using hx


/-- Differentiate the original divergence equation distributionally, then
extend it by density to H¹₀. The original flux components are H¹. In the
application they are produced by boundedCompositionH1 with G = a. -/
theorem differentiateDivergenceTest {d : ℕ} {U : Set (Vec d)}
    (a : Fin d → H1Function U) {f : Vec d → ℝ} (hf : MemL2On U f)
    (h : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin d, ∫ x in U, (fderiv ℝ φ x) (basisVec i) * (a i).toFun x) =
        ∫ x in U, f x * φ x)
    (k : Fin d) (v : H10Function U) :
    (∑ i : Fin d, ∫ x in U, v.grad x i * (a i).grad x k) =
      -(∫ x in U, f x * v.grad x k) := by
  classical
  let A : Vec d → Vec d := fun x i => (a i).grad x k + if i = k then f x else 0
  have hA (i : Fin d) : MemL2On U (fun x => A x i) := by
    by_cases hi : i = k
    · simp only [A, hi, ite_true]
      exact ((a k).gradMemL2 k).add hf
    · simpa [A, hi] using (a i).gradMemL2 k
  have split (D : Vec d → Vec d) (hD : ∀ i, MemL2On U (fun x => D x i)) :
      (∑ i : Fin d, ∫ x in U, D x i * A x i) =
        (∑ i : Fin d, ∫ x in U, D x i * (a i).grad x k) + ∫ x in U, f x * D x k := by
    simp_rw [A, mul_add, mul_ite, mul_zero]
    have hi (i : Fin d) : IntegrableOn (fun x => D x i * (a i).grad x k) U :=
      memLp_one_iff_integrable.mp ((hD i).fun_mul (r := 1) ((a i).gradMemL2 k))
    have hj (i : Fin d) : IntegrableOn (fun x => if i = k then D x i * f x else 0) U := by
      by_cases hk : i = k
      · simp only [hk, ite_true]
        exact memLp_one_iff_integrable.mp ((hD k).fun_mul (r := 1) hf)
      · simp [hk]
    have hje (i : Fin d) : (∫ x in U, if i = k then D x i * f x else 0) =
        if i = k then (∫ x in U, f x * D x k) else 0 := by
      by_cases hk : i = k
      · simp [hk, mul_comm]
      · simp [hk]
    simp_rw [integral_add (hi _) (hj _), Finset.sum_add_distrib, hje]
    simp
  have hw : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin d, ∫ x in U, (fderiv ℝ φ x) (basisVec i) * A x i) = 0 := by
    intro φ hs hc hsub
    let D : Vec d → Vec d := fun x i => (fderiv ℝ φ x) (basisVec i)
    have hDs (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => D x i) :=
      (hs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hDc (i : Fin d) : HasCompactSupport (fun x => D x i) :=
      hc.fderiv_apply (𝕜 := ℝ) (basisVec i)
    have hDsub (i : Fin d) : tsupport (fun x => D x i) ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans hsub
    have hDlp (i : Fin d) : MemL2On U (fun x => D x i) :=
      ((hDs i).continuous.memLp_of_hasCompactSupport (hDc i)).restrict U
    have hcomm (x : Vec d) (i : Fin d) :
        (fderiv ℝ (fun y => D y i) x) (basisVec k) =
          (fderiv ℝ (fun y => D y k) x) (basisVec i) := by
      have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        (hs.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x
      change fderiv ℝ (fun y => (fderiv ℝ φ y) (basisVec i)) x (basisVec k) =
        fderiv ℝ (fun y => (fderiv ℝ φ y) (basisVec k)) x (basisVec i)
      rw [fderiv_clm_apply hd (differentiableAt_const _),
        fderiv_clm_apply hd (differentiableAt_const _)]
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      exact hs.contDiffAt.isSymmSndFDerivAt (by simp) (basisVec k) (basisVec i)
    have hpair (i : Fin d) :
        (∫ x in U, D x i * (a i).grad x k) =
          -(∫ x in U, (fderiv ℝ (fun y => D y k) x) (basisVec i) * (a i).toFun x) := by
      have e := (a i).hasWeakGradient k (fun x => D x i) (hDs i) (hDc i) (hDsub i)
      simp_rw [hcomm] at e
      calc
        _ = ∫ x in U, (a i).grad x k * D x i := by simp_rw [mul_comm]
        _ = -(∫ x in U, (a i).toFun x * (fderiv ℝ (fun y => D y k) x) (basisVec i)) := by
          linarith
        _ = _ := by simp_rw [mul_comm]
    change (∑ i : Fin d, ∫ x in U, D x i * A x i) = 0
    rw [split D hDlp]
    simp_rw [hpair, Finset.sum_neg_distrib]
    rw [h (fun x => D x k) (hDs k) (hDc k) (hDsub k)]
    exact neg_add_cancel _
  have hv := extendGradientTest hA hw v
  rw [split v.grad v.gradMemL2] at hv
  linarith


/-- The regularized power map H_s(z)^((p-2)/2) z, with the **Euclidean**
square written as a sum of coordinates, not the norm on the product type. -/
noncomputable def regularizedPower {d : ℕ} (p s : ℝ) (z : Vec d) : Vec d :=
  (s ^ 2 + ∑ j : Fin d, (z j) ^ 2) ^ ((p - 2) / 2) • z

theorem contDiff_regularizedPower {d : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 1 (regularizedPower (d := d) p s) := by
  have ha (j : Fin d) : ContDiff ℝ 1 (fun z : Vec d => (z j) ^ 2) :=
    (contDiff_apply ℝ ℝ j).pow 2
  have hb : ContDiff ℝ 1 (fun z : Vec d => s ^ 2 + ∑ j : Fin d, (z j) ^ 2) :=
    contDiff_const.add (ContDiff.sum (fun j (_ : j ∈ Finset.univ) => ha j))
  refine (hb.rpow_const_of_ne (fun z => ?_)).smul contDiff_id
  exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs)
    (Finset.sum_nonneg fun j _ => sq_nonneg (z j)))

/-- Apply the differentiated equation to the exact compactly supported test
of (3.7), including its gradient formula. The original weak equation and
the H¹ and boundedness inputs for Du are required; no strong PDE is assumed. -/
theorem testEquation37 {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v : Fin d → H1Function U)
    {a : Vec d → Vec d} (ha : ContDiff ℝ 1 a)
    {r : ℝ} (hr : 0 < r)
    (hRange : ∀ᵐ x ∂volumeMeasureOn U,
      (fun j => (v j).toFun x) ∈ euclideanBall (0 : Vec d) r)
    {f : Vec d → ℝ} (hf : MemL2On U f)
    (h : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin d, ∫ x in U, (fderiv ℝ φ x) (basisVec i) * a (fun j => v j x) i) =
        ∫ x in U, f x * φ x)
    (p : ℝ) {s : ℝ} (hs : 0 < s) (ξ : Vec d) (k : Fin d)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U) :
    let V : Vec d → Vec d := fun x j => v j x
    let G := regularizedPower (d := d) p s
    ∃ φ : H10Function U, φ.toFun = (fun x => η x ^ 2 * (G (V x) k - G ξ k)) ∧
      (∀ i, ∀ᵐ x ∂volumeMeasureOn U,
        φ.grad x i = η x ^ 2 * (fderiv ℝ G (V x) (fun j => (v j).grad x i)) k +
          2 * η x * (fderiv ℝ η x) (basisVec i) * (G (V x) k - G ξ k)) ∧
      (∑ i : Fin d, ∫ x in U,
        φ.grad x i * (fderiv ℝ a (V x) (fun j => (v j).grad x k)) i) =
        -(∫ x in U, f x * φ.grad x k) := by
  dsimp only
  obtain ⟨φ, hφ, hgrad⟩ :=
    nonlinearSobolevTest hU v (contDiff_regularizedPower p hs) hr hRange k ξ hη hηc hηs
  exact ⟨φ, hφ, hgrad,
    differentiateDivergenceTest (boundedCompositionH1 hU v ha hr hRange) hf h k φ⟩

end NonlinearCZ
