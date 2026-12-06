module

public import Homogenization.Sobolev.CubeEmbedding.Extension
public import Homogenization.Sobolev.Truncation.WeakGradientLimit
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section

open Homogenization Homogenization.H1Function MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearCZ

private theorem tendsto_vector_eLpNorm {d m : ℕ} {μ : Measure (Vec d)}
    {f : ℕ → Vec d → Vec m} (hm : ∀ n j, MemLp (fun x => f n x j) 2 μ) (hf : ∀ j,
      Tendsto (fun n => eLpNorm (fun x => f n x j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  classical
  have hs : Tendsto (fun n => ∑ j : Fin m, eLpNorm (fun x => f n x j) 2 μ)
      atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.univ : Finset (Fin m)) (fun j _ => hf j))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) ?_
  intro n
  have eq : f n = ∑ j : Fin m, fun x => Pi.single j (f n x j) := by ext x j; simp
  change eLpNorm (f n) 2 μ ≤ ∑ j : Fin m, eLpNorm (fun x => f n x j) 2 μ
  conv_lhs => rw [eq]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  exact eLpNorm_mono ((Isometry.single j).continuous.comp_aestronglyMeasurable
    (hm n j).aestronglyMeasurable) (fun x => by
      change ‖(Pi.single j (f n x j) : Vec m)‖ ≤ ‖f n x j‖
      rw [Pi.norm_single])

private theorem norm_comparison {d : ℕ} {μ : Measure (Vec d)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec d → ℝ} {g : Vec d → E} {M : ℝ} (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, ‖f x‖ ≤ M * ‖g x‖) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal M * eLpNorm g 2 μ := by
  calc
    _ ≤ eLpNorm (M • g) 2 μ := eLpNorm_mono hf (fun x => by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM] using h x)
    _ = _ := by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hM]

/-- Weak chain rule, from a finite vector of H¹ inputs to one scalar output.
The derivative acts on the entire column of weak partial derivatives. In
particular, applying this to each flux output retains the off-diagonal terms.
The outer map is C¹ with a globally bounded derivative. -/
theorem weakChainRuleVectorInput {d m : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : Fin m → H1Function U)
    {G : Vec m → ℝ} (hG : ContDiff ℝ 1 G) {M : ℝ} (hM : 0 ≤ M)
    (hDG : ∀ z, ‖fderiv ℝ G z‖ ≤ M) :
    HasWeakGradientOn U (fun x => G (fun j => (u j).toFun x))
      (fun x i => fderiv ℝ G (fun j => (u j).toFun x) (fun j => (u j).grad x i)) := by
  let μ := volumeMeasureOn U
  have : IsFiniteMeasure μ := hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  rcases U.eq_empty_or_nonempty with hempty | hne
  · subst U
    intro i φ _ _ _
    simp
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.mp hU.isOpen x₀ hx₀
  let r := r₀ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : Metric.closedBall x₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hb₀
  let V : Vec d → Vec m := fun x j => (u j).toFun x
  let P (n : ℕ) (j : Fin m) := convexApproxSmoothH1 hU (u j) x₀ hr n
  let W (n : ℕ) : Vec d → Vec m := fun x j => (P n j).toFun x
  have hWj (n : ℕ) (j : Fin m) : ContDiff ℝ 1 (fun x => W n x j) := by
    change ContDiff ℝ 1 (fun x => (P n j).toFun x)
    dsimp [P]
    rw [show (fun x => (convexApproxSmoothH1 hU (u j) x₀ hr n).toFun x) =
        convexApproxSmoothRepresentative U unitConvexApproxKernel (u j).toFun x₀ r
          (unitConvexApproxScale n) from convexApproxSmoothH1_toFun hU (u j) x₀ hr n]
    exact (contDiff_convexApproxSmoothRepresentative hU.isOpen.measurableSet
      isConvexApproxKernel_unitConvexApproxKernel (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (u j).memL2 hr (unitConvexApproxScale_pos_meanZero n)).of_le (by simp)
  have hW n : ContDiff ℝ 1 (W n) := contDiff_pi.2 (hWj n)
  have hV2 : MemLp V 2 μ := MemLp.of_eval (fun j => (u j).memL2)
  have hW2 n : MemLp (W n) 2 μ := MemLp.of_eval (fun j => (P n j).memL2)
  have hWV : Tendsto (fun n => eLpNorm (fun x => W n x - V x) 2 μ) atTop (𝓝 0) :=
    tendsto_vector_eLpNorm (fun n j => (P n j).memL2.sub (u j).memL2)
      (fun j => tendsto_eLpNorm_convexApproxSmoothH1 hU (u j) hr hb)
  obtain ⟨σ, hσ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hWV).exists_seq_tendsto_ae
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hDcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hLip : LipschitzWith M.toNNReal G :=
    lipschitzWith_of_nnnorm_fderiv_le hGd
      (fun z => by
        exact_mod_cast (show ‖fderiv ℝ G z‖ ≤ (M.toNNReal : ℝ) by
          simpa only [Real.coe_toNNReal _ hM] using hDG z))
  have hComp2 (v : Vec d → Vec m) (hv : MemLp v 2 μ) :
      MemLp (fun x => G (v x)) 2 μ := by
    have hl : LipschitzWith M.toNNReal (fun z => G z - G 0) := by
      intro a b
      simpa only [edist_sub_right] using hLip a b
    exact ((hl.comp_memLp (by simp) hv).add (memLp_const (G 0))).ae_eq
      (ae_of_all _ fun x => sub_add_cancel _ _)
  have hGV : Tendsto (fun k => eLpNorm (fun x => G (W (σ k) x) - G (V x)) 2 μ)
      atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
      (hWV.comp hσ.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hh) (fun _ => zero_le) ?_
    intro k
    apply norm_comparison hM
      ((hComp2 _ (hW2 (σ k))).aestronglyMeasurable.sub (hComp2 _ hV2).aestronglyMeasurable)
    intro x
    simpa only [Pi.sub_apply, dist_eq_norm, Real.coe_toNNReal _ hM] using hLip.dist_le_mul (W (σ k) x) (V x)
  intro i
  let DV : Vec d → Vec m := fun x j => (u j).grad x i
  let DW (n : ℕ) : Vec d → Vec m := fun x j => (P n j).grad x i
  have hDV2 : MemLp DV 2 μ := MemLp.of_eval (fun j => (u j).gradMemL2 i)
  have hDW2 n : MemLp (DW n) 2 μ := MemLp.of_eval (fun j => (P n j).gradMemL2 i)
  have hDWV : Tendsto (fun n => eLpNorm (fun x => DW n x - DV x) 2 μ) atTop (𝓝 0) :=
    tendsto_vector_eLpNorm (fun n j => ((P n j).gradMemL2 i).sub ((u j).gradMemL2 i))
      (fun j => tendsto_eLpNorm_grad_convexApproxSmoothH1 hU (u j) hr hb i)
  have hDcoord (n : ℕ) (x : Vec d) :
      (fderiv ℝ (W n) x) (basisVec i) = DW n x := by
    rw [fderiv_pi (fun j => ((hWj n j).differentiable (by norm_num)).differentiableAt)]
    ext j
    change (fderiv ℝ (fun y => (P n j).toFun y) x) (basisVec i) = (P n j).grad x i
    dsimp [P]
    rw [convexApproxSmoothH1_grad hU (u j) x₀ hr n]
    rfl
  let Q (n : ℕ) : Vec d → ℝ := fun x => fderiv ℝ G (W n x) (DW n x)
  let q : Vec d → ℝ := fun x => fderiv ℝ G (V x) (DV x)
  have hWeak n : HasWeakPartialDerivOn U i (fun x => G (W n x)) (Q n) := by
    have h := (HasWeakGradientOn.of_contDiff (U := U) (hG.comp (hW n))) i
    have heq : (fun x => (fderiv ℝ (G ∘ W n) x) (basisVec i)) = Q n := by
      funext x
      rw [show (fderiv ℝ (G ∘ W n) x) =
        (fderiv ℝ G (W n x)).comp (fderiv ℝ (W n) x) from
          ((hGd.differentiableAt.hasFDerivAt).comp x
            ((hW n).differentiable (by norm_num)).differentiableAt.hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.comp_apply, hDcoord, Q]
    change HasWeakPartialDerivOn U i (G ∘ W n) (Q n)
    rw [← heq]
    exact h
  have hApplyMeas {a : Vec d → Vec m →L[ℝ] ℝ} {z : Vec d → Vec m}
      (ha : AEStronglyMeasurable a μ) (hz : AEStronglyMeasurable z μ) :
      AEStronglyMeasurable (fun x => a x (z x)) μ :=
    (continuous_fst.clm_apply continuous_snd :
      Continuous (fun t : (Vec m →L[ℝ] ℝ) × Vec m => t.1 t.2)).comp_aestronglyMeasurable
        (ha.prodMk hz)
  have hEvalMeas {v z : Vec d → Vec m} (hv : AEStronglyMeasurable v μ)
      (hz : AEStronglyMeasurable z μ) :
      AEStronglyMeasurable (fun x => fderiv ℝ G (v x) (z x)) μ :=
    hApplyMeas (hDcont.comp_aestronglyMeasurable hv) hz
  have hEval2 {v z : Vec d → Vec m} (hv : AEStronglyMeasurable v μ) (hz : MemLp z 2 μ) :
      MemLp (fun x => fderiv ℝ G (v x) (z x)) 2 μ := by
    refine MemLp.of_le ((hz.const_smul M).norm) (hEvalMeas hv hz.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_norm, Pi.smul_apply, norm_smul, Real.norm_eq_abs M, abs_of_nonneg hM]
    exact ((fderiv ℝ G (v x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hDG _) (norm_nonneg _))
  have hQ2 n : MemLp (Q n) 2 μ := hEval2 (hW2 n).aestronglyMeasurable (hDW2 n)
  have hq2 : MemLp q 2 μ := hEval2 hV2.aestronglyMeasurable hDV2
  let T (k : ℕ) : Vec d → ℝ :=
    fun x => (fderiv ℝ G (W (σ k) x) - fderiv ℝ G (V x)) (DV x)
  have hT : Tendsto (fun k => eLpNorm (T k) 2 μ) atTop (𝓝 0) := by
    have ht (k : ℕ) : AEStronglyMeasurable (T k) μ :=
      hApplyMeas ((hDcont.comp_aestronglyMeasurable (hW2 (σ k)).aestronglyMeasurable).sub
        (hDcont.comp_aestronglyMeasurable hV2.aestronglyMeasurable)) hDV2.aestronglyMeasurable
    have hdom : MemLp (fun x => ‖(2 * M) • DV x‖) 2 μ := (hDV2.const_smul (2 * M)).norm
    have hbound k : ∀ᵐ x ∂μ, ‖T k x‖ ≤ ‖(2 * M) • DV x‖ := by
      filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs (2 * M), abs_of_nonneg (by positivity : 0 ≤ 2 * M)]
      calc
        ‖T k x‖ ≤ ‖fderiv ℝ G (W (σ k) x) - fderiv ℝ G (V x)‖ * ‖DV x‖ :=
          (fderiv ℝ G (W (σ k) x) - fderiv ℝ G (V x)).le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (by linarith [hDG (W (σ k) x), hDG (V x)])) (norm_nonneg _)
    have htae : ∀ᵐ x ∂μ, Tendsto (fun k => T k x) atTop (𝓝 0) := by
      filter_upwards [hae] with x hx
      have hh := ((hDcont.tendsto _).comp hx).sub
        (tendsto_const_nhds (x := fderiv ℝ G (V x)))
      have hc : Continuous (fun L : Vec m →L[ℝ] ℝ => L (DV x)) :=
        continuous_id.clm_apply continuous_const
      simpa [T, Function.comp_def] using (hc.tendsto _).comp hh
    simpa using tendsto_eLpNorm_two_of_tendsto_ae_of_dominated ht (memLp_const 0) hdom hbound htae
  let E (k : ℕ) := fun x => fderiv ℝ G (W (σ k) x) (DW (σ k) x - DV x)
  have hE : Tendsto (fun k => eLpNorm (E k) 2 μ) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
      (hDWV.comp hσ.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hh) (fun _ => zero_le) ?_
    intro k
    apply norm_comparison hM
      (hEvalMeas (hW2 (σ k)).aestronglyMeasurable
        ((hDW2 (σ k)).aestronglyMeasurable.sub hDV2.aestronglyMeasurable))
    intro x
    exact ((fderiv ℝ G (W (σ k) x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hDG _) (norm_nonneg _))
  have hQ : Tendsto (fun k => eLpNorm (fun x => Q (σ k) x - q x) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hE.add hT) (fun _ => zero_le) ?_
    intro k
    have eq : (fun x => Q (σ k) x - q x) = E k + T k := by
      funext x
      simp only [Q, q, E, T, Pi.add_apply, map_sub, sub_apply]
      ring
    change eLpNorm (fun x => Q (σ k) x - q x) 2 μ ≤ eLpNorm (E k) 2 μ + eLpNorm (T k) 2 μ
    rw [eq]
    exact eLpNorm_add_le (by norm_num)
  exact hasWeakPartialDerivOn_of_tendsto_L2 (hComp2 V hV2) hq2
    (fun k => hComp2 _ (hW2 (σ k))) (fun k => hQ2 (σ k)) (fun k => hWeak (σ k)) hGV hQ

/-- Componentwise weak gradient of a vector-valued C¹ composition.
The j-th row of the output derivative is the j-th coordinate of the
classical derivative applied to the full input weak-partial column. -/
theorem weakChainRuleVector {d m l : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : Fin m → H1Function U)
    {G : Vec m → Vec l} (hG : ContDiff ℝ 1 G) {M : ℝ} (hM : 0 ≤ M)
    (hDG : ∀ z, ‖fderiv ℝ G z‖ ≤ M) (j : Fin l) :
    HasWeakGradientOn U (fun x => G (fun k => (u k).toFun x) j)
      (fun x i => (fderiv ℝ G (fun k => (u k).toFun x) (fun k => (u k).grad x i)) j) := by
  have hGj := (contDiff_pi.mp hG) j
  have hrw (z : Vec m) := fderiv_apply ((hG.differentiable (by norm_num)).differentiableAt
    (x := z)) j
  have hb (z : Vec m) : ‖fderiv ℝ (fun v => G v j) z‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
    rw [hrw z]
    change ‖(fderiv ℝ G z v) j‖ ≤ M * ‖v‖
    exact (norm_le_pi_norm _ _).trans (((fderiv ℝ G z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hDG z) (norm_nonneg _)))
  convert weakChainRuleVectorInput hU u hGj hM hb using 1
  funext x i
  rw [hrw]
  rfl

private theorem linearMap_apply_eq_sum {m l : ℕ} (T : Vec m →L[ℝ] Vec l)
    (v : Vec m) (j : Fin l) :
    (T v) j = ∑ k : Fin m, (T (basisVec k)) j * v k := by
  have hv : (∑ k : Fin m, v k • basisVec k) = v := by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply,
      mul_ite, mul_one, mul_zero]
    simp
  conv_lhs => rw [← hv, map_sum]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The j-th output component of the weak chain rule in matrix coordinates.
The sum contains every input component, including off-diagonal entries. -/
theorem weakChainRuleVector_entries {d m l : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : Fin m → H1Function U)
    {G : Vec m → Vec l} (hG : ContDiff ℝ 1 G) {M : ℝ} (hM : 0 ≤ M)
    (hDG : ∀ z, ‖fderiv ℝ G z‖ ≤ M) (j : Fin l) :
    HasWeakGradientOn U (fun x => G (fun k => (u k).toFun x) j)
      (fun x i => ∑ k : Fin m,
        (fderiv ℝ G (fun k => (u k).toFun x) (basisVec k)) j * (u k).grad x i) := by
  convert weakChainRuleVector hU u hG hM hDG j using 1
  funext x i
  exact (linearMap_apply_eq_sum _ _ _).symm

/-- The weak chain rule without a global derivative bound when the input
takes values a.e. in a fixed ball. A smooth cutoff in the input-value
space preserves both the outer map and its derivative on that ball. -/
theorem weakChainRuleVector_boundedInput {d m l : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : Fin m → H1Function U)
    {G : Vec m → Vec l} (hG : ContDiff ℝ 1 G) {r : ℝ} (hr : 0 < r)
    (hRange : ∀ᵐ x ∂volumeMeasureOn U,
      (fun k => (u k).toFun x) ∈ euclideanBall (0 : Vec m) r) (j : Fin l) :
    HasWeakGradientOn U (fun x => G (fun k => (u k).toFun x) j)
      (fun x i => (fderiv ℝ G (fun k => (u k).toFun x) (fun k => (u k).grad x i)) j) := by
  let V : Vec d → Vec m := fun x k => (u k).toFun x
  let η := QuantitativeBallCutoff.canonical (0 : Vec m) r (2 * r) hr (by linarith)
  let F : Vec m → Vec l := fun z => η z • G z
  have hF : ContDiff ℝ 1 F := (η.smooth.of_le (by simp)).smul hG
  have hc : HasCompactSupport F := η.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ :=
    (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hF.continuous_fderiv (by norm_num))
  have hEq : Set.EqOn F G (euclideanBall (0 : Vec m) r) := by
    intro z hz
    dsimp [F]
    rw [η.eq_one_on_inner z hz, one_smul]
  have hae : ∀ᵐ x ∂volumeMeasureOn U, F (V x) = G (V x) ∧
      fderiv ℝ F (V x) = fderiv ℝ G (V x) := by
    filter_upwards [hRange] with x hx
    refine ⟨hEq hx, Filter.EventuallyEq.fderiv_eq ?_⟩
    exact Filter.eventually_of_mem ((isOpen_euclideanBall _ _).mem_nhds hx) hEq
  intro i φ hφ hφc hφs
  have hw := (weakChainRuleVector hU u hF (le_max_right C 0)
    (fun z => (hC z).trans (le_max_left C 0)) j) i φ hφ hφc hφs
  calc
    _ = ∫ x in U, F (V x) j * (fderiv ℝ φ x) (basisVec i) := by
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hx.1]
    _ = -∫ x in U, (fderiv ℝ F (V x) (fun k => (u k).grad x i)) j * φ x := hw
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hx.2]

/-- Matrix-coordinate version for the bounded-input case. This is the form
used when the inner vector is the weak gradient of the PDE solution. -/
theorem weakChainRuleVector_boundedInput_entries {d m l : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : Fin m → H1Function U)
    {G : Vec m → Vec l} (hG : ContDiff ℝ 1 G) {r : ℝ} (hr : 0 < r)
    (hRange : ∀ᵐ x ∂volumeMeasureOn U,
      (fun k => (u k).toFun x) ∈ euclideanBall (0 : Vec m) r) (j : Fin l) :
    HasWeakGradientOn U (fun x => G (fun k => (u k).toFun x) j)
      (fun x i => ∑ k : Fin m,
        (fderiv ℝ G (fun k => (u k).toFun x) (basisVec k)) j * (u k).grad x i) := by
  convert weakChainRuleVector_boundedInput hU u hG hr hRange j using 1
  funext x i
  exact (linearMap_apply_eq_sum _ _ _).symm

end NonlinearCZ
