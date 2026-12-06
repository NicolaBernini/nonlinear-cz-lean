module

public import NonlinearCZ.SobolevTest
public import NonlinearCZ.IntegratedCoercivity

@[expose] public section

open Homogenization MeasureTheory Matrix
open scoped ENNReal

namespace NonlinearCZ

/-- The order of the four factors is the one in (3.8). No symmetry is
needed for this identity: J has flux output row i and derivative column k,
whereas K has test output row k and derivative column i. -/
theorem principalTrace37 {d : ℕ} (A H B : Matrix (Fin d) (Fin d) ℝ) :
    (∑ k : Fin d, ∑ i : Fin d, (A * H) i k * (B * H) k i) =
      (A * H * B * H).trace := by
  calc
    _ = ((B * H) * (A * H)).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc (A * H) B H]

private theorem integral_twosum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : ℕ} (F : Fin d → Fin d → X → ℝ)
    (hF : ∀ k i, Integrable (F k i) μ) :
    (∫ x, ∑ k : Fin d, ∑ i : Fin d, F k i x ∂μ) =
      ∑ k : Fin d, ∑ i : Fin d, ∫ x, F k i x ∂μ := by
  rw [integral_finsetSum Finset.univ (fun k _ =>
    integrable_finsetSum Finset.univ (fun i _ => hF k i))]
  exact Finset.sum_congr rfl fun k _ => integral_finsetSum Finset.univ (fun i _ => hF k i)

/-- Reassemble the tested equations into (I) + (II) + (III) = 0.
P and E are, respectively, the principal and cutoff-derivative parts of
the test gradient. Their L² hypotheses justify every integration split. -/
private theorem sumTestBalance {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : ℕ} (J T P E : X → Matrix (Fin d) (Fin d) ℝ) (f : X → ℝ)
    (hJ : ∀ i k, MemLp (fun x => J x i k) 2 μ)
    (hP : ∀ k i, MemLp (fun x => P x k i) 2 μ)
    (hE : ∀ k i, MemLp (fun x => E x k i) 2 μ)
    (hf : MemLp f 2 μ)
    (hT : ∀ k i, ∀ᵐ x ∂μ, T x k i = P x k i + E x k i)
    (hEq : ∀ k, (∑ i : Fin d, ∫ x, T x k i * J x i k ∂μ) =
      -(∫ x, f x * T x k k ∂μ)) :
    (∫ x, ∑ k : Fin d, ∑ i : Fin d, P x k i * J x i k ∂μ) +
      (∫ x, ∑ k : Fin d, ∑ i : Fin d, E x k i * J x i k ∂μ) +
      (∫ x, f x * ∑ k : Fin d, (P x k k + E x k k) ∂μ) = 0 := by
  have hp (k i : Fin d) : Integrable (fun x => P x k i * J x i k) μ :=
    memLp_one_iff_integrable.mp ((hP k i).fun_mul (r := 1) (hJ i k))
  have he (k i : Fin d) : Integrable (fun x => E x k i * J x i k) μ :=
    memLp_one_iff_integrable.mp ((hE k i).fun_mul (r := 1) (hJ i k))
  have hfe (k : Fin d) : Integrable (fun x => f x * (P x k k + E x k k)) μ := by
    exact memLp_one_iff_integrable.mp (hf.fun_mul (r := 1) ((hP k k).add (hE k k)))
  have hj (k i : Fin d) :
      (∫ x, T x k i * J x i k ∂μ) =
      (∫ x, P x k i * J x i k ∂μ) + (∫ x, E x k i * J x i k ∂μ) := by
    rw [← integral_add (hp k i) (he k i)]
    apply integral_congr_ae
    filter_upwards [hT k i] with x hx
    rw [hx, add_mul]
  have hft (k : Fin d) :
      (∫ x, f x * T x k k ∂μ) = ∫ x, f x * (P x k k + E x k k) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hT k k] with x hx
    rw [hx]
  have hsum (k : Fin d) :
      (∑ i : Fin d, ∫ x, P x k i * J x i k ∂μ) +
      (∑ i : Fin d, ∫ x, E x k i * J x i k ∂μ) +
      (∫ x, f x * (P x k k + E x k k) ∂μ) = 0 := by
    have hz := hEq k
    simp_rw [hj, Finset.sum_add_distrib, hft] at hz
    linarith
  rw [integral_twosum _ hp, integral_twosum _ he]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun k _ => hfe k),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun k _ => hsum k)

/-- Entries of a continuous linear map in the coordinate basis. -/
def derivativeMatrix {d : ℕ} (L : Vec d →L[ℝ] Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (L (basisVec j)) i

theorem derivativeMatrix_mul_apply {d : ℕ} (L : Vec d →L[ℝ] Vec d)
    (H : Matrix (Fin d) (Fin d) ℝ) (i k : Fin d) :
    (derivativeMatrix L * H) i k = (L (fun j => H j k)) i := by
  classical
  have eq : (fun j => H j k) = ∑ j : Fin d, (H j k) • basisVec j := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply,
      mul_ite, mul_one, mul_zero]
    simp
  conv_rhs => rw [eq]
  simp [Matrix.mul_apply, derivativeMatrix, map_sum, map_smul, Finset.sum_apply, mul_comm]

/-- The derivative defining B is exactly the entry formula (3.4),
with the real power applied to the strictly positive H_s. -/
theorem regularizedPower_derivative_entries {d : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (z : Vec d) (i j : Fin d) :
    let Q := s ^ 2 + ∑ k : Fin d, (z k) ^ 2
    derivativeMatrix (fderiv ℝ (regularizedPower p s) z) i j =
      Q ^ ((p - 2) / 2) * ((if i = j then 1 else 0) + (p - 2) * z i * z j / Q) := by
  classical
  let Q : Vec d → ℝ := fun y => s ^ 2 + ∑ k : Fin d, (y k) ^ 2
  let R : ℝ := (p - 2) / 2
  let proj (k : Fin d) : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let D : Vec d →L[ℝ] ℝ := ∑ k : Fin d, (2 * z k) • proj k
  have hpos : 0 < Q z :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (Finset.sum_nonneg fun k _ => sq_nonneg (z k))
  have hq : HasFDerivAt Q D z := by
    refine (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => ?_)).const_add (s ^ 2)
    have hk := (proj k).hasFDerivAt (x := z) |>.pow 2
    have hc : ((2 : ℕ) • (proj k z) ^ (2 - 1)) = 2 * z k := by
      simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, two_nsmul, two_mul]
      rfl
    rw [hc] at hk
    exact hk
  have hD (k : Fin d) : D (basisVec k) = 2 * z k := by
    simp [D, proj, basisVec_apply, smul_eq_mul, mul_ite]
  have hrp := hq.rpow_const (p := R) (Or.inl hpos.ne')
  have hf := hrp.smul (hasFDerivAt_id (𝕜 := ℝ) z)
  have heq : regularizedPower (d := d) p s = (fun x => Q x ^ R) • id := by
    funext x
    rfl
  dsimp only
  rw [heq, hf.fderiv]
  simp only [derivativeMatrix, _root_.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, _root_.add_apply, smul_eq_mul, id_eq, hD]
  rw [Real.rpow_sub_one hpos.ne']
  by_cases hij : i = j
  · subst j
    simp [basisVec_apply, R, Q]; ring
  · simp [basisVec_apply, hij, R, Q]; ring

/-- The tested equation (3.7), summed in k with its principal term
identified with the trace used in (3.8). The K-matrix is the weak
Jacobian of the exact regularized power composition; no integrability
of the three terms is postulated separately. -/
theorem testBalanceWithTrace37 {d : ℕ} {U : Set (Vec d)}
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
    (p : ℝ) {s : ℝ} (hs : 0 < s) (ξ : Vec d)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U) :
    let V : Vec d → Vec d := fun x j => v j x
    let G := regularizedPower (d := d) p s
    let H : Vec d → Matrix (Fin d) (Fin d) ℝ := fun x j i => (v j).grad x i
    let A := fun x => derivativeMatrix (fderiv ℝ a (V x))
    let B := fun x => derivativeMatrix (fderiv ℝ G (V x))
    let J := fun x => A x * H x
    let K := fun x => B x * H x
    let E := fun x k i => 2 * η x * (fderiv ℝ η x) (basisVec i) *
      (G (V x) k - G ξ k)
    IntegrableOn (fun x => η x ^ 2 * (A x * H x * B x * H x).trace) U ∧
    IntegrableOn (fun x => ∑ k : Fin d, ∑ i : Fin d, E x k i * J x i k) U ∧
    IntegrableOn (fun x => f x * ∑ k : Fin d, (η x ^ 2 * K x k k + E x k k)) U ∧
    (∫ x in U, η x ^ 2 * (A x * H x * B x * H x).trace) +
      (∫ x in U, ∑ k : Fin d, ∑ i : Fin d, E x k i * J x i k) +
      (∫ x in U, f x * ∑ k : Fin d, (η x ^ 2 * K x k k + E x k k)) = 0 := by
  let V : Vec d → Vec d := fun x j => v j x
  let G := regularizedPower (d := d) p s
  let H : Vec d → Matrix (Fin d) (Fin d) ℝ := fun x j i => (v j).grad x i
  let A := fun x => derivativeMatrix (fderiv ℝ a (V x))
  let B := fun x => derivativeMatrix (fderiv ℝ G (V x))
  let J := fun x => A x * H x
  let K := fun x => B x * H x
  let E : Vec d → Matrix (Fin d) (Fin d) ℝ := fun x k i =>
    2 * η x * (fderiv ℝ η x) (basisVec i) * (G (V x) k - G ξ k)
  let P : Vec d → Matrix (Fin d) (Fin d) ℝ := fun x k i => η x ^ 2 * K x k i
  let μ := volumeMeasureOn U
  have : IsFiniteMeasure μ := hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hG : ContDiff ℝ 1 G := contDiff_regularizedPower p hs
  have jEq (x : Vec d) (i k : Fin d) :
      J x i k = (fderiv ℝ a (V x) (fun j => (v j).grad x k)) i :=
    derivativeMatrix_mul_apply _ _ _ _
  have kEq (x : Vec d) (k i : Fin d) :
      K x k i = (fderiv ℝ G (V x) (fun j => (v j).grad x i)) k :=
    derivativeMatrix_mul_apply _ _ _ _
  have hJ (i k : Fin d) : MemLp (fun x => J x i k) 2 μ := by
    simp only [jEq]
    exact (boundedCompositionH1 hU v ha hr hRange i).gradMemL2 k
  have hK (k i : Fin d) : MemLp (fun x => K x k i) 2 μ := by
    simp only [kEq]
    exact (boundedCompositionH1 hU v hG hr hRange k).gradMemL2 i
  have hP (k i : Fin d) : MemLp (fun x => P x k i) 2 μ := by
    have hc : HasCompactSupport (fun x => η x ^ 2) :=
      hηc.of_isClosed_subset isClosed_closure (closure_mono (by
        intro x hx hn
        exact hx (by simp [hn])))
    have hb : MemLp (fun x => η x ^ 2) ⊤ μ :=
      ((hη.continuous.pow 2).memLp_of_hasCompactSupport hc).restrict U
    exact hb.fun_mul (r := 2) (hK k i)
  have hE (k i : Fin d) : MemLp (fun x => E x k i) 2 μ := by
    let q : Vec d → ℝ := fun x => 2 * η x * (fderiv ℝ η x) (basisVec i)
    have hqC : Continuous q := (continuous_const.mul hη.continuous).mul
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hqc : HasCompactSupport q :=
      (hηc.fderiv_apply (𝕜 := ℝ) (basisVec i)).mul_left
    have hq : MemLp q ⊤ μ := (hqC.memLp_of_hasCompactSupport hqc).restrict U
    have hW : MemLp (fun x => G (V x) k - G ξ k) 2 μ :=
      (boundedCompositionH1 hU v hG hr hRange k).memL2.sub (memLp_const (G ξ k))
    exact hq.fun_mul (r := 2) hW
  have htests := fun k => testEquation37 hU v ha hr hRange hf h p hs ξ k hη hηc hηs
  choose φ _ hgrad heq using htests
  have hT (k i : Fin d) : ∀ᵐ x ∂μ, (φ k).grad x i = P x k i + E x k i := by
    simpa only [P, E, kEq, G, V] using hgrad k i
  have hEq (k : Fin d) : (∑ i : Fin d, ∫ x, (φ k).grad x i * J x i k ∂μ) =
      -(∫ x, f x * (φ k).grad x k ∂μ) := by
    simpa only [jEq, μ, volumeMeasureOn, V] using heq k
  have hbalance := sumTestBalance J (fun x k i => (φ k).grad x i) P E f hJ hP hE hf hT hEq
  have htrace (x : Vec d) : (∑ k : Fin d, ∑ i : Fin d, P x k i * J x i k) =
      η x ^ 2 * (A x * H x * B x * H x).trace := by
    simp only [P]
    simp_rw [mul_assoc, mul_comm (K x _ _) (J x _ _)]
    simp_rw [← Finset.mul_sum]
    simpa only [Matrix.mul_assoc, J, K] using
      congrArg (fun y => η x ^ 2 * y) (principalTrace37 (A x) (H x) (B x))
  have hi : Integrable (fun x => ∑ k : Fin d, ∑ i : Fin d, P x k i * J x i k) μ :=
    integrable_finsetSum Finset.univ (fun k _ => integrable_finsetSum Finset.univ (fun i _ =>
      memLp_one_iff_integrable.mp ((hP k i).fun_mul (r := 1) (hJ i k))))
  simp_rw [htrace] at hi hbalance
  have iII : Integrable (fun x => ∑ k : Fin d, ∑ i : Fin d, E x k i * J x i k) μ :=
    integrable_finsetSum Finset.univ (fun k _ => integrable_finsetSum Finset.univ (fun i _ =>
      memLp_one_iff_integrable.mp ((hE k i).fun_mul (r := 1) (hJ i k))))
  have iIII : Integrable (fun x => f x * ∑ k : Fin d, (P x k k + E x k k)) μ := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum Finset.univ (fun k _ =>
      memLp_one_iff_integrable.mp (hf.fun_mul (r := 1) ((hP k k).add (hE k k))))
  exact ⟨hi, iII, iIII, hbalance⟩

end NonlinearCZ
