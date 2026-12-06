module

public import NonlinearCZ.TraceBalance
public import NonlinearCZ.Localization

@[expose] public section

open Homogenization MeasureTheory Matrix
open scoped ENNReal

namespace NonlinearCZ

private theorem abs_pairing_le {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    |∑ i, v i * w i| ≤ Real.sqrt (coordinateSq v) * Real.sqrt (coordinateSq w) := by
  calc
    _ ≤ ∑ i, |v i| * |w i| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => v i * w i) Finset.univ
    _ ≤ _ := by
      simpa only [coordinateSq, sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v i|) (fun i => |w i|)

private theorem young_quarter {c : ℝ} (hc : 0 < c) (x y m : ℝ) :
    2 * m * x * y ≤ (c / 4) * x ^ 2 + (4 * m ^ 2 / c) * y ^ 2 := by
  have he : (c / 4) * x ^ 2 + (4 * m ^ 2 / c) * y ^ 2 - 2 * m * x * y =
      (c * x - 4 * m * y) ^ 2 / (4 * c) := by
    field_simp [hc.ne']
    ring
  exact sub_nonneg.mp (he ▸ div_nonneg (sq_nonneg _) (by positivity))

/-- Absorb two quarter-shares of the principal energy, preserving the
two individual estimates and giving a single explicit Caccioppoli constant.
The X, Y, Z variables stand for the three nonnegative weighted norms. -/
theorem absorbCaccioppoli310 {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {c M N : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (X Y Z I II III : S → ℝ)
    (iX : Integrable (fun x => X x ^ 2) μ) (iY : Integrable (fun x => Y x ^ 2) μ)
    (iZ : Integrable (fun x => Z x ^ 2) μ)
    (iII : Integrable II μ) (iIII : Integrable III μ)
    (hII : ∀ᵐ x ∂μ, |II x| ≤ 2 * M * X x * Y x)
    (hIII : ∀ᵐ x ∂μ, |III x| ≤ 2 * M * Y x * Z x + N * X x * Z x)
    (hI : c * (∫ x, X x ^ 2 ∂μ) ≤ ∫ x, I x ∂μ)
    (hbalance : (∫ x, I x ∂μ) + (∫ x, II x ∂μ) + (∫ x, III x ∂μ) = 0) :
    let C := (2 / c) * (4 * M ^ 2 / c + (2 * M + N ^ 2 / c))
    0 ≤ C ∧
    |∫ x, II x ∂μ| ≤ c / 4 * (∫ x, X x ^ 2 ∂μ) +
      (4 * M ^ 2 / c) * (∫ x, Y x ^ 2 ∂μ) ∧
    |∫ x, III x ∂μ| ≤ c / 4 * (∫ x, X x ^ 2 ∂μ) +
      M * (∫ x, Y x ^ 2 ∂μ) + (M + N ^ 2 / c) * (∫ x, Z x ^ 2 ∂μ) ∧
    (∫ x, X x ^ 2 ∂μ) ≤ C * (∫ x, Y x ^ 2 ∂μ) + C * (∫ x, Z x ^ 2 ∂μ) := by
  let C := (2 / c) * (4 * M ^ 2 / c + (2 * M + N ^ 2 / c))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hIII' : ∀ᵐ x ∂μ, |III x| ≤ (c / 4) * X x ^ 2 + M * Y x ^ 2 +
      (M + N ^ 2 / c) * Z x ^ 2 := by
    filter_upwards [hIII] with x hx
    have h1 := mul_nonneg hM (sq_nonneg (Y x - Z x))
    have h2 := young_quarter hc (X x) (Z x) (N / 2)
    have h3 : 4 * (N / 2) ^ 2 / c = N ^ 2 / c := by ring
    rw [h3] at h2
    nlinarith
  have h2 : |∫ x, II x ∂μ| ≤ c / 4 * (∫ x, X x ^ 2 ∂μ) +
      (4 * M ^ 2 / c) * (∫ x, Y x ^ 2 ∂μ) := by
    have htop : ∀ᵐ x ∂μ, |II x| ≤ (c / 4) * X x ^ 2 + (4 * M ^ 2 / c) * Y x ^ 2 := by
      filter_upwards [hII] with x hx using hx.trans (young_quarter hc _ _ M)
    have hi := integral_mono_ae iII.abs ((iX.const_mul _).add (iY.const_mul _)) htop
    change _ ≤ ∫ x, (c / 4) * X x ^ 2 + (4 * M ^ 2 / c) * Y x ^ 2 ∂μ at hi
    rw [integral_add (iX.const_mul _) (iY.const_mul _)] at hi
    simp_rw [integral_const_mul] at hi
    exact (abs_integral_le_integral_abs).trans hi
  have h3 : |∫ x, III x ∂μ| ≤ c / 4 * (∫ x, X x ^ 2 ∂μ) +
      M * (∫ x, Y x ^ 2 ∂μ) + (M + N ^ 2 / c) * (∫ x, Z x ^ 2 ∂μ) := by
    have hi := integral_mono_ae iIII.abs (((iX.const_mul _).add (iY.const_mul _)).add
      (iZ.const_mul _)) hIII'
    change _ ≤ ∫ x, (c / 4) * X x ^ 2 + M * Y x ^ 2 + (M + N ^ 2 / c) * Z x ^ 2 ∂μ at hi
    rw [integral_add (f := fun x => (c / 4) * X x ^ 2 + M * Y x ^ 2)
      (g := fun x => (M + N ^ 2 / c) * Z x ^ 2)
      ((iX.const_mul _).add (iY.const_mul _)) (iZ.const_mul _),
      integral_add (iX.const_mul _) (iY.const_mul _)] at hi
    simp_rw [integral_const_mul] at hi
    exact (abs_integral_le_integral_abs).trans hi
  refine ⟨hC, h2, h3, ?_⟩
  have hY₀ : 0 ≤ ∫ x, Y x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hZ₀ : 0 ≤ ∫ x, Z x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hY := mul_nonneg (show 0 ≤ M + N ^ 2 / c by positivity) hY₀
  have hZ := mul_nonneg (show 0 ≤ 4 * M ^ 2 / c + M by positivity) hZ₀
  have hhalf : c / 2 * (∫ x, X x ^ 2 ∂μ) ≤
      (4 * M ^ 2 / c + (2 * M + N ^ 2 / c)) *
        ((∫ x, Y x ^ 2 ∂μ) + (∫ x, Z x ^ 2 ∂μ)) := by
    nlinarith only [h2, h3, hI, hbalance, hY, hZ,
      neg_abs_le (∫ x, II x ∂μ), neg_abs_le (∫ x, III x ∂μ)]
  have hre : 2 / c * (c / 2) = 1 := by field_simp
  have hh := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 / c by positivity)
  rw [← mul_assoc, hre, one_mul, ← mul_assoc, mul_add] at hh
  exact hh


private theorem coordinateSq_nonnegative {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ coordinateSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobeniusSq_nonnegative {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusSq J := by
  rw [frobeniusSq_eq_sum_columns]
  exact Finset.sum_nonneg fun _ _ => coordinateSq_nonnegative _

private theorem abs_cross_le {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (g v : Vec d) :
    |∑ k : Fin d, ∑ i : Fin d, (g i * v k) * J i k| ≤
      Real.sqrt (coordinateSq g) * Real.sqrt (coordinateSq v) * Real.sqrt (frobeniusSq J) := by
  have hc := abs_pairing_le
    (fun q : Fin d × Fin d => g q.2 * v q.1)
    (fun q : Fin d × Fin d => J q.2 q.1)
  have he : (∑ k : Fin d, ∑ i : Fin d, (g i * v k) ^ 2) =
      coordinateSq g * coordinateSq v := by
    simp_rw [mul_pow, mul_comm (g _ ^ 2) (v _ ^ 2), ← Finset.mul_sum]
    rw [← Finset.sum_mul, mul_comm]
    rfl
  simp only [coordinateSq, Fintype.sum_prod_type] at hc
  rw [he] at hc
  rw [Real.sqrt_mul (coordinateSq_nonnegative g)] at hc
  simpa only [frobeniusSq_eq_sum_columns, coordinateSq] using hc

private theorem abs_trace_le {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    |K.trace| ≤ Real.sqrt (d : ℝ) * Real.sqrt (frobeniusSq K) := by
  have hc := abs_pairing_le (fun _ : Fin d => (1 : ℝ)) (fun k => K k k)
  simp only [one_mul, coordinateSq, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin] at hc
  have hh : (∑ k : Fin d, (K k k) ^ 2) ≤ frobeniusSq K := by
    rw [frobeniusSq_eq_sum_columns]
    exact Finset.sum_le_sum fun k _ => Finset.single_le_sum (f := fun i : Fin d => (K i k) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _))

private theorem abs_scaled_cross_le {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (g v : Vec d) {η : ℝ} (hη : 0 ≤ η) :
    |∑ k : Fin d, ∑ i : Fin d, (2 * η * g i * v k) * J i k| ≤
      2 * η * (Real.sqrt (coordinateSq g) * Real.sqrt (coordinateSq v) *
        Real.sqrt (frobeniusSq J)) := by
  have he : (∑ k : Fin d, ∑ i : Fin d, (2 * η * g i * v k) * J i k) =
      (2 * η) * ∑ k : Fin d, ∑ i : Fin d, (g i * v k) * J i k := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * η)]
  exact mul_le_mul_of_nonneg_left (abs_cross_le J g v) (by positivity)

/-- Bounds for the exact residual integrands of the test balance. The
shifted-power comparison and the bound on its Jacobian are separate,
explicit inputs corresponding to (2.9) and (3.6). -/
theorem pointwiseResidualBounds {d : ℕ} (J K : Matrix (Fin d) (Fin d) ℝ)
    (g v a₀ : Vec d) (f : ℝ) {η M B : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hshift : coordinateSq v ≤ M ^ 2 * coordinateSq a₀)
    (hder : frobeniusSq K ≤ B ^ 2 * frobeniusSq J) :
    let X := η * Real.sqrt (frobeniusSq J)
    let Y := Real.sqrt (coordinateSq g) * Real.sqrt (coordinateSq a₀)
    let Z := η * |f|
    |∑ k : Fin d, ∑ i : Fin d, (2 * η * g i * v k) * J i k| ≤ 2 * M * X * Y ∧
    |f * ∑ k : Fin d, (η ^ 2 * K k k + 2 * η * g k * v k)| ≤
      2 * M * Y * Z + (Real.sqrt (d : ℝ) * B) * X * Z := by
  dsimp only
  have hv := Real.sqrt_le_sqrt hshift
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM] at hv
  have hk := Real.sqrt_le_sqrt hder
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB] at hk
  have h1 := abs_scaled_cross_le J g v hη
  have h2 := abs_trace_le K
  have h3 := abs_pairing_le g v
  constructor
  · refine h1.trans ?_
    have hh := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ 2 * η * Real.sqrt (coordinateSq g) * Real.sqrt (frobeniusSq J) by positivity)
    convert hh using 1 <;> ring
  · have eq : (∑ k : Fin d, (η ^ 2 * K k k + 2 * η * g k * v k)) =
        η ^ 2 * K.trace + (2 * η) * ∑ k : Fin d, g k * v k := by
      simp only [Finset.sum_add_distrib, Matrix.trace, Matrix.diag, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg _) |>.trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg η), abs_of_nonneg (by positivity : 0 ≤ 2 * η)]
    have htrace := h2.trans (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _))
    have hpair := h3.trans (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left htrace (sq_nonneg η))
        (mul_le_mul_of_nonneg_left hpair (show 0 ≤ 2 * η by positivity))) (abs_nonneg f)
    convert hh using 1; ring


/-- Uniform in the regularization, the flux shift, the ball and the cutoff. -/
noncomputable def caccioppoliConstant (d : ℕ) (p L M B : ℝ) : ℝ :=
  let c := min 1 (p - 1) / L ^ 3
  let N := Real.sqrt (d : ℝ) * B
  (2 / c) * (4 * M ^ 2 / c + (2 * M + N ^ 2 / c))

/-- The integrated Caccioppoli calculation for the actual matrix
contractions of (3.7)–(3.10). Structural inputs are the two-sided
matrix bounds used for (3.8), the shifted-flux comparison (2.9), and
the Jacobian comparison (3.6). Integrability and the tested balance
are explicit so this lemma works on an arbitrary measure space. -/
theorem caccioppoliFromBalance310 {S : Type*} [MeasurableSpace S] {d : ℕ}
    (μ : Measure S) {p L M B₀ : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (A H B : S → Matrix (Fin d) (Fin d) ℝ) (g v a₀ : S → Vec d)
    (η w f : S → ℝ)
    (hstruct : ∀ᵐ x ∂μ,
      0 ≤ η x ∧ 0 ≤ w x ∧ (H x)ᵀ = H x ∧
      (symmetricPart (A x) - (w x / L) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      (B x - (min 1 (p - 1) * w x) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      (∀ z, coordinateSq (A x *ᵥ z) ≤ (L * w x) ^ 2 * coordinateSq z) ∧
      coordinateSq (v x) ≤ M ^ 2 * coordinateSq (a₀ x) ∧
      frobeniusSq (B x * H x) ≤ B₀ ^ 2 * frobeniusSq (A x * H x)) :
    let F := fun x => η x ^ 2 * frobeniusSq (A x * H x)
    let G := fun x => coordinateSq (g x) * coordinateSq (a₀ x)
    let D := fun x => η x ^ 2 * f x ^ 2
    let I := fun x => η x ^ 2 * (A x * H x * B x * H x).trace
    let II := fun x => ∑ k : Fin d, ∑ i : Fin d, (2 * η x * g x i * v x k) * (A x * H x) i k
    let III := fun x => f x * ∑ k : Fin d, (η x ^ 2 * (B x * H x) k k + 2 * η x * g x k * v x k)
    Integrable F μ → Integrable G μ → Integrable D μ →
    Integrable I μ → Integrable II μ → Integrable III μ →
    ((∫ x, I x ∂μ) + (∫ x, II x ∂μ) + (∫ x, III x ∂μ) = 0) →
    0 ≤ caccioppoliConstant d p L M B₀ ∧
    (∫ x, F x ∂μ) ≤ caccioppoliConstant d p L M B₀ * (∫ x, G x ∂μ) +
      caccioppoliConstant d p L M B₀ * (∫ x, D x ∂μ) := by
  intro F G D I II III iF iG iD iI iII iIII hbal
  let c := min 1 (p - 1) / L ^ 3
  let N := Real.sqrt (d : ℝ) * B₀
  let X := fun x => η x * Real.sqrt (frobeniusSq (A x * H x))
  let Y := fun x => Real.sqrt (coordinateSq (g x)) * Real.sqrt (coordinateSq (a₀ x))
  let Z := fun x => η x * |f x|
  have hc : 0 < c := div_pos (lt_min zero_lt_one (sub_pos.mpr hp)) (by positivity)
  have heX (x : S) : (X x) ^ 2 = F x := by
    simp [X, F, mul_pow, Real.sq_sqrt (frobeniusSq_nonnegative _)]
  have heY (x : S) : (Y x) ^ 2 = G x := by
    simp [Y, G, mul_pow, Real.sq_sqrt (coordinateSq_nonnegative _)]
  have heZ (x : S) : (Z x) ^ 2 = D x := by simp [Z, D, mul_pow, sq_abs]
  have hII : ∀ᵐ x ∂μ, |II x| ≤ 2 * M * X x * Y x := by
    filter_upwards [hstruct] with x hx
    obtain ⟨hη, _, _, _, _, _, hshift, hder⟩ := hx
    exact (pointwiseResidualBounds (A x * H x) (B x * H x) (g x) (v x) (a₀ x) (f x)
      hη hM hB₀ hshift hder).1
  have hIII : ∀ᵐ x ∂μ, |III x| ≤ 2 * M * Y x * Z x + N * X x * Z x := by
    filter_upwards [hstruct] with x hx
    obtain ⟨hη, _, _, _, _, _, hshift, hder⟩ := hx
    exact (pointwiseResidualBounds (A x * H x) (B x * H x) (g x) (v x) (a₀ x) (f x)
      hη hM hB₀ hshift hder).2
  have hI : c * (∫ x, F x ∂μ) ≤ ∫ x, I x ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (iF.const_mul c) iI ?_
    filter_upwards [hstruct] with x hx
    obtain ⟨_, hw, hH, hA, hB, hOp, _, _⟩ := hx
    obtain ⟨hFH, hHT⟩ := pointwiseCoercivity38 (A x) (H x) (B x) hp hL hw hH hA hB hOp
    calc
      _ = η x ^ 2 * (c * frobeniusSq (A x * H x)) := by dsimp [F]; ring
      _ ≤ I x := mul_le_mul_of_nonneg_left (hFH.trans hHT) (sq_nonneg _)
  have hI' : c * (∫ x, X x ^ 2 ∂μ) ≤ ∫ x, I x ∂μ := by simpa only [heX] using hI
  obtain ⟨hC, _, _, hest⟩ := absorbCaccioppoli310 μ hc hM X Y Z I II III
    (by simpa only [heX] using iF) (by simpa only [heY] using iG)
    (by simpa only [heZ] using iD) iII iIII hII hIII hI' hbal
  exact ⟨hC, by simpa only [heX, heY, heZ, caccioppoliConstant, c, N] using hest⟩


private theorem square_integrable_of_memLp {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {u : S → ℝ} (hu : MemLp u 2 μ) :
    Integrable (fun x => u x ^ 2) μ := by
  simpa only [pow_two] using (memLp_one_iff_integrable.mp (hu.fun_mul (r := 1) hu))

/-- The cutoff estimate (3.10) from the original weak equation. The
regularity of Du and the structural comparisons are explicit inputs.
The test balance and all integrability obligations follow in Lean. -/
theorem caccioppoli310 {d : ℕ} {U : Set (Vec d)}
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
    {p L M B₀ : ℝ} (hp : 1 < p) (hL : 0 < L) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    {s : ℝ} (hs : 0 < s) (ξ : Vec d) (w : Vec d → ℝ)
    (hstruct :
      let V : Vec d → Vec d := fun x j => v j x
      let G := regularizedPower (d := d) p s
      let H : Vec d → Matrix (Fin d) (Fin d) ℝ := fun x j i => (v j).grad x i
      let A := fun x => derivativeMatrix (fderiv ℝ a (V x))
      let B := fun x => derivativeMatrix (fderiv ℝ G (V x))
      ∀ᵐ x ∂volumeMeasureOn U, 0 ≤ w x ∧ (H x)ᵀ = H x ∧
        (symmetricPart (A x) - (w x / L) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
        (B x - (min 1 (p - 1) * w x) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
        (∀ z, coordinateSq (A x *ᵥ z) ≤ (L * w x) ^ 2 * coordinateSq z) ∧
        coordinateSq (G (V x) - G ξ) ≤ M ^ 2 * coordinateSq (a (V x) - a ξ) ∧
        frobeniusSq (B x * H x) ≤ B₀ ^ 2 * frobeniusSq (A x * H x))
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ U) (hη₀ : ∀ x, 0 ≤ η x) :
    let V : Vec d → Vec d := fun x j => v j x
    let H : Vec d → Matrix (Fin d) (Fin d) ℝ := fun x j i => (v j).grad x i
    let J := fun x => derivativeMatrix (fderiv ℝ a (V x)) * H x
    let C := caccioppoliConstant d p L M B₀
    0 ≤ C ∧
    (∫ x in U, η x ^ 2 * frobeniusSq (J x)) ≤
      C * (∫ x in U, cutoffGradientSq η x * coordinateSq (a (V x) - a ξ)) +
      C * (∫ x in U, η x ^ 2 * f x ^ 2) := by
  let V : Vec d → Vec d := fun x j => v j x
  let G := regularizedPower (d := d) p s
  let H : Vec d → Matrix (Fin d) (Fin d) ℝ := fun x j i => (v j).grad x i
  let A := fun x => derivativeMatrix (fderiv ℝ a (V x))
  let B := fun x => derivativeMatrix (fderiv ℝ G (V x))
  let g : Vec d → Vec d := fun x i => (fderiv ℝ η x) (basisVec i)
  let μ := volumeMeasureOn U
  have : IsFiniteMeasure μ := hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hs' := hstruct.mono (fun x hx => And.intro (hη₀ x) hx)
  have hηL : MemLp η ⊤ μ := (hη.continuous.memLp_of_hasCompactSupport hηc).restrict U
  have iJ (i k : Fin d) : MemLp (fun x => (A x * H x) i k) 2 μ := by
    simp only [A, derivativeMatrix_mul_apply]
    exact (boundedCompositionH1 hU v ha hr hRange i).gradMemL2 k
  have ig (i : Fin d) : MemLp (fun x => g x i) ⊤ μ :=
    (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hηc.fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict U
  have ia (j : Fin d) : MemLp (fun x => (a (V x) - a ξ) j) 2 μ :=
    (boundedCompositionH1 hU v ha hr hRange j).memL2.sub (memLp_const (a ξ j))
  have iF : Integrable (fun x => η x ^ 2 * frobeniusSq (A x * H x)) μ := by
    simp_rw [frobeniusSq_eq_sum_columns, coordinateSq, Finset.mul_sum, ← mul_pow]
    exact integrable_finsetSum Finset.univ (fun k _ => integrable_finsetSum Finset.univ (fun i _ =>
      square_integrable_of_memLp (hηL.fun_mul (r := 2) (iJ i k))))
  have iG : Integrable (fun x => coordinateSq (g x) * coordinateSq (a (V x) - a ξ)) μ := by
    simp_rw [coordinateSq, Finset.sum_mul, Finset.mul_sum, ← mul_pow]
    exact integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ =>
      square_integrable_of_memLp ((ig i).fun_mul (r := 2) (ia j))))
  have iD : Integrable (fun x => η x ^ 2 * f x ^ 2) μ := by
    simp_rw [← mul_pow]
    exact square_integrable_of_memLp (hηL.fun_mul (r := 2) hf)
  obtain ⟨iI, iII, iIII, hbal⟩ := testBalanceWithTrace37 hU v ha hr hRange hf h p hs ξ hη hηc hηs
  exact caccioppoliFromBalance310 μ hp hL hM hB₀ A H B g
    (fun x => G (V x) - G ξ) (fun x => a (V x) - a ξ) η w f hs'
    iF iG iD iI iII iIII hbal

end NonlinearCZ
