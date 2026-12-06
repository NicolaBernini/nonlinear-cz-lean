module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open scoped MatrixOrder

namespace NonlinearCZ

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric part of a real matrix; the flux Jacobian need not be symmetric. -/
noncomputable def symmetricPart (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Squared Euclidean norm of a coordinate vector. -/
def coordinateSq (v : ι → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

/-- Squared Frobenius norm. This is not the squared matrix operator norm. -/
def frobeniusSq (H : Matrix ι ι ℝ) : ℝ :=
  (Hᵀ * H).trace

omit [DecidableEq ι] in
theorem frobeniusSq_eq_sum_columns (H : Matrix ι ι ℝ) :
    frobeniusSq H = ∑ j, coordinateSq (fun i => H i j) := by
  simp [frobeniusSq, coordinateSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]

private theorem trace_mul_nonneg_of_posSemidef {P Q : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm (P * Sᴴ) S,
    ← Matrix.mul_assoc]
  exact (hP.mul_mul_conjTranspose_same S).trace_nonneg

omit [DecidableEq ι] in
private theorem trace_symmetricPart_mul (A K : Matrix ι ι ℝ) (hK : Kᵀ = K) :
    (symmetricPart A * K).trace = (A * K).trace := by
  have ht : (Aᵀ * K).trace = (A * K).trace := by
    calc
      (Aᵀ * K).trace = (Kᵀ * A).trace := by
        rw [← Matrix.trace_transpose (Aᵀ * K), Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (A * K).trace := by rw [hK, Matrix.trace_mul_comm]
  rw [symmetricPart, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, ht]
  simp [smul_eq_mul]
  ring

/-- Nonsymmetric trace coercivity. Only symmetry, not positivity, of H is needed.
The lower quadratic-form bounds are given as PSD differences. -/
theorem trace_coercivity (A H B : Matrix ι ι ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : Hᵀ = H)
    (hA : (symmetricPart A - a • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hB : (B - b • (1 : Matrix ι ι ℝ)).PosSemidef) :
    a * b * frobeniusSq H ≤ (A * H * B * H).trace := by
  let K := Hᵀ * B * H
  have hbI : (b • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hb
  have hbpos : B.PosSemidef := by
    simpa only [sub_add_cancel] using hB.add hbI
  have hkpos : K.PosSemidef := by
    simpa only [K, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hbpos.conjTranspose_mul_mul_same H
  have hksymm : Kᵀ = K := by
    have hK : Kᴴ = K := hkpos.1
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK
  have h1 := trace_mul_nonneg_of_posSemidef hA hkpos
  have h2 := (hB.conjTranspose_mul_mul_same H).trace_nonneg
  have h1' : a * K.trace ≤ (A * K).trace := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      trace_symmetricPart_mul A K hksymm, smul_eq_mul] at h1
    exact sub_nonneg.mp h1
  have h2' : b * frobeniusSq H ≤ K.trace := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul] at h2
    exact sub_nonneg.mp h2
  calc
    a * b * frobeniusSq H = a * (b * frobeniusSq H) := by ring
    _ ≤ a * K.trace := mul_le_mul_of_nonneg_left h2' ha
    _ ≤ (A * K).trace := h1'
    _ = (A * H * B * H).trace := by simp [K, hH, Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Lift an upper bound on the action of A on any vector to an upper
bound on its action on the columns of H. -/
theorem frobeniusSq_mul_le (A H : Matrix ι ι ℝ) {q : ℝ}
    (hA : ∀ v, coordinateSq (A *ᵥ v) ≤ q * coordinateSq v) :
    frobeniusSq (A * H) ≤ q * frobeniusSq H := by
  rw [frobeniusSq_eq_sum_columns, frobeniusSq_eq_sum_columns, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact hA (fun i => H i j)

/-- Pointwise matrix form of both lower bounds in (3.8).
A = ∂a(Du), H = D²u, B is the linearizing matrix (3.4), and
w = (|Du|²+s²)^((p−2)/2). The structural bounds from (2.1) and (3.5)
are explicit inputs; this lemma does not prove a chain rule. -/
theorem pointwiseCoercivity38 (A H B : Matrix ι ι ℝ) {p L w : ℝ}
    (hp : 1 < p) (hL : 0 < L) (hw : 0 ≤ w) (hH : Hᵀ = H)
    (hA : (symmetricPart A - (w / L) • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hB : (B - (min 1 (p - 1) * w) • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hOp : ∀ v, coordinateSq (A *ᵥ v) ≤ (L * w) ^ 2 * coordinateSq v) :
    min 1 (p - 1) / L ^ 3 * frobeniusSq (A * H) ≤
      min 1 (p - 1) / L * w ^ 2 * frobeniusSq H ∧
    min 1 (p - 1) / L * w ^ 2 * frobeniusSq H ≤ (A * H * B * H).trace := by
  have hm : 0 ≤ min 1 (p - 1) := le_min (by norm_num) (sub_nonneg.mpr hp.le)
  constructor
  · calc
      _ ≤ min 1 (p - 1) / L ^ 3 * ((L * w) ^ 2 * frobeniusSq H) :=
        mul_le_mul_of_nonneg_left (frobeniusSq_mul_le A H hOp) (by positivity)
      _ = _ := by
        field_simp [hL.ne']
  · calc
      _ = (w / L) * (min 1 (p - 1) * w) * frobeniusSq H := by ring
      _ ≤ _ := trace_coercivity A H B (div_nonneg hw hL.le) (mul_nonneg hm hw) hH hA hB

end NonlinearCZ
