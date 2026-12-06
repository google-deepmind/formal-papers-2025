module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Section 4 Design Matrix, Shift-Invariance, and Uniform Gram Conditioning

Formalizes Section 4 of Kreider, Thomas, and Li
(`arXiv:2508.20339v1`): equipartition grid & design matrix (`equipartitionTime`, `modeBasis`,
`lsqDesignMat`), scale separation & $T_s$-invariance (`scaleDiag`, `normDesignMat`,
`rotBlockDiag`, `normGramMat`, `normGramMat_quad_eq`, `normGramMat_lower_bound_of_zero`),
linear independence (`linearIndependent_exp_complex`, `trigExpMode_linearIndependent_on_Icc`),
continuous Gram coercivity & uniform conditioning (`contGramMat`, `contGramMat_pos_quad`,
`tendsto_normGramMat_zero_equipartitionTime`, `exists_uniform_normGramMat_lower_bound`), and
concrete `M = 1, N = 2` / `ω 0 = 0` witnesses (`sub1.tex`).
-/

public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2508_20339

/-! ### Equipartition Time Grid and Trigonometric-Exponential Design Matrix -/

section DesignGrid

/-- Uniform equipartition grid on $[T_s, T_s + L]$ with $N$ points ($t_0 = T_s$,
$t_{N-1} = T_s + L$ for $N \ge 2$). -/
noncomputable def equipartitionTime (N : ℕ) (T_s L : ℝ) (j : Fin N) : ℝ :=
  T_s + (j : ℝ) / ((N - 1 : ℕ) : ℝ) * L

theorem equipartitionTime_def (N : ℕ) (T_s L : ℝ) :
    equipartitionTime N T_s L = fun j : Fin N ↦ T_s + (j : ℝ) / ((N - 1 : ℕ) : ℝ) * L := by
  rfl

@[simp, grind =] theorem equipartitionTime_apply (N : ℕ) (T_s L : ℝ) (j : Fin N) :
    equipartitionTime N T_s L j = T_s + (j : ℝ) / ((N - 1 : ℕ) : ℝ) * L := by rfl

/-- Initial grid point `equipartitionTime N T_s L ⟨0, hN⟩ = T_s`. -/
theorem equipartitionTime_zero {N : ℕ} (hN : 0 < N) (T_s L : ℝ) :
    equipartitionTime N T_s L ⟨0, hN⟩ = T_s := by simp

/-- Final grid point `equipartitionTime N T_s L ⟨N - 1, _⟩ = T_s + L` for `2 ≤ N`. -/
theorem equipartitionTime_last {N : ℕ} (hN : 2 ≤ N) (T_s L : ℝ) :
    equipartitionTime N T_s L ⟨N - 1, by omega⟩ = T_s + L := by
  simp [div_self (Nat.cast_ne_zero.mpr (by omega) : ((N - 1 : ℕ) : ℝ) ≠ 0)]

/-- Translation decomposition of the equipartition grid around zero. -/
theorem equipartitionTime_eq_add (N : ℕ) (T_s L : ℝ) (j : Fin N) :
    equipartitionTime N T_s L j = T_s + equipartitionTime N 0 L j := by simp

/-- Real damped trigonometric mode basis functions $e^{\mu_k t}\cos(\omega_k t)$ and
$e^{\mu_k t}\sin(\omega_k t)$. -/
noncomputable def modeBasis {M : ℕ} (μ ω : Fin M → ℝ) (p : Fin M × Fin 2) (t : ℝ) : ℝ :=
  Real.exp (μ p.1 * t) * Fin.cases (Real.cos (ω p.1 * t)) (fun _ ↦ Real.sin (ω p.1 * t)) p.2

theorem modeBasis_def {M : ℕ} (μ ω : Fin M → ℝ) (p : Fin M × Fin 2) :
    modeBasis μ ω p = fun t ↦ Real.exp (μ p.1 * t) *
      Fin.cases (Real.cos (ω p.1 * t)) (fun _ ↦ Real.sin (ω p.1 * t)) p.2 := by rfl

@[simp, grind =] theorem modeBasis_apply_zero {M : ℕ} (μ ω : Fin M → ℝ) (k : Fin M) (t : ℝ) :
    modeBasis μ ω (k, 0) t = Real.exp (μ k * t) * Real.cos (ω k * t) := by rfl

@[simp, grind =] theorem modeBasis_apply_one {M : ℕ} (μ ω : Fin M → ℝ) (k : Fin M) (t : ℝ) :
    modeBasis μ ω (k, 1) t = Real.exp (μ k * t) * Real.sin (ω k * t) := by rfl

/-- Every mode basis function `modeBasis μ ω p` is continuous on `ℝ`. -/
theorem continuous_modeBasis {M : ℕ} (μ ω : Fin M → ℝ) (p : Fin M × Fin 2) :
    Continuous (modeBasis μ ω p) := by
  rcases p with ⟨k, s⟩
  fin_cases s <;> [change Continuous (fun t ↦ Real.exp (μ k * t) * Real.cos (ω k * t));
    change Continuous (fun t ↦ Real.exp (μ k * t) * Real.sin (ω k * t))] <;> fun_prop

/-- Least-squares design matrix $\mathscr{X} \in \mathbb{R}^{N \times 2M}$. -/
noncomputable def lsqDesignMat {M N : ℕ} (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) :
    Matrix (Fin N) (Fin M × Fin 2) ℝ :=
  Matrix.of fun j p ↦ modeBasis μ ω p (ts j)

theorem lsqDesignMat_def {M N : ℕ} (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) :
    lsqDesignMat μ ω ts = Matrix.of fun j p ↦ modeBasis μ ω p (ts j) := by rfl

@[simp, grind =] theorem lsqDesignMat_apply {M N : ℕ} (μ ω : Fin M → ℝ) (ts : Fin N → ℝ)
    (j : Fin N) (p : Fin M × Fin 2) : lsqDesignMat μ ω ts j p = modeBasis μ ω p (ts j) := by rfl

end DesignGrid

/-! ### Scale Separation, Orthogonal Rotations, and Exact $T_s$-Invariance -/

section ScaleAndRotation

/-- Diagonal exponential scale matrix $\mathrm{diag}(e^{\mu_k T_s})$. -/
noncomputable def scaleDiag {M : ℕ} (μ : Fin M → ℝ) (T_s : ℝ) :
    Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ :=
  Matrix.diagonal fun p ↦ Real.exp (μ p.1 * T_s)

theorem scaleDiag_def {M : ℕ} (μ : Fin M → ℝ) (T_s : ℝ) :
    scaleDiag μ T_s = Matrix.diagonal fun p ↦ Real.exp (μ p.1 * T_s) := by rfl

@[simp, grind =] theorem scaleDiag_apply {M : ℕ} (μ : Fin M → ℝ) (T_s : ℝ)
    (p q : Fin M × Fin 2) :
    scaleDiag μ T_s p q = if p = q then Real.exp (μ p.1 * T_s) else 0 := by
  simp [scaleDiag_def, Matrix.diagonal_apply]

/-- `scaleDiag μ T_s` has invertible determinant. -/
theorem isUnit_det_scaleDiag {M : ℕ} (μ : Fin M → ℝ) (T_s : ℝ) :
    IsUnit (scaleDiag μ T_s).det := by
  rw [scaleDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Real.exp_ne_zero _

/-- Shift-normalized design matrix with exponential factor $e^{\mu_k (t_j - T_s)}$. -/
noncomputable def normDesignMat {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ) (ts : Fin N → ℝ) :
    Matrix (Fin N) (Fin M × Fin 2) ℝ :=
  Matrix.of fun j p ↦ Real.exp (μ p.1 * (ts j - T_s)) *
    Fin.cases (Real.cos (ω p.1 * ts j)) (fun _ ↦ Real.sin (ω p.1 * ts j)) p.2

theorem normDesignMat_def {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ) (ts : Fin N → ℝ) :
    normDesignMat μ ω T_s ts = Matrix.of fun j p ↦ Real.exp (μ p.1 * (ts j - T_s)) *
      Fin.cases (Real.cos (ω p.1 * ts j)) (fun _ ↦ Real.sin (ω p.1 * ts j)) p.2 := by rfl

@[simp, grind =] theorem normDesignMat_apply_zero {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ)
    (ts : Fin N → ℝ) (j : Fin N) (k : Fin M) : normDesignMat μ ω T_s ts j (k, 0) =
      Real.exp (μ k * (ts j - T_s)) * Real.cos (ω k * ts j) := by rfl

@[simp, grind =] theorem normDesignMat_apply_one {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ)
    (ts : Fin N → ℝ) (j : Fin N) (k : Fin M) : normDesignMat μ ω T_s ts j (k, 1) =
      Real.exp (μ k * (ts j - T_s)) * Real.sin (ω k * ts j) := by rfl

/-- At `T_s = 0`, `normDesignMat` coincides with `lsqDesignMat`. -/
theorem normDesignMat_zero {M N : ℕ} (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) :
    normDesignMat μ ω 0 ts = lsqDesignMat μ ω ts := by
  ext j ⟨k, s⟩; fin_cases s <;> simp

/-- Block-diagonal orthogonal $2 \times 2$ rotation matrix for shift $T_s$. -/
noncomputable def rotBlockDiag {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ) :
    Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Fin.cases
    (Fin.cases (Real.cos (ω p.1 * T_s)) (fun _ ↦ Real.sin (ω p.1 * T_s)) q.2)
    (fun _ ↦ Fin.cases (-Real.sin (ω p.1 * T_s)) (fun _ ↦ Real.cos (ω p.1 * T_s)) q.2)
    p.2 else 0

theorem rotBlockDiag_def {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ) :
    rotBlockDiag ω T_s = Matrix.of fun p q ↦ if p.1 = q.1 then Fin.cases
      (Fin.cases (Real.cos (ω p.1 * T_s)) (fun _ ↦ Real.sin (ω p.1 * T_s)) q.2)
      (fun _ ↦ Fin.cases (-Real.sin (ω p.1 * T_s)) (fun _ ↦ Real.cos (ω p.1 * T_s)) q.2)
      p.2 else 0 := by rfl

theorem rotBlockDiag_apply_ne {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ) {p q : Fin M × Fin 2}
    (h : p.1 ≠ q.1) : rotBlockDiag ω T_s p q = 0 := by simp [rotBlockDiag_def, h]

@[simp, grind =] theorem rotBlockDiag_apply_zero_zero {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ)
    (k₁ k₂ : Fin M) : rotBlockDiag ω T_s (k₁, 0) (k₂, 0) =
      if k₁ = k₂ then Real.cos (ω k₁ * T_s) else 0 := by rfl

@[simp, grind =] theorem rotBlockDiag_apply_zero_one {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ)
    (k₁ k₂ : Fin M) : rotBlockDiag ω T_s (k₁, 0) (k₂, 1) =
      if k₁ = k₂ then Real.sin (ω k₁ * T_s) else 0 := by rfl

@[simp, grind =] theorem rotBlockDiag_apply_one_zero {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ)
    (k₁ k₂ : Fin M) : rotBlockDiag ω T_s (k₁, 1) (k₂, 0) =
      if k₁ = k₂ then -Real.sin (ω k₁ * T_s) else 0 := by rfl

@[simp, grind =] theorem rotBlockDiag_apply_one_one {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ)
    (k₁ k₂ : Fin M) : rotBlockDiag ω T_s (k₁, 1) (k₂, 1) =
      if k₁ = k₂ then Real.cos (ω k₁ * T_s) else 0 := by rfl

/-- `rotBlockDiag ω T_s` is orthogonal: `(rotBlockDiag ω T_s)ᵀ * rotBlockDiag ω T_s = 1`. -/
theorem rotBlockDiag_transpose_mul_self {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ) :
    (rotBlockDiag ω T_s)ᵀ * rotBlockDiag ω T_s = 1 := by
  ext ⟨k₁, a⟩ ⟨k₂, b⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rcases eq_or_ne k₁ k₂ with rfl | hk
  · rw [Finset.sum_eq_single k₁ (fun k _ hkk ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [Matrix.transpose_apply, rotBlockDiag_apply_ne ω T_s hkk, zero_mul]) (by simp),
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> simp [← sq] <;>
      nlinarith [Real.cos_sq_add_sin_sq (ω k₁ * T_s)]
  · rw [Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ (hk (congrArg Prod.fst h)).elim]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases h1 : k = k₁
    · subst h1; rw [rotBlockDiag_apply_ne ω T_s hk, mul_zero]
    · rw [Matrix.transpose_apply, rotBlockDiag_apply_ne ω T_s h1, zero_mul]

/-- Euclidean dot-product preservation under `rotBlockDiag ω T_s`. -/
theorem dotProduct_rotBlockDiag_mulVec {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ)
    (v : Fin M × Fin 2 → ℝ) :
    (rotBlockDiag ω T_s *ᵥ v) ⬝ᵥ (rotBlockDiag ω T_s *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, rotBlockDiag_transpose_mul_self,
    Matrix.vecMul_one]

/-- Sum-of-squares preservation under `rotBlockDiag ω T_s`. -/
theorem sum_sq_rotBlockDiag_mulVec {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ) (v : Fin M × Fin 2 → ℝ) :
    ∑ p, (rotBlockDiag ω T_s *ᵥ v) p ^ 2 = ∑ p, v p ^ 2 := by
  simpa [dotProduct, sq] using dotProduct_rotBlockDiag_mulVec ω T_s v

/-- Euclidean `L²` norm preservation on `EuclideanSpace ℝ (Fin M × Fin 2)`. -/
theorem norm_toLp_rotBlockDiag_mulVec {M : ℕ} (ω : Fin M → ℝ) (T_s : ℝ)
    (v : Fin M × Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (rotBlockDiag ω T_s *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simpa [EuclideanSpace.norm_sq_eq] using sum_sq_rotBlockDiag_mulVec ω T_s v

/-- Exact scale separation: `lsqDesignMat μ ω ts = normDesignMat μ ω T_s ts * scaleDiag μ T_s`. -/
theorem lsqDesignMat_eq_normDesignMat_mul_scaleDiag {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ)
    (ts : Fin N → ℝ) : lsqDesignMat μ ω ts = normDesignMat μ ω T_s ts * scaleDiag μ T_s := by
  ext j ⟨k, s⟩; rw [scaleDiag_def, Matrix.mul_diagonal]
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, lsqDesignMat_apply,
    modeBasis_apply_zero, modeBasis_apply_one, normDesignMat_apply_zero, normDesignMat_apply_one]
  · rw [mul_right_comm _ (Real.cos _), ← Real.exp_add]; congr 2; ring
  · rw [mul_right_comm _ (Real.sin _), ← Real.exp_add]; congr 2; ring

/-- Exact rotation shift identity:
`normDesignMat μ ω T_s (fun j ↦ T_s + u j) = lsqDesignMat μ ω u * rotBlockDiag ω T_s`. -/
theorem normDesignMat_add_eq_lsqDesignMat_mul_rotBlockDiag {M N : ℕ} (μ ω : Fin M → ℝ)
    (T_s : ℝ) (u : Fin N → ℝ) :
    normDesignMat μ ω T_s (fun j ↦ T_s + u j) = lsqDesignMat μ ω u * rotBlockDiag ω T_s := by
  ext j ⟨k, s⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k
    (fun _ _ hkk ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [rotBlockDiag_apply_ne ω T_s hkk, mul_zero]) (by simp), Fin.sum_univ_two]
  fin_cases s <;> simp [mul_add, Real.cos_add, Real.sin_add] <;> ring

/-- Normalized Gram matrix $N^{-1} \mathscr{X}_{\mathrm{norm}}^{\mathsf{T}}
\mathscr{X}_{\mathrm{norm}}$. -/
noncomputable def normGramMat {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ) (ts : Fin N → ℝ) :
    Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ :=
  (N : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts)

theorem normGramMat_def {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ) (ts : Fin N → ℝ) :
    normGramMat μ ω T_s ts =
      (N : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts) := by rfl

@[simp, grind =] theorem normGramMat_apply {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ) (ts : Fin N → ℝ)
    (p q : Fin M × Fin 2) : normGramMat μ ω T_s ts p q =
      (N : ℝ)⁻¹ * ∑ j : Fin N, normDesignMat μ ω T_s ts j p * normDesignMat μ ω T_s ts j q := by
  simp [normGramMat_def, ProbabilityTheory.gramMatrix_apply, smul_eq_mul]

/-- Exact $T_s$-conjugation of `normGramMat` under shifting `ts j = T_s + u j`. -/
theorem normGramMat_add_eq {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ) (u : Fin N → ℝ) :
    normGramMat μ ω T_s (fun j ↦ T_s + u j) =
      (rotBlockDiag ω T_s)ᵀ * normGramMat μ ω 0 u * rotBlockDiag ω T_s := by
  rw [normGramMat_def, normGramMat_def, ProbabilityTheory.gramMatrix_def,
    ProbabilityTheory.gramMatrix_def, normDesignMat_add_eq_lsqDesignMat_mul_rotBlockDiag,
    ← normDesignMat_zero μ ω u, Matrix.transpose_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- Exact $T_s$-invariance of the normalized Gram quadratic form. -/
theorem normGramMat_quad_eq {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ) (u : Fin N → ℝ)
    (v : Fin M × Fin 2 → ℝ) :
    v ⬝ᵥ (normGramMat μ ω T_s (fun j ↦ T_s + u j) *ᵥ v) =
      (rotBlockDiag ω T_s *ᵥ v) ⬝ᵥ (normGramMat μ ω 0 u *ᵥ (rotBlockDiag ω T_s *ᵥ v)) := by
  rw [normGramMat_add_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Positive quadratic lower bound on `normGramMat` implies invertibility of
`(gramMatrix (lsqDesignMat μ ω ts)).det`. -/
theorem isUnit_det_gramMatrix_lsqDesignMat_of_lower_bound {M N : ℕ} (μ ω : Fin M → ℝ)
    (T_s : ℝ) (ts : Fin N → ℝ) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ v, c * ∑ p, v p ^ 2 ≤ v ⬝ᵥ (normGramMat μ ω T_s ts *ᵥ v)) :
    IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det := by
  have hinj : Function.Injective (normDesignMat μ ω T_s ts).mulVec := fun v₁ v₂ hv ↦ by
    have hv0 : normDesignMat μ ω T_s ts *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have hq := hlb (v₁ - v₂)
    rw [normGramMat_def, ProbabilityTheory.gramMatrix_def, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero, smul_zero, dotProduct_zero] at hq
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg ((v₁ - v₂) q)).mp
      (le_antisymm (nonpos_of_mul_nonpos_right hq hc) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    ext p; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 p (Finset.mem_univ p)))
  have hgram : ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts) = (scaleDiag μ T_s)ᵀ *
      ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts) * scaleDiag μ T_s := by
    simp only [ProbabilityTheory.gramMatrix_def, lsqDesignMat_eq_normDesignMat_mul_scaleDiag
      μ ω T_s ts, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact ((isUnit_det_scaleDiag μ T_s).mul
    ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective _).mpr hinj)).mul
    (isUnit_det_scaleDiag μ T_s)

/-- Any positive quadratic lower bound at `T_s = 0` persists uniformly across every `T_s : ℝ` and
guarantees invertibility of the unnormalized Gram determinant. -/
theorem normGramMat_lower_bound_of_zero {M N : ℕ} (μ ω : Fin M → ℝ) (u : Fin N → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hlb : ∀ w, c * ∑ p, w p ^ 2 ≤ w ⬝ᵥ (normGramMat μ ω 0 u *ᵥ w)) (T_s : ℝ) :
    (∀ v, c * ∑ p, v p ^ 2 ≤ v ⬝ᵥ (normGramMat μ ω T_s (fun j ↦ T_s + u j) *ᵥ v)) ∧
      IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω (fun j ↦ T_s + u j))).det := by
  have hquad : ∀ v, c * ∑ p, v p ^ 2 ≤
      v ⬝ᵥ (normGramMat μ ω T_s (fun j ↦ T_s + u j) *ᵥ v) := fun v ↦ by
    rw [normGramMat_quad_eq, ← sum_sq_rotBlockDiag_mulVec ω T_s v]; exact hlb _
  exact ⟨hquad, isUnit_det_gramMatrix_lsqDesignMat_of_lower_bound μ ω T_s _ hc hquad⟩

end ScaleAndRotation

/-! ### Complex Exponential and Trigonometric-Exponential Linear Independence -/

section ExpLinearIndependence

/-- Complex exponential functions `t ↦ Complex.exp (s i * t)` with pairwise distinct exponents
`s : Fin K → ℂ` are linearly independent on `[a, b]` (`a < b`). -/
theorem linearIndependent_exp_complex_Icc {a b : ℝ} (hab : a < b) :
    ∀ {K : ℕ} (s : Fin K → ℂ), Function.Injective s → ∀ (c : Fin K → ℂ),
      (∀ t ∈ Set.Icc a b, ∑ i : Fin K, c i * Complex.exp (s i * (t : ℂ)) = 0) →
      ∀ i : Fin K, c i = 0
  | 0, _, _, _, _ => fun i ↦ Fin.elim0 i
  | K + 1, s, hs, c, h => by
    let a' := a + (b - a) / 4; let b' := b - (b - a) / 4
    have hab' : a' < b' := by dsimp [a', b']; linarith
    let s' : Fin K → ℂ := fun j ↦ s j.succ - s 0
    have hs' : Function.Injective s' := fun _ _ hj ↦
      Fin.succ_injective K (hs (sub_left_inj.mp hj))
    let c' : Fin K → ℂ := fun j ↦ c j.succ * (s j.succ - s 0)
    have hderiv : ∀ t ∈ Set.Icc a' b',
        ∑ j : Fin K, c' j * Complex.exp (s' j * (t : ℂ)) = 0 := fun t ht ↦ by
      let F : ℝ → ℂ := fun x ↦ c 0 + ∑ j : Fin K, c j.succ * Complex.exp (s' j * (x : ℂ))
      have hF_ev : F =ᶠ[𝓝 t] 0 := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo a b, Ioo_mem_nhds
          (by dsimp [a'] at ht; linarith [ht.1]) (by dsimp [b'] at ht; linarith [ht.2]),
          fun x hx ↦ ?_⟩
        have h0 := congrArg (· * Complex.exp (-(s 0 * (x : ℂ))))
          (h x (Set.Ioo_subset_Icc_self hx))
        rw [zero_mul, Finset.sum_mul, Fin.sum_univ_succ] at h0
        simpa [F, s', mul_assoc, ← Complex.exp_add, sub_eq_add_neg, add_mul, neg_mul] using h0
      have hF1 : HasDerivAt F (∑ j : Fin K, c' j * Complex.exp (s' j * (t : ℂ))) t := by
        simpa only [zero_add] using (hasDerivAt_const t (c 0)).fun_add
          (HasDerivAt.fun_sum fun j _ ↦ by
            have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
              simpa using (hasDerivAt_id t).ofReal_comp
            convert ((hof.const_mul (s' j)).cexp).const_mul (c j.succ) using 1
            dsimp [c']; ring)
      exact hF1.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hF_ev)
    have hsucc : ∀ j : Fin K, c j.succ = 0 := fun j ↦
      (mul_eq_zero.mp (linearIndependent_exp_complex_Icc hab' s' hs' c' hderiv j)).resolve_right
        (sub_ne_zero.mpr fun heq ↦ Fin.succ_ne_zero j (hs heq))
    have h0_eq := h a ⟨le_rfl, hab.le⟩
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by rw [hsucc j, zero_mul], add_zero]
      at h0_eq
    exact Fin.cases ((mul_eq_zero.mp h0_eq).resolve_right (Complex.exp_ne_zero _)) hsucc

/-- Complex exponential functions `t ↦ Complex.exp (s i * t)` with pairwise distinct exponents
`s : Fin K → ℂ` are linearly independent on `[0, L]` (`0 < L`). -/
theorem linearIndependent_exp_complex {L : ℝ} (hL : 0 < L) {K : ℕ} (s : Fin K → ℂ)
    (hs : Function.Injective s) (c : Fin K → ℂ)
    (h : ∀ t ∈ Set.Icc 0 L, ∑ i : Fin K, c i * Complex.exp (s i * (t : ℂ)) = 0) :
    ∀ i : Fin K, c i = 0 := linearIndependent_exp_complex_Icc hL s hs c h

/-- Linear independence on `[0, L]` (`0 < L`) of `modeBasis μ ω` whenever `∀ k, ω k ≠ 0` and
`(μ k, |ω k|)` are pairwise distinct. -/
theorem trigExpMode_linearIndependent_on_Icc {M : ℕ} {μ ω : Fin M → ℝ} {L : ℝ} (hL : 0 < L)
    (hω : ∀ k, ω k ≠ 0) (hpair : ∀ k₁ k₂, k₁ ≠ k₂ → (μ k₁, |ω k₁|) ≠ (μ k₂, |ω k₂|))
    (c : Fin M × Fin 2 → ℝ)
    (h : ∀ t ∈ Set.Icc 0 L, ∑ p : Fin M × Fin 2, c p * modeBasis μ ω p t = 0) :
    ∀ p : Fin M × Fin 2, c p = 0 := by
  let e : Fin M × Fin 2 ≃ Fin (2 * M) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Fintype.card_fin, mul_comm])
  let s : Fin M × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then (μ p.1 : ℂ) + Complex.I * (ω p.1 : ℂ)
    else (μ p.1 : ℂ) - Complex.I * (ω p.1 : ℂ)
  let a : Fin M × Fin 2 → ℂ := fun p ↦
    if p.2 = 0 then ((c (p.1, 0) : ℂ) - Complex.I * (c (p.1, 1) : ℂ)) / 2
    else ((c (p.1, 0) : ℂ) + Complex.I * (c (p.1, 1) : ℂ)) / 2
  have hs_inj : Function.Injective s := fun ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ hseq ↦ by
    have hre : μ k₁ = μ k₂ := by
      have h1 := congrArg Complex.re hseq; fin_cases u₁ <;> fin_cases u₂ <;> simpa [s] using h1
    have him_abs : |ω k₁| = |ω k₂| := by
      have h1 := congrArg (fun z : ℂ ↦ |z.im|) hseq
      fin_cases u₁ <;> fin_cases u₂ <;> simpa [s, abs_neg] using h1
    obtain rfl : k₁ = k₂ := by_contra fun hne ↦ hpair k₁ k₂ hne (Prod.ext hre him_abs)
    have him := congrArg Complex.im hseq
    fin_cases u₁ <;> fin_cases u₂ <;> simp [s] at him <;>
      first | rfl | exact (hω k₁ (by linarith)).elim
  have hsum_eq : ∀ t : ℝ, ∑ i : Fin (2 * M), a (e.symm i) * Complex.exp (s (e.symm i) * (t : ℂ)) =
      ((∑ p : Fin M × Fin 2, c p * modeBasis μ ω p t : ℝ) : ℂ) := fun t ↦ by
    rw [e.symm.sum_comp (fun p ↦ a p * Complex.exp (s p * (t : ℂ))), Fintype.sum_prod_type,
      Fintype.sum_prod_type, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : Complex.exp (s (k, 0) * (t : ℂ)) = (Real.exp (μ k * t) : ℂ) *
        ((Real.cos (ω k * t) : ℂ) + (Real.sin (ω k * t) : ℂ) * Complex.I) := by
      rw [show s (k, 0) * (t : ℂ) = ((μ k * t : ℝ) : ℂ) + ((ω k * t : ℝ) : ℂ) * Complex.I
        by simp [s]; ring, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    have h1 : Complex.exp (s (k, 1) * (t : ℂ)) = (Real.exp (μ k * t) : ℂ) *
        ((Real.cos (ω k * t) : ℂ) - (Real.sin (ω k * t) : ℂ) * Complex.I) := by
      rw [show s (k, 1) * (t : ℂ) = ((μ k * t : ℝ) : ℂ) + ((-(ω k * t) : ℝ) : ℂ) * Complex.I
        by simp [s]; ring, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp,
        Real.cos_neg, Real.sin_neg]; simp [sub_eq_add_neg]
    simp only [Fin.isValue, modeBasis_apply_zero, modeBasis_apply_one, Complex.ofReal_add,
      Complex.ofReal_mul, h0, h1, a, ite_true, one_ne_zero, ite_false]
    linear_combination -((Real.exp (μ k * t) : ℂ) * (Real.sin (ω k * t) : ℂ) * (c (k, 1) : ℂ)) *
      Complex.I_sq
  have ha_zero := linearIndependent_exp_complex hL (s ∘ e.symm) (hs_inj.comp e.symm.injective)
    (a ∘ e.symm) fun t ht ↦ by simp [hsum_eq t, h t ht]
  intro ⟨k, u⟩
  have h0 : a (k, 0) = 0 := by simpa using ha_zero (e (k, 0))
  have h1 : a (k, 1) = 0 := by simpa using ha_zero (e (k, 1))
  simp only [a, ite_true, one_ne_zero, ite_false] at h0 h1
  fin_cases u <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact Complex.ofReal_eq_zero.mp (by linear_combination h0 + h1)
  · exact Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination h1 - h0)).resolve_left Complex.I_ne_zero)

end ExpLinearIndependence

/-! ### Continuous Gram Matrix, Riemann-Sum Convergence, and Uniform Conditioning -/

section ContinuousGramAndUniformBound

/-- Continuous $L^2$-normalized Gram matrix on $[0, L]$ with `(p, q)` entry
$L^{-1} \int_0^L \phi_p(u)\phi_q(u)\,du$. -/
noncomputable def contGramMat {M : ℕ} (μ ω : Fin M → ℝ) (L : ℝ) :
    Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ :=
  Matrix.of fun p q ↦ L⁻¹ * ∫ u in (0 : ℝ)..L, modeBasis μ ω p u * modeBasis μ ω q u

theorem contGramMat_def {M : ℕ} (μ ω : Fin M → ℝ) (L : ℝ) :
    contGramMat μ ω L = Matrix.of fun p q ↦
      L⁻¹ * ∫ u in (0 : ℝ)..L, modeBasis μ ω p u * modeBasis μ ω q u := by rfl

@[simp, grind =] theorem contGramMat_apply {M : ℕ} (μ ω : Fin M → ℝ) (L : ℝ)
    (p q : Fin M × Fin 2) :
    contGramMat μ ω L p q = L⁻¹ * ∫ u in (0 : ℝ)..L, modeBasis μ ω p u * modeBasis μ ω q u := by
  rfl

/-- Quadratic form identity for `contGramMat`. -/
theorem contGramMat_quad_eq {M : ℕ} (μ ω : Fin M → ℝ) (L : ℝ) (v : Fin M × Fin 2 → ℝ) :
    v ⬝ᵥ (contGramMat μ ω L *ᵥ v) =
      L⁻¹ * ∫ u in (0 : ℝ)..L, (∑ p : Fin M × Fin 2, v p * modeBasis μ ω p u) ^ 2 := by
  have hint : ∀ p q : Fin M × Fin 2, IntervalIntegrable (fun u ↦
      (v p * v q) * (modeBasis μ ω p u * modeBasis μ ω q u)) MeasureTheory.volume 0 L :=
    fun p q ↦ (continuous_const.mul ((continuous_modeBasis μ ω p).mul
      (continuous_modeBasis μ ω q))).intervalIntegrable 0 L
  have hfun : ∀ p, (∑ q : Fin M × Fin 2, fun u ↦ (v p * v q) *
        (modeBasis μ ω p u * modeBasis μ ω q u)) =
      fun u ↦ ∑ q, (v p * v q) * (modeBasis μ ω p u * modeBasis μ ω q u) :=
    fun p ↦ funext fun u ↦ Finset.sum_apply u Finset.univ _
  have hsq : ∀ u, (∑ p : Fin M × Fin 2, v p * modeBasis μ ω p u) ^ 2 =
      ∑ p, ∑ q, (v p * v q) * (modeBasis μ ω p u * modeBasis μ ω q u) := fun u ↦ by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hsq]
  rw [intervalIntegral.integral_finsetSum fun p _ ↦
    hfun p ▸ IntervalIntegrable.sum Finset.univ fun q _ ↦ hint p q]
  simp_rw [intervalIntegral.integral_finsetSum fun q _ ↦ hint _ q,
    intervalIntegral.integral_const_mul, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [contGramMat_apply]; ring

/-- Strict coercivity of `contGramMat μ ω L` whenever `0 < L`, `∀ k, ω k ≠ 0`, and `(μ k, |ω k|)`
are pairwise distinct. -/
theorem contGramMat_pos_quad {M : ℕ} (μ ω : Fin M → ℝ) {L : ℝ} (hL : 0 < L)
    (hω : ∀ k, ω k ≠ 0) (hpair : ∀ k₁ k₂, k₁ ≠ k₂ → (μ k₁, |ω k₁|) ≠ (μ k₂, |ω k₂|)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v : Fin M × Fin 2 → ℝ,
      c₀ * ∑ p, v p ^ 2 ≤ v ⬝ᵥ (contGramMat μ ω L *ᵥ v) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, fun _ ↦ by simp [dotProduct]⟩
  let Q : (Fin M × Fin 2 → ℝ) → ℝ := fun v ↦ v ⬝ᵥ (contGramMat μ ω L *ᵥ v)
  have hQ_cont : Continuous Q := by simp only [Q, dotProduct, Matrix.mulVec]; fun_prop
  have hQ_pos : ∀ v : Fin M × Fin 2 → ℝ, v ≠ 0 → 0 < Q v := fun v hv ↦ by
    dsimp [Q]; rw [contGramMat_quad_eq]; refine mul_pos (inv_pos.mpr hL) ?_
    let g : ℝ → ℝ := fun u ↦ (∑ p : Fin M × Fin 2, v p * modeBasis μ ω p u) ^ 2
    have hg_cont : Continuous g := by
      have : ∀ p, Continuous (fun u ↦ v p * modeBasis μ ω p u) :=
        fun p ↦ continuous_const.mul (continuous_modeBasis μ ω p)
      fun_prop
    obtain ⟨u₀, hu₀_mem, hu₀_pos⟩ : ∃ u₀ ∈ Set.Icc (0 : ℝ) L, 0 < g u₀ := by
      by_contra hnot; push Not at hnot
      exact hv (funext (trigExpMode_linearIndependent_on_Icc hL hω hpair v fun u hu ↦
        sq_eq_zero_iff.mp (le_antisymm (hnot u hu) (sq_nonneg _))))
    obtain ⟨u₁, hu₁_g, hu₁_oo⟩ := mem_closure_iff_nhds.mp (by rwa [closure_Ioo hL.ne] :
        u₀ ∈ closure (Set.Ioo (0 : ℝ) L)) (g ⁻¹' Set.Ioi 0)
      ((isOpen_Ioi.preimage hg_cont).mem_nhds hu₀_pos)
    have hmeas_pos := (isOpen_Ioo.inter (isOpen_Ioi.preimage hg_cont)).measure_pos
      MeasureTheory.volume ⟨u₁, hu₁_oo, hu₁_g⟩
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hg_cont.intervalIntegrable 0 L)]
    exact ⟨hL, hmeas_pos.trans_le (MeasureTheory.measure_mono fun u ⟨h1, h2⟩ ↦
      ⟨Function.mem_support.mpr (Set.mem_Ioi.mp h2).ne', Set.Ioo_subset_Ioc_self h1⟩)⟩
  let S : Set (Fin M × Fin 2 → ℝ) := {v | ∑ p, v p ^ 2 = 1}
  have hS_sub : S ⊆ Metric.closedBall 0 1 := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun p ↦ (sq_le_one_iff_abs_le_one _).mp (by
      have := Finset.single_le_sum (fun q _ ↦ sq_nonneg (v q)) (Finset.mem_univ p)
      linarith [show ∑ q, v q ^ 2 = 1 from hv])
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := ((isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_singleton.preimage (by fun_prop : Continuous fun v : Fin M × Fin 2 → ℝ ↦
      ∑ p, v p ^ 2)) hS_sub).exists_isMinOn
    ⟨fun p ↦ if p = (⟨0, hM⟩, 0) then 1 else 0, by simp⟩ hQ_cont.continuousOn
  refine ⟨Q v₀, hQ_pos v₀ fun h0 ↦ by simp [h0] at hv₀_mem, fun v ↦ ?_⟩
  by_cases hv0 : ∑ p, v p ^ 2 = 0
  · simp [funext fun p ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg (v q)).mp hv0 p (by simp))]
  · have hsum_pos : 0 < ∑ p, v p ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv0)
    let w : Fin M × Fin 2 → ℝ := (Real.sqrt (∑ p, v p ^ 2))⁻¹ • v
    have hmin_w : Q v₀ ≤ Q w := hv₀_min (by
      change ∑ p, ((Real.sqrt (∑ q, v q ^ 2))⁻¹ * v p) ^ 2 = 1
      simp_rw [mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hsum_pos.le,
        inv_mul_cancel₀ hsum_pos.ne'])
    have hQw : Q w = (∑ p, v p ^ 2)⁻¹ * Q v := by
      simp only [Q, w, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hsum_pos.le]
    rw [hQw] at hmin_w; linarith [(le_inv_mul_iff₀ hsum_pos).mp hmin_w]

/-- Convergence of the `equipartitionTime` average of any continuous function on `[0, L]`
(`0 < L`) to `L⁻¹ * ∫ u in 0..L, g u`. -/
theorem tendsto_equipartitionSum_intervalIntegral {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 L)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, g (equipartitionTime N 0 L j))
      atTop (𝓝 (L⁻¹ * ∫ u in (0 : ℝ)..L, g u)) := by
  have hleft : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ j : Fin K, g ((j : ℝ) / (K : ℝ) * L))
      atTop (𝓝 (L⁻¹ * ∫ u in (0 : ℝ)..L, g u)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (L / δ)
    refine ⟨max K₀ 1, fun K hK ↦ ?_⟩
    have hK_real : (0 : ℝ) < (K : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_trans (le_max_right K₀ 1) hK))
    let h : ℝ := L / (K : ℝ)
    have hh_pos : 0 < h := div_pos hL hK_real
    have hh_lt : h < δ := by
      rw [div_lt_iff₀ hK_real]
      have : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left K₀ 1) hK)
      linarith [(div_lt_iff₀ hδ_pos).mp (hK₀.trans_le this)]
    have hKh : (K : ℝ) * h = L := mul_div_cancel₀ L hK_real.ne'
    have hcell_sub : ∀ i < K, Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) ⊆ Set.Icc 0 L :=
      fun i hi ↦ Set.Icc_subset_Icc (by positivity)
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) hh_pos.le).trans_eq
          hKh)
    have hint_eq : ∑ i ∈ Finset.range K, ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), g u =
        ∫ u in (0 : ℝ)..L, g u := by
      simpa only [Nat.cast_zero, zero_mul, hKh] using
        intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
          (a := fun k : ℕ ↦ (k : ℝ) * h) (f := g) (n := K) fun i hi ↦
          (hg.mono (by rw [Set.uIcc_of_le (by push_cast; linarith)]; exact hcell_sub i hi))
            |>.intervalIntegrable (μ := MeasureTheory.volume)
    have hsum_eq : (K : ℝ)⁻¹ * ∑ j : Fin K, g ((j : ℝ) / (K : ℝ) * L) = L⁻¹ *
        ∑ i ∈ Finset.range K, ∫ _ in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), g ((i : ℝ) * h) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((i + 1 : ℕ) : ℝ) * h - (i : ℝ) * h = h by push_cast; ring,
        show (i : ℝ) / (K : ℝ) * L = (i : ℝ) * h by dsimp [h]; ring]
      dsimp [h]; field_simp [hL.ne', hK_real.ne']
    rw [Real.dist_eq, hsum_eq, ← hint_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hL)]
    have hcell : ∀ i ∈ Finset.range K,
        |(∫ _ in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), g ((i : ℝ) * h)) -
          ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), g u| ≤ (ε / 2) * h := fun i hi ↦ by
      have hi_lt := Finset.mem_range.mp hi
      have hle : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      rw [← intervalIntegral.integral_sub intervalIntegrable_const ((hg.mono (by
        rw [Set.uIcc_of_le hle]; exact hcell_sub i hi_lt)).intervalIntegrable
          (μ := MeasureTheory.volume))]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
        (a := (i : ℝ) * h) (b := ((i + 1 : ℕ) : ℝ) * h)
        (f := fun u ↦ g ((i : ℝ) * h) - g u) fun u hu ↦ by
        rw [Set.uIoc_of_le hle] at hu
        have hdist : dist ((i : ℝ) * h) u < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> push_cast at hu ⊢ <;> linarith [hu.1, hu.2]
        simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ_spec ((i : ℝ) * h)
          (hcell_sub i hi_lt ⟨le_rfl, hle⟩) u (hcell_sub i hi_lt ⟨hu.1.le, hu.2⟩) hdist).le
      rwa [Real.norm_eq_abs, show |(((i + 1 : ℕ) : ℝ) * h) - (i : ℝ) * h| = h by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left,
          abs_of_pos hh_pos]] at hbd
    have hconst : ∑ _ ∈ Finset.range K, (ε / 2) * h = L * (ε / 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [h]; field_simp [hK_real.ne']
    calc L⁻¹ * |∑ i ∈ Finset.range K, _|
        ≤ L⁻¹ * (L * (ε / 2)) := mul_le_mul_of_nonneg_left
            (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)).trans_eq hconst)
            (inv_pos.mpr hL).le
      _ = ε / 2 := by field_simp [hL.ne']
      _ < ε := half_lt_self hε
  have hratio : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (N : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_div,
      div_self (Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]
  have hcomb := (hratio.mul (hleft.comp (tendsto_sub_atTop_nat 1))).add (by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).mul_const
      (g L) : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * g L) atTop (𝓝 0))
  rw [one_mul, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, N = K + 1 := ⟨N - 1, by omega⟩
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1_ne : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fin.sum_univ_castSucc]
  simp only [Function.comp_apply, Nat.add_sub_cancel, equipartitionTime_apply, zero_add,
    Fin.val_castSucc, Fin.val_last, div_self hK_ne, one_mul, div_mul_eq_mul_div]
  simp_rw [show ∀ x : ℕ, (x : ℝ) * L / (K : ℝ) = L * (x : ℝ) / (K : ℝ) from fun x ↦ by ring]
  field_simp [hK_ne, hK1_ne]; rfl

/-- Entrywise Riemann-sum convergence of `normGramMat μ ω 0 (equipartitionTime N 0 L)` to
`contGramMat μ ω L` as `N → ∞`. -/
theorem tendsto_normGramMat_zero_equipartitionTime {M : ℕ} (μ ω : Fin M → ℝ) {L : ℝ} (hL : 0 < L)
    (p q : Fin M × Fin 2) :
    Tendsto (fun N : ℕ ↦ normGramMat μ ω 0 (equipartitionTime N 0 L) p q)
      atTop (𝓝 (contGramMat μ ω L p q)) := by
  have hg : ContinuousOn (fun u ↦ modeBasis μ ω p u * modeBasis μ ω q u) (Set.Icc 0 L) :=
    ((continuous_modeBasis μ ω p).mul (continuous_modeBasis μ ω q)).continuousOn
  simpa only [normGramMat_apply, normDesignMat_zero, lsqDesignMat_apply, contGramMat_apply] using
    tendsto_equipartitionSum_intervalIntegral hL hg

/-- **Uniform Gram conditioning across shifted equipartition windows**: for `0 < L`, nonzero
frequencies `ω k ≠ 0`, and pairwise distinct `(μ k, |ω k|)`, there exist `c > 0` and `N₀ ≥ 2`
such that for all `N ≥ N₀` and all `T_s : ℝ`, `normGramMat μ ω T_s (equipartitionTime N T_s L)`
has uniform quadratic lower bound `c` and
`(gramMatrix (lsqDesignMat μ ω (equipartitionTime N T_s L))).det` is a unit. -/
theorem exists_uniform_normGramMat_lower_bound {M : ℕ} (μ ω : Fin M → ℝ) {L : ℝ} (hL : 0 < L)
    (hω : ∀ k, ω k ≠ 0) (hpair : ∀ k₁ k₂, k₁ ≠ k₂ → (μ k₁, |ω k₁|) ≠ (μ k₂, |ω k₂|)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ T_s : ℝ,
      (∀ v, c * ∑ p, v p ^ 2 ≤ v ⬝ᵥ (normGramMat μ ω T_s (equipartitionTime N T_s L) *ᵥ v)) ∧
      IsUnit
        (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω (equipartitionTime N T_s L))).det := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, 2, le_rfl, fun _ _ _ ↦ ⟨fun _ ↦ by simp [dotProduct], by
      simp [Matrix.det_isEmpty]⟩⟩
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ := contGramMat_pos_quad μ ω hL hω hpair
  let dim : ℝ := (Fintype.card (Fin M × Fin 2) : ℝ)
  have hdim_pos : 0 < dim := Nat.cast_pos.mpr (by simp [Fintype.card_prod, hM])
  let tol : ℝ := c₀ / (2 * dim)
  have htol_pos : 0 < tol := by positivity
  have hev : ∀ᶠ N in atTop, ∀ p q : Fin M × Fin 2,
      |normGramMat μ ω 0 (equipartitionTime N 0 L) p q - contGramMat μ ω L p q| < tol := by
    rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
    simpa [Real.dist_eq] using (tendsto_normGramMat_zero_equipartitionTime μ ω hL p q).eventually
      (Metric.ball_mem_nhds _ htol_pos)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c₀ / 2, half_pos hc₀_pos, max N₁ 2, le_max_right N₁ 2, fun N hN T_s ↦ ?_⟩
  have hentry := hN₁ N (le_trans (le_max_left N₁ 2) hN)
  have hzero_lb : ∀ w : Fin M × Fin 2 → ℝ, (c₀ / 2) * ∑ p, w p ^ 2 ≤
      w ⬝ᵥ (normGramMat μ ω 0 (equipartitionTime N 0 L) *ᵥ w) := fun w ↦ by
    let G := normGramMat μ ω 0 (equipartitionTime N 0 L); let C := contGramMat μ ω L
    have hdiff : |w ⬝ᵥ (G *ᵥ w) - w ⬝ᵥ (C *ᵥ w)| ≤ (c₀ / 2) * ∑ p, w p ^ 2 := by
      rw [show w ⬝ᵥ (G *ᵥ w) - w ⬝ᵥ (C *ᵥ w) = ∑ p, ∑ q, w p * (G p q - C p q) * w q by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring]
      calc |∑ p, ∑ q, w p * (G p q - C p q) * w q|
          ≤ ∑ p, ∑ q, |w p * (G p q - C p q) * w q| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ p, ∑ q, tol * (|w p| * |w q|) := Finset.sum_le_sum fun p _ ↦
            Finset.sum_le_sum fun q _ ↦ by
              rw [abs_mul, abs_mul, mul_comm |w p| |G p q - C p q|, mul_assoc]
              exact mul_le_mul_of_nonneg_right (hentry p q).le (by positivity)
        _ = tol * (∑ p, |w p|) ^ 2 := by simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
        _ ≤ tol * (dim * ∑ p, w p ^ 2) := mul_le_mul_of_nonneg_left (by
            simpa only [Finset.card_univ, sq_abs] using
              sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun p : Fin M × Fin 2 ↦ |w p|))
            htol_pos.le
        _ = (c₀ / 2) * ∑ p, w p ^ 2 := by dsimp [tol]; field_simp [hdim_pos.ne']
    linarith [(abs_le.mp hdiff).1, hc₀_lb w]
  rw [show equipartitionTime N T_s L = fun j ↦ T_s + equipartitionTime N 0 L j from
    funext (equipartitionTime_eq_add N T_s L)]
  exact normGramMat_lower_bound_of_zero μ ω (equipartitionTime N 0 L) (half_pos hc₀_pos)
    hzero_lb T_s

end ContinuousGramAndUniformBound

/-! ### Explicit `M = 1, N = 2` Positive Witness and Zero-Frequency Singularity Witness -/

section ConcreteWitnesses

/-- Closed-form `M = 1, N = 2` Gram determinant on `equipartitionTime 2 T_s L`. -/
theorem det_gramMatrix_lsqDesignMat_fin_one_two (μ ω : Fin 1 → ℝ) (T_s L : ℝ) :
    (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω (equipartitionTime 2 T_s L))).det =
      Real.exp (2 * μ 0 * (2 * T_s + L)) * Real.sin (ω 0 * L) ^ 2 := by
  let e : Fin 1 × Fin 2 ≃ Fin 2 :=
    ⟨fun p ↦ p.2, fun j ↦ (0, j), fun ⟨k, _⟩ ↦ by fin_cases k; rfl, fun _ ↦ rfl⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    (lsqDesignMat μ ω (equipartitionTime 2 T_s L)).submatrix id e.symm
  have hgram : (ProbabilityTheory.gramMatrix
        (lsqDesignMat μ ω (equipartitionTime 2 T_s L))).reindex e e = Bᵀ * B := by
    ext i j; simp [B, Matrix.reindex_apply, Matrix.submatrix_apply,
      ProbabilityTheory.gramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have ht0 : equipartitionTime 2 T_s L 0 = T_s := equipartitionTime_zero (by omega) T_s L
  have ht1 : equipartitionTime 2 T_s L 1 = T_s + L := equipartitionTime_last (by omega) T_s L
  have hBdet : B.det = Real.exp (μ 0 * (2 * T_s + L)) * Real.sin (ω 0 * L) := by
    rw [Matrix.det_fin_two]
    simp only [B, Matrix.submatrix_apply, id_eq, e, Equiv.coe_fn_symm_mk, lsqDesignMat_apply,
      ht0, ht1, modeBasis_apply_zero, modeBasis_apply_one]
    rw [show Real.exp (μ 0 * T_s) * Real.cos (ω 0 * T_s) *
        (Real.exp (μ 0 * (T_s + L)) * Real.sin (ω 0 * (T_s + L))) -
        Real.exp (μ 0 * T_s) * Real.sin (ω 0 * T_s) *
        (Real.exp (μ 0 * (T_s + L)) * Real.cos (ω 0 * (T_s + L))) =
        (Real.exp (μ 0 * T_s) * Real.exp (μ 0 * (T_s + L))) *
          (Real.sin (ω 0 * (T_s + L)) * Real.cos (ω 0 * T_s) -
            Real.cos (ω 0 * (T_s + L)) * Real.sin (ω 0 * T_s)) by ring,
      ← Real.exp_add, ← Real.sin_sub]
    congr 2 <;> ring
  rw [← Matrix.det_reindex_self e, hgram, Matrix.det_mul, Matrix.det_transpose, ← sq, hBdet,
    mul_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- Positive `M = 1, N = 2` invertibility criterion for `0 < L`, `ω 0 ≠ 0`, `L * |ω 0| < π`. -/
theorem isUnit_det_gramMatrix_lsqDesignMat_fin_one_two (μ ω : Fin 1 → ℝ) (T_s : ℝ) {L : ℝ}
    (hL : 0 < L) (hω : ω 0 ≠ 0) (hpi : L * |ω 0| < Real.pi) :
    IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω (equipartitionTime 2 T_s L))).det := by
  rw [det_gramMatrix_lsqDesignMat_fin_one_two, isUnit_iff_ne_zero]
  have hsin_ne : Real.sin (ω 0 * L) ≠ 0 := fun h0 ↦
    (Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr (mul_ne_zero hω hL.ne'))
      (by rwa [abs_mul, abs_of_pos hL, mul_comm])).ne'
      (by rcases abs_choice (ω 0 * L) with h | h <;> simp [h, h0])
  exact mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hsin_ne)

/-- Concrete numerical `M = 1, N = 2` positive witness at `μ = ![-1]`, `ω = ![1]`, `T_s = 0`,
`L = 1`. -/
theorem lsqDesignMat_fin_one_two_witness :
    let μ : Fin 1 → ℝ := ![-1]; let ω : Fin 1 → ℝ := ![1]
    IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω (equipartitionTime 2 0 1))).det ∧
      0 < (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω (equipartitionTime 2 0 1))).det := by
  intro μ ω
  refine ⟨isUnit_det_gramMatrix_lsqDesignMat_fin_one_two μ ω 0 one_pos
      (by norm_num [ω]) (by norm_num [ω]; linarith [Real.two_le_pi]), ?_⟩
  rw [det_gramMatrix_lsqDesignMat_fin_one_two]
  exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi
    (by norm_num [ω]) (by norm_num [ω]; linarith [Real.two_le_pi])).ne')

/-- Negative singularity witness: if some mode `k₀ : Fin M` has zero frequency `ω k₀ = 0`, then
the Gram determinant is `0` and not invertible. -/
theorem det_gramMatrix_lsqDesignMat_eq_zero_of_freq_zero {M N : ℕ} (μ ω : Fin M → ℝ)
    (ts : Fin N → ℝ) (k₀ : Fin M) (hω : ω k₀ = 0) :
    (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det = 0 ∧
      ¬ IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det := by
  let v : Fin M × Fin 2 → ℝ := Pi.single (k₀, 1) 1
  have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 (k₀, 1); simp [v] at this
  have hmul : lsqDesignMat μ ω ts *ᵥ v = lsqDesignMat μ ω ts *ᵥ 0 := by
    ext j; simp [Matrix.mulVec_single, v, lsqDesignMat_apply, modeBasis_apply_one, hω]
  have hnot : ¬ IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det := by
    rw [ProbabilityTheory.isUnit_det_gramMatrix_iff_injective]; exact fun hinj ↦ hv_ne (hinj hmul)
  exact ⟨by simpa [isUnit_iff_ne_zero] using hnot, hnot⟩

/-- Specialization of the singularity witness to mode `0` (`ω 0 = 0`) when `0 < M`. -/
theorem det_gramMatrix_lsqDesignMat_eq_zero_of_omega_zero {M N : ℕ} (hM : 0 < M)
    (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) (hω : ω ⟨0, hM⟩ = 0) :
    (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det = 0 ∧
      ¬ IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det :=
  det_gramMatrix_lsqDesignMat_eq_zero_of_freq_zero μ ω ts ⟨0, hM⟩ hω

end ConcreteWitnesses

end Papers.arxiv_2508_20339
