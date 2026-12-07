module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Luis Garrido Cavalcante, Tomasz
   Piotrowski, Slawomir Stanczak, "Cellular, Cell-less, and Everything in Between: A Unified
   Framework for Utility Region Analysis in Wireless Networks", arXiv:2507.23707 (v6),
   https://arxiv.org/abs/2507.23707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.InverseZMatrix
public import PaperLib.LinearAlgebra.Matrix.PMatrixScaling
public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2507_23707.SpectralTheory

/-!
# Channel Z-Compatibility, Principal-Minor Obstructions, and Disproof of the Stańczak Conjecture

Formalization of Sections IV.A (self-interference positivity), IV.B (favorable propagation and
channel Z-compatibility, `def.ch_compatible`), IV.C (`2 × 2` principal-minor obstruction,
`remark.zmatrix`), IV.D (counterexample refuting the Stańczak–Wiczanowski–Boche spectral convexity
conjecture, `subsect.conjecture`), and the Section V `3 × 3` simulation obstruction matrix of
Cavalcante, Piotrowski, and Stańczak, `arXiv:2507.23707v6`.

## Main declarations

* `AreOrthogonalChannels`, `IsZCompatibleNoConstraint`, `IsZCompatibleWithConstraint`,
  `IsZCompatibleNoConstraint.diag_pos`: favorable propagation (`scheduling.tex:687`), Definition 6
  (`def.ch_compatible`, `scheduling.tex:692–695`), and necessary positive self-interference on all
  links (`scheduling.tex:673`).
* `not_isInverseZMatrix_of_det_submatrix_two_nonpos`,
  `not_isZCompatibleNoConstraint_of_det_submatrix_two_nonpos`,
  `not_isZCompatibleWithConstraint_of_det_submatrix_two_nonpos`: Remark 6 (`remark.zmatrix`,
  `scheduling.tex:706–709`).
* `simulationMatrix`, `simulationMatrix_entrywise_pos`,
  `simulationMatrix_det_submatrix_zero_two_lt_zero`, `not_isInverseZMatrix_simulationMatrix`:
  Section V three-user cell-less simulation matrix failing `2 × 2` Z-compatibility on users `0`
  and `2` (`scheduling.tex:780–786`).
* `diagPerronFn`, `convexOn_orthant_diagPerronFn_of_isInverseZMatrix`,
  `exists_pos_diag_posDef_of_isInverseZMatrix`: diagonally scaled Perron root
  $l_M(x) = \rho(\mathrm{diag}(x) M)$, Friedland convexity, and positive diagonal Lyapunov
  symmetrization (`scheduling.tex:716`, citing Johnson–Smith Theorem 1.4).
* `strongInterferenceMatrix2x2`, `isInverseZMatrix_strongInterferenceMatrix2x2`,
  `convexOn_orthant_diagPerronFn_strongInterferenceMatrix2x2`,
  `not_posSemidef_strongInterferenceMatrix2x2_add_transpose`: non-necessity of positive
  semidefiniteness of $M + M^\top$ for convexity of $l_M$ (`scheduling.tex:716`).
* `stanczakCounterexampleMatrix`, `counterexamplePt1`, `counterexamplePt2`, `counterexampleComb`,
  `posDef_stanczakCounterexampleMatrix_add_transpose`,
  `max_diagPerronFn_lt_counterexampleComb`,
  `not_quasiconvexOn_orthant_diagPerronFn_stanczakCounterexampleMatrix`,
  `not_convexOn_orthant_diagPerronFn_stanczakCounterexampleMatrix`,
  `stanczak_conjecture_disproof`: complete disproof of the Stańczak–Wiczanowski–Boche conjecture
  (`scheduling.tex:716–724`).
-/

public section

namespace Papers.arxiv_2507_23707

open scoped Matrix

/-! ### 1. Favorable propagation and channel Z-compatibility (`sect.Zcompat`) -/

section ChannelZCompatibility

/-- Two multi-antenna channel vectors `h₁, h₂ ∈ ℂ^L` offer **favorable propagation** when they are
mutually orthogonal (`h₁ᴴ h₂ = 0`, `scheduling.tex:687`). -/
def AreOrthogonalChannels {L : ℕ} (h₁ h₂ : EuclideanSpace ℂ (Fin L)) : Prop :=
  inner ℂ h₁ h₂ = 0

/-- Definitional expansion of `AreOrthogonalChannels`. -/
theorem areOrthogonalChannels_def {L : ℕ} (h₁ h₂ : EuclideanSpace ℂ (Fin L)) :
    AreOrthogonalChannels h₁ h₂ ↔ inner ℂ h₁ h₂ = 0 := by rfl

/-- Simp characterization of `AreOrthogonalChannels`. -/
@[simp, grind =]
theorem areOrthogonalChannels_iff {L : ℕ} {h₁ h₂ : EuclideanSpace ℂ (Fin L)} :
    AreOrthogonalChannels h₁ h₂ ↔ inner ℂ h₁ h₂ = 0 := by rfl

/-- Symmetry of channel orthogonality (`AreOrthogonalChannels`). -/
theorem AreOrthogonalChannels.symm {L : ℕ} {h₁ h₂ : EuclideanSpace ℂ (Fin L)}
    (h : AreOrthogonalChannels h₁ h₂) : AreOrthogonalChannels h₂ h₁ :=
  inner_eq_zero_symm.mp h

/-- **Channel Z-compatibility without power constraints (Definition 6, `def.ch_compatible`,
`scheduling.tex:692–695`)**: the interference matrix `M` is an inverse Z-matrix. -/
def IsZCompatibleNoConstraint {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  M.IsInverseZMatrix

/-- Definitional expansion of `IsZCompatibleNoConstraint`. -/
theorem isZCompatibleNoConstraint_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    IsZCompatibleNoConstraint M ↔ M.IsInverseZMatrix := by rfl

/-- Simp characterization of `IsZCompatibleNoConstraint`. -/
@[simp, grind =]
theorem isZCompatibleNoConstraint_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    IsZCompatibleNoConstraint M ↔ M.IsInverseZMatrix := by rfl

/-- For an entrywise nonnegative interference matrix `M`, channel Z-compatibility without power
constraints is equivalent to `M` being an inverse M-matrix (`fact.zm`, `scheduling.tex:668`). -/
theorem isZCompatibleNoConstraint_iff_isInverseMMatrix {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    IsZCompatibleNoConstraint M ↔ M.IsInverseMMatrix :=
  Matrix.isInverseZMatrix_iff_isInverseMMatrix_of_nonneg (Matrix.isEntrywiseNonneg_iff.mpr hM)

/-- **Necessary positive self-interference condition (`scheduling.tex:673`)**: if an entrywise
nonnegative interference matrix `M` offers Z-compatible channels without power constraints, then
every link `n` exhibits strictly positive self-interference `0 < M n n`. -/
theorem IsZCompatibleNoConstraint.diag_pos {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hZ : IsZCompatibleNoConstraint M) (hM : ∀ i j, 0 ≤ M i j) (n : Fin N) :
    0 < M n n :=
  Matrix.IsInverseZMatrix.diag_pos hZ (Matrix.isEntrywiseNonneg_iff.mpr hM) n

/-- **Channel Z-compatibility under a polyhedral power constraint (Definition 6,
`def.ch_compatible`, `scheduling.tex:692–695`)**: every rank-one perturbed interference matrix
`M + u a_kᵀ` (`k : Fin K`) is an inverse Z-matrix. -/
def IsZCompatibleWithConstraint {N K : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ)
    (a : Fin K → Fin N → ℝ) : Prop :=
  ∀ k : Fin K, (M + Matrix.vecMulVec u (a k)).IsInverseZMatrix

/-- Definitional expansion of `IsZCompatibleWithConstraint`. -/
theorem isZCompatibleWithConstraint_def {N K : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) (a : Fin K → Fin N → ℝ) :
    IsZCompatibleWithConstraint M u a ↔
      ∀ k : Fin K, (M + Matrix.vecMulVec u (a k)).IsInverseZMatrix := by rfl

/-- Simp characterization of `IsZCompatibleWithConstraint`. -/
@[simp, grind =]
theorem isZCompatibleWithConstraint_iff {N K : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {u : Fin N → ℝ} {a : Fin K → Fin N → ℝ} :
    IsZCompatibleWithConstraint M u a ↔
      ∀ k : Fin K, (M + Matrix.vecMulVec u (a k)).IsInverseZMatrix := by rfl

/-- Under `IsZCompatibleWithConstraint M u a`, each nonnegative perturbed matrix `M + u a_kᵀ` has
strictly positive diagonal entries `0 < M n n + u n * a k n`. -/
theorem IsZCompatibleWithConstraint.diag_pos {N K : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {u : Fin N → ℝ} {a : Fin K → Fin N → ℝ} (hZ : IsZCompatibleWithConstraint M u a) (k : Fin K)
    (hMk : ∀ i j, 0 ≤ (M + Matrix.vecMulVec u (a k)) i j) (n : Fin N) :
    0 < M n n + u n * a k n := by
  simpa [Matrix.vecMulVec_apply] using
    (hZ k).diag_pos (Matrix.isEntrywiseNonneg_iff.mpr hMk) n

end ChannelZCompatibility

/-! ### 2. `2 × 2` principal-minor obstruction and Section V simulation matrix (`remark.zmatrix`) -/

section SubmatrixObstructionAndSimulation

/-- **Remark 6 (`remark.zmatrix`, `scheduling.tex:706–709`)**: for an entrywise nonnegative
interference matrix `M : Matrix (Fin N) (Fin N) ℝ` and two distinct users `i ≠ j`, if the `2 × 2`
principal submatrix `M[i, j]` has nonpositive determinant, then `M` is not an inverse Z-matrix. -/
theorem not_isInverseZMatrix_of_det_submatrix_two_nonpos {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {i j : Fin N} (hij : i ≠ j)
    (hdet : (M.submatrix ![i, j] ![i, j]).det ≤ 0) :
    ¬ M.IsInverseZMatrix :=
  fun hZ ↦ (hZ.det_submatrix_two_pos (Matrix.isEntrywiseNonneg_iff.mpr hM) hij).not_ge hdet

/-- Channel Z-compatibility form of Remark 6 (`remark.zmatrix`, `scheduling.tex:706–709`): a
nonpositive `2 × 2` principal minor between users `i ≠ j` refutes `IsZCompatibleNoConstraint M`. -/
theorem not_isZCompatibleNoConstraint_of_det_submatrix_two_nonpos {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j) {i j : Fin N} (hij : i ≠ j)
    (hdet : (M.submatrix ![i, j] ![i, j]).det ≤ 0) :
    ¬ IsZCompatibleNoConstraint M :=
  not_isInverseZMatrix_of_det_submatrix_two_nonpos hM hij hdet

/-- Power-constrained form of Remark 6 (`remark.zmatrix`, `scheduling.tex:702, 706–709, 786`): if
for some constraint index `k`, the nonnegative matrix `M + u a_kᵀ` has a nonpositive `2 × 2`
principal minor on users `i ≠ j`, then `¬ IsZCompatibleWithConstraint M u a`. -/
theorem not_isZCompatibleWithConstraint_of_det_submatrix_two_nonpos {N K : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} {u : Fin N → ℝ} {a : Fin K → Fin N → ℝ} (k : Fin K)
    (hMk : ∀ i j, 0 ≤ (M + Matrix.vecMulVec u (a k)) i j) {i j : Fin N} (hij : i ≠ j)
    (hdet : ((M + Matrix.vecMulVec u (a k)).submatrix ![i, j] ![i, j]).det ≤ 0) :
    ¬ IsZCompatibleWithConstraint M u a :=
  fun hZ ↦ not_isInverseZMatrix_of_det_submatrix_two_nonpos hMk hij hdet (hZ k)

/-- The `3 × 3` empirical cell-less uplink matrix from Section V (`scheduling.tex:780–784`):
$$\begin{bmatrix}
  3.4 \times 10^{-1} & 1.4 \times 10^{-4} & 9.4 \times 10^{-2} \\
  5.8 \times 10^{-2} & 4.4 \times 10^{-1} & 4.3 \times 10^{-2} \\
  3.4 & 7.4 \times 10^{-4} & 5.0 \times 10^{-1}
\end{bmatrix}.$$ -/
noncomputable def simulationMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![34 / 100, 14 / 100000, 94 / 1000],
              ![58 / 1000, 44 / 100, 43 / 1000],
              ![34 / 10, 74 / 100000, 50 / 100]]

/-- Definitional expansion of `simulationMatrix`. -/
theorem simulationMatrix_def :
    simulationMatrix =
      Matrix.of ![![34 / 100, 14 / 100000, 94 / 1000],
                  ![58 / 1000, 44 / 100, 43 / 1000],
                  ![34 / 10, 74 / 100000, 50 / 100]] := by rfl

/-- Every entry of `simulationMatrix` is strictly positive. -/
theorem simulationMatrix_entrywise_pos (i j : Fin 3) : 0 < simulationMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [simulationMatrix]

/-- Exact value `-187 / 1250` of the `{0, 2}` principal minor of `simulationMatrix` obtained by
removing the second row and second column (`scheduling.tex:786`). -/
theorem simulationMatrix_det_submatrix_zero_two :
    (simulationMatrix.submatrix ![0, 2] ![0, 2]).det = -187 / 1250 := by
  rw [Matrix.det_fin_two]
  norm_num [simulationMatrix]

/-- The `2 × 2` principal minor of `simulationMatrix` on users `0` and `2` (first and third users)
is strictly negative (`scheduling.tex:786`). -/
theorem simulationMatrix_det_submatrix_zero_two_lt_zero :
    (simulationMatrix.submatrix ![0, 2] ![0, 2]).det < 0 := by
  rw [simulationMatrix_det_submatrix_zero_two]
  norm_num

/-- By Remark 6 (`remark.zmatrix`), `simulationMatrix` is not an inverse Z-matrix
(`scheduling.tex:786`). -/
theorem not_isInverseZMatrix_simulationMatrix : ¬ simulationMatrix.IsInverseZMatrix :=
  not_isInverseZMatrix_of_det_submatrix_two_nonpos
    (fun i j ↦ (simulationMatrix_entrywise_pos i j).le) (by decide : (0 : Fin 3) ≠ 2)
    simulationMatrix_det_submatrix_zero_two_lt_zero.le

/-- Equivalently, `simulationMatrix` does not satisfy `IsZCompatibleNoConstraint`. -/
theorem not_isZCompatibleNoConstraint_simulationMatrix :
    ¬ IsZCompatibleNoConstraint simulationMatrix :=
  not_isInverseZMatrix_simulationMatrix

end SubmatrixObstructionAndSimulation

/-! ### 3. Disproof of the Stańczak–Wiczanowski–Boche conjecture (`subsect.conjecture`) -/

section StanczakConjectureDisproof

/-- The diagonally scaled Perron-root function $l_M(x) := \rho(\mathrm{diag}(x) M)$ studied in
Section IV.D (`subsect.conjecture`, `scheduling.tex:716`). -/
noncomputable def diagPerronFn {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  Matrix.perronRoot (Matrix.diagonal x * M)

/-- Definitional expansion of `diagPerronFn`. -/
theorem diagPerronFn_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    diagPerronFn M = fun x ↦ Matrix.perronRoot (Matrix.diagonal x * M) := by rfl

/-- Pointwise evaluation of `diagPerronFn`. -/
@[simp, grind =]
theorem diagPerronFn_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    diagPerronFn M x = Matrix.perronRoot (Matrix.diagonal x * M) := by rfl

/-- `diagPerronFn M x` is always nonnegative. -/
theorem diagPerronFn_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    0 ≤ diagPerronFn M x :=
  Matrix.perronRoot_nonneg _

/-- On `orthant N`, `diagPerronFn M` coincides with `spectralGauge (fun y ↦ M *ᵥ y)` for every
entrywise nonnegative matrix `M`. -/
theorem diagPerronFn_eq_spectralGauge {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    diagPerronFn M x = spectralGauge (fun y ↦ M *ᵥ y) x :=
  (spectralGauge_mulVec hM hx).symm

/-- On `orthant N`, `diagPerronFn M x` equals the nonlinear spectral radius of
`y ↦ (Matrix.diagonal x * M) *ᵥ y` for every entrywise nonnegative matrix `M`. -/
theorem diagPerronFn_eq_nlSpectralRadius {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    diagPerronFn M x = nlSpectralRadius (fun y ↦ (Matrix.diagonal x * M) *ᵥ y) := by
  rw [diagPerronFn_apply]
  exact (nlSpectralRadius_mulVec_eq_perronRoot fun i j ↦ by
    rw [Matrix.diagonal_mul]
    exact mul_nonneg (mem_orthant_iff.mp hx i) (hM i j)).symm

/-- Friedland's convexity theorem specialized to `diagPerronFn M` on `orthant N`: if `M` is an
entrywise nonnegative inverse Z-matrix, then `diagPerronFn M` is convex on `orthant N`
(`scheduling.tex:716`). -/
theorem convexOn_orthant_diagPerronFn_of_isInverseZMatrix {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hZ : M.IsInverseZMatrix) :
    ConvexOn ℝ (orthant N) (diagPerronFn M) := by
  simpa [orthant_def, diagPerronFn_def] using
    Matrix.perronRoot_diagonal_mul_convexOn (Matrix.isEntrywiseNonneg_iff.mpr hM) hZ

/-- **Positive diagonal Lyapunov scaling of inverse Z-matrices (`scheduling.tex:716`, citing
Johnson–Smith Theorem 1.4)**: if `M : Matrix (Fin N) (Fin N) ℝ` is an entrywise nonnegative inverse
Z-matrix, then there exists a positive vector `d ∈ posOrthant N` such that the diagonally
symmetrized matrix `Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d` is positive definite. -/
theorem exists_pos_diag_posDef_of_isInverseZMatrix {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hZ : M.IsInverseZMatrix) :
    ∃ d ∈ posOrthant N, (Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d).PosDef := by
  have hM_mm : M.IsInverseMMatrix :=
    (Matrix.isInverseZMatrix_iff_isInverseMMatrix_of_nonneg
      (Matrix.isEntrywiseNonneg_iff.mpr hM)).mp hZ
  let A : Matrix (Fin N) (Fin N) ℝ := M⁻¹
  obtain ⟨d, hd_pos, hP⟩ := hM_mm.inv_isNonsingularMMatrix.exists_pos_diag_posDef_add_transpose
  refine ⟨d, mem_posOrthant_iff.mpr hd_pos, ?_⟩
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal d * A + Aᵀ * Matrix.diagonal d
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hZ.isUnit
  have hAM : A * M = 1 := Matrix.nonsing_inv_mul M hdetM
  have hMTAT : Mᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hAM, Matrix.transpose_one]
  have hconj : Mᵀ * P * M = Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d := by
    calc Mᵀ * P * M
        = Mᵀ * Matrix.diagonal d * (A * M) + (Mᵀ * Aᵀ) * Matrix.diagonal d * M := by
            simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Mᵀ * Matrix.diagonal d + Matrix.diagonal d * M := by
            rw [hAM, Matrix.mul_one, hMTAT, Matrix.one_mul]
      _ = Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d := add_comm _ _
  rw [← hconj]
  have hsymm : (Mᵀ * P * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hconj,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose, add_comm]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  have hMx_ne : M *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc x = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (A * M) *ᵥ x := by rw [hAM]
      _ = A *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec x A M).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ ((Mᵀ * P * M) *ᵥ x) = star (M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, star_trivial, star_trivial]
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hMx_ne

/-- Strongly asymmetric `2 × 2` positive inverse Z-matrix demonstrating that positive
semidefiniteness of `M + Mᵀ` is not necessary for `M.IsInverseZMatrix` or convexity of
`diagPerronFn M` (`scheduling.tex:716`). -/
noncomputable def strongInterferenceMatrix2x2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 10], ![1 / 10, 1]]

/-- Definitional expansion of `strongInterferenceMatrix2x2`. -/
theorem strongInterferenceMatrix2x2_def :
    strongInterferenceMatrix2x2 = Matrix.of ![![2, 10], ![1 / 10, 1]] := by rfl

/-- Every entry of `strongInterferenceMatrix2x2` is strictly positive. -/
theorem strongInterferenceMatrix2x2_entrywise_pos (i j : Fin 2) :
    0 < strongInterferenceMatrix2x2 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [strongInterferenceMatrix2x2]

/-- `strongInterferenceMatrix2x2` is an inverse Z-matrix (`det = 2 * 1 - 10 * (1/10) = 1 > 0`). -/
theorem isInverseZMatrix_strongInterferenceMatrix2x2 :
    strongInterferenceMatrix2x2.IsInverseZMatrix := by
  rw [Matrix.isInverseZMatrix_finTwo_iff_det_pos
    (Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ (strongInterferenceMatrix2x2_entrywise_pos i j).le),
    Matrix.det_fin_two]
  norm_num [strongInterferenceMatrix2x2]

/-- `diagPerronFn strongInterferenceMatrix2x2` is convex on `orthant 2`. -/
theorem convexOn_orthant_diagPerronFn_strongInterferenceMatrix2x2 :
    ConvexOn ℝ (orthant 2) (diagPerronFn strongInterferenceMatrix2x2) :=
  convexOn_orthant_diagPerronFn_of_isInverseZMatrix
    (fun i j ↦ (strongInterferenceMatrix2x2_entrywise_pos i j).le)
    isInverseZMatrix_strongInterferenceMatrix2x2

/-- `strongInterferenceMatrix2x2 + strongInterferenceMatrix2x2ᵀ` is not positive semidefinite
(evaluated at `v = ![1, -1]`, the quadratic form equals `-71 / 5 < 0`), refuting necessity in the
Stańczak–Wiczanowski–Boche conjecture (`scheduling.tex:716`). -/
theorem not_posSemidef_strongInterferenceMatrix2x2_add_transpose :
    ¬ (strongInterferenceMatrix2x2 + strongInterferenceMatrix2x2ᵀ).PosSemidef := by
  intro hpsd
  let v : Fin 2 → ℝ := ![1, -1]
  have hnn : 0 ≤ star v ⬝ᵥ ((strongInterferenceMatrix2x2 + strongInterferenceMatrix2x2ᵀ) *ᵥ v) :=
    hpsd.dotProduct_mulVec_nonneg v
  have hval :
      star v ⬝ᵥ ((strongInterferenceMatrix2x2 + strongInterferenceMatrix2x2ᵀ) *ᵥ v) = -71 / 5 := by
    simp only [v, strongInterferenceMatrix2x2, star_trivial, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    norm_num
  linarith

/-- Consequently, `strongInterferenceMatrix2x2 + strongInterferenceMatrix2x2ᵀ` is not positive
definite (`scheduling.tex:716`). -/
theorem not_posDef_strongInterferenceMatrix2x2_add_transpose :
    ¬ (strongInterferenceMatrix2x2 + strongInterferenceMatrix2x2ᵀ).PosDef :=
  fun hpd ↦ not_posSemidef_strongInterferenceMatrix2x2_add_transpose hpd.posSemidef

/-- The `3 × 3` counterexample matrix from Section IV.D (`scheduling.tex:717–722`):
$$M = \begin{bmatrix} 11 & 10 & 1 \\ 1 & 11 & 10 \\ 10 & 10 & 10 \end{bmatrix}.$$ -/
def stanczakCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![11, 10, 1], ![1, 11, 10], ![10, 10, 10]]

/-- Definitional expansion of `stanczakCounterexampleMatrix`. -/
theorem stanczakCounterexampleMatrix_def :
    stanczakCounterexampleMatrix = Matrix.of ![![11, 10, 1], ![1, 11, 10], ![10, 10, 10]] := by rfl

/-- First evaluation point $x_1 = [0.5, 0.1, 1]^\top$ in Section IV.D (`scheduling.tex:716`). -/
noncomputable def counterexamplePt1 : Fin 3 → ℝ :=
  ![1 / 2, 1 / 10, 1]

/-- Definitional expansion of `counterexamplePt1`. -/
theorem counterexamplePt1_def : counterexamplePt1 = ![1 / 2, 1 / 10, 1] := by rfl

/-- Second evaluation point $x_2 = [0.5, 0.5, 0.5]^\top$ in Section IV.D (`scheduling.tex:716`). -/
noncomputable def counterexamplePt2 : Fin 3 → ℝ :=
  ![1 / 2, 1 / 2, 1 / 2]

/-- Definitional expansion of `counterexamplePt2`. -/
theorem counterexamplePt2_def : counterexamplePt2 = ![1 / 2, 1 / 2, 1 / 2] := by rfl

/-- Convex combination $\alpha x_1 + (1 - \alpha) x_2$ with $\alpha = 0.9$ (`scheduling.tex:716`,
equal to $[1/2, 7/50, 19/20]^\top$). -/
noncomputable def counterexampleComb : Fin 3 → ℝ :=
  (9 / 10 : ℝ) • counterexamplePt1 + (1 / 10 : ℝ) • counterexamplePt2

/-- Definitional expansion of `counterexampleComb`. -/
theorem counterexampleComb_def :
    counterexampleComb = (9 / 10 : ℝ) • counterexamplePt1 + (1 / 10 : ℝ) • counterexamplePt2 := by
  rfl

/-- Explicit coordinate values `![1 / 2, 7 / 50, 19 / 20]` of `counterexampleComb`. -/
theorem counterexampleComb_eq : counterexampleComb = ![1 / 2, 7 / 50, 19 / 20] := by
  ext i
  fin_cases i <;> norm_num [counterexampleComb, counterexamplePt1, counterexamplePt2]

/-- `counterexamplePt1` lies in the strictly positive orthant `posOrthant 3`. -/
theorem counterexamplePt1_mem_posOrthant : counterexamplePt1 ∈ posOrthant 3 := by
  rw [mem_posOrthant_iff]
  intro i
  fin_cases i <;> norm_num [counterexamplePt1]

/-- `counterexamplePt2` lies in the strictly positive orthant `posOrthant 3`. -/
theorem counterexamplePt2_mem_posOrthant : counterexamplePt2 ∈ posOrthant 3 := by
  rw [mem_posOrthant_iff]
  intro i
  fin_cases i <;> norm_num [counterexamplePt2]

/-- `counterexampleComb` lies in the strictly positive orthant `posOrthant 3`. -/
theorem counterexampleComb_mem_posOrthant : counterexampleComb ∈ posOrthant 3 := by
  rw [counterexampleComb_eq, mem_posOrthant_iff]
  intro i
  fin_cases i <;> norm_num

/-- Every entry of `stanczakCounterexampleMatrix` is strictly positive. -/
theorem stanczakCounterexampleMatrix_entrywise_pos (i j : Fin 3) :
    0 < stanczakCounterexampleMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [stanczakCounterexampleMatrix]

/-- `stanczakCounterexampleMatrix` is primitive (since all entries are strictly positive at power
`k = 1`). -/
theorem isPrimitive_stanczakCounterexampleMatrix : stanczakCounterexampleMatrix.IsPrimitive :=
  ⟨fun i j ↦ (stanczakCounterexampleMatrix_entrywise_pos i j).le,
    ⟨1, zero_lt_one, fun i j ↦ by simpa using stanczakCounterexampleMatrix_entrywise_pos i j⟩⟩

/-- `stanczakCounterexampleMatrix` is irreducible. -/
theorem isIrreducible_stanczakCounterexampleMatrix : stanczakCounterexampleMatrix.IsIrreducible :=
  isPrimitive_stanczakCounterexampleMatrix.isIrreducible

/-- **Symmetrized positive definiteness (`scheduling.tex:724`)**: the symmetrized counterexample
matrix `stanczakCounterexampleMatrix + stanczakCounterexampleMatrixᵀ` is positive definite, via the
exact three-square decomposition
$$v^\top (M + M^\top) v
  = 22 \left(v_0 + \tfrac{1}{2} v_1 + \tfrac{1}{2} v_2\right)^2
    + \tfrac{29}{2} (v_1 + v_2)^2 + 2 v_1^2.$$ -/
theorem posDef_stanczakCounterexampleMatrix_add_transpose :
    (stanczakCounterexampleMatrix + stanczakCounterexampleMatrixᵀ).PosDef := by
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    stanczakCounterexampleMatrix + stanczakCounterexampleMatrixᵀ
  have hsymm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [S, Matrix.transpose_add, add_comm]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v hv ↦ ?_⟩
  have hsos :
      star v ⬝ᵥ (S *ᵥ v) =
        22 * (v 0 + v 1 / 2 + v 2 / 2) ^ 2 + (29 / 2) * (v 1 + v 2) ^ 2 + 2 * v 1 ^ 2 := by
    simp only [S, stanczakCounterexampleMatrix, star_trivial, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    simp
    ring
  rw [hsos]
  by_contra hle
  push Not at hle
  have hsq1 : 0 ≤ (v 0 + v 1 / 2 + v 2 / 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (v 1 + v 2) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ v 1 ^ 2 := sq_nonneg _
  have hv1_sq : v 1 ^ 2 = 0 := by linarith
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp hv1_sq
  have hv12_sq : (v 1 + v 2) ^ 2 = 0 := by linarith
  have hv12 : v 1 + v 2 = 0 := sq_eq_zero_iff.mp hv12_sq
  have hv2 : v 2 = 0 := by linarith
  have hv0_sq : (v 0 + v 1 / 2 + v 2 / 2) ^ 2 = 0 := by linarith
  have hv012 : v 0 + v 1 / 2 + v 2 / 2 = 0 := sq_eq_zero_iff.mp hv0_sq
  have hv0 : v 0 = 0 := by linarith
  apply hv
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2]

/-- Upper bound `diagPerronFn stanczakCounterexampleMatrix counterexamplePt1 < 1233 / 100` certified
via `Matrix.perronRoot_lt_of_exists_pos_mulVec_lt` with test vector `![1400, 905, 10000]`. -/
theorem diagPerronFn_counterexamplePt1_lt :
    diagPerronFn stanczakCounterexampleMatrix counterexamplePt1 < 1233 / 100 := by
  rw [diagPerronFn_apply]
  have hnn : (Matrix.diagonal counterexamplePt1 * stanczakCounterexampleMatrix).IsEntrywiseNonneg :=
    fun i j ↦ by
      rw [Matrix.diagonal_mul]
      exact mul_nonneg
        (mem_orthant_iff.mp (posOrthant_subset_orthant 3 counterexamplePt1_mem_posOrthant) i)
        (stanczakCounterexampleMatrix_entrywise_pos i j).le
  let w₁ : Fin 3 → ℝ := ![1400, 905, 10000]
  have hw₁ : ∀ i : Fin 3, 0 < w₁ i := fun i ↦ by
    fin_cases i <;> norm_num [w₁]
  refine Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hnn (by norm_num) hw₁ fun i ↦ ?_
  fin_cases i <;>
    simp [w₁, counterexamplePt1, stanczakCounterexampleMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.diagonal_mul] <;>
    norm_num

/-- Upper bound `diagPerronFn stanczakCounterexampleMatrix counterexamplePt2 < 1233 / 100` certified
via `Matrix.perronRoot_lt_of_exists_pos_mulVec_lt` with test vector `![100, 120, 152]`. -/
theorem diagPerronFn_counterexamplePt2_lt :
    diagPerronFn stanczakCounterexampleMatrix counterexamplePt2 < 1233 / 100 := by
  rw [diagPerronFn_apply]
  have hnn : (Matrix.diagonal counterexamplePt2 * stanczakCounterexampleMatrix).IsEntrywiseNonneg :=
    fun i j ↦ by
      rw [Matrix.diagonal_mul]
      exact mul_nonneg
        (mem_orthant_iff.mp (posOrthant_subset_orthant 3 counterexamplePt2_mem_posOrthant) i)
        (stanczakCounterexampleMatrix_entrywise_pos i j).le
  let w₂ : Fin 3 → ℝ := ![100, 120, 152]
  have hw₂ : ∀ i : Fin 3, 0 < w₂ i := fun i ↦ by
    fin_cases i <;> norm_num [w₂]
  refine Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hnn (by norm_num) hw₂ fun i ↦ ?_
  fin_cases i <;>
    simp [w₂, counterexamplePt2, stanczakCounterexampleMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.diagonal_mul] <;>
    norm_num

/-- Collatz–Wielandt lower bound `1235 / 100 ≤ diagPerronFn stanczakCounterexampleMatrix
counterexampleComb` certified via `IsGeneralInterference.le_nlSpectralRadius_of_smul_le` with test
vector `![1689, 1316, 10000]`. -/
theorem le_diagPerronFn_counterexampleComb :
    1235 / 100 ≤ diagPerronFn stanczakCounterexampleMatrix counterexampleComb := by
  have hcomb_ort : counterexampleComb ∈ orthant 3 :=
    posOrthant_subset_orthant 3 counterexampleComb_mem_posOrthant
  rw [diagPerronFn_eq_nlSpectralRadius
    (fun i j ↦ (stanczakCounterexampleMatrix_entrywise_pos i j).le) hcomb_ort]
  have hG : IsGeneralInterference
      (fun y ↦ (Matrix.diagonal counterexampleComb * stanczakCounterexampleMatrix) *ᵥ y) :=
    isGeneralInterference_mulVec fun i j ↦ by
      rw [Matrix.diagonal_mul]
      exact mul_nonneg (mem_orthant_iff.mp hcomb_ort i)
        (stanczakCounterexampleMatrix_entrywise_pos i j).le
  let w : Fin 3 → ℝ := ![1689, 1316, 10000]
  have hw_ort : w ∈ orthant 3 := by
    rw [mem_orthant_iff]
    intro i
    fin_cases i <;> norm_num [w]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h00 : w 0 = 0 := congrFun h0 0
    norm_num [w] at h00
  refine hG.le_nlSpectralRadius_of_smul_le hw_ort hw_ne ?_
  intro i
  fin_cases i <;>
    simp [w, counterexampleComb_eq, stanczakCounterexampleMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.diagonal_mul] <;>
    norm_num

/-- Strict separation `1233 / 100 < diagPerronFn stanczakCounterexampleMatrix counterexampleComb`.
-/
theorem lt_diagPerronFn_counterexampleComb :
    1233 / 100 < diagPerronFn stanczakCounterexampleMatrix counterexampleComb :=
  lt_of_lt_of_le (by norm_num) le_diagPerronFn_counterexampleComb

/-- **Strict quasiconvexity violation (`scheduling.tex:724`)**:
$$l_M(\alpha x_1 + (1 - \alpha) x_2) > \max\{l_M(x_1), l_M(x_2)\}$$
for $\alpha = 0.9$, $x_1 = [0.5, 0.1, 1]^\top$, and $x_2 = [0.5, 0.5, 0.5]^\top$. -/
theorem max_diagPerronFn_lt_counterexampleComb :
    max (diagPerronFn stanczakCounterexampleMatrix counterexamplePt1)
        (diagPerronFn stanczakCounterexampleMatrix counterexamplePt2) <
      diagPerronFn stanczakCounterexampleMatrix counterexampleComb :=
  (max_lt diagPerronFn_counterexamplePt1_lt diagPerronFn_counterexamplePt2_lt).trans
    lt_diagPerronFn_counterexampleComb

/-- `diagPerronFn stanczakCounterexampleMatrix` is **not** quasiconvex on the positive orthant
`posOrthant 3` (`scheduling.tex:724`). -/
theorem not_quasiconvexOn_posOrthant_diagPerronFn_stanczakCounterexampleMatrix :
    ¬ QuasiconvexOn ℝ (posOrthant 3) (diagPerronFn stanczakCounterexampleMatrix) := by
  rw [quasiconvexOn_iff_le_max]
  rintro ⟨_, hqc⟩
  have hle := hqc counterexamplePt1_mem_posOrthant counterexamplePt2_mem_posOrthant
    (a := (9 / 10 : ℝ)) (b := (1 / 10 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  exact max_diagPerronFn_lt_counterexampleComb.not_ge hle

/-- `diagPerronFn stanczakCounterexampleMatrix` is **not** quasiconvex on the nonnegative orthant
`orthant 3` (`scheduling.tex:724`). -/
theorem not_quasiconvexOn_orthant_diagPerronFn_stanczakCounterexampleMatrix :
    ¬ QuasiconvexOn ℝ (orthant 3) (diagPerronFn stanczakCounterexampleMatrix) :=
  fun hqc ↦ not_quasiconvexOn_posOrthant_diagPerronFn_stanczakCounterexampleMatrix
    (Convex.quasiconvexOn_restrict hqc (posOrthant_subset_orthant 3) (convex_posOrthant 3))

/-- `diagPerronFn stanczakCounterexampleMatrix` is **not** convex on `posOrthant 3`
(`scheduling.tex:724`). -/
theorem not_convexOn_posOrthant_diagPerronFn_stanczakCounterexampleMatrix :
    ¬ ConvexOn ℝ (posOrthant 3) (diagPerronFn stanczakCounterexampleMatrix) :=
  fun hconv ↦ not_quasiconvexOn_posOrthant_diagPerronFn_stanczakCounterexampleMatrix
    hconv.quasiconvexOn

/-- `diagPerronFn stanczakCounterexampleMatrix` is **not** convex on `orthant 3`
(`scheduling.tex:724`). -/
theorem not_convexOn_orthant_diagPerronFn_stanczakCounterexampleMatrix :
    ¬ ConvexOn ℝ (orthant 3) (diagPerronFn stanczakCounterexampleMatrix) :=
  fun hconv ↦ not_quasiconvexOn_orthant_diagPerronFn_stanczakCounterexampleMatrix
    hconv.quasiconvexOn

/-- Consequently, `stanczakCounterexampleMatrix` is not an inverse Z-matrix despite having strictly
positive entries and positive definite symmetric part `M + Mᵀ`. -/
theorem not_isInverseZMatrix_stanczakCounterexampleMatrix :
    ¬ stanczakCounterexampleMatrix.IsInverseZMatrix :=
  fun hZ ↦ not_convexOn_orthant_diagPerronFn_stanczakCounterexampleMatrix
    (convexOn_orthant_diagPerronFn_of_isInverseZMatrix
      (fun i j ↦ (stanczakCounterexampleMatrix_entrywise_pos i j).le) hZ)

/-- **Complete disproof of the Stańczak–Wiczanowski–Boche conjecture (`subsect.conjecture`,
`scheduling.tex:713–725`)**: positive (semi)definiteness of the symmetrized interference matrix
`M + Mᵀ` is neither necessary nor sufficient for convexity (or even quasiconvexity) of
`x ↦ Matrix.perronRoot (Matrix.diagonal x * M)` on `orthant N`:
1. *Non-necessity*: there exists a strictly positive `2 × 2` inverse Z-matrix `M` whose
   `diagPerronFn M` is convex on `orthant 2`, while `M + Mᵀ` is not positive semidefinite.
2. *Non-sufficiency*: there exists a strictly positive irreducible `3 × 3` matrix `M` with
   `(M + Mᵀ).PosDef` whose `diagPerronFn M` is neither quasiconvex nor convex on `orthant 3` (nor
   on `posOrthant 3`). -/
theorem stanczak_conjecture_disproof :
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 < M i j) ∧ M.IsInverseZMatrix ∧
        ConvexOn ℝ (orthant 2) (diagPerronFn M) ∧ ¬ (M + Mᵀ).PosSemidef) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, 0 < M i j) ∧ M.IsIrreducible ∧ (M + Mᵀ).PosDef ∧
        ¬ QuasiconvexOn ℝ (orthant 3) (diagPerronFn M) ∧
        ¬ ConvexOn ℝ (orthant 3) (diagPerronFn M) ∧
        ¬ QuasiconvexOn ℝ (posOrthant 3) (diagPerronFn M) ∧
        ¬ ConvexOn ℝ (posOrthant 3) (diagPerronFn M)) :=
  ⟨⟨strongInterferenceMatrix2x2, strongInterferenceMatrix2x2_entrywise_pos,
      isInverseZMatrix_strongInterferenceMatrix2x2,
      convexOn_orthant_diagPerronFn_strongInterferenceMatrix2x2,
      not_posSemidef_strongInterferenceMatrix2x2_add_transpose⟩,
   ⟨stanczakCounterexampleMatrix, stanczakCounterexampleMatrix_entrywise_pos,
      isIrreducible_stanczakCounterexampleMatrix,
      posDef_stanczakCounterexampleMatrix_add_transpose,
      not_quasiconvexOn_orthant_diagPerronFn_stanczakCounterexampleMatrix,
      not_convexOn_orthant_diagPerronFn_stanczakCounterexampleMatrix,
      not_quasiconvexOn_posOrthant_diagPerronFn_stanczakCounterexampleMatrix,
      not_convexOn_posOrthant_diagPerronFn_stanczakCounterexampleMatrix⟩⟩

end StanczakConjectureDisproof

attribute [nolint defsWithUnderscore]
  AreOrthogonalChannels IsZCompatibleNoConstraint IsZCompatibleWithConstraint simulationMatrix
  diagPerronFn strongInterferenceMatrix2x2 stanczakCounterexampleMatrix counterexamplePt1
  counterexamplePt2 counterexampleComb

end Papers.arxiv_2507_23707
