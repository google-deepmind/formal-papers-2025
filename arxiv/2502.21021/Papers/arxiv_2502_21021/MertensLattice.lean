module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungki Kim, Phong Q. Nguyen, "On
   counterexamples to the Mertens conjecture", arXiv:2502.21021v1,
   https://arxiv.org/abs/2502.21021, DOI: https://doi.org/10.1007/s40993-024-00603-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.ZetaZeros

/-!
# Unbalanced Mertens Lattices, Diophantine Phase Bounds, and Parameter Scaling Laws

Formalization under standard Lean axioms of Sections 3.2 and 3.3 of Seungki Kim and Phong Q.
Nguyen, *On counterexamples to the Mertens conjecture* (`arXiv:2502.21021v1`), inside
`namespace Papers.arxiv_2502_21021`:

1. **Kim–Nguyen $(N + 1) \times (N + 1)$ unbalanced Mertens lattice**: the integer row-basis
   matrix `mertensLatticeMatrix` parameterized by $(\alpha^*, \gamma, \nu, \nu_y, \nu_t)$ with
   two-sided dyadic exponents $\nu, \nu_y \in \mathbb{Z}$ and last-column scaling
   $2^{\nu_t} \in \mathbb{Z}$ ($\nu_t \in \mathbb{N}$), its Euclidean $L^2$ row basis
   `mertensLatticeBasis` and additive subgroup `mertensLattice`, exact bridge to
   `Matrix.colLattice`, positive- and negative-peak targets `mertensPosTarget` and
   `mertensNegTarget`, specializations to zeta-zero tuples (`Pintz` and `Saouter–te Riele`), exact
   determinant formula, linear independence, and row-coordinate membership characterization.
2. **Centered-modulo difference vector, fiberwise optimality, and floor-rounding bridge**:
   `mertensCandidateDiffVec` realizing the centered modulo-$M_i$ residuals at fixed last coordinate
   $x 2^{\nu_t}$, attainment in `mertensLattice - t`, fiberwise Euclidean $L^2$ optimality and
   open-ball equivalence, strict phase-sum and $|x| 2^{\nu_t} < K$ bounds, candidate ordinate
   `mertensCandidateOrdinate` ($y = x 2^{\nu_y - \nu}$), the concrete
   $100 \cdot \lfloor 1.99 \rfloor$ vs $\lfloor 100 \cdot 1.99 \rfloor$ discrepancy witness, and
   explicit floor-discretization error bounds controlling $\sqrt{\alpha^*_i} |\gamma_i y -
   \psi_i|_{2\pi}$ via $|x| / 2^\nu < (K / 2^{\nu_t}) / 2^\nu$.
3. **Unbalanced first-vector coset multiplicity and Lipschitz stability**: closed-ball stability
   under shifts along the short top-row vector $\mathbf{b}_0$, and global Lipschitz continuity of
   `ArithmeticFunction.mertensGaussianSum`, `pintzSum`, and `saouterTeRieleSum`.
4. **Gaussian heuristic radius, continuous determinant, parameter scaling laws, and non-vacuity**:
   `gaussianHeuristicRadius`, `mertensRealDet`, `gaussianHeuristicPrefactor`, per-coordinate
   $K / \sqrt{d}$ normalization, floored vs unfloored determinant bound, $(N + 1)$-st root
   factorization, dyadic exponent laws, Gaussian-heuristic specialization of the $\nu_t$
   floor-rounding bound, and intended-domain witnesses at $(N, \nu, \nu_y, \nu_t) =
   (120, 130, 100, 15)$ and on critical-line zeta zeros.

## Main declarations (`namespace Papers.arxiv_2502_21021`)

- **Unbalanced Mertens lattice & targets**: `mertensLatticeMatrix`, `det_mertensLatticeMatrix`,
  `abs_det_mertensLatticeMatrix`, `det_mertensLatticeMatrix_ne_zero`,
  `abs_det_mertensLatticeMatrix_pos`, `mertensLatticeMatrixZeta`, `mertensLatticeMatrixPintz`,
  `mertensLatticeMatrixStR`, `mertensLatticeBasis`, `mertensLatticeBasis_eq_colVec_transpose`,
  `linearIndependent_mertensLatticeBasis`, `mertensLattice`, `mem_mertensLattice_iff_sum`,
  `mertensLatticeBasis_mem`, `mem_colLattice_transpose_iff_mem_mertensLattice`,
  `mertensLattice_eq_comap_colLattice`, `mem_mertensLattice_iff`, `mertensLatticeZeta`,
  `mertensLatticePintz`, `mertensLatticeStR`, `mertensPosTarget`, `mertensNegTarget`,
  `mertensNegTarget_eq_mertensPosTarget`, `mertensPosTargetZeta`, `mertensPosTargetPintz`,
  `mertensPosTargetStR`, `mertensNegTargetZeta`, `mertensNegTargetPintz`, `mertensNegTargetStR`.
- **Candidate difference vector & floor-discretization bounds**:
  `mertensCandidateDiffVec`, `norm_mertensCandidateDiffVec_sq`,
  `exists_mem_mertensLattice_sub_eq_mertensCandidateDiffVec`,
  `norm_mertensCandidateDiffVec_le_norm_sub`, `exists_mem_mertensLattice_norm_sub_lt_iff`,
  `sum_centeredModZ_sq_lt_and_abs_mul_lt_of_norm_lt`, `mertensCandidateOrdinate`,
  `mertensCandidateOrdinate_add`, `mertensCandidate_floor_mul_example`,
  `sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le`,
  `sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le_of_norm_lt`,
  `sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le_gaussianHeuristicRadius`.
- **Unbalanced coset multiplicity & Lipschitz continuity**:
  `mertensLattice_norm_sub_add_smul_le`, `mertensLattice_add_smul_first_mem_and_norm_le`,
  `abs_mertensGaussianSum_sub_le`, `abs_pintzSum_sub_le`, `abs_saouterTeRieleSum_sub_le`,
  `abs_pintzSum_mertensCandidateOrdinate_add_sub_le`.
- **Gaussian heuristic radius, scaling laws & non-vacuity witnesses**:
  `gaussianHeuristicRadius`, `gaussianHeuristicRadius_div_sqrt`,
  `gaussianHeuristicRadius_mono_det`, `mertensRealDet`, `mertensRealDet_nonneg`,
  `mertensRealDet_pos`, `cast_abs_det_mertensLatticeMatrix_le_mertensRealDet`,
  `gaussianHeuristicRadius_abs_det_le_mertensRealDet`, `mertensRealDet_rpow_inv_succ`,
  `gaussianHeuristicPrefactor`, `gaussianHeuristicRadius_mertensRealDet_div_sqrt`,
  `mertensRealDet_phase_exponent_eq`, `gaussianHeuristicRadius_phase_scale_eq`,
  `mertensRealDet_ordinate_exponent_eq`, `gaussianHeuristicRadius_ordinate_scale_eq`,
  `mertensRealDet_floor_error_exponent_eq`, `gaussianHeuristicRadius_floor_error_scale_eq`,
  `mertensLatticeAlphaWitness`, `mertensLattice_intended_domain_witness_120`,
  `exists_linearIndependent_mertensLatticeBasis_zeta_of_mertensConjecture`.

## Source correspondence

Corresponds to Sections 3.2 and 3.3 (`main.tex`, lines 563–664):
- `eq:ourmat` and targets $\mathbf{t}, \mathbf{t}'$ (lines 565–593):
  `mertensLatticeMatrix`, `det_mertensLatticeMatrix`, `mertensLatticeBasis`,
  `linearIndependent_mertensLatticeBasis`, `mertensLattice`, `mem_mertensLattice_iff`,
  `mertensPosTarget`, `mertensNegTarget`, `mertensNegTarget_eq_mertensPosTarget`.
- `eq:u-t`, `eq:norm1`, and `eq:norm2` (lines 593–615 & 661):
  `mertensCandidateDiffVec`, `exists_mem_mertensLattice_norm_sub_lt_iff`,
  `sum_centeredModZ_sq_lt_and_abs_mul_lt_of_norm_lt`, `mertensCandidateOrdinate`,
  `mertensCandidate_floor_mul_example`,
  `sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le`,
  `sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le_of_norm_lt`,
  `sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le_gaussianHeuristicRadius`.
- Unbalanced $\mathbf{b}_1$-coset multiplicity and Lipschitz stability (lines 616–634):
  `mertensLattice_norm_sub_add_smul_le`, `mertensLattice_add_smul_first_mem_and_norm_le`,
  `abs_mertensGaussianSum_sub_le`, `abs_pintzSum_sub_le`, `abs_saouterTeRieleSum_sub_le`.
- Gaussian heuristic radius $K$, `eq:pred_a`, `eq:pred_y`, and $\nu_t$ scaling (lines 603 &
  637–662): `gaussianHeuristicRadius`, `mertensRealDet`, `mertensRealDet_rpow_inv_succ`,
  `gaussianHeuristicRadius_phase_scale_eq`, `gaussianHeuristicRadius_ordinate_scale_eq`,
  `gaussianHeuristicRadius_floor_error_scale_eq`, `mertensLattice_intended_domain_witness_120`,
  `exists_linearIndependent_mertensLatticeBasis_zeta_of_mertensConjecture`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_21021

open Finset ArithmeticFunction ZLattice

/-! ### 1. Kim–Nguyen $(N + 1) \times (N + 1)$ Unbalanced Mertens Lattice and Target Vectors -/

/-- The $(N + 1) \times (N + 1)$ integer row-basis matrix of the unbalanced Mertens lattice with
damped weights $\alpha^* : \mathrm{Fin}\,N \to \mathbb{R}$, ordinates
$\gamma : \mathrm{Fin}\,N \to \mathbb{R}$, dyadic precision exponents $\nu, \nu_y \in \mathbb{Z}$,
and last-column scaling exponent $\nu_t \in \mathbb{N}$: row $0$ has entries
$\lfloor \sqrt{\alpha^*_j} \gamma_j 2^{\nu_y} \rfloor$ for $j < N$ and $2^{\nu_t}$ at column $N$,
while row $i + 1$ ($i < N$) has $\lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor$ at column $i$ and
$0$ elsewhere. -/
@[expose]
noncomputable def mertensLatticeMatrix {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  Matrix.of <| Fin.cases
    (Fin.lastCases ((2 : ℤ) ^ νT) fun j ↦ ⌊Real.sqrt (αStar j) * γ j * (2 : ℝ) ^ νY⌋)
    (fun i ↦ Fin.lastCases 0 fun j ↦
      if i = j then ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ else 0)

/-- Definitional equality unfolding `mertensLatticeMatrix`. -/
theorem mertensLatticeMatrix_def {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) :
    mertensLatticeMatrix αStar γ ν νY νT =
      Matrix.of (Fin.cases
        (Fin.lastCases ((2 : ℤ) ^ νT) fun j ↦ ⌊Real.sqrt (αStar j) * γ j * (2 : ℝ) ^ νY⌋)
        (fun i ↦ Fin.lastCases 0 fun j ↦
          if i = j then ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ else 0)) := rfl

@[simp, grind =]
theorem mertensLatticeMatrix_zero_castSucc {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (j : Fin N) :
    mertensLatticeMatrix αStar γ ν νY νT 0 (Fin.castSucc j) =
      ⌊Real.sqrt (αStar j) * γ j * (2 : ℝ) ^ νY⌋ := by simp [mertensLatticeMatrix]

@[simp, grind =]
theorem mertensLatticeMatrix_zero_last {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) :
    mertensLatticeMatrix αStar γ ν νY νT 0 (Fin.last N) = (2 : ℤ) ^ νT := by
  simp [mertensLatticeMatrix]

/-- Entry formula for row `i.succ` and column `Fin.castSucc j` of `mertensLatticeMatrix`. -/
theorem mertensLatticeMatrix_succ_castSucc {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (i j : Fin N) :
    mertensLatticeMatrix αStar γ ν νY νT i.succ (Fin.castSucc j) =
      if i = j then ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ else 0 := by
  simp [mertensLatticeMatrix]

@[simp, grind =]
theorem mertensLatticeMatrix_succ_castSucc_self {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (i : Fin N) :
    mertensLatticeMatrix αStar γ ν νY νT i.succ (Fin.castSucc i) =
      ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ := by simp [mertensLatticeMatrix]

/-- Off-diagonal entries in row `i.succ` and column `Fin.castSucc j` (`i ≠ j`) vanish. -/
theorem mertensLatticeMatrix_succ_castSucc_of_ne {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    {i j : Fin N} (hij : i ≠ j) :
    mertensLatticeMatrix αStar γ ν νY νT i.succ (Fin.castSucc j) = 0 := by
  simp [mertensLatticeMatrix, hij]

@[simp, grind =]
theorem mertensLatticeMatrix_succ_last {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (i : Fin N) :
    mertensLatticeMatrix αStar γ ν νY νT i.succ (Fin.last N) = 0 := by simp [mertensLatticeMatrix]

/-- Exact determinant formula for `mertensLatticeMatrix`: cofactor expansion along the last
column gives $(-1)^N 2^{\nu_t} \prod_{i < N} \lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor$. -/
theorem det_mertensLatticeMatrix {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) :
    (mertensLatticeMatrix αStar γ ν νY νT).det =
      (-1) ^ N * (2 : ℤ) ^ νT *
        ∏ i : Fin N, ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ := by
  rw [Matrix.det_succ_column _ (Fin.last N), Fin.sum_univ_succ]
  have htail : ∑ i : Fin N, (-1 : ℤ) ^ (i.succ + Fin.last N : ℕ) *
      mertensLatticeMatrix αStar γ ν νY νT i.succ (Fin.last N) *
      ((mertensLatticeMatrix αStar γ ν νY νT).submatrix
        i.succ.succAbove (Fin.last N).succAbove).det = 0 := by simp
  rw [htail, add_zero, Fin.val_zero, zero_add, Fin.val_last, mertensLatticeMatrix_zero_last,
    Fin.succAbove_zero, Fin.succAbove_last]
  have hsub : (mertensLatticeMatrix αStar γ ν νY νT).submatrix Fin.succ Fin.castSucc =
      Matrix.diagonal fun i : Fin N ↦ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ := by
    ext i j; simp [Matrix.diagonal_apply, mertensLatticeMatrix_succ_castSucc]
  rw [hsub, Matrix.det_diagonal]

/-- When all lower-block diagonal entries are nonnegative, the absolute determinant of
`mertensLatticeMatrix` equals
$2^{\nu_t} \prod_{i < N} \lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor$. -/
theorem abs_det_mertensLatticeMatrix {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (hdiag : ∀ i : Fin N, 0 ≤ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋) :
    |(mertensLatticeMatrix αStar γ ν νY νT).det| =
      (2 : ℤ) ^ νT * ∏ i : Fin N, ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ := by
  rw [det_mertensLatticeMatrix, mul_assoc, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ hdiag i))]

/-- Whenever every lower-block diagonal entry $\lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor$ is
strictly positive, `mertensLatticeMatrix` has nonzero integer determinant. -/
theorem det_mertensLatticeMatrix_ne_zero {N : ℕ} {αStar : Fin N → ℝ} (γ : Fin N → ℝ)
    {ν : ℤ} (νY : ℤ) (νT : ℕ)
    (hdiag : ∀ i : Fin N, 0 < ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋) :
    (mertensLatticeMatrix αStar γ ν νY νT).det ≠ 0 := by
  rw [det_mertensLatticeMatrix]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero N (by norm_num)) (pow_ne_zero νT (by norm_num)))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiag i).ne')

/-- Whenever every lower-block diagonal entry $\lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor$ is
strictly positive, `|(mertensLatticeMatrix αStar γ ν νY νT).det| > 0`. -/
theorem abs_det_mertensLatticeMatrix_pos {N : ℕ} {αStar : Fin N → ℝ} (γ : Fin N → ℝ)
    {ν : ℤ} (νY : ℤ) (νT : ℕ)
    (hdiag : ∀ i : Fin N, 0 < ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋) :
    0 < |(mertensLatticeMatrix αStar γ ν νY νT).det| :=
  abs_pos.mpr (det_mertensLatticeMatrix_ne_zero γ νY νT hdiag)

/-- Specialization of `mertensLatticeMatrix` to a complex tuple `ρ : Fin N → ℂ` and Gaussian
damping parameter `k : ℝ`. -/
@[expose]
noncomputable def mertensLatticeMatrixZeta {N : ℕ} (k : ℝ) (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  mertensLatticeMatrix (fun i ↦ ArithmeticFunction.zetaZeroDampedAlpha k (ρ i))
    (fun i ↦ ArithmeticFunction.zetaZeroOrdinate (ρ i)) ν νY νT

/-- Definitional equality unfolding `mertensLatticeMatrixZeta`. -/
theorem mertensLatticeMatrixZeta_def {N : ℕ} (k : ℝ) (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    mertensLatticeMatrixZeta k ρ ν νY νT =
      mertensLatticeMatrix (fun i ↦ ArithmeticFunction.zetaZeroDampedAlpha k (ρ i))
        (fun i ↦ ArithmeticFunction.zetaZeroOrdinate (ρ i)) ν νY νT := rfl

/-- Pintz specialization of `mertensLatticeMatrixZeta` ($k = 3 / (2 * 10 ^ 6)$). -/
@[expose]
noncomputable def mertensLatticeMatrixPintz {N : ℕ} (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  mertensLatticeMatrixZeta (3 / (2 * 10 ^ 6)) ρ ν νY νT

/-- Definitional equality unfolding `mertensLatticeMatrixPintz`. -/
theorem mertensLatticeMatrixPintz_def {N : ℕ} (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    mertensLatticeMatrixPintz ρ ν νY νT =
      mertensLatticeMatrixZeta (3 / (2 * 10 ^ 6)) ρ ν νY νT := rfl

/-- Saouter–te Riele specialization of `mertensLatticeMatrixZeta` ($k = 3 / 10^9$). -/
@[expose]
noncomputable def mertensLatticeMatrixStR {N : ℕ} (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  mertensLatticeMatrixZeta (3 / 10 ^ 9) ρ ν νY νT

/-- Definitional equality unfolding `mertensLatticeMatrixStR`. -/
theorem mertensLatticeMatrixStR_def {N : ℕ} (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    mertensLatticeMatrixStR ρ ν νY νT = mertensLatticeMatrixZeta (3 / 10 ^ 9) ρ ν νY νT := rfl

/-- The Euclidean $L^2$ row basis `Fin (N + 1) → EuclideanSpace ℝ (Fin (N + 1))` of the unbalanced
Mertens lattice, embedding the rows of `mertensLatticeMatrix` via
`(EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm`. -/
@[expose]
noncomputable def mertensLatticeBasis {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (r : Fin (N + 1)) : EuclideanSpace ℝ (Fin (N + 1)) :=
  (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun c ↦
    (mertensLatticeMatrix αStar γ ν νY νT r c : ℝ)

/-- Definitional equality unfolding `mertensLatticeBasis`. -/
theorem mertensLatticeBasis_def {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (r : Fin (N + 1)) :
    mertensLatticeBasis αStar γ ν νY νT r =
      (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun c ↦
        (mertensLatticeMatrix αStar γ ν νY νT r c : ℝ) := rfl

@[simp, grind =]
theorem mertensLatticeBasis_apply {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (r c : Fin (N + 1)) :
    mertensLatticeBasis αStar γ ν νY νT r c =
      (mertensLatticeMatrix αStar γ ν νY νT r c : ℝ) := rfl

/-- `mertensLatticeBasis` agrees with `Matrix.colVec` on the transposed lattice matrix. -/
theorem mertensLatticeBasis_eq_colVec_transpose {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) :
    mertensLatticeBasis αStar γ ν νY νT =
      (mertensLatticeMatrix αStar γ ν νY νT).transpose.colVec := by ext r c; simp

/-- Whenever every lower-block diagonal entry $\lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor$ is
strictly positive, `mertensLatticeBasis` is $\mathbb{R}$-linearly independent in
`EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem linearIndependent_mertensLatticeBasis {N : ℕ} {αStar : Fin N → ℝ} (γ : Fin N → ℝ)
    {ν : ℤ} (νY : ℤ) (νT : ℕ)
    (hdiag : ∀ i : Fin N, 0 < ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋) :
    LinearIndependent ℝ (mertensLatticeBasis αStar γ ν νY νT) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw r
  have hlast : (∑ k : Fin (N + 1), w k • mertensLatticeBasis αStar γ ν νY νT k) (Fin.last N) = 0 :=
    by rw [hw]; rfl
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_succ] at hlast
  simp only [PiLp.smul_apply, smul_eq_mul, mertensLatticeBasis_apply,
    mertensLatticeMatrix_zero_last, mertensLatticeMatrix_succ_last, Int.cast_pow,
    Int.cast_ofNat, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero] at hlast
  have hw0 : w 0 = 0 := (mul_eq_zero.mp hlast).resolve_right (pow_ne_zero νT two_ne_zero)
  refine Fin.cases hw0 (fun i ↦ ?_) r
  have hi : (∑ k : Fin (N + 1), w k • mertensLatticeBasis αStar γ ν νY νT k) (Fin.castSucc i) =
      0 := by rw [hw]; rfl
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_succ, hw0] at hi
  simp only [PiLp.smul_apply, smul_eq_mul, zero_mul, zero_add, mertensLatticeBasis_apply,
    mertensLatticeMatrix_succ_castSucc] at hi
  have hsum : (∑ x : Fin N,
      w x.succ *
        ((if x = i then ⌊Real.sqrt (αStar x) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ else 0 : ℤ) : ℝ)) =
      w i.succ * (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [hxi]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum] at hi
  have hpos : (0 : ℝ) < (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ) := by
    exact_mod_cast hdiag i
  exact (mul_eq_zero.mp hi).resolve_right hpos.ne'

/-- The unbalanced Mertens lattice in `EuclideanSpace ℝ (Fin (N + 1))`, defined as the additive
subgroup of all integer linear combinations of `mertensLatticeBasis`. -/
@[expose]
noncomputable def mertensLattice {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) :
    AddSubgroup (EuclideanSpace ℝ (Fin (N + 1))) where
  carrier := {u | ∃ z : Fin (N + 1) → ℤ,
    ∑ r : Fin (N + 1), (z r : ℝ) • mertensLatticeBasis αStar γ ν νY νT r = u}
  add_mem' := fun ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ ↦ ⟨z₁ + z₂, by
    subst h₁ h₂; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨z, hz⟩ ↦ ⟨-z, by
    subst hz; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp⟩

/-- Definitional equality unfolding the carrier of `mertensLattice`. -/
theorem mertensLattice_def {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) :
    (mertensLattice αStar γ ν νY νT : Set (EuclideanSpace ℝ (Fin (N + 1)))) =
      {u | ∃ z : Fin (N + 1) → ℤ,
        ∑ r : Fin (N + 1), (z r : ℝ) • mertensLatticeBasis αStar γ ν νY νT r = u} := rfl

/-- Membership in `mertensLattice` as an integer linear combination of the row basis. -/
theorem mem_mertensLattice_iff_sum {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (u : EuclideanSpace ℝ (Fin (N + 1))) :
    u ∈ mertensLattice αStar γ ν νY νT ↔
      ∃ z : Fin (N + 1) → ℤ,
        ∑ r : Fin (N + 1), (z r : ℝ) • mertensLatticeBasis αStar γ ν νY νT r = u := Iff.rfl

/-- Every row basis vector `mertensLatticeBasis αStar γ ν νY νT r` belongs to `mertensLattice`. -/
theorem mertensLatticeBasis_mem {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (r : Fin (N + 1)) :
    mertensLatticeBasis αStar γ ν νY νT r ∈ mertensLattice αStar γ ν νY νT := by
  classical
  refine ⟨Pi.single r 1, ?_⟩
  rw [Finset.sum_eq_single r]
  · simp
  · intro k _ hkr; simp [Pi.single_eq_of_ne hkr]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Exact correspondence between `mertensLattice` in `EuclideanSpace ℝ (Fin (N + 1))` and
the column lattice `Matrix.colLattice` of `((mertensLatticeMatrix ...).transpose.map Int.cast)`. -/
theorem mem_colLattice_transpose_iff_mem_mertensLattice {N : ℕ} (αStar γ : Fin N → ℝ)
    (ν νY : ℤ) (νT : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace.equiv (Fin (N + 1)) ℝ u ∈
        ((mertensLatticeMatrix αStar γ ν νY νT).transpose.map
          (Int.cast : ℤ → ℝ)).colLattice ↔
      u ∈ mertensLattice αStar γ ν νY νT := by
  rw [Matrix.mem_colLattice_iff, mem_mertensLattice_iff_sum]
  refine exists_congr fun z ↦ ?_
  constructor <;> intro h <;> ext c
  · simpa [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrFun h c
  · simpa [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun v : EuclideanSpace ℝ (Fin (N + 1)) ↦ v c) h

/-- Subgroup-level agreement: `mertensLattice` is the pullback of
`((mertensLatticeMatrix ...).transpose.map Int.cast).colLattice` along `EuclideanSpace.equiv`. -/
theorem mertensLattice_eq_comap_colLattice {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) :
    mertensLattice αStar γ ν νY νT =
      (((mertensLatticeMatrix αStar γ ν νY νT).transpose.map
        (Int.cast : ℤ → ℝ)).colLattice).comap
        (EuclideanSpace.equiv (Fin (N + 1)) ℝ).toAddMonoidHom := by
  ext u; exact (mem_colLattice_transpose_iff_mem_mertensLattice αStar γ ν νY νT u).symm

/-- Exact row-coordinate characterization of membership in `mertensLattice`: a vector
`u : EuclideanSpace ℝ (Fin (N + 1))` lies in `mertensLattice αStar γ ν νY νT` if and only if there
exist $x \in \mathbb{Z}$ and $p : \mathrm{Fin}\,N \to \mathbb{Z}$ such that
$u_i = x \lfloor \sqrt{\alpha^*_i} \gamma_i 2^{\nu_y} \rfloor +
p_i \lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor$ for $i < N$ and $u_N = x 2^{\nu_t}$. -/
@[simp, grind =]
theorem mem_mertensLattice_iff {N : ℕ} (αStar γ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (u : EuclideanSpace ℝ (Fin (N + 1))) :
    u ∈ mertensLattice αStar γ ν νY νT ↔
      ∃ (x : ℤ) (p : Fin N → ℤ),
        (∀ i : Fin N, u (Fin.castSucc i) =
          ((x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ +
            p i * ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℤ) : ℝ)) ∧
          u (Fin.last N) = (x * (2 : ℤ) ^ νT : ℝ) := by
  rw [mem_mertensLattice_iff_sum]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z 0, fun i ↦ z i.succ, fun i ↦ ?_, ?_⟩
    · rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_succ]
      simp only [PiLp.smul_apply, smul_eq_mul, mertensLatticeBasis_apply,
        mertensLatticeMatrix_zero_castSucc, mertensLatticeMatrix_succ_castSucc,
        Int.cast_add, Int.cast_mul]
      congr 1; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_succ]; simp
  · rintro ⟨x, p, hcast, hlast⟩
    refine ⟨Fin.cases x p, ?_⟩
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [hlast, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_succ]; simp
    · rw [hcast i, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, PiLp.smul_apply, smul_eq_mul,
        mertensLatticeBasis_apply, mertensLatticeMatrix_zero_castSucc,
        mertensLatticeMatrix_succ_castSucc, Int.cast_add, Int.cast_mul]
      congr 1; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h

/-- Specialization of `mertensLattice` to a complex tuple `ρ : Fin N → ℂ` and Gaussian
damping parameter `k : ℝ`. -/
@[expose]
noncomputable def mertensLatticeZeta {N : ℕ} (k : ℝ) (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    AddSubgroup (EuclideanSpace ℝ (Fin (N + 1))) :=
  mertensLattice (fun i ↦ ArithmeticFunction.zetaZeroDampedAlpha k (ρ i))
    (fun i ↦ ArithmeticFunction.zetaZeroOrdinate (ρ i)) ν νY νT

/-- Definitional equality unfolding `mertensLatticeZeta`. -/
theorem mertensLatticeZeta_def {N : ℕ} (k : ℝ) (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    mertensLatticeZeta k ρ ν νY νT =
      mertensLattice (fun i ↦ ArithmeticFunction.zetaZeroDampedAlpha k (ρ i))
        (fun i ↦ ArithmeticFunction.zetaZeroOrdinate (ρ i)) ν νY νT := rfl

/-- Pintz specialization of `mertensLatticeZeta` ($k = 3 / (2 * 10 ^ 6)$). -/
@[expose]
noncomputable def mertensLatticePintz {N : ℕ} (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    AddSubgroup (EuclideanSpace ℝ (Fin (N + 1))) :=
  mertensLatticeZeta (3 / (2 * 10 ^ 6)) ρ ν νY νT

/-- Definitional equality unfolding `mertensLatticePintz`. -/
theorem mertensLatticePintz_def {N : ℕ} (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    mertensLatticePintz ρ ν νY νT = mertensLatticeZeta (3 / (2 * 10 ^ 6)) ρ ν νY νT := rfl

/-- Saouter–te Riele specialization of `mertensLatticeZeta` ($k = 3 / 10^9$). -/
@[expose]
noncomputable def mertensLatticeStR {N : ℕ} (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    AddSubgroup (EuclideanSpace ℝ (Fin (N + 1))) :=
  mertensLatticeZeta (3 / 10 ^ 9) ρ ν νY νT

/-- Definitional equality unfolding `mertensLatticeStR`. -/
theorem mertensLatticeStR_def {N : ℕ} (ρ : Fin N → ℂ) (ν νY : ℤ) (νT : ℕ) :
    mertensLatticeStR ρ ν νY νT = mertensLatticeZeta (3 / 10 ^ 9) ρ ν νY νT := rfl

/-- Positive-peak target vector
$\mathbf{t} = (\lfloor \sqrt{\alpha^*_1} \psi_1 2^\nu \rfloor, \ldots,
\lfloor \sqrt{\alpha^*_N} \psi_N 2^\nu \rfloor, 0)$ in `EuclideanSpace ℝ (Fin (N + 1))`. -/
@[expose]
noncomputable def mertensPosTarget {N : ℕ} (αStar ψ : Fin N → ℝ) (ν : ℤ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm <|
    Fin.lastCases 0 fun i ↦ (⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋ : ℝ)

/-- Definitional equality unfolding `mertensPosTarget`. -/
theorem mertensPosTarget_def {N : ℕ} (αStar ψ : Fin N → ℝ) (ν : ℤ) :
    mertensPosTarget αStar ψ ν =
      (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm
        (Fin.lastCases 0 fun i ↦ (⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋ : ℝ)) := rfl

@[simp, grind =]
theorem mertensPosTarget_castSucc {N : ℕ} (αStar ψ : Fin N → ℝ) (ν : ℤ) (i : Fin N) :
    mertensPosTarget αStar ψ ν (Fin.castSucc i) =
      (⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋ : ℝ) := by simp [mertensPosTarget]

@[simp, grind =]
theorem mertensPosTarget_last {N : ℕ} (αStar ψ : Fin N → ℝ) (ν : ℤ) :
    mertensPosTarget αStar ψ ν (Fin.last N) = 0 := by simp [mertensPosTarget]

/-- Negative-peak target vector
$\mathbf{t}' = (\lfloor \sqrt{\alpha^*_1} (\psi_1 + \pi) 2^\nu \rfloor, \ldots,
\lfloor \sqrt{\alpha^*_N} (\psi_N + \pi) 2^\nu \rfloor, 0)$ in `EuclideanSpace ℝ (Fin (N + 1))`. -/
@[expose]
noncomputable def mertensNegTarget {N : ℕ} (αStar ψ : Fin N → ℝ) (ν : ℤ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm <|
    Fin.lastCases 0 fun i ↦ (⌊Real.sqrt (αStar i) * (ψ i + Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ)

/-- Definitional equality unfolding `mertensNegTarget`. -/
theorem mertensNegTarget_def {N : ℕ} (αStar ψ : Fin N → ℝ) (ν : ℤ) :
    mertensNegTarget αStar ψ ν =
      (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm
        (Fin.lastCases 0 fun i ↦ (⌊Real.sqrt (αStar i) * (ψ i + Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ)) :=
  rfl

/-- `mertensNegTarget` equals `mertensPosTarget` with phases shifted by $\pi$. -/
@[simp, grind =]
theorem mertensNegTarget_eq_mertensPosTarget {N : ℕ} (αStar ψ : Fin N → ℝ) (ν : ℤ) :
    mertensNegTarget αStar ψ ν = mertensPosTarget αStar (fun i ↦ ψ i + Real.pi) ν := rfl

/-- Evaluation of `mertensNegTarget` at `Fin.castSucc i`. -/
theorem mertensNegTarget_castSucc {N : ℕ} (αStar ψ : Fin N → ℝ) (ν : ℤ) (i : Fin N) :
    mertensNegTarget αStar ψ ν (Fin.castSucc i) =
      (⌊Real.sqrt (αStar i) * (ψ i + Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ) := by simp

/-- Evaluation of `mertensNegTarget` at `Fin.last N`. -/
theorem mertensNegTarget_last {N : ℕ} (αStar ψ : Fin N → ℝ) (ν : ℤ) :
    mertensNegTarget αStar ψ ν (Fin.last N) = 0 := by simp

/-- Specialization of `mertensPosTarget` to a complex tuple `ρ : Fin N → ℂ` and damping
parameter `k : ℝ`. -/
@[expose]
noncomputable def mertensPosTargetZeta {N : ℕ} (k : ℝ) (ρ : Fin N → ℂ) (ν : ℤ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  mertensPosTarget (fun i ↦ ArithmeticFunction.zetaZeroDampedAlpha k (ρ i))
    (fun i ↦ ArithmeticFunction.zetaZeroPsi (ρ i)) ν

/-- Definitional equality unfolding `mertensPosTargetZeta`. -/
theorem mertensPosTargetZeta_def {N : ℕ} (k : ℝ) (ρ : Fin N → ℂ) (ν : ℤ) :
    mertensPosTargetZeta k ρ ν =
      mertensPosTarget (fun i ↦ ArithmeticFunction.zetaZeroDampedAlpha k (ρ i))
        (fun i ↦ ArithmeticFunction.zetaZeroPsi (ρ i)) ν := rfl

/-- Pintz specialization of `mertensPosTargetZeta` ($k = 3 / (2 * 10 ^ 6)$). -/
@[expose]
noncomputable def mertensPosTargetPintz {N : ℕ} (ρ : Fin N → ℂ) (ν : ℤ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  mertensPosTargetZeta (3 / (2 * 10 ^ 6)) ρ ν

/-- Definitional equality unfolding `mertensPosTargetPintz`. -/
theorem mertensPosTargetPintz_def {N : ℕ} (ρ : Fin N → ℂ) (ν : ℤ) :
    mertensPosTargetPintz ρ ν = mertensPosTargetZeta (3 / (2 * 10 ^ 6)) ρ ν := rfl

/-- Saouter–te Riele specialization of `mertensPosTargetZeta` ($k = 3 / 10^9$). -/
@[expose]
noncomputable def mertensPosTargetStR {N : ℕ} (ρ : Fin N → ℂ) (ν : ℤ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  mertensPosTargetZeta (3 / 10 ^ 9) ρ ν

/-- Definitional equality unfolding `mertensPosTargetStR`. -/
theorem mertensPosTargetStR_def {N : ℕ} (ρ : Fin N → ℂ) (ν : ℤ) :
    mertensPosTargetStR ρ ν = mertensPosTargetZeta (3 / 10 ^ 9) ρ ν := rfl

/-- Specialization of `mertensNegTarget` to a complex tuple `ρ : Fin N → ℂ` and damping
parameter `k : ℝ`. -/
@[expose]
noncomputable def mertensNegTargetZeta {N : ℕ} (k : ℝ) (ρ : Fin N → ℂ) (ν : ℤ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  mertensNegTarget (fun i ↦ ArithmeticFunction.zetaZeroDampedAlpha k (ρ i))
    (fun i ↦ ArithmeticFunction.zetaZeroPsi (ρ i)) ν

/-- Definitional equality unfolding `mertensNegTargetZeta`. -/
theorem mertensNegTargetZeta_def {N : ℕ} (k : ℝ) (ρ : Fin N → ℂ) (ν : ℤ) :
    mertensNegTargetZeta k ρ ν =
      mertensNegTarget (fun i ↦ ArithmeticFunction.zetaZeroDampedAlpha k (ρ i))
        (fun i ↦ ArithmeticFunction.zetaZeroPsi (ρ i)) ν := rfl

/-- Pintz specialization of `mertensNegTargetZeta` ($k = 3 / (2 * 10 ^ 6)$). -/
@[expose]
noncomputable def mertensNegTargetPintz {N : ℕ} (ρ : Fin N → ℂ) (ν : ℤ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  mertensNegTargetZeta (3 / (2 * 10 ^ 6)) ρ ν

/-- Definitional equality unfolding `mertensNegTargetPintz`. -/
theorem mertensNegTargetPintz_def {N : ℕ} (ρ : Fin N → ℂ) (ν : ℤ) :
    mertensNegTargetPintz ρ ν = mertensNegTargetZeta (3 / (2 * 10 ^ 6)) ρ ν := rfl

/-- Saouter–te Riele specialization of `mertensNegTargetZeta` ($k = 3 / 10^9$). -/
@[expose]
noncomputable def mertensNegTargetStR {N : ℕ} (ρ : Fin N → ℂ) (ν : ℤ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  mertensNegTargetZeta (3 / 10 ^ 9) ρ ν

/-- Definitional equality unfolding `mertensNegTargetStR`. -/
theorem mertensNegTargetStR_def {N : ℕ} (ρ : Fin N → ℂ) (ν : ℤ) :
    mertensNegTargetStR ρ ν = mertensNegTargetZeta (3 / 10 ^ 9) ρ ν := rfl

/-! ### 2. Centered-Modulo Difference Vector, Ball Equivalence, and Floor-Rounding Bridge -/

/-- Centered-modulo candidate difference vector $\mathbf{u} - \mathbf{t}$ associated to an integer
multiplier $x \in \mathbb{Z}$, with coordinate $i < N$ equal to the centered residue of
$x \lfloor \sqrt{\alpha^*_i} \gamma_i 2^{\nu_y} \rfloor -
\lfloor \sqrt{\alpha^*_i} \psi_i 2^\nu \rfloor$ modulo $\lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu
\rfloor$ and last coordinate $x 2^{\nu_t}$. -/
@[expose]
noncomputable def mertensCandidateDiffVec {N : ℕ} (αStar γ ψ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (x : ℤ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm <|
    Fin.lastCases (x * (2 : ℤ) ^ νT : ℝ) fun i ↦
      (Int.centeredModZ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
        (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
          ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) : ℝ)

/-- Definitional equality unfolding `mertensCandidateDiffVec`. -/
theorem mertensCandidateDiffVec_def {N : ℕ} (αStar γ ψ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) (x : ℤ) :
    mertensCandidateDiffVec αStar γ ψ ν νY νT x =
      (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm
        (Fin.lastCases (x * (2 : ℤ) ^ νT : ℝ) fun i ↦
          (Int.centeredModZ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
            (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
              ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) : ℝ)) := rfl

@[simp, grind =]
theorem mertensCandidateDiffVec_castSucc {N : ℕ} (αStar γ ψ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (x : ℤ) (i : Fin N) :
    mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i) =
      (Int.centeredModZ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
        (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
          ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) : ℝ) := by simp [mertensCandidateDiffVec]

@[simp, grind =]
theorem mertensCandidateDiffVec_last {N : ℕ} (αStar γ ψ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (x : ℤ) :
    mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.last N) = (x * (2 : ℤ) ^ νT : ℝ) := by
  simp [mertensCandidateDiffVec]

/-- Explicit decomposition of the squared Euclidean norm of `mertensCandidateDiffVec` into
the sum of squared centered-modulo phase residuals plus $(x 2^{\nu_t})^2$. -/
theorem norm_mertensCandidateDiffVec_sq {N : ℕ} (αStar γ ψ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (x : ℤ) :
    ‖mertensCandidateDiffVec αStar γ ψ ν νY νT x‖ ^ 2 =
      (∑ i : Fin N,
        ((Int.centeredModZ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
          (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
            ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) : ℝ)) ^ 2) +
        ((x * (2 : ℤ) ^ νT : ℝ)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]; simp

/-- **Attainment in `mertensLattice - t`**: for every $x \in \mathbb{Z}$, there exists a lattice
vector $u \in L$ with last coordinate $x 2^{\nu_t}$ such that
$u - \mathbf{t} = \mathrm{mertensCandidateDiffVec}(x)$. -/
theorem exists_mem_mertensLattice_sub_eq_mertensCandidateDiffVec {N : ℕ}
    (αStar γ ψ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) (x : ℤ) :
    ∃ u ∈ mertensLattice αStar γ ν νY νT,
      u (Fin.last N) = (x * (2 : ℤ) ^ νT : ℝ) ∧
        u - mertensPosTarget αStar ψ ν = mertensCandidateDiffVec αStar γ ψ ν νY νT x := by
  have hmod : ∀ i : Fin N, ∃ p : ℤ,
      Int.centeredModZ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
        (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
          ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) =
      (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
        ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) +
        p * ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ := fun i ↦ by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp
      (Int.centeredModZ_modEq ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
        (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
          ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋))
    exact ⟨-q, by linarith⟩
  choose p hp using hmod
  let u : EuclideanSpace ℝ (Fin (N + 1)) :=
    mertensCandidateDiffVec αStar γ ψ ν νY νT x + mertensPosTarget αStar ψ ν
  refine ⟨u, ?_, by simp [u], add_sub_cancel_right _ _⟩
  rw [mem_mertensLattice_iff]
  refine ⟨x, p, fun i ↦ ?_, by simp [u]⟩
  simp only [u, PiLp.add_apply, mertensCandidateDiffVec_castSucc, mertensPosTarget_castSucc]
  rw [hp i]; push_cast; ring

/-- **Fiberwise Euclidean optimality**: whenever every lower-block diagonal entry
$\lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor$ is strictly positive, `mertensCandidateDiffVec`
minimizes $\|u - \mathbf{t}\|$ among all lattice points $u \in L$ in the fiber
$u_N = x 2^{\nu_t}$. -/
theorem norm_mertensCandidateDiffVec_le_norm_sub {N : ℕ} {αStar : Fin N → ℝ} (γ ψ : Fin N → ℝ)
    {ν : ℤ} (νY : ℤ) (νT : ℕ)
    (hdiag : ∀ i : Fin N, 0 < ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋)
    (x : ℤ) {u : EuclideanSpace ℝ (Fin (N + 1))} (hu : u ∈ mertensLattice αStar γ ν νY νT)
    (hlast : u (Fin.last N) = (x * (2 : ℤ) ^ νT : ℝ)) :
    ‖mertensCandidateDiffVec αStar γ ψ ν νY νT x‖ ≤ ‖u - mertensPosTarget αStar ψ ν‖ := by
  obtain ⟨x', p, hcast, hlast'⟩ := (mem_mertensLattice_iff αStar γ ν νY νT u).mp hu
  have hx_eq : x' = x := mul_right_cancel₀ (pow_ne_zero νT (by norm_num : (2 : ℤ) ≠ 0))
    (by exact_mod_cast hlast'.symm.trans hlast)
  subst hx_eq
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_mertensCandidateDiffVec_sq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · rw [PiLp.sub_apply, hcast i, mertensPosTarget_castSucc]
    have hsq := Int.centeredModZ_sq_le_add_mul_sq (hdiag i)
      (x' * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
        ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) (p i)
    have hsqR : ((Int.centeredModZ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
        (x' * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
          ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) : ℝ)) ^ 2 ≤
      (((x' * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
        ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋ +
          p i * ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℤ) : ℝ)) ^ 2 := by
      exact_mod_cast hsq
    refine hsqR.trans_eq ?_; push_cast; ring
  · rw [PiLp.sub_apply, hlast, mertensPosTarget_last, sub_zero]

/-- **Exact ball-enumeration equivalence by fiber**: under positive lower-block diagonal entries,
there exists a lattice point $u \in L$ with $u_N = x 2^{\nu_t}$ inside the open Euclidean ball of
radius $K$ around $\mathbf{t}$ if and only if
$\|\mathrm{mertensCandidateDiffVec}(x)\| < K$. -/
theorem exists_mem_mertensLattice_norm_sub_lt_iff {N : ℕ} {αStar : Fin N → ℝ} (γ ψ : Fin N → ℝ)
    {ν : ℤ} (νY : ℤ) (νT : ℕ)
    (hdiag : ∀ i : Fin N, 0 < ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋)
    (x : ℤ) (K : ℝ) :
    (∃ u ∈ mertensLattice αStar γ ν νY νT,
        u (Fin.last N) = (x * (2 : ℤ) ^ νT : ℝ) ∧ ‖u - mertensPosTarget αStar ψ ν‖ < K) ↔
      ‖mertensCandidateDiffVec αStar γ ψ ν νY νT x‖ < K := by
  refine ⟨fun ⟨u, hu, hlast, hlt⟩ ↦
      (norm_mertensCandidateDiffVec_le_norm_sub γ ψ νY νT hdiag x hu hlast).trans_lt hlt,
    fun hlt ↦ ?_⟩
  obtain ⟨u, hu, hlast, hsub⟩ :=
    exists_mem_mertensLattice_sub_eq_mertensCandidateDiffVec αStar γ ψ ν νY νT x
  exact ⟨u, hu, hlast, hsub.symm ▸ hlt⟩

/-- **Rigorous Diophantine phase-sum inequality and $|x|$-bound**: whenever
$\|\mathrm{mertensCandidateDiffVec}(x)\| < K$, both the squared centered-modulo phase sum is
strictly less than $K^2$ and $|x| \cdot 2^{\nu_t} < K$ (hence $|x| < K / 2^{\nu_t}$). -/
theorem sum_centeredModZ_sq_lt_and_abs_mul_lt_of_norm_lt {N : ℕ} {αStar γ ψ : Fin N → ℝ}
    {ν νY : ℤ} {νT : ℕ} {x : ℤ} {K : ℝ}
    (hK : ‖mertensCandidateDiffVec αStar γ ψ ν νY νT x‖ < K) :
    (∑ i : Fin N,
        ((Int.centeredModZ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
          (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
            ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) : ℝ)) ^ 2 < K ^ 2) ∧
      |(x : ℝ)| * (2 : ℝ) ^ νT < K := by
  have hK_pos : 0 < K := (norm_nonneg _).trans_lt hK
  have hsq : ‖mertensCandidateDiffVec αStar γ ψ ν νY νT x‖ ^ 2 < K ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) hK_pos.le).mpr hK
  rw [norm_mertensCandidateDiffVec_sq] at hsq
  refine ⟨lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hsq, ?_⟩
  have hlast_sq : ((x : ℝ) * (2 : ℝ) ^ νT) ^ 2 < K ^ 2 := by
    have hsum_nn : 0 ≤ ∑ i : Fin N,
        ((Int.centeredModZ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
          (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
            ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcast : ((x * (2 : ℤ) ^ νT : ℝ)) ^ 2 = ((x : ℝ) * (2 : ℝ) ^ νT) ^ 2 := by push_cast; rfl
    linarith
  have habs_lt : |(x : ℝ) * (2 : ℝ) ^ νT| < K :=
    (sq_lt_sq₀ (abs_nonneg _) hK_pos.le).mp (by rwa [sq_abs])
  rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ νT)] at habs_lt

/-- Candidate real ordinate $y = x 2^{\nu_y - \nu}$ associated to an integer multiplier
$x \in \mathbb{Z}$ and dyadic exponents $\nu, \nu_y \in \mathbb{Z}$. -/
@[expose]
noncomputable def mertensCandidateOrdinate (ν νY : ℤ) (x : ℤ) : ℝ :=
  (x : ℝ) * (2 : ℝ) ^ (νY - ν)

/-- Definitional equality unfolding `mertensCandidateOrdinate`. -/
theorem mertensCandidateOrdinate_def (ν νY : ℤ) (x : ℤ) :
    mertensCandidateOrdinate ν νY x = (x : ℝ) * (2 : ℝ) ^ (νY - ν) := rfl

@[simp, grind =]
theorem mertensCandidateOrdinate_zero (ν νY : ℤ) : mertensCandidateOrdinate ν νY 0 = 0 := by
  simp [mertensCandidateOrdinate]

/-- Additivity of `mertensCandidateOrdinate` in the integer multiplier $x \in \mathbb{Z}$.
-/
theorem mertensCandidateOrdinate_add (ν νY : ℤ) (x m : ℤ) :
    mertensCandidateOrdinate ν νY (x + m) =
      mertensCandidateOrdinate ν νY x + (m : ℝ) * (2 : ℝ) ^ (νY - ν) := by
  simp only [mertensCandidateOrdinate, Int.cast_add, add_mul]

/-- Concrete witness for linear growth of the floor-multiplication discrepancy with $x$:
$100 \cdot \lfloor 1.99 \rfloor = 100$, whereas $\lfloor 100 \cdot 1.99 \rfloor = 199$. -/
theorem mertensCandidate_floor_mul_example :
    (100 : ℤ) * ⌊(199 / 100 : ℝ)⌋ = 100 ∧ ⌊(100 : ℝ) * (199 / 100 : ℝ)⌋ = 199 := by
  have h1 : ⌊(199 / 100 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : ⌊(100 : ℝ) * (199 / 100 : ℝ)⌋ = 199 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨by rw [h1]; norm_num, h2⟩

private lemma abs_sub_floor_le_one (z : ℝ) : |z - (⌊z⌋ : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le z))]; linarith [Int.lt_floor_add_one z]

/-- **Rigorous floor-discretization bound for $\sqrt{\alpha^*_i} |\gamma_i y - \psi_i|_{2\pi}$**:
when $M_i = \lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor > 0$, at
$y = \mathrm{mertensCandidateOrdinate}\,\nu\,\nu_y\,x = x 2^{\nu_y - \nu}$, the continuous weighted
phase residual is bounded by $|r_i| / 2^\nu$ plus an $x$-dependent floor-rounding error scaling
linearly with $|x| / 2^\nu$ and a $O(2^{-\nu})$ constant rounding term. -/
theorem sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le {N : ℕ}
    (αStar γ ψ : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ) (x : ℤ) {i : Fin N}
    (hMi : 0 < ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋) :
    Real.sqrt (αStar i) *
        |Real.centeredModTwoPi (γ i * mertensCandidateOrdinate ν νY x - ψ i)| ≤
      |mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i)| / (2 : ℝ) ^ ν +
        (1 + |(⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ : ℝ)| /
            (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ)) *
          (|(x : ℝ)| / (2 : ℝ) ^ ν) +
        (3 / 2 + |(⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋ : ℝ)| /
            (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ)) / (2 : ℝ) ^ ν := by
  set s : ℝ := Real.sqrt (αStar i)
  set M : ℤ := ⌊s * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
  set g : ℤ := ⌊s * γ i * (2 : ℝ) ^ νY⌋
  set p : ℤ := ⌊s * ψ i * (2 : ℝ) ^ ν⌋
  set a : ℤ := x * g - p
  set q : ℤ := ⌈(a : ℝ) / (M : ℝ) - 1 / 2⌉
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMi
  have h2ν_pos : (0 : ℝ) < (2 : ℝ) ^ ν := by positivity
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hr_eq : mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i) =
      (a : ℝ) - (q : ℝ) * (M : ℝ) := by
    rw [mertensCandidateDiffVec_castSucc]
    change (Int.centeredModZ M a : ℝ) = (a : ℝ) - (q : ℝ) * (M : ℝ)
    rw [Int.centeredModZ_of_pos hMi]; push_cast; ring
  have hq_abs : |(q : ℝ)| ≤
      (|(g : ℝ)| / (M : ℝ)) * |(x : ℝ)| + |(p : ℝ)| / (M : ℝ) + 1 / 2 := by
    have hq_lo : (a : ℝ) / (M : ℝ) - 1 / 2 ≤ (q : ℝ) := Int.le_ceil _
    have hq_hi : (q : ℝ) ≤ (a : ℝ) / (M : ℝ) + 1 / 2 := by
      linarith [Int.ceil_lt_add_one ((a : ℝ) / (M : ℝ) - 1 / 2)]
    have ha_le : |(a : ℝ)| / (M : ℝ) ≤
        (|(g : ℝ)| / (M : ℝ)) * |(x : ℝ)| + |(p : ℝ)| / (M : ℝ) := by
      have ha_tri : |(a : ℝ)| ≤ |(x : ℝ)| * |(g : ℝ)| + |(p : ℝ)| := by
        have hacast : (a : ℝ) = (x : ℝ) * (g : ℝ) - (p : ℝ) := by push_cast [a]; rfl
        rw [hacast]; exact (abs_sub _ _).trans (by rw [abs_mul])
      calc |(a : ℝ)| / (M : ℝ) ≤ (|(x : ℝ)| * |(g : ℝ)| + |(p : ℝ)|) / (M : ℝ) :=
            div_le_div_of_nonneg_right ha_tri hM_pos.le
        _ = (|(g : ℝ)| / (M : ℝ)) * |(x : ℝ)| + |(p : ℝ)| / (M : ℝ) := by ring
    have habs_div : |(a : ℝ) / (M : ℝ)| = |(a : ℝ)| / (M : ℝ) := by
      rw [abs_div, abs_of_pos hM_pos]
    have hlo_a : -(|(a : ℝ)| / (M : ℝ)) ≤ (a : ℝ) / (M : ℝ) := by
      rw [← habs_div]; exact neg_abs_le _
    have hhi_a : (a : ℝ) / (M : ℝ) ≤ |(a : ℝ)| / (M : ℝ) := by rw [← habs_div]; exact le_abs_self _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy_mul : mertensCandidateOrdinate ν νY x * (2 : ℝ) ^ ν = (x : ℝ) * (2 : ℝ) ^ νY := by
    rw [mertensCandidateOrdinate_def, mul_assoc, ← zpow_add₀ two_ne_zero, sub_add_cancel]
  have hmod_le : s * (2 : ℝ) ^ ν *
      |Real.centeredModTwoPi (γ i * mertensCandidateOrdinate ν νY x - ψ i)| ≤
      |s * (2 : ℝ) ^ ν *
        (γ i * mertensCandidateOrdinate ν νY x - ψ i - (q : ℝ) * (2 * Real.pi))| := by
    have h1 := Real.abs_centeredModTwoPi_le_abs_add_intCast_mul_two_pi
      (γ i * mertensCandidateOrdinate ν νY x - ψ i) (-q)
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h1
    calc s * (2 : ℝ) ^ ν * |Real.centeredModTwoPi (γ i * mertensCandidateOrdinate ν νY x - ψ i)|
        ≤ s * (2 : ℝ) ^ ν *
            |γ i * mertensCandidateOrdinate ν νY x - ψ i - (q : ℝ) * (2 * Real.pi)| :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hs_nn h2ν_pos.le)
      _ = |s * (2 : ℝ) ^ ν *
            (γ i * mertensCandidateOrdinate ν νY x - ψ i - (q : ℝ) * (2 * Real.pi))| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hs_nn h2ν_pos.le)]
  have hident : s * (2 : ℝ) ^ ν *
      (γ i * mertensCandidateOrdinate ν νY x - ψ i - (q : ℝ) * (2 * Real.pi)) =
      mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i) +
        (x : ℝ) * (s * γ i * (2 : ℝ) ^ νY - (g : ℝ)) -
        (s * ψ i * (2 : ℝ) ^ ν - (p : ℝ)) -
        (q : ℝ) * (s * (2 * Real.pi) * (2 : ℝ) ^ ν - (M : ℝ)) := by
    have hacast : (a : ℝ) = (x : ℝ) * (g : ℝ) - (p : ℝ) := by push_cast [a]; rfl
    rw [hr_eq, hacast]
    calc s * (2 : ℝ) ^ ν *
          (γ i * mertensCandidateOrdinate ν νY x - ψ i - (q : ℝ) * (2 * Real.pi))
        = s * γ i * (mertensCandidateOrdinate ν νY x * (2 : ℝ) ^ ν) -
            s * ψ i * (2 : ℝ) ^ ν - (q : ℝ) * (s * (2 * Real.pi) * (2 : ℝ) ^ ν) := by ring
      _ = ((x : ℝ) * (g : ℝ) - (p : ℝ) - (q : ℝ) * (M : ℝ)) +
            (x : ℝ) * (s * γ i * (2 : ℝ) ^ νY - (g : ℝ)) -
            (s * ψ i * (2 : ℝ) ^ ν - (p : ℝ)) -
            (q : ℝ) * (s * (2 * Real.pi) * (2 : ℝ) ^ ν - (M : ℝ)) := by rw [hy_mul]; ring
  have hscaled : s * (2 : ℝ) ^ ν *
      |Real.centeredModTwoPi (γ i * mertensCandidateOrdinate ν νY x - ψ i)| ≤
      |mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i)| +
        (1 + |(g : ℝ)| / (M : ℝ)) * |(x : ℝ)| + (3 / 2 + |(p : ℝ)| / (M : ℝ)) := by
    have htri1 : |s * (2 : ℝ) ^ ν *
        (γ i * mertensCandidateOrdinate ν νY x - ψ i - (q : ℝ) * (2 * Real.pi))| ≤
        |mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i)| +
          |(x : ℝ) * (s * γ i * (2 : ℝ) ^ νY - (g : ℝ))| +
          |s * ψ i * (2 : ℝ) ^ ν - (p : ℝ)| +
          |(q : ℝ) * (s * (2 * Real.pi) * (2 : ℝ) ^ ν - (M : ℝ))| := by
      rw [hident]
      have hsub1 := abs_sub
        (mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i) +
          (x : ℝ) * (s * γ i * (2 : ℝ) ^ νY - (g : ℝ)) -
          (s * ψ i * (2 : ℝ) ^ ν - (p : ℝ)))
        ((q : ℝ) * (s * (2 * Real.pi) * (2 : ℝ) ^ ν - (M : ℝ)))
      have hsub2 := abs_sub
        (mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i) +
          (x : ℝ) * (s * γ i * (2 : ℝ) ^ νY - (g : ℝ)))
        (s * ψ i * (2 : ℝ) ^ ν - (p : ℝ))
      have hadd3 := abs_add_le
        (mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i))
        ((x : ℝ) * (s * γ i * (2 : ℝ) ^ νY - (g : ℝ)))
      linarith
    have hdg : |(x : ℝ) * (s * γ i * (2 : ℝ) ^ νY - (g : ℝ))| ≤ |(x : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_floor_le_one _)
    have hdp : |s * ψ i * (2 : ℝ) ^ ν - (p : ℝ)| ≤ 1 := abs_sub_floor_le_one _
    have hdM : |(q : ℝ) * (s * (2 * Real.pi) * (2 : ℝ) ^ ν - (M : ℝ))| ≤ |(q : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_floor_le_one _)
    linarith [hmod_le]
  calc s * |Real.centeredModTwoPi (γ i * mertensCandidateOrdinate ν νY x - ψ i)|
      = (s * (2 : ℝ) ^ ν *
          |Real.centeredModTwoPi (γ i * mertensCandidateOrdinate ν νY x - ψ i)|) /
          (2 : ℝ) ^ ν := by field_simp [h2ν_pos.ne']
    _ ≤ (|mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i)| +
          (1 + |(g : ℝ)| / (M : ℝ)) * |(x : ℝ)| + (3 / 2 + |(p : ℝ)| / (M : ℝ))) /
          (2 : ℝ) ^ ν := (div_le_div_iff_of_pos_right h2ν_pos).mpr hscaled
    _ = |mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i)| / (2 : ℝ) ^ ν +
          (1 + |(g : ℝ)| / (M : ℝ)) * (|(x : ℝ)| / (2 : ℝ) ^ ν) +
          (3 / 2 + |(p : ℝ)| / (M : ℝ)) / (2 : ℝ) ^ ν := by ring

/-- **Ball-bounded $\nu_t$ floor-discrepancy control**: when
$\|\mathrm{mertensCandidateDiffVec}(x)\| < K$ and
$M_i = \lfloor \sqrt{\alpha^*_i} (2\pi) 2^\nu \rfloor > 0$, the bound $|x| < K / 2^{\nu_t}$
suppresses the $x$-dependent floor-rounding discrepancy by $2^{-\nu_t}$, bounding
$\sqrt{\alpha^*_i} |\gamma_i y - \psi_i|_{2\pi}$ uniformly in terms of $|r_i| / 2^\nu$ and
$(K / 2^{\nu_t}) / 2^\nu$. -/
theorem sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le_of_norm_lt {N : ℕ}
    {αStar γ ψ : Fin N → ℝ} {ν νY : ℤ} {νT : ℕ} {x : ℤ} {K : ℝ}
    (hK : ‖mertensCandidateDiffVec αStar γ ψ ν νY νT x‖ < K) {i : Fin N}
    (hMi : 0 < ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋) :
    Real.sqrt (αStar i) *
        |Real.centeredModTwoPi (γ i * mertensCandidateOrdinate ν νY x - ψ i)| ≤
      |mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i)| / (2 : ℝ) ^ ν +
        (1 + |(⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ : ℝ)| /
            (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ)) *
          ((K / (2 : ℝ) ^ νT) / (2 : ℝ) ^ ν) +
        (3 / 2 + |(⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋ : ℝ)| /
            (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ)) / (2 : ℝ) ^ ν := by
  have hx_lt : |(x : ℝ)| < K / (2 : ℝ) ^ νT :=
    (lt_div_iff₀ (by positivity)).mpr (sum_centeredModZ_sq_lt_and_abs_mul_lt_of_norm_lt hK).2
  have hM_pos : (0 : ℝ) < (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ) := by
    exact_mod_cast hMi
  have hcoeff_nn : 0 ≤ 1 + |(⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ : ℝ)| /
      (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ) := by positivity
  have hx_div : |(x : ℝ)| / (2 : ℝ) ^ ν ≤ (K / (2 : ℝ) ^ νT) / (2 : ℝ) ^ ν :=
    div_le_div_of_nonneg_right hx_lt.le (by positivity)
  have hbase := sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le αStar γ ψ ν νY νT x hMi
  have hmid := mul_le_mul_of_nonneg_left hx_div hcoeff_nn
  linarith

/-! ### 3. Unbalanced First-Vector Coset Multiplicity and Global Lipschitz Stability -/

/-- **Unbalanced coset closed-ball containment**: for any target $t$, lattice point $u$, vector
$b_0 \in \mathbb{R}^{N+1}$, radius $R \in \mathbb{R}$, and shift $m \in \mathbb{Z}$, if
$\|t - u\| + |m| \cdot \|b_0\| \le R$, then $\|t - (u + m b_0)\| \le R$. -/
theorem mertensLattice_norm_sub_add_smul_le {N : ℕ}
    (u t b₀ : EuclideanSpace ℝ (Fin (N + 1))) (R : ℝ) (m : ℤ)
    (h : ‖t - u‖ + |(m : ℝ)| * ‖b₀‖ ≤ R) :
    ‖t - (u + (m : ℝ) • b₀)‖ ≤ R := by
  calc ‖t - (u + (m : ℝ) • b₀)‖ = ‖(t - u) - (m : ℝ) • b₀‖ := by abel_nf
    _ ≤ ‖t - u‖ + ‖(m : ℝ) • b₀‖ := norm_sub_le _ _
    _ = ‖t - u‖ + |(m : ℝ)| * ‖b₀‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ R := h

/-- Specialization of `mertensLattice_norm_sub_add_smul_le` to the short top-row vector
$\mathbf{b}_0 = \mathrm{mertensLatticeBasis}(\ldots, 0)$ of `mertensLattice`: every
integer shift $u + m \mathbf{b}_0$ satisfying $\|t - u\| + |m| \cdot \|\mathbf{b}_0\| \le R$ stays
both in `mertensLattice` and inside the closed ball of radius $R$ around $t$. -/
theorem mertensLattice_add_smul_first_mem_and_norm_le {N : ℕ} (αStar γ : Fin N → ℝ)
    (ν νY : ℤ) (νT : ℕ) {u : EuclideanSpace ℝ (Fin (N + 1))}
    (hu : u ∈ mertensLattice αStar γ ν νY νT) (t : EuclideanSpace ℝ (Fin (N + 1))) (R : ℝ)
    (m : ℤ) (h : ‖t - u‖ + |(m : ℝ)| * ‖mertensLatticeBasis αStar γ ν νY νT 0‖ ≤ R) :
    u + (m : ℝ) • mertensLatticeBasis αStar γ ν νY νT 0 ∈ mertensLattice αStar γ ν νY νT ∧
      ‖t - (u + (m : ℝ) • mertensLatticeBasis αStar γ ν νY νT 0)‖ ≤ R := by
  refine ⟨?_, mertensLattice_norm_sub_add_smul_le u t _ R m h⟩
  rw [Int.cast_smul_eq_zsmul]
  exact AddSubgroup.add_mem _ hu
    (AddSubgroup.zsmul_mem _ (mertensLatticeBasis_mem αStar γ ν νY νT 0) m)

/-- **Global Lipschitz continuity of `mertensGaussianSum`**: for all $T, k, y, z \in \mathbb{R}$,
$|h_{T,k}(y) - h_{T,k}(z)| \le (2 \sum_{0 < \gamma < T} \alpha^* \gamma) |y - z|$. -/
theorem abs_mertensGaussianSum_sub_le (T k y z : ℝ) :
    |mertensGaussianSum T k y - mertensGaussianSum T k z| ≤
      (2 * ∑ ρ ∈ riemannZetaUpperZerosFinset T, zetaZeroDampedAlpha k ρ * ρ.im) * |y - z| := by
  rw [mertensGaussianSum_def, mertensGaussianSum_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  have him_pos : 0 < ρ.im :=
    ((mem_riemannZetaUpperZerosBelow.mp (mem_riemannZetaUpperZerosFinset.mp hρ)).1).2.2.1
  rw [← mul_sub, abs_mul, abs_of_nonneg (zetaZeroDampedAlpha_nonneg k ρ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zetaZeroDampedAlpha_nonneg k ρ)
  calc |Real.cos (ρ.im * y - zetaZeroPsi ρ) - Real.cos (ρ.im * z - zetaZeroPsi ρ)|
      ≤ |(ρ.im * y - zetaZeroPsi ρ) - (ρ.im * z - zetaZeroPsi ρ)| := Real.abs_cos_sub_cos_le _ _
    _ = |ρ.im * (y - z)| := by congr 1; ring
    _ = ρ.im * |y - z| := by rw [abs_mul, abs_of_pos him_pos]

/-- Global Lipschitz stability of Pintz's sum `pintzSum` ($h_P$). -/
theorem abs_pintzSum_sub_le (y z : ℝ) :
    |pintzSum y - pintzSum z| ≤
      (2 * ∑ ρ ∈ riemannZetaUpperZerosFinset 14000,
        zetaZeroDampedAlpha (3 / (2 * 10 ^ 6)) ρ * ρ.im) * |y - z| := by
  rw [pintzSum_def, pintzSum_def]; exact abs_mertensGaussianSum_sub_le 14000 (3 / (2 * 10 ^ 6)) y z

/-- Global Lipschitz stability of Saouter–te Riele's sum `saouterTeRieleSum`
($h_{\mathrm{StR}}$). -/
theorem abs_saouterTeRieleSum_sub_le (y z : ℝ) :
    |saouterTeRieleSum y - saouterTeRieleSum z| ≤
      (2 * ∑ ρ ∈ riemannZetaUpperZerosFinset 74000,
        zetaZeroDampedAlpha (3 / 10 ^ 9) ρ * ρ.im) * |y - z| := by
  rw [saouterTeRieleSum_def, saouterTeRieleSum_def]
  exact abs_mertensGaussianSum_sub_le 74000 (3 / 10 ^ 9) y z

/-- Shifting the integer multiplier $x \mapsto x + m$ along the top-row $\mathbf{b}_0$-coset shifts
`pintzSum` at `mertensCandidateOrdinate ν νY` by at most
$L_P \cdot |m| \cdot 2^{\nu_y - \nu}$. -/
theorem abs_pintzSum_mertensCandidateOrdinate_add_sub_le (ν νY : ℤ) (x m : ℤ) :
    |pintzSum (mertensCandidateOrdinate ν νY (x + m)) -
        pintzSum (mertensCandidateOrdinate ν νY x)| ≤
      (2 * ∑ ρ ∈ riemannZetaUpperZerosFinset 14000,
        zetaZeroDampedAlpha (3 / (2 * 10 ^ 6)) ρ * ρ.im) *
        (|(m : ℝ)| * (2 : ℝ) ^ (νY - ν)) := by
  refine (abs_pintzSum_sub_le _ _).trans_eq ?_
  rw [mertensCandidateOrdinate_add, add_sub_cancel_left, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (νY - ν))]


/-! ### 4. Gaussian Heuristic Radius, Parameter Scaling Laws, and Intended-Domain Witnesses -/


/-- Gaussian heuristic enumeration radius
$K = \gamma_{\mathrm{param}} \sqrt{d / (2\pi e)} (\det L)^{1/d}$ in dimension $d$. -/
@[expose]
noncomputable def gaussianHeuristicRadius (d : ℕ) (γParam detL : ℝ) : ℝ :=
  γParam * Real.sqrt ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * detL ^ (1 / (d : ℝ))

/-- Definitional equality unfolding `gaussianHeuristicRadius`. -/
theorem gaussianHeuristicRadius_def (d : ℕ) (γParam detL : ℝ) :
    gaussianHeuristicRadius d γParam detL =
      γParam * Real.sqrt ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * detL ^ (1 / (d : ℝ)) := rfl

/-- Per-coordinate Gaussian heuristic entry scale ($d > 0$):
$K / \sqrt{d} = (\gamma_{\mathrm{param}} / \sqrt{2\pi e}) (\det L)^{1/d}$. -/
theorem gaussianHeuristicRadius_div_sqrt {d : ℕ} (hd : 0 < d) (γParam detL : ℝ) :
    gaussianHeuristicRadius d γParam detL / Real.sqrt (d : ℝ) =
      (γParam / Real.sqrt (2 * Real.pi * Real.exp 1)) * detL ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  rw [gaussianHeuristicRadius_def, Real.sqrt_div hd_pos.le]; field_simp [hsqrt_ne]

/-- Monotonicity of `gaussianHeuristicRadius` in `detL ≥ 0` for `γParam ≥ 0`. -/
theorem gaussianHeuristicRadius_mono_det (d : ℕ) {γParam : ℝ} (hγ : 0 ≤ γParam) {d₁ d₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hle : d₁ ≤ d₂) :
    gaussianHeuristicRadius d γParam d₁ ≤ gaussianHeuristicRadius d γParam d₂ := by
  rw [gaussianHeuristicRadius_def, gaussianHeuristicRadius_def]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd₁ hle (by positivity))
    (mul_nonneg hγ (Real.sqrt_nonneg _))

/-- Unfloored continuous determinant proxy
$2^{\nu_t} \prod_{i < N} (\sqrt{\alpha^*_i} (2\pi) 2^\nu)$ for `mertensLatticeMatrix`. -/
@[expose]
noncomputable def mertensRealDet {N : ℕ} (αStar : Fin N → ℝ) (ν : ℤ) (νT : ℕ) : ℝ :=
  (2 : ℝ) ^ νT * ∏ i : Fin N, (Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν)

/-- Definitional equality unfolding `mertensRealDet`. -/
theorem mertensRealDet_def {N : ℕ} (αStar : Fin N → ℝ) (ν : ℤ) (νT : ℕ) :
    mertensRealDet αStar ν νT =
      (2 : ℝ) ^ νT * ∏ i : Fin N, (Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν) := rfl

/-- `mertensRealDet` is always nonnegative. -/
theorem mertensRealDet_nonneg {N : ℕ} (αStar : Fin N → ℝ) (ν : ℤ) (νT : ℕ) :
    0 ≤ mertensRealDet αStar ν νT := by
  rw [mertensRealDet_def]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- When $\alpha^*_i > 0$ for all $i < N$, `mertensRealDet` is strictly positive. -/
theorem mertensRealDet_pos {N : ℕ} {αStar : Fin N → ℝ} (hα : ∀ i : Fin N, 0 < αStar i)
    (ν : ℤ) (νT : ℕ) : 0 < mertensRealDet αStar ν νT := by
  rw [mertensRealDet_def]
  refine mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ ?_)
  have hs : 0 < Real.sqrt (αStar i) := Real.sqrt_pos.mpr (hα i)
  positivity

/-- The absolute integer determinant of `mertensLatticeMatrix` never exceeds the unfloored
continuous determinant `mertensRealDet`. -/
theorem cast_abs_det_mertensLatticeMatrix_le_mertensRealDet {N : ℕ} (αStar γ : Fin N → ℝ)
    (ν νY : ℤ) (νT : ℕ) :
    ((|(mertensLatticeMatrix αStar γ ν νY νT).det| : ℤ) : ℝ) ≤
      mertensRealDet αStar ν νT := by
  have hdiag : ∀ i : Fin N, 0 ≤ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ := fun _ ↦
    Int.floor_nonneg.mpr (by positivity)
  rw [abs_det_mertensLatticeMatrix αStar γ ν νY νT hdiag, mertensRealDet_def]; push_cast
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ ↦ by exact_mod_cast hdiag i) fun _ _ ↦ Int.floor_le _)
    (by positivity)

/-- For $\gamma_{\mathrm{param}} \ge 0$, the Gaussian heuristic radius of
`mertensLatticeMatrix` is bounded above by that of `mertensRealDet`. -/
theorem gaussianHeuristicRadius_abs_det_le_mertensRealDet {N : ℕ} (αStar γ : Fin N → ℝ)
    (ν νY : ℤ) (νT : ℕ) {γParam : ℝ} (hγ : 0 ≤ γParam) :
    gaussianHeuristicRadius (N + 1) γParam
        ((|(mertensLatticeMatrix αStar γ ν νY νT).det| : ℤ) : ℝ) ≤
      gaussianHeuristicRadius (N + 1) γParam (mertensRealDet αStar ν νT) :=
  gaussianHeuristicRadius_mono_det (N + 1) hγ (by positivity)
    (cast_abs_det_mertensLatticeMatrix_le_mertensRealDet αStar γ ν νY νT)

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Exact $(N + 1)$-st root factorization of `mertensRealDet`:
$\mathrm{mertensRealDet}^{1/(N+1)} = 2^{\nu_t / (N+1)} \cdot 2^{N \nu / (N+1)} \cdot
\prod_{i < N} (\sqrt{\alpha^*_i} \cdot 2\pi)^{1/(N+1)}$. -/
theorem mertensRealDet_rpow_inv_succ {N : ℕ} (αStar : Fin N → ℝ) (ν : ℤ) (νT : ℕ) :
    (mertensRealDet αStar ν νT) ^ (1 / (N + 1 : ℝ)) =
      (2 : ℝ) ^ ((νT : ℝ) / (N + 1 : ℝ)) * (2 : ℝ) ^ ((N : ℝ) * (ν : ℝ) / (N + 1 : ℝ)) *
        ∏ i : Fin N, (Real.sqrt (αStar i) * (2 * Real.pi)) ^ (1 / (N + 1 : ℝ)) := by
  let e : ℝ := 1 / (N + 1 : ℝ)
  have hprod_split : (∏ i : Fin N, (Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν)) =
      ((2 : ℝ) ^ ν) ^ N * ∏ i : Fin N, (Real.sqrt (αStar i) * (2 * Real.pi)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have h1 : ((2 : ℝ) ^ νT : ℝ) ^ e = (2 : ℝ) ^ ((νT : ℝ) / (N + 1 : ℝ)) := by
    rw [← Real.rpow_natCast 2 νT, ← Real.rpow_mul two_pos.le]; congr 1; simp [e, div_eq_mul_inv]
  have h2 : (((2 : ℝ) ^ ν) ^ N) ^ e = (2 : ℝ) ^ ((N : ℝ) * (ν : ℝ) / (N + 1 : ℝ)) := by
    rw [← Real.rpow_intCast 2 ν, ← Real.rpow_natCast _ N, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul two_pos.le]
    congr 1; simp [e]; ring
  have hprod_nn : 0 ≤ ∏ i : Fin N, (Real.sqrt (αStar i) * (2 * Real.pi)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  rw [mertensRealDet_def, hprod_split,
    Real.mul_rpow (by positivity) (mul_nonneg (by positivity) hprod_nn),
    Real.mul_rpow (by positivity) hprod_nn,
    finset_prod_rpow_nonneg _ _ (fun _ _ ↦ by positivity)]
  change ((2 : ℝ) ^ νT) ^ e * ((((2 : ℝ) ^ ν) ^ N) ^ e *
    ∏ i : Fin N, (Real.sqrt (αStar i) * (2 * Real.pi)) ^ e) = _
  rw [h1, h2, mul_assoc]

/-- Dimensionless geometric-mean amplitude prefactor
$(2\pi e)^{-1/2} \prod_{i < N} (\sqrt{\alpha^*_i} \cdot 2\pi)^{1/(N+1)}$ in the Gaussian heuristic
entry scale. -/
@[expose]
noncomputable def gaussianHeuristicPrefactor {N : ℕ} (αStar : Fin N → ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
    ∏ i : Fin N, (Real.sqrt (αStar i) * (2 * Real.pi)) ^ (1 / (N + 1 : ℝ))

/-- Definitional equality unfolding `gaussianHeuristicPrefactor`. -/
theorem gaussianHeuristicPrefactor_def {N : ℕ} (αStar : Fin N → ℝ) :
    gaussianHeuristicPrefactor αStar =
      (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
        ∏ i : Fin N, (Real.sqrt (αStar i) * (2 * Real.pi)) ^ (1 / (N + 1 : ℝ)) := rfl

/-- Exact per-coordinate Gaussian heuristic entry scale at `mertensRealDet`:
$K / \sqrt{N + 1} = \gamma_{\mathrm{param}} \cdot \mathrm{Prefactor}(\alpha^*) \cdot
2^{\nu_t / (N+1)} \cdot 2^{N \nu / (N+1)}$. -/
theorem gaussianHeuristicRadius_mertensRealDet_div_sqrt {N : ℕ} (αStar : Fin N → ℝ)
    (ν : ℤ) (νT : ℕ) (γParam : ℝ) :
    gaussianHeuristicRadius (N + 1) γParam (mertensRealDet αStar ν νT) /
        Real.sqrt ((N + 1 : ℕ) : ℝ) =
      γParam * gaussianHeuristicPrefactor αStar *
        ((2 : ℝ) ^ ((νT : ℝ) / (N + 1 : ℝ)) * (2 : ℝ) ^ ((N : ℝ) * (ν : ℝ) / (N + 1 : ℝ))) := by
  rw [gaussianHeuristicRadius_div_sqrt (Nat.succ_pos N)]; push_cast
  rw [mertensRealDet_rpow_inv_succ, gaussianHeuristicPrefactor_def]; ring

/-- Dyadic exponent law for the weighted phase residual: dividing
$2^{\nu_t / (N+1)} 2^{N \nu / (N+1)}$ by $2^\nu$ yields $2^{-(\nu - \nu_t) / (N+1)}$. -/
theorem mertensRealDet_phase_exponent_eq (N : ℕ) (ν : ℤ) (νT : ℕ) :
    ((2 : ℝ) ^ ((νT : ℝ) / (N + 1 : ℝ)) * (2 : ℝ) ^ ((N : ℝ) * (ν : ℝ) / (N + 1 : ℝ))) /
        (2 : ℝ) ^ ν =
      (2 : ℝ) ^ (-((ν : ℝ) - (νT : ℝ)) / (N + 1 : ℝ)) := by
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_add two_pos, ← Real.rpow_intCast 2 ν, ← Real.rpow_sub two_pos]
  congr 1; field_simp [hN1]; ring

/-- Full Gaussian heuristic phase-residual scaling identity:
$(K / \sqrt{N + 1}) / 2^\nu = \gamma_{\mathrm{param}} \cdot \mathrm{Prefactor}(\alpha^*) \cdot
2^{-(\nu - \nu_t) / (N+1)}$. -/
theorem gaussianHeuristicRadius_phase_scale_eq {N : ℕ} (αStar : Fin N → ℝ) (ν : ℤ) (νT : ℕ)
    (γParam : ℝ) :
    (gaussianHeuristicRadius (N + 1) γParam (mertensRealDet αStar ν νT) /
        Real.sqrt ((N + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ ν =
      γParam * gaussianHeuristicPrefactor αStar *
        (2 : ℝ) ^ (-((ν : ℝ) - (νT : ℝ)) / (N + 1 : ℝ)) := by
  rw [gaussianHeuristicRadius_mertensRealDet_div_sqrt, mul_div_assoc,
    mertensRealDet_phase_exponent_eq]

/-- Dyadic exponent law for the candidate ordinate $y = x 2^{\nu_y - \nu}$:
$((2^{\nu_t / (N+1)} 2^{N \nu / (N+1)}) / 2^{\nu_t}) \cdot 2^{\nu_y - \nu} =
2^{\nu_y - \nu_t - (\nu - \nu_t) / (N+1)}$. -/
theorem mertensRealDet_ordinate_exponent_eq (N : ℕ) (ν νY : ℤ) (νT : ℕ) :
    (((2 : ℝ) ^ ((νT : ℝ) / (N + 1 : ℝ)) * (2 : ℝ) ^ ((N : ℝ) * (ν : ℝ) / (N + 1 : ℝ))) /
        (2 : ℝ) ^ νT) * (2 : ℝ) ^ (νY - ν) =
      (2 : ℝ) ^ ((νY : ℝ) - (νT : ℝ) - ((ν : ℝ) - (νT : ℝ)) / (N + 1 : ℝ)) := by
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_add two_pos, ← Real.rpow_natCast 2 νT, ← Real.rpow_sub two_pos,
    ← Real.rpow_intCast 2 (νY - ν), ← Real.rpow_add two_pos, Int.cast_sub]
  congr 1; field_simp [hN1]; ring

/-- Full Gaussian heuristic candidate-ordinate scaling identity:
$((K / \sqrt{N + 1}) / 2^{\nu_t}) \cdot 2^{\nu_y - \nu} =
\gamma_{\mathrm{param}} \cdot \mathrm{Prefactor}(\alpha^*) \cdot
2^{\nu_y - \nu_t - (\nu - \nu_t) / (N+1)}$. -/
theorem gaussianHeuristicRadius_ordinate_scale_eq {N : ℕ} (αStar : Fin N → ℝ) (ν νY : ℤ) (νT : ℕ)
    (γParam : ℝ) :
    ((gaussianHeuristicRadius (N + 1) γParam (mertensRealDet αStar ν νT) /
        Real.sqrt ((N + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ νT) * (2 : ℝ) ^ (νY - ν) =
      γParam * gaussianHeuristicPrefactor αStar *
        (2 : ℝ) ^ ((νY : ℝ) - (νT : ℝ) - ((ν : ℝ) - (νT : ℝ)) / (N + 1 : ℝ)) := by
  rw [gaussianHeuristicRadius_mertensRealDet_div_sqrt, mul_div_assoc, mul_assoc,
    mertensRealDet_ordinate_exponent_eq]

/-- Dyadic exponent law for the floor-rounding ratio $x / 2^\nu$:
$((2^{\nu_t / (N+1)} 2^{N \nu / (N+1)}) / 2^{\nu_t}) / 2^\nu =
2^{-\nu_t - (\nu - \nu_t) / (N+1)}$. -/
theorem mertensRealDet_floor_error_exponent_eq (N : ℕ) (ν : ℤ) (νT : ℕ) :
    (((2 : ℝ) ^ ((νT : ℝ) / (N + 1 : ℝ)) * (2 : ℝ) ^ ((N : ℝ) * (ν : ℝ) / (N + 1 : ℝ))) /
        (2 : ℝ) ^ νT) / (2 : ℝ) ^ ν =
      (2 : ℝ) ^ (-(νT : ℝ) - ((ν : ℝ) - (νT : ℝ)) / (N + 1 : ℝ)) := by
  have h0 := mertensRealDet_ordinate_exponent_eq N ν 0 νT
  rwa [zero_sub, zpow_neg, ← div_eq_mul_inv, Int.cast_zero, zero_sub] at h0

/-- Full Gaussian heuristic scaling identity for the $x / 2^\nu$ floor-rounding ratio:
$((K / \sqrt{N + 1}) / 2^{\nu_t}) / 2^\nu =
\gamma_{\mathrm{param}} \cdot \mathrm{Prefactor}(\alpha^*) \cdot
2^{-\nu_t - (\nu - \nu_t) / (N+1)}$. -/
theorem gaussianHeuristicRadius_floor_error_scale_eq {N : ℕ} (αStar : Fin N → ℝ) (ν : ℤ) (νT : ℕ)
    (γParam : ℝ) :
    ((gaussianHeuristicRadius (N + 1) γParam (mertensRealDet αStar ν νT) /
        Real.sqrt ((N + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ νT) / (2 : ℝ) ^ ν =
      γParam * gaussianHeuristicPrefactor αStar *
        (2 : ℝ) ^ (-(νT : ℝ) - ((ν : ℝ) - (νT : ℝ)) / (N + 1 : ℝ)) := by
  rw [gaussianHeuristicRadius_mertensRealDet_div_sqrt, mul_div_assoc, mul_div_assoc,
    mertensRealDet_floor_error_exponent_eq]

/-- Specialization of the centered-modulo phase-sum and $|x| 2^{\nu_t}$ bounds at the Gaussian
heuristic enumeration radius $K = \mathrm{gaussianHeuristicRadius}(N + 1, \gamma_{\mathrm{param}},
|\det L|)$. -/
theorem sum_centeredModZ_sq_lt_and_abs_mul_lt_gaussianHeuristicRadius {N : ℕ}
    {αStar γ ψ : Fin N → ℝ} {ν νY : ℤ} {νT : ℕ} {x : ℤ} {γParam : ℝ}
    (hK : ‖mertensCandidateDiffVec αStar γ ψ ν νY νT x‖ <
      gaussianHeuristicRadius (N + 1) γParam
        ((|(mertensLatticeMatrix αStar γ ν νY νT).det| : ℤ) : ℝ)) :
    ∑ i : Fin N,
        ((Int.centeredModZ ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋
          (x * ⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ -
            ⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋) : ℝ)) ^ 2 <
      (gaussianHeuristicRadius (N + 1) γParam
        ((|(mertensLatticeMatrix αStar γ ν νY νT).det| : ℤ) : ℝ)) ^ 2 ∧
    |(x : ℝ)| * (2 : ℝ) ^ νT <
      gaussianHeuristicRadius (N + 1) γParam
        ((|(mertensLatticeMatrix αStar γ ν νY νT).det| : ℤ) : ℝ) :=
  sum_centeredModZ_sq_lt_and_abs_mul_lt_of_norm_lt hK

/-- Specialization of the $\nu_t$ floor-discrepancy phase bound at the Gaussian heuristic radius
$K = \mathrm{gaussianHeuristicRadius}(N + 1, \gamma_{\mathrm{param}}, |\det L|)$, bounding the
$x$-dependent floor-rounding term directly via $2^{-\nu_t - (\nu - \nu_t)/(N+1)}$. -/
theorem sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le_gaussianHeuristicRadius {N : ℕ}
    {αStar γ ψ : Fin N → ℝ} {ν νY : ℤ} {νT : ℕ} {x : ℤ} {γParam : ℝ}
    (hγ : 0 ≤ γParam)
    (hK : ‖mertensCandidateDiffVec αStar γ ψ ν νY νT x‖ <
      gaussianHeuristicRadius (N + 1) γParam
        ((|(mertensLatticeMatrix αStar γ ν νY νT).det| : ℤ) : ℝ))
    {i : Fin N} (hMi : 0 < ⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋) :
    Real.sqrt (αStar i) *
        |Real.centeredModTwoPi (γ i * mertensCandidateOrdinate ν νY x - ψ i)| ≤
      |mertensCandidateDiffVec αStar γ ψ ν νY νT x (Fin.castSucc i)| / (2 : ℝ) ^ ν +
        (1 + |(⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ : ℝ)| /
            (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ)) *
          (Real.sqrt ((N + 1 : ℕ) : ℝ) *
            (γParam * gaussianHeuristicPrefactor αStar *
              (2 : ℝ) ^ (-(νT : ℝ) - ((ν : ℝ) - (νT : ℝ)) / (N + 1 : ℝ)))) +
        (3 / 2 + |(⌊Real.sqrt (αStar i) * ψ i * (2 : ℝ) ^ ν⌋ : ℝ)| /
            (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ)) / (2 : ℝ) ^ ν := by
  have hbase :=
    sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le_of_norm_lt hK hMi
  have hK_le :
      gaussianHeuristicRadius (N + 1) γParam
          ((|(mertensLatticeMatrix αStar γ ν νY νT).det| : ℤ) : ℝ) ≤
        gaussianHeuristicRadius (N + 1) γParam (mertensRealDet αStar ν νT) :=
    gaussianHeuristicRadius_abs_det_le_mertensRealDet αStar γ ν νY νT hγ
  have hsqrt_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hratio_eq :
      (gaussianHeuristicRadius (N + 1) γParam (mertensRealDet αStar ν νT) / (2 : ℝ) ^ νT) /
          (2 : ℝ) ^ ν =
        Real.sqrt ((N + 1 : ℕ) : ℝ) *
          (γParam * gaussianHeuristicPrefactor αStar *
            (2 : ℝ) ^ (-(νT : ℝ) - ((ν : ℝ) - (νT : ℝ)) / (N + 1 : ℝ))) := by
    rw [← gaussianHeuristicRadius_floor_error_scale_eq αStar ν νT γParam]
    field_simp [hsqrt_pos.ne']
  have hratio_le :
      (gaussianHeuristicRadius (N + 1) γParam
            ((|(mertensLatticeMatrix αStar γ ν νY νT).det| : ℤ) : ℝ) / (2 : ℝ) ^ νT) /
          (2 : ℝ) ^ ν ≤
        Real.sqrt ((N + 1 : ℕ) : ℝ) *
          (γParam * gaussianHeuristicPrefactor αStar *
            (2 : ℝ) ^ (-(νT : ℝ) - ((ν : ℝ) - (νT : ℝ)) / (N + 1 : ℝ))) := by
    rw [← hratio_eq]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hK_le (by positivity)) (by positivity)
  have hcoeff_nn : 0 ≤ 1 + |(⌊Real.sqrt (αStar i) * γ i * (2 : ℝ) ^ νY⌋ : ℝ)| /
      (⌊Real.sqrt (αStar i) * (2 * Real.pi) * (2 : ℝ) ^ ν⌋ : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hratio_le hcoeff_nn]

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Strictly decreasing positive weight profile $\alpha^*_i = 1 / (i + 1)$ at dimension $N = 120$,
modeling the descending ordering $\alpha^*_1 > \alpha^*_2 > \dots > 0$. -/
@[expose]
noncomputable def mertensLatticeAlphaWitness (i : Fin 120) : ℝ := 1 / ((i : ℝ) + 1)

/-- Definitional equality unfolding `mertensLatticeAlphaWitness`. -/
theorem mertensLatticeAlphaWitness_def (i : Fin 120) :
    mertensLatticeAlphaWitness i = 1 / ((i : ℝ) + 1) := rfl

/-- **Unconditional joint non-vacuity at $(N, \nu, \nu_y, \nu_t) = (120, 130, 100, 15)$**: for any
frequency and phase profiles $\gamma, \psi : \mathrm{Fin}\,120 \to \mathbb{R}$, the strictly
decreasing profile `mertensLatticeAlphaWitness` satisfies all lower-block positivity hypotheses,
spans a full-rank $(121)$-dimensional Euclidean lattice with strictly positive determinant, and
admits a nonzero multiplier $x \ne 0$ and lattice vector $u \in L$ simultaneously realizing the
centered-modulo difference identity and the strict phase-sum and $|x| \cdot 2^{15} < K$ bounds. -/
theorem mertensLattice_intended_domain_witness_120 (γ ψ : Fin 120 → ℝ) :
    StrictAnti mertensLatticeAlphaWitness ∧
      (∀ i : Fin 120,
        0 < ⌊Real.sqrt (mertensLatticeAlphaWitness i) * (2 * Real.pi) * (2 : ℝ) ^ (130 : ℤ)⌋) ∧
      LinearIndependent ℝ
        (mertensLatticeBasis mertensLatticeAlphaWitness γ 130 100 15) ∧
      0 < |(mertensLatticeMatrix mertensLatticeAlphaWitness γ 130 100 15).det| ∧
      ∃ (x : ℤ) (K : ℝ) (u : EuclideanSpace ℝ (Fin 121)),
        x ≠ 0 ∧ 0 < K ∧
          u ∈ mertensLattice mertensLatticeAlphaWitness γ 130 100 15 ∧
          u (Fin.last 120) = (x * (2 : ℤ) ^ 15 : ℝ) ∧
          u - mertensPosTarget mertensLatticeAlphaWitness ψ 130 =
            mertensCandidateDiffVec mertensLatticeAlphaWitness γ ψ 130 100 15 x ∧
          (∑ i : Fin 120,
            ((Int.centeredModZ
              ⌊Real.sqrt (mertensLatticeAlphaWitness i) * (2 * Real.pi) * (2 : ℝ) ^ (130 : ℤ)⌋
              (x * ⌊Real.sqrt (mertensLatticeAlphaWitness i) * γ i * (2 : ℝ) ^ (100 : ℤ)⌋ -
                ⌊Real.sqrt (mertensLatticeAlphaWitness i) * ψ i * (2 : ℝ) ^ (130 : ℤ)⌋) : ℝ)) ^ 2 <
              K ^ 2) ∧
          |(x : ℝ)| * (2 : ℝ) ^ 15 < K := by
  have hanti : StrictAnti mertensLatticeAlphaWitness := fun i j hij ↦ by
    rw [mertensLatticeAlphaWitness_def, mertensLatticeAlphaWitness_def]
    have hij_r : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hdiag : ∀ i : Fin 120,
      0 < ⌊Real.sqrt (mertensLatticeAlphaWitness i) * (2 * Real.pi) * (2 : ℝ) ^ (130 : ℤ)⌋ :=
    fun i ↦ by
    refine Int.floor_pos.mpr ?_
    have hi_le : (i : ℝ) + 1 ≤ 121 := by
      have hi_r : (i : ℝ) ≤ 120 := by exact_mod_cast i.isLt.le
      linarith
    have hsqrt_ge : (1 / 11 : ℝ) ≤ Real.sqrt (mertensLatticeAlphaWitness i) := by
      have h11 : (1 / 11 : ℝ) = Real.sqrt (1 / 121) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (121 : ℝ) = 11 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [mertensLatticeAlphaWitness_def, h11]
      exact Real.sqrt_le_sqrt
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1) hi_le)
    have h2pow : (16 : ℝ) ≤ (2 : ℝ) ^ (130 : ℤ) :=
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ (130 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (4 : ℤ) ≤ 130)
    have h2pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc (1 : ℝ) ≤ (1 / 11) * 4 * 16 := by norm_num
      _ ≤ Real.sqrt (mertensLatticeAlphaWitness i) * (2 * Real.pi) * (2 : ℝ) ^ (130 : ℤ) :=
        mul_le_mul (mul_le_mul hsqrt_ge h2pi (by norm_num) (Real.sqrt_nonneg _))
          h2pow (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) Real.two_pi_pos.le)
  let v1 := mertensCandidateDiffVec mertensLatticeAlphaWitness γ ψ 130 100 15 1
  let K : ℝ := ‖v1‖ + 1
  have hlt_K : ‖v1‖ < K := lt_add_one ‖v1‖
  obtain ⟨u, hu, hlast, hsub⟩ :=
    exists_mem_mertensLattice_sub_eq_mertensCandidateDiffVec
      mertensLatticeAlphaWitness γ ψ 130 100 15 1
  obtain ⟨hsum_lt, hx_lt⟩ := sum_centeredModZ_sq_lt_and_abs_mul_lt_of_norm_lt hlt_K
  exact ⟨hanti, hdiag, linearIndependent_mertensLatticeBasis γ 100 15 hdiag,
    abs_det_mertensLatticeMatrix_pos γ 100 15 hdiag, 1, K, u, one_ne_zero,
    (norm_nonneg _).trans_lt hlt_K, hu, hlast, hsub, hsum_lt, hx_lt⟩

/-- **Conditional zeta-zero intended-domain non-vacuity under `MertensConjecture`**: when
`MertensConjecture` holds (so all nontrivial zeta zeros are simple), for every dimension
$N \in \mathbb{N}$ and Gaussian damping $k \in \mathbb{R}$, the enumerated critical-line zeros
$\rho_i = \mathrm{riemannZetaCriticalLineZero}\,i$ satisfy strict lower-block positivity and
$\mathbb{R}$-linear independence of `mertensLatticeBasis` for all sufficiently large precision
exponents $\nu \ge \nu_0$. -/
theorem exists_linearIndependent_mertensLatticeBasis_zeta_of_mertensConjecture
    (hM : PaperLib.ArithmeticFunction.MertensConjecture) (N : ℕ) (k : ℝ) :
    ∃ ν₀ : ℤ, ∀ ⦃ν : ℤ⦄, ν₀ ≤ ν → ∀ (νY : ℤ) (νT : ℕ),
      (∀ i : Fin N,
        0 < ⌊Real.sqrt
            (ArithmeticFunction.zetaZeroDampedAlpha k (riemannZetaCriticalLineZero i)) *
            (2 * Real.pi) * (2 : ℝ) ^ ν⌋) ∧
        LinearIndependent ℝ
          (mertensLatticeBasis
            (fun i : Fin N ↦
              ArithmeticFunction.zetaZeroDampedAlpha k (riemannZetaCriticalLineZero i))
            (fun i : Fin N ↦
              ArithmeticFunction.zetaZeroOrdinate (riemannZetaCriticalLineZero i))
            ν νY νT) := by
  have hpos_each : ∀ i : Fin N,
      0 < Real.sqrt (ArithmeticFunction.zetaZeroDampedAlpha k (riemannZetaCriticalLineZero i)) *
        (2 * Real.pi) := fun i ↦ by
    obtain ⟨hre0, hre1, _, hζ⟩ := ArithmeticFunction.mem_riemannZetaUpperZeros.mp
      (ArithmeticFunction.riemannZetaCriticalLineZero_mem_riemannZetaUpperZeros i)
    have hderiv_ne : deriv riemannZeta (riemannZetaCriticalLineZero i) ≠ 0 :=
      ArithmeticFunction.MertensConjecture.deriv_riemannZeta_ne_zero hM hre0 hre1 hζ
    have hρ_ne : riemannZetaCriticalLineZero i ≠ 0 := fun h0 ↦ by simp [h0] at hre0
    have hα_pos : 0 < ArithmeticFunction.zetaZeroAlpha (riemannZetaCriticalLineZero i) := by
      rw [ArithmeticFunction.zetaZeroAlpha_def]
      exact inv_pos.mpr (norm_pos_iff.mpr (mul_ne_zero hρ_ne hderiv_ne))
    have hdamped_pos :
        0 < ArithmeticFunction.zetaZeroDampedAlpha k (riemannZetaCriticalLineZero i) := by
      rw [ArithmeticFunction.zetaZeroDampedAlpha_def]; exact mul_pos hα_pos (Real.exp_pos _)
    exact mul_pos (Real.sqrt_pos.mpr hdamped_pos) Real.two_pi_pos
  have hex_i : ∀ i : Fin N, ∃ m : ℕ,
      1 ≤ Real.sqrt (ArithmeticFunction.zetaZeroDampedAlpha k (riemannZetaCriticalLineZero i)) *
        (2 * Real.pi) * (2 : ℝ) ^ m := fun i ↦ by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
      (1 / (Real.sqrt (ArithmeticFunction.zetaZeroDampedAlpha k (riemannZetaCriticalLineZero i)) *
        (2 * Real.pi))) (by norm_num : (1 : ℝ) < 2)
    exact ⟨m, ((div_lt_iff₀ (hpos_each i)).mp hm).le.trans_eq (mul_comm _ _)⟩
  choose m hm using hex_i
  refine ⟨((Finset.univ.sup m : ℕ) : ℤ), fun ν hν νY νT ↦ ?_⟩
  have hdiag : ∀ i : Fin N,
      0 < ⌊Real.sqrt (ArithmeticFunction.zetaZeroDampedAlpha k (riemannZetaCriticalLineZero i)) *
        (2 * Real.pi) * (2 : ℝ) ^ ν⌋ := fun i ↦ by
    refine Int.floor_pos.mpr ?_
    have hmi : (m i : ℤ) ≤ ν := le_trans (by exact_mod_cast Finset.le_sup (Finset.mem_univ i)) hν
    have hpow : (2 : ℝ) ^ m i ≤ (2 : ℝ) ^ ν := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmi
    exact (hm i).trans (mul_le_mul_of_nonneg_left hpow (hpos_each i).le)
  exact ⟨hdiag, linearIndependent_mertensLatticeBasis _ νY νT hdiag⟩

end Papers.arxiv_2502_21021
