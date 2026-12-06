module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quincy Huhn, Jean C. Ragusa, Youngsoo Choi, "Offline Maximizing Minimally Invasive Proper
Orthogonal Decomposition for Reduced Order Modeling of $S_n$ Radiation Transport", arXiv:2512.13963
(2025-12-15), https://arxiv.org/abs/2512.13963v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.ModelReduction.ReducedBasisProjection
public import PaperLib.NumericalAnalysis.ModelReduction.ShiftedPod
public import Papers.arxiv_2512_13963.Defs
public import Papers.arxiv_2512_13963.NeutronTransportFOM

import Mathlib.Tactic.Linter.Style

/-!
# Petrov–Galerkin Projection ROM, SVD POD Basis, and $(r + 1)$-Sweep Assembly

Formalizes Section 2.2 of `main.tex` (`arXiv:2512.13963v1`):
1. **Projection ROM properties & `ReducedBasis` bridges (Eq. (4))**: symmetry and zero-RHS
   identities (`projReducedRhs_zero`, `pgReducedMatrix_isSymm`, `pgReducedRhs_zero`) and bridges
   to `ReducedBasisProjection` for both Galerkin (`galerkinReducedMatrix_eq_reducedBasis`,
   `solvesProjectionRom_galerkin_iff_reducedBasis`) and Petrov–Galerkin
   (`pgReducedMatrix_eq_reducedBasis`, `pgReducedRhs_eq_reducedBasis`,
   `solvesProjectionRom_pg_iff_reducedBasis`, `existsUnique_solvesProjectionRom_pg`).
2. **POD basis extraction & SVD energy capture (Eq. (5))**: `podBasisMatrix`,
   `podBasisMatrix_isOrthonormalCols`, `svdInfoRetained`, `svdInfoRetained_full_eq_one`,
   `exists_min_svdInfoRetained_ge`, `one_sub_svdInfoRetained_eq_frobenius_div`,
   `sum_norm_podBasis_proj_sub_sq`, `relativeDiscreteKolmogorovWidth_le_of_svdInfoRetained`, and the
   Eq. (5) denominator indexing witness (`printedInfoRetained`,
   `svdInfoRetained_eq_printedInfoRetained_succ`, `exists_printedInfoRetained_gt_one_witness`).
3. **Petrov–Galerkin SPD, least-squares optimality & stability**: `pgReducedMatrix_posSemidef`,
   `pgReducedMatrix_posDef`, `pgReducedMatrix_spectralCond_le`,
   `solvesProjectionRom_pg_iff_isLeastSquaresSol`, `norm_mul_pg_sub_le`,
   `norm_sub_pg_le_l2CondNumber_mul`, and `galerkin_singular_pg_posDef_fin_two`.
4. **Minimally Invasive POD $(r + 1)$-sweep assembly**: general matrix-free sweep assembly
   (`miPodSweepFamilyWith`, `pgReducedMatrix_and_rhs_of_miPodSweepFamilyWith`), $S_N$ / multigroup /
   Discontinuous Galerkin block-sweep specialization (`pgReducedMatrix_and_rhs_of_dgSweep`), and
   lower-triangular `forwardSweep` specialization (`miPodSweepFamily`,
   `eliminatedMatrix_mul_col_of_miPodSweepFamily`, `eliminatedRhs_eq_of_miPodSweepFamily`,
   `pgReducedMatrix_and_rhs_of_miPodSweepFamily`).

## Formalization Notes

- Section 2.2, Eq. (5) (`main.tex:106-109` in `arXiv:2512.13963v1`): line 106 defines
  $X = [x_0, x_1, \dots, x_{N_s}]$ ($N_s + 1$ columns), while Eq. (5) writes the denominator sum
  over $i = 1, \dots, N_s$ rather than $N_s + 1$ (or $\min(N_h, N_s + 1)$), witnessed on $X = I_2$
  ($N_s = 1$) by `exists_printedInfoRetained_gt_one_witness` and formalized via `svdInfoRetained`.
-/

public section

namespace Papers.arxiv_2512_13963

open PaperLib
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator BigOperators

/-! ### 1. Projection-Based ROM Properties & Bridges to `ReducedBasisProjection` -/

section ProjectionRom

variable {n r : ℕ}

/-- Zero right-hand side property for `projReducedRhs`. -/
@[simp, grind =]
theorem projReducedRhs_zero (W : Matrix (Fin n) (Fin r) ℝ) : projReducedRhs W 0 = 0 := by
  simp [projReducedRhs_def]

/-- Symmetry of the Petrov–Galerkin reduced matrix `pgReducedMatrix A U`. -/
@[simp, grind =]
theorem pgReducedMatrix_isSymm (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) :
    (pgReducedMatrix A U)ᵀ = pgReducedMatrix A U := by
  rw [pgReducedMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Zero right-hand side property for `pgReducedRhs`. -/
@[simp, grind =]
theorem pgReducedRhs_zero (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) :
    pgReducedRhs A U 0 = 0 := by
  simp [pgReducedRhs_def]

/-- Bridge equating `galerkinReducedMatrix A U` with `ReducedBasis.galerkinMatrix A U`. -/
theorem galerkinReducedMatrix_eq_reducedBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    galerkinReducedMatrix A U = ReducedBasis.galerkinMatrix A U := by
  rw [galerkinReducedMatrix_def, ReducedBasis.galerkinMatrix_def]

/-- Bridge equating `pgReducedMatrix A U` with `ReducedBasis.petrovGalerkinMatrix A U`. -/
theorem pgReducedMatrix_eq_reducedBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    pgReducedMatrix A U = ReducedBasis.petrovGalerkinMatrix A U := by
  rw [pgReducedMatrix_def, ReducedBasis.petrovGalerkinMatrix_def]

/-- Bridge equating `(pgReducedRhs A U b).ofLp` with
`ReducedBasis.petrovGalerkinRhs A b.ofLp U`. -/
theorem pgReducedRhs_eq_reducedBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    (pgReducedRhs A U b).ofLp = ReducedBasis.petrovGalerkinRhs A b.ofLp U := by
  rw [pgReducedRhs_def, ReducedBasis.petrovGalerkinRhs_def, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- Bridge equating `SolvesProjectionRom U A U b c` with
`ReducedBasis.IsGalerkinReducedSol A b.ofLp U c.ofLp`. -/
theorem solvesProjectionRom_galerkin_iff_reducedBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin r)) :
    SolvesProjectionRom U A U b c ↔
      ReducedBasis.IsGalerkinReducedSol A b.ofLp U c.ofLp := by
  rw [solvesProjectionRom_iff, ReducedBasis.isGalerkinReducedSol_iff,
    ReducedBasis.galerkinMatrix_def, ReducedBasis.galerkinRhs_def,
    ← (WithLp.ofLp_injective 2).eq_iff]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- Bridge equating `SolvesProjectionRom (A * U) A U b c` with
`ReducedBasis.IsPetrovGalerkinReducedSol A b.ofLp U c.ofLp`. -/
theorem solvesProjectionRom_pg_iff_reducedBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin r)) :
    SolvesProjectionRom (A * U) A U b c ↔
      ReducedBasis.IsPetrovGalerkinReducedSol A b.ofLp U c.ofLp := by
  rw [solvesProjectionRom_iff, ReducedBasis.isPetrovGalerkinReducedSol_iff,
    ReducedBasis.petrovGalerkinMatrix_def, ReducedBasis.petrovGalerkinRhs_def,
    ← (WithLp.ofLp_injective 2).eq_iff]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mul_assoc]

/-- Whenever $A$ is invertible (`IsUnit A`) and $U$ has orthonormal columns, there exists a
unique solution $c \in \mathbb{R}^r$ to the Petrov–Galerkin ROM $(AU)^T (AU) c = (AU)^T b$. -/
theorem existsUnique_solvesProjectionRom_pg {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∃! c : EuclideanSpace ℝ (Fin r), SolvesProjectionRom (A * U) A U b c := by
  obtain ⟨v, hv, huniq⟩ :=
    ReducedBasis.existsUnique_isPetrovGalerkinReducedSol hA b.ofLp hU.mulVec_injective
  exact ⟨WithLp.toLp 2 v, (solvesProjectionRom_pg_iff_reducedBasis A U b _).mpr hv,
    fun c hc ↦ (WithLp.ofLp_injective 2)
      (huniq c.ofLp ((solvesProjectionRom_pg_iff_reducedBasis A U b c).mp hc))⟩

end ProjectionRom

/-! ### 2. Truncated POD Left-Singular Basis and SVD Retained Energy Ratio -/

section SnapshotSVD

/-- Rank-$r$ Proper Orthogonal Decomposition (POD) trial basis matrix
$U_r \in \mathbb{R}^{N_h \times r}$ extracted as the first $r$ ordered left singular vectors of an
$N_h \times (N_s + 1)$ snapshot matrix $X = U \Lambda V^T$. -/
@[nolint defsWithUnderscore]
noncomputable def podBasisMatrix {Nh Ns : ℕ}
    (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) (r : ℕ) (hr : r ≤ min Nh (Ns + 1)) :
    Matrix (Fin Nh) (Fin r) ℝ :=
  (Matrix.canonicalThinSVD X).U.submatrix id (Fin.castLE hr)

/-- Definitional formula for `podBasisMatrix`. -/
theorem podBasisMatrix_def {Nh Ns : ℕ}
    (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) (r : ℕ) (hr : r ≤ min Nh (Ns + 1)) :
    podBasisMatrix X r hr = (Matrix.canonicalThinSVD X).U.submatrix id (Fin.castLE hr) := by rfl

/-- Entrywise evaluation of `podBasisMatrix`. -/
@[simp, grind =]
theorem podBasisMatrix_apply {Nh Ns : ℕ}
    (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) (r : ℕ) (hr : r ≤ min Nh (Ns + 1))
    (i : Fin Nh) (j : Fin r) :
    podBasisMatrix X r hr i j = (Matrix.canonicalThinSVD X).U i (Fin.castLE hr j) := by rfl

/-- The truncated POD left-singular basis `podBasisMatrix X r hr` has orthonormal columns
($U_r^T U_r = I_r$). -/
theorem podBasisMatrix_isOrthonormalCols {Nh Ns : ℕ}
    (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) (r : ℕ) (hr : r ≤ min Nh (Ns + 1)) :
    (podBasisMatrix X r hr).IsOrthonormalCols := by
  have hgram : (Matrix.canonicalThinSVD X).Uᵀ * (Matrix.canonicalThinSVD X).U = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.isOrderedThinSVD_canonicalThinSVD X).1.1
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab : ((Matrix.canonicalThinSVD X).Uᵀ * (Matrix.canonicalThinSVD X).U)
      (Fin.castLE hr a) (Fin.castLE hr b) =
      (1 : Matrix (Fin (min Nh (Ns + 1))) (Fin (min Nh (Ns + 1))) ℝ)
        (Fin.castLE hr a) (Fin.castLE hr b) := congrFun (congrFun hgram _) _
  simp only [podBasisMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using hab

/-- Repaired SVD retained information ratio for an $(N_s + 1)$-column snapshot matrix
$X = [x_0, \dots, x_{N_s}]$:
$$I(r) = \frac{\sum_{j < r} \sigma_j(X)^2}{\sum_{j < \min(N_h, N_s + 1)} \sigma_j(X)^2}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def svdInfoRetained {Nh Ns : ℕ}
    (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) (r : ℕ) : ℝ :=
  ReducedOrder.podEnergyRatio
    (fun j : Fin (min Nh (Ns + 1)) ↦ (Matrix.toEuclideanLin X).singularValues j ^ 2) r

/-- Definitional formula for `svdInfoRetained`. -/
theorem svdInfoRetained_def {Nh Ns : ℕ}
    (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) (r : ℕ) :
    svdInfoRetained X r =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (min Nh (Ns + 1)) ↦ (j : ℕ) < r),
          (Matrix.toEuclideanLin X).singularValues j ^ 2) /
        (∑ j : Fin (min Nh (Ns + 1)), (Matrix.toEuclideanLin X).singularValues j ^ 2) := by
  rw [svdInfoRetained, ReducedOrder.podEnergyRatio_def, ReducedOrder.podCapturedEnergy_def,
    ReducedOrder.podTotalEnergy_def]

/-- Exact identification of `svdInfoRetained` with `ReducedOrder.podEnergyRatio` on the squared
ordered singular values of `X`. -/
theorem svdInfoRetained_eq_podEnergyRatio {Nh Ns : ℕ}
    (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) (r : ℕ) :
    svdInfoRetained X r =
      ReducedOrder.podEnergyRatio
        (fun j : Fin (min Nh (Ns + 1)) ↦ (Matrix.toEuclideanLin X).singularValues j ^ 2) r := by
  rfl

/-- Retaining zero modes captures zero SVD information. -/
@[simp, grind =]
theorem svdInfoRetained_zero {Nh Ns : ℕ} (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) :
    svdInfoRetained X 0 = 0 := by
  simp [svdInfoRetained_eq_podEnergyRatio]

/-- Exact sum of squared singular values equals the squared Frobenius norm $\lVert X \rVert_F^2$. -/
theorem sum_sq_singularValues_eq_frobenius_sq {Nh Ns : ℕ}
    (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) :
    let : NormedAddCommGroup (Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) :=
      Matrix.frobeniusNormedAddCommGroup
    ∑ j : Fin (min Nh (Ns + 1)), (Matrix.toEuclideanLin X).singularValues j ^ 2 = ‖X‖ ^ 2 := by
  intro _
  have h := X.frobenius_norm_sub_truncatedSVD_sq 0
  rw [Matrix.truncatedSVD_zero, sub_zero,
    Finset.filter_true_of_mem (fun _ _ ↦ Nat.zero_le _)] at h
  have hcard : min (Fintype.card (Fin (Ns + 1))) (Fintype.card (Fin Nh)) = min Nh (Ns + 1) := by
    simp [min_comm]
  rw [h]
  exact Fintype.sum_equiv (finCongr hcard.symm) _ _ fun _ ↦ rfl

private lemma sum_sq_singularValues_pos_of_ne_zero {Nh Ns : ℕ}
    {X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ} (hX : X ≠ 0) :
    0 < ∑ j : Fin (min Nh (Ns + 1)), (Matrix.toEuclideanLin X).singularValues j ^ 2 := by
  let : NormedAddCommGroup (Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup
  rw [sum_sq_singularValues_eq_frobenius_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hX)

private lemma snapshotMatrix_ne_zero {Nh Ns : ℕ}
    {snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin Nh)} (hsnaps : ∃ k, snaps k ≠ 0) :
    ReducedOrder.snapshotMatrix snaps ≠ 0 := by
  obtain ⟨k, hk⟩ := hsnaps
  intro h0
  apply hk
  ext i
  simpa [ReducedOrder.snapshotMatrix_apply] using congrFun (congrFun h0 i) k

/-- For any nonzero snapshot matrix `X ≠ 0`, `svdInfoRetained X r` is nonnegative. -/
theorem svdInfoRetained_nonneg {Nh Ns : ℕ}
    {X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ} (hX : X ≠ 0) (r : ℕ) :
    0 ≤ svdInfoRetained X r := by
  rw [svdInfoRetained_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sum_sq_singularValues_pos_of_ne_zero hX).le

/-- For any nonzero snapshot matrix `X ≠ 0`, `svdInfoRetained X r` never exceeds $1$. -/
theorem svdInfoRetained_le_one {Nh Ns : ℕ}
    {X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ} (hX : X ≠ 0) (r : ℕ) :
    svdInfoRetained X r ≤ 1 := by
  rw [svdInfoRetained_def]
  exact (div_le_one (sum_sq_singularValues_pos_of_ne_zero hX)).mpr
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)

/-- For any nonzero snapshot matrix `X ≠ 0`, `svdInfoRetained X` is monotone in `r`. -/
theorem svdInfoRetained_mono {Nh Ns : ℕ}
    {X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ} (hX : X ≠ 0) :
    Monotone (svdInfoRetained X) := fun _ _ hr ↦ by
  rw [svdInfoRetained_def, svdInfoRetained_def]
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ sq_nonneg _)
    (sum_sq_singularValues_pos_of_ne_zero hX).le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj hr

/-- At full rank $r \ge \min(N_h, N_s + 1)$, a nonzero snapshot matrix retains $I(r) = 1$. -/
theorem svdInfoRetained_full_eq_one {Nh Ns r : ℕ}
    {X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ} (hX : X ≠ 0) (hr : min Nh (Ns + 1) ≤ r) :
    svdInfoRetained X r = 1 := by
  rw [svdInfoRetained_def, Finset.filter_true_of_mem (fun j _ ↦ lt_of_lt_of_le j.isLt hr)]
  exact div_self (sum_sq_singularValues_pos_of_ne_zero hX).ne'

/-- **Minimal threshold rank selection**: for any nonzero snapshot matrix `X ≠ 0` and target
information threshold `τ ≤ 1`, there exists a minimal rank `r ≤ min Nh (Ns + 1)` such that
`τ ≤ svdInfoRetained X r` and every smaller rank `k < r` satisfies `svdInfoRetained X k < τ`. -/
theorem exists_min_svdInfoRetained_ge {Nh Ns : ℕ}
    {X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ} (hX : X ≠ 0) {τ : ℝ} (hτ : τ ≤ 1) :
    ∃ r : ℕ, r ≤ min Nh (Ns + 1) ∧ τ ≤ svdInfoRetained X r ∧
      ∀ k : ℕ, k < r → svdInfoRetained X k < τ := by
  classical
  have hfull : τ ≤ svdInfoRetained X (min Nh (Ns + 1)) := by
    rw [svdInfoRetained_full_eq_one hX le_rfl]
    exact hτ
  have hex : ∃ r : ℕ, τ ≤ svdInfoRetained X r := ⟨min Nh (Ns + 1), hfull⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hfull, Nat.find_spec hex,
    fun k hk ↦ not_le.mp (Nat.find_min hex hk)⟩

/-- Exact complementarity between `svdInfoRetained X r` and the Eckart–Young relative Frobenius
truncation error $\lVert X - X_r \rVert_F^2 / \lVert X \rVert_F^2$. -/
theorem one_sub_svdInfoRetained_eq_frobenius_div {Nh Ns : ℕ}
    {X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ} (hX : X ≠ 0) (r : ℕ) :
    let : NormedAddCommGroup (Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) :=
      Matrix.frobeniusNormedAddCommGroup
    1 - svdInfoRetained X r = ‖X - X.truncatedSVD r‖ ^ 2 / ‖X‖ ^ 2 := by
  intro _
  have hden : 0 < ‖X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hX)
  have hcard : min (Fintype.card (Fin (Ns + 1))) (Fintype.card (Fin Nh)) = min Nh (Ns + 1) := by
    simp [min_comm]
  have htail' : ‖X - X.truncatedSVD r‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min Nh (Ns + 1)) ↦ r ≤ (j : ℕ)),
        (Matrix.toEuclideanLin X).singularValues j ^ 2 := by
    rw [X.frobenius_norm_sub_truncatedSVD_sq r]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard j)
      (fun j hj ↦ by simpa [Finset.mem_filter] using hj)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨Fin.cast hcard.symm j, by simpa [Finset.mem_filter] using hj, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (min Nh (Ns + 1)) ↦ (j : ℕ) < r)
    (fun j ↦ (Matrix.toEuclideanLin X).singularValues j ^ 2)
  simp only [not_lt] at hpart
  rw [sum_sq_singularValues_eq_frobenius_sq X] at hpart
  rw [svdInfoRetained_def, sum_sq_singularValues_eq_frobenius_sq X, htail', one_sub_div hden.ne']
  congr 1; linarith

/-- **POD basis projection residual identity**: projecting the training snapshots
`snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin Nh)` onto the rank-$r$ left-singular POD basis
`U_r = podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr` leaves total squared Euclidean
error equal to `(1 - svdInfoRetained X r) * ∑ k, ‖snaps k‖ ^ 2`. -/
theorem sum_norm_podBasis_proj_sub_sq {Nh Ns : ℕ}
    {snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin Nh)}
    (hsnaps : ∃ k, snaps k ≠ 0) (r : ℕ) (hr : r ≤ min Nh (Ns + 1)) :
    let X := ReducedOrder.snapshotMatrix snaps
    let Ur := podBasisMatrix X r hr
    ∑ k : Fin (Ns + 1),
        ‖Ur.toEuclideanLin (Urᵀ.toEuclideanLin (snaps k)) - snaps k‖ ^ 2 =
      (1 - svdInfoRetained X r) * ∑ k : Fin (Ns + 1), ‖snaps k‖ ^ 2 := by
  intro X Ur
  let D := Matrix.canonicalThinSVD X
  have hD : D.IsOrderedThinSVD X := Matrix.isOrderedThinSVD_canonicalThinSVD X
  let ind : Fin (min Nh (Ns + 1)) → ℝ := fun j ↦ if (j : ℕ) < r then 1 else 0
  let sTail : Fin (min Nh (Ns + 1)) → ℝ := fun j ↦ if (j : ℕ) < r then 0 else D.s j
  let Dtail : Matrix.CompactSVD Nh (Ns + 1) (min Nh (Ns + 1)) := ⟨D.U, sTail, D.V⟩
  have hUrUt_U : (Ur * Urᵀ) * D.U = D.U * Matrix.diagonal ind := by
    have hcol : Urᵀ * D.U = Matrix.of (fun (a : Fin r) (j : Fin (min Nh (Ns + 1))) ↦
        if (a : ℕ) = (j : ℕ) then (1 : ℝ) else 0) := by
      ext a j
      have hdot := hD.1.dotProduct_col_U (Fin.castLE hr a) j
      simp only [Ur, podBasisMatrix_def, D, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      simpa only [dotProduct, Fin.ext_iff, Fin.val_castLE] using hdot
    rw [Matrix.mul_assoc, hcol]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [Ur, podBasisMatrix_def, D, Matrix.submatrix_apply, id_eq, Matrix.of_apply, ind]
    by_cases hj : (j : ℕ) < r
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp [hj]
      · intro a _ ha; simp [show (a : ℕ) ≠ (j : ℕ) from fun h ↦ ha (Fin.ext h)]
      · intro hj_not; exact absurd (Finset.mem_univ _) hj_not
    · simp only [hj, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [ne_of_lt (lt_of_lt_of_le a.2 (not_lt.mp hj))]
  have hDtail_svd : Dtail.IsCompactSVD (X - Ur * Urᵀ * X) := by
    refine ⟨hD.1.1, hD.1.2.1, fun j ↦ ?_, ?_⟩
    · dsimp only [Dtail, sTail]; split_ifs; exacts [le_rfl, hD.1.2.2.1 j]
    · have hX_eval : X = D.U * Matrix.diagonal D.s * D.Vᵀ :=
        hD.1.2.2.2.trans (Matrix.CompactSVD.eval_def D)
      calc X - Ur * Urᵀ * X
          = (D.U * Matrix.diagonal D.s - (Ur * Urᵀ * D.U) * Matrix.diagonal D.s) * D.Vᵀ := by
            nth_rw 1 2 [hX_eval]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
        _ = Dtail.eval := by
            rw [hUrUt_U, Matrix.mul_assoc D.U (Matrix.diagonal ind), Matrix.diagonal_mul_diagonal,
              ← Matrix.mul_sub, Matrix.CompactSVD.eval_def]
            dsimp only [Dtail]
            congr 2; ext i j
            simp only [Matrix.sub_apply, Matrix.diagonal_apply, sTail, ind]
            split_ifs <;> ring
  have hcol_sum : ∑ k : Fin (Ns + 1),
      ‖Ur.toEuclideanLin (Urᵀ.toEuclideanLin (snaps k)) - snaps k‖ ^ 2 =
      ∑ i : Fin Nh, ∑ k : Fin (Ns + 1), (X - Ur * Urᵀ * X) i k ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_sub_rev, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    change (snaps k).ofLp i - (Ur *ᵥ (Urᵀ *ᵥ (snaps k).ofLp)) i = X i k - ((Ur * Urᵀ) * X) i k
    rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simp only [X, ReducedOrder.snapshotMatrix_def]
  have htail_sq : ∑ j : Fin (min Nh (Ns + 1)), Dtail.s j ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min Nh (Ns + 1)) ↦ r ≤ (j : ℕ)),
        (Matrix.toEuclideanLin X).singularValues j ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Dtail, sTail]
    by_cases hj : (j : ℕ) < r <;> simp [hj, not_le, hD.singularValues_eq j]
  rw [hcol_sum, ← hDtail_svd.sum_sq_eq_sum_sq_entries, htail_sq]
  let : NormedAddCommGroup (Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup
  have hsum_all : ∑ j : Fin (min Nh (Ns + 1)), (Matrix.toEuclideanLin X).singularValues j ^ 2 =
      ∑ k : Fin (Ns + 1), ‖snaps k‖ ^ 2 :=
    (sum_sq_singularValues_eq_frobenius_sq X).trans
      (ReducedOrder.frobenius_norm_snapshotMatrix_sq snaps)
  have hpos : 0 < ∑ k : Fin (Ns + 1), ‖snaps k‖ ^ 2 := by
    rw [← hsum_all]; exact sum_sq_singularValues_pos_of_ne_zero (snapshotMatrix_ne_zero hsnaps)
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (min Nh (Ns + 1)) ↦ (j : ℕ) < r)
    (fun j ↦ (Matrix.toEuclideanLin X).singularValues j ^ 2)
  simp only [not_lt] at hpart
  rw [svdInfoRetained_def, hsum_all, one_sub_div hpos.ne', div_mul_cancel₀ _ hpos.ne']
  linarith

/-- Linking `svdInfoRetained` to `ReducedOrder.relativeDiscreteKolmogorovWidth`: if a nonzero
snapshot ensemble retains $I(r) \ge 1 - \varepsilon$, then its relative discrete Kolmogorov
$r$-width is at most $\sqrt{\varepsilon}$. -/
theorem relativeDiscreteKolmogorovWidth_le_of_svdInfoRetained {Nh Ns : ℕ}
    {snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin Nh)}
    (hsnaps : ∃ k, snaps k ≠ 0) {r : ℕ} {ε : ℝ}
    (hI : 1 - ε ≤ svdInfoRetained (ReducedOrder.snapshotMatrix snaps) r) :
    ReducedOrder.relativeDiscreteKolmogorovWidth snaps r ≤ Real.sqrt ε := by
  let : NormedAddCommGroup (Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup
  have hdiv : ‖ReducedOrder.snapshotMatrix snaps -
      (ReducedOrder.snapshotMatrix snaps).truncatedSVD r‖ ^ 2 /
      ‖ReducedOrder.snapshotMatrix snaps‖ ^ 2 ≤ ε := by
    rw [← one_sub_svdInfoRetained_eq_frobenius_div (snapshotMatrix_ne_zero hsnaps) r]
    linarith
  have hcol := ReducedOrder.relativeDiscreteKolmogorovWidth_eq_sqrt_tail_ratio hsnaps r
  rw [← (ReducedOrder.snapshotMatrix snaps).frobenius_norm_sub_truncatedSVD_sq r,
    ReducedOrder.sum_sq_singularValues_snapshotMatrix snaps,
    ← ReducedOrder.frobenius_norm_snapshotMatrix_sq snaps] at hcol
  rw [hcol]
  exact Real.sqrt_le_sqrt hdiv

/-- Literal printed ratio $I_{\mathrm{printed}}(r) =
\left(\sum_{i=1}^r \lambda_i^2\right) / \left(\sum_{i=1}^{N_s} \lambda_i^2\right)$ using $1$-based
indexing `i ∈ Finset.Icc 1 ...` with upper index $N_s$ in the denominator. -/
@[nolint defsWithUnderscore]
noncomputable def printedInfoRetained (lam : ℕ → ℝ) (Ns r : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 r, lam i ^ 2) / (∑ i ∈ Finset.Icc 1 Ns, lam i ^ 2)

/-- Definitional formula for `printedInfoRetained`. -/
theorem printedInfoRetained_def (lam : ℕ → ℝ) (Ns r : ℕ) :
    printedInfoRetained lam Ns r =
      (∑ i ∈ Finset.Icc 1 r, lam i ^ 2) / (∑ i ∈ Finset.Icc 1 Ns, lam i ^ 2) := by rfl

/-- Witness comparing the $N_s$-term denominator `printedInfoRetained` against the $(N_s + 1)$-term
denominator `svdInfoRetained` on $X = I_2$ ($N_s = 1$). -/
theorem exists_printedInfoRetained_gt_one_witness :
    ∃ (X : Matrix (Fin 2) (Fin (1 + 1)) ℝ) (lam : ℕ → ℝ),
      X = 1 ∧
      (∀ (j : Fin (min 2 (1 + 1))), (Matrix.toEuclideanLin X).singularValues j = lam (j.1 + 1)) ∧
      printedInfoRetained lam 1 2 = 2 ∧
      1 < printedInfoRetained lam 1 2 ∧
      svdInfoRetained X 1 = 1 / 2 ∧
      svdInfoRetained X 2 = 1 := by
  let X : Matrix (Fin 2) (Fin (1 + 1)) ℝ := 1
  let lam : ℕ → ℝ := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0
  have hsv_one : ∀ j : Fin (min 2 (1 + 1)), (Matrix.toEuclideanLin X).singularValues j = 1 :=
    fun j ↦ by
      let D₁ : Matrix.CompactSVD 2 2 (min 2 2) :=
        ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ 1, (1 : Matrix (Fin 2) (Fin 2) ℝ)⟩
      have hD1 : D₁.IsOrderedThinSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
          fun _ ↦ zero_le_one, by rw [Matrix.CompactSVD.eval_def]; simp [D₁]⟩, antitone_const⟩
      simpa [X, D₁] using (hD1.singularValues_eq j).symm
  have hlam : ∀ j : Fin (min 2 (1 + 1)),
      (Matrix.toEuclideanLin X).singularValues j = lam (j.1 + 1) := fun j ↦ by
    rw [hsv_one j]; have hj : j.1 < 2 := j.2; interval_cases h : j.1 <;> simp [lam]
  have hprint : printedInfoRetained lam 1 2 = 2 := by
    rw [printedInfoRetained_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide), Finset.Icc_self, Finset.sum_singleton]
    norm_num [lam]
  have hrep1 : svdInfoRetained X 1 = 1 / 2 := by
    rw [svdInfoRetained_def]
    have hf : Finset.univ.filter (fun j : Fin (min 2 (1 + 1)) ↦ (j : ℕ) < 1) =
        {⟨0, by decide⟩} := by
      ext ⟨v, hv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hf, Finset.sum_singleton, hsv_one]
    simp_rw [hsv_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hrep2 : svdInfoRetained X 2 = 1 :=
    svdInfoRetained_full_eq_one
      (fun h ↦ by have := congrFun (congrFun h 0) 0; simp [X] at this) (by simp)
  exact ⟨X, lam, rfl, hlam, hprint, by linarith, hrep1, hrep2⟩

/-- Explicit 1-based Eq. (5) correspondence for `Ns + 1 ≤ Nh`: `svdInfoRetained X r` equals
the 1-based singular-value ratio `printedInfoRetained lam (Ns + 1) r` with corrected denominator
upper index `Ns + 1` (matching the `Ns + 1` columns `[x_0, ..., x_{N_s}]`). -/
theorem svdInfoRetained_eq_printedInfoRetained_succ {Nh Ns : ℕ}
    (X : Matrix (Fin Nh) (Fin (Ns + 1)) ℝ) (hNh : Ns + 1 ≤ Nh) (r : ℕ) :
    let lam : ℕ → ℝ := fun i ↦
      if 1 ≤ i ∧ i ≤ Ns + 1 then (Matrix.toEuclideanLin X).singularValues (i - 1) else 0
    svdInfoRetained X r = printedInfoRetained lam (Ns + 1) r := by
  intro lam
  rw [svdInfoRetained_def, printedInfoRetained_def]
  have hnum : ∑ j ∈ Finset.univ.filter (fun j : Fin (min Nh (Ns + 1)) ↦ (j : ℕ) < r),
      (Matrix.toEuclideanLin X).singularValues j ^ 2 =
      ∑ i ∈ Finset.Icc 1 r, lam i ^ 2 := by
    have hsplit : Finset.Icc 1 r =
        (Finset.Icc 1 r).filter (· ≤ Ns + 1) ∪ (Finset.Icc 1 r).filter (fun i ↦ ¬ i ≤ Ns + 1) :=
      (Finset.filter_union_filter_not_eq (fun i ↦ i ≤ Ns + 1) (Finset.Icc 1 r)).symm
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
    have hzero : ∑ i ∈ (Finset.Icc 1 r).filter (fun i ↦ ¬ i ≤ Ns + 1), lam i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hgt : ¬ i ≤ Ns + 1 := (Finset.mem_filter.mp hi).2
      simp [lam, hgt]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j _ ↦ j.1 + 1) (fun j hj ↦ ?_)
      (fun a _ b _ h ↦ Fin.ext (by omega)) (fun i hi ↦ ?_) (fun j _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hi
      refine ⟨⟨i - 1, lt_min (by omega) (by omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i - 1 < r by omega⟩, by dsimp; omega⟩
    · have hjle : j.1 + 1 ≤ Ns + 1 := by omega
      simp [lam, hjle]
  have hden : ∑ j : Fin (min Nh (Ns + 1)), (Matrix.toEuclideanLin X).singularValues j ^ 2 =
      ∑ i ∈ Finset.Icc 1 (Ns + 1), lam i ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ j.1 + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ h ↦ Fin.ext (by omega))
      (fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi2 : i ≤ Ns + 1 := (Finset.mem_Icc.mp hi).2
        exact ⟨⟨i - 1, lt_min (by omega) (by omega)⟩, Finset.mem_univ _, by dsimp; omega⟩)
      (fun j _ ↦ ?_)
    have hjle : j.1 + 1 ≤ Ns + 1 := by omega
    simp [lam, hjle]
  rw [hnum, hden]

end SnapshotSVD

/-! ### 3. Petrov–Galerkin SPD, Least-Squares Optimality, and Stability Separation -/

section PetrovGalerkin
open scoped Matrix.Norms.L2Operator

variable {n r : ℕ}

/-- The Petrov–Galerkin reduced matrix $A_r = (AU)^T (AU)$ is always symmetric positive
semidefinite. -/
theorem pgReducedMatrix_posSemidef (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) : (pgReducedMatrix A U).PosSemidef := by
  rw [pgReducedMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (A * U)

/-- **Strict positive definiteness of the Petrov–Galerkin reduced matrix**:
whenever $A$ is invertible (`IsUnit A`) and $U$ has orthonormal columns ($U^T U = I_r$),
$A_r = (AU)^T (AU)$ is symmetric positive definite (`Matrix.PosDef`). -/
theorem pgReducedMatrix_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    (pgReducedMatrix A U).PosDef := by
  rw [pgReducedMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosDef.conjTranspose_mul_self (A * U) fun x y hxy ↦ ?_
  apply hU.mulVec_injective
  apply Matrix.mulVec_injective_of_isUnit hA
  simpa only [Matrix.mulVec_mulVec] using hxy

/-- **Petrov–Galerkin spectral condition number bound**: when $r > 0$ (`[NeZero r]`), $A$ is
invertible (`IsUnit A`), and $U$ has orthonormal columns ($U^T U = I_r$), the spectral condition
number of $A_r = (AU)^T (AU)$ satisfies $\kappa_2(A_r) \le \kappa_2(A)^2$. -/
theorem pgReducedMatrix_spectralCond_le [NeZero r] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    (pgReducedMatrix_posDef hA hU).spectralCond ≤ A.l2CondNumber ^ 2 := by
  have hU_ortho : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (NeZero.pos r)
  have hbound := ReducedBasis.spectralCond_petrovGalerkinMatrix_le_sq_of_orthonormal hA hU_ortho
  have hcongr : ∀ {M₁ M₂ : Matrix (Fin r) (Fin r) ℝ} (h1 : M₁.PosDef) (h2 : M₂.PosDef),
      M₁ = M₂ → h1.spectralCond = h2.spectralCond := by
    rintro M₁ _ h1 h2 rfl; rfl
  rwa [hcongr (pgReducedMatrix_posDef hA hU)
    (ReducedBasis.posDef_petrovGalerkinMatrix_of_orthonormal hA hU_ortho)
    (pgReducedMatrix_eq_reducedBasis A U)]

/-- **Equivalence with Euclidean least squares**: $c$ solves the Petrov–Galerkin ROM
$(AU)^T (AU) c = (AU)^T b$ if and only if $c$ minimizes $\lVert A U c - b \rVert_2$. -/
theorem solvesProjectionRom_pg_iff_isLeastSquaresSol (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin r)) :
    SolvesProjectionRom (A * U) A U b c ↔ (A * U).IsLeastSquaresSol b c := by
  rw [solvesProjectionRom_iff, Matrix.isLeastSquaresSol_iff_normal_mulVec,
    ← (WithLp.ofLp_injective 2).eq_iff]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]

/-- Residual minimization property of Petrov–Galerkin solutions over $\mathbb{R}^r$ expressed
directly in terms of $\lVert A(Uc) - b \rVert_2$. -/
theorem norm_mul_pg_sub_le (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {c : EuclideanSpace ℝ (Fin r)}
    (hc : SolvesProjectionRom (A * U) A U b c) (y : EuclideanSpace ℝ (Fin r)) :
    ‖A.toEuclideanLin (U.toEuclideanLin c) - b‖ ≤
      ‖A.toEuclideanLin (U.toEuclideanLin y) - b‖ := by
  have hls := (solvesProjectionRom_pg_iff_isLeastSquaresSol A U b c).mp hc y
  have hrew : ∀ z : EuclideanSpace ℝ (Fin r),
      (A * U).toEuclideanLin z = A.toEuclideanLin (U.toEuclideanLin z) := fun z ↦ by
    apply WithLp.ofLp_injective 2
    change (A * U) *ᵥ z.ofLp = A *ᵥ (U *ᵥ z.ofLp)
    rw [Matrix.mulVec_mulVec]
  simpa only [hrew] using hls

/-- **Petrov–Galerkin quasi-optimality bound**: if $A$ is invertible (`IsUnit A`) with exact
full-order solution $A x = b$, and $c$ solves $(AU)^T(AU) c = (AU)^T b$, then
$\lVert U c - x \rVert_2 \le \kappa_2(A) \lVert U y - x \rVert_2$ for all $y \in \mathbb{R}^r$. -/
theorem norm_sub_pg_le_l2CondNumber_mul {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (U : Matrix (Fin n) (Fin r) ℝ) {b x : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x = b) {c : EuclideanSpace ℝ (Fin r)}
    (hc : SolvesProjectionRom (A * U) A U b c) (y : EuclideanSpace ℝ (Fin r)) :
    ‖U.toEuclideanLin c - x‖ ≤ A.l2CondNumber * ‖U.toEuclideanLin y - x‖ := by
  have hres := norm_mul_pg_sub_le A U b hc y
  rw [← hx, ← map_sub, ← map_sub] at hres
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hinv_id : ∀ v : EuclideanSpace ℝ (Fin n),
      A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := fun v ↦ by
    apply WithLp.ofLp_injective 2
    change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  have hop : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := fun M v ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v
  calc ‖U.toEuclideanLin c - x‖
      = ‖A⁻¹.toEuclideanLin (A.toEuclideanLin (U.toEuclideanLin c - x))‖ := by rw [hinv_id]
    _ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin (U.toEuclideanLin c - x)‖ := hop A⁻¹ _
    _ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin (U.toEuclideanLin y - x)‖ :=
        mul_le_mul_of_nonneg_left hres (norm_nonneg _)
    _ ≤ ‖A⁻¹‖ * (‖A‖ * ‖U.toEuclideanLin y - x‖) :=
        mul_le_mul_of_nonneg_left (hop A _) (norm_nonneg _)
    _ = A.l2CondNumber * ‖U.toEuclideanLin y - x‖ := by rw [Matrix.l2CondNumber_def]; ring

/-- Algebraic identity equating `(A * U)ᵀ * (A * U)` with `Uᵀ * Aᵀ * A * U`. -/
theorem pgReducedMatrix_eq_transpose_mul_self (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    pgReducedMatrix A U = Uᵀ * Aᵀ * A * U := by
  simp only [pgReducedMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Galerkin instability vs. Petrov–Galerkin stability witness (`Fin 2`)**:
for an invertible skew-symmetric operator $A = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0
\end{smallmatrix}\bigr)$ and $U = \bigl(\begin{smallmatrix} 1 \\ 0 \end{smallmatrix}\bigr)$,
Galerkin yields $U^T A U = 0$ (singular, no solution for $U^T b \ne 0$), whereas Petrov–Galerkin
yields $A_r = I_1$ (SPD and uniquely solvable). -/
theorem galerkin_singular_pg_posDef_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)),
      IsUnit A ∧ U.IsOrthonormalCols ∧
      galerkinReducedMatrix A U = 0 ∧
      ¬ (∃ c : EuclideanSpace ℝ (Fin 1), SolvesProjectionRom U A U b c) ∧
      (pgReducedMatrix A U).PosDef ∧
      ∃! c : EuclideanSpace ℝ (Fin 1), SolvesProjectionRom (A * U) A U b c := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  have hA : IsUnit A := by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [A]
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, U]
  have hgal : galerkinReducedMatrix A U = 0 := by
    rw [galerkinReducedMatrix_def]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, A, U]
  have hno_gal : ¬ ∃ c : EuclideanSpace ℝ (Fin 1), SolvesProjectionRom U A U b c := by
    rintro ⟨c, hc⟩
    rw [solvesProjectionRom_iff, ← galerkinReducedMatrix_def] at hc
    rw [hgal, map_zero] at hc
    have h0 : (Uᵀ.toEuclideanLin b).ofLp 0 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hc
      simpa using this.symm
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, U, b] at h0
  exact ⟨A, U, b, hA, hU, hgal, hno_gal, pgReducedMatrix_posDef hA hU,
    existsUnique_solvesProjectionRom_pg hA hU b⟩

end PetrovGalerkin

/-! ### 4. Minimally Invasive POD $(r + 1)$-Sweep Matrix-Free Assembly -/

section MinimallyInvasiveSweeps

section GeneralSweep

variable {α : Type*} [Fintype α] [DecidableEq α] {m r : ℕ}

/-- The $(r + 1)$-element family of matrix-free sweep evaluations required by Minimally Invasive POD
on `sys : DiscreteTransportEqs α (Fin m)` for any matrix-free sweep operator
`sweep : EuclideanSpace ℝ α → EuclideanSpace ℝ α` implementing `sys.lossOp⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def miPodSweepFamilyWith (sys : DiscreteTransportEqs α (Fin m))
    (sweep : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
    (U : Matrix (Fin m) (Fin r) ℝ) : Fin (r + 1) → EuclideanSpace ℝ α :=
  Fin.cases
    (sweep sys.externalSource)
    (fun j ↦ sweep ((sys.momentToDiscrete * sys.scatterOp).toEuclideanLin
      (WithLp.toLp 2 fun k ↦ U k j)))

/-- Index-`0` evaluation of `miPodSweepFamilyWith` (source sweep). -/
@[simp, grind =]
theorem miPodSweepFamilyWith_zero (sys : DiscreteTransportEqs α (Fin m))
    (sweep : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (U : Matrix (Fin m) (Fin r) ℝ) :
    miPodSweepFamilyWith sys sweep U 0 = sweep sys.externalSource := by
  let _ := sys.externalSource
  rw [miPodSweepFamilyWith, Fin.cases_zero]

/-- Successor-index evaluation of `miPodSweepFamilyWith` (basis-mode sweeps). -/
@[simp, grind =]
theorem miPodSweepFamilyWith_succ (sys : DiscreteTransportEqs α (Fin m))
    (sweep : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (U : Matrix (Fin m) (Fin r) ℝ) (j : Fin r) :
    miPodSweepFamilyWith sys sweep U j.succ =
      sweep ((sys.momentToDiscrete * sys.scatterOp).toEuclideanLin
        (WithLp.toLp 2 fun k ↦ U k j)) := by
  let _ := sys.momentToDiscrete
  rw [miPodSweepFamilyWith, Fin.cases_succ j]

private lemma sweep_eq_inv_toEuclideanLin (sys : DiscreteTransportEqs α (Fin m))
    (sweep : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
    (hsweep : ∀ q, sys.lossOp.toEuclideanLin (sweep q) = q)
    (q : EuclideanSpace ℝ α) :
    sweep q = sys.lossOp⁻¹.toEuclideanLin q := by
  have hdet : IsUnit sys.lossOp.det := (Matrix.isUnit_iff_isUnit_det _).mp sys.lossOp_isUnit
  have hsol : sys.lossOp *ᵥ (sweep q).ofLp = q.ofLp := congrArg WithLp.ofLp (hsweep q)
  apply WithLp.ofLp_injective 2
  change (sweep q).ofLp = sys.lossOp⁻¹ *ᵥ q.ofLp
  rw [← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- For any matrix-free sweep operator `sweep` satisfying `∀ q, sys.lossOp.toEuclideanLin (sweep q)
= q`, each column $j$ of $A U = (I - D L^{-1} M S) U$ is recovered from
`miPodSweepFamilyWith sys sweep U j.succ`. -/
theorem eliminatedMatrix_mul_col_of_miPodSweepFamilyWith
    (sys : DiscreteTransportEqs α (Fin m))
    (sweep : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
    (hsweep : ∀ q, sys.lossOp.toEuclideanLin (sweep q) = q)
    (U : Matrix (Fin m) (Fin r) ℝ) (j : Fin r) :
    let u_j : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦ U k j
    WithLp.toLp 2 (fun k ↦ (sys.eliminatedMatrix * U) k j) =
      u_j - sys.discreteToMoment.toEuclideanLin (miPodSweepFamilyWith sys sweep U j.succ) := by
  intro u_j
  rw [miPodSweepFamilyWith_succ, sweep_eq_inv_toEuclideanLin sys sweep hsweep]
  apply WithLp.ofLp_injective 2
  change (fun k ↦ (sys.eliminatedMatrix * U) k j) =
    u_j.ofLp - sys.discreteToMoment *ᵥ (sys.lossOp⁻¹ *ᵥ
      ((sys.momentToDiscrete * sys.scatterOp) *ᵥ u_j.ofLp))
  ext k
  have hmul : (sys.eliminatedMatrix * U) k j = (sys.eliminatedMatrix *ᵥ u_j.ofLp) k := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, u_j]
  rw [hmul, DiscreteTransportEqs.eliminatedMatrix_def]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Pi.sub_apply]

/-- For any matrix-free sweep operator `sweep` satisfying `∀ q, sys.lossOp.toEuclideanLin (sweep q)
= q`, the sweep-eliminated right-hand side $b = D L^{-1} Q_e$ is recovered from
`miPodSweepFamilyWith sys sweep U 0`. -/
theorem eliminatedRhs_eq_of_miPodSweepFamilyWith
    (sys : DiscreteTransportEqs α (Fin m))
    (sweep : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
    (hsweep : ∀ q, sys.lossOp.toEuclideanLin (sweep q) = q)
    (U : Matrix (Fin m) (Fin r) ℝ) :
    sys.eliminatedRhs =
      sys.discreteToMoment.toEuclideanLin (miPodSweepFamilyWith sys sweep U 0) := by
  rw [miPodSweepFamilyWith_zero, sweep_eq_inv_toEuclideanLin sys sweep hsweep,
    DiscreteTransportEqs.eliminatedRhs_def]
  apply WithLp.ofLp_injective 2
  change (sys.discreteToMoment * sys.lossOp⁻¹) *ᵥ sys.externalSource.ofLp =
    sys.discreteToMoment *ᵥ (sys.lossOp⁻¹ *ᵥ sys.externalSource.ofLp)
  rw [Matrix.mulVec_mulVec]

/-- **General Minimally Invasive POD $(r + 1)$-sweep assembly theorem**: for any matrix-free sweep
`sweep` satisfying `∀ q, sys.lossOp.toEuclideanLin (sweep q) = q`, both $A_r = (AU)^T (AU)$ and
$b_r = (AU)^T b$ are assembled directly from the $(r + 1)$ sweep vectors
`miPodSweepFamilyWith sys sweep U` without forming $A$ or $L^{-1}$. -/
theorem pgReducedMatrix_and_rhs_of_miPodSweepFamilyWith
    (sys : DiscreteTransportEqs α (Fin m))
    (sweep : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
    (hsweep : ∀ q, sys.lossOp.toEuclideanLin (sweep q) = q)
    (U : Matrix (Fin m) (Fin r) ℝ) :
    let wCol : Fin r → EuclideanSpace ℝ (Fin m) := fun j ↦
      (WithLp.toLp 2 fun k ↦ U k j) -
        sys.discreteToMoment.toEuclideanLin (miPodSweepFamilyWith sys sweep U j.succ)
    let bVec : EuclideanSpace ℝ (Fin m) :=
      sys.discreteToMoment.toEuclideanLin (miPodSweepFamilyWith sys sweep U 0)
    (∀ i j : Fin r, pgReducedMatrix sys.eliminatedMatrix U i j = ⟪wCol i, wCol j⟫_ℝ) ∧
      (∀ i : Fin r, (pgReducedRhs sys.eliminatedMatrix U sys.eliminatedRhs).ofLp i =
        ⟪wCol i, bVec⟫_ℝ) := by
  intro wCol bVec
  have hw : ∀ j : Fin r, WithLp.toLp 2 (fun k ↦ (sys.eliminatedMatrix * U) k j) = wCol j :=
    fun j ↦ eliminatedMatrix_mul_col_of_miPodSweepFamilyWith sys sweep hsweep U j
  have hb := eliminatedRhs_eq_of_miPodSweepFamilyWith sys sweep hsweep U
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [pgReducedMatrix_def, Matrix.mul_apply, ← hw i, ← hw j]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rw [pgReducedRhs_def, hb, ← hw i]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **$S_N$ / multigroup / Discontinuous Galerkin MI-POD $(r + 1)$-sweep assembly theorem**:
instantiates `pgReducedMatrix_and_rhs_of_miPodSweepFamilyWith` for the per-angle cell-by-cell
block sweep `dgSweep π sys.lossOp`. -/
theorem pgReducedMatrix_and_rhs_of_dgSweep {Na Ng Nc Nloc : ℕ}
    (π : Fin Na → Equiv.Perm (Fin Nc))
    (sys : DiscreteTransportEqs (SnDgIdx Na Ng Nc Nloc) (Fin m))
    (hL : IsDgBlockSweepOp π sys.lossOp)
    (U : Matrix (Fin m) (Fin r) ℝ) :
    let sweep := dgSweep π sys.lossOp
    let wCol : Fin r → EuclideanSpace ℝ (Fin m) := fun j ↦
      (WithLp.toLp 2 fun k ↦ U k j) -
        sys.discreteToMoment.toEuclideanLin (miPodSweepFamilyWith sys sweep U j.succ)
    let bVec : EuclideanSpace ℝ (Fin m) :=
      sys.discreteToMoment.toEuclideanLin (miPodSweepFamilyWith sys sweep U 0)
    (∀ i j : Fin r, pgReducedMatrix sys.eliminatedMatrix U i j = ⟪wCol i, wCol j⟫_ℝ) ∧
      (∀ i : Fin r, (pgReducedRhs sys.eliminatedMatrix U sys.eliminatedRhs).ofLp i =
        ⟪wCol i, bVec⟫_ℝ) :=
  pgReducedMatrix_and_rhs_of_miPodSweepFamilyWith sys (dgSweep π sys.lossOp)
    (toEuclideanLin_dgSweep hL) U

end GeneralSweep

variable {n m r : ℕ}

/-- The $(r + 1)$-element family of matrix-free downstream `forwardSweep` evaluations required by
Minimally Invasive POD on `sys : DiscreteTransportEqs (Fin n) (Fin m)` with trial basis `U`. -/
@[nolint defsWithUnderscore]
noncomputable def miPodSweepFamily (sys : DiscreteTransportEqs (Fin n) (Fin m))
    (U : Matrix (Fin m) (Fin r) ℝ) : Fin (r + 1) → EuclideanSpace ℝ (Fin n) :=
  miPodSweepFamilyWith sys (forwardSweep sys.lossOp) U

/-- Index-`0` evaluation of `miPodSweepFamily` (source sweep). -/
@[simp, grind =]
theorem miPodSweepFamily_zero (sys : DiscreteTransportEqs (Fin n) (Fin m))
    (U : Matrix (Fin m) (Fin r) ℝ) :
    miPodSweepFamily sys U 0 = forwardSweep sys.lossOp sys.externalSource :=
  miPodSweepFamilyWith_zero sys (forwardSweep sys.lossOp) U

/-- Successor-index evaluation of `miPodSweepFamily` (basis-mode sweeps). -/
@[simp, grind =]
theorem miPodSweepFamily_succ (sys : DiscreteTransportEqs (Fin n) (Fin m))
    (U : Matrix (Fin m) (Fin r) ℝ) (j : Fin r) :
    miPodSweepFamily sys U j.succ =
      forwardSweep sys.lossOp
        ((sys.momentToDiscrete * sys.scatterOp).toEuclideanLin (WithLp.toLp 2 fun k ↦ U k j)) :=
  miPodSweepFamilyWith_succ sys (forwardSweep sys.lossOp) U j

/-- For a downstream lower-triangular loss operator `sys.lossOp`, each column $j$ of the full-order
action $A U = (I - D L^{-1} M S) U$ is recovered from `miPodSweepFamily sys U j.succ`. -/
theorem eliminatedMatrix_mul_col_of_miPodSweepFamily
    (sys : DiscreteTransportEqs (Fin n) (Fin m))
    (htri : sys.lossOp.IsLowerTriangular) (hdiag : ∀ i : Fin n, sys.lossOp i i ≠ 0)
    (U : Matrix (Fin m) (Fin r) ℝ) (j : Fin r) :
    let u_j : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦ U k j
    WithLp.toLp 2 (fun k ↦ (sys.eliminatedMatrix * U) k j) =
      u_j - sys.discreteToMoment.toEuclideanLin (miPodSweepFamily sys U j.succ) :=
  eliminatedMatrix_mul_col_of_miPodSweepFamilyWith sys (forwardSweep sys.lossOp)
    (toEuclideanLin_forwardSweep htri hdiag) U j

/-- For a downstream lower-triangular loss operator `sys.lossOp`, the sweep-eliminated right-hand
side $b = D L^{-1} Q_e$ is recovered from `miPodSweepFamily sys U 0`. -/
theorem eliminatedRhs_eq_of_miPodSweepFamily
    (sys : DiscreteTransportEqs (Fin n) (Fin m))
    (htri : sys.lossOp.IsLowerTriangular) (hdiag : ∀ i : Fin n, sys.lossOp i i ≠ 0)
    (U : Matrix (Fin m) (Fin r) ℝ) :
    sys.eliminatedRhs = sys.discreteToMoment.toEuclideanLin (miPodSweepFamily sys U 0) :=
  eliminatedRhs_eq_of_miPodSweepFamilyWith sys (forwardSweep sys.lossOp)
    (toEuclideanLin_forwardSweep htri hdiag) U

/-- **Minimally Invasive POD $(r + 1)$-sweep assembly theorem**: on any downstream lower-triangular
transport system, both $A_r = (AU)^T A U$ and $b_r = (AU)^T b$ are expressed completely in terms
of the $(r + 1)$ sweep vectors `miPodSweepFamily sys U`. -/
theorem pgReducedMatrix_and_rhs_of_miPodSweepFamily
    (sys : DiscreteTransportEqs (Fin n) (Fin m))
    (htri : sys.lossOp.IsLowerTriangular) (hdiag : ∀ i : Fin n, sys.lossOp i i ≠ 0)
    (U : Matrix (Fin m) (Fin r) ℝ) :
    let wCol : Fin r → EuclideanSpace ℝ (Fin m) := fun j ↦
      (WithLp.toLp 2 fun k ↦ U k j) -
        sys.discreteToMoment.toEuclideanLin (miPodSweepFamily sys U j.succ)
    let bVec : EuclideanSpace ℝ (Fin m) :=
      sys.discreteToMoment.toEuclideanLin (miPodSweepFamily sys U 0)
    (∀ i j : Fin r, pgReducedMatrix sys.eliminatedMatrix U i j = ⟪wCol i, wCol j⟫_ℝ) ∧
      (∀ i : Fin r, (pgReducedRhs sys.eliminatedMatrix U sys.eliminatedRhs).ofLp i =
        ⟪wCol i, bVec⟫_ℝ) :=
  pgReducedMatrix_and_rhs_of_miPodSweepFamilyWith sys (forwardSweep sys.lossOp)
    (toEuclideanLin_forwardSweep htri hdiag) U

end MinimallyInvasiveSweeps

end Papers.arxiv_2512_13963
