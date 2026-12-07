module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Sunmook Choi, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Sub-optimality of the Separation Principle for Quadratic Control
   from Bilinear Observations", arXiv:2504.11555v2, https://arxiv.org/abs/2504.11555. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11555.Defs

/-!
# Input-Dependent Observability, Bounded Kalman Covariance, and Counterexamples

Formalization of Section 3.2, Section 4.3, Section 5.1, and sharp boundary counterexamples
from `newfile.tex` (`arXiv:2504.11555v2`):

1. **Input-dependent observability (Section 3.2)**: `IsUniformlyCompletelyObservableInput`
   (Definition 3), bounded Kalman covariance (Lemma 2), and unbounded-input counterexample.
2. **Orthogonal channels (Section 4.3)**: `colSpaceSubmodule` and `colSpaceOrthProj`, repaired
   Proposition 1 (`exists_norm_bilinearKalmanCov_le_of_colSpace_orthogonal_observable`), and
   $2 \times 2$ Frobenius counterexample (`prop_perpendicular_frobenius_counterexample`).
3. **Theorem 2 counterexamples**: equality uniqueness (`thm2_equality_uniqueness_counterexample`)
   and negative-$C_1$ sign breakdown (`thm2_negative_C1_counterexample`).
4. **Benchmarks (Section 5.1)**: `scalarBench_*`, `doubleInt_*`, and deterministic $6 \times 6$
   cyclic-shift Proposition 1 setup `orthBench_*` (`n = 6, m = p = 3`; Section 5.1.3 samples
   random $(A, B, C_1, \dots, C_p)$).

## Main declarations

- `IsUniformlyCompletelyObservableInput`, `isUniformlyCompletelyObservableInput_iff`,
  `exists_norm_bilinearKalmanCov_le_of_isUniformlyCompletelyObservable`,
  `exists_lt_norm_bilinearKalmanCov_unbounded_inputs`.
- `colSpaceSubmodule`, `colSpaceOrthProj`, `colSpaceOrthProj_transpose_mul_eq_zero`,
  `colSpaceOrthProj_transpose_mul_sub_eq_zero`,
  `exists_norm_bilinearKalmanCov_le_of_colSpace_orthogonal_observable`,
  `exists_norm_bilinearKalmanCov_le_of_orthogonal_observable`,
  `frobenius_trace_orthogonality_counterexample`, `prop_perpendicular_frobenius_counterexample`.
- `thm2Stage0Objective`, `thm2_equality_uniqueness_counterexample`,
  `thm2_negative_C1_counterexample`.
- `scalarBench_wellPosed`, `scalarBench_riccati_and_gain`, `doubleInt_wellPosed`,
  `doubleInt_kalmanGain_zero_input`, `doubleInt_unbounded_cov_zero_input`,
  `orthBench_wellPosed_and_observable`, `orthBench_bounded_cov`.

## Source correspondence

- Definition 3 (`newfile.tex:1368-1371`) & Lemma 2 (`newfile.tex:1375-1377`):
  requires $\sup_t \|u_t\| \le c_U < \infty$ (`exists_lt_norm_bilinearKalmanCov_unbounded_inputs`).
- Proposition 1 (`newfile.tex:1391-1394`) & Sec. 4.3 (`newfile.tex:1555-1576`): Frobenius
  orthogonality $\mathrm{tr}((C_0^\perp)^\top C_k) = 0$ is insufficient
  (`prop_perpendicular_frobenius_counterexample`); `colSpaceOrthProj` repairs Proposition 1
  (`exists_norm_bilinearKalmanCov_le_of_colSpace_orthogonal_observable`).
- Theorem 2 (`newfile.tex:1342-1356`) & Eq. `(4.27)` (`newfile.tex:1500-1501`): equality makes
  $u_0^{\mathrm{LQG}}$ unique (`thm2_equality_uniqueness_counterexample`); $C_1 < 0$ requires
  $|C_1|$ (`thm2_negative_C1_counterexample`).
- Section 5.1 (`newfile.tex:1685-1731`): `scalarBench_*`, `doubleInt_*`, `orthBench_*`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2504_11555

private lemma entry_norm_le_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ n := PiLp.single 2 j 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let v : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm (A *ᵥ e)
  have h := PiLp.norm_apply_le v i
  have hi : v.ofLp i = A i j := by simp [v, e, Matrix.mulVec_single]
  rw [hi] at h
  exact h.trans (by simpa [v, he] using A.l2_opNorm_mulVec e)

/-! ### Section 1: Input-dependent uniform complete observability and Lemma 2 -/

section UniformObservability

variable {m n p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- Input-dependent uniform complete observability (Definition 3): there exists $\delta > 0$ such
that for every $\ell \in \mathbb{N}$,
$O_\ell = \sum_{k=0}^{|n|-1} (A^k)^\top C(u_{\ell+k})^\top C(u_{\ell+k}) A^k$ satisfies
$O_\ell - \delta I \succ 0$. -/
def IsUniformlyCompletelyObservableInput (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (u : ℕ → p → ℝ) : Prop :=
  Matrix.IsUniformlyCompletelyObservable A (fun t ↦ bilinearObsMatrix C₀ C (u t))

/-- Definitional unfolding of `IsUniformlyCompletelyObservableInput`. -/
lemma isUniformlyCompletelyObservableInput_def (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (u : ℕ → p → ℝ) :
    IsUniformlyCompletelyObservableInput A C₀ C u =
      Matrix.IsUniformlyCompletelyObservable A (fun t ↦ bilinearObsMatrix C₀ C (u t)) := by rfl

/-- Equivalence of `IsUniformlyCompletelyObservableInput` with the expanded Gramian lower bound
$\sum_{k=0}^{|n|-1} (A^k)^\top C(u_{\ell+k})^\top C(u_{\ell+k}) A^k - \delta I \succ 0$. -/
@[grind =]
lemma isUniformlyCompletelyObservableInput_iff {A : Matrix n n ℝ} {C₀ : Matrix m n ℝ}
    {C : p → Matrix m n ℝ} {u : ℕ → p → ℝ} :
    IsUniformlyCompletelyObservableInput A C₀ C u ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ,
        ((∑ k ∈ Finset.range (Fintype.card n),
          (A ^ k)ᵀ * (bilinearObsMatrix C₀ C (u (ℓ + k)))ᵀ *
            bilinearObsMatrix C₀ C (u (ℓ + k)) * A ^ k) -
          δ • (1 : Matrix n n ℝ)).PosDef := by
  rw [isUniformlyCompletelyObservableInput_def, Matrix.isUniformlyCompletelyObservable_iff]
  simp only [Matrix.tvObservabilityGramian_eq_sum_transpose_pow_mul]

/-- **Lemma 2 (Bounded error covariance)**: if $(A, C_0, C)$ is uniformly completely observable
along a uniformly norm-bounded input sequence $\{u_t\}_{t \ge 0}$ and
$(\Sigma_0, \Sigma_w, \Sigma_z)$ is well-posed, then $\|\Sigma_{t|t-1}\|$ is uniformly bounded
for all $t \in \mathbb{N}$. -/
theorem exists_norm_bilinearKalmanCov_le_of_isUniformlyCompletelyObservable [DecidableEq m]
    (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ} {u : ℕ → p → ℝ}
    (hobs : IsUniformlyCompletelyObservableInput A C₀ C u)
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ)
    (hu : ∃ cU : ℝ, ∀ t : ℕ, ‖u t‖ ≤ cU) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ, ‖bilinearKalmanCov A C₀ C covW covZ cov₀ u t‖ ≤ c := by
  obtain ⟨hcov₀, hcovW, hcovZ⟩ := isWellPosedNoiseCov_iff.mp hCov
  obtain ⟨cU, hcU⟩ := hu
  let cU' : ℝ := max cU 0
  let cH : ℝ := ‖C₀‖ + ∑ k : p, cU' * ‖C k‖
  have hbH : ∀ t : ℕ, ‖bilinearObsMatrix C₀ C (u t)‖ ≤ cH := fun t ↦ by
    rw [bilinearObsMatrix_def]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    refine Finset.sum_le_sum fun k _ ↦ (norm_smul_le (u t k) (C k)).trans ?_
    have huk : ‖u t k‖ ≤ cU' :=
      (norm_le_pi_norm (u t) k).trans ((hcU t).trans (le_max_left cU 0))
    exact mul_le_mul_of_nonneg_right huk (norm_nonneg (C k))
  obtain ⟨c, hc0, hc⟩ :=
    ProbabilityTheory.exists_norm_predictorKalmanCovTV_le_of_isUniformlyCompletelyObservable
      A (fun t ↦ bilinearObsMatrix C₀ C (u t)) hcov₀ (fun _ ↦ hcovW) (fun _ ↦ hcovZ)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hbH hobs
  refine ⟨c, hc0, fun t ↦ ?_⟩
  rw [bilinearKalmanCov_eq_predictorKalmanCovTV]
  exact hc t

end UniformObservability

section UnboundedInputSharpness

/-- Baseline observation matrix $C_0 = 0 \in \mathbb{R}^{1 \times 2}$ for the unbounded-input
sharpness counterexample to Lemma 2. -/
def unboundedObsCounterexampleC₀ : Matrix (Fin 1) (Fin 2) ℝ := 0

/-- Definitional formula for `unboundedObsCounterexampleC₀`. -/
lemma unboundedObsCounterexampleC₀_def :
    unboundedObsCounterexampleC₀ = (0 : Matrix (Fin 1) (Fin 2) ℝ) := by rfl

/-- Bilinear observation slopes `C 0 = [1, 0]` and `C 1 = [0, 1]` in $\mathbb{R}^{1 \times 2}$ for
the unbounded-input sharpness counterexample to Lemma 2. -/
def unboundedObsCounterexampleC : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ
  | 0 => Matrix.of fun _ ↦ ![1, 0]
  | 1 => Matrix.of fun _ ↦ ![0, 1]

/-- Definitional formula for `unboundedObsCounterexampleC`. -/
lemma unboundedObsCounterexampleC_def (k : Fin 2) :
    unboundedObsCounterexampleC k =
      match k with | 0 => Matrix.of fun _ ↦ ![1, 0] | 1 => Matrix.of fun _ ↦ ![0, 1] := by
  fin_cases k <;> rfl

/-- Unbounded input sequence $u_t = [2^{\lfloor t/2 \rfloor + 2}, 0]$ for even $t$ and
$[2^{\lfloor t/2 \rfloor + 2}, 2]$ for odd $t$. -/
def unboundedObsCounterexampleU (t : ℕ) : Fin 2 → ℝ :=
  if Even t then ![(2 : ℝ) ^ (t / 2 + 2), 0] else ![(2 : ℝ) ^ (t / 2 + 2), 2]

/-- Definitional formula for `unboundedObsCounterexampleU`. -/
lemma unboundedObsCounterexampleU_def (t : ℕ) :
    unboundedObsCounterexampleU t =
      if Even t then ![(2 : ℝ) ^ (t / 2 + 2), 0] else ![(2 : ℝ) ^ (t / 2 + 2), 2] := by rfl

private lemma bilinearObsMatrix_unboundedObsCounterexample (t : ℕ) :
    bilinearObsMatrix unboundedObsCounterexampleC₀ unboundedObsCounterexampleC
      (unboundedObsCounterexampleU t) = ProbabilityTheory.unboundedObsCounterexampleH t := by
  rw [ProbabilityTheory.unboundedObsCounterexampleH_def, bilinearObsMatrix_def]
  ext i j; fin_cases i; fin_cases j <;> by_cases ht : Even t <;>
    simp [unboundedObsCounterexampleC₀, unboundedObsCounterexampleC,
      unboundedObsCounterexampleU, ht]

/-- The $2$-state unbounded-input system is uniformly completely observable. -/
theorem isUniformlyCompletelyObservableInput_unboundedObsCounterexample :
    IsUniformlyCompletelyObservableInput ProbabilityTheory.unboundedObsCounterexampleA
      unboundedObsCounterexampleC₀ unboundedObsCounterexampleC unboundedObsCounterexampleU := by
  rw [isUniformlyCompletelyObservableInput_def]
  simp only [bilinearObsMatrix_unboundedObsCounterexample]
  exact ProbabilityTheory.isUniformlyCompletelyObservable_unboundedObsCounterexample

/-- **Sharpness of Lemma 2**: under well-posed noise covariances $\Sigma_0 = I_2, \Sigma_w = I_2,
\Sigma_z = I_1$, omitting the uniform input bound $\sup_t \|u_t\| < \infty$ allows
$\|\Sigma_{t|t-1}\|$ to grow without bound despite uniform complete observability. -/
theorem exists_lt_norm_bilinearKalmanCov_unbounded_inputs :
    IsWellPosedNoiseCov (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ∀ c : ℝ, ∃ t : ℕ, c < ‖bilinearKalmanCov ProbabilityTheory.unboundedObsCounterexampleA
        unboundedObsCounterexampleC₀ unboundedObsCounterexampleC
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) unboundedObsCounterexampleU t‖ := by
  refine ⟨isWellPosedNoiseCov_iff.mpr
      ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one, Matrix.PosDef.one⟩, fun c ↦ ?_⟩
  obtain ⟨t, ht⟩ :=
    ProbabilityTheory.exists_lt_norm_predictorKalmanCovTV_unboundedObsCounterexample c
  refine ⟨t, ?_⟩
  rw [bilinearKalmanCov_eq_predictorKalmanCovTV]
  simpa only [bilinearObsMatrix_unboundedObsCounterexample] using ht

end UnboundedInputSharpness

/-! ### Section 2: Orthogonal-channel bounded covariance (Proposition 1) & counterexample -/

section OrthogonalChannels

/-- Subspace of $\mathbb{R}^m$ spanned by the columns of $\{C_k\}_{k \in p}$. -/
def colSpaceSubmodule {m n p : Type*} (C : p → Matrix m n ℝ) :
    Submodule ℝ (EuclideanSpace ℝ m) :=
  Submodule.span ℝ
    {x : EuclideanSpace ℝ m | ∃ (k : p) (j : n), x = WithLp.toLp 2 (fun i ↦ C k i j)}
/-- Definitional formula for `colSpaceSubmodule`. -/
lemma colSpaceSubmodule_def {m n p : Type*} (C : p → Matrix m n ℝ) :
    colSpaceSubmodule C = Submodule.span ℝ
      {x : EuclideanSpace ℝ m | ∃ (k : p) (j : n), x = WithLp.toLp 2 (fun i ↦ C k i j)} := by rfl

/-- Column-wise orthogonal projection $C_0^\perp$ of $C_0$ onto the orthogonal complement of
`colSpaceSubmodule C`. -/
noncomputable def colSpaceOrthProj {m n p : Type*} [Fintype m]
    (C : p → Matrix m n ℝ) (C₀ : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦
    ((colSpaceSubmodule C)ᗮ.starProjection (WithLp.toLp 2 fun r ↦ C₀ r j)).ofLp i
/-- Definitional formula for `colSpaceOrthProj`. -/
lemma colSpaceOrthProj_def {m n p : Type*} [Fintype m]
    (C : p → Matrix m n ℝ) (C₀ : Matrix m n ℝ) :
    colSpaceOrthProj C C₀ = Matrix.of fun i j ↦
      ((colSpaceSubmodule C)ᗮ.starProjection (WithLp.toLp 2 fun r ↦ C₀ r j)).ofLp i := by rfl

/-- Entry `(i, j)` of `colSpaceOrthProj C C₀`. -/
@[simp, grind =]
lemma colSpaceOrthProj_apply {m n p : Type*} [Fintype m]
    (C : p → Matrix m n ℝ) (C₀ : Matrix m n ℝ) (i : m) (j : n) :
    colSpaceOrthProj C C₀ i j =
      ((colSpaceSubmodule C)ᗮ.starProjection (WithLp.toLp 2 fun r ↦ C₀ r j)).ofLp i := by rfl

/-- The projected baseline `colSpaceOrthProj C C₀` is column-orthogonal to every bilinear slope
`C k`: `(colSpaceOrthProj C C₀)ᵀ * C k = 0`. -/
theorem colSpaceOrthProj_transpose_mul_eq_zero {m n p : Type*} [Fintype m]
    (C : p → Matrix m n ℝ) (C₀ : Matrix m n ℝ) (k : p) :
    (colSpaceOrthProj C C₀)ᵀ * C k = 0 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  let u := (colSpaceSubmodule C)ᗮ.starProjection (WithLp.toLp 2 fun r ↦ C₀ r j₁)
  let v : EuclideanSpace ℝ m := WithLp.toLp 2 fun r ↦ C k r j₂
  have horth : ⟪u, v⟫ = 0 := (Submodule.mem_orthogonal' _ u).mp
    (Submodule.starProjection_apply_mem _ _) v (Submodule.subset_span ⟨k, j₂, rfl⟩)
  rw [PiLp.inner_apply] at horth
  simpa only [RCLike.inner_apply, conj_trivial, u, v, colSpaceOrthProj_apply, mul_comm] using horth

/-- The projected baseline `colSpaceOrthProj C C₀` is column-orthogonal to the residual
`C₀ - colSpaceOrthProj C C₀`: `(colSpaceOrthProj C C₀)ᵀ * (C₀ - colSpaceOrthProj C C₀) = 0`. -/
theorem colSpaceOrthProj_transpose_mul_sub_eq_zero {m n p : Type*} [Fintype m]
    (C : p → Matrix m n ℝ) (C₀ : Matrix m n ℝ) :
    (colSpaceOrthProj C C₀)ᵀ * (C₀ - colSpaceOrthProj C C₀) = 0 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.zero_apply]
  let u := (colSpaceSubmodule C)ᗮ.starProjection (WithLp.toLp 2 fun r ↦ C₀ r j₁)
  let v₀ : EuclideanSpace ℝ m := WithLp.toLp 2 fun r ↦ C₀ r j₂
  let w := (colSpaceSubmodule C).starProjection v₀
  have horth : ⟪u, w⟫ = 0 := (Submodule.mem_orthogonal' _ u).mp
    (Submodule.starProjection_apply_mem _ _) w (Submodule.starProjection_apply_mem _ _)
  have hw : ∀ i : m, w.ofLp i = C₀ i j₂ - colSpaceOrthProj C C₀ i j₂ := fun i ↦ by
    have hi : w.ofLp i + ((colSpaceSubmodule C)ᗮ.starProjection v₀).ofLp i = v₀.ofLp i := by
      simpa only [PiLp.add_apply] using congrArg (fun z : EuclideanSpace ℝ m ↦ z.ofLp i)
        (Submodule.starProjection_add_starProjection_orthogonal (K := colSpaceSubmodule C) v₀)
    rw [colSpaceOrthProj_apply]
    linarith [show v₀.ofLp i = C₀ i j₂ from rfl]
  rw [PiLp.inner_apply] at horth
  simpa only [RCLike.inner_apply, conj_trivial, u, colSpaceOrthProj_apply, hw, mul_comm] using
    horth

variable {m n p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]

/-- **Proposition 1 (Sufficient condition under range/column orthogonality)**: if
$C_0 = C_0^\perp + \bar{C}_0$ with $(C_0^\perp)^\top C_k = 0$ for all $k$,
$(C_0^\perp)^\top \bar{C}_0 = 0$, $(\Sigma_0, \Sigma_w, \Sigma_z)$ is well-posed, and
$(A, C_0^\perp)$ is observable, then $\|\Sigma_{t|t-1}\|$ is uniformly bounded for every input
sequence $u : \mathbb{N} \to p \to \mathbb{R}$. -/
theorem exists_norm_bilinearKalmanCov_le_of_orthogonal_observable
    (A : Matrix n n ℝ) (C₀ C₀_perp C₀_bar : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hC₀ : C₀ = C₀_perp + C₀_bar) (horth_bar : C₀_perpᵀ * C₀_bar = 0)
    (horth : ∀ k : p, C₀_perpᵀ * C k = 0) (hobs : Matrix.IsObservable A C₀_perp)
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (u : ℕ → p → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ, ‖bilinearKalmanCov A C₀ C covW covZ cov₀ u t‖ ≤ c := by
  obtain ⟨hcov₀, hcovW, hcovZ⟩ := isWellPosedNoiseCov_iff.mp hCov
  let B : ℕ → Matrix m n ℝ := fun t ↦ C₀_bar + ∑ k : p, u t k • C k
  have hH : ∀ t : ℕ, bilinearObsMatrix C₀ C (u t) = C₀_perp + B t := fun t ↦ by
    simp only [bilinearObsMatrix_def, hC₀, B, add_assoc]
  have horthB : ∀ t : ℕ, C₀_perpᵀ * B t = 0 := fun t ↦ by
    simp only [B, Matrix.mul_add, horth_bar, zero_add, Matrix.mul_sum, Matrix.mul_smul, horth,
      smul_zero, Finset.sum_const_zero]
  obtain ⟨c, hc0, hc⟩ :=
    ProbabilityTheory.exists_norm_predictorKalmanCovTV_le_of_orthogonal_isObservable
      A C₀_perp (fun t ↦ bilinearObsMatrix C₀ C (u t)) B hH horthB hobs
      hcov₀ hcovW hcovZ
  refine ⟨c, hc0, fun t ↦ ?_⟩
  rw [bilinearKalmanCov_eq_predictorKalmanCovTV]
  exact hc t

/-- **Proposition 1 (Repaired column-space orthogonal-projection statement)**: let
$C_0^\perp = \mathrm{colSpaceOrthProj}\; C\; C_0$ be the column-wise orthogonal projection of $C_0$
onto $(\mathrm{span}\{C_k(\cdot, j)\})^\perp$. If $(A, C_0^\perp)$ is observable and
$(\Sigma_0, \Sigma_w, \Sigma_z)$ is well-posed, then $\|\Sigma_{t|t-1}\|$ is uniformly bounded for
every input sequence $u : \mathbb{N} \to p \to \mathbb{R}$. -/
theorem exists_norm_bilinearKalmanCov_le_of_colSpace_orthogonal_observable
    (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hobs : Matrix.IsObservable A (colSpaceOrthProj C C₀))
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (u : ℕ → p → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ, ‖bilinearKalmanCov A C₀ C covW covZ cov₀ u t‖ ≤ c :=
  exists_norm_bilinearKalmanCov_le_of_orthogonal_observable A C₀ (colSpaceOrthProj C C₀)
    (C₀ - colSpaceOrthProj C C₀) C (by abel)
    (colSpaceOrthProj_transpose_mul_sub_eq_zero C C₀)
    (colSpaceOrthProj_transpose_mul_eq_zero C C₀) hobs hCov u

end OrthogonalChannels

section FrobeniusCounterexample

/-- State matrix $A = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$ for the
Frobenius trace-orthogonality counterexample. -/
def frobeniusCounterexampleA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
/-- Definitional formula for `frobeniusCounterexampleA`. -/
lemma frobeniusCounterexampleA_def :
    frobeniusCounterexampleA = Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ) := by rfl

/-- Baseline matrix $C_0 = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$ for
the Frobenius trace-orthogonality counterexample. -/
def frobeniusCounterexampleC₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
/-- Definitional formula for `frobeniusCounterexampleC₀`. -/
lemma frobeniusCounterexampleC₀_def :
    frobeniusCounterexampleC₀ =
      Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by rfl

/-- Bilinear slope $C_1 = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$ for
the Frobenius trace-orthogonality counterexample. -/
def frobeniusCounterexampleC : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
/-- Definitional formula for `frobeniusCounterexampleC`. -/
lemma frobeniusCounterexampleC_def (k : Fin 1) :
    frobeniusCounterexampleC k =
      Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by rfl

/-- Constant control input $u_t = -1$ annihilating the unstable direction $(1, 1)^\top$. -/
def frobeniusCounterexampleU : ℕ → Fin 1 → ℝ := fun _ _ ↦ -1
/-- Definitional formula for `frobeniusCounterexampleU`. -/
lemma frobeniusCounterexampleU_def (t : ℕ) (k : Fin 1) :
    frobeniusCounterexampleU t k = -1 := by rfl

/-- The pair $(A, C_0)$ is observable and satisfies Frobenius trace orthogonality
$\mathrm{tr}(C_0^\top C_1) = 0$. -/
theorem frobenius_trace_orthogonality_counterexample :
    (frobeniusCounterexampleC₀ᵀ * frobeniusCounterexampleC 0).trace = 0 ∧
      Matrix.IsObservable frobeniusCounterexampleA frobeniusCounterexampleC₀ := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, frobeniusCounterexampleC₀,
      frobeniusCounterexampleC, Fin.sum_univ_two]
  · rw [Matrix.isObservable_iff_posDef_observabilityGramian_card, Fintype.card_fin]
    set W := Matrix.observabilityGramian frobeniusCounterexampleA frobeniusCounterexampleC₀ 2
    have hSymm : W.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_observabilityGramian _ _ 2)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
    rw [star_trivial]
    have hWquad : x ⬝ᵥ (W *ᵥ x) = x 0 ^ 2 + (x 0 + x 1) ^ 2 := by
      dsimp only [W]
      rw [Matrix.dotProduct_observabilityGramian_mulVec, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [pow_zero, pow_one, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        frobeniusCounterexampleA, frobeniusCounterexampleC₀, Matrix.of_apply, Fin.sum_univ_two]
      norm_num; ring
    rw [hWquad]
    by_contra hle; push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private def frobeniusAlpha : ℕ → ℝ
  | 0 => 0
  | t + 1 => 4 * frobeniusAlpha t + 2

private lemma frobeniusAlpha_ge_nat (t : ℕ) : (t : ℝ) ≤ frobeniusAlpha t := by
  induction t with
  | zero => simp [frobeniusAlpha]
  | succ t ih => push_cast; dsimp only [frobeniusAlpha]; linarith [Nat.cast_nonneg (α := ℝ) t]

private lemma frobeniusCov_eq (t : ℕ) :
    bilinearKalmanCov frobeniusCounterexampleA frobeniusCounterexampleC₀
      frobeniusCounterexampleC (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      frobeniusCounterexampleU t =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + frobeniusAlpha t • frobeniusCounterexampleA := by
  let H := Matrix.of fun (i j : Fin 2) ↦
    if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 0 ∧ j = 1 then -1 else 0
  have hH : ∀ s : ℕ, bilinearObsMatrix frobeniusCounterexampleC₀ frobeniusCounterexampleC
      (frobeniusCounterexampleU s) = H := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, frobeniusCounterexampleC₀, frobeniusCounterexampleC, frobeniusCounterexampleU]
  have hAH : frobeniusCounterexampleA * Hᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, frobeniusCounterexampleA, H]
  have hAA : frobeniusCounterexampleA * frobeniusCounterexampleAᵀ =
      (2 : ℝ) • frobeniusCounterexampleA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, frobeniusCounterexampleA]
  have hAA' : frobeniusCounterexampleA * frobeniusCounterexampleA =
      (2 : ℝ) • frobeniusCounterexampleA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, frobeniusCounterexampleA]
  have hAAA : frobeniusCounterexampleA * frobeniusCounterexampleA * frobeniusCounterexampleAᵀ =
      (4 : ℝ) • frobeniusCounterexampleA := by
    rw [hAA', Matrix.smul_mul, hAA, smul_smul]; norm_num
  induction t with
  | zero => simp [frobeniusAlpha]
  | succ t ih =>
    rw [bilinearKalmanCov_succ, ih, bilinearKalmanCovStep_def,
      ProbabilityTheory.kalmanCovarianceStep_def, hH t]
    have hAPH : frobeniusCounterexampleA *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + frobeniusAlpha t • frobeniusCounterexampleA) * Hᵀ =
        0 := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
        Matrix.mul_assoc frobeniusCounterexampleA frobeniusCounterexampleA Hᵀ, hAH,
        Matrix.mul_zero, smul_zero, add_zero]
    simp only [hAPH, Matrix.zero_mul, sub_zero]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      hAA, hAAA, frobeniusAlpha]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Counterexample to Frobenius-orthogonality Proposition 1**: under well-posed noise
covariances $\Sigma_0 = \Sigma_w = \Sigma_z = I_2$, despite $\mathrm{tr}(C_0^\top C_1) = 0$ and
observability of $(A, C_0)$, the constant input $u_t = -1$ yields unbounded Kalman error
covariance $\|\Sigma_{t|t-1}\| \ge 1 + t \to \infty$. -/
theorem prop_perpendicular_frobenius_counterexample :
    IsWellPosedNoiseCov (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∀ c : ℝ, ∃ t : ℕ, c < ‖bilinearKalmanCov frobeniusCounterexampleA frobeniusCounterexampleC₀
        frobeniusCounterexampleC (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        frobeniusCounterexampleU t‖ := by
  refine ⟨isWellPosedNoiseCov_iff.mpr
      ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one, Matrix.PosDef.one⟩, fun c ↦ ?_⟩
  let t := Nat.ceil (max c 0)
  refine ⟨t, ?_⟩
  have hceil : max c 0 ≤ (t : ℝ) := Nat.le_ceil _
  have hnorm := entry_norm_le_opNorm (bilinearKalmanCov frobeniusCounterexampleA
    frobeniusCounterexampleC₀ frobeniusCounterexampleC (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) frobeniusCounterexampleU t) 0 0
  rw [frobeniusCov_eq]
  rw [frobeniusCov_eq, Real.norm_eq_abs, show ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      frobeniusAlpha t • frobeniusCounterexampleA) 0 0 = 1 + frobeniusAlpha t by
    simp [frobeniusCounterexampleA], abs_of_nonneg (by
      linarith [frobeniusAlpha_ge_nat t, Nat.cast_nonneg (α := ℝ) t])] at hnorm
  linarith [frobeniusAlpha_ge_nat t, le_max_left c 0]

end FrobeniusCounterexample

/-! ### Section 3: Boundary uniqueness and negative-$C_1$ sign counterexamples in Theorem 2 -/

section Theorem2EqualityBoundary

/-- Scalar stage-$0$ Bellman minimization objective
$f_0(u) = \alpha u^2 + 2 \beta \hat{x}_0 u + \frac{\gamma}{(C_0 + C_1 u)^2 + \kappa}$
from Eq. `(4.27)` (`newfile.tex:1500-1501`) of `arXiv:2504.11555v2`. -/
noncomputable def thm2Stage0Objective (α β γ κ C₀ C₁ xhat₀ u : ℝ) : ℝ :=
  α * u ^ 2 + 2 * β * xhat₀ * u + γ / ((C₀ + C₁ * u) ^ 2 + κ)

/-- Definitional formula for `thm2Stage0Objective`. -/
lemma thm2Stage0Objective_def (α β γ κ C₀ C₁ xhat₀ u : ℝ) :
    thm2Stage0Objective α β γ κ C₀ C₁ xhat₀ u =
      α * u ^ 2 + 2 * β * xhat₀ * u + γ / ((C₀ + C₁ * u) ^ 2 + κ) := by rfl

private lemma unitBench_riccati_and_lqg :
    let M1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    lqgRiccatiK M1 M1 M1 M1 M1 2 1 = (3 / 2 : ℝ) • M1 ∧
      lqgRiccatiP M1 M1 M1 M1 M1 2 1 = (1 / 2 : ℝ) • M1 ∧
      lqgPolicyInput M1 M1 M1 M1 M1 2 0 (fun _ ↦ 1) 0 = -3 / 5 := by
  let M1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hinv1 : (M1 + M1ᵀ * M1 * M1)⁻¹ = (1 / 2 : ℝ) • M1 := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [M1]; norm_num
  have hK1 : lqgRiccatiK M1 M1 M1 M1 M1 2 1 = (3 / 2 : ℝ) • M1 := by
    rw [lqgRiccatiK_of_lt _ _ _ _ _ (by norm_num), lqgRiccatiK_self, Matrix.riccatiStep_def,
      Matrix.lqrControlHessian_def, hinv1]
    ext i j; fin_cases i; fin_cases j; simp [M1]; norm_num
  have hP1 : lqgRiccatiP M1 M1 M1 M1 M1 2 1 = (1 / 2 : ℝ) • M1 := by
    rw [lqgRiccatiP_def, lqgRiccatiK_self, Matrix.lqrControlHessian_def, hinv1]
    ext i j; fin_cases i; fin_cases j; simp [M1]
  have huLQG : lqgPolicyInput M1 M1 M1 M1 M1 2 0 (fun _ ↦ 1) 0 = -3 / 5 := by
    have hinv2 : (M1 + M1ᵀ * ((3 / 2 : ℝ) • M1) * M1)⁻¹ = (2 / 5 : ℝ) • M1 :=
      Matrix.inv_eq_right_inv <| by
        ext i j; fin_cases i; fin_cases j; simp [M1]; norm_num
    rw [lqgPolicyInput_def, lqgGain_def, hK1, Matrix.lqrGain_def, Matrix.lqrControlHessian_def,
      hinv2]
    simp [M1, Matrix.mulVec, dotProduct]; norm_num
  exact ⟨hK1, hP1, huLQG⟩

/-- Concrete $1 \times 1$ instance attaining equality $\Sigma_z = C_1^2 A^2 \Sigma_0^2 P_1 /
(B^2 K_1 + R)$ with $C_0 = -u_0^{\mathrm{LQG}} C_1$, proving that $u_0^{\mathrm{LQG}} = -3/5$ is
the unique global minimizer of $f_0$ rather than a local maximizer. -/
theorem thm2_equality_uniqueness_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q_T : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let cov₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covW : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covZ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let xhat₀ : Fin 1 → ℝ := fun _ ↦ 1
    let uLQG : ℝ := lqgPolicyInput A B Q Q_T R 2 0 xhat₀ 0
    let K₁ : ℝ := lqgRiccatiK A B Q Q_T R 2 1 0 0
    let P₁ : ℝ := lqgRiccatiP A B Q Q_T R 2 1 0 0
    let α : ℝ := (B 0 0) ^ 2 * K₁ + R 0 0
    let β : ℝ := B 0 0 * K₁ * A 0 0
    let γ : ℝ := covZ 0 0 * (A 0 0) ^ 2 * P₁
    let κ : ℝ := covZ 0 0 * (cov₀ 0 0)⁻¹
    let C₁ : ℝ := 1
    let C₀ : ℝ := -uLQG * C₁
    IsWellPosedCostMatrices Q Q_T R ∧
      IsWellPosedNoiseCov cov₀ covW covZ ∧
      covZ 0 0 = C₁ ^ 2 * ((A 0 0) ^ 2 * (cov₀ 0 0) ^ 2 * P₁ / ((B 0 0) ^ 2 * K₁ + R 0 0)) ∧
      uLQG = -3 / 5 ∧
      (∀ u : ℝ, thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) uLQG ≤
        thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) u) ∧
      (∀ u : ℝ, thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) u =
        thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) uLQG → u = uLQG) := by
  let M1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  obtain ⟨hK1, hP1, huLQG⟩ := unitBench_riccati_and_lqg
  have hK00 : lqgRiccatiK M1 M1 M1 M1 M1 2 1 0 0 = 3 / 2 := by rw [hK1]; simp
  have hP00 : lqgRiccatiP M1 M1 M1 M1 M1 2 1 0 0 = 1 / 2 := by rw [hP1]; simp
  dsimp only
  refine ⟨isWellPosedCostMatrices_iff.mpr ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one⟩,
    isWellPosedNoiseCov_iff.mpr
      ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one, Matrix.PosDef.one.smul (by norm_num)⟩,
    ?_, huLQG, ?_⟩
  · rw [hK00, hP00]; simp; norm_num
  · rw [hK00, hP00, huLQG]
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]; norm_num
    have hdiff : ∀ u : ℝ,
        thm2Stage0Objective (5 / 2) (3 / 2) (1 / 10) (1 / 5) (3 / 5) 1 1 u -
          thm2Stage0Objective (5 / 2) (3 / 2) (1 / 10) (1 / 5) (3 / 5) 1 1 (-3 / 5) =
          (5 / 2) * (u + 3 / 5) ^ 4 / ((u + 3 / 5) ^ 2 + 1 / 5) := fun u ↦ by
      simp only [thm2Stage0Objective]; field_simp; ring
    refine ⟨fun u ↦ ?_, fun u heq ↦ ?_⟩
    · have hnn : 0 ≤ (5 / 2) * (u + 3 / 5) ^ 4 / ((u + 3 / 5) ^ 2 + 1 / 5) := by positivity
      linarith [hdiff u]
    · have hden : (u + 3 / 5) ^ 2 + 1 / 5 ≠ 0 := by positivity
      have hzero : (5 / 2) * (u + 3 / 5) ^ 4 / ((u + 3 / 5) ^ 2 + 1 / 5) = 0 := by
        linarith [hdiff u]
      have hnum : (5 / 2) * (u + 3 / 5) ^ 4 = 0 := (div_eq_zero_iff.mp hzero).resolve_right hden
      have hsq : (u + 3 / 5) ^ 2 = 0 := by nlinarith [sq_nonneg ((u + 3 / 5) ^ 2)]
      nlinarith [sq_nonneg (u + 3 / 5)]

/-- Concrete well-posed $1 \times 1$ instance with $C_1 = -1 < 0$ in the strict regime
$\alpha \kappa^2 < \gamma C_1^2$: the paper's un-absoluted inner radical
$-\kappa + C_1 \sqrt{\gamma / \alpha}$ (and its $C_0$-factored form) is strictly negative, so
the raw signed expression collapses by `Real.sqrt` totalization to $u_0^{\mathrm{LQG}}$ where $f_0$
is strictly suboptimal, whereas the $|C_1|$-repaired formulas are distinct strict global
minimizers. -/
theorem thm2_negative_C1_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q_T : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let cov₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covW : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covZ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let xhat₀ : Fin 1 → ℝ := fun _ ↦ 1
    let uLQG : ℝ := lqgPolicyInput A B Q Q_T R 2 0 xhat₀ 0
    let K₁ : ℝ := lqgRiccatiK A B Q Q_T R 2 1 0 0
    let P₁ : ℝ := lqgRiccatiP A B Q Q_T R 2 1 0 0
    let α : ℝ := (B 0 0) ^ 2 * K₁ + R 0 0
    let β : ℝ := B 0 0 * K₁ * A 0 0
    let γ : ℝ := covZ 0 0 * (A 0 0) ^ 2 * P₁
    let κ : ℝ := covZ 0 0 * (cov₀ 0 0)⁻¹
    let C₁ : ℝ := -1
    let C₀ : ℝ := -uLQG * C₁
    let uplus : ℝ :=
      -(β * xhat₀ 0 / α) + (1 / C₁) * Real.sqrt (-κ + |C₁| * Real.sqrt (γ / α))
    let uminus : ℝ :=
      -(β * xhat₀ 0 / α) - (1 / C₁) * Real.sqrt (-κ + |C₁| * Real.sqrt (γ / α))
    IsWellPosedCostMatrices Q Q_T R ∧
      IsWellPosedNoiseCov cov₀ covW covZ ∧
      (C₁ < 0 ∧ α * κ ^ 2 < γ * C₁ ^ 2) ∧
      -κ + C₁ * Real.sqrt (γ / α) < 0 ∧
      -(β * xhat₀ 0 / α) + (1 / C₁) * Real.sqrt (-κ + C₁ * Real.sqrt (γ / α)) = uLQG ∧
      -(β * xhat₀ 0 / α) - (1 / C₁) * Real.sqrt (-κ + C₁ * Real.sqrt (γ / α)) = uLQG ∧
      -(β * xhat₀ 0 / α) *
        (1 - (1 / C₀) * Real.sqrt (-κ + (α * C₀ / (β * xhat₀ 0)) * Real.sqrt (γ / α))) =
        uLQG ∧
      -(β * xhat₀ 0 / α) *
        (1 + (1 / C₀) * Real.sqrt (-κ + (α * C₀ / (β * xhat₀ 0)) * Real.sqrt (γ / α))) =
        uLQG ∧
      uplus ≠ uminus ∧
      thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) uplus <
        thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) uLQG ∧
      (∀ u : ℝ, thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) uplus ≤
        thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) u) ∧
      (∀ u : ℝ, thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) u =
        thm2Stage0Objective α β γ κ C₀ C₁ (xhat₀ 0) uplus ↔ u = uplus ∨ u = uminus) := by
  let M1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  obtain ⟨hK1, hP1, huLQG⟩ := unitBench_riccati_and_lqg
  have hK00 : lqgRiccatiK M1 M1 M1 M1 M1 2 1 0 0 = 3 / 2 := by rw [hK1]; simp
  have hP00 : lqgRiccatiP M1 M1 M1 M1 M1 2 1 0 0 = 1 / 2 := by rw [hP1]; simp
  refine ⟨isWellPosedCostMatrices_iff.mpr ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one⟩,
    isWellPosedNoiseCov_iff.mpr
      ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one, Matrix.PosDef.one.smul (by norm_num)⟩, ?_⟩
  dsimp only
  rw [hK00, hP00, huLQG]
  simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, abs_neg, abs_one]
  norm_num
  set r : ℝ := (Real.sqrt 50)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 = 1 / 50 := by
    simp only [r, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 50), one_div]
  have hrad_pos : 0 < -(1 / 10 : ℝ) + r := by
    have hsq : (1 / 10 : ℝ) ^ 2 < r ^ 2 := by rw [hr_sq]; norm_num
    nlinarith
  set ustar := Real.sqrt (-(1 / 10) + r)
  have hustar_pos : 0 < ustar := Real.sqrt_pos.mpr hrad_pos
  have hustar_sq : ustar ^ 2 = -(1 / 10) + r := Real.sq_sqrt hrad_pos.le
  have hsq_id : ∀ u : ℝ,
      thm2Stage0Objective (5 / 2) (3 / 2) (1 / 20) (1 / 10) (-(3 / 5)) (-1) 1 u -
        thm2Stage0Objective (5 / 2) (3 / 2) (1 / 20) (1 / 10) (-(3 / 5)) (-1) 1
          (-(3 / 5) + -ustar) =
        (5 / 2) / ((-(3 / 5) + -u) ^ 2 + 1 / 10) *
          (u - (-(3 / 5) + -ustar)) ^ 2 * (u - (-(3 / 5) + ustar)) ^ 2 := fun u ↦ by
    have hd1 : (-(3 / 5) + -u) ^ 2 + (1 / 10 : ℝ) ≠ 0 := by positivity
    have hd2 : (-(3 / 5) + (-1 : ℝ) * (-(3 / 5) + -ustar)) ^ 2 + (1 / 10 : ℝ) ≠ 0 := by
      positivity
    have hgam : (1 / 20 : ℝ) = (5 / 2) * (ustar ^ 2 + 1 / 10) ^ 2 := by
      rw [hustar_sq]; ring_nf; rw [hr_sq]; norm_num
    simp only [thm2Stage0Objective]; rw [hgam]; field_simp [hd1, hd2]; ring
  refine ⟨by linarith, Real.sqrt_eq_zero_of_nonpos (by linarith), by intro h; linarith, ?_, ?_, ?_⟩
  · have hpos : 0 < (5 / 2 : ℝ) / ((-(3 / 5) + -(3 / 5)) ^ 2 + 1 / 10) *
        ustar ^ 2 * ustar ^ 2 := by positivity
    have hval := hsq_id (-(3 / 5))
    rw [show (-(3 / 5 : ℝ)) - (-(3 / 5) + -ustar) = ustar by ring,
      show (-(3 / 5 : ℝ)) - (-(3 / 5) + ustar) = -ustar by ring, neg_sq] at hval
    linarith
  · intro u
    have hnn : 0 ≤ (5 / 2 : ℝ) / ((-(3 / 5) + -u) ^ 2 + 1 / 10) *
        (u - (-(3 / 5) + -ustar)) ^ 2 * (u - (-(3 / 5) + ustar)) ^ 2 := by positivity
    linarith [hsq_id u]
  · intro u
    have hcoeff : (5 / 2 : ℝ) / ((-(3 / 5) + -u) ^ 2 + 1 / 10) ≠ 0 := by positivity
    rw [← sub_eq_zero, hsq_id u, mul_eq_zero, mul_eq_zero]
    simp only [hcoeff, false_or, sq_eq_zero_iff, sub_eq_zero]

end Theorem2EqualityBoundary

/-! ### Section 4: Benchmark instantiations (Section 5.1) -/

section Benchmarks

/-- Scalar benchmark transition matrix $A = [0.9]$ (Section 5.1.1). -/
noncomputable def scalarBenchA : Matrix (Fin 1) (Fin 1) ℝ := (9 / 10 : ℝ) • 1
/-- Scalar benchmark input matrix $B = [1]$ (Section 5.1.1). -/
def scalarBenchB : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Scalar benchmark running state cost $Q = [1]$ (Section 5.1.1). -/
def scalarBenchQ : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Scalar benchmark terminal state cost $Q_T = [1]$ (Section 5.1.1). -/
def scalarBenchQT : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Scalar benchmark control cost $R = [1]$ (Section 5.1.1). -/
def scalarBenchR : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Scalar benchmark initial covariance $\Sigma_0 = [2]$ (Section 5.1.1). -/
def scalarBenchCov0 : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
/-- Scalar benchmark process noise covariance $\Sigma_w = [0.01]$ (Section 5.1.1). -/
noncomputable def scalarBenchCovW : Matrix (Fin 1) (Fin 1) ℝ := (1 / 100 : ℝ) • 1
/-- Scalar benchmark measurement noise covariance $\Sigma_z = [0.09]$ (Section 5.1.1). -/
noncomputable def scalarBenchCovZ : Matrix (Fin 1) (Fin 1) ℝ := (9 / 100 : ℝ) • 1

/-- Well-posedness of cost and covariance matrices for the Section 5.1.1 scalar benchmark. -/
theorem scalarBench_wellPosed :
    IsWellPosedCostMatrices scalarBenchQ scalarBenchQT scalarBenchR ∧
      IsWellPosedNoiseCov scalarBenchCov0 scalarBenchCovW scalarBenchCovZ :=
  ⟨isWellPosedCostMatrices_iff.mpr ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one⟩,
    isWellPosedNoiseCov_iff.mpr ⟨(Matrix.PosDef.one.smul (by norm_num)).posSemidef,
      (Matrix.PosDef.one.smul (by norm_num)).posSemidef,
      Matrix.PosDef.one.smul (by norm_num)⟩⟩

/-- Exact Riccati matrices $K_1 = 281/200$, $P_1 = 81/200$, and stage-$0$ LQG gain
$L_0 = -2529/4810$ for the Section 5.1.1 scalar benchmark. -/
theorem scalarBench_riccati_and_gain :
    lqgRiccatiK scalarBenchA scalarBenchB scalarBenchQ scalarBenchQT scalarBenchR 2 1 =
      (281 / 200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    lqgRiccatiP scalarBenchA scalarBenchB scalarBenchQ scalarBenchQT scalarBenchR 2 1 =
      (81 / 200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    lqgGain scalarBenchA scalarBenchB scalarBenchQ scalarBenchQT scalarBenchR 2 0 =
      (-2529 / 4810 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hinv1 : (scalarBenchR + scalarBenchBᵀ * scalarBenchQT * scalarBenchB)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [scalarBenchR, scalarBenchB, scalarBenchQT]; norm_num
  have hK1 : lqgRiccatiK scalarBenchA scalarBenchB scalarBenchQ scalarBenchQT scalarBenchR 2 1 =
      (281 / 200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [lqgRiccatiK_of_lt _ _ _ _ _ (by norm_num), lqgRiccatiK_self, Matrix.riccatiStep_def,
      Matrix.lqrControlHessian_def, hinv1]
    ext i j; fin_cases i; fin_cases j
    simp [scalarBenchA, scalarBenchB, scalarBenchQ, scalarBenchQT]; norm_num
  have hP1 : lqgRiccatiP scalarBenchA scalarBenchB scalarBenchQ scalarBenchQT scalarBenchR 2 1 =
      (81 / 200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [lqgRiccatiP_def, lqgRiccatiK_self, Matrix.lqrControlHessian_def, hinv1]
    ext i j; fin_cases i; fin_cases j; simp [scalarBenchA, scalarBenchB, scalarBenchQT]; norm_num
  refine ⟨hK1, hP1, ?_⟩
  have hinv2 : (scalarBenchR + scalarBenchBᵀ *
      ((281 / 200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * scalarBenchB)⁻¹ =
      (200 / 481 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [scalarBenchR, scalarBenchB]; norm_num
  rw [lqgGain_def, hK1, Matrix.lqrGain_def, Matrix.lqrControlHessian_def, hinv2]
  ext i j; fin_cases i; fin_cases j; simp [scalarBenchA, scalarBenchB]; norm_num

/-- Double-integrator state transition matrix $A = \bigl(\begin{smallmatrix} 1 & 0.3 \\ 0 & 1
\end{smallmatrix}\bigr)$ (Section 5.1.2). -/
noncomputable def doubleIntA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 3 / 10 else 0
/-- Double-integrator input matrix $B = \bigl(\begin{smallmatrix} 0 \\ 0.3 \end{smallmatrix}\bigr)$
(Section 5.1.2). -/
noncomputable def doubleIntB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 3 / 10 else 0
/-- Double-integrator baseline observation matrix $C_0 = 0 \in \mathbb{R}^{1 \times 2}$
(Section 5.1.2). -/
def doubleIntC₀ : Matrix (Fin 1) (Fin 2) ℝ := 0
/-- Double-integrator bilinear observation slope $C_1 = \bigl(\begin{smallmatrix} 1 & 0
\end{smallmatrix}\bigr)$ (Section 5.1.2). -/
def doubleIntC : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ :=
  fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0
/-- Double-integrator running state cost $Q = I_2$ (Section 5.1.2). -/
def doubleIntQ : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Double-integrator terminal state cost $Q_T = I_2$ (Section 5.1.2). -/
def doubleIntQT : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Double-integrator control cost $R = [1000]$ (Section 5.1.2). -/
def doubleIntR : Matrix (Fin 1) (Fin 1) ℝ := (1000 : ℝ) • 1
/-- Double-integrator initial covariance $\Sigma_0 = I_2$ (Section 5.1.2). -/
def doubleIntCov0 : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Double-integrator process noise covariance $\Sigma_w = 0.01 I_2$ (Section 5.1.2). -/
noncomputable def doubleIntCovW : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
/-- Double-integrator measurement noise covariance $\Sigma_z = [0.01]$ (Section 5.1.2). -/
noncomputable def doubleIntCovZ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 100 : ℝ) • 1

/-- Well-posedness of cost and covariance matrices for the Section 5.1.2 double integrator. -/
theorem doubleInt_wellPosed :
    IsWellPosedCostMatrices doubleIntQ doubleIntQT doubleIntR ∧
      IsWellPosedNoiseCov doubleIntCov0 doubleIntCovW doubleIntCovZ :=
  ⟨isWellPosedCostMatrices_iff.mpr
      ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num)⟩,
    isWellPosedNoiseCov_iff.mpr
      ⟨Matrix.PosSemidef.one, (Matrix.PosDef.one.smul (by norm_num)).posSemidef,
        Matrix.PosDef.one.smul (by norm_num)⟩⟩

/-- At zero control input $u = 0$, the double-integrator Kalman gain vanishes identically:
$L(0) = 0$. -/
theorem doubleInt_kalmanGain_zero_input (covX : Matrix (Fin 2) (Fin 2) ℝ) :
    bilinearKalmanGain doubleIntA doubleIntC₀ doubleIntC doubleIntCovZ covX 0 = 0 := by
  rw [bilinearKalmanGain_def, bilinearObsMatrix_zero_input]
  simp [doubleIntC₀]

/-- Under identically zero inputs $u_t = 0$, the double-integrator Kalman error covariance grows
unboundedly with $(\Sigma_{t|t-1})_{1,1} = 1 + t / 100$. -/
theorem doubleInt_unbounded_cov_zero_input (c : ℝ) :
    ∃ t : ℕ, c < ‖bilinearKalmanCov doubleIntA doubleIntC₀ doubleIntC
      doubleIntCovW doubleIntCovZ doubleIntCov0 (fun _ ↦ 0) t‖ := by
  set P := bilinearKalmanCov doubleIntA doubleIntC₀ doubleIntC
    doubleIntCovW doubleIntCovZ doubleIntCov0 (fun _ ↦ 0)
  have hdiag : ∀ t : ℕ, P t 1 1 = 1 + (t : ℝ) / 100 := by
    intro t; induction t with
    | zero => simp [P, doubleIntCov0]
    | succ t ih =>
      rw [show P (t + 1) = bilinearKalmanCovStep doubleIntA doubleIntC₀ doubleIntC
            doubleIntCovW doubleIntCovZ (P t) 0 from bilinearKalmanCov_succ _ _ _ _ _ _ _ t,
        bilinearKalmanCovStep_def, ProbabilityTheory.kalmanCovarianceStep_def,
        bilinearObsMatrix_zero_input]
      have hC0 : (doubleIntC₀)ᵀ = 0 := Matrix.transpose_zero
      have hA11 : (doubleIntA * P t * doubleIntAᵀ) 1 1 = P t 1 1 := by
        simp [Matrix.mul_apply, doubleIntA]
      have hW11 : doubleIntCovW 1 1 = 1 / 100 := by simp [doubleIntCovW]
      simp only [hC0, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.add_apply]
      rw [hA11, hW11, ih]; push_cast; ring
  refine ⟨Nat.ceil (100 * max c 0), ?_⟩
  have hceil : 100 * max c 0 ≤ (Nat.ceil (100 * max c 0) : ℝ) := Nat.le_ceil _
  have hnorm := entry_norm_le_opNorm (P (Nat.ceil (100 * max c 0))) 1 1
  rw [hdiag, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hnorm
  linarith [le_max_left c 0]

/-- Explicit deterministic $6 \times 6$ cyclic-shift state transition matrix $A$ instantiating
Section 5.1.3 (`n = 6, m = p = 3`). Whereas Section 5.1.3 samples random matrices
$(A, B, C_1, \dots, C_p)$, `orthBenchA`/`orthBenchB`/`orthBenchC₀Perp`/`orthBenchC` give an
explicit deterministic instance satisfying Proposition 1's orthogonal-channel condition. -/
def orthBenchA : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if (i.val + 1) % 6 = j.val then 1 else 0
/-- Deterministic orthogonal-channel benchmark input matrix $B \in \mathbb{R}^{6 \times 3}$
(`n = 6, m = p = 3`, corresponding to the Section 5.1.3 setup). -/
def orthBenchB : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
/-- Deterministic orthogonal-channel baseline observation matrix
$C_0^\perp \in \mathbb{R}^{3 \times 6}$ supported on output row $0$ and state coordinate $0$
(deterministic Section 5.1.3 instance with `n = 6, m = p = 3`). -/
def orthBenchC₀Perp : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
/-- Deterministic orthogonal-channel bilinear slopes $C_0, C_1, C_2 \in \mathbb{R}^{3 \times 6}$
supported on output rows $\{1, 2\}$, so $(C_0^\perp)^\top C_k = 0$ for all $k \in \mathrm{Fin}\; 3$
(deterministic Section 5.1.3 instance with `n = 6, m = p = 3`). -/
def orthBenchC : Fin 3 → Matrix (Fin 3) (Fin 6) ℝ :=
  fun k ↦ Matrix.of fun i j ↦ if i ≠ 0 ∧ j.val = 2 * k.val + (i.val - 1) then 1 else 0
/-- Orthogonal-channel running state cost $Q = I_6$ (Section 5.1.3). -/
def orthBenchQ : Matrix (Fin 6) (Fin 6) ℝ := 1
/-- Orthogonal-channel terminal state cost $Q_T = I_6$ (Section 5.1.3). -/
def orthBenchQT : Matrix (Fin 6) (Fin 6) ℝ := 1
/-- Orthogonal-channel control cost $R = I_3$ (Section 5.1.3). -/
def orthBenchR : Matrix (Fin 3) (Fin 3) ℝ := 1
/-- Orthogonal-channel initial covariance $\Sigma_0 = I_6$ (Section 5.1.3). -/
def orthBenchCov0 : Matrix (Fin 6) (Fin 6) ℝ := 1
/-- Orthogonal-channel process noise covariance $\Sigma_w = 0.01 I_6$ (Section 5.1.3). -/
noncomputable def orthBenchCovW : Matrix (Fin 6) (Fin 6) ℝ := (1 / 100 : ℝ) • 1
/-- Orthogonal-channel measurement noise covariance $\Sigma_z = 0.01 I_3$ (Section 5.1.3). -/
noncomputable def orthBenchCovZ : Matrix (Fin 3) (Fin 3) ℝ := (1 / 100 : ℝ) • 1

/-- Verification that the explicit deterministic $6 \times 6$ cyclic-shift instance (`n = 6,
m = p = 3`, instantiating Section 5.1.3 where the paper samples random matrices $(A, B, C_1, \dots,
C_p)$) satisfies cost/covariance well-posedness, column/range orthogonality
$(C_0^\perp)^\top C_k = 0$, and observability of $(A, C_0^\perp)$. -/
theorem orthBench_wellPosed_and_observable :
    IsWellPosedCostMatrices orthBenchQ orthBenchQT orthBenchR ∧
      IsWellPosedNoiseCov orthBenchCov0 orthBenchCovW orthBenchCovZ ∧
      (∀ k : Fin 3, orthBenchC₀Perpᵀ * orthBenchC k = 0) ∧
      Matrix.IsObservable orthBenchA orthBenchC₀Perp := by
  refine ⟨isWellPosedCostMatrices_iff.mpr ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one⟩,
    isWellPosedNoiseCov_iff.mpr
      ⟨Matrix.PosSemidef.one, (Matrix.PosDef.one.smul (by norm_num)).posSemidef,
        Matrix.PosDef.one.smul (by norm_num)⟩, ?_, ?_⟩
  · intro k; ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, orthBenchC₀Perp, orthBenchC, Fin.sum_univ_three]
  · rw [Matrix.isObservable_iff_posDef_observabilityGramian_card, Fintype.card_fin]
    have hCA : ∀ k : ℕ, orthBenchC₀Perp * orthBenchA ^ k =
        Matrix.of fun i j ↦ if i = 0 ∧ j.val = k % 6 then 1 else 0 := by
      intro k
      induction k with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [orthBenchC₀Perp]
      | succ k ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih]
        ext i j
        by_cases hi : i = 0
        · subst hi
          have hmod (a b : ℕ) (ha : a < 6) (hab : (a + 1) % 6 = b) :
              (if a = k % 6 then (1 : ℝ) else 0) = if b = (k + 1) % 6 then 1 else 0 := by
            split_ifs <;> first | rfl | omega
          fin_cases j <;> simp [Matrix.mul_apply, orthBenchA, Fin.sum_univ_six,
            hmod 5 0 (by decide) rfl, hmod 0 1 (by decide) rfl, hmod 1 2 (by decide) rfl,
            hmod 2 3 (by decide) rfl, hmod 3 4 (by decide) rfl, hmod 4 5 (by decide) rfl]
        · simp [Matrix.mul_apply, hi]
    have hW : Matrix.observabilityGramian orthBenchA orthBenchC₀Perp 6 =
        (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      rw [Matrix.observabilityGramian_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [hCA]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    rw [hW]
    exact Matrix.PosDef.one

/-- Uniform error covariance boundedness for the explicit deterministic $6 \times 6$ cyclic-shift
orthogonal-channel benchmark (`n = 6, m = p = 3`, Section 5.1.3) under any control input sequence
$u : \mathbb{N} \to \mathrm{Fin}\; 3 \to \mathbb{R}$. -/
theorem orthBench_bounded_cov (u : ℕ → Fin 3 → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ, ‖bilinearKalmanCov orthBenchA orthBenchC₀Perp orthBenchC
      orthBenchCovW orthBenchCovZ orthBenchCov0 u t‖ ≤ c := by
  obtain ⟨_, hCov, horth, hobs⟩ := orthBench_wellPosed_and_observable
  exact exists_norm_bilinearKalmanCov_le_of_orthogonal_observable
    orthBenchA orthBenchC₀Perp orthBenchC₀Perp 0 orthBenchC
    (add_zero _).symm (Matrix.mul_zero _) horth hobs hCov u

end Benchmarks

end Papers.arxiv_2504_11555
