module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Jeong, Alex Townsend, Christopher
   Wang, "Convergence of pivoted Cholesky for Lipschitz kernels", arXiv:2509.13582 (v3),
   https://arxiv.org/abs/2509.13582. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13582.CompletePivoting
public import Papers.arxiv_2509_13582.OtherPivoting

/-!
# Consequences of Pivoted Cholesky Convergence Rates

Formalization of Section 6 of Jeong, Townsend, and Wang
(`arXiv:2509.13582v3`):

1. **Matrix counterparts**:
   for an $m \times m$ symmetric positive definite matrix $A$ with discrete diagonal Lipschitz
   constant $G_A = \max_{i \ne j} |A_{i, i} - A_{i, j}| / |i - j|$ (`discreteDiagLipConst`,
   automatically strictly positive for $m \ge 2$ by `discreteDiagLipConst_pos_of_posDef`),
   embedding $\{0, \dots, m - 1\}$ into $\mathbb{R}^1$ and extending $A$ to a strictly positive
   definite kernel yields the $\mathcal{O}(n^{-1})$ entrywise maximum residual bound
   $\|A - A_n\|_{\max} \le \frac{4(m - 1)G_A}{n - 1}$ (`matrixCholeskyResidual_maxNorm_le`,
   `matrixCholeskyResidual_isBigO`) for $1 < n \le m$.
2. **Gaussian process regression**:
   exact identification of the noise-free Kriging posterior covariance `gprPosteriorCov` with the
   Schur-complement and pivoted Cholesky residuals (`gprPosteriorCov_eq_schurResidual`,
   `gprPosteriorCov_eq_choleskyResidual`) for a kernel strictly positive definite on $\Omega$,
   giving uniform posterior variance decay under complete pivoting
   (`gprPosteriorCov_supNorm_le_of_completePivoting`), local maximum volume pivoting
   (`gprPosteriorCov_supNorm_le_of_localMaxVol`), and uniform tensor-grid pivoting on $[0, 1]^d$
   (`gprPosteriorCov_supNorm_le_of_unitCube_grid`).
3. **P-greedy algorithm in the RKHS**:
   for a kernel $K$ strictly positive definite on $\Omega$, proof that
   $R_n(x, x) = (P_{S_n}(x))^2$ in the Kolmogorov reproducing kernel Hilbert space on $\Omega$
   (`choleskyResidual_diag_eq_powerFunction_sq`), equivalence between P-greedy selection and
   Cholesky complete pivoting (`isPGreedyPivots_iff_isCompletePivoting`), and the resulting
   $\mathcal{O}(n^{-1/d})$ power-function bound (`powerFunction_sq_supNorm_le_of_pGreedy`,
   `powerFunction_sq_isBigO_pGreedy`).

## Main declarations

* `Papers.arxiv_2509_13582.matrixMaxNorm`,
  `Papers.arxiv_2509_13582.discreteDiagLipConst`,
  `Papers.arxiv_2509_13582.discreteDiagLipConst_pos_of_posDef`,
  `Papers.arxiv_2509_13582.abs_diag_sub_le_discreteDiagLipConst`,
  `Papers.arxiv_2509_13582.matrixCholeskyResidual`,
  `Papers.arxiv_2509_13582.matrixCholeskyApprox`,
  `Papers.arxiv_2509_13582.finToEuclidean`,
  `Papers.arxiv_2509_13582.finToEuclideanCenter`,
  `Papers.arxiv_2509_13582.matrixEmbedKernel`,
  `Papers.arxiv_2509_13582.isStrictlyPosDefKernel_matrixEmbedKernel`
* `Papers.arxiv_2509_13582.matrixCholeskyResidual_maxNorm_le`,
  `Papers.arxiv_2509_13582.matrixCholeskyResidual_isBigO`
* `Papers.arxiv_2509_13582.gprPosteriorMean`,
  `Papers.arxiv_2509_13582.gprPosteriorCov`,
  `Papers.arxiv_2509_13582.gprPosteriorCov_eq_schurResidual`,
  `Papers.arxiv_2509_13582.gprPosteriorCov_eq_choleskyResidual`,
  `Papers.arxiv_2509_13582.gprPosteriorCov_supNorm_le_of_completePivoting`,
  `Papers.arxiv_2509_13582.gprPosteriorCov_supNorm_le_of_localMaxVol`,
  `Papers.arxiv_2509_13582.gprPosteriorCov_supNorm_le_of_unitCube_grid`
* `Papers.arxiv_2509_13582.choleskyResidual_diag_eq_powerFunction_sq`
* `Papers.arxiv_2509_13582.IsPGreedyPivots`,
  `Papers.arxiv_2509_13582.isPGreedyPivots_iff_isCompletePivoting`,
  `Papers.arxiv_2509_13582.powerFunction_sq_supNorm_eq`,
  `Papers.arxiv_2509_13582.powerFunction_sq_supNorm_le_of_pGreedy`,
  `Papers.arxiv_2509_13582.powerFunction_sq_isBigO_pGreedy`

## Source correspondence

`main.tex` (`arXiv:2509.13582v3`), Section 6:
* Section 6.1:
  `discreteDiagLipConst`, `discreteDiagLipConst_pos_of_posDef`,
  `matrixCholeskyResidual_maxNorm_le`, `matrixCholeskyResidual_isBigO`.
* Section 6.2:
  `gprPosteriorMean`, `gprPosteriorCov`, `gprPosteriorCov_eq_choleskyResidual`,
  `gprPosteriorCov_supNorm_le_of_completePivoting`, `gprPosteriorCov_supNorm_le_of_localMaxVol`,
  `gprPosteriorCov_supNorm_le_of_unitCube_grid`.
* Section 6.3:
  `choleskyResidual_diag_eq_powerFunction_sq`, `IsPGreedyPivots`,
  `isPGreedyPivots_iff_isCompletePivoting`, `powerFunction_sq_supNorm_le_of_pGreedy`.

## Formalization notes

* In Corollary 6.1 (`\label{cor:matrixversion}`, `main.tex:603`), the rank hypothesis is printed
  as `$1 < n \ge m$` instead of `$1 < n \le m$` (cf. `main.tex:142`); we formalize
  `1 < n` and `n ≤ m`.
* In Section 6.2 (`main.tex:619`), the right-hand factor in the posterior covariance formula is
  printed as `[K(x, x_i)]_{i=1}^n` instead of `[K(x_i, x')]_{i=1}^n`; we formalize the standard
  symmetric Schur-complement formula $K(x, x') - k_Z(x)^\top K_Z^{-1} k_Z(x')$.
-/

public section

open Matrix Set Function Filter

namespace Papers.arxiv_2509_13582

/-! ### 1. Matrix Counterparts -/

section MatrixCounterparts

/-- The entrywise maximum norm $\|M\|_{\max} = \max_{i, j} |M_{i, j}|$ of a real square matrix
$M \in \mathbb{R}^{m \times m}$, defined as `residualSupNorm Set.univ (fun i j ↦ M i j)`. -/
@[expose] noncomputable def matrixMaxNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  residualSupNorm (Set.univ : Set (Fin m)) (fun i j ↦ M i j)

/-- Definitional unfolding of `matrixMaxNorm`. -/
theorem matrixMaxNorm_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    matrixMaxNorm M = residualSupNorm (Set.univ : Set (Fin m)) (fun i j ↦ M i j) := rfl

/-- Nonnegativity of `matrixMaxNorm`. -/
theorem matrixMaxNorm_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ matrixMaxNorm M :=
  residualSupNorm_nonneg _ _

/-- Every entry of $M$ is bounded in absolute value by `matrixMaxNorm M`. -/
theorem abs_apply_le_matrixMaxNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    |M i j| ≤ matrixMaxNorm M := by
  have hbdd : BddAbove ((fun p : Fin m × Fin m ↦ |M p.1 p.2|) '' (Set.univ ×ˢ Set.univ)) :=
    (Set.toFinite _).bddAbove
  exact abs_apply_le_residualSupNorm hbdd (Set.mem_univ i) (Set.mem_univ j)

/-- Characterization of `matrixMaxNorm M ≤ C` for $m \ge 1$. -/
theorem matrixMaxNorm_le_iff {m : ℕ} (hm : 1 ≤ m) (M : Matrix (Fin m) (Fin m) ℝ) {C : ℝ} :
    matrixMaxNorm M ≤ C ↔ ∀ i j : Fin m, |M i j| ≤ C := by
  have hne : (Set.univ : Set (Fin m)).Nonempty := ⟨⟨0, hm⟩, Set.mem_univ _⟩
  have hbdd : BddAbove ((fun p : Fin m × Fin m ↦ |M p.1 p.2|) '' (Set.univ ×ˢ Set.univ)) :=
    (Set.toFinite _).bddAbove
  rw [matrixMaxNorm_def, residualSupNorm_le_iff hne hbdd]
  simp

/-- The discrete diagonal Lipschitz constant
$$G_A = \max_{i \ne j} \frac{|A_{i, i} - A_{i, j}|}{|i - j|}$$
of a square matrix $A \in \mathbb{R}^{m \times m}$, set to $0$ when $m < 2$. -/
noncomputable def discreteDiagLipConst {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if hm : 2 ≤ m then
    let offDiag : Finset (Fin m × Fin m) :=
      Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2
    have hoff : offDiag.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, hm⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
    offDiag.sup' hoff fun p ↦ |A p.1 p.1 - A p.1 p.2| / |(p.1 : ℝ) - (p.2 : ℝ)|
  else 0

/-- Nonnegativity of `discreteDiagLipConst`. -/
theorem discreteDiagLipConst_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ discreteDiagLipConst A := by
  dsimp only [discreteDiagLipConst]
  split_ifs with hm
  · set offDiag : Finset (Fin m × Fin m) :=
      Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2
    have hmem : (⟨0, by omega⟩, ⟨1, hm⟩) ∈ offDiag :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩
    exact le_trans (div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.le_sup' (fun p : Fin m × Fin m ↦
        |A p.1 p.1 - A p.1 p.2| / |(p.1 : ℝ) - (p.2 : ℝ)|) hmem)
  · exact le_rfl

/-- Discrete diagonal Lipschitz inequality $|A_{i, i} - A_{i, j}| \le G_A |i - j|$ for all
$i, j \in \mathrm{Fin}\,m$. -/
theorem abs_diag_sub_le_discreteDiagLipConst {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    |A i i - A i j| ≤ discreteDiagLipConst A * |(i : ℝ) - (j : ℝ)| := by
  by_cases hij : i = j
  · subst hij
    simp
  · have hm : 2 ≤ m := by
      have hcard : 2 ≤ Fintype.card (Fin m) :=
        Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩
      simpa using hcard
    have hne_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    have hne_real : (i : ℝ) ≠ (j : ℝ) := Nat.cast_injective.ne hne_nat
    have hden_pos : 0 < |(i : ℝ) - (j : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne_real)
    have hdiv_le : |A i i - A i j| / |(i : ℝ) - (j : ℝ)| ≤ discreteDiagLipConst A := by
      have h : discreteDiagLipConst A =
          (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).sup'
            ⟨(⟨0, by omega⟩, ⟨1, hm⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
            fun p ↦ |A p.1 p.1 - A p.1 p.2| / |(p.1 : ℝ) - (p.2 : ℝ)| := by
        dsimp only [discreteDiagLipConst]
        split_ifs
        rfl
      rw [h]
      have hmem : (i, j) ∈ Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      exact Finset.le_sup' (fun p : Fin m × Fin m ↦
        |A p.1 p.1 - A p.1 p.2| / |(p.1 : ℝ) - (p.2 : ℝ)|) hmem
    exact (div_le_iff₀ hden_pos).mp hdiv_le

/-- For $m \ge 2$ and a symmetric positive definite matrix $A \in \mathbb{R}^{m \times m}$,
the discrete diagonal Lipschitz constant $G_A$ is strictly positive. -/
theorem discreteDiagLipConst_pos_of_posDef {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    0 < discreteDiagLipConst A := by
  by_contra hle
  push Not at hle
  have hG0 : discreteDiagLipConst A = 0 := le_antisymm hle (discreteDiagLipConst_nonneg A)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h00 : A i₀ i₀ = A i₀ i₁ := by
    have h := abs_diag_sub_le_discreteDiagLipConst A i₀ i₁
    rw [hG0, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  have h11 : A i₁ i₁ = A i₁ i₀ := by
    have h := abs_diag_sub_le_discreteDiagLipConst A i₁ i₀
    rw [hG0, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  have h10 : A i₁ i₀ = A i₀ i₁ := by simpa using hA.isHermitian.apply i₀ i₁
  let v : Fin m → ℝ := fun i ↦ if i = i₀ then 1 else if i = i₁ then -1 else 0
  have hv : v ≠ 0 := by
    intro h0
    have hvi := congrFun h0 i₀
    simp [v] at hvi
  have hsum_v : ∀ f : Fin m → ℝ, (∑ j : Fin m, f j * v j) = f i₀ - f i₁ := by
    intro f
    have hterm : ∀ j : Fin m,
        f j * v j = (if j = i₀ then f j else 0) + (if j = i₁ then -f j else 0) := by
      intro j
      dsimp only [v]
      split_ifs with h1 h2 h2
      · exact (hi₀₁ (h1.symm.trans h2)).elim
      · ring
      · ring
      · ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hquad : star v ⬝ᵥ (A *ᵥ v) = 0 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec]
    have h1 : (∑ x : Fin m, v x * ∑ x_1 : Fin m, A x x_1 * v x_1) =
        ∑ x : Fin m, (∑ x_1 : Fin m, A x x_1 * v x_1) * v x := by
      refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [h1, hsum_v (fun x ↦ ∑ x_1 : Fin m, A x x_1 * v x_1), hsum_v (A i₀), hsum_v (A i₁),
      h00, h11, h10]
    ring
  linarith [(Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv]

/-- The $n$th pivoted Cholesky residual matrix $A - A_n \in \mathbb{R}^{m \times m}$ obtained
by applying $n$ steps of pivoted Cholesky to $A \in \mathbb{R}^{m \times m}$ along a pivot
sequence $p : \mathbb{N} \to \mathrm{Fin}\,m$. -/
@[expose] noncomputable def matrixCholeskyResidual {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (p : ℕ → Fin m) (n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ choleskyResidual (fun a b : Fin m ↦ A a b) p n i j

/-- Definitional unfolding of `matrixCholeskyResidual`. -/
theorem matrixCholeskyResidual_def {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (p : ℕ → Fin m) (n : ℕ) :
    matrixCholeskyResidual A p n =
      Matrix.of fun i j ↦ choleskyResidual (fun a b : Fin m ↦ A a b) p n i j := rfl

/-- Entrywise evaluation of `matrixCholeskyResidual`. -/
@[simp, grind =]
theorem matrixCholeskyResidual_apply {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (p : ℕ → Fin m) (n : ℕ) (i j : Fin m) :
    matrixCholeskyResidual A p n i j = choleskyResidual (fun a b : Fin m ↦ A a b) p n i j := rfl

/-- The rank-$n$ pivoted Cholesky approximant $A_n = A - R_n \in \mathbb{R}^{m \times m}$ of a
square matrix $A \in \mathbb{R}^{m \times m}$ along a pivot sequence
$p : \mathbb{N} \to \mathrm{Fin}\,m$. -/
@[expose] noncomputable def matrixCholeskyApprox {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (p : ℕ → Fin m) (n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  A - matrixCholeskyResidual A p n

/-- Definitional unfolding of `matrixCholeskyApprox`. -/
theorem matrixCholeskyApprox_def {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (p : ℕ → Fin m) (n : ℕ) :
    matrixCholeskyApprox A p n = A - matrixCholeskyResidual A p n := rfl

/-- Entrywise evaluation of `matrixCholeskyApprox`. -/
@[simp, grind =]
theorem matrixCholeskyApprox_apply {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (p : ℕ → Fin m) (n : ℕ) (i j : Fin m) :
    matrixCholeskyApprox A p n i j = choleskyApprox (fun a b : Fin m ↦ A a b) p n i j := rfl

/-- Isometric embedding of matrix indices $i \in \mathrm{Fin}\,m$ into $\mathbb{R}^1$ via
$i \mapsto (i : \mathbb{R})$. -/
@[expose] noncomputable def finToEuclidean {m : ℕ} (i : Fin m) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (i : ℝ)

/-- Definitional unfolding of `finToEuclidean`. -/
theorem finToEuclidean_def {m : ℕ} (i : Fin m) :
    finToEuclidean i = (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (i : ℝ) := rfl

/-- Coordinate evaluation of `finToEuclidean`. -/
@[simp, grind =]
theorem finToEuclidean_apply {m : ℕ} (i : Fin m) (k : Fin 1) :
    finToEuclidean i k = (i : ℝ) := rfl

/-- Injectivity of `finToEuclidean`. -/
theorem finToEuclidean_injective {m : ℕ} : Function.Injective (finToEuclidean (m := m)) := by
  intro i j hij
  have h0 : (i : ℝ) = (j : ℝ) := congrFun (congrArg (WithLp.equiv 2 (Fin 1 → ℝ)) hij) 0
  exact Fin.ext (Nat.cast_injective h0)

/-- Euclidean distance between `finToEuclidean i` and `finToEuclidean j` equals $|i - j|$. -/
theorem dist_finToEuclidean {m : ℕ} (i j : Fin m) :
    dist (finToEuclidean i) (finToEuclidean j) = |(i : ℝ) - (j : ℝ)| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- Midpoint center $((m - 1) / 2) \in \mathbb{R}^1$ of the embedded index grid
$\{0, \dots, m - 1\}$. -/
@[expose] noncomputable def finToEuclideanCenter (m : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ ((m : ℝ) - 1) / 2

/-- Every embedded index `finToEuclidean i` lies in the closed ball centered at
`finToEuclideanCenter m` of radius $(m - 1) / 2$. -/
theorem finToEuclidean_mem_closedBall {m : ℕ} (i : Fin m) :
    finToEuclidean i ∈ Metric.closedBall (finToEuclideanCenter m) (((m : ℝ) - 1) / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Real.sqrt_sq_eq_abs]
  change |(i : ℝ) - ((m : ℝ) - 1) / 2| ≤ ((m : ℝ) - 1) / 2
  rw [abs_le]
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hi_le : (i : ℝ) ≤ (m : ℝ) - 1 := by
    have hlt : (i : ℕ) + 1 ≤ m := i.isLt
    have hcast : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
    linarith
  constructor <;> linarith

/-- Extension of a matrix $A \in \mathbb{R}^{m \times m}$ to a kernel on $\mathbb{R}^1$ agreeing
with $A_{i, j}$ on `finToEuclidean i`, `finToEuclidean j` and equal to the Kronecker delta
outside `Set.range finToEuclidean`. -/
noncomputable def matrixEmbedKernel {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (if hx : ∃ i : Fin m, finToEuclidean i = x then
    if hy : ∃ j : Fin m, finToEuclidean j = y then A hx.choose hy.choose else 0
  else 0) + (if x = y ∧ x ∉ Set.range (finToEuclidean (m := m)) then 1 else 0)

/-- On embedded matrix indices, `matrixEmbedKernel A` recovers $A_{i, j}$. -/
@[simp, grind =]
theorem matrixEmbedKernel_fin {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    matrixEmbedKernel A (finToEuclidean i) (finToEuclidean j) = A i j := by
  have hx : ∃ a : Fin m, finToEuclidean a = finToEuclidean i := ⟨i, rfl⟩
  have hy : ∃ b : Fin m, finToEuclidean b = finToEuclidean j := ⟨j, rfl⟩
  have h2 :
      (if finToEuclidean i = finToEuclidean j ∧
          finToEuclidean i ∉ Set.range (finToEuclidean (m := m)) then (1 : ℝ) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ (h.2 ⟨i, rfl⟩).elim
  dsimp only [matrixEmbedKernel]
  rw [h2, add_zero, dite_eq_left hx, dite_eq_left hy]
  congr 1
  · exact finToEuclidean_injective hx.choose_spec
  · exact finToEuclidean_injective hy.choose_spec

private lemma matrixEmbedKernel_eq_zero_of_mem_of_notMem {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Set.range (finToEuclidean (m := m)))
    (hy : y ∉ Set.range (finToEuclidean (m := m))) :
    matrixEmbedKernel A x y = 0 := by
  have hy' : ¬ ∃ j : Fin m, finToEuclidean j = y := hy
  simp [matrixEmbedKernel, hy', hx]

private lemma matrixEmbedKernel_eq_zero_of_notMem_of_mem {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ Set.range (finToEuclidean (m := m)))
    (hy : y ∈ Set.range (finToEuclidean (m := m))) :
    matrixEmbedKernel A x y = 0 := by
  have hx' : ¬ ∃ i : Fin m, finToEuclidean i = x := hx
  have hne : x ≠ y := fun hxy ↦ hx (hxy ▸ hy)
  simp [matrixEmbedKernel, hx', hne]

private lemma matrixEmbedKernel_eq_ite_of_notMem {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ Set.range (finToEuclidean (m := m))) :
    matrixEmbedKernel A x y = if x = y then 1 else 0 := by
  have hx' : ¬ ∃ i : Fin m, finToEuclidean i = x := hx
  simp [matrixEmbedKernel, hx']

/-- When $A \in \mathbb{R}^{m \times m}$ is symmetric positive definite, `matrixEmbedKernel A` is
a strictly positive definite kernel on $\mathbb{R}^1$. -/
theorem isStrictlyPosDefKernel_matrixEmbedKernel {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    Matrix.IsStrictlyPosDefKernel (matrixEmbedKernel A) := by
  classical
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ Set.range (finToEuclidean (m := m))
    · obtain ⟨i, rfl⟩ := hx
      by_cases hy : y ∈ Set.range (finToEuclidean (m := m))
      · obtain ⟨j, rfl⟩ := hy
        rw [matrixEmbedKernel_fin, matrixEmbedKernel_fin]
        simpa using hA.isHermitian.apply j i
      · rw [matrixEmbedKernel_eq_zero_of_mem_of_notMem A ⟨i, rfl⟩ hy,
          matrixEmbedKernel_eq_zero_of_notMem_of_mem A hy ⟨i, rfl⟩]
    · by_cases hy : y ∈ Set.range (finToEuclidean (m := m))
      · rw [matrixEmbedKernel_eq_zero_of_notMem_of_mem A hx hy,
          matrixEmbedKernel_eq_zero_of_mem_of_notMem A hy hx]
      · rw [matrixEmbedKernel_eq_ite_of_notMem A hx, matrixEmbedKernel_eq_ite_of_notMem A hy]
        simp [eq_comm]
  · intro N u hu c hc
    let P : Fin (N + 1) → Prop := fun a ↦ u a ∈ Set.range (finToEuclidean (m := m))
    let S₁ : Finset (Fin (N + 1)) := Finset.univ.filter P
    let S₂ : Finset (Fin (N + 1)) := Finset.univ.filter fun a ↦ ¬ P a
    have hsplit_outer :
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          c a * c b * matrixEmbedKernel A (u a) (u b)) =
        (∑ a ∈ S₁, ∑ b : Fin (N + 1), c a * c b * matrixEmbedKernel A (u a) (u b)) +
          (∑ a ∈ S₂, ∑ b : Fin (N + 1), c a * c b * matrixEmbedKernel A (u a) (u b)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ P _).symm
    have hS₁_sum :
        (∑ a ∈ S₁, ∑ b : Fin (N + 1), c a * c b * matrixEmbedKernel A (u a) (u b)) =
        ∑ a ∈ S₁, ∑ b ∈ S₁, c a * c b * matrixEmbedKernel A (u a) (u b) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hpa : P a := (Finset.mem_filter.mp ha).2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      have hzero :
          (∑ b ∈ S₂, c a * c b * matrixEmbedKernel A (u a) (u b)) = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hpb : ¬ P b := (Finset.mem_filter.mp hb).2
        simp [matrixEmbedKernel_eq_zero_of_mem_of_notMem A hpa hpb]
      rw [hzero, add_zero]
    have hS₂_sum :
        (∑ a ∈ S₂, ∑ b : Fin (N + 1), c a * c b * matrixEmbedKernel A (u a) (u b)) =
        ∑ a ∈ S₂, (c a) ^ 2 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hpa : ¬ P a := (Finset.mem_filter.mp ha).2
      have hterm : ∀ b : Fin (N + 1),
          c a * c b * matrixEmbedKernel A (u a) (u b) = if a = b then (c a) ^ 2 else 0 := by
        intro b
        rw [matrixEmbedKernel_eq_ite_of_notMem A hpa]
        split_ifs with h1 h2 h2
        · subst h2; ring
        · exact (h2 (hu h1)).elim
        · exact (h1 (h2 ▸ rfl)).elim
        · ring
      simp [hterm]
    let φ : S₁ → Fin m := fun a ↦ (Finset.mem_filter.mp a.2).2.choose
    have hφ_spec : ∀ a : S₁, finToEuclidean (φ a) = u a.1 :=
      fun a ↦ (Finset.mem_filter.mp a.2).2.choose_spec
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      apply Subtype.ext
      apply hu
      rw [← hφ_spec a, ← hφ_spec b, hab]
    have hAsub_psd : (A.submatrix φ φ).PosSemidef := (hA.submatrix hφ_inj).posSemidef
    have hS₁_rewrite :
        (∑ a ∈ S₁, ∑ b ∈ S₁, c a * c b * matrixEmbedKernel A (u a) (u b)) =
        star (fun a : S₁ ↦ c a.1) ⬝ᵥ ((A.submatrix φ φ) *ᵥ fun a : S₁ ↦ c a.1) := by
      rw [← Finset.sum_coe_sort S₁ (fun a ↦ ∑ b ∈ S₁, c a * c b * matrixEmbedKernel A (u a) (u b))]
      simp_rw [← Finset.sum_coe_sort S₁ (fun b ↦ c _ * c b * matrixEmbedKernel A (u _) (u b))]
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hφ_spec a, ← hφ_spec b, matrixEmbedKernel_fin]
      ring
    have hS₁_nonneg :
        0 ≤ ∑ a ∈ S₁, ∑ b ∈ S₁, c a * c b * matrixEmbedKernel A (u a) (u b) := by
      rw [hS₁_rewrite]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAsub_psd).2 _
    have hS₂_nonneg : 0 ≤ ∑ a ∈ S₂, (c a) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ sq_nonneg (c a)
    rw [hsplit_outer, hS₁_sum, hS₂_sum]
    have hex : ∃ a₀ : Fin (N + 1), c a₀ ≠ 0 := Function.ne_iff.mp hc
    obtain ⟨a₀, ha₀⟩ := hex
    by_cases hp₀ : P a₀
    · have ha₀_S₁ : a₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hp₀⟩
      have hc₁_ne : (fun a : S₁ ↦ c a.1) ≠ 0 := fun h0 ↦
        ha₀ (congrFun h0 ⟨a₀, ha₀_S₁⟩)
      have hS₁_pos :
          0 < ∑ a ∈ S₁, ∑ b ∈ S₁, c a * c b * matrixEmbedKernel A (u a) (u b) := by
        rw [hS₁_rewrite]
        exact (Matrix.posDef_iff_dotProduct_mulVec.mp (hA.submatrix hφ_inj)).2 hc₁_ne
      linarith
    · have ha₀_S₂ : a₀ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hp₀⟩
      have hS₂_pos : 0 < ∑ a ∈ S₂, (c a) ^ 2 :=
        Finset.sum_pos' (fun a _ ↦ sq_nonneg (c a)) ⟨a₀, ha₀_S₂, sq_pos_of_ne_zero ha₀⟩
      linarith

private lemma choleskyResidual_matrixEmbedKernel_eq {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (p : ℕ → Fin m) (k : ℕ) (i j : Fin m) :
    choleskyResidual (matrixEmbedKernel A) (fun r ↦ finToEuclidean (p r)) k
      (finToEuclidean i) (finToEuclidean j) =
      choleskyResidual (fun a b : Fin m ↦ A a b) p k i j := by
  induction k generalizing i j with
  | zero => exact matrixEmbedKernel_fin A i j
  | succ k ih =>
    simp only [choleskyResidual_succ, ih]

/-- **Corollary 6.1**:
let $A \in \mathbb{R}^{m \times m}$ be symmetric positive definite with discrete diagonal Lipschitz
constant $G_A$, and let $A_n$ be the rank-$n$ pivoted Cholesky approximant with complete
pivoting. For every $1 < n \le m$,
$$\|A - A_n\|_{\max} \le \frac{4(m - 1)G_A}{n - 1}.$$ -/
theorem matrixCholeskyResidual_maxNorm_le {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef)
    (p : ℕ → Fin m) (hcp : IsCompletePivoting (Set.univ : Set (Fin m)) (fun a b ↦ A a b) p n)
    (hn_gt : 1 < n) (hnm : n ≤ m) :
    matrixMaxNorm (matrixCholeskyResidual A p n) ≤
      4 * ((m : ℝ) - 1) * discreteDiagLipConst A / ((n : ℝ) - 1) := by
  have hm2 : 2 ≤ m := Nat.lt_of_lt_of_le hn_gt hnm
  have hG : 0 < discreteDiagLipConst A := discreteDiagLipConst_pos_of_posDef hm2 hA
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 1)) := Set.range (finToEuclidean (m := m))
  let K₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := matrixEmbedKernel A
  let L₀ : ℝ := discreteDiagLipConst A
  let R₀ : ℝ := ((m : ℝ) - 1) / 2
  let c₀ : EuclideanSpace ℝ (Fin 1) := finToEuclideanCenter m
  let z₀ : ℕ → EuclideanSpace ℝ (Fin 1) := fun r ↦ finToEuclidean (p r)
  have hΩ_ne : Ω₀.Nonempty := ⟨finToEuclidean ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
  have hR : 0 < R₀ := by
    have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    dsimp only [R₀]
    linarith
  have hΩ_sub : Ω₀ ⊆ Metric.closedBall c₀ R₀ := by
    rintro _ ⟨i, rfl⟩
    exact finToEuclidean_mem_closedBall i
  have hK₀ : Matrix.IsStrictlyPosDefKernel (fun a b : Ω₀ ↦ K₀ a b) :=
    (isStrictlyPosDefKernel_matrixEmbedKernel hA).comp_injective Subtype.val_injective
  have hLip₀ : IsDiagonalLipschitz Ω₀ K₀ L₀ := by
    refine ⟨hG, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    dsimp only [K₀, L₀]
    rw [matrixEmbedKernel_fin, matrixEmbedKernel_fin, dist_finToEuclidean]
    exact abs_diag_sub_le_discreteDiagLipConst A i j
  have hcp₀ : IsCompletePivoting Ω₀ K₀ z₀ n := by
    refine ⟨fun k hk ↦ ⟨p k, rfl⟩, ?_⟩
    rintro k hk _ ⟨i, rfl⟩
    dsimp only [K₀, z₀]
    rw [choleskyResidual_matrixEmbedKernel_eq, choleskyResidual_matrixEmbedKernel_eq]
    exact hcp.2 k hk i (Set.mem_univ i)
  have hsup_eq :
      matrixMaxNorm (matrixCholeskyResidual A p n) =
        residualSupNorm Ω₀ (choleskyResidual K₀ z₀ n) := by
    rw [matrixMaxNorm_def, residualSupNorm_def, residualSupNorm_def]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_self, true_and, Prod.exists, Ω₀,
      Set.mem_range]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨finToEuclidean i, finToEuclidean j, ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩,
        by simp [K₀, z₀, choleskyResidual_matrixEmbedKernel_eq]⟩
    · rintro ⟨_, _, ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, rfl⟩
      exact ⟨i, j, by simp [K₀, z₀, choleskyResidual_matrixEmbedKernel_eq]⟩
  rw [hsup_eq]
  have hrate := residualSupNorm_le_of_completePivoting (le_refl 1) hn_gt hΩ_ne hR hΩ_sub
    hK₀ hLip₀ z₀ hcp₀
  have hpow : (n : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) = (n : ℝ) := by
    simp
  rw [hpow] at hrate
  calc
    residualSupNorm Ω₀ (choleskyResidual K₀ z₀ n)
      ≤ 8 * L₀ * R₀ / ((n : ℝ) - 1) := hrate
    _ = 4 * ((m : ℝ) - 1) * discreteDiagLipConst A / ((n : ℝ) - 1) := by
        dsimp only [L₀, R₀]; ring

private lemma choleskyResidual_fin_eq_zero_of_ge {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (p : ℕ → Fin m)
    (hcp : IsCompletePivoting (Set.univ : Set (Fin m)) (fun a b ↦ A a b) p m)
    {n : ℕ} (hmn : m ≤ n) (i j : Fin m) :
    choleskyResidual (fun a b : Fin m ↦ A a b) p n i j = 0 := by
  classical
  let Ω₁ : Set (Fin m) := Set.univ
  have hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω₁ ↦ A a.1 b.1) := by
    rw [Matrix.isStrictlyPosDefKernel_iff]
    refine ⟨fun a b ↦ by simpa using hA.isHermitian.apply b.1 a.1, fun N u hu c hc ↦ ?_⟩
    have hu' : Function.Injective (fun j : Fin (N + 1) ↦ (u j).1) :=
      Subtype.val_injective.comp hu
    have hsum_eq :
        (∑ j, ∑ k, c j * c k * A (u j).1 (u k).1) =
          star c ⬝ᵥ ((A.submatrix (fun j ↦ (u j).1) (fun j ↦ (u j).1)) *ᵥ c) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum_eq]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp (hA.submatrix hu')).2 hc
  have hz_mem : ∀ k < m, p k ∈ Ω₁ := fun k _ ↦ Set.mem_univ (p k)
  have hm_zero : ∀ a ∈ Ω₁, ∀ b ∈ Ω₁,
      choleskyResidual (fun x y : Fin m ↦ A x y) p m a b = 0 := by
    by_cases hpos : ∀ k < m,
        0 < choleskyResidual (fun x y : Fin m ↦ A x y) p k (p k) (p k)
    · have hinj : Set.InjOn p (Finset.range m) :=
        IsCompletePivoting.injOn_of_diag_pos_on hK hz_mem hpos
      have hcard : (Finset.image p (Finset.range m)).card = m := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have himg_eq : Finset.image p (Finset.range m) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      intro a ha b _
      have hb_mem : b ∈ Finset.image p (Finset.range m) := himg_eq ▸ Finset.mem_univ b
      obtain ⟨k, hk, hpk⟩ := Finset.mem_image.mp hb_mem
      rw [← hpk]
      exact choleskyResidual_pivot_right_on hK p m hinj hz_mem ha (Finset.mem_range.mp hk)
    · push Not at hpos
      let k₀ : ℕ := Nat.find hpos
      have hk₀_spec : k₀ < m ∧
          choleskyResidual (fun x y : Fin m ↦ A x y) p k₀ (p k₀) (p k₀) ≤ 0 :=
        Nat.find_spec hpos
      have hpos_lt : ∀ k < k₀,
          0 < choleskyResidual (fun x y : Fin m ↦ A x y) p k (p k) (p k) := by
        intro k hk
        by_contra hle
        push Not at hle
        exact Nat.find_min hpos hk ⟨hk.trans hk₀_spec.1, hle⟩
      have hz_k₀ : ∀ k < k₀, p k ∈ Ω₁ := fun k _ ↦ Set.mem_univ (p k)
      have hinj_k₀ : Set.InjOn p (Finset.range k₀) :=
        IsCompletePivoting.injOn_of_diag_pos_on hK hz_k₀ hpos_lt
      have hk₀_nonneg : 0 ≤ choleskyResidual (fun x y : Fin m ↦ A x y) p k₀ (p k₀) (p k₀) :=
        choleskyResidual_diag_nonneg_on hK p k₀ hinj_k₀ hz_k₀ (Set.mem_univ (p k₀))
      have hk₀_zero : choleskyResidual (fun x y : Fin m ↦ A x y) p k₀ (p k₀) (p k₀) = 0 :=
        le_antisymm hk₀_spec.2 hk₀_nonneg
      exact choleskyResidual_eq_zero_of_step_eq_zero hk₀_spec.1.le hz_mem
        (fun a ha b hb ↦ hcp.eq_zero_of_pivot_diag_eq_zero hK hk₀_spec.1 hk₀_zero ha hb)
  exact choleskyResidual_eq_zero_of_step_eq_zero hmn (fun k _ ↦ Set.mem_univ (p k))
    hm_zero i (Set.mem_univ i) j (Set.mem_univ j)

/-- **Corollary 6.1 (`\label{cor:matrixversion}`, asymptotic $\mathcal{O}(n^{-1})$ rate)**:
for a fixed $m \times m$ symmetric positive definite matrix $A$ under complete pivoting,
$\|A - A_n\|_{\max} = \mathcal{O}(n^{-1})$ as $n \to \infty$. -/
theorem matrixCholeskyResidual_isBigO {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (p : ℕ → Fin m)
    (hcp : ∀ n : ℕ, IsCompletePivoting (Set.univ : Set (Fin m)) (fun a b ↦ A a b) p n) :
    (fun n : ℕ ↦ matrixMaxNorm (matrixCholeskyResidual A p n)) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
  rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
  by_cases hm2 : 2 ≤ m
  · have hG : 0 < discreteDiagLipConst A := discreteDiagLipConst_pos_of_posDef hm2 hA
    have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
    refine ⟨8 * ((m : ℝ) - 1) * discreteDiagLipConst A, fun k hk ↦ ?_⟩
    have hk2 : 2 ≤ k := hn.trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hk2)
    rw [Real.norm_of_nonneg (matrixMaxNorm_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    by_cases hkm : k ≤ m
    · have hbound := matrixCholeskyResidual_maxNorm_le hA p (hcp k) hk2 hkm
      have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hden_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have hden_pos : 0 < (1 / 2 : ℝ) * (k : ℝ) := by positivity
      have hnum_nonneg : 0 ≤ 4 * ((m : ℝ) - 1) * discreteDiagLipConst A := by
        have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
        positivity
      calc
        matrixMaxNorm (matrixCholeskyResidual A p k)
          ≤ 4 * ((m : ℝ) - 1) * discreteDiagLipConst A / ((k : ℝ) - 1) := hbound
        _ ≤ 4 * ((m : ℝ) - 1) * discreteDiagLipConst A / ((1 / 2 : ℝ) * (k : ℝ)) :=
            div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_ge
        _ = 8 * ((m : ℝ) - 1) * discreteDiagLipConst A * ((k : ℝ))⁻¹ := by ring
    · have hzero_mat : matrixMaxNorm (matrixCholeskyResidual A p k) = 0 := by
        apply le_antisymm _ (matrixMaxNorm_nonneg _)
        rw [matrixMaxNorm_le_iff (by omega)]
        intro i j
        simp [choleskyResidual_fin_eq_zero_of_ge hA p (hcp m) (Nat.le_of_not_ge hkm) i j]
      rw [hzero_mat]
      have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      positivity
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ⟨0, fun k hk ↦ ?_⟩⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hn.trans hk))
    rw [Real.norm_of_nonneg (matrixMaxNorm_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), zero_mul]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · rw [matrixMaxNorm_def, Set.univ_eq_empty_iff.mpr Fin.isEmpty, residualSupNorm_empty]
    · rw [matrixMaxNorm_le_iff le_rfl]
      intro i j
      simp [choleskyResidual_fin_eq_zero_of_ge hA p (hcp 1) (by omega : 1 ≤ k) i j]

end MatrixCounterparts

/-! ### 2. Gaussian Process Regression -/

section GaussianProcessRegression

/-- The noise-free Gaussian process regression (Kriging) posterior mean
$$\mu_n(x) = \mu(x) + k_Z(x)^\top K_Z^{-1}(y - \mu|_Z)$$
conditioned on observations $(z_i, y_i)_{i \in \iota}$ under prior mean
$\mu : \Omega \to \mathbb{R}$ and covariance kernel $K : \Omega \times \Omega \to \mathbb{R}$. -/
@[expose] noncomputable def gprPosteriorMean {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Ω → ℝ) (K : Ω → Ω → ℝ) (z : ι → Ω) (y : ι → ℝ) (x : Ω) : ℝ :=
  μ x + dotProduct (fun i ↦ K x (z i))
    ((kernelGramMatrix K z)⁻¹ *ᵥ fun i ↦ y i - μ (z i))

/-- Definitional unfolding of `gprPosteriorMean`. -/
theorem gprPosteriorMean_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Ω → ℝ) (K : Ω → Ω → ℝ) (z : ι → Ω) (y : ι → ℝ) (x : Ω) :
    gprPosteriorMean μ K z y x =
      μ x + dotProduct (fun i ↦ K x (z i))
        ((kernelGramMatrix K z)⁻¹ *ᵥ fun i ↦ y i - μ (z i)) := rfl

/-- The noise-free Kriging posterior mean interpolates the observed values $y_j$ at every
observation site $z_j$ when $K_Z$ is positive definite (`main.tex:618, 626`). -/
theorem gprPosteriorMean_apply_node {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Ω → ℝ) (K : Ω → Ω → ℝ) (z : ι → Ω) (hKz : (kernelGramMatrix K z).PosDef)
    (y : ι → ℝ) (j : ι) :
    gprPosteriorMean μ K z y (z j) = y j := by
  have hunit : IsUnit (kernelGramMatrix K z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hKz.isUnit
  change μ (z j) +
    (kernelGramMatrix K z *ᵥ ((kernelGramMatrix K z)⁻¹ *ᵥ fun i ↦ y i - μ (z i))) j = y j
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  simp

/-- The noise-free Gaussian process regression (Kriging) posterior covariance
$$R_n(x, x') = K(x, x') - k_Z(x)^\top K_Z^{-1} k_Z(x')$$
conditioned on observation locations $z : \iota \to \Omega$ under covariance kernel
$K : \Omega \times \Omega \to \mathbb{R}$. -/
@[expose] noncomputable def gprPosteriorCov {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Ω → Ω → ℝ) (z : ι → Ω) (x x' : Ω) : ℝ :=
  K x x' - dotProduct (fun i ↦ K x (z i))
    ((kernelGramMatrix K z)⁻¹ *ᵥ fun i ↦ K (z i) x')

/-- Definitional unfolding of `gprPosteriorCov`. -/
theorem gprPosteriorCov_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Ω → Ω → ℝ) (z : ι → Ω) (x x' : Ω) :
    gprPosteriorCov K z x x' =
      K x x' - dotProduct (fun i ↦ K x (z i))
        ((kernelGramMatrix K z)⁻¹ *ᵥ fun i ↦ K (z i) x') := rfl

/-- The Gaussian process posterior covariance coincides with `schurResidual`. -/
theorem gprPosteriorCov_eq_schurResidual {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Ω → Ω → ℝ) (z : ι → Ω) (x x' : Ω) :
    gprPosteriorCov K z x x' = schurResidual K z x x' := rfl

/-- For a covariance kernel $K$ strictly positive definite on $\Omega$ and pairwise distinct
observation locations $z_0, \dots, z_{n-1} \in \Omega$, the Gaussian process posterior covariance
equals the $n$th Cholesky residual on $\Omega \times \Omega$
(`\label{sec:GaussianProcessRegression}`, `main.tex:622`). -/
theorem gprPosteriorCov_eq_choleskyResidual {E : Type*} {Ω : Set E} {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)) (z : ℕ → E) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) (hz : ∀ k < n, z k ∈ Ω)
    {x x' : E} (hx : x ∈ Ω) (hx' : x' ∈ Ω) :
    gprPosteriorCov K (fun i : Fin n ↦ z i) x x' = choleskyResidual K z n x x' := by
  let z_ext : ℕ → Ω := fun k ↦ if hk : k < n then ⟨z k, hz k hk⟩ else ⟨x, hx⟩
  have hz_ext : ∀ k < n, (z_ext k : E) = z k := fun k hk ↦ by simp [z_ext, hk]
  have hinj_ext : Set.InjOn z_ext (Finset.range n) := by
    intro a ha b hb hab
    have ha' : a < n := Finset.mem_range.mp ha
    have hb' : b < n := Finset.mem_range.mp hb
    apply hinj ha hb
    have hcoe := congrArg Subtype.val hab
    simpa [z_ext, ha', hb'] using hcoe
  have hgp_eq :
      gprPosteriorCov K (fun i : Fin n ↦ z i) x x' =
        gprPosteriorCov (fun a b : Ω ↦ K a b) (fun i : Fin n ↦ z_ext i)
          ⟨x, hx⟩ ⟨x', hx'⟩ := by
    rw [gprPosteriorCov_def, gprPosteriorCov_def]
    have hmat :
        kernelGramMatrix K (fun i : Fin n ↦ z i) =
          kernelGramMatrix (fun a b : Ω ↦ K a b) (fun i : Fin n ↦ z_ext i) := by
      ext a b
      simp only [kernelGramMatrix_apply, hz_ext a a.isLt, hz_ext b b.isLt]
    have hvec : (fun i : Fin n ↦ K (z i) x') = fun i : Fin n ↦ K (z_ext i).1 x' := by
      ext i
      simp only [hz_ext i i.isLt]
    rw [hmat, hvec]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hz_ext i i.isLt]
  rw [hgp_eq, gprPosteriorCov_eq_schurResidual,
    ← congrFun (congrFun (choleskyResidual_eq_schurResidual hK z_ext n hinj_ext) ⟨x, hx⟩) ⟨x', hx'⟩,
    ← choleskyResidual_eq_restrict hz hz_ext hx hx']

private lemma gprPosteriorCov_residualSupNorm_eq {E : Type*} (Ω : Set E) {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)) (z : ℕ → E) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) (hz : ∀ k < n, z k ∈ Ω) :
    residualSupNorm Ω (gprPosteriorCov K (fun i : Fin n ↦ z i)) =
      residualSupNorm Ω (choleskyResidual K z n) := by
  rw [residualSupNorm_def, residualSupNorm_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨x, x', ⟨hx, hx'⟩, rfl⟩
    exact ⟨x, x', ⟨hx, hx'⟩,
      by rw [gprPosteriorCov_eq_choleskyResidual hK z n hinj hz hx hx']⟩
  · rintro ⟨x, x', ⟨hx, hx'⟩, rfl⟩
    exact ⟨x, x', ⟨hx, hx'⟩,
      by rw [gprPosteriorCov_eq_choleskyResidual hK z n hinj hz hx hx']⟩

/-- **Uniform Gaussian process posterior covariance bound under complete pivoting**:
for $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^d$ ($d \ge 1$, $R > 0$) nonempty and a
diagonal-$L$-Lipschitz prior covariance kernel $K$ strictly positive definite on $\Omega$, after
$n \ge 2$ distinct complete-pivoting observations,
$$\|R_n\|_\infty \le \frac{8LR}{n^{1/d} - 1}.$$ -/
theorem gprPosteriorCov_supNorm_le_of_completePivoting {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hcp : IsCompletePivoting Ω K z n)
    (hinj : Set.InjOn z (Finset.range n)) :
    residualSupNorm Ω (gprPosteriorCov K (fun i : Fin n ↦ z i)) ≤
      8 * L * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) := by
  rw [gprPosteriorCov_residualSupNorm_eq Ω hK z n hinj hcp.1]
  exact residualSupNorm_le_of_completePivoting hd hn hΩ_ne hR hΩ_sub hK hLip z hcp

/-- **Uniform Gaussian process posterior covariance bound under local maximum volume pivoting**:
for $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^d$ ($d \ge 1$, $R > 0$) nonempty and a
diagonal-$L$-Lipschitz prior covariance kernel $K$ strictly positive definite on $\Omega$, after
$n \ge 2$ distinct local maximum volume observations (`main.tex:624`),
$$\|R_n\|_\infty \le \frac{8LR}{n^{1/d} - 1}.$$ -/
theorem gprPosteriorCov_supNorm_le_of_localMaxVol {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hinj : Set.InjOn z (Finset.range n))
    (hlmv : IsLocalMaxVolPivots Ω K z n) :
    residualSupNorm Ω (gprPosteriorCov K (fun i : Fin n ↦ z i)) ≤
      8 * L * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) := by
  rw [gprPosteriorCov_residualSupNorm_eq Ω hK z n hinj hlmv.1]
  exact residualSupNorm_le_of_localMaxVol hd hn hΩ_ne hR hΩ_sub hK hLip z hinj hlmv

/-- **Uniform Gaussian process posterior covariance bound on a uniform tensor grid**:
if $z_0, \dots, z_{n-1}$ ($n = m^d$, $m \ge 1$) enumerate the $m^d$-point tensor grid on $[0, 1]^d$,
then for a diagonal-$L$-Lipschitz prior covariance kernel $K$ strictly positive definite on
$[0, 1]^d$,
$$\|R_n\|_\infty \le 2L\sqrt{d}\,n^{-1/d}.$$ -/
theorem gprPosteriorCov_supNorm_le_of_unitCube_grid {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : unitCube d ↦ K a b))
    (hLip : IsDiagonalLipschitz (unitCube d) K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hinj : Set.InjOn z (Finset.range (m ^ d)))
    (hrange : z '' (Finset.range (m ^ d) : Set ℕ) = Set.range (unitCubeGridPoint d m)) :
    residualSupNorm (unitCube d) (gprPosteriorCov K (fun i : Fin (m ^ d) ↦ z i)) ≤
      2 * L * Real.sqrt d * ((m ^ d : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  have hz_mem : ∀ k < m ^ d, z k ∈ unitCube d := by
    intro k hk
    have hmem : z k ∈ z '' (Finset.range (m ^ d) : Set ℕ) :=
      ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
    rw [hrange] at hmem
    obtain ⟨a, ha⟩ := hmem
    rw [← ha]
    exact unitCubeGridPoint_mem_unitCube hm a
  rw [gprPosteriorCov_residualSupNorm_eq (unitCube d) hK z (m ^ d) hinj hz_mem]
  exact unitCube_grid_residualSupNorm_le hd hm hK hLip z hinj hrange

end GaussianProcessRegression

/-! ### 3. P-Greedy Algorithm -/

section PGreedy

private lemma choleskyResidual_diag_eq_powerFunction_sq_subtype {α : Type*} {K : α → α → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → α) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) (x : α) :
    let : RKHS ℝ hK.posSemidef.KolmogorovSpace α ℝ := hK.posSemidef.rkhs
    choleskyResidual K z n x x =
      (RKHS.powerFunction hK.posSemidef.KolmogorovSpace (fun i : Fin n ↦ z i) x) ^ 2 := by
  classical
  intro
  let zn : Fin n → α := fun i ↦ z i
  have hinj_fin : Function.Injective zn := by
    intro a b hab
    exact Fin.ext (hinj (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt) hab)
  have hcol_eq :
      RKHS.collocationMatrix hK.posSemidef.KolmogorovSpace zn = kernelGramMatrix K zn := by
    ext i j
    rw [RKHS.collocationMatrix_apply, Matrix.PosSemidef.rkhs_kernel_one]
    rfl
  have hcol_pd : (RKHS.collocationMatrix hK.posSemidef.KolmogorovSpace zn).PosDef := by
    rw [hcol_eq]
    exact hK.posDef_of_injective hinj_fin
  have hker_eval : ∀ i : Fin n,
      (RKHS.kerFun hK.posSemidef.KolmogorovSpace x 1) (zn i) =
        RKHS.kernel hK.posSemidef.KolmogorovSpace (zn i) x 1 :=
    fun i ↦ RKHS.kerFun_apply hK.posSemidef.KolmogorovSpace x 1 (zn i)
  have hnorm_sq : ‖RKHS.kerFun hK.posSemidef.KolmogorovSpace x 1‖ ^ 2 = K x x := by
    rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, RKHS.kerFun_apply,
      Matrix.PosSemidef.rkhs_kernel_one]
    simp
  have hkx : (fun i : Fin n ↦ K x (z i)) = fun i : Fin n ↦ K (z i) x :=
    funext fun i ↦ hK.symm x (z i)
  rw [choleskyResidual_eq_schurResidual hK z n hinj, schurResidual_def, nystromApprox_def,
    RKHS.powerFunction_eq_norm_sub_kernelInterpolant hcol_pd x,
    ← funext hker_eval,
    RKHS.norm_sub_kernelInterpolant_sq hcol_pd (RKHS.kerFun hK.posSemidef.KolmogorovSpace x 1),
    hnorm_sq, hcol_eq, hkx]
  congr 1
  simp only [hker_eval, Matrix.PosSemidef.rkhs_kernel_one, zn]

/-- **Lemma 6.2**:
for a kernel $K$ strictly positive definite on $\Omega \subseteq E$ and pairwise distinct pivots
$z_0, \dots, z_{n-1} \in \Omega$, the diagonal $n$th Cholesky residual at $x \in \Omega$ equals
the squared RKHS power function on $\Omega$:
$$R_n(x, x) = \big(P_{S_n}(x)\big)^2.$$ -/
theorem choleskyResidual_diag_eq_powerFunction_sq {E : Type*} (Ω : Set E) {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)) (z : ℕ → E) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) (hz : ∀ k < n, z k ∈ Ω)
    {x : E} (hx : x ∈ Ω) :
    let : RKHS ℝ hK.posSemidef.KolmogorovSpace Ω ℝ := hK.posSemidef.rkhs
    choleskyResidual K z n x x =
      (RKHS.powerFunction hK.posSemidef.KolmogorovSpace
        (fun i : Fin n ↦ ⟨z i, hz i i.isLt⟩) ⟨x, hx⟩) ^ 2 := by
  intro
  let z' : ℕ → Ω := fun k ↦ if hk : k < n then ⟨z k, hz k hk⟩ else ⟨x, hx⟩
  have hz' : ∀ k < n, (z' k : E) = z k := fun k hk ↦ by simp [z', hk]
  have hinj' : Set.InjOn z' (Finset.range n) := by
    intro a ha b hb hab
    have ha' : a < n := Finset.mem_range.mp ha
    have hb' : b < n := Finset.mem_range.mp hb
    apply hinj ha hb
    have hcoe := congrArg Subtype.val hab
    simpa [z', ha', hb'] using hcoe
  have hzn : (fun i : Fin n ↦ z' i) = (fun i : Fin n ↦ ⟨z i, hz i i.isLt⟩) := by
    ext i
    simp [z', i.isLt]
  rw [choleskyResidual_eq_restrict hz hz' hx hx,
    choleskyResidual_diag_eq_powerFunction_sq_subtype hK z' n hinj' ⟨x, hx⟩, hzn]

/-- The first $n$ pivots $z_0, \dots, z_{n-1}$ satisfy the *P-greedy selection rule* on
$\Omega \subseteq E$ for a kernel $K$ strictly positive definite on $\Omega$ if every
$z_k \in \Omega$ maximizes the RKHS power function $P_{S_k}(x)$ over $x \in \Omega$,
where $S_k = (z_0, \dots, z_{k-1})$ (`\label{sec:Pgreedy}`, `main.tex:682`). -/
@[expose] def IsPGreedyPivots {E : Type*} (Ω : Set E) {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)) (z : ℕ → E) (n : ℕ) : Prop :=
  let : RKHS ℝ hK.posSemidef.KolmogorovSpace Ω ℝ := hK.posSemidef.rkhs
  ∃ hz : ∀ k < n, z k ∈ Ω,
    ∀ (k : ℕ) (hk : k < n) (x : E) (hx : x ∈ Ω),
      RKHS.powerFunction hK.posSemidef.KolmogorovSpace
        (fun i : Fin k ↦ ⟨z i, hz i (i.isLt.trans hk)⟩) ⟨x, hx⟩ ≤
      RKHS.powerFunction hK.posSemidef.KolmogorovSpace
        (fun i : Fin k ↦ ⟨z i, hz i (i.isLt.trans hk)⟩) ⟨z k, hz k hk⟩

/-- Definitional unfolding of `IsPGreedyPivots`. -/
theorem isPGreedyPivots_def {E : Type*} (Ω : Set E) {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)) (z : ℕ → E) (n : ℕ) :
    IsPGreedyPivots Ω hK z n ↔
      let : RKHS ℝ hK.posSemidef.KolmogorovSpace Ω ℝ := hK.posSemidef.rkhs
      ∃ hz : ∀ k < n, z k ∈ Ω,
        ∀ (k : ℕ) (hk : k < n) (x : E) (hx : x ∈ Ω),
          RKHS.powerFunction hK.posSemidef.KolmogorovSpace
            (fun i : Fin k ↦ ⟨z i, hz i (i.isLt.trans hk)⟩) ⟨x, hx⟩ ≤
          RKHS.powerFunction hK.posSemidef.KolmogorovSpace
            (fun i : Fin k ↦ ⟨z i, hz i (i.isLt.trans hk)⟩) ⟨z k, hz k hk⟩ :=
  Iff.rfl

/-- Characterization of `IsPGreedyPivots`. -/
@[simp, grind =]
theorem isPGreedyPivots_iff {E : Type*} {Ω : Set E} {K : E → E → ℝ}
    {hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)} {z : ℕ → E} {n : ℕ} :
    IsPGreedyPivots Ω hK z n ↔
      let : RKHS ℝ hK.posSemidef.KolmogorovSpace Ω ℝ := hK.posSemidef.rkhs
      ∃ hz : ∀ k < n, z k ∈ Ω,
        ∀ (k : ℕ) (hk : k < n) (x : E) (hx : x ∈ Ω),
          RKHS.powerFunction hK.posSemidef.KolmogorovSpace
            (fun i : Fin k ↦ ⟨z i, hz i (i.isLt.trans hk)⟩) ⟨x, hx⟩ ≤
          RKHS.powerFunction hK.posSemidef.KolmogorovSpace
            (fun i : Fin k ↦ ⟨z i, hz i (i.isLt.trans hk)⟩) ⟨z k, hz k hk⟩ :=
  Iff.rfl

/-- **Equivalence of P-greedy selection and Cholesky complete pivoting
(`\label{sec:Pgreedy}`, `main.tex:680-688`)**:
for a kernel $K$ strictly positive definite on $\Omega$ and pairwise distinct pivots
$z_0, \dots, z_{n-1}$, P-greedy selection is equivalent to complete pivoting:
`IsPGreedyPivots Ω hK z n ↔ IsCompletePivoting Ω K z n`. -/
theorem isPGreedyPivots_iff_isCompletePivoting {E : Type*} (Ω : Set E) {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)) (z : ℕ → E) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) :
    IsPGreedyPivots Ω hK z n ↔ IsCompletePivoting Ω K z n := by
  let : RKHS ℝ hK.posSemidef.KolmogorovSpace Ω ℝ := hK.posSemidef.rkhs
  rw [isPGreedyPivots_iff, isCompletePivoting_iff]
  constructor
  · rintro ⟨hz, hpg⟩
    refine ⟨hz, fun k hk x hx ↦ ?_⟩
    have hinj_k : Set.InjOn z (Finset.range k) :=
      hinj.mono (Finset.range_mono (Nat.le_of_lt hk))
    have hz_k : ∀ j < k, z j ∈ Ω := fun j hj ↦ hz j (hj.trans hk)
    rw [choleskyResidual_diag_eq_powerFunction_sq Ω hK z k hinj_k hz_k hx,
      choleskyResidual_diag_eq_powerFunction_sq Ω hK z k hinj_k hz_k (hz k hk)]
    exact (sq_le_sq₀
      (RKHS.powerFunction_nonneg (H := hK.posSemidef.KolmogorovSpace)
        (fun i : Fin k ↦ ⟨z i, hz_k i i.isLt⟩) ⟨x, hx⟩)
      (RKHS.powerFunction_nonneg (H := hK.posSemidef.KolmogorovSpace)
        (fun i : Fin k ↦ ⟨z i, hz_k i i.isLt⟩) ⟨z k, hz k hk⟩)).mpr (hpg k hk x hx)
  · rintro ⟨hz, hcp⟩
    refine ⟨hz, fun k hk x hx ↦ ?_⟩
    have hinj_k : Set.InjOn z (Finset.range k) :=
      hinj.mono (Finset.range_mono (Nat.le_of_lt hk))
    have hz_k : ∀ j < k, z j ∈ Ω := fun j hj ↦ hz j (hj.trans hk)
    have hle := hcp k hk x hx
    rw [choleskyResidual_diag_eq_powerFunction_sq Ω hK z k hinj_k hz_k hx,
      choleskyResidual_diag_eq_powerFunction_sq Ω hK z k hinj_k hz_k (hz k hk)] at hle
    exact (sq_le_sq₀
      (RKHS.powerFunction_nonneg (H := hK.posSemidef.KolmogorovSpace)
        (fun i : Fin k ↦ ⟨z i, hz_k i i.isLt⟩) ⟨x, hx⟩)
      (RKHS.powerFunction_nonneg (H := hK.posSemidef.KolmogorovSpace)
        (fun i : Fin k ↦ ⟨z i, hz_k i i.isLt⟩) ⟨z k, hz k hk⟩)).mp hle

/-- Identity $\|P_{S_n}\|_\infty^2 = \|R_n\|_\infty$ (`main.tex:692`) between the supremum of
the squared RKHS power function on $\Omega$ and the supremum norm of the $n$th Cholesky residual
for pairwise distinct pivots $z_0, \dots, z_{n-1} \in \Omega$. -/
theorem powerFunction_sq_supNorm_eq {E : Type*} (Ω : Set E) [DecidablePred (· ∈ Ω)]
    {K : E → E → ℝ} (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (n : ℕ) (hinj : Set.InjOn z (Finset.range n)) (hz : ∀ k < n, z k ∈ Ω) :
    let : RKHS ℝ hK.posSemidef.KolmogorovSpace Ω ℝ := hK.posSemidef.rkhs
    residualSupNorm Ω (fun x _ ↦
      if hx : x ∈ Ω then
        (RKHS.powerFunction hK.posSemidef.KolmogorovSpace
          (fun i : Fin n ↦ ⟨z i, hz i i.isLt⟩) ⟨x, hx⟩) ^ 2
      else 0) =
      residualSupNorm Ω (choleskyResidual K z n) := by
  classical
  intro
  let RP : E → E → ℝ := fun x _ ↦
    if hx : x ∈ Ω then
      (RKHS.powerFunction hK.posSemidef.KolmogorovSpace
        (fun i : Fin n ↦ ⟨z i, hz i i.isLt⟩) ⟨x, hx⟩) ^ 2
    else 0
  change residualSupNorm Ω RP = residualSupNorm Ω (choleskyResidual K z n)
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp
  · have hdiag_eq : ∀ {x : E} (hx : x ∈ Ω) (y : E), |RP x y| = choleskyResidual K z n x x := by
      intro x hx _
      dsimp only [RP]
      rw [dite_eq_left hx, abs_of_nonneg (sq_nonneg _),
        choleskyResidual_diag_eq_powerFunction_sq Ω hK z n hinj hz hx]
    by_cases hbddR : BddAbove ((fun p : E × E ↦ |choleskyResidual K z n p.1 p.2|) '' (Ω ×ˢ Ω))
    · have hbddP : BddAbove ((fun p : E × E ↦ |RP p.1 p.2|) '' (Ω ×ˢ Ω)) := by
        obtain ⟨C, hC⟩ := hbddR
        refine ⟨C, ?_⟩
        rintro _ ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
        dsimp only
        rw [hdiag_eq hx y]
        have hmem : choleskyResidual K z n x x ∈
            (fun p : E × E ↦ |choleskyResidual K z n p.1 p.2|) '' (Ω ×ˢ Ω) :=
          ⟨(x, x), ⟨hx, hx⟩,
            abs_of_nonneg (choleskyResidual_diag_nonneg_on hK z n hinj hz hx)⟩
        exact hC hmem
      apply le_antisymm
      · rw [residualSupNorm_le_iff hΩ_ne hbddP]
        intro x hx y _
        rw [hdiag_eq hx y]
        exact (le_abs_self _).trans (abs_apply_le_residualSupNorm hbddR hx hx)
      · rw [residualSupNorm_le_iff hΩ_ne hbddR]
        intro x hx y hy
        have hx_le : choleskyResidual K z n x x ≤ residualSupNorm Ω RP := by
          rw [← hdiag_eq hx x]
          exact abs_apply_le_residualSupNorm hbddP hx hx
        have hy_le : choleskyResidual K z n y y ≤ residualSupNorm Ω RP := by
          rw [← hdiag_eq hy y]
          exact abs_apply_le_residualSupNorm hbddP hy hy
        have hx_nonneg : 0 ≤ choleskyResidual K z n x x :=
          choleskyResidual_diag_nonneg_on hK z n hinj hz hx
        have hy_nonneg : 0 ≤ choleskyResidual K z n y y :=
          choleskyResidual_diag_nonneg_on hK z n hinj hz hy
        have hM_nonneg : 0 ≤ residualSupNorm Ω RP := residualSupNorm_nonneg _ _
        calc
          |choleskyResidual K z n x y|
            ≤ Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) :=
              abs_choleskyResidual_le_sqrt_mul_on hK z n hinj hz hx hy
          _ ≤ Real.sqrt (residualSupNorm Ω RP * residualSupNorm Ω RP) :=
              Real.sqrt_le_sqrt (mul_le_mul hx_le hy_le hy_nonneg hM_nonneg)
          _ = residualSupNorm Ω RP := Real.sqrt_mul_self hM_nonneg
    · have hnotbddP : ¬ BddAbove ((fun p : E × E ↦ |RP p.1 p.2|) '' (Ω ×ˢ Ω)) := by
        intro ⟨C, hC⟩
        apply hbddR
        refine ⟨max C 0, ?_⟩
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        have hx_le : choleskyResidual K z n x x ≤ max C 0 := by
          rw [← hdiag_eq hx x]
          exact (hC ⟨(x, x), ⟨hx, hx⟩, rfl⟩).trans (le_max_left C 0)
        have hy_le : choleskyResidual K z n y y ≤ max C 0 := by
          rw [← hdiag_eq hy y]
          exact (hC ⟨(y, y), ⟨hy, hy⟩, rfl⟩).trans (le_max_left C 0)
        have hx_nonneg : 0 ≤ choleskyResidual K z n x x :=
          choleskyResidual_diag_nonneg_on hK z n hinj hz hx
        have hy_nonneg : 0 ≤ choleskyResidual K z n y y :=
          choleskyResidual_diag_nonneg_on hK z n hinj hz hy
        calc
          |choleskyResidual K z n x y|
            ≤ Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) :=
              abs_choleskyResidual_le_sqrt_mul_on hK z n hinj hz hx hy
          _ ≤ Real.sqrt (max C 0 * max C 0) :=
              Real.sqrt_le_sqrt (mul_le_mul hx_le hy_le hy_nonneg (le_max_right C 0))
          _ = max C 0 := Real.sqrt_mul_self (le_max_right C 0)
      rw [residualSupNorm_def, residualSupNorm_def,
        Real.sSup_of_not_bddAbove hnotbddP, Real.sSup_of_not_bddAbove hbddR]

/-- **Power-function convergence bound for the P-greedy algorithm (`main.tex:691-693`)**:
let $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^d$ ($d \ge 1$, $R > 0$) be nonempty and
let $K$ be a kernel strictly positive definite on $\Omega$ satisfying `IsDiagonalLipschitz Ω K L`.
For $n \ge 2$ distinct P-greedy pivots $z_0, \dots, z_{n-1}$,
$$\|P_{S_n}\|_\infty^2 \le \frac{8LR}{n^{1/d} - 1}.$$ -/
theorem powerFunction_sq_supNorm_le_of_pGreedy {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [DecidablePred (· ∈ Ω)] (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hpg : IsPGreedyPivots Ω hK z n)
    (hinj : Set.InjOn z (Finset.range n)) :
    let : RKHS ℝ hK.posSemidef.KolmogorovSpace Ω ℝ := hK.posSemidef.rkhs
    residualSupNorm Ω (fun x _ ↦
      if hx : x ∈ Ω then
        (RKHS.powerFunction hK.posSemidef.KolmogorovSpace
          (fun i : Fin n ↦ ⟨z i, hpg.1 i i.isLt⟩) ⟨x, hx⟩) ^ 2
      else 0) ≤
      8 * L * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) := by
  intro
  rw [powerFunction_sq_supNorm_eq Ω hK z n hinj hpg.1]
  have hcp : IsCompletePivoting Ω K z n :=
    (isPGreedyPivots_iff_isCompletePivoting Ω hK z n hinj).mp hpg
  exact residualSupNorm_le_of_completePivoting hd hn hΩ_ne hR hΩ_sub hK hLip z hcp

/-- **Asymptotic $\mathcal{O}(n^{-1/d})$ power-function decay for P-greedy (`main.tex:692`)**:
under the hypotheses of `powerFunction_sq_supNorm_le_of_pGreedy`, if $z$ is an injective P-greedy
sequence at all steps, then $\|P_{S_n}\|_\infty^2 = \mathcal{O}(n^{-1/d})$ as $n \to \infty$. -/
theorem powerFunction_sq_isBigO_pGreedy {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [DecidablePred (· ∈ Ω)] (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hpg : ∀ n : ℕ, IsPGreedyPivots Ω hK z n)
    (hinj : Function.Injective z) :
    let : RKHS ℝ hK.posSemidef.KolmogorovSpace Ω ℝ := hK.posSemidef.rkhs
    (fun n : ℕ ↦ residualSupNorm Ω (fun x _ ↦
      if hx : x ∈ Ω then
        (RKHS.powerFunction hK.posSemidef.KolmogorovSpace
          (fun i : Fin n ↦ ⟨z i, (hpg n).1 i i.isLt⟩) ⟨x, hx⟩) ^ 2
      else 0)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by
  intro
  have hcp : ∀ n : ℕ, IsCompletePivoting Ω K z n := fun n ↦
    (isPGreedyPivots_iff_isCompletePivoting Ω hK z n hinj.injOn).mp (hpg n)
  have hcongr :
      (fun n : ℕ ↦ residualSupNorm Ω (fun x _ ↦
        if hx : x ∈ Ω then
          (RKHS.powerFunction hK.posSemidef.KolmogorovSpace
            (fun i : Fin n ↦ ⟨z i, (hpg n).1 i i.isLt⟩) ⟨x, hx⟩) ^ 2
        else 0)) =
      (fun n : ℕ ↦ residualSupNorm Ω (choleskyResidual K z n)) := by
    ext n
    exact powerFunction_sq_supNorm_eq Ω hK z n hinj.injOn (hpg n).1
  rw [hcongr]
  exact residualSupNorm_isBigO_completePivoting hd hΩ_ne hR hΩ_sub hK hLip z hcp

end PGreedy

end Papers.arxiv_2509_13582
