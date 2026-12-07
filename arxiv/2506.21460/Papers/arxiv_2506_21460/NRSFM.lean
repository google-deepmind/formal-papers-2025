module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Wainwright, "Wild refitting for
   black box prediction", arXiv:2506.21460 (v1), https://arxiv.org/abs/2506.21460. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21460.GeneralNoiseGuarantees
public import Papers.arxiv_2506_21460.MasterBound
public import PaperLib.Analysis.Matrix.NuclearNorm
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Non-Rigid Structure from Motion (NRSFM) via Nuclear-Norm Wild Refitting

This module formalizes, under standard Lean axioms, Section 4.1 of Martin J. Wainwright, *"Wild
refitting for
black box prediction"* (`arXiv:2506.21460v2`):

1. **Nuclear-norm constrained shape recovery**: nuclear-norm balls via `Matrix.nuclearNorm`,
   convexity and compactness, existence of constrained Frobenius least-squares shape estimators
   `IsNrsfmNuclearNormEst`, and global selector maps `exists_nrsfmNuclearNormEstMap`.
2. **Embedding into fixed-design convex constrained least squares**: `nrsfmGrid`, `nrsfmPredClass`,
   convexity and compactness (`convex_nrsfmPredClass`, `isCompact_nrsfmPredClass`), constrained
   least-squares optimality (`isConstrainedLeastSquaresEst_of_isNrsfmNuclearNormEst`), and firm
   non-expansiveness (`isFirmlyNonExpansiveAround_nrsfm`).
3. **End-to-end Gaussian and general symmetric-noise NRSFM guarantees**: proof that independent
   zero-mean Gaussian observation noise satisfies `IsIndepSymmetricNoise`, yielding end-to-end
   Theorem 1, Theorem 2, and Master Bound guarantees for nuclear-norm NRSFM estimation.

## Main declarations

- Nuclear-norm balls and NRSFM estimators (in `Papers.arxiv_2506_21460`):
  `nuclearNormBall`, `convex_nuclearNormBall`, `isCompact_nuclearNormBall`, `nrsfmObserve`,
  `IsNrsfmNuclearNormEst`, `exists_isNrsfmNuclearNormEst`, `exists_nrsfmNuclearNormEstMap`,
  `frobenius_norm_sq_sub_eq`.
- Fixed-design prediction class embedding (in `Papers.arxiv_2506_21460`):
  `nrsfmGrid`, `nrsfmMatrixOfVec`, `nrsfmVecOfMatrix`, `nrsfmPredClass`,
  `convex_nrsfmPredClass`, `isCompact_nrsfmPredClass`, `nrsfmPredMap`,
  `isConstrainedLeastSquaresEst_of_isNrsfmNuclearNormEst`, `isFirmlyNonExpansiveAround_nrsfm`.
- Independent zero-mean Gaussian noise and end-to-end NRSFM wild-refitting guarantees (in
  `Papers.arxiv_2506_21460`):
  `isNegInvariant_gaussianReal_zero`, `isIndepSymmetricNoise_pi_gaussianReal`,
  `measureReal_nrsfm_trueOptimism_le_wildOptimism`,
  `measureReal_nrsfm_estError_sq_le_max_wildComplexity`,
  `measureReal_nrsfm_estError_sq_le_max_wildRefit`,
  `measureReal_nrsfm_gaussian_estError_sq_le_masterBound`,
  `measureReal_nrsfm_gaussian_estError_le_masterBound`.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 4.1: linear
    camera-projection observation model $Y = R S^* + W$, nuclear-norm constrained Frobenius
    least-squares estimator $\widehat{S}_r \in \arg\min_{\|S\|_{\mathrm{nuc}} \le r}
    \|Y - R S\|_F^2$, Gaussian entrywise noise, and Theorem 1 / Theorem 2 / Master Bound
    instantiation.

## Formalization Notes

None.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2506_21460

/-! ### 1. Nuclear-norm balls and NRSFM constrained Frobenius least-squares estimation -/

/-- The closed nuclear-norm ball $\{S \in \mathbb{R}^{m \times n} \mid \|S\|_{\mathrm{nuc}} \le r\}$
of radius $r$, defined via the canonical singular-value nuclear norm `Matrix.nuclearNorm`. -/
def nuclearNormBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] (r : ℝ) :
    Set (Matrix m n ℝ) :=
  {S | Matrix.nuclearNorm S ≤ r}

/-- Definitional unfolding of `nuclearNormBall`. -/
theorem nuclearNormBall_def (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] (r : ℝ) :
    nuclearNormBall m n r = {S | Matrix.nuclearNorm S ≤ r} := by
  unfold nuclearNormBall
  rfl

/-- Membership characterization for `nuclearNormBall`. -/
@[simp]
theorem mem_nuclearNormBall_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {r : ℝ}
    {S : Matrix m n ℝ} :
    S ∈ nuclearNormBall m n r ↔ Matrix.nuclearNorm S ≤ r := by
  unfold nuclearNormBall
  rfl

/-- Convexity of the matrix nuclear-norm ball of any radius $r \in \mathbb{R}$. -/
theorem convex_nuclearNormBall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (r : ℝ) :
    Convex ℝ (nuclearNormBall m n r) := by
  intro S₁ hS₁ S₂ hS₂ a b ha hb hab
  simp only [mem_nuclearNormBall_iff] at hS₁ hS₂ ⊢
  calc
    Matrix.nuclearNorm (a • S₁ + b • S₂)
        ≤ Matrix.nuclearNorm (a • S₁) + Matrix.nuclearNorm (b • S₂) :=
          Matrix.nuclearNorm_add_le _ _
    _ = a * Matrix.nuclearNorm S₁ + b * Matrix.nuclearNorm S₂ := by
        rw [Matrix.nuclearNorm_smul, Matrix.nuclearNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hS₁ ha) (mul_le_mul_of_nonneg_left hS₂ hb)
    _ = (a + b) * r := by ring
    _ = r := by rw [hab, one_mul]

open scoped Matrix.Norms.Frobenius in
private lemma abs_entry_le_nuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (S : Matrix m n ℝ) (i : m) (j : n) :
    |S i j| ≤ Matrix.nuclearNorm S := by
  have hsq_le : (S i j) ^ 2 ≤ ‖S‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    calc
      (S i j) ^ 2 ≤ ∑ j' : n, (S i j') ^ 2 :=
        Finset.single_le_sum (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : m, ∑ j' : n, (S i' j') ^ 2 :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
  calc
    |S i j| = Real.sqrt ((S i j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖S‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = ‖S‖ := Real.sqrt_sq (norm_nonneg S)
    _ ≤ Matrix.nuclearNorm S := Matrix.frobenius_norm_le_nuclearNorm S

/-- Compactness of the closed matrix nuclear-norm ball of any radius $r \in \mathbb{R}$. -/
theorem isCompact_nuclearNormBall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (r : ℝ) :
    IsCompact (nuclearNormBall m n r) := by
  rcases lt_or_ge r 0 with hr_neg | hr_nonneg
  · have hempty : nuclearNormBall m n r = ∅ := by
      ext S
      simp only [mem_nuclearNormBall_iff, Set.mem_empty_iff_false, iff_false]
      linarith [Matrix.nuclearNorm_nonneg S]
    rw [hempty]
    exact isCompact_empty
  · let box : Set (Matrix m n ℝ) :=
      Set.pi Set.univ fun _ : m ↦ Set.pi Set.univ fun _ : n ↦ Set.Icc (-r) r
    have hbox : IsCompact box :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset
      (isClosed_le (Matrix.continuous_nuclearNorm (m := m) (n := n)) continuous_const) ?_
    intro S hS i _ j _
    rw [mem_nuclearNormBall_iff] at hS
    exact abs_le.mp ((abs_entry_le_nuclearNorm S i j).trans hS)

/-- Linear camera-projection observation model $Y = R S^* + W \in \mathbb{R}^{2 m \times p}$ for
non-rigid structure from motion with $m$ camera frames and $p$ tracked points, known camera matrix
$R \in \mathbb{R}^{2 m \times 3 m}$, true 3D shape matrix $S^* \in \mathbb{R}^{3 m \times p}$, and
additive noise matrix $W \in \mathbb{R}^{2 m \times p}$. -/
def nrsfmObserve {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    (SStar : Matrix (Fin (3 * m)) (Fin p) ℝ) (W : Matrix (Fin (2 * m)) (Fin p) ℝ) :
    Matrix (Fin (2 * m)) (Fin p) ℝ :=
  R * SStar + W

/-- Definitional unfolding of `nrsfmObserve`. -/
theorem nrsfmObserve_def {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    (SStar : Matrix (Fin (3 * m)) (Fin p) ℝ) (W : Matrix (Fin (2 * m)) (Fin p) ℝ) :
    nrsfmObserve R SStar W = R * SStar + W := by
  unfold nrsfmObserve
  rfl

/-- Predicate stating that $\widehat{S} \in \mathbb{R}^{3 m \times p}$ is a nuclear-norm
constrained Frobenius least-squares shape estimator minimizing $\|Y - R S\|_F^2$ subject to
$\|S\|_{\mathrm{nuc}} \le r$. -/
def IsNrsfmNuclearNormEst {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    (Y : Matrix (Fin (2 * m)) (Fin p) ℝ) (r : ℝ)
    (SHat : Matrix (Fin (3 * m)) (Fin p) ℝ) : Prop :=
  SHat ∈ nuclearNormBall (Fin (3 * m)) (Fin p) r ∧
    ∀ S ∈ nuclearNormBall (Fin (3 * m)) (Fin p) r,
      (∑ i : Fin (2 * m), ∑ j : Fin p, ((Y - R * SHat) i j) ^ 2) ≤
        ∑ i : Fin (2 * m), ∑ j : Fin p, ((Y - R * S) i j) ^ 2

/-- Definitional unfolding of `IsNrsfmNuclearNormEst`. -/
theorem isNrsfmNuclearNormEst_def {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    (Y : Matrix (Fin (2 * m)) (Fin p) ℝ) (r : ℝ)
    (SHat : Matrix (Fin (3 * m)) (Fin p) ℝ) :
    IsNrsfmNuclearNormEst R Y r SHat ↔
      SHat ∈ nuclearNormBall (Fin (3 * m)) (Fin p) r ∧
        ∀ S ∈ nuclearNormBall (Fin (3 * m)) (Fin p) r,
          (∑ i : Fin (2 * m), ∑ j : Fin p, ((Y - R * SHat) i j) ^ 2) ≤
            ∑ i : Fin (2 * m), ∑ j : Fin p, ((Y - R * S) i j) ^ 2 := by
  unfold IsNrsfmNuclearNormEst
  rfl

/-- Existence of a nuclear-norm constrained Frobenius least-squares NRSFM shape estimator
$\widehat{S}_r$ for any camera matrix $R$, observation matrix $Y$, and radius $r \ge 0$. -/
theorem exists_isNrsfmNuclearNormEst {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    (Y : Matrix (Fin (2 * m)) (Fin p) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ SHat : Matrix (Fin (3 * m)) (Fin p) ℝ, IsNrsfmNuclearNormEst R Y r SHat := by
  have hne : (nuclearNormBall (Fin (3 * m)) (Fin p) r).Nonempty :=
    ⟨0, by simp [hr]⟩
  have hcont : Continuous (fun S : Matrix (Fin (3 * m)) (Fin p) ℝ ↦
      ∑ i : Fin (2 * m), ∑ j : Fin p, ((Y - R * S) i j) ^ 2) := by
    simp_rw [Matrix.sub_apply, Matrix.mul_apply]
    have hentry : ∀ (k : Fin (3 * m)) (j : Fin p),
        Continuous (fun S : Matrix (Fin (3 * m)) (Fin p) ℝ ↦ S k j) :=
      fun k j ↦ (continuous_apply j).comp (continuous_apply k)
    fun_prop
  obtain ⟨SHat, hmem, hmin⟩ :=
    (isCompact_nuclearNormBall (m := Fin (3 * m)) (n := Fin p) r).exists_isMinOn hne
      hcont.continuousOn
  exact ⟨SHat, hmem, fun S hS ↦ hmin hS⟩

/-- Existence of a selection map `SHatMap` returning a nuclear-norm constrained NRSFM shape
estimator for every observation matrix $Y \in \mathbb{R}^{2 m \times p}$ whenever $r \ge 0$. -/
theorem exists_nrsfmNuclearNormEstMap {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ SHatMap : Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ,
      ∀ Y, IsNrsfmNuclearNormEst R Y r (SHatMap Y) :=
  ⟨fun Y ↦ (exists_isNrsfmNuclearNormEst R Y hr).choose,
    fun Y ↦ (exists_isNrsfmNuclearNormEst R Y hr).choose_spec⟩

open scoped Matrix.Norms.Frobenius in
/-- Entrywise squared residual sum equals the squared Frobenius norm $\|Y - R S\|_F^2$. -/
theorem frobenius_norm_sq_sub_eq {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    (Y : Matrix (Fin (2 * m)) (Fin p) ℝ) (S : Matrix (Fin (3 * m)) (Fin p) ℝ) :
    (∑ i : Fin (2 * m), ∑ j : Fin p, ((Y - R * S) i j) ^ 2) = ‖Y - R * S‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-! ### 2. Embedding into fixed-design constrained least squares -/

/-- Enumeration of the $2 m p$ 2D observation coordinates in `Fin (2 * m) × Fin p` via
`finProdFinEquiv.symm`. -/
def nrsfmGrid (m p : ℕ) : Fin (2 * m * p) → Fin (2 * m) × Fin p :=
  finProdFinEquiv.symm

/-- Re-indexing a flattened observation vector `y : Fin (2 * m * p) → ℝ` into a $2m \times p$
matrix. -/
def nrsfmMatrixOfVec (m p : ℕ) (y : Fin (2 * m * p) → ℝ) : Matrix (Fin (2 * m)) (Fin p) ℝ :=
  Matrix.of fun i j ↦ y (finProdFinEquiv (i, j))

/-- Flattening a $2m \times p$ observation matrix `Y` along `nrsfmGrid m p`. -/
def nrsfmVecOfMatrix (m p : ℕ) (Y : Matrix (Fin (2 * m)) (Fin p) ℝ) : Fin (2 * m * p) → ℝ :=
  fun k ↦ Y (nrsfmGrid m p k).1 (nrsfmGrid m p k).2

@[simp]
theorem nrsfmVecOfMatrix_nrsfmMatrixOfVec (m p : ℕ) (y : Fin (2 * m * p) → ℝ) :
    nrsfmVecOfMatrix m p (nrsfmMatrixOfVec m p y) = y := by
  ext k
  change y (finProdFinEquiv (finProdFinEquiv.symm k)) = y k
  rw [Equiv.apply_symm_apply]

@[simp]
theorem nrsfmMatrixOfVec_nrsfmVecOfMatrix (m p : ℕ) (Y : Matrix (Fin (2 * m)) (Fin p) ℝ) :
    nrsfmMatrixOfVec m p (nrsfmVecOfMatrix m p Y) = Y := by
  ext i j
  change Y (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = Y i j
  rw [Equiv.symm_apply_apply]

/-- Projected 2D image-plane prediction class
$\{(i, j) \mapsto (R S)_{i, j} \mid \|S\|_{\mathrm{nuc}} \le r\}$ induced by a camera matrix $R$ and
nuclear-norm radius $r$. -/
def nrsfmPredClass {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ) (r : ℝ) :
    Set (Fin (2 * m) × Fin p → ℝ) :=
  (fun (S : Matrix (Fin (3 * m)) (Fin p) ℝ) (ij : Fin (2 * m) × Fin p) ↦
    (R * S) ij.1 ij.2) '' nuclearNormBall (Fin (3 * m)) (Fin p) r

/-- Convexity of the projected NRSFM prediction class `nrsfmPredClass R r`. -/
theorem convex_nrsfmPredClass {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ) (r : ℝ) :
    Convex ℝ (nrsfmPredClass (p := p) R r) := by
  rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ a b ha hb hab
  refine ⟨a • S₁ + b • S₂, convex_nuclearNormBall r hS₁ hS₂ ha hb hab, ?_⟩
  ext ij
  simp [Matrix.mul_add, Matrix.mul_smul]

/-- Compactness of the projected NRSFM prediction class `nrsfmPredClass R r` in the product
topology on `Fin (2 * m) × Fin p → ℝ`. -/
theorem isCompact_nrsfmPredClass {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ) (r : ℝ) :
    IsCompact (nrsfmPredClass (p := p) R r) := by
  have hcont : Continuous (fun (S : Matrix (Fin (3 * m)) (Fin p) ℝ) (ij : Fin (2 * m) × Fin p) ↦
      (R * S) ij.1 ij.2) := by
    refine continuous_pi fun ij ↦ ?_
    simp_rw [Matrix.mul_apply]
    have hentry : ∀ (k : Fin (3 * m)) (j : Fin p),
        Continuous (fun S : Matrix (Fin (3 * m)) (Fin p) ℝ ↦ S k j) :=
      fun k j ↦ (continuous_apply j).comp (continuous_apply k)
    fun_prop
  exact (isCompact_nuclearNormBall (m := Fin (3 * m)) (n := Fin p) r).image hcont

private lemma sum_nrsfmGrid_sq {m p : ℕ} (A B : Matrix (Fin (2 * m)) (Fin p) ℝ) :
    (∑ k : Fin (2 * m * p),
        (A (nrsfmGrid m p k).1 (nrsfmGrid m p k).2 -
          B (nrsfmGrid m p k).1 (nrsfmGrid m p k).2) ^ 2) =
      ∑ i : Fin (2 * m), ∑ j : Fin p, ((A - B) i j) ^ 2 := by
  unfold nrsfmGrid
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun ij : Fin (2 * m) × Fin p ↦
    (A ij.1 ij.2 - B ij.1 ij.2) ^ 2), Fintype.sum_prod_type]
  rfl

/-- Prediction operator $\mathcal{M}_{\mathrm{NRSFM}} : \mathbb{R}^{2 m p} \to
(\mathrm{Fin}(2 m) \times \mathrm{Fin}\,p \to \mathbb{R})$ induced by a shape estimator map
`SHatMap`. -/
def nrsfmPredMap {m p : ℕ} (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    (SHatMap : Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ)
    (y : Fin (2 * m * p) → ℝ) (ij : Fin (2 * m) × Fin p) : ℝ :=
  (R * SHatMap (nrsfmMatrixOfVec m p y)) ij.1 ij.2

/-- Any nuclear-norm constrained NRSFM estimator $\widehat{S}$ induces a fixed-design constrained
least-squares estimator over `nrsfmPredClass R r` on the $2 m p$ observation grid `nrsfmGrid m p`.
-/
theorem isConstrainedLeastSquaresEst_of_isNrsfmNuclearNormEst {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    {R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ} {Y : Matrix (Fin (2 * m)) (Fin p) ℝ} {r : ℝ}
    {SHat : Matrix (Fin (3 * m)) (Fin p) ℝ}
    (hEst : IsNrsfmNuclearNormEst R Y r SHat) :
    IsConstrainedLeastSquaresEst (nrsfmGrid m p) (nrsfmPredClass R r)
      (nrsfmVecOfMatrix m p Y) (fun ij ↦ (R * SHat) ij.1 ij.2) := by
  have hpos : (0 : ℝ) < ((2 * m * p : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (mul_pos (mul_pos zero_lt_two hm) hp))
  refine ⟨⟨SHat, hEst.1, rfl⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  dsimp only [nrsfmVecOfMatrix]
  rw [sum_nrsfmGrid_sq Y (R * SHat), sum_nrsfmGrid_sq Y (R * S)]
  exact mul_le_mul_of_nonneg_left (hEst.2 S hS) hpos.le

/-- Every selection map `SHatMap` returning nuclear-norm constrained NRSFM estimators yields a
global constrained least-squares prediction operator `nrsfmPredMap R SHatMap`. -/
theorem isConstrainedLeastSquaresEst_nrsfmPredMap {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ) (r : ℝ)
    (SHatMap : Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ)
    (hSHat : ∀ Y, IsNrsfmNuclearNormEst R Y r (SHatMap Y)) (y : Fin (2 * m * p) → ℝ) :
    IsConstrainedLeastSquaresEst (nrsfmGrid m p) (nrsfmPredClass R r)
      y (nrsfmPredMap R SHatMap y) := by
  have h := isConstrainedLeastSquaresEst_of_isNrsfmNuclearNormEst hm hp
    (hSHat (nrsfmMatrixOfVec m p y))
  rw [nrsfmVecOfMatrix_nrsfmMatrixOfVec] at h
  exact h

/-- Any map `SHatMap` selecting a nuclear-norm constrained NRSFM estimator for every data matrix $Y$
induces a firmly non-expansive prediction operator on `nrsfmGrid m p` around every ground-truth
signal `fstar`. -/
theorem isFirmlyNonExpansiveAround_nrsfm {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ) (r : ℝ)
    (SHatMap : Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ)
    (hSHat : ∀ Y, IsNrsfmNuclearNormEst R Y r (SHatMap Y))
    (fstar : Fin (2 * m) × Fin p → ℝ) :
    IsFirmlyNonExpansiveAround (nrsfmGrid m p) (nrsfmPredMap R SHatMap) fstar :=
  isFirmlyNonExpansiveAround_of_convex_constrainedLeastSquares fstar
    (convex_nrsfmPredClass (p := p) R r)
    (isConstrainedLeastSquaresEst_nrsfmPredMap hm hp R r SHatMap hSHat)

/-! ### 3. Independent zero-mean Gaussian noise and end-to-end NRSFM guarantees -/

/-- Centered 1D Gaussian measure `gaussianReal 0 v` is negation-invariant (`IsNegInvariant`). -/
theorem isNegInvariant_gaussianReal_zero (v : ℝ≥0) :
    (gaussianReal 0 v).IsNegInvariant := by
  refine ⟨?_⟩
  rw [Measure.neg_def]
  have h := ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
  simpa only [neg_zero] using h

/-- A product measure `Measure.pi (fun i ↦ gaussianReal 0 (v i))` of independent centered Gaussian
coordinates (including i.i.d. Gaussian noise `v := fun _ ↦ σ²`) satisfies
`IsIndepSymmetricNoise`. -/
theorem isIndepSymmetricNoise_pi_gaussianReal {n : ℕ} (v : Fin n → ℝ≥0) :
    IsIndepSymmetricNoise (Measure.pi fun i ↦ gaussianReal 0 (v i)) id := by
  refine ⟨fun i ↦ measurable_pi_apply i,
    ProbabilityTheory.iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id, ?_⟩
  intro i
  change ((Measure.pi fun j ↦ gaussianReal 0 (v j)).map (Function.eval i)).IsNegInvariant
  rw [(MeasureTheory.measurePreserving_eval (fun j ↦ gaussianReal 0 (v j)) i).map_eq]
  exact isNegInvariant_gaussianReal_zero (v i)

/-- End-to-end NRSFM Theorem 1 under general independent symmetric noise
`IsIndepSymmetricNoise μ w`: on `μ.prod (rademacherMeasure (2 * m * p))`, with probability at
least $1 - 4 e^{-t^2}$, whenever the nuclear-norm constrained NRSFM prediction estimate satisfies
the radius event around the noiseless projection, true optimism is bounded by wild optimism plus
deviation and pilot terms. -/
theorem measureReal_nrsfm_trueOptimism_le_wildOptimism
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    {rNuc : ℝ} (SHatMap : Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ)
    (hSHat : ∀ Y, IsNrsfmNuclearNormEst R Y rNuc (SHatMap Y))
    {w : Ω → Fin (2 * m * p) → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (SStar : Matrix (Fin (3 * m)) (Fin p) ℝ)
    (ftil : Ω → (Fin (2 * m) × Fin p → ℝ))
    (fwild : Ω → RademacherVec (2 * m * p) → (Fin (2 * m) × Fin p → ℝ))
    (ρ : Ω → RademacherVec (2 * m * p) → ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    let x := nrsfmGrid m p
    let fstar := fun ij : Fin (2 * m) × Fin p ↦ (R * SStar) ij.1 ij.2
    let fproj := nrsfmPredMap R SHatMap (fun k ↦ fstar (x k))
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure (2 * m * p))).real
        {ω | let y := fun k ↦ fstar (x k) + w ω.1 k
          let fhat := nrsfmPredMap R SHatMap y
          (empNorm x (fhat - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x (nrsfmPredClass R rNuc)
              (wildResponse x y fhat (ftil ω.1) (ρ ω.1 ω.2) ω.2) (fwild ω.1 ω.2) ∧
            2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat)) →
          trueOptimism x (w ω.1) fstar fhat ≤
            wildOptimism x y fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              (probDeviationTerm x (w ω.1) fstar fproj r t +
                pilotError x (nrsfmPredClass R rNuc) fstar fhat (ftil ω.1) ω.2 (2 * r))} := by
  dsimp only
  have hCLSE := isConstrainedLeastSquaresEst_nrsfmPredMap hm hp R rNuc SHatMap hSHat
  exact measureReal_trueOptimism_le_wildOptimism_on_event_clse_of_isIndepSymmetricNoise
    (nrsfmGrid m p) (nrsfmPredClass R rNuc) (convex_nrsfmPredClass (p := p) R rNuc)
    (nrsfmPredMap R SHatMap) hCLSE hw (fun ij ↦ (R * SStar) ij.1 ij.2) (hCLSE _).1
    ftil fwild ρ hr ht

/-- End-to-end NRSFM Theorem 2(a) estimation error bound via wild complexity under
`IsIndepSymmetricNoise μ w`. -/
theorem measureReal_nrsfm_estError_sq_le_max_wildComplexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    {rNuc : ℝ} (SHatMap : Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ)
    (hSHat : ∀ Y, IsNrsfmNuclearNormEst R Y rNuc (SHatMap Y))
    {w : Ω → Fin (2 * m * p) → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (SStar : Matrix (Fin (3 * m)) (Fin p) ℝ)
    (ftil : Ω → (Fin (2 * m) × Fin p → ℝ)) {t : ℝ} (ht : 3 ≤ t) :
    let x := nrsfmGrid m p
    let fstar := fun ij : Fin (2 * m) × Fin p ↦ (R * SStar) ij.1 ij.2
    let fproj := nrsfmPredMap R SHatMap (fun k ↦ fstar (x k))
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure (2 * m * p))).real
        {ω | let y := fun k ↦ fstar (x k) + w ω.1 k
          let fhat := nrsfmPredMap R SHatMap y
          let rhat := empNorm x (fhat - fproj)
          rhat ^ 2 ≤
            max (wildComplexity x (nrsfmPredClass R rNuc) y fhat (ftil ω.1) ω.2
                  ((2 + 1 / t) * rhat))
                (t ^ 4 / ((2 * m * p : ℕ) : ℝ)) +
              (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
              pilotError x (nrsfmPredClass R rNuc) fstar fhat (ftil ω.1) ω.2
                ((2 + 1 / t) * rhat)} := by
  dsimp only
  have hn : 0 < 2 * m * p := mul_pos (mul_pos zero_lt_two hm) hp
  exact measureReal_estError_sq_le_max_wildComplexity_clse_of_isIndepSymmetricNoise
    hn (nrsfmGrid m p) (nrsfmPredClass R rNuc) (convex_nrsfmPredClass (p := p) R rNuc)
    (nrsfmPredMap R SHatMap) (isConstrainedLeastSquaresEst_nrsfmPredMap hm hp R rNuc SHatMap hSHat)
    hw (fun ij ↦ (R * SStar) ij.1 ij.2) ftil ht

/-- End-to-end NRSFM Theorem 2(b) estimation error bound via convex wild refitting under
`IsIndepSymmetricNoise μ w`. -/
theorem measureReal_nrsfm_estError_sq_le_max_wildRefit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    {rNuc : ℝ} (SHatMap : Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ)
    (hSHat : ∀ Y, IsNrsfmNuclearNormEst R Y rNuc (SHatMap Y))
    {w : Ω → Fin (2 * m * p) → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (SStar : Matrix (Fin (3 * m)) (Fin p) ℝ)
    (ftil : Ω → (Fin (2 * m) × Fin p → ℝ))
    (fwild : Ω → RademacherVec (2 * m * p) → (Fin (2 * m) × Fin p → ℝ))
    (ρ : Ω → RademacherVec (2 * m * p) → ℝ)
    (hρ : ∀ ω ε, 0 < ρ ω ε)
    (hwild : ∀ ω ε,
      let x := nrsfmGrid m p
      let y := fun k ↦ (R * SStar) (x k).1 (x k).2 + w ω k
      let fhat := nrsfmPredMap R SHatMap y
      IsConstrainedLeastSquaresEst x (nrsfmPredClass R rNuc)
        (wildResponse x y fhat (ftil ω) (ρ ω ε) ε) (fwild ω ε))
    {t : ℝ} (ht : 3 ≤ t) :
    let x := nrsfmGrid m p
    let fstar := fun ij : Fin (2 * m) × Fin p ↦ (R * SStar) ij.1 ij.2
    let fproj := nrsfmPredMap R SHatMap (fun k ↦ fstar (x k))
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure (2 * m * p))).real
        {ω | let y := fun k ↦ fstar (x k) + w ω.1 k
          let fhat := nrsfmPredMap R SHatMap y
          let rhat := empNorm x (fhat - fproj)
          let rwild := empNorm x (fwild ω.1 ω.2 - fhat)
          rhat ^ 2 ≤
            max (max (rwild ^ 2)
                  (if rwild = 0 then 0 else
                    (rhat / rwild) *
                      wildComplexity x (nrsfmPredClass R rNuc) y fhat (ftil ω.1) ω.2
                        ((2 + 1 / t) * rwild)))
                (t ^ 4 / ((2 * m * p : ℕ) : ℝ)) +
              (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
              pilotError x (nrsfmPredClass R rNuc) fstar fhat (ftil ω.1) ω.2
                ((2 + 1 / t) * rhat)} := by
  dsimp only
  have hn : 0 < 2 * m * p := mul_pos (mul_pos zero_lt_two hm) hp
  exact measureReal_estError_sq_le_max_wildRefit_clse_of_isIndepSymmetricNoise
    hn (nrsfmGrid m p) (nrsfmPredClass R rNuc) (convex_nrsfmPredClass (p := p) R rNuc)
    (nrsfmPredMap R SHatMap) (isConstrainedLeastSquaresEst_nrsfmPredMap hm hp R rNuc SHatMap hSHat)
    hw (fun ij ↦ (R * SStar) ij.1 ij.2) ftil fwild ρ hρ hwild ht

/-- End-to-end Gaussian NRSFM quadratic Master Bound for independent zero-mean Gaussian
entrywise noise $W_{ij} \sim \mathcal{N}(0, v_{ij})$ (including i.i.d. $\mathcal{N}(0, \sigma^2)$).
-/
theorem measureReal_nrsfm_gaussian_estError_sq_le_masterBound
    {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    {rNuc : ℝ} (SHatMap : Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ)
    (hSHat : ∀ Y, IsNrsfmNuclearNormEst R Y rNuc (SHatMap Y))
    (v : Fin (2 * m * p) → ℝ≥0) (SStar : Matrix (Fin (3 * m)) (Fin p) ℝ)
    (ftil : (Fin (2 * m * p) → ℝ) → (Fin (2 * m) × Fin p → ℝ))
    (fwild : (Fin (2 * m * p) → ℝ) → RademacherVec (2 * m * p) → (Fin (2 * m) × Fin p → ℝ))
    (ρ : (Fin (2 * m * p) → ℝ) → RademacherVec (2 * m * p) → ℝ)
    (hρ : ∀ w ε, 0 < ρ w ε)
    (hwild : ∀ w ε,
      let x := nrsfmGrid m p
      let y := fun k ↦ (R * SStar) (x k).1 (x k).2 + w k
      let fhat := nrsfmPredMap R SHatMap y
      IsConstrainedLeastSquaresEst x (nrsfmPredClass R rNuc)
        (wildResponse x y fhat (ftil w) (ρ w ε) ε) (fwild w ε))
    {t : ℝ} (ht : 3 ≤ t) :
    let x := nrsfmGrid m p
    let fstar := fun ij : Fin (2 * m) × Fin p ↦ (R * SStar) ij.1 ij.2
    let fproj := nrsfmPredMap R SHatMap (fun k ↦ fstar (x k))
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      ((Measure.pi fun i ↦ gaussianReal 0 (v i)).prod (rademacherMeasure (2 * m * p))).real
        {ω | let y := fun k ↦ fstar (x k) + ω.1 k
          let fhat := nrsfmPredMap R SHatMap y
          let rhat := empNorm x (fhat - fproj)
          let B := masterBoundB x (nrsfmPredClass R rNuc) y fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2
          rhat ^ 2 ≤
            max (max (B ^ 2) ((1 + 1 / (2 * t)) * B * rhat)) (t ^ 4 / ((2 * m * p : ℕ) : ℝ)) +
              (6 * vecInfNorm ω.1 / t) * rhat ^ 2 +
              pilotError x (nrsfmPredClass R rNuc) fstar fhat (ftil ω.1) ω.2
                ((2 + 1 / t) * rhat)} := by
  dsimp only
  have hn : 0 < 2 * m * p := mul_pos (mul_pos zero_lt_two hm) hp
  exact measureReal_estError_sq_le_masterBound_clse_of_isIndepSymmetricNoise
    hn (nrsfmGrid m p) (nrsfmPredClass R rNuc) (convex_nrsfmPredClass (p := p) R rNuc)
    (nrsfmPredMap R SHatMap) (isConstrainedLeastSquaresEst_nrsfmPredMap hm hp R rNuc SHatMap hSHat)
    (isIndepSymmetricNoise_pi_gaussianReal v) (fun ij ↦ (R * SStar) ij.1 ij.2)
    ftil fwild ρ hρ hwild ht

/-- End-to-end Gaussian NRSFM linear Master Bound for independent zero-mean Gaussian
entrywise noise $W_{ij} \sim \mathcal{N}(0, v_{ij})$, localized on $6 \|W\|_\infty < t$. -/
theorem measureReal_nrsfm_gaussian_estError_le_masterBound
    {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    {rNuc : ℝ} (SHatMap : Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ)
    (hSHat : ∀ Y, IsNrsfmNuclearNormEst R Y rNuc (SHatMap Y))
    (v : Fin (2 * m * p) → ℝ≥0) (SStar : Matrix (Fin (3 * m)) (Fin p) ℝ)
    (ftil : (Fin (2 * m * p) → ℝ) → (Fin (2 * m) × Fin p → ℝ))
    (fwild : (Fin (2 * m * p) → ℝ) → RademacherVec (2 * m * p) → (Fin (2 * m) × Fin p → ℝ))
    (ρ : (Fin (2 * m * p) → ℝ) → RademacherVec (2 * m * p) → ℝ)
    (hρ : ∀ w ε, 0 < ρ w ε)
    (hwild : ∀ w ε,
      let x := nrsfmGrid m p
      let y := fun k ↦ (R * SStar) (x k).1 (x k).2 + w k
      let fhat := nrsfmPredMap R SHatMap y
      IsConstrainedLeastSquaresEst x (nrsfmPredClass R rNuc)
        (wildResponse x y fhat (ftil w) (ρ w ε) ε) (fwild w ε))
    {t : ℝ} (ht : 3 ≤ t) :
    let x := nrsfmGrid m p
    let fstar := fun ij : Fin (2 * m) × Fin p ↦ (R * SStar) ij.1 ij.2
    let fproj := nrsfmPredMap R SHatMap (fun k ↦ fstar (x k))
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      ((Measure.pi fun i ↦ gaussianReal 0 (v i)).prod (rademacherMeasure (2 * m * p))).real
        {ω | 6 * vecInfNorm ω.1 < t →
          let y := fun k ↦ fstar (x k) + ω.1 k
          let fhat := nrsfmPredMap R SHatMap y
          let rhat := empNorm x (fhat - fproj)
          let α := 1 - 6 * vecInfNorm ω.1 / t
          rhat ≤
            ((1 + 1 / (2 * t)) / α) *
                masterBoundB x (nrsfmPredClass R rNuc) y fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              Real.sqrt ((t ^ 4 / ((2 * m * p : ℕ) : ℝ) +
                pilotError x (nrsfmPredClass R rNuc) fstar fhat (ftil ω.1) ω.2
                  ((2 + 1 / t) * rhat)) / α)} := by
  dsimp only
  have hn : 0 < 2 * m * p := mul_pos (mul_pos zero_lt_two hm) hp
  exact measureReal_estError_le_masterBound_clse_of_isIndepSymmetricNoise
    hn (nrsfmGrid m p) (nrsfmPredClass R rNuc) (convex_nrsfmPredClass (p := p) R rNuc)
    (nrsfmPredMap R SHatMap) (isConstrainedLeastSquaresEst_nrsfmPredMap hm hp R rNuc SHatMap hSHat)
    (isIndepSymmetricNoise_pi_gaussianReal v) (fun ij ↦ (R * SStar) ij.1 ij.2)
    ftil fwild ρ hρ hwild ht

end Papers.arxiv_2506_21460
