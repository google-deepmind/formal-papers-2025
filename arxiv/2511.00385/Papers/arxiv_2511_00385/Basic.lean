module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-Nan Zhu, "Accelerated primal dual fixed
   point algorithm", arXiv:2511.00385, https://arxiv.org/abs/2511.00385. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.Star.Real
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.FirstOrder.Smoothness
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Accelerated Primal–Dual Fixed-Point Algorithm: Core Operators and Properties

Core mathematical definitions and foundational lemmas for Ya-Nan Zhu's
*Accelerated primal dual fixed point algorithm* (`arXiv:2511.00385v1`):

1. Matrix spectral radius `rhoMax`, positive semidefiniteness of `B * Bᵀ` and
   `M = λ⁻¹ (I - λ B Bᵀ)`, and the induced metric quadratic form `‖·‖_M^2`.
2. Properness, lower semicontinuity, convexity, and boundedness of the effective domain of the
   Fenchel conjugate `g*` when `g : EuclideanSpace ℝ (Fin r) → ℝ` is convex and globally
   Lipschitz continuous (Rockafellar, Corollary 13.3.3).
3. The APDFP iteration (`apdfpStep`, `apdfpIter`), its primal Moreau-decomposition equivalence
   when `B = 1` and `λ = 1` (connection to NAG, Eqs. (2.1)–(2.2), `main.tex:378-391`),
   and its reduction to PDFP when `θ_k = 1` and `γ_k = γ`.
-/

public section

noncomputable section

open Matrix Set TauCeti
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_00385

/-! ### 1. Matrix Spectral Bounds and Induced Metric Forms -/

section MatrixForms

/-- Maximum eigenvalue `ρ_max(A)` of a real symmetric (`IsHermitian`) matrix
`A : Matrix (Fin r) (Fin r) ℝ`, defined as `0` when `r = 0`. -/
@[expose] def rhoMax {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) : ℝ :=
  if hr : 0 < r then hA.eigenvalues₀ ⟨0, by simpa using hr⟩ else 0

/-- Defining formula for `rhoMax`. -/
theorem rhoMax_def {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    rhoMax hA = if hr : 0 < r then hA.eigenvalues₀ ⟨0, by simpa using hr⟩ else 0 := rfl

/-- When `r ≠ 0`, `rhoMax hA` equals `hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem rhoMax_eq_eigenvalues₀ {r : ℕ} [NeZero r] {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) :
    rhoMax hA = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  simp [rhoMax, Nat.pos_of_ne_zero (NeZero.ne r)]

private lemma posSemidef_mul_transpose {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) :
    (B * Bᵀ).PosSemidef := by
  simpa only [transpose_transpose] using posSemidef_transpose_mul_self Bᵀ

/-- `B * Bᵀ` is real symmetric (`IsHermitian`). -/
theorem isHermitian_mul_transpose {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) :
    (B * Bᵀ).IsHermitian :=
  (posSemidef_mul_transpose B).isHermitian

/-- Adjoint identity for `Matrix.toEuclideanLin` on rectangular real matrices:
`⟪B x, y⟫ = ⟪x, Bᵀ y⟫`. -/
theorem inner_toEuclideanLin_eq_inner_transpose {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin r)) :
    ⟪B.toEuclideanLin x, y⟫_ℝ = ⟪x, Bᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint B,
    conjTranspose_eq_transpose_of_trivial]

/-- `1 - lam • (B * Bᵀ)` is real symmetric (`IsHermitian`). -/
theorem isHermitian_one_sub_smul_mul_transpose {r d : ℕ}
    (B : Matrix (Fin r) (Fin d) ℝ) (lam : ℝ) :
    (1 - lam • (B * Bᵀ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial,
    conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose]

/-- When `0 < lam` and `lam * ρ_max(B * Bᵀ) ≤ 1`, the matrix `1 - lam • (B * Bᵀ)` is positive
semidefinite. -/
theorem posSemidef_one_sub_smul_mul_transpose {r d : ℕ}
    (B : Matrix (Fin r) (Fin d) ℝ) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam * rhoMax (isHermitian_mul_transpose B) ≤ 1) :
    (1 - lam • (B * Bᵀ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one_sub_smul_mul_transpose B lam, fun x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Subsingleton.elim x 0]
  · have : NeZero r := ⟨Nat.ne_of_gt hr⟩
    set v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
    have hquad : star x ⬝ᵥ ((1 - lam • (B * Bᵀ)) *ᵥ x) =
        ‖v‖ ^ 2 - lam * ⟪v, (B * Bᵀ).toEuclideanLin v⟫_ℝ := by
      simp only [star_trivial, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      have hnorm : x ⬝ᵥ x = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, v, Real.norm_eq_abs, sq]
      have hBB : x ⬝ᵥ ((B * Bᵀ) *ᵥ x) = ⟪v, (B * Bᵀ).toEuclideanLin v⟫_ℝ := by
        rw [real_inner_comm]
        simp [PiLp.inner_apply, toLpLin_apply, dotProduct, v]
      rw [hnorm, hBB]
    rw [hquad]
    have hray :=
      (isHermitian_mul_transpose B).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v
    rw [← rhoMax_eq_eigenvalues₀ (isHermitian_mul_transpose B)] at hray
    have hmul : lam * ⟪v, (B * Bᵀ).toEuclideanLin v⟫_ℝ ≤
        lam * (rhoMax (isHermitian_mul_transpose B) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hray hlam_pos.le
    have h1 : lam * rhoMax (isHermitian_mul_transpose B) * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)
    linarith

/-- The metric matrix `M = λ⁻¹ (I - λ B Bᵀ)`. -/
@[expose] def metricMat {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (lam : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  lam⁻¹ • (1 - lam • (B * Bᵀ))

/-- Defining formula for `metricMat`. -/
theorem metricMat_def {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (lam : ℝ) :
    metricMat B lam = lam⁻¹ • (1 - lam • (B * Bᵀ)) := rfl

/-- `metricMat B lam` is real symmetric (`IsHermitian`). -/
theorem isHermitian_metricMat {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (lam : ℝ) :
    (metricMat B lam).IsHermitian := by
  rw [metricMat, IsHermitian, conjTranspose_smul, star_trivial,
    (isHermitian_one_sub_smul_mul_transpose B lam).eq]

/-- When `0 < lam` and `lam * ρ_max(B * Bᵀ) ≤ 1`, `metricMat B lam` is positive semidefinite. -/
theorem posSemidef_metricMat {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam * rhoMax (isHermitian_mul_transpose B) ≤ 1) :
    (metricMat B lam).PosSemidef := by
  rw [metricMat]
  exact Matrix.PosSemidef.smul (posSemidef_one_sub_smul_mul_transpose B hlam_pos hlam_le)
    (inv_nonneg.mpr hlam_pos.le)

/-- Squared matrix semi-norm `‖y‖_M^2 = ⟪y, M y⟫`. -/
@[expose] def matNormSq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (y : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ⟪y, M.toEuclideanLin y⟫_ℝ

/-- Defining formula for `matNormSq`. -/
theorem matNormSq_def {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (y : EuclideanSpace ℝ (Fin r)) :
    matNormSq M y = ⟪y, M.toEuclideanLin y⟫_ℝ := rfl

/-- `matNormSq M 0 = 0`. -/
@[simp, grind =]
theorem matNormSq_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : matNormSq M 0 = 0 := by
  simp [matNormSq]

/-- `‖y‖_M^2 ≥ 0` whenever `M` is positive semidefinite. -/
theorem matNormSq_nonneg {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef)
    (y : EuclideanSpace ℝ (Fin r)) : 0 ≤ matNormSq M y := by
  rw [matNormSq, real_inner_comm]
  have h := hM.dotProduct_mulVec_nonneg y.ofLp
  simpa [PiLp.inner_apply, toLpLin_apply, dotProduct, mul_comm] using h

/-- `‖y‖_M^2 = ‖-y‖_M^2`, i.e., `‖y₁ - y₂‖_M^2 = ‖y₂ - y₁‖_M^2`. -/
theorem matNormSq_sub_comm {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin r)) :
    matNormSq M (y₁ - y₂) = matNormSq M (y₂ - y₁) := by
  rw [matNormSq, matNormSq, show y₂ - y₁ = -(y₁ - y₂) by abel, map_neg, inner_neg_left,
    inner_neg_right, neg_neg]

/-- Three-point identity in the `M`-semi-norm for symmetric `M`:
`⟪y - y', M (y' - y₀)⟫ = (‖y - y₀‖_M^2 - ‖y - y'‖_M^2 - ‖y' - y₀‖_M^2) / 2`. -/
theorem inner_mat_three_point {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsHermitian)
    (y y' y₀ : EuclideanSpace ℝ (Fin r)) :
    ⟪y - y', M.toEuclideanLin (y' - y₀)⟫_ℝ =
      (matNormSq M (y - y₀) - matNormSq M (y - y') - matNormSq M (y' - y₀)) / 2 := by
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin r),
      ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := fun u v ↦ by
    rw [real_inner_comm, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint M, hM.eq]
  have hsplit : y - y₀ = (y - y') + (y' - y₀) := by abel
  simp only [matNormSq, hsplit, map_add, inner_add_left, inner_add_right]
  rw [hsym (y' - y₀) (y - y')]
  ring

/-- Upper bound `‖y‖_M^2 ≤ (ρ_max(I - λ B Bᵀ) / λ) * ‖y‖_2^2` for `M = λ⁻¹ (I - λ B Bᵀ)`. -/
theorem matNormSq_metricMat_le {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ)
    {lam : ℝ} (hlam_pos : 0 < lam) (y : EuclideanSpace ℝ (Fin r)) :
    matNormSq (metricMat B lam) y ≤
      (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * ‖y‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Subsingleton.elim y 0]; simp
  · have : NeZero r := ⟨Nat.ne_of_gt hr⟩
    rw [rhoMax_eq_eigenvalues₀]
    rw [matNormSq, metricMat, map_smul, LinearMap.smul_apply,
      real_inner_smul_right, div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam_pos.le)
    have hHerm := isHermitian_one_sub_smul_mul_transpose B lam
    exact hHerm.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq y

/-- `0 ≤ ρ_max(I - λ B Bᵀ)` whenever `0 < lam` and `lam * ρ_max(B * Bᵀ) ≤ 1`. -/
theorem rhoMax_one_sub_smul_mul_transpose_nonneg {r d : ℕ}
    (B : Matrix (Fin r) (Fin d) ℝ) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam * rhoMax (isHermitian_mul_transpose B) ≤ 1) :
    0 ≤ rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [rhoMax]
  · have : NeZero r := ⟨Nat.ne_of_gt hr⟩
    rw [rhoMax_eq_eigenvalues₀]
    exact Matrix.PosSemidef.eigenvalues₀_nonneg
      (posSemidef_one_sub_smul_mul_transpose B hlam_pos hlam_le) _

end MatrixForms

/-! ### 2. Convexity and Bounded Conjugate Domain for Lipschitz Convex Functions -/

section ConvexLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real-valued convex function `g : H → ℝ` coerced to `EReal` is proper, lower semicontinuous,
and has convex real epigraph. -/
theorem convex_coe_properties {g : H → ℝ} (hg_conv : ConvexOn ℝ univ g)
    (hg_cont : Continuous g) :
    IsProper (fun y ↦ (g y : EReal)) ∧
      Convex ℝ {p : H × ℝ | (g p.1 : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun y ↦ (g y : EReal)) := by
  refine ⟨isProper_coe g, ?_, (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous⟩
  simpa only [EReal.coe_le_coe_iff, mem_univ, true_and] using hg_conv.convex_epigraph

/--
Boundedness of the conjugate effective domain for globally Lipschitz functions (Rockafellar):
if `g : H → ℝ` is globally `K`-Lipschitz, then `g*(y) = ⊤` whenever `K < ‖y‖`.
-/
theorem fenchelConjugate_coe_eq_top_of_lt_norm {K : ℝ≥0} {g : H → ℝ}
    (hg_lip : LipschitzWith K g) {y : H} (hy : (K : ℝ) < ‖y‖) :
    fenchelConjugate (innerₗ H) (fun u ↦ (g u : EReal)) y = ⊤ := by
  rw [eq_top_iff, fenchelConjugate_apply, le_iSup_iff]
  intro b hb
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact le_rfl
  by_contra! hlt
  have hb_bot : b ≠ ⊥ := by
    intro hb0
    have h0 := hb 0
    rw [hb0, innerₗ_apply_apply, inner_zero_left, EReal.coe_zero, zero_sub, ← EReal.coe_neg,
      le_bot_iff] at h0
    exact EReal.coe_ne_bot _ h0
  set M : ℝ := b.toReal
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt K.coe_nonneg hy
  have hdiff_pos : 0 < ‖y‖ * (‖y‖ - K) := mul_pos hy_pos (sub_pos.mpr hy)
  set t : ℝ := max 1 ((M + g 0 + 1) / (‖y‖ * (‖y‖ - K)))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_ge : (M + g 0 + 1) / (‖y‖ * (‖y‖ - K)) ≤ t := le_max_right _ _
  have hgt : M < ⟪t • y, y⟫_ℝ - g (t • y) := by
    have hlip0 : g (t • y) - g 0 ≤ K * ‖t • y‖ := by
      have hdist := hg_lip.dist_le_mul (t • y) 0
      rw [Real.dist_eq, dist_zero_right] at hdist
      exact (le_abs_self _).trans hdist
    have hnorm : ‖t • y‖ = t * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hinner : ⟪t • y, y⟫_ℝ = t * ‖y‖ ^ 2 := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hmul : M + g 0 + 1 ≤ t * (‖y‖ * (‖y‖ - K)) :=
      (div_le_iff₀ hdiff_pos).mp ht_ge
    nlinarith
  have hb_le := hb (t • y)
  simp only [innerₗ_apply_apply, ← EReal.coe_sub] at hb_le
  rw [← EReal.coe_toReal hb_top hb_bot, EReal.coe_le_coe_iff] at hb_le
  linarith

/-- If `g : H → ℝ` is globally `K`-Lipschitz and `y ∈ dom(g*)`, then `‖y‖ ≤ K`. -/
theorem norm_le_of_fenchelConjugate_coe_ne_top {K : ℝ≥0} {g : H → ℝ}
    (hg_lip : LipschitzWith K g) {y : H}
    (hy : fenchelConjugate (innerₗ H) (fun u ↦ (g u : EReal)) y ≠ ⊤) :
    ‖y‖ ≤ K := by
  by_contra! hlt
  exact hy (fenchelConjugate_coe_eq_top_of_lt_norm hg_lip hlt)

/-- For `g : H → ℝ`, `g*(y)` is never `⊥` (`g*` is proper without requiring completeness). -/
theorem fenchelConjugate_coe_ne_bot (g : H → ℝ) (y : H) :
    fenchelConjugate (innerₗ H) (fun u ↦ (g u : EReal)) y ≠ ⊥ :=
  fenchelConjugate_ne_bot (innerₗ H) (EReal.coe_ne_top (g 0)) y

end ConvexLipschitz

/-! ### 3. APDFP Iteration and Reductions to NAG and PDFP -/

section Algorithm

/-- State of the APDFP iteration `(x_k, y_k, x_k^{ag}, y_k^{ag})`. -/
@[ext]
structure APDFPState (d r : ℕ) where
  /-- Current primal iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Current dual iterate `y_k`. -/
  y : EuclideanSpace ℝ (Fin r)
  /-- Aggregated primal iterate `x_k^{ag}`. -/
  xAg : EuclideanSpace ℝ (Fin d)
  /-- Aggregated dual iterate `y_k^{ag}`. -/
  yAg : EuclideanSpace ℝ (Fin r)

/-- Intermediate convex-combination point `x_k^{md} = (1 - θ_k) x_k^{ag} + θ_k x_k`. -/
@[expose] def apdfpXMd {d r : ℕ} (θk : ℝ) (s : APDFPState d r) : EuclideanSpace ℝ (Fin d) :=
  (1 - θk) • s.xAg + θk • s.x

/-- Defining formula for `apdfpXMd`. -/
theorem apdfpXMd_def {d r : ℕ} (θk : ℝ) (s : APDFPState d r) :
    apdfpXMd θk s = (1 - θk) • s.xAg + θk • s.x := rfl

/-- Intermediate primal predictor `x̄_k = x_k - (γ_k / θ_k) ∇f(x_k^{md}) - (γ_k / θ_k) Bᵀ y_k`.
-/
@[expose] def apdfpXBar {d r : ℕ} (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin r) (Fin d) ℝ) (θk γk : ℝ) (s : APDFPState d r) :
    EuclideanSpace ℝ (Fin d) :=
  s.x - (γk / θk) • grad_f (apdfpXMd θk s) - (γk / θk) • Bᵀ.toEuclideanLin s.y

/-- Defining formula for `apdfpXBar`. -/
theorem apdfpXBar_def {d r : ℕ} (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin r) (Fin d) ℝ) (θk γk : ℝ) (s : APDFPState d r) :
    apdfpXBar grad_f B θk γk s =
      s.x - (γk / θk) • grad_f (apdfpXMd θk s) - (γk / θk) • Bᵀ.toEuclideanLin s.y := rfl

/-- Single APDFP step updating `(x_k, y_k, x_k^{ag}, y_k^{ag})` to step `k + 1`. -/
@[expose] def apdfpStep {d r : ℕ} (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam θk γk : ℝ) (s : APDFPState d r) : APDFPState d r :=
  let xMd := apdfpXMd θk s
  let xBar := apdfpXBar grad_f B θk γk s
  let yNext := proximalMap
    (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal)))
    (Real.toNNReal (lam * θk / γk))
    ((lam * θk / γk) • B.toEuclideanLin xBar + s.y)
  let xNext := s.x - (γk / θk) • grad_f xMd - (γk / θk) • Bᵀ.toEuclideanLin yNext
  { x := xNext
    y := yNext
    xAg := (1 - θk) • s.xAg + θk • xNext
    yAg := (1 - θk) • s.yAg + θk • yNext }

/-- Dual field `(apdfpStep ...).y` in terms of `proximalMap` and `apdfpXBar`. -/
@[simp, grind =]
theorem apdfpStep_y {d r : ℕ} (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam θk γk : ℝ) (s : APDFPState d r) :
    (apdfpStep grad_f g B lam θk γk s).y =
      proximalMap (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal)))
        (Real.toNNReal (lam * θk / γk))
        ((lam * θk / γk) • B.toEuclideanLin (apdfpXBar grad_f B θk γk s) + s.y) := rfl

/-- Primal field `(apdfpStep ...).x` in terms of `s.x`, `apdfpXMd`, and `(apdfpStep ...).y`. -/
theorem apdfpStep_x {d r : ℕ} (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam θk γk : ℝ) (s : APDFPState d r) :
    (apdfpStep grad_f g B lam θk γk s).x =
      s.x - (γk / θk) • grad_f (apdfpXMd θk s) -
        (γk / θk) • Bᵀ.toEuclideanLin (apdfpStep grad_f g B lam θk γk s).y := rfl

/-- Aggregated primal field `(apdfpStep ...).xAg`. -/
@[simp, grind =]
theorem apdfpStep_xAg {d r : ℕ} (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam θk γk : ℝ) (s : APDFPState d r) :
    (apdfpStep grad_f g B lam θk γk s).xAg =
      (1 - θk) • s.xAg + θk • (apdfpStep grad_f g B lam θk γk s).x := rfl

/-- Aggregated dual field `(apdfpStep ...).yAg`. -/
@[simp, grind =]
theorem apdfpStep_yAg {d r : ℕ} (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam θk γk : ℝ) (s : APDFPState d r) :
    (apdfpStep grad_f g B lam θk γk s).yAg =
      (1 - θk) • s.yAg + θk • (apdfpStep grad_f g B lam θk γk s).y := rfl

/-- Iterates of the APDFP algorithm indexed 1-based: `k = 1` is the initial state
`(x₁, y₁, x₁, y₁)` and `apdfpIter ... (k + 1) = apdfpStep ... (θ k) (γ k) (apdfpIter ... k)`
for all `k ≥ 1`. -/
@[expose] def apdfpIter {d r : ℕ} (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam : ℝ) (θ γ : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (y₁ : EuclideanSpace ℝ (Fin r)) :
    ℕ → APDFPState d r
  | 0 => ⟨x₁, y₁, x₁, y₁⟩
  | 1 => ⟨x₁, y₁, x₁, y₁⟩
  | k + 1 => apdfpStep grad_f g B lam (θ k) (γ k)
      (apdfpIter grad_f g B lam θ γ x₁ y₁ k)

/-- At `k = 1`, `apdfpIter` equals the initial state `⟨x₁, y₁, x₁, y₁⟩`. -/
@[simp, grind =]
theorem apdfpIter_one {d r : ℕ} (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam : ℝ) (θ γ : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (y₁ : EuclideanSpace ℝ (Fin r)) :
    apdfpIter grad_f g B lam θ γ x₁ y₁ 1 = ⟨x₁, y₁, x₁, y₁⟩ := rfl

/-- Recursion relation `apdfpIter ... (k + 1) = apdfpStep ... (apdfpIter ... k)` for `1 ≤ k`. -/
theorem apdfpIter_succ_of_one_le {d r : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam : ℝ) (θ γ : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (y₁ : EuclideanSpace ℝ (Fin r))
    {k : ℕ} (hk : 1 ≤ k) :
    apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1) =
      apdfpStep grad_f g B lam (θ k) (γ k) (apdfpIter grad_f g B lam θ γ x₁ y₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Dual update identity when `B = 1` and `λ = 1`:
`(apdfpStep ...).y = Prox_{(θ_k / γ_k) g*}((θ_k / γ_k) (x_k - (γ_k / θ_k) ∇f(x_k^{md})))`. -/
theorem apdfpStep_y_eq_of_one {d : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {θk γk : ℝ} (hθ : 0 < θk) (hγ : 0 < γk)
    (s : APDFPState d d) :
    (apdfpStep grad_f g (1 : Matrix (Fin d) (Fin d) ℝ) 1 θk γk s).y =
      proximalMap (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun u ↦ (g u : EReal)))
        (Real.toNNReal (θk / γk))
        ((θk / γk) • (s.x - (γk / θk) • grad_f (apdfpXMd θk s))) := by
  simp only [apdfpStep, apdfpXBar, one_mul, Matrix.transpose_one, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply]
  congr 2
  rw [smul_sub, smul_sub, smul_smul, smul_smul]
  have h1 : (θk / γk) * (γk / θk) = 1 := by field_simp
  rw [h1, one_smul, one_smul]
  abel

/-- Primal Moreau reduction when `B = 1` and `λ = 1`: for continuous convex `g : ℝ^d → ℝ`,
the APDFP primal update equals the NAG proximal step
`Prox_{(γ_k / θ_k) g}(x_k - (γ_k / θ_k) ∇f(x_k^{md}))`. -/
theorem apdfpStep_x_eq_proximalMap_of_one {d : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_conv : ConvexOn ℝ univ g)
    (hg_cont : Continuous g) {θk γk : ℝ} (hθ : 0 < θk) (hγ : 0 < γk)
    (s : APDFPState d d) :
    (apdfpStep grad_f g (1 : Matrix (Fin d) (Fin d) ℝ) 1 θk γk s).x =
      proximalMap (fun u ↦ (g u : EReal)) (Real.toNNReal (γk / θk))
        (s.x - (γk / θk) • grad_f (apdfpXMd θk s)) := by
  set z : EuclideanSpace ℝ (Fin d) := s.x - (γk / θk) • grad_f (apdfpXMd θk s)
  set τ : ℝ≥0 := Real.toNNReal (γk / θk)
  have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr (div_pos hγ hθ)
  have hτ_coe : (τ : ℝ) = γk / θk := Real.coe_toNNReal _ (div_pos hγ hθ).le
  have hτ_inv : τ⁻¹ = Real.toNNReal (θk / γk) := by
    apply NNReal.eq
    rw [NNReal.coe_inv, hτ_coe, Real.coe_toNNReal _ (div_pos hθ hγ).le, inv_div]
  obtain ⟨hg_prop, hg_epi, hg_lsc⟩ := convex_coe_properties hg_conv hg_cont
  have hmoreau := eq_proximalMap_add_smul_proximalMap_fenchelConjugate
    hg_prop hg_epi hg_lsc hτ_pos z
  have hy_eq : (apdfpStep grad_f g (1 : Matrix (Fin d) (Fin d) ℝ) 1 θk γk s).y =
      proximalMap (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun u ↦ (g u : EReal)))
        τ⁻¹ ((τ : ℝ)⁻¹ • z) := by
    rw [apdfpStep_y_eq_of_one grad_f g hθ hγ s, hτ_inv, hτ_coe, inv_div]
  have hx_eq : (apdfpStep grad_f g (1 : Matrix (Fin d) (Fin d) ℝ) 1 θk γk s).x =
      z - (γk / θk) • (apdfpStep grad_f g (1 : Matrix (Fin d) (Fin d) ℝ) 1 θk γk s).y := by
    simp only [apdfpStep, Matrix.transpose_one, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, z]
  rw [hx_eq, hy_eq, ← hτ_coe]
  nth_rw 1 [hmoreau]
  abel

/-- Reduction to PDFP (`θk = 1`, `γk = γ`): when `θk = 1`, the APDFP step reduces to the PDFP
update and sets `xAg = xNext`, `yAg = yNext`. -/
theorem apdfpStep_one_eq_pdfp {d r : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam γ : ℝ) (s : APDFPState d r) :
    let yNext := proximalMap
      (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal)))
      (Real.toNNReal (lam / γ))
      ((lam / γ) • B.toEuclideanLin (s.x - γ • grad_f s.x - γ • Bᵀ.toEuclideanLin s.y) + s.y)
    let xNext := s.x - γ • grad_f s.x - γ • Bᵀ.toEuclideanLin yNext
    apdfpStep grad_f g B lam 1 γ s = ⟨xNext, yNext, xNext, yNext⟩ := by
  simp only [apdfpStep, apdfpXMd, apdfpXBar, sub_self, zero_smul, one_smul, zero_add, div_one,
    mul_one]

end Algorithm

end Papers.arxiv_2511_00385

end
