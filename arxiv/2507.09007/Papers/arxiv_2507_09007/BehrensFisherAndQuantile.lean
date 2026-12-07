module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_09007.ExamplesAndCharacterization
public import Papers.arxiv_2507_09007.ExamplesExtensions
public import Papers.arxiv_2507_09007.MarginalAndBeyond

import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Behrens–Fisher and Nonparametric Quantile Examples (Appendix F)

Formalization of **Appendix F** (`imreview.tex:1275-1325`, Table 1 and Figure 10,
`arXiv:2507.09007v2`):

1. **Appendix F.1 — Behrens–Fisher** (`imreview.tex:1282-1307`, Table 1):
   - Two-sample unequal-variance normal model (`BehrensFisherParam`, `behrensFisherDiff`,
     `behrensFisherMeasure`, `behrensFisherLikelihood`), joint MLE maximization
     (`behrensFisherLikelihood_le_mle`), exact 1-D reduction of the 4-D profile relative
     likelihood (`relativeProfileLikelihood_behrensFisher_eq_iSup`), common-location shift
     invariance reducing nuisance dependence to `(φ, σ₁, σ₂)`
     (`map_relativeProfileLikelihood_behrensFisher_shift`), contour normality
     (`isPossibilityContour_behrensFisherProfile`), and strong validity
     (`stronglyValid_behrensFisherProfile`).
2. **Appendix F.2 — Nonparametric quantile** (`imreview.tex:1309-1325`, Figure 10):
   - Nonparametric class `acProbMeasuresReal` of Lebesgue-absolutely-continuous distributions on
     `ℝ`, continuous quantile functional `quantileFunctional` (`isQuantile_quantileFunctional`),
     Wasserman's empirical/profile count `wassermanCount`, literal vs. `n^n`-normalized profile
     ratio (`literalWassermanProfile`, `normalizedWassermanProfile`,
     `not_normalized_literalWassermanProfile` showing `1/4` at `n = 2, q = 1/2, v = 1`, exact
     ordering equivalence `literalWassermanProfile_le_iff_normalized`), `Binomial(n, q)` pivotal
     collapse (`hasLaw_wassermanCount_binomial`, `wassermanQuantileContour_eq_binomial`), and
     finite-sample strong validity across `acProbMeasuresReal`
     (`stronglyValid_wassermanQuantileIM`).

## Formalization Notes

See `README.md` (`## Formalization Notes`) for the `n^n` normalization constant omitted in
Wasserman's profile likelihood ratio at `imreview.tex:1311`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory Topology unitInterval

private lemma relativeProfileLikelihood_le_one_of_nonneg_bf {Z TT Phi : Type*}
    {p : TT → Z → ℝ} (z : Z) (hnn : ∀ θ, 0 ≤ p θ z) (g : TT → Phi) (φ : Phi) :
    relativeProfileLikelihood p g z φ ≤ 1 := by
  have hR_le : ∀ θ : TT, relativeLikelihood p z θ ≤ 1 := fun θ ↦ by
    rw [relativeLikelihood_def]
    by_cases hbdd : BddAbove (Set.range fun ϑ ↦ p ϑ z)
    · have hs_nn : 0 ≤ sSup (Set.range fun ϑ ↦ p ϑ z) :=
        Real.sSup_nonneg (by rintro _ ⟨ϑ, rfl⟩; exact hnn ϑ)
      rcases hs_nn.eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact (div_le_one hpos).mpr (le_csSup hbdd (mem_range_self θ))
    · simp [Real.sSup_of_not_bddAbove hbdd]
  rw [relativeProfileLikelihood_def]
  exact Real.sSup_le (by rintro _ ⟨θ, _, rfl⟩; exact hR_le θ) zero_le_one

/-! ### 1. Appendix F.1 — Behrens–Fisher Problem (`imreview.tex:1282-1307`, Table 1) -/

section BehrensFisher

/-- Four-dimensional parameter `Θ = ((Θ₁₁, Θ₁₂), (Θ₂₁, Θ₂₂))` with `Θ₁₂ > 0` and
`Θ₂₂ > 0`. -/
abbrev BehrensFisherParam := (ℝ × {s : ℝ // 0 < s}) × (ℝ × {s : ℝ // 0 < s})

private instance : Nonempty BehrensFisherParam :=
  ⟨((0, ⟨1, one_pos⟩), (0, ⟨1, one_pos⟩))⟩

/-- Target parameter `Φ = Θ₂₁ - Θ₁₁` (`imreview.tex:1283`). -/
def behrensFisherDiff (θ : BehrensFisherParam) : ℝ := θ.2.1 - θ.1.1
lemma behrensFisherDiff_def (θ : BehrensFisherParam) :
    behrensFisherDiff θ = θ.2.1 - θ.1.1 := by rfl

/-- Two-sample unequal-variance normal sampling law
`N(Θ₁₁, Θ₁₂²) ⊗ N(Θ₂₁, Θ₂₂²)` (`imreview.tex:1283`). -/
def behrensFisherMeasure (n₁ n₂ : ℕ) (θ : BehrensFisherParam) :
    Measure ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  (Measure.pi fun _ : Fin n₁ ↦ gaussianReal θ.1.1 (.mk (θ.1.2.1 ^ 2) (sq_nonneg _))).prod
    (Measure.pi fun _ : Fin n₂ ↦ gaussianReal θ.2.1 (.mk (θ.2.2.1 ^ 2) (sq_nonneg _)))

lemma behrensFisherMeasure_def (n₁ n₂ : ℕ) (θ : BehrensFisherParam) :
    behrensFisherMeasure n₁ n₂ θ =
      (Measure.pi fun _ : Fin n₁ ↦ gaussianReal θ.1.1 (.mk (θ.1.2.1 ^ 2) (sq_nonneg _))).prod
        (Measure.pi fun _ : Fin n₂ ↦
          gaussianReal θ.2.1 (.mk (θ.2.2.1 ^ 2) (sq_nonneg _))) := by
  rfl

theorem isProbabilityMeasure_behrensFisherMeasure (n₁ n₂ : ℕ) (θ : BehrensFisherParam) :
    IsProbabilityMeasure (behrensFisherMeasure n₁ n₂ θ) := by
  rw [behrensFisherMeasure_def]; infer_instance

local instance instIsProbabilityMeasureBF (n₁ n₂ : ℕ) (θ : BehrensFisherParam) :
    IsProbabilityMeasure (behrensFisherMeasure n₁ n₂ θ) :=
  isProbabilityMeasure_behrensFisherMeasure n₁ n₂ θ

/-- Joint two-sample normal likelihood `L(Θ; z₁, z₂) = L₁(Θ₁; z₁) L₂(Θ₂; z₂)`. -/
def behrensFisherLikelihood {n₁ n₂ : ℕ} (θ : BehrensFisherParam)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : ℝ :=
  normalLocScaleLikelihood θ.1 z.1 * normalLocScaleLikelihood θ.2 z.2

lemma behrensFisherLikelihood_def {n₁ n₂ : ℕ} (θ : BehrensFisherParam)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    behrensFisherLikelihood θ z =
      normalLocScaleLikelihood θ.1 z.1 * normalLocScaleLikelihood θ.2 z.2 := by rfl

theorem behrensFisherLikelihood_pos {n₁ n₂ : ℕ} (θ : BehrensFisherParam)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : 0 < behrensFisherLikelihood θ z :=
  mul_pos (normalLocScaleLikelihood_pos θ.1 z.1) (normalLocScaleLikelihood_pos θ.2 z.2)

theorem behrensFisherLikelihood_le_mle {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hv₁ : 0 < empiricalVariance z.1) (hv₂ : 0 < empiricalVariance z.2)
    (θ : BehrensFisherParam) :
    behrensFisherLikelihood θ z ≤
      behrensFisherLikelihood (normalLocScaleMLE z.1 hv₁, normalLocScaleMLE z.2 hv₂) z :=
  mul_le_mul (normalLocScaleLikelihood_le_mle hv₁ θ.1)
    (normalLocScaleLikelihood_le_mle hv₂ θ.2)
    (normalLocScaleLikelihood_pos _ _).le (normalLocScaleLikelihood_pos _ _).le

/-- Exact factorization of the joint relative likelihood in the Behrens–Fisher model. -/
theorem relativeLikelihood_behrensFisherLikelihood {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hv₁ : 0 < empiricalVariance z.1) (hv₂ : 0 < empiricalVariance z.2)
    (θ : BehrensFisherParam) :
    relativeLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂)) z θ =
      relativeLikelihood (normalLocScaleLikelihood (n := n₁)) z.1 θ.1 *
        relativeLikelihood (normalLocScaleLikelihood (n := n₂)) z.2 θ.2 := by
  let mle₁ := normalLocScaleMLE z.1 hv₁
  let mle₂ := normalLocScaleMLE z.2 hv₂
  have hsup : sSup (Set.range fun ϑ : BehrensFisherParam ↦ behrensFisherLikelihood ϑ z) =
      normalLocScaleLikelihood mle₁ z.1 * normalLocScaleLikelihood mle₂ z.2 :=
    le_antisymm
      (csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨ϑ, rfl⟩; exact behrensFisherLikelihood_le_mle hv₁ hv₂ ϑ))
      (le_csSup
        ⟨_, by rintro _ ⟨ϑ, rfl⟩; exact behrensFisherLikelihood_le_mle hv₁ hv₂ ϑ⟩
        (mem_range_self (mle₁, mle₂)))
  have hsup₁ : sSup (Set.range fun ϑ₁ : ℝ × {s : ℝ // 0 < s} ↦
      normalLocScaleLikelihood ϑ₁ z.1) = normalLocScaleLikelihood mle₁ z.1 :=
    le_antisymm
      (csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨ϑ₁, rfl⟩; exact normalLocScaleLikelihood_le_mle hv₁ ϑ₁))
      (le_csSup
        ⟨_, by rintro _ ⟨ϑ₁, rfl⟩; exact normalLocScaleLikelihood_le_mle hv₁ ϑ₁⟩
        (mem_range_self mle₁))
  have hsup₂ : sSup (Set.range fun ϑ₂ : ℝ × {s : ℝ // 0 < s} ↦
      normalLocScaleLikelihood ϑ₂ z.2) = normalLocScaleLikelihood mle₂ z.2 :=
    le_antisymm
      (csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨ϑ₂, rfl⟩; exact normalLocScaleLikelihood_le_mle hv₂ ϑ₂))
      (le_csSup
        ⟨_, by rintro _ ⟨ϑ₂, rfl⟩; exact normalLocScaleLikelihood_le_mle hv₂ ϑ₂⟩
        (mem_range_self mle₂))
  rw [relativeLikelihood_def, relativeLikelihood_def, relativeLikelihood_def,
    behrensFisherLikelihood_def, hsup, hsup₁, hsup₂]
  ring

/-- 1-D objective function profiled over the common mean nuisance coordinate `μ₁`. -/
def behrensFisherProfileRatio {n₁ n₂ : ℕ} (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (φ μ₁ : ℝ) : ℝ :=
  (1 + (empiricalMean z.1 - μ₁) ^ 2 / empiricalVariance z.1) ^ (-(n₁ : ℝ) / 2) *
    (1 + (empiricalMean z.2 - (μ₁ + φ)) ^ 2 / empiricalVariance z.2) ^ (-(n₂ : ℝ) / 2)

lemma behrensFisherProfileRatio_def {n₁ n₂ : ℕ} (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (φ μ₁ : ℝ) :
    behrensFisherProfileRatio z φ μ₁ =
      (1 + (empiricalMean z.1 - μ₁) ^ 2 / empiricalVariance z.1) ^ (-(n₁ : ℝ) / 2) *
        (1 + (empiricalMean z.2 - (μ₁ + φ)) ^ 2 / empiricalVariance z.2) ^
          (-(n₂ : ℝ) / 2) := by
  rfl

private lemma behrensFisherProfileRatio_mem_Icc {n₁ n₂ : ℕ}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} (hv₁ : 0 < empiricalVariance z.1)
    (hv₂ : 0 < empiricalVariance z.2) (φ μ₁ : ℝ) :
    behrensFisherProfileRatio z φ μ₁ ∈ Icc (0 : ℝ) 1 := by
  have h1_ge : 1 ≤ 1 + (empiricalMean z.1 - μ₁) ^ 2 / empiricalVariance z.1 :=
    le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hv₁.le)
  have h2_ge : 1 ≤ 1 + (empiricalMean z.2 - (μ₁ + φ)) ^ 2 / empiricalVariance z.2 :=
    le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hv₂.le)
  have h1_le1 :
      (1 + (empiricalMean z.1 - μ₁) ^ 2 / empiricalVariance z.1) ^
        (-(n₁ : ℝ) / 2) ≤ 1 := by
    rw [neg_div, Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1_ge (by positivity))
  have h2_le1 : (1 + (empiricalMean z.2 - (μ₁ + φ)) ^ 2 / empiricalVariance z.2) ^
      (-(n₂ : ℝ) / 2) ≤ 1 := by
    rw [neg_div, Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h2_ge (by positivity))
  rw [behrensFisherProfileRatio_def]
  refine ⟨mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _), ?_⟩
  exact (mul_le_mul h1_le1 h2_le1 (Real.rpow_nonneg (by linarith) _) zero_le_one).trans_eq
    (mul_one 1)

private lemma normalLocScale_rel_attained {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hv : 0 < empiricalVariance z) (μ : ℝ) :
    let s_star : {s : ℝ // 0 < s} :=
      ⟨√(empiricalVariance z + (empiricalMean z - μ) ^ 2),
        Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hv (sq_nonneg _))⟩
    relativeLikelihood (normalLocScaleLikelihood (n := n)) z (μ, s_star) =
      (1 + (empiricalMean z - μ) ^ 2 / empiricalVariance z) ^ (-(n : ℝ) / 2) := by
  intro s_star
  set v : ℝ := empiricalVariance z
  set d : ℝ := (empiricalMean z - μ) ^ 2
  have hvd_pos : 0 < v + d := add_pos_of_pos_of_nonneg hv (sq_nonneg _)
  rw [relativeLikelihood_normalLocScaleLikelihood hv, show s_star.1 ^ 2 = v + d from
    Real.sq_sqrt hvd_pos.le]
  have hzero : -(n : ℝ) * d / (2 * (v + d)) - ((n : ℝ) / 2) * (v / (v + d) - 1) = 0 := by
    field_simp [hvd_pos.ne']; ring
  rw [hzero, Real.exp_zero, mul_one,
    show v / (v + d) = (1 + d / v)⁻¹ by field_simp [hv.ne', hvd_pos.ne'],
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]

private lemma normalLocScale_rel_le_profile {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hv : 0 < empiricalVariance z) (θ : ℝ × {s : ℝ // 0 < s}) :
    relativeLikelihood (normalLocScaleLikelihood (n := n)) z θ ≤
      (1 + (empiricalMean z - θ.1) ^ 2 / empiricalVariance z) ^ (-(n : ℝ) / 2) := by
  rw [← relativeProfileLikelihood_normalLocScaleLikelihood hv θ.1, relativeProfileLikelihood_def]
  refine le_csSup ⟨1, by
      rintro _ ⟨ϑ, _, rfl⟩
      rw [relativeLikelihood_def]
      have hsup : sSup (Set.range fun ϑ' : ℝ × {s : ℝ // 0 < s} ↦
          normalLocScaleLikelihood ϑ' z) =
          normalLocScaleLikelihood (normalLocScaleMLE z hv) z :=
        le_antisymm (csSup_le (Set.range_nonempty _) (by
            rintro _ ⟨ϑ', rfl⟩; exact normalLocScaleLikelihood_le_mle hv ϑ'))
          (le_csSup
            ⟨_, by rintro _ ⟨ϑ', rfl⟩; exact normalLocScaleLikelihood_le_mle hv ϑ'⟩
            (mem_range_self (normalLocScaleMLE z hv)))
      rw [hsup]
      exact (div_le_one (normalLocScaleLikelihood_pos _ _)).mpr
        (normalLocScaleLikelihood_le_mle hv ϑ)⟩
    ⟨θ, rfl, rfl⟩

/-- **Exact 1-D Reduction of the Behrens–Fisher Profile Relative Likelihood
(`imreview.tex:1287`)**: eliminating `(Θ₁₂, Θ₂₂)` analytically leaves a 1-D
optimization over the nuisance location `μ₁` (`behrensFisherProfileRatio`). -/
theorem relativeProfileLikelihood_behrensFisher_eq_iSup {n₁ n₂ : ℕ} [NeZero n₁]
    [NeZero n₂] {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hv₁ : 0 < empiricalVariance z.1) (hv₂ : 0 < empiricalVariance z.2) (φ : ℝ) :
    relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
        behrensFisherDiff z φ =
      ⨆ μ₁ : ℝ, behrensFisherProfileRatio z φ μ₁ := by
  have hbdd : BddAbove (Set.range fun μ₁ : ℝ ↦ behrensFisherProfileRatio z φ μ₁) :=
    ⟨1, by
      rintro _ ⟨μ₁, rfl⟩
      exact (behrensFisherProfileRatio_mem_Icc hv₁ hv₂ φ μ₁).2⟩
  rw [relativeProfileLikelihood_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le
        ⟨_, ⟨(0, ⟨1, one_pos⟩), (φ, ⟨1, one_pos⟩)⟩,
          by simp [behrensFisherDiff], rfl⟩ ?_
    rintro _ ⟨⟨⟨μ₁, s₁⟩, ⟨μ₂, s₂⟩⟩, hmem, rfl⟩
    have hdiff : μ₂ - μ₁ = φ := hmem
    have hμ₂ : μ₂ = μ₁ + φ := by linarith
    rw [relativeLikelihood_behrensFisherLikelihood hv₁ hv₂, hμ₂]
    have h1 := normalLocScale_rel_le_profile hv₁ (μ₁, s₁)
    have h2 := normalLocScale_rel_le_profile hv₂ (μ₁ + φ, s₂)
    have h2_nn : 0 ≤
        relativeLikelihood (normalLocScaleLikelihood (n := n₂)) z.2 (μ₁ + φ, s₂) := by
      rw [relativeLikelihood_def]
      exact div_nonneg (normalLocScaleLikelihood_pos _ _).le
        (Real.sSup_nonneg (by rintro _ ⟨ϑ, rfl⟩; exact (normalLocScaleLikelihood_pos _ _).le))
    exact (mul_le_mul h1 h2 h2_nn (by positivity)).trans (le_ciSup hbdd μ₁)
  · refine ciSup_le fun μ₁ ↦ ?_
    let s₁ : {s : ℝ // 0 < s} :=
      ⟨√(empiricalVariance z.1 + (empiricalMean z.1 - μ₁) ^ 2),
        Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hv₁ (sq_nonneg _))⟩
    let s₂ : {s : ℝ // 0 < s} :=
      ⟨√(empiricalVariance z.2 + (empiricalMean z.2 - (μ₁ + φ)) ^ 2),
        Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hv₂ (sq_nonneg _))⟩
    let θ : BehrensFisherParam := ((μ₁, s₁), (μ₁ + φ, s₂))
    have hθ_mem : θ ∈ behrensFisherDiff ⁻¹' {φ} := by simp [behrensFisherDiff, θ]
    have hθ_val : relativeLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂)) z θ =
        behrensFisherProfileRatio z φ μ₁ := by
      rw [relativeLikelihood_behrensFisherLikelihood hv₁ hv₂]
      exact congrArg₂ (· * ·) (normalLocScale_rel_attained hv₁ μ₁)
        (normalLocScale_rel_attained hv₂ (μ₁ + φ))
    have hbdd_fib : BddAbove (relativeLikelihood
        (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂)) z ''
        (behrensFisherDiff ⁻¹' {φ})) :=
      ⟨1, by
        rintro _ ⟨ϑ, hmem, rfl⟩
        have hμ₂ : ϑ.2.1 = ϑ.1.1 + φ := by
          change behrensFisherDiff ϑ = φ at hmem
          dsimp [behrensFisherDiff] at hmem; linarith
        rw [relativeLikelihood_behrensFisherLikelihood hv₁ hv₂]
        have h2_nn : 0 ≤
            relativeLikelihood (normalLocScaleLikelihood (n := n₂)) z.2 ϑ.2 := by
          rw [relativeLikelihood_def]
          exact div_nonneg (normalLocScaleLikelihood_pos _ _).le
            (Real.sSup_nonneg
              (by rintro _ ⟨_, rfl⟩; exact (normalLocScaleLikelihood_pos _ _).le))
        have h2_le := normalLocScale_rel_le_profile hv₂ ϑ.2
        rw [hμ₂] at h2_le
        exact (mul_le_mul (normalLocScale_rel_le_profile hv₁ ϑ.1) h2_le h2_nn
          (by positivity)).trans (behrensFisherProfileRatio_mem_Icc hv₁ hv₂ φ ϑ.1.1).2⟩
    exact hθ_val ▸ le_csSup hbdd_fib ⟨θ, hθ_mem, rfl⟩

/-- Location-shift invariance of `behrensFisherLikelihood` and `relativeProfileLikelihood`. -/
lemma behrensFisherLikelihood_add_const {n₁ n₂ : ℕ} (c : ℝ) (θ : BehrensFisherParam)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    behrensFisherLikelihood ((θ.1.1 + c, θ.1.2), (θ.2.1 + c, θ.2.2))
        (fun i ↦ c + z.1 i, fun j ↦ c + z.2 j) =
      behrensFisherLikelihood θ z := by
  have h1 : ∀ {n : ℕ} (ϑ : ℝ × {s : ℝ // 0 < s}) (u : Fin n → ℝ),
      normalLocScaleLikelihood (ϑ.1 + c, ϑ.2) (fun i ↦ c + u i) =
        normalLocScaleLikelihood ϑ u := fun ϑ u ↦ by
    simp only [normalLocScaleLikelihood_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [gaussianPDFReal_def]
    congr 2; ring_nf
  rw [behrensFisherLikelihood_def, behrensFisherLikelihood_def, h1 θ.1 z.1, h1 θ.2 z.2]

theorem relativeProfileLikelihood_behrensFisher_add_const {n₁ n₂ : ℕ} (c : ℝ)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) (φ : ℝ) :
    relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
        behrensFisherDiff (fun i ↦ c + z.1 i, fun j ↦ c + z.2 j) φ =
      relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
        behrensFisherDiff z φ := by
  have hrange_all : (Set.range fun ϑ : BehrensFisherParam ↦
        behrensFisherLikelihood ϑ (fun i ↦ c + z.1 i, fun j ↦ c + z.2 j)) =
      Set.range fun ϑ : BehrensFisherParam ↦ behrensFisherLikelihood ϑ z := by
    ext y; simp only [mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨μ₁, s₁⟩, ⟨μ₂, s₂⟩⟩, rfl⟩
      refine ⟨((μ₁ - c, s₁), (μ₂ - c, s₂)), ?_⟩
      simpa [sub_add_cancel] using
        (behrensFisherLikelihood_add_const c ((μ₁ - c, s₁), (μ₂ - c, s₂)) z).symm
    · rintro ⟨⟨⟨μ₁, s₁⟩, ⟨μ₂, s₂⟩⟩, rfl⟩
      exact ⟨((μ₁ + c, s₁), (μ₂ + c, s₂)),
        behrensFisherLikelihood_add_const c ((μ₁, s₁), (μ₂, s₂)) z⟩
  have hrange_fib : (relativeLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
        (fun i ↦ c + z.1 i, fun j ↦ c + z.2 j) '' (behrensFisherDiff ⁻¹' {φ})) =
      (relativeLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂)) z ''
        (behrensFisherDiff ⁻¹' {φ})) := by
    ext y
    simp only [mem_image, mem_preimage, mem_singleton_iff, relativeLikelihood_def, hrange_all,
      behrensFisherDiff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨μ₁, s₁⟩, ⟨μ₂, s₂⟩⟩, hφ, rfl⟩
      refine ⟨((μ₁ - c, s₁), (μ₂ - c, s₂)), by linarith, ?_⟩
      congr 1; simpa [sub_add_cancel] using
        (behrensFisherLikelihood_add_const c ((μ₁ - c, s₁), (μ₂ - c, s₂)) z).symm
    · rintro ⟨⟨⟨μ₁, s₁⟩, ⟨μ₂, s₂⟩⟩, hφ, rfl⟩
      refine ⟨((μ₁ + c, s₁), (μ₂ + c, s₂)), by linarith, ?_⟩
      congr 1
      exact behrensFisherLikelihood_add_const c ((μ₁, s₁), (μ₂, s₂)) z
  rw [relativeProfileLikelihood_def, relativeProfileLikelihood_def, hrange_fib]

private lemma ae_pos_empiricalVariance_pi {n : ℕ} (hn : 1 < n) (μ : ℝ)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ gaussianReal μ (.mk (s ^ 2) (sq_nonneg s))),
      0 < empiricalVariance z := by
  let j₀ : Fin n := ⟨0, zero_lt_one.trans hn⟩
  let j₁ : Fin n := ⟨1, hn⟩
  have hij : j₀ ≠ j₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let μP : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ gaussianReal μ (.mk (s ^ 2) (sq_nonneg s))
  have hpair : μP.map (fun z ↦ (z j₀, z j₁)) =
      (gaussianReal μ (.mk (s ^ 2) (sq_nonneg s))).prod
        (gaussianReal μ (.mk (s ^ 2) (sq_nonneg s))) := by
    have hind := (iIndepFun_pi
      (μ := fun _ : Fin n ↦ gaussianReal μ (.mk (s ^ 2) (sq_nonneg s)))
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id).indepFun hij
    have hmap := hind.map_prod_eq_prod_map_map (measurable_pi_apply j₀).aemeasurable
      (measurable_pi_apply j₁).aemeasurable
    rwa [(measurePreserving_eval _ j₀).map_eq, (measurePreserving_eval _ j₁).map_eq] at hmap
  have : NullSingletonClass (gaussianReal μ (.mk (s ^ 2) (sq_nonneg s))) :=
    nullSingletonClass_gaussianReal (mt (congrArg NNReal.toReal) (pow_pos hs 2).ne')
  have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hdiag : μP {z | z j₀ = z j₁} = 0 := by
    rw [show {z : Fin n → ℝ | z j₀ = z j₁} =
        (fun z ↦ (z j₀, z j₁)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} from rfl,
      ← Measure.map_apply
        ((measurable_pi_apply j₀).prodMk (measurable_pi_apply j₁)) hdiag_meas,
      hpair, Measure.prod_apply hdiag_meas]
    simp [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} from
      fun x ↦ by ext y; simp [eq_comm], measure_singleton]
  rw [ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hdiag
  simp only [mem_ofPred_eq, not_lt] at hz ⊢
  have hzero : empiricalVariance z = 0 := le_antisymm hz (empiricalVariance_nonneg z)
  have hsum : ∑ i : Fin n, (z i - empiricalMean z) ^ 2 = 0 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans hn)
    rw [empiricalVariance_def] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hn_pos.ne')
  have h0 : z j₀ = empiricalMean z := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun i _ ↦ sq_nonneg (z i - empiricalMean z))
      (Finset.mem_univ j₀)).trans hsum.le)
    (sq_nonneg _)))
  have h1 : z j₁ = empiricalMean z := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun i _ ↦ sq_nonneg (z i - empiricalMean z))
      (Finset.mem_univ j₁)).trans hsum.le)
    (sq_nonneg _)))
  exact h0.trans h1.symm

private lemma measurable_empiricalMean_bf (n : ℕ) : Measurable (empiricalMean (n := n)) := by
  rw [show empiricalMean (n := n) = fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, z i from
    funext fun z ↦ empiricalMean_def z]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _

private lemma measurable_empiricalVariance_bf (n : ℕ) :
    Measurable (empiricalVariance (n := n)) := by
  rw [show empiricalVariance (n := n) =
      fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (z i - empiricalMean z) ^ 2 from
    funext fun z ↦ empiricalVariance_def z]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).sub (measurable_empiricalMean_bf n)).pow_const 2).const_mul _

private lemma measurable_behrensFisherProfileRatio {n₁ n₂ : ℕ} (φ μ₁ : ℝ) :
    Measurable
      (fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
        behrensFisherProfileRatio z φ μ₁) := by
  have heq :
      (fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ behrensFisherProfileRatio z φ μ₁) =
        fun z ↦ (1 + (empiricalMean z.1 - μ₁) ^ 2 / empiricalVariance z.1) ^
            (-(n₁ : ℝ) / 2) *
          (1 + (empiricalMean z.2 - (μ₁ + φ)) ^ 2 / empiricalVariance z.2) ^
            (-(n₂ : ℝ) / 2) := rfl
  rw [heq]
  have hm₁ : Measurable (fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      (1 + (empiricalMean z.1 - μ₁) ^ 2 / empiricalVariance z.1) ^ (-(n₁ : ℝ) / 2)) :=
    ((measurable_const.add ((((measurable_empiricalMean_bf n₁).comp measurable_fst).sub
      measurable_const).pow_const 2 |>.div
      ((measurable_empiricalVariance_bf n₁).comp measurable_fst))).pow_const _)
  have hm₂ : Measurable (fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      (1 + (empiricalMean z.2 - (μ₁ + φ)) ^ 2 / empiricalVariance z.2) ^ (-(n₂ : ℝ) / 2)) :=
    ((measurable_const.add ((((measurable_empiricalMean_bf n₂).comp measurable_snd).sub
      measurable_const).pow_const 2 |>.div
      ((measurable_empiricalVariance_bf n₂).comp measurable_snd))).pow_const _)
  exact hm₁.mul hm₂

private lemma behrensFisherProfileRatio_eq_iSup_rat {n₁ n₂ : ℕ}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} (hv₁ : 0 < empiricalVariance z.1)
    (hv₂ : 0 < empiricalVariance z.2) (φ : ℝ) :
    (⨆ μ₁ : ℝ, behrensFisherProfileRatio z φ μ₁) =
      ⨆ q : ℚ, behrensFisherProfileRatio z φ q := by
  have hbdd_q : BddAbove (Set.range fun q : ℚ ↦ behrensFisherProfileRatio z φ q) :=
    ⟨1, by rintro _ ⟨q, rfl⟩; exact (behrensFisherProfileRatio_mem_Icc hv₁ hv₂ φ q).2⟩
  have hbdd : BddAbove (Set.range fun μ₁ : ℝ ↦ behrensFisherProfileRatio z φ μ₁) :=
    ⟨1, by
      rintro _ ⟨μ₁, rfl⟩
      exact (behrensFisherProfileRatio_mem_Icc hv₁ hv₂ φ μ₁).2⟩
  refine le_antisymm ?_ (ciSup_le fun q ↦ le_ciSup hbdd (q : ℝ))
  refine ciSup_le fun μ₁ ↦ le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hcont : Continuous (fun t : ℝ ↦ behrensFisherProfileRatio z φ t) := by
    have h1_pos :
        ∀ t : ℝ, 0 < 1 + (empiricalMean z.1 - t) ^ 2 / empiricalVariance z.1 :=
      fun _ ↦ add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) hv₁.le)
    have h2_pos :
        ∀ t : ℝ, 0 < 1 + (empiricalMean z.2 - (t + φ)) ^ 2 / empiricalVariance z.2 :=
      fun _ ↦ add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) hv₂.le)
    refine (((continuous_const.add
        (((continuous_const.sub continuous_id).pow 2).div_const _)).rpow
        continuous_const (fun t ↦ Or.inl (h1_pos t).ne')).mul
      ((continuous_const.add
        (((continuous_const.sub (continuous_id.add continuous_const)).pow 2).div_const _)).rpow
        continuous_const (fun t ↦ Or.inl (h2_pos t).ne')))
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := μ₁)) δ hδ
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right μ₁ hr_pos)
  have hdist : dist (q : ℝ) μ₁ < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_lo)]; linarith
  have hval := hr hdist
  rw [Real.dist_eq, abs_lt] at hval
  exact (show behrensFisherProfileRatio z φ μ₁ < behrensFisherProfileRatio z φ q + δ by
    linarith [hval.1]).trans_le (add_le_add (le_ciSup hbdd_q q) le_rfl)

private def bfSupRat {n₁ n₂ : ℕ} (φ : ℝ)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : ℝ :=
  if 0 < empiricalVariance z.1 ∧ 0 < empiricalVariance z.2 then
    ⨆ q : ℚ, behrensFisherProfileRatio z φ q
  else 0

private lemma measurable_bfSupRat {n₁ n₂ : ℕ} (φ : ℝ) :
    Measurable (bfSupRat (n₁ := n₁) (n₂ := n₂) φ) := by
  refine measurable_of_Iic fun c ↦ ?_
  let S : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
    {z | 0 < empiricalVariance z.1 ∧ 0 < empiricalVariance z.2}
  have hset : (bfSupRat (n₁ := n₁) (n₂ := n₂) φ) ⁻¹' Iic c =
      (S ∩ ⋂ q : ℚ, {z | behrensFisherProfileRatio z φ q ≤ c}) ∪
      (Sᶜ ∩ {z | (0 : ℝ) ≤ c}) := by
    ext z
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      mem_compl_iff, bfSupRat, S]
    by_cases hz : 0 < empiricalVariance z.1 ∧ 0 < empiricalVariance z.2
    · simp only [hz, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]
      have hbdd : BddAbove (Set.range fun q : ℚ ↦ behrensFisherProfileRatio z φ q) :=
        ⟨1, by
          rintro _ ⟨q, rfl⟩
          exact (behrensFisherProfileRatio_mem_Icc hz.1 hz.2 φ q).2⟩
      exact ciSup_le_iff hbdd
    · simp [hz]
  rw [hset]
  have hmS : MeasurableSet S :=
    (measurableSet_lt measurable_const
      ((measurable_empiricalVariance_bf n₁).comp measurable_fst)).inter
      (measurableSet_lt measurable_const
        ((measurable_empiricalVariance_bf n₂).comp measurable_snd))
  exact (hmS.inter (MeasurableSet.iInter fun q : ℚ ↦
    (measurable_behrensFisherProfileRatio φ q) measurableSet_Iic)).union
    (hmS.compl.inter (MeasurableSet.const _))

/-- `AEMeasurable` regularity of
`relativeProfileLikelihood behrensFisherLikelihood behrensFisherDiff · φ`
for `1 < n₁, 1 < n₂`. -/
theorem aemeasurable_relativeProfileLikelihood_behrensFisher {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    (hn₂ : 1 < n₂) (θ : BehrensFisherParam) (φ : ℝ) :
    AEMeasurable (fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
        behrensFisherDiff z φ)
      (behrensFisherMeasure n₁ n₂ θ) := by
  have : NeZero n₁ := ⟨Nat.ne_of_gt (zero_lt_one.trans hn₁)⟩
  have : NeZero n₂ := ⟨Nat.ne_of_gt (zero_lt_one.trans hn₂)⟩
  have hae₁ :
      ∀ᵐ z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ∂(behrensFisherMeasure n₁ n₂ θ),
        0 < empiricalVariance z.1 := by
    have hfst : (behrensFisherMeasure n₁ n₂ θ).map Prod.fst =
        Measure.pi fun _ : Fin n₁ ↦ gaussianReal θ.1.1 (.mk (θ.1.2.1 ^ 2) (sq_nonneg _)) := by
      rw [behrensFisherMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
    exact ae_of_ae_map measurable_fst.aemeasurable (by
      rw [hfst]; exact ae_pos_empiricalVariance_pi hn₁ θ.1.1 θ.1.2.2)
  have hae₂ :
      ∀ᵐ z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ∂(behrensFisherMeasure n₁ n₂ θ),
        0 < empiricalVariance z.2 := by
    have hsnd : (behrensFisherMeasure n₁ n₂ θ).map Prod.snd =
        Measure.pi fun _ : Fin n₂ ↦ gaussianReal θ.2.1 (.mk (θ.2.2.1 ^ 2) (sq_nonneg _)) := by
      rw [behrensFisherMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
    exact ae_of_ae_map measurable_snd.aemeasurable (by
      rw [hsnd]; exact ae_pos_empiricalVariance_pi hn₂ θ.2.1 θ.2.2.2)
  refine (measurable_bfSupRat φ).aemeasurable.congr ?_
  filter_upwards [hae₁, hae₂] with z hv₁ hv₂
  rw [relativeProfileLikelihood_behrensFisher_eq_iSup hv₁ hv₂ φ,
    behrensFisherProfileRatio_eq_iSup_rat hv₁ hv₂ φ, bfSupRat]
  simp [hv₁, hv₂]

/-- **Common-Location Shift Invariance & Nuisance Reduction (`imreview.tex:1287`)**:
under `behrensFisherMeasure n₁ n₂ ((μ₁, s₁), (μ₁ + φ, s₂))`, the law of `R^{pr}(Z, φ)`
depends only on `(φ, s₁, s₂)` (not on `μ₁`), reducing `profileMarginalContour` to
optimization over `(s₁, s₂)`. -/
theorem map_relativeProfileLikelihood_behrensFisher_shift {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    (hn₂ : 1 < n₂) (μ₁ φ φ' : ℝ) (s₁ s₂ : {s : ℝ // 0 < s}) :
    (behrensFisherMeasure n₁ n₂ ((μ₁, s₁), (μ₁ + φ, s₂))).map (fun z ↦
        relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
          behrensFisherDiff z φ') =
      (behrensFisherMeasure n₁ n₂ ((0, s₁), (φ, s₂))).map (fun z ↦
        relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
          behrensFisherDiff z φ') := by
  let shift :
      (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → (Fin n₁ → ℝ) × (Fin n₂ → ℝ) :=
    Prod.map (fun u i ↦ μ₁ + u i) (fun v j ↦ μ₁ + v j)
  have hshift_meas : Measurable shift := by fun_prop
  have hmeas_law : behrensFisherMeasure n₁ n₂ ((μ₁, s₁), (μ₁ + φ, s₂)) =
      (behrensFisherMeasure n₁ n₂ ((0, s₁), (φ, s₂))).map shift := by
    have hmap_single : ∀ (n : ℕ) (m : ℝ) (s : {s : ℝ // 0 < s}),
        (Measure.pi fun _ : Fin n ↦ gaussianReal (μ₁ + m) (.mk (s.1 ^ 2) (sq_nonneg _))) =
          (Measure.pi fun _ : Fin n ↦ gaussianReal m (.mk (s.1 ^ 2) (sq_nonneg _))).map
            (fun u i ↦ μ₁ + u i) := fun n m s ↦ by
      refine Measure.pi_eq fun t ht ↦ ?_
      have hm_u : Measurable (fun (u : Fin n → ℝ) i ↦ μ₁ + u i) :=
        measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i)
      rw [Measure.map_apply hm_u (MeasurableSet.univ_pi ht)]
      have hpre : (fun (u : Fin n → ℝ) i ↦ μ₁ + u i) ⁻¹' Set.univ.pi t =
          Set.univ.pi fun i ↦ (μ₁ + ·) ⁻¹' t i := by ext u; simp
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Measure.map_apply (show Measurable (fun x : ℝ ↦ μ₁ + x) by fun_prop) (ht i),
        gaussianReal_map_const_add, add_comm m μ₁]
    rw [behrensFisherMeasure_def, behrensFisherMeasure_def]
    have hmap_prod : ((Measure.pi fun _ : Fin n₁ ↦
            gaussianReal 0 (.mk (s₁.1 ^ 2) (sq_nonneg _))).prod
          (Measure.pi fun _ : Fin n₂ ↦
            gaussianReal φ (.mk (s₂.1 ^ 2) (sq_nonneg _)))).map shift =
        ((Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 (.mk (s₁.1 ^ 2) (sq_nonneg _))).map
          (fun u i ↦ μ₁ + u i)).prod
        ((Measure.pi fun _ : Fin n₂ ↦ gaussianReal φ (.mk (s₂.1 ^ 2) (sq_nonneg _))).map
          (fun v j ↦ μ₁ + v j)) :=
      (Measure.map_prod_map _ _
        (measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i))
        (measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j))).symm
    rw [hmap_prod, ← hmap_single n₁ 0 s₁, ← hmap_single n₂ φ s₂, add_zero]
  have hmeas_map : AEMeasurable
      (fun z ↦ relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
        behrensFisherDiff z φ')
      ((behrensFisherMeasure n₁ n₂ ((0, s₁), (φ, s₂))).map shift) := by
    rw [← hmeas_law]
    exact aemeasurable_relativeProfileLikelihood_behrensFisher hn₁ hn₂ ((μ₁, s₁), (μ₁ + φ, s₂)) φ'
  rw [hmeas_law, AEMeasurable.map_map_of_aemeasurable hmeas_map hshift_meas.aemeasurable]
  congr 1; ext z
  exact relativeProfileLikelihood_behrensFisher_add_const μ₁ z φ'

theorem behrensFisher_profileMarginalContour_eq_at_zero_mean {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    (hn₂ : 1 < n₂) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) (φ : ℝ) :
    profileMarginalContour (behrensFisherMeasure n₁ n₂)
        (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂)) behrensFisherDiff z φ =
      sSup (Set.range fun sp : {s : ℝ // 0 < s} × {s : ℝ // 0 < s} ↦
        (behrensFisherMeasure n₁ n₂ ((0, sp.1), (φ, sp.2))).real {w |
          relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
              behrensFisherDiff w φ ≤
            relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
              behrensFisherDiff z φ}) := by
  let R := fun w : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
    relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
      behrensFisherDiff w φ
  rw [profileMarginalContour_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨((0, ⟨1, one_pos⟩), (φ, ⟨1, one_pos⟩)),
        by simp [behrensFisherDiff], rfl⟩⟩ ?_
    rintro _ ⟨⟨⟨μ₁, s₁⟩, ⟨μ₂, s₂⟩⟩, hmem, rfl⟩
    have hdiff : μ₂ - μ₁ = φ := hmem
    have hμ₂ : μ₂ = μ₁ + φ := by linarith
    have hm1 := aemeasurable_relativeProfileLikelihood_behrensFisher
      hn₁ hn₂ ((μ₁, s₁), (μ₁ + φ, s₂)) φ
    have hm0 := aemeasurable_relativeProfileLikelihood_behrensFisher
      hn₁ hn₂ ((0, s₁), (φ, s₂)) φ
    have hmap :=
      map_relativeProfileLikelihood_behrensFisher_shift hn₁ hn₂ μ₁ φ φ s₁ s₂
    have heq_prob :
        (behrensFisherMeasure n₁ n₂ ((μ₁, s₁), (μ₁ + φ, s₂))).real {w | R w ≤ R z} =
          (behrensFisherMeasure n₁ n₂ ((0, s₁), (φ, s₂))).real {w | R w ≤ R z} := by
      have h1 :
          (behrensFisherMeasure n₁ n₂ ((μ₁, s₁), (μ₁ + φ, s₂))).real
              {w | R w ≤ R z} =
            ((behrensFisherMeasure n₁ n₂ ((μ₁, s₁), (μ₁ + φ, s₂))).map R).real
              (Iic (R z)) := by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply_of_aemeasurable hm1 measurableSet_Iic]
        rfl
      have h0 : (behrensFisherMeasure n₁ n₂ ((0, s₁), (φ, s₂))).real {w | R w ≤ R z} =
          ((behrensFisherMeasure n₁ n₂ ((0, s₁), (φ, s₂))).map R).real (Iic (R z)) := by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply_of_aemeasurable hm0 measurableSet_Iic]
        rfl
      rw [h1, hmap, ← h0]
    dsimp only
    rw [hμ₂, heq_prob]
    exact le_csSup ⟨1, by rintro _ ⟨_, rfl⟩; exact measureReal_le_one⟩
      (mem_range_self (s₁, s₂))
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨s₁, s₂⟩, rfl⟩
    exact le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; exact measureReal_le_one⟩
      ⟨((0, s₁), (φ, s₂)), by simp [behrensFisherDiff], rfl⟩

/-- **Contour Normality (`imreview.tex:1287`)**: when `0 < empiricalVariance z.1` and
`0 < empiricalVariance z.2`, the Behrens–Fisher profile marginal contour is a possibility contour
(attaining `1` at `φ̂ = z̄₂ - z̄₁`). -/
theorem isPossibilityContour_behrensFisherProfile {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hv₁ : 0 < empiricalVariance z.1) (hv₂ : 0 < empiricalVariance z.2) :
    IsPossibilityContour (profileMarginalContour (behrensFisherMeasure n₁ n₂)
      (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂)) behrensFisherDiff z) := by
  have h01 : ∀ φ, 0 ≤ profileMarginalContour (behrensFisherMeasure n₁ n₂)
        (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂)) behrensFisherDiff z φ ∧
      profileMarginalContour (behrensFisherMeasure n₁ n₂)
          (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂)) behrensFisherDiff z φ ≤
        1 := fun φ ↦ by
    rw [profileMarginalContour_def]
    exact ⟨Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg),
      Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; exact measureReal_le_one) zero_le_one⟩
  let θHat : BehrensFisherParam := (normalLocScaleMLE z.1 hv₁, normalLocScaleMLE z.2 hv₂)
  let φHat : ℝ := behrensFisherDiff θHat
  refine isPossibilityContour_of_exists_eq_one h01 ⟨φHat, le_antisymm (h01 φHat).2 ?_⟩
  have hR_one : relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
      behrensFisherDiff z φHat = 1 := by
    refine le_antisymm (relativeProfileLikelihood_le_one_of_nonneg_bf z
        (fun θ ↦ (behrensFisherLikelihood_pos θ z).le) behrensFisherDiff φHat) ?_
    rw [relativeProfileLikelihood_behrensFisher_eq_iSup hv₁ hv₂ φHat]
    have hval : behrensFisherProfileRatio z φHat (empiricalMean z.1) = 1 := by
      have hμ2 : empiricalMean z.1 + φHat = empiricalMean z.2 := by
        dsimp only [φHat, behrensFisherDiff, θHat]
        rw [normalLocScaleMLE_def, normalLocScaleMLE_def]
        ring
      simp [behrensFisherProfileRatio, hμ2]
    exact hval ▸ le_ciSup ⟨1, by
      rintro _ ⟨μ₁, rfl⟩
      exact (behrensFisherProfileRatio_mem_Icc hv₁ hv₂ φHat μ₁).2⟩ (empiricalMean z.1)
  have huniv : {w : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) |
      relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
          behrensFisherDiff w φHat ≤
        relativeProfileLikelihood (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂))
          behrensFisherDiff z φHat} = univ := by
    ext w; simp only [mem_ofPred_eq, mem_univ, iff_true, hR_one]
    exact relativeProfileLikelihood_le_one_of_nonneg_bf w
      (fun θ ↦ (behrensFisherLikelihood_pos θ w).le) behrensFisherDiff φHat
  rw [profileMarginalContour_def]
  refine le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; exact measureReal_le_one⟩
    ⟨θHat, rfl, ?_⟩
  dsimp only; rw [huniv, probReal_univ]

/-- **Strong Validity of the Behrens–Fisher Profile Marginal IM (`imreview.tex:1287`,
Table 1)**: for `1 < n₁, 1 < n₂`,
`sup_Θ P_Θ{ π_Z^{pr}(Θ₂₁ - Θ₁₁) ≤ α } ≤ α` for all `α ∈ [0, 1]`. -/
theorem stronglyValid_behrensFisherProfile {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : BehrensFisherParam ↦
      (behrensFisherMeasure n₁ n₂ θ).real {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) |
        profileMarginalContour (behrensFisherMeasure n₁ n₂)
          (behrensFisherLikelihood (n₁ := n₁) (n₂ := n₂)) behrensFisherDiff z
          (behrensFisherDiff θ) ≤ α}) ≤ α :=
  stronglyValid_profileMarginalContour
    (fun θ ↦ aemeasurable_relativeProfileLikelihood_behrensFisher hn₁ hn₂ θ
      (behrensFisherDiff θ))

end BehrensFisher

/-! ### 2. Appendix F.2 — Nonparametric Quantile (`imreview.tex:1309-1325`, Figure 10) -/

section NonparametricQuantile

/-- The nonparametric class `probs^{ac}(ℝ)` of probability distributions on `ℝ` absolutely
continuous with respect to Lebesgue measure (`imreview.tex:1310`). -/
def acProbMeasuresReal : Set (ProbabilityMeasure ℝ) :=
  {P : ProbabilityMeasure ℝ | (P : Measure ℝ) ≪ volume}

lemma mem_acProbMeasuresReal_iff (P : ProbabilityMeasure ℝ) :
    P ∈ acProbMeasuresReal ↔ (P : Measure ℝ) ≪ volume := by rfl

theorem measure_singleton_eq_zero_of_mem_acProbMeasuresReal {P : ProbabilityMeasure ℝ}
    (hP : P ∈ acProbMeasuresReal) (x : ℝ) : (P : Measure ℝ) {x} = 0 :=
  hP (measure_singleton x)

/-- Quantile predicate `P(-∞, φ] ≥ q` and `P(-∞, φ) ≤ q`. -/
def IsQuantile (P : Measure ℝ) (q φ : ℝ) : Prop :=
  q ≤ P.real (Iic φ) ∧ P.real (Iio φ) ≤ q

lemma isQuantile_def (P : Measure ℝ) (q φ : ℝ) :
    IsQuantile P q φ = (q ≤ P.real (Iic φ) ∧ P.real (Iio φ) ≤ q) := by rfl

/-- The lower `q`-quantile functional `τ_q(P) = inf {x ∈ ℝ | q ≤ P(-∞, x]}`
(`imreview.tex:1310`). -/
def quantileFunctional (q : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  sInf {x : ℝ | q ≤ (P : Measure ℝ).real (Iic x)}

lemma quantileFunctional_def (q : ℝ) (P : ProbabilityMeasure ℝ) :
    quantileFunctional q P = sInf {x : ℝ | q ≤ (P : Measure ℝ).real (Iic x)} := by rfl

/-- For every `P ∈ probs^{ac}(ℝ)` and `q ∈ (0, 1)`, `quantileFunctional q P` is an exact
`q`-quantile with `P(-∞, quantileFunctional q P] = q` and
`P(-∞, quantileFunctional q P) = q`. -/
theorem isQuantile_quantileFunctional {P : ProbabilityMeasure ℝ} (hP : P ∈ acProbMeasuresReal)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    IsQuantile (P : Measure ℝ) q (quantileFunctional q P) ∧
      (P : Measure ℝ).real (Iic (quantileFunctional q P)) = q := by
  let μ : Measure ℝ := (P : Measure ℝ)
  have : IsProbabilityMeasure μ := P.prop
  let S : Set ℝ := {x : ℝ | q ≤ μ.real (Iic x)}
  have hS_ne : S.Nonempty := by
    have ht := (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hq.2)
    obtain ⟨M, hM⟩ := ht.exists
    refine ⟨M, ?_⟩
    rw [mem_ofPred_eq, ← cdf_eq_real]
    exact hM.le
  have hS_bdd : BddBelow S := by
    have ht := (tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hq.1)
    obtain ⟨m, hm⟩ := ht.exists
    refine ⟨m, fun x hx ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    rw [mem_ofPred_eq, ← cdf_eq_real] at hx
    have hmono := monotone_cdf μ hlt.le
    linarith
  set φ : ℝ := quantileFunctional q P
  have hle_right : q ≤ μ.real (Iic φ) := by
    have hseq : ∀ k : ℕ, ∃ x ∈ S, x < φ + 1 / ((k : ℝ) + 1) := fun k ↦
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right φ (by positivity))
    choose x hx_mem hx_lt using hseq
    have hx_ge : ∀ k : ℕ, φ ≤ x k := fun k ↦ csInf_le hS_bdd (hx_mem k)
    have ht_x : Tendsto x atTop (𝓝[≥] φ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hx_ge⟩
      have h_zero : Tendsto (fun k : ℕ ↦ φ + 1 / ((k : ℝ) + 1)) atTop (𝓝 (φ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h_zero
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero hx_ge
        (fun k ↦ (hx_lt k).le)
    have ht_cdf : Tendsto (fun k : ℕ ↦ cdf μ (x k)) atTop (𝓝 (cdf μ φ)) :=
      ((cdf μ).right_continuous φ).tendsto.comp ht_x
    have hge : q ≤ cdf μ φ := le_of_tendsto_of_tendsto' tendsto_const_nhds ht_cdf fun k ↦ by
      have hm := hx_mem k
      rwa [mem_ofPred_eq, ← cdf_eq_real] at hm
    rwa [← cdf_eq_real]
  have hle_left : μ.real (Iio φ) ≤ q := by
    have hiUnion : Iio φ = ⋃ k : ℕ, Iic (φ - 1 / ((k : ℝ) + 1)) := by
      ext y; simp only [mem_Iio, mem_iUnion, mem_Iic]
      refine ⟨fun hy ↦ ?_,
        fun ⟨k, hk⟩ ↦ lt_of_le_of_lt hk (sub_lt_self φ (by positivity))⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      exact ⟨k, by linarith⟩
    have hmono : Monotone (fun k : ℕ ↦ Iic (φ - 1 / ((k : ℝ) + 1))) := by
      intro a b hab y hy
      simp only [mem_Iic] at hy ⊢
      have h1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      linarith
    have hmeas_union : μ (Iio φ) = ⨆ k : ℕ, μ (Iic (φ - 1 / ((k : ℝ) + 1))) := by
      rw [hiUnion, hmono.measure_iUnion]
    have hle_enn : μ (Iio φ) ≤ ENNReal.ofReal q := by
      rw [hmeas_union]
      refine iSup_le fun k ↦ ?_
      have hnot : φ - 1 / ((k : ℝ) + 1) ∉ S :=
        notMem_of_lt_csInf (sub_lt_self φ (by positivity)) hS_bdd
      rw [mem_ofPred_eq, not_le] at hnot
      rw [← ofReal_cdf μ _, cdf_eq_real]
      exact ENNReal.ofReal_le_ofReal hnot.le
    exact ENNReal.toReal_le_of_le_ofReal hq.1.le hle_enn
  have hIio_eq_Iic : μ.real (Iio φ) = μ.real (Iic φ) := by
    have hdisj : Disjoint (Iio φ) {φ} := disjoint_singleton_right.mpr self_notMem_Iio
    have hunion : Iio φ ∪ {φ} = Iic φ := Iio_union_right
    have hsing : μ.real {φ} = 0 := by
      rw [measureReal_def, measure_singleton_eq_zero_of_mem_acProbMeasuresReal hP φ,
        ENNReal.toReal_zero]
    rw [← hunion, measureReal_union hdisj (measurableSet_singleton φ), hsing, add_zero]
  exact ⟨⟨hle_right, hle_left⟩, le_antisymm (hIio_eq_Iic ▸ hle_left) hle_right⟩

/-- Sample `q`-quantile `φ̂_z` (`imreview.tex:1313`). -/
def sampleQuantile {n : ℕ} (q : ℝ) (z : Fin n → ℝ) : ℝ :=
  sInf {x : ℝ | q ≤ (n : ℝ)⁻¹ * (Finset.univ.filter fun i : Fin n ↦ z i ≤ x).card}

lemma sampleQuantile_def {n : ℕ} (q : ℝ) (z : Fin n → ℝ) :
    sampleQuantile q z =
      sInf {x : ℝ |
        q ≤ (n : ℝ)⁻¹ * (Finset.univ.filter fun i : Fin n ↦ z i ≤ x).card} := by
  rfl

/-- Wasserman's count `v_q(z, φ)` (`imreview.tex:1313`):
`∑ 1(Z_i ≤ φ)` for `φ ≤ φ̂_z` and `∑ 1(Z_i < φ)` for `φ > φ̂_z`. -/
def wassermanCount {n : ℕ} (q : ℝ) (z : Fin n → ℝ) (φ : ℝ) : ℕ :=
  if φ ≤ sampleQuantile q z then
    (Finset.univ.filter fun i : Fin n ↦ z i ≤ φ).card
  else
    (Finset.univ.filter fun i : Fin n ↦ z i < φ).card

lemma wassermanCount_def {n : ℕ} (q : ℝ) (z : Fin n → ℝ) (φ : ℝ) :
    wassermanCount q z φ =
      if φ ≤ sampleQuantile q z then
        (Finset.univ.filter fun i : Fin n ↦ z i ≤ φ).card
      else
        (Finset.univ.filter fun i : Fin n ↦ z i < φ).card := by rfl

/-- Literal relative profile likelihood formula printed in `imreview.tex:1311`:
`(q / v)^v ((1 - q) / (n - v))^(n - v)` (which attains `n^{-n}` at `v = n q` rather than `1`). -/
def literalWassermanProfile (n : ℕ) (q : ℝ) (v : ℕ) : ℝ :=
  (q / (v : ℝ)) ^ v * ((1 - q) / ((n : ℝ) - (v : ℝ))) ^ (n - v)

lemma literalWassermanProfile_def (n : ℕ) (q : ℝ) (v : ℕ) :
    literalWassermanProfile n q v =
      (q / (v : ℝ)) ^ v * ((1 - q) / ((n : ℝ) - (v : ℝ))) ^ (n - v) := by rfl

/-- `n^n`-normalized empirical/profile likelihood ratio (`[0, 1]`-valued with maximum `1`). -/
def normalizedWassermanProfile (n : ℕ) (q : ℝ) (v : ℕ) : ℝ :=
  (n : ℝ) ^ n * literalWassermanProfile n q v

lemma normalizedWassermanProfile_def (n : ℕ) (q : ℝ) (v : ℕ) :
    normalizedWassermanProfile n q v = (n : ℝ) ^ n * literalWassermanProfile n q v := by rfl

/-- Exact `n^n` scaling relationship between `literalWassermanProfile` and
`normalizedWassermanProfile` (`imreview.tex:1311`). -/
theorem literalWassermanProfile_eq_inv_pow_mul_normalized {n : ℕ} (hn : 0 < n) (q : ℝ)
    (v : ℕ) :
    literalWassermanProfile n q v = ((n : ℝ) ^ n)⁻¹ * normalizedWassermanProfile n q v := by
  have hnn : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hn.ne')
  rw [normalizedWassermanProfile_def, inv_mul_cancel_left₀ hnn]

/-- **Literal Normalization Counterexample (`imreview.tex:1311`)**:
at `n = 2`, `q = 1/2`, `v = 1`, the literal formula `(q / v)^v ((1 - q) / (n - v))^(n - v)`
evaluates to `1/4 ≠ 1`, whereas `normalizedWassermanProfile 2 (1/2) 1 = 1`. -/
theorem not_normalized_literalWassermanProfile :
    literalWassermanProfile 2 (1 / 2) 1 = 1 / 4 ∧
      normalizedWassermanProfile 2 (1 / 2) 1 = 1 := by
  norm_num [literalWassermanProfile, normalizedWassermanProfile]

/-- Nonnegativity of `normalizedWassermanProfile` and `literalWassermanProfile` for
`q ∈ (0, 1)`. -/
theorem normalizedWassermanProfile_nonneg {n : ℕ} {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {v : ℕ}
    (hv : v ≤ n) : 0 ≤ normalizedWassermanProfile n q v := by
  have h1 : 0 ≤ q / (v : ℝ) := div_nonneg hq.1.le (Nat.cast_nonneg v)
  have h2 : 0 ≤ (1 - q) / ((n : ℝ) - (v : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hq.2.le) (sub_nonneg.mpr (by exact_mod_cast hv))
  rw [normalizedWassermanProfile_def, literalWassermanProfile_def]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg n) n)
    (mul_nonneg (pow_nonneg h1 v) (pow_nonneg h2 (n - v)))

/-- Exact `[0, 1]` upper bound for `normalizedWassermanProfile n q v` when `q ∈ (0, 1)`
and `v ≤ n`. -/
theorem normalizedWassermanProfile_le_one {n : ℕ} (hn : 0 < n) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) {v : ℕ} (hv : v ≤ n) :
    normalizedWassermanProfile n q v ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfact : normalizedWassermanProfile n q v =
      (((n : ℝ) * q / (v : ℝ)) ^ v) *
        (((n : ℝ) * (1 - q) / ((n : ℝ) - (v : ℝ))) ^ (n - v)) := by
    rw [normalizedWassermanProfile_def, literalWassermanProfile_def]
    have hsplit : (n : ℝ) ^ n = (n : ℝ) ^ v * (n : ℝ) ^ (n - v) := by
      rw [← pow_add, Nat.add_sub_cancel' hv]
    rw [hsplit]
    have h1 : (n : ℝ) ^ v * (q / (v : ℝ)) ^ v = ((n : ℝ) * q / (v : ℝ)) ^ v := by
      rw [← mul_pow]; congr 1; ring
    have h2 : (n : ℝ) ^ (n - v) * ((1 - q) / ((n : ℝ) - (v : ℝ))) ^ (n - v) =
        ((n : ℝ) * (1 - q) / ((n : ℝ) - (v : ℝ))) ^ (n - v) := by
      rw [← mul_pow]; congr 1; ring
    rw [← h1, ← h2]; ring
  rw [hfact]
  rcases Nat.eq_zero_or_pos v with rfl | hv_pos
  · simp only [CharP.cast_eq_zero, pow_zero, one_mul, tsub_zero,
      mul_div_cancel_left₀ _ hn_pos.ne']
    exact pow_le_one₀ (sub_nonneg.mpr hq.2.le) (by linarith [hq.1])
  · rcases hv.eq_or_lt with rfl | hv_lt
    · simp only [Nat.sub_self, pow_zero, mul_one, mul_div_cancel_left₀ _ hn_pos.ne']
      exact pow_le_one₀ hq.1.le hq.2.le
    · have hv_r : (0 : ℝ) < v := Nat.cast_pos.mpr hv_pos
      have hnv_r : (0 : ℝ) < (n : ℝ) - (v : ℝ) := sub_pos.mpr (by exact_mod_cast hv_lt)
      set a : ℝ := (n : ℝ) * q / (v : ℝ)
      set b : ℝ := (n : ℝ) * (1 - q) / ((n : ℝ) - (v : ℝ))
      have ha_pos : 0 < a := div_pos (mul_pos hn_pos hq.1) hv_r
      have hb_pos : 0 < b := div_pos (mul_pos hn_pos (sub_pos.mpr hq.2)) hnv_r
      have hlog : (v : ℝ) * Real.log a + ((n - v : ℕ) : ℝ) * Real.log b ≤ 0 := by
        have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha_pos) hv_r.le
        have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb_pos)
          (Nat.cast_nonneg (n - v))
        have halg1 : (v : ℝ) * (a - 1) = (n : ℝ) * q - (v : ℝ) := by
          dsimp only [a]; field_simp [hv_r.ne']
        have halg2 : ((n - v : ℕ) : ℝ) * (b - 1) =
            (n : ℝ) * (1 - q) - ((n : ℝ) - (v : ℝ)) := by
          rw [Nat.cast_sub hv]
          dsimp only [b]; field_simp [hnv_r.ne']
        linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_zero, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log ha_pos, Real.exp_log hb_pos] at hexp
      exact hexp

theorem normalizedWassermanProfile_eq_one_of_eq {n : ℕ} (hn : 0 < n) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) {v : ℕ} (hv : (v : ℝ) = (n : ℝ) * q) :
    normalizedWassermanProfile n q v = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : (0 : ℝ) < v := by rw [hv]; exact mul_pos hn_pos hq.1
  have hnv_pos : (0 : ℝ) < (n : ℝ) - (v : ℝ) := by
    rw [hv]; linarith [mul_pos hn_pos (sub_pos.mpr hq.2)]
  have hq1 : q / (v : ℝ) = (n : ℝ)⁻¹ := by
    rw [hv]; field_simp [hn_pos.ne', hq.1.ne']
  have hq2 : (1 - q) / ((n : ℝ) - (v : ℝ)) = (n : ℝ)⁻¹ := by
    rw [hv]
    have : (n : ℝ) - (n : ℝ) * q = (n : ℝ) * (1 - q) := by ring
    rw [this]; field_simp [hn_pos.ne', (sub_pos.mpr hq.2).ne']
  have hv_le : v ≤ n := by
    have : (v : ℝ) ≤ (n : ℝ) := by rw [hv]; nlinarith [hq.2]
    exact_mod_cast this
  rw [normalizedWassermanProfile_def, literalWassermanProfile_def, hq1, hq2,
    mul_comm ((n : ℝ) ^ n) _, mul_assoc, ← mul_assoc ((n : ℝ)⁻¹ ^ v), ← pow_add,
    add_comm v (n - v), Nat.sub_add_cancel hv_le, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero n hn_pos.ne')]

/-- Exact contour-ordering equivalence between the literal formula (`imreview.tex:1311`) and
the `n^n`-normalized profile likelihood ratio (`n > 0`). -/
theorem literalWassermanProfile_le_iff_normalized {n : ℕ} (hn : 0 < n) (q : ℝ)
    (v₁ v₂ : ℕ) :
    literalWassermanProfile n q v₁ ≤ literalWassermanProfile n q v₂ ↔
      normalizedWassermanProfile n q v₁ ≤ normalizedWassermanProfile n q v₂ := by
  have hpow : 0 < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn) n
  rw [normalizedWassermanProfile_def, normalizedWassermanProfile_def]
  exact (mul_le_mul_iff_right₀ hpow).symm

/-- Nonparametric ranking function induced by Wasserman's empirical/profile likelihood
(`imreview.tex:1311-1314`). -/
def wassermanRanking (n : ℕ) (q : ℝ) (z : Fin n → ℝ) (φ : ℝ) : ℝ :=
  literalWassermanProfile n q (wassermanCount q z φ)

lemma wassermanRanking_def (n : ℕ) (q : ℝ) (z : Fin n → ℝ) (φ : ℝ) :
    wassermanRanking n q z φ = literalWassermanProfile n q (wassermanCount q z φ) := by rfl

/-- Sample-quantile threshold equivalence proving measurability of `wassermanCount · φ`. -/
private lemma le_sampleQuantile_iff {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (z : Fin n → ℝ) (φ : ℝ) :
    φ ≤ sampleQuantile q z ↔
      (n : ℝ)⁻¹ * (Finset.univ.filter fun i : Fin n ↦ z i < φ).card < q := by
  let S : Set ℝ :=
    {x : ℝ | q ≤ (n : ℝ)⁻¹ * (Finset.univ.filter fun i : Fin n ↦ z i ≤ x).card}
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS_ne : S.Nonempty := by
    let M : ℝ := 1 + Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |z i|)
    refine ⟨M, ?_⟩
    have hall : ∀ i : Fin n, z i ≤ M := fun i ↦ by
      have hle := Finset.le_sup' (fun j : Fin n ↦ |z j|) (Finset.mem_univ i)
      linarith [le_abs_self (z i)]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ z i ≤ M).card = n := by
      rw [Finset.filter_true_of_mem (fun i _ ↦ hall i), Finset.card_fin]
    rw [mem_ofPred_eq, hcard, inv_mul_cancel₀ hn_pos.ne']
    exact hq.2.le
  have hS_bdd : BddBelow S := by
    let m : ℝ := -1 - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |z i|)
    refine ⟨m, fun x hx ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hnone : ∀ i : Fin n, ¬ z i ≤ x := fun i hzx ↦ by
      have hle := Finset.le_sup' (fun j : Fin n ↦ |z j|) (Finset.mem_univ i)
      linarith [neg_le_abs (z i)]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ z i ≤ x).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ hnone i)
    rw [mem_ofPred_eq, hcard, Nat.cast_zero, mul_zero] at hx
    linarith [hq.1]
  rw [sampleQuantile_def]
  constructor
  · intro hle
    by_contra hge
    push Not at hge
    let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ z i < φ
    have hF_ne : F.Nonempty := by
      by_contra hempty
      change q ≤ (n : ℝ)⁻¹ * (F.card : ℝ) at hge
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty, Nat.cast_zero,
        mul_zero] at hge
      linarith [hq.1]
    let x₀ : ℝ := (F.sup' hF_ne z + φ) / 2
    have hsup_lt : F.sup' hF_ne z < φ := by
      rw [Finset.sup'_lt_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hx₀_lt : x₀ < φ := by dsimp only [x₀]; linarith
    have hx₀_mem : x₀ ∈ S := by
      rw [mem_ofPred_eq]
      refine hge.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le))
      norm_cast
      refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have hle_sup := Finset.le_sup' z hi
      dsimp only [x₀]; linarith
    exact not_lt_of_ge (csInf_le hS_bdd hx₀_mem |>.trans' hle) hx₀_lt
  · intro hlt
    refine le_csInf hS_ne fun x hx ↦ ?_
    by_contra hlt_x
    push Not at hlt_x
    have hsub : (Finset.univ.filter fun i : Fin n ↦ z i ≤ x) ⊆
        (Finset.univ.filter fun i : Fin n ↦ z i < φ) := fun i hi ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hlt_x⟩
    have hcard_le : (Finset.univ.filter fun i : Fin n ↦ z i ≤ x).card ≤
        (Finset.univ.filter fun i : Fin n ↦ z i < φ).card := Finset.card_le_card hsub
    have hprob_le : (n : ℝ)⁻¹ * (Finset.univ.filter fun i : Fin n ↦ z i ≤ x).card ≤
        (n : ℝ)⁻¹ * (Finset.univ.filter fun i : Fin n ↦ z i < φ).card :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) (inv_nonneg.mpr hn_pos.le)
    rw [mem_ofPred_eq] at hx
    linarith

private lemma measurable_finset_sum_nat {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℕ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    have ha_m : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hs_m : Measurable (fun ω ↦ ∑ i ∈ s, f i ω) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ p.1 + p.2)).comp (ha_m.prodMk hs_m)

private lemma measurable_wassermanCount {n : ℕ} (hn : 0 < n) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    Measurable (fun z : Fin n → ℝ ↦ wassermanCount q z φ) := by
  have hm_le : Measurable (fun z : Fin n → ℝ ↦
      (Finset.univ.filter fun i : Fin n ↦ z i ≤ φ).card) := by
    have heq : (fun z : Fin n → ℝ ↦ (Finset.univ.filter fun i : Fin n ↦ z i ≤ φ).card) =
        fun z ↦ ∑ i : Fin n, if z i ≤ φ then (1 : ℕ) else 0 := by
      ext z; rw [Finset.card_filter]
    rw [heq]
    exact measurable_finset_sum_nat Finset.univ _ fun i _ ↦
      Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
  have hm_lt : Measurable (fun z : Fin n → ℝ ↦
      (Finset.univ.filter fun i : Fin n ↦ z i < φ).card) := by
    have heq : (fun z : Fin n → ℝ ↦ (Finset.univ.filter fun i : Fin n ↦ z i < φ).card) =
        fun z ↦ ∑ i : Fin n, if z i < φ then (1 : ℕ) else 0 := by
      ext z; rw [Finset.card_filter]
    rw [heq]
    exact measurable_finset_sum_nat Finset.univ _ fun i _ ↦
      Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
  have hcond_meas : MeasurableSet {z : Fin n → ℝ | φ ≤ sampleQuantile q z} := by
    rw [show {z : Fin n → ℝ | φ ≤ sampleQuantile q z} =
        {z : Fin n → ℝ |
          (n : ℝ)⁻¹ * (Finset.univ.filter fun i : Fin n ↦ z i < φ).card < q} by
      ext z; exact le_sampleQuantile_iff hn hq z φ]
    exact measurableSet_lt (measurable_const.mul (measurable_from_top.comp hm_lt)) measurable_const
  exact Measurable.ite hcond_meas hm_le hm_lt

theorem measurable_wassermanRanking {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (φ : ℝ) : Measurable (fun z : Fin n → ℝ ↦ wassermanRanking n q z φ) :=
  measurable_from_top.comp (measurable_wassermanCount hn hq φ)

/-- Almost-everywhere reduction of `wassermanCount q z φ` to `#{i | z i ≤ φ}` under
absolutely continuous i.i.d. sampling (`imreview.tex:1310-1313`). -/
theorem ae_wassermanCount_eq_card_le {n : ℕ} {P : ProbabilityMeasure ℝ}
    (hP : P ∈ acProbMeasuresReal) (q φ : ℝ) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ (P : Measure ℝ)),
      wassermanCount q z φ = (Finset.univ.filter fun i : Fin n ↦ z i ≤ φ).card := by
  have hne :
      ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ (P : Measure ℝ)), ∀ i : Fin n, z i ≠ φ := by
    rw [ae_all_iff]
    intro i
    have hi : (Measure.pi fun _ : Fin n ↦ (P : Measure ℝ)) {z | z i = φ} = 0 := by
      rw [show {z : Fin n → ℝ | z i = φ} = (fun z : Fin n → ℝ ↦ z i) ⁻¹' {φ} from rfl,
        ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton φ),
        (measurePreserving_eval (fun _ : Fin n ↦ (P : Measure ℝ)) i).map_eq]
      exact measure_singleton_eq_zero_of_mem_acProbMeasuresReal hP φ
    rw [ae_iff]
    exact measure_mono_null (fun z hz ↦ by simp only [mem_ofPred_eq, not_ne_iff] at hz; exact hz) hi
  filter_upwards [hne] with z hz
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ z i < φ) =
      Finset.univ.filter fun i : Fin n ↦ z i ≤ φ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hz i)⟩
  rw [wassermanCount_def, hfilt]; split_ifs <;> rfl

/-- **Exact `Binomial(n, q)` Pivotal Law (`imreview.tex:1311-1314`)**:
for any `P ∈ probs^{ac}(ℝ)`, `q ∈ (0, 1)`, and `φ` satisfying `P(-∞, φ] = q`
(in particular `φ = quantileFunctional q P`), the count `wassermanCount q Z φ` follows
`Bin(n, q)`. -/
theorem hasLaw_wassermanCount_binomial {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ}
    (hP : P ∈ acProbMeasuresReal) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {φ : ℝ}
    (hφ : (P : Measure ℝ).real (Iic φ) = q) :
    HasLaw (fun z : Fin n → ℝ ↦ wassermanCount q z φ)
      Bin(n, (⟨q, hq.1.le, hq.2.le⟩ : I))
      (Measure.pi fun _ : Fin n ↦ (P : Measure ℝ)) where
  aemeasurable := (measurable_wassermanCount hn hq φ).aemeasurable
  map_eq := by
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (P : Measure ℝ)
    let q₀ : I := ⟨q, hq.1.le, hq.2.le⟩
    have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
    refine Measure.ext_iff_singleton.mpr fun k ↦ ?_
    have hreal_eq :
        (μ.map (fun z ↦ wassermanCount q z φ)).real {k} = Bin(n, q₀).real {k} := by
      rw [map_measureReal_apply (measurable_wassermanCount hn hq φ) (measurableSet_singleton k)]
      have hcongr : μ.real {z : Fin n → ℝ | wassermanCount q z φ = k} =
          μ.real {z : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ z i ≤ φ).card = k} := by
        refine measureReal_congr ?_
        filter_upwards [ae_wassermanCount_eq_card_le hP q φ] with z hz
        simp [hz]
      change μ.real {z : Fin n → ℝ | wassermanCount q z φ = k} = Bin(n, q₀).real {k}
      rw [hcongr, binomial_real_singleton]
      by_cases hkn : k ≤ n
      · have hpart :
            {z : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ z i ≤ φ).card = k} =
              ⋃ S ∈ Finset.univ.powersetCard k,
                {z : Fin n → ℝ | Finset.univ.filter (fun i : Fin n ↦ z i ≤ φ) = S} := by
          ext z; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, exists_prop]
          exact ⟨fun hc ↦ ⟨_, hc, rfl⟩, fun ⟨S, hc, hS⟩ ↦ hS ▸ hc⟩
        have hdisj :
            (((Finset.univ : Finset (Fin n)).powersetCard k : Finset (Finset (Fin n))) :
              Set (Finset (Fin n))).PairwiseDisjoint
            fun S ↦
              {z : Fin n → ℝ | Finset.univ.filter (fun i : Fin n ↦ z i ≤ φ) = S} := by
          intro S₁ _ S₂ _ hne
          rw [Function.onFun, Set.disjoint_left]
          intro z h1 h2
          exact hne (h1.symm.trans h2)
        have hmeas_piece : ∀ S ∈ Finset.univ.powersetCard k, MeasurableSet
            {z : Fin n → ℝ | Finset.univ.filter (fun i : Fin n ↦ z i ≤ φ) = S} := by
          intro S _
          have hpi : {z : Fin n → ℝ | Finset.univ.filter (fun i : Fin n ↦ z i ≤ φ) = S} =
              Set.univ.pi (fun i : Fin n ↦ if i ∈ S then Iic φ else (Iic φ)ᶜ) := by
            ext z; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, Finset.ext_iff,
              Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
            · split_ifs with hi
              · exact (h i).mpr hi
              · exact fun hle ↦ hi ((h i).mp hle)
            · have hi := h i; split_ifs at hi with his
              · exact ⟨fun _ ↦ his, fun _ ↦ hi⟩
              · exact ⟨fun hle ↦ absurd hle hi, fun hmem ↦ absurd hmem his⟩
          rw [hpi]
          refine MeasurableSet.univ_pi fun i ↦ ?_
          split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Iic.compl]
        rw [hpart, measureReal_biUnion_finset hdisj hmeas_piece]
        have hpiece_val : ∀ S ∈ Finset.univ.powersetCard k,
            μ.real {z : Fin n → ℝ | Finset.univ.filter (fun i : Fin n ↦ z i ≤ φ) = S} =
              (q₀ : ℝ) ^ k * (1 - (q₀ : ℝ)) ^ (n - k) := by
          intro S hS
          have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
          have hpi : {z : Fin n → ℝ | Finset.univ.filter (fun i : Fin n ↦ z i ≤ φ) = S} =
              Set.univ.pi (fun i : Fin n ↦ if i ∈ S then Iic φ else (Iic φ)ᶜ) := by
            ext z; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, Finset.ext_iff,
              Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
            · split_ifs with hi
              · exact (h i).mpr hi
              · exact fun hle ↦ hi ((h i).mp hle)
            · have hi := h i; split_ifs at hi with his
              · exact ⟨fun _ ↦ his, fun _ ↦ hi⟩
              · exact ⟨fun hle ↦ absurd hle hi, fun hmem ↦ absurd hmem his⟩
          rw [hpi, measureReal_def, Measure.pi_pi]
          have hprod :
              ∏ i : Fin n, ((P : Measure ℝ) (if i ∈ S then Iic φ else (Iic φ)ᶜ)).toReal =
                (q₀ : ℝ) ^ k * (1 - (q₀ : ℝ)) ^ (n - k) := by
            have hc1 :
                ∀ i : Fin n, ((P : Measure ℝ) (if i ∈ S then Iic φ else (Iic φ)ᶜ)).toReal =
                  if i ∈ S then (q₀ : ℝ) else 1 - (q₀ : ℝ) := fun i ↦ by
              split_ifs with hi
              · exact hφ
              · rw [← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic, hφ]
            have hfilt_s : Finset.univ.filter (Membership.mem S) = S := by ext i; simp
            have hfilt_ns : (Finset.univ.filter fun i : Fin n ↦ ¬ i ∈ S) = Finset.univ \ S := by
              ext i; simp
            simp_rw [hc1, Finset.prod_ite, Finset.prod_const, hfilt_s, hfilt_ns,
              Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSk]
          rw [ENNReal.toReal_prod, hprod]
        rw [Finset.sum_congr rfl hpiece_val, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      · have hn_lt : n < k := Nat.lt_of_not_ge hkn
        have hempty :
            {z : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ z i ≤ φ).card = k} = ∅ := by
          ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          have hle : (Finset.univ.filter fun i : Fin n ↦ z i ≤ φ).card ≤ n := by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ z i ≤ φ)
          omega
        rw [hempty, measureReal_empty, Nat.choose_eq_zero_of_lt hn_lt, Nat.cast_zero, zero_mul,
          zero_mul]
    have hm1 := measure_ne_top (μ.map (fun z ↦ wassermanCount q z φ)) {k}
    have hm2 := measure_ne_top (Bin(n, q₀)) {k}
    rw [← ENNReal.ofReal_toReal hm1, ← ENNReal.ofReal_toReal hm2]
    exact congrArg ENNReal.ofReal hreal_eq

/-- Class of `n`-fold i.i.d. product measures drawn from `acProbMeasuresReal`. -/
def acIIDClass (n : ℕ) : Set (ProbabilityMeasure (Fin n → ℝ)) :=
  {Q : ProbabilityMeasure (Fin n → ℝ) |
    ∃ P ∈ acProbMeasuresReal,
      (Q : Measure (Fin n → ℝ)) = Measure.pi fun _ : Fin n ↦ (P : Measure ℝ)}

lemma mem_acIIDClass_iff {n : ℕ} (Q : ProbabilityMeasure (Fin n → ℝ)) :
    Q ∈ acIIDClass n ↔
      ∃ P ∈ acProbMeasuresReal,
        (Q : Measure (Fin n → ℝ)) = Measure.pi fun _ : Fin n ↦ (P : Measure ℝ) := by rfl

/-- Marginal `q`-quantile functional extracted from the first coordinate of an i.i.d. law
`Q ∈ acIIDClass n` (`0 < n`). -/
def iidQuantileFunctional {n : ℕ} (hn : 0 < n) (q : ℝ)
    (Q : ProbabilityMeasure (Fin n → ℝ)) : ℝ :=
  quantileFunctional q
    ⟨(Q : Measure (Fin n → ℝ)).map (Function.eval (⟨0, hn⟩ : Fin n)),
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply (⟨0, hn⟩ : Fin n)).aemeasurable).mpr Q.prop⟩

lemma iidQuantileFunctional_pi {n : ℕ} (hn : 0 < n) (q : ℝ) (P : ProbabilityMeasure ℝ) :
    iidQuantileFunctional hn q ⟨Measure.pi fun _ : Fin n ↦ (P : Measure ℝ), inferInstance⟩ =
      quantileFunctional q P := by
  dsimp only [iidQuantileFunctional]
  congr 1; apply Subtype.ext
  exact (measurePreserving_eval (fun _ : Fin n ↦ (P : Measure ℝ)) ⟨0, hn⟩).map_eq

/-- **Pivotal Collapse of the Nonparametric Quantile Functional IM Contour
(`imreview.tex:1311-1314`)**: under `acIIDClass n`, `functionalIMContour` evaluates
exactly as a `Binomial(n, q)` tail probability independent of `P ∈ probs^{ac}(ℝ)`. -/
theorem wassermanQuantileContour_eq_binomial {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ}
    (hP : P ∈ acProbMeasuresReal) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (z : Fin n → ℝ) :
    functionalIMContour (acIIDClass n) (iidQuantileFunctional hn q) (wassermanRanking n q)
        z (quantileFunctional q P) =
      Bin(n, (⟨q, hq.1.le, hq.2.le⟩ : I)).real {k : ℕ |
        literalWassermanProfile n q k ≤ literalWassermanProfile n q (wassermanCount q z
          (quantileFunctional q P))} := by
  set φ : ℝ := quantileFunctional q P
  let q₀ : I := ⟨q, hq.1.le, hq.2.le⟩
  let bprob : ℝ := Bin(n, q₀).real {k : ℕ |
    literalWassermanProfile n q k ≤ literalWassermanProfile n q (wassermanCount q z φ)}
  have hQ_mem : (⟨Measure.pi fun _ : Fin n ↦ (P : Measure ℝ), inferInstance⟩ :
      ProbabilityMeasure (Fin n → ℝ)) ∈ acIIDClass n := ⟨P, hP, rfl⟩
  have hQ_τ : iidQuantileFunctional hn q
      ⟨Measure.pi fun _ : Fin n ↦ (P : Measure ℝ), inferInstance⟩ = φ :=
    iidQuantileFunctional_pi hn q P
  have hlaw_eval : ∀ (P' : ProbabilityMeasure ℝ) (hP' : P' ∈ acProbMeasuresReal)
      (hτ' : quantileFunctional q P' = φ),
      (Measure.pi fun _ : Fin n ↦ (P' : Measure ℝ)).real {w : Fin n → ℝ |
        wassermanRanking n q w φ ≤ wassermanRanking n q z φ} = bprob := by
    intro P' hP' hτ'
    have hφ' : (P' : Measure ℝ).real (Iic φ) = q :=
      hτ' ▸ (isQuantile_quantileFunctional hP' hq).2
    have hlaw := hasLaw_wassermanCount_binomial hn hP' hq hφ'
    have hset : {w : Fin n → ℝ | wassermanRanking n q w φ ≤ wassermanRanking n q z φ} =
        (fun w ↦ wassermanCount q w φ) ⁻¹'
          {k : ℕ | literalWassermanProfile n q k ≤
            literalWassermanProfile n q (wassermanCount q z φ)} := rfl
    rw [hset, ← map_measureReal_apply (measurable_wassermanCount hn hq φ)
      (MeasurableSet.of_discrete), hlaw.map_eq]
  rw [functionalIMContour_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le
        ⟨bprob, ⟨⟨Measure.pi fun _ : Fin n ↦ (P : Measure ℝ), inferInstance⟩,
          ⟨hQ_mem, hQ_τ⟩, hlaw_eval P hP rfl⟩⟩ ?_
    rintro _ ⟨Q, ⟨⟨P', hP', hQ_eq⟩, hτ⟩, rfl⟩
    have hP'_τ : quantileFunctional q P' = φ := by
      have hmap : ((Q : Measure (Fin n → ℝ)).map (Function.eval (⟨0, hn⟩ : Fin n))) =
          (P' : Measure ℝ) := by
        rw [hQ_eq,
          (measurePreserving_eval (fun _ : Fin n ↦ (P' : Measure ℝ)) ⟨0, hn⟩).map_eq]
      dsimp only [iidQuantileFunctional] at hτ
      have hpeq : (⟨(Q : Measure (Fin n → ℝ)).map (Function.eval (⟨0, hn⟩ : Fin n)),
          (Measure.isProbabilityMeasure_map_iff
            (measurable_pi_apply (⟨0, hn⟩ : Fin n)).aemeasurable).mpr Q.prop⟩ :
          ProbabilityMeasure ℝ) = P' := by
        ext1; exact hmap
      rw [← hτ, hpeq]
    exact (show (Q : Measure (Fin n → ℝ)).real {w |
        wassermanRanking n q w φ ≤ wassermanRanking n q z φ} = bprob by
      rw [hQ_eq]; exact hlaw_eval P' hP' hP'_τ).le
  · exact (hlaw_eval P hP rfl).symm.trans_le (le_csSup ⟨1, by
        rintro _ ⟨_, _, rfl⟩; exact measureReal_le_one⟩
      ⟨⟨Measure.pi fun _ : Fin n ↦ (P : Measure ℝ), inferInstance⟩, ⟨hQ_mem, hQ_τ⟩, rfl⟩)

/-- **Finite-Sample Strong Validity of Wasserman's Nonparametric Quantile IM
(`imreview.tex:1311-1314`, Figure 10)**: for every `n > 0`, `q ∈ (0, 1)`, and `α ∈ [0, 1]`,
`sup_{Q ∈ acIIDClass n} Q{ π_Z(τ_q(Q)) ≤ α } ≤ α`. -/
theorem stronglyValid_wassermanQuantileIM {n : ℕ} (hn : 0 < n)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup ((fun Q : ProbabilityMeasure (Fin n → ℝ) ↦
      (Q : Measure (Fin n → ℝ)).real {z : Fin n → ℝ |
        functionalIMContour (acIIDClass n) (iidQuantileFunctional hn q) (wassermanRanking n q)
          z (iidQuantileFunctional hn q Q) ≤ α}) '' acIIDClass n) ≤ α :=
  stronglyValid_functionalIMContour (acIIDClass n) (iidQuantileFunctional hn q)
    (wassermanRanking n q)
    (fun Q _ ↦ (measurable_wassermanRanking hn hq (iidQuantileFunctional hn q Q)).aemeasurable)

end NonparametricQuantile

end Papers.arxiv_2507_09007

