module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.DNNFirstProjection
public import Papers.arxiv_2509_12356.DNNHajekDominance
public import Papers.arxiv_2509_12356.DNNSelectorAndLr
public import Papers.arxiv_2509_12356.GenUStatAssumptions
public import Papers.arxiv_2509_12356.TDNNDefs
public import Papers.arxiv_2509_12356.TDNNHajekDominance

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2509_12356.HoeffdingDecomp
import Papers.arxiv_2509_12356.HoeffdingVariance

/-!
# Two-Scale TDNN First-Projection Non-Cancellation, Hájek Dominance, and $L^r$

Formalization of the two-scale distributional nearest-neighbor (TDNN) first-projection selector
non-cancellation, $O(s_2(n)^{-1})$ first-projection variance bounds, row-wise $L^r$ square-LLN
condition, and asymptotic Hájek dominance (`Parts/Supp_TDNN_HajekDominance.tex` and
`Parts/Main_TDNN.tex`) under standard Lean axioms.

## Main declarations

- `tdnnFirstProjProfile`, `tdnnFirstProjBias`, `tdnn_selector_non_cancellation`,
  `hoeffdingProjVar_one_tdnnKernel_eq`, `hoeffdingProjVar_one_tdnnKernel_bounds`: uniform
  non-cancellation of the TDNN selector combination (`lem:tdnn_selector_non_cancellation`) and
  $O(s_2(n)^{-1})$ first-projection variance bounds (`eq:tdnn_first_projection_target_rate`).
- `tdnn_row_Lr_moment_bound`, `tdnn_row_Lr`, `tdnn_hajek_dominance`: quantitative $L^{r_\eta}$
  bound and row-wise $L^r$ square-LLN condition (`lem:tdnn_row_Lr`), and asymptotic Hájek
  dominance (`thm:TDNN_Hajek_Dominance`).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_TDNN_HajekDominance.tex`, `Parts/Main_TDNN.tex`) under
standard Lean axioms:

- Lemma 19: `tdnn_selector_non_cancellation`.
- Eq. (8.42): `hoeffdingProjVar_one_tdnnKernel_bounds`.
- Lemma 20: `tdnn_row_Lr_moment_bound`, `tdnn_row_Lr`.
- Theorem 4.1: `tdnn_hajek_dominance`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Selector Non-Cancellation and First-Projection Variance Bounds -/

section NonCancellationAndFirstProjBounds

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

/-- Combined TDNN first-projection selector coefficient $\tilde{q}_{\mathfrak{S}}(u)$. -/
noncomputable def tdnnFirstProjProfile {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s₁ s₂ : ℕ) (x u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ)) * dnnSelectorProfile φ s₁ x u +
    tdnnWeight2 (k := k) s₁ s₂ * dnnSelectorProfile φ s₂ x u

/-- Unfolding lemma for `tdnnFirstProjProfile`. -/
lemma tdnnFirstProjProfile_def {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s₁ s₂ : ℕ) (x u : EuclideanSpace ℝ (Fin k)) :
    tdnnFirstProjProfile φ s₁ s₂ x u =
      tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ)) * dnnSelectorProfile φ s₁ x u +
        tdnnWeight2 (k := k) s₁ s₂ * dnnSelectorProfile φ s₂ x u := (rfl)

/-- Combined TDNN first-projection bias $\tilde{b}_{\mathfrak{S}}(u)$. -/
noncomputable def tdnnFirstProjBias {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ : EuclideanSpace ℝ (Fin k) → ℝ) (s₁ s₂ : ℕ) (x u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ)) * dnnFirstProjBias φ μ s₁ x u +
    tdnnWeight2 (k := k) s₁ s₂ * dnnFirstProjBias φ μ s₂ x u

/-- Unfolding lemma for `tdnnFirstProjBias`. -/
lemma tdnnFirstProjBias_def {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ : EuclideanSpace ℝ (Fin k) → ℝ) (s₁ s₂ : ℕ) (x u : EuclideanSpace ℝ (Fin k)) :
    tdnnFirstProjBias φ μ s₁ s₂ x u =
      tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ)) * dnnFirstProjBias φ μ s₁ x u +
        tdnnWeight2 (k := k) s₁ s₂ * dnnFirstProjBias φ μ s₂ x u := (rfl)

private lemma measurable_tdnnFirstProjProfile (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (tdnnFirstProjProfile φ s₁ s₂ x) :=
  ((measurable_dnnSelectorProfile φ s₁ x).const_mul _).add
    ((measurable_dnnSelectorProfile φ s₂ x).const_mul _)

private lemma measurable_tdnnFirstProjBias (φ : Measure (EuclideanSpace ℝ (Fin k)))
    [SigmaFinite φ] {μ : EuclideanSpace ℝ (Fin k) → ℝ} (hμ : Measurable μ)
    (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (tdnnFirstProjBias φ μ s₁ s₂ x) :=
  ((measurable_dnnFirstProjBias φ hμ s₁ x).const_mul _).add
    ((measurable_dnnFirstProjBias φ hμ s₂ x).const_mul _)

private lemma memLp_tdnnFirstProjBias (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) (s₁ s₂ : ℕ) :
    MemLp (tdnnFirstProjBias φ μ s₁ s₂ x) 2 φ :=
  ((memLp_dnnFirstProjBias hM x s₁).const_mul _).add
    ((memLp_dnnFirstProjBias hM x s₂).const_mul _)

/-- Uniform non-cancellation of the two-scale TDNN selector profile combination
(`lem:tdnn_selector_non_cancellation`):
$\frac{c_q}{s_2(n)} \le \int \tilde{q}_{\mathfrak{S}}(u)^2\,\varphi(du) \le \frac{C_q}{s_2(n)}$. -/
theorem tdnn_selector_non_cancellation (hM : IsNprModel φ f μ σSq P_XY)
    {s₁ s₂ : ℕ → ℕ} (hK : IsKernelOrderRatio s₁ s₂)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∃ c_q C_q : ℝ, 0 < c_q ∧ 0 < C_q ∧ ∀ n : ℕ,
      c_q / (s₂ n : ℝ) ≤ ∫ u, tdnnFirstProjProfile φ (s₁ n) (s₂ n) x u ^ 2 ∂φ ∧
        ∫ u, tdnnFirstProjProfile φ (s₁ n) (s₂ n) x u ^ 2 ∂φ ≤ C_q / (s₂ n : ℝ) := by
  have := hM.prob_φ
  obtain ⟨C₁, C₂, hC₁, hC₂, hW⟩ := hK.tdnnWeight_bounds hM.hk
  let c : ℝ := hK.c
  have hc0 : 0 < c := hK.hc_pos
  refine ⟨c ^ 2 / 8, 2 * C₁ ^ 2 / c + 2 * C₂ ^ 2 + 1, by positivity, by positivity, fun n ↦ ?_⟩
  have hs₁ : 1 ≤ s₁ n := hK.pos_s₁ n
  have hs₁₂ : s₁ n < s₂ n := hK.lt_s₁₂ n
  have hs₂ : 1 ≤ s₂ n := by omega
  let q₁ := dnnSelectorProfile φ (s₁ n) x
  let q₂ := dnnSelectorProfile φ (s₂ n) x
  have hq_sq_int : ∀ s : ℕ, Integrable (fun u ↦ dnnSelectorProfile φ s x u ^ 2) φ := fun s ↦ by
    refine (integrable_const (1 : ℝ)).mono
      ((measurable_dnnSelectorProfile φ s x).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have h := dnnSelectorProfile_nonneg_le_one φ s x u
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_one]
    exact pow_le_one₀ h.1 h.2
  have hq₁₂_int : Integrable (fun u ↦ q₁ u * q₂ u) φ := by
    refine (integrable_const (1 : ℝ)).mono
      ((measurable_dnnSelectorProfile φ (s₁ n) x).mul
        (measurable_dnnSelectorProfile φ (s₂ n) x)).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have h₁ := dnnSelectorProfile_nonneg_le_one φ (s₁ n) x u
    have h₂ := dnnSelectorProfile_nonneg_le_one φ (s₂ n) x u
    rw [Real.norm_of_nonneg (mul_nonneg h₁.1 h₂.1), norm_one]
    exact (mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one).trans_eq (mul_one _)
  have hs₁_r : (1 : ℝ) ≤ (s₁ n : ℝ) := by exact_mod_cast hs₁
  have hs₂_r : (1 : ℝ) ≤ (s₂ n : ℝ) := by exact_mod_cast hs₂
  have hs₁_pos : (0 : ℝ) < (s₁ n : ℝ) := by linarith
  have hs₂_pos : (0 : ℝ) < (s₂ n : ℝ) := by linarith
  have h2s₁_pos : 0 < 2 * (s₁ n : ℝ) - 1 := by linarith
  have h2s₂_pos : 0 < 2 * (s₂ n : ℝ) - 1 := by linarith
  have hs₁₂_pos : 0 < (s₁ n : ℝ) + (s₂ n : ℝ) - 1 := by linarith
  have hI11 : ∫ u, q₁ u ^ 2 ∂φ = (2 * (s₁ n : ℝ) - 1)⁻¹ := by
    have hr := integral_dnnSelectorProfile_rpow hM x hs₁ (a := 2) zero_lt_two
    have hcast : 2 * ((s₁ n - 1 : ℕ) : ℝ) + 1 = 2 * (s₁ n : ℝ) - 1 := by
      rw [Nat.cast_sub hs₁]; push_cast; ring
    rw [hcast] at hr
    simpa only [Real.rpow_two] using hr
  have hI22 : ∫ u, q₂ u ^ 2 ∂φ = (2 * (s₂ n : ℝ) - 1)⁻¹ := by
    have hr := integral_dnnSelectorProfile_rpow hM x hs₂ (a := 2) zero_lt_two
    have hcast : 2 * ((s₂ n - 1 : ℕ) : ℝ) + 1 = 2 * (s₂ n : ℝ) - 1 := by
      rw [Nat.cast_sub hs₂]; push_cast; ring
    rw [hcast] at hr
    simpa only [Real.rpow_two] using hr
  have hI12 : ∫ u, q₁ u * q₂ u ∂φ = ((s₁ n : ℝ) + (s₂ n : ℝ) - 1)⁻¹ := by
    have hr := integral_dnnSelectorProfile_mul_rpow hM x hs₁ hs₂ zero_le_one zero_le_one
      (by norm_num : (0 : ℝ) < 1 + 1)
    have hcast : 1 * ((s₁ n - 1 : ℕ) : ℝ) + 1 * ((s₂ n - 1 : ℕ) : ℝ) + 1 =
        (s₁ n : ℝ) + (s₂ n : ℝ) - 1 := by
      rw [Nat.cast_sub hs₁, Nat.cast_sub hs₂]; push_cast; ring
    rw [hcast] at hr
    simpa only [Real.rpow_one] using hr
  let a : ℝ := tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ))
  let b : ℝ := tdnnWeight2 (k := k) (s₁ n) (s₂ n)
  let I₁₁ : ℝ := (2 * (s₁ n : ℝ) - 1)⁻¹
  let I₂₂ : ℝ := (2 * (s₂ n : ℝ) - 1)⁻¹
  let I₁₂ : ℝ := ((s₁ n : ℝ) + (s₂ n : ℝ) - 1)⁻¹
  have hI₁₁_pos : 0 < I₁₁ := inv_pos.mpr h2s₁_pos
  have ha2_int : Integrable (fun u ↦ a ^ 2 * q₁ u ^ 2) φ := (hq_sq_int (s₁ n)).const_mul _
  have hab_int : Integrable (fun u ↦ 2 * a * b * (q₁ u * q₂ u)) φ := hq₁₂_int.const_mul _
  have hb2_int : Integrable (fun u ↦ b ^ 2 * q₂ u ^ 2) φ := (hq_sq_int (s₂ n)).const_mul _
  have hQ_eq : ∫ u, tdnnFirstProjProfile φ (s₁ n) (s₂ n) x u ^ 2 ∂φ =
      a ^ 2 * I₁₁ + 2 * a * b * I₁₂ + b ^ 2 * I₂₂ := by
    have hexp : (fun u ↦ tdnnFirstProjProfile φ (s₁ n) (s₂ n) x u ^ 2) =
        fun u ↦ a ^ 2 * q₁ u ^ 2 + 2 * a * b * (q₁ u * q₂ u) + b ^ 2 * q₂ u ^ 2 := by
      ext u; simp only [tdnnFirstProjProfile_def, a, b, q₁, q₂]; ring
    rw [hexp,
      integral_add (f := fun u ↦ a ^ 2 * q₁ u ^ 2 + 2 * a * b * (q₁ u * q₂ u))
        (g := fun u ↦ b ^ 2 * q₂ u ^ 2) (ha2_int.add hab_int) hb2_int,
      integral_add (f := fun u ↦ a ^ 2 * q₁ u ^ 2)
        (g := fun u ↦ 2 * a * b * (q₁ u * q₂ u)) ha2_int hab_int,
      integral_const_mul, integral_const_mul, integral_const_mul, hI11, hI12, hI22]
  have hlo : c ^ 2 / 8 / (s₂ n : ℝ) ≤ a ^ 2 * I₁₁ + 2 * a * b * I₁₂ + b ^ 2 * I₂₂ := by
    have hsq_id : I₁₁ * (a ^ 2 * I₁₁ + 2 * a * b * I₁₂ + b ^ 2 * I₂₂) =
        (a * I₁₁ + b * I₁₂) ^ 2 + b ^ 2 * (I₁₁ * I₂₂ - I₁₂ ^ 2) := by ring
    have hquad_ge : b ^ 2 * ((I₁₁ * I₂₂ - I₁₂ ^ 2) / I₁₁) ≤
        a ^ 2 * I₁₁ + 2 * a * b * I₁₂ + b ^ 2 * I₂₂ := by
      have h1 : I₁₁ * (b ^ 2 * ((I₁₁ * I₂₂ - I₁₂ ^ 2) / I₁₁)) = b ^ 2 * (I₁₁ * I₂₂ - I₁₂ ^ 2) := by
        field_simp [hI₁₁_pos.ne']
      have hmul : I₁₁ * (b ^ 2 * ((I₁₁ * I₂₂ - I₁₂ ^ 2) / I₁₁)) ≤
          I₁₁ * (a ^ 2 * I₁₁ + 2 * a * b * I₁₂ + b ^ 2 * I₂₂) := by
        rw [h1, hsq_id]
        linarith [sq_nonneg (a * I₁₁ + b * I₁₂)]
      exact le_of_mul_le_mul_left hmul hI₁₁_pos
    have hdet_eq : (I₁₁ * I₂₂ - I₁₂ ^ 2) / I₁₁ =
        ((s₂ n : ℝ) - (s₁ n : ℝ)) ^ 2 /
          ((2 * (s₂ n : ℝ) - 1) * ((s₁ n : ℝ) + (s₂ n : ℝ) - 1) ^ 2) := by
      dsimp only [I₁₁, I₂₂, I₁₂]
      field_simp [h2s₁_pos.ne', h2s₂_pos.ne', hs₁₂_pos.ne']
      ring
    have hb1 : 1 < b := hK.one_lt_tdnnWeight2 hM.hk n
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have hratio := hK.ratio_bounds n
    have hdiff_ge : c * (s₂ n : ℝ) ≤ (s₂ n : ℝ) - (s₁ n : ℝ) := by
      have h2 := hratio.2
      rw [div_le_iff₀ hs₂_pos] at h2
      dsimp only [c]; linarith
    have hdiff_sq : (c * (s₂ n : ℝ)) ^ 2 ≤ ((s₂ n : ℝ) - (s₁ n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc0.le hs₂_pos.le) hdiff_ge 2
    have hs1_lt_s2 : (s₁ n : ℝ) < (s₂ n : ℝ) := by exact_mod_cast hs₁₂
    have hden_le : (2 * (s₂ n : ℝ) - 1) * ((s₁ n : ℝ) + (s₂ n : ℝ) - 1) ^ 2 ≤
        8 * (s₂ n : ℝ) ^ 3 := by
      have h1 : 2 * (s₂ n : ℝ) - 1 ≤ 2 * (s₂ n : ℝ) := by linarith
      have h2 : (s₁ n : ℝ) + (s₂ n : ℝ) - 1 ≤ 2 * (s₂ n : ℝ) := by linarith
      have h3 : ((s₁ n : ℝ) + (s₂ n : ℝ) - 1) ^ 2 ≤ (2 * (s₂ n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hs₁₂_pos.le h2 2
      calc (2 * (s₂ n : ℝ) - 1) * ((s₁ n : ℝ) + (s₂ n : ℝ) - 1) ^ 2
          ≤ (2 * (s₂ n : ℝ)) * (2 * (s₂ n : ℝ)) ^ 2 :=
            mul_le_mul h1 h3 (sq_nonneg _) (by positivity)
        _ = 8 * (s₂ n : ℝ) ^ 3 := by ring
    have hden_pos : 0 < (2 * (s₂ n : ℝ) - 1) * ((s₁ n : ℝ) + (s₂ n : ℝ) - 1) ^ 2 :=
      mul_pos h2s₂_pos (sq_pos_of_pos hs₁₂_pos)
    have hfrac_ge : c ^ 2 / 8 / (s₂ n : ℝ) ≤
        ((s₂ n : ℝ) - (s₁ n : ℝ)) ^ 2 /
          ((2 * (s₂ n : ℝ) - 1) * ((s₁ n : ℝ) + (s₂ n : ℝ) - 1) ^ 2) := by
      calc c ^ 2 / 8 / (s₂ n : ℝ) = (c * (s₂ n : ℝ)) ^ 2 / (8 * (s₂ n : ℝ) ^ 3) := by
            field_simp [hs₂_pos.ne']
        _ ≤ ((s₂ n : ℝ) - (s₁ n : ℝ)) ^ 2 / (8 * (s₂ n : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right hdiff_sq (by positivity)
        _ ≤ ((s₂ n : ℝ) - (s₁ n : ℝ)) ^ 2 /
              ((2 * (s₂ n : ℝ) - 1) * ((s₁ n : ℝ) + (s₂ n : ℝ) - 1) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    calc c ^ 2 / 8 / (s₂ n : ℝ) = 1 * (c ^ 2 / 8 / (s₂ n : ℝ)) := (one_mul _).symm
      _ ≤ b ^ 2 * ((I₁₁ * I₂₂ - I₁₂ ^ 2) / I₁₁) :=
          mul_le_mul hb2 (hfrac_ge.trans_eq hdet_eq.symm) (by positivity) (sq_nonneg b)
      _ ≤ a ^ 2 * I₁₁ + 2 * a * b * I₁₂ + b ^ 2 * I₂₂ := hquad_ge
  have hhi : ∫ u, tdnnFirstProjProfile φ (s₁ n) (s₂ n) x u ^ 2 ∂φ ≤
      (2 * C₁ ^ 2 / c + 2 * C₂ ^ 2 + 1) / (s₂ n : ℝ) := by
    have hpt : ∀ u, tdnnFirstProjProfile φ (s₁ n) (s₂ n) x u ^ 2 ≤
        2 * a ^ 2 * q₁ u ^ 2 + 2 * b ^ 2 * q₂ u ^ 2 := fun u ↦ by
      simp only [tdnnFirstProjProfile_def, a, b, q₁, q₂]
      calc (tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ)) *
              dnnSelectorProfile φ (s₁ n) x u +
            tdnnWeight2 (k := k) (s₁ n) (s₂ n) * dnnSelectorProfile φ (s₂ n) x u) ^ 2
          ≤ 2 * ((tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ)) *
                dnnSelectorProfile φ (s₁ n) x u) ^ 2 +
              (tdnnWeight2 (k := k) (s₁ n) (s₂ n) * dnnSelectorProfile φ (s₂ n) x u) ^ 2) :=
            add_sq_le
        _ = 2 * (tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ))) ^ 2 *
              dnnSelectorProfile φ (s₁ n) x u ^ 2 +
            2 * tdnnWeight2 (k := k) (s₁ n) (s₂ n) ^ 2 *
              dnnSelectorProfile φ (s₂ n) x u ^ 2 := by ring
    have ha_le : |a| ≤ C₁ := by
      have hs_ratio : (s₁ n : ℝ) / (s₂ n : ℝ) ≤ 1 :=
        (div_le_one hs₂_pos).mpr (by exact_mod_cast hs₁₂.le)
      have ha_abs : |a| = |tdnnWeight1 (k := k) (s₁ n) (s₂ n)| * ((s₁ n : ℝ) / (s₂ n : ℝ)) := by
        dsimp only [a]; rw [abs_mul, abs_of_nonneg (div_nonneg hs₁_pos.le hs₂_pos.le)]
      rw [ha_abs]
      exact (mul_le_mul_of_nonneg_right (hW n).1 (div_nonneg hs₁_pos.le hs₂_pos.le)).trans
        (mul_le_of_le_one_right hC₁ hs_ratio)
    have ha2_le : a ^ 2 ≤ C₁ ^ 2 := by
      rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha_le 2
    have hb2_le : b ^ 2 ≤ C₂ ^ 2 := by
      rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) (hW n).2 2
    have hI11_le : I₁₁ ≤ (c * (s₂ n : ℝ))⁻¹ := by
      have h1 : c * (s₂ n : ℝ) ≤ 2 * (s₁ n : ℝ) - 1 := by
        have hlo_r := (hK.ratio_bounds n).1
        rw [le_div_iff₀ hs₂_pos] at hlo_r
        dsimp only [c]; linarith
      exact inv_anti₀ (mul_pos hc0 hs₂_pos) h1
    have hI22_le : I₂₂ ≤ (s₂ n : ℝ)⁻¹ := inv_anti₀ hs₂_pos (by linarith)
    have hsum_int : Integrable (fun u ↦ tdnnFirstProjProfile φ (s₁ n) (s₂ n) x u ^ 2) φ := by
      have hexp : (fun u ↦ tdnnFirstProjProfile φ (s₁ n) (s₂ n) x u ^ 2) =
          fun u ↦ a ^ 2 * q₁ u ^ 2 + 2 * a * b * (q₁ u * q₂ u) + b ^ 2 * q₂ u ^ 2 := by
        ext u; simp only [tdnnFirstProjProfile_def, a, b, q₁, q₂]; ring
      rw [hexp]; exact (ha2_int.add hab_int).add hb2_int
    calc ∫ u, tdnnFirstProjProfile φ (s₁ n) (s₂ n) x u ^ 2 ∂φ
        ≤ ∫ u, (2 * a ^ 2 * q₁ u ^ 2 + 2 * b ^ 2 * q₂ u ^ 2) ∂φ :=
          integral_mono hsum_int ((hq_sq_int (s₁ n)).const_mul _ |>.add
            ((hq_sq_int (s₂ n)).const_mul _)) hpt
      _ = 2 * a ^ 2 * I₁₁ + 2 * b ^ 2 * I₂₂ := by
          rw [integral_add ((hq_sq_int (s₁ n)).const_mul _) ((hq_sq_int (s₂ n)).const_mul _),
            integral_const_mul, integral_const_mul, hI11, hI22]
      _ ≤ 2 * C₁ ^ 2 * (c * (s₂ n : ℝ))⁻¹ + 2 * C₂ ^ 2 * (s₂ n : ℝ)⁻¹ := by
          gcongr
      _ = (2 * C₁ ^ 2 / c + 2 * C₂ ^ 2) / (s₂ n : ℝ) := by
          field_simp [hc0.ne', hs₂_pos.ne']
      _ ≤ (2 * C₁ ^ 2 / c + 2 * C₂ ^ 2 + 1) / (s₂ n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hs₂_pos.le
  exact ⟨hQ_eq ▸ hlo, hhi⟩

/-- Exact orthogonal decomposition of the first-order Hoeffding projection variance for
`tdnnKernel`: $\zeta_{\mathfrak{S}}^1(x) = \int \tilde{q}_{\mathfrak{S}}(u)^2
\sigma_\varepsilon^2(u)\,\varphi(du) + \int \tilde{b}_{\mathfrak{S}}(u)^2\,\varphi(du)$ for
$1 \le s_1 \le s_2$. -/
theorem hoeffdingProjVar_one_tdnnKernel_eq (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    hoeffdingProjVar P_XY (Measure.dirac ()) s₂ (tdnnKernel (k := k) s₁ s₂ x) 1 =
      (∫ u, tdnnFirstProjProfile φ s₁ s₂ x u ^ 2 * σSq u ∂φ) +
        ∫ u, tdnnFirstProjBias φ μ s₁ s₂ x u ^ 2 ∂φ := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hm_k : Measurable (Function.uncurry (tdnnKernel (k := k) s₁ s₂ x)) :=
    (measurable_tdnnKernel s₁ s₂ x).comp measurable_fst
  have hk2 := memLp_hoeffdingKernel P_XY (Measure.dirac ()) hm_k (memLp_tdnnKernel hM x s₁ s₂) 1
  have hk0 := integral_hoeffdingKernel_eq_zero P_XY (Measure.dirac ())
    ((memLp_tdnnKernel hM x s₁ s₂).integrable one_le_two) 1
  have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1)
      (EuclideanSpace ℝ (Fin k) × ℝ)).symm P_XY
      (Measure.pi fun _ : Fin 1 ↦ P_XY) := (measurePreserving_funUnique P_XY (Fin 1)).symm
  have hvar_eq : hoeffdingProjVar P_XY (Measure.dirac ()) s₂ (tdnnKernel (k := k) s₁ s₂ x) 1 =
      ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
        hoeffdingKernel P_XY (Measure.dirac ()) s₂ (tdnnKernel (k := k) s₁ s₂ x) 1
          (fun _ ↦ z) ^ 2 ∂P_XY := by
    rw [hoeffdingProjVar_def,
      variance_of_integral_eq_zero hk2.aestronglyMeasurable.aemeasurable hk0,
      ← hmp1.hasLaw.integral_comp hk2.integrable_sq.aestronglyMeasurable]
    rfl
  let q := tdnnFirstProjProfile φ s₁ s₂ x
  let b := tdnnFirstProjBias φ μ s₁ s₂ x
  have hq_meas := measurable_tdnnFirstProjProfile φ s₁ s₂ x
  have hb_meas := measurable_tdnnFirstProjBias φ hM.measurable_mu s₁ s₂ x
  let B_q : ℝ := |tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ))| +
    |tdnnWeight2 (k := k) s₁ s₂|
  have hq_abs_le : ∀ u, |q u| ≤ B_q := fun u ↦ by
    have h₁ := dnnSelectorProfile_nonneg_le_one φ s₁ x u
    have h₂ := dnnSelectorProfile_nonneg_le_one φ s₂ x u
    dsimp only [q, B_q, tdnnFirstProjProfile]
    calc |tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ)) * dnnSelectorProfile φ s₁ x u +
            tdnnWeight2 (k := k) s₁ s₂ * dnnSelectorProfile φ s₂ x u|
        ≤ |tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ)) * dnnSelectorProfile φ s₁ x u| +
            |tdnnWeight2 (k := k) s₁ s₂ * dnnSelectorProfile φ s₂ x u| := abs_add_le _ _
      _ = |tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ))| * dnnSelectorProfile φ s₁ x u +
            |tdnnWeight2 (k := k) s₁ s₂| * dnnSelectorProfile φ s₂ x u := by
          rw [abs_mul (tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ))),
            abs_mul (tdnnWeight2 (k := k) s₁ s₂), abs_of_nonneg h₁.1, abs_of_nonneg h₂.1]
      _ ≤ |tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ))| * 1 +
            |tdnnWeight2 (k := k) s₁ s₂| * 1 := by
          gcongr
          · exact h₁.2
          · exact h₂.2
      _ = B_q := by ring
  have hq_bdd : ∃ C, ∀ u, |q u ^ 2| ≤ C := ⟨B_q ^ 2, fun u ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (q u)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq_abs_le u) 2⟩
  have hT1_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      q z.1 ^ 2 * (z.2 - μ z.1) ^ 2) P_XY := by
    refine hM.integrable_err_sq.bdd_mul (c := B_q ^ 2)
      ((hq_meas.pow_const 2).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (q z.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq_abs_le z.1) 2
  have hqb_lp : MemLp (fun u ↦ 2 * (q u * b u)) 2 φ := by
    have hq_top : MemLp q ∞ φ := memLp_top_of_bound hq_meas.aestronglyMeasurable B_q
      (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hq_abs_le u)
    exact (hq_top.mul (memLp_tdnnFirstProjBias hM x s₁ s₂)).const_mul 2
  have hT2_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      (2 * (q z.1 * b z.1)) * (z.2 - μ z.1)) P_XY :=
    (hqb_lp.comp_measurePreserving hM.measurePreserving_fst).integrable_mul hM.memLp_err
  have hT3_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ b z.1 ^ 2) P_XY :=
    ((memLp_tdnnFirstProjBias hM x s₁ s₂).comp_measurePreserving
      hM.measurePreserving_fst).integrable_sq
  have hcross : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
      (2 * (q z.1 * b z.1)) * (z.2 - μ z.1) ∂P_XY = 0 :=
    hM.integral_mul_err_eq_zero_of_integrable ((hq_meas.mul hb_meas).const_mul 2) hT2_int
  have hT1_eq : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, q z.1 ^ 2 * (z.2 - μ z.1) ^ 2 ∂P_XY =
      ∫ u, q u ^ 2 * σSq u ∂φ :=
    hM.integral_mul_err_sq_eq (hq_meas.pow_const 2) hq_bdd
  have hT3_eq : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, b z.1 ^ 2 ∂P_XY = ∫ u, b u ^ 2 ∂φ :=
    hM.measurePreserving_fst.hasLaw.integral_comp (hb_meas.pow_const 2).aestronglyMeasurable
  rw [hvar_eq]
  have hexp : (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      hoeffdingKernel P_XY (Measure.dirac ()) s₂ (tdnnKernel (k := k) s₁ s₂ x) 1
        (fun _ ↦ z) ^ 2) = fun z ↦
      q z.1 ^ 2 * (z.2 - μ z.1) ^ 2 +
        ((2 * (q z.1 * b z.1)) * (z.2 - μ z.1) + b z.1 ^ 2) := funext fun z ↦ by
    rw [hoeffdingKernel_one_tdnnKernel_eq hM x hs₁ hs₁₂ z]
    dsimp only [q, b, tdnnFirstProjProfile, tdnnFirstProjBias]; ring
  rw [hexp,
    integral_add (f := fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ q z.1 ^ 2 * (z.2 - μ z.1) ^ 2)
      (g := fun z ↦ (2 * (q z.1 * b z.1)) * (z.2 - μ z.1) + b z.1 ^ 2)
      hT1_int (hT2_int.add hT3_int),
    integral_add (f := fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      (2 * (q z.1 * b z.1)) * (z.2 - μ z.1)) (g := fun z ↦ b z.1 ^ 2) hT2_int hT3_int,
    hT1_eq, hcross, zero_add, hT3_eq]

/-- Two-sided $O(s_2(n)^{-1})$ rate bounds on the first-order Hoeffding projection variance of
`tdnnKernel` (`eq:tdnn_first_projection_target_rate`):
$\frac{c_1}{s_2(n)} \le \zeta_{\mathfrak{S}}^1(x) \le \frac{C_1}{s_2(n)}$ for all $n$. -/
theorem hoeffdingProjVar_one_tdnnKernel_bounds (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {s₁ s₂ : ℕ → ℕ}
    (hK : IsKernelOrderRatio s₁ s₂) (x : EuclideanSpace ℝ (Fin k)) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ n : ℕ,
      c₁ / (s₂ n : ℝ) ≤
          hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
            (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 ∧
        hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
            (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 ≤
          C₁ / (s₂ n : ℝ) := by
  have := hM.prob_φ
  obtain ⟨M_mu, hM_nn, hmu_bdd⟩ := hD.abs_mu_le_bound
  obtain ⟨W₁, W₂, hW₁, hW₂, hW⟩ := hK.tdnnWeight_bounds hM.hk
  obtain ⟨c_q, C_q, hc_q, hC_q, hq_bds⟩ := tdnn_selector_non_cancellation hM hK x
  have hσhi_pos : 0 < hD.σSqHi := by
    obtain ⟨u, hu⟩ := hD.ae_mem_support.exists
    exact hD.hσSq_lo.trans_le ((hD.σSq_bounds u hu).1.trans (hD.σSq_bounds u hu).2)
  let c : ℝ := hK.c
  have hc0 : 0 < c := hK.hc_pos
  let C_b : ℝ := 8 * W₁ ^ 2 * M_mu ^ 2 / c + 8 * W₂ ^ 2 * M_mu ^ 2
  refine ⟨hD.σSqLo * c_q, hD.σSqHi * C_q + C_b + 1,
    mul_pos hD.hσSq_lo hc_q, by positivity, fun n ↦ ?_⟩
  have hs₁ : 1 ≤ s₁ n := hK.pos_s₁ n
  have hs₁₂ : s₁ n ≤ s₂ n := (hK.lt_s₁₂ n).le
  have hs₂ : 1 ≤ s₂ n := hs₁.trans hs₁₂
  have hs₁_pos : (0 : ℝ) < (s₁ n : ℝ) := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < (s₂ n : ℝ) := Nat.cast_pos.mpr hs₂
  let q := tdnnFirstProjProfile φ (s₁ n) (s₂ n) x
  let b := tdnnFirstProjBias φ μ (s₁ n) (s₂ n) x
  have hq_meas := measurable_tdnnFirstProjProfile φ (s₁ n) (s₂ n) x
  let B_q : ℝ := |tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ))| +
    |tdnnWeight2 (k := k) (s₁ n) (s₂ n)|
  have hq_abs_le : ∀ u, |q u| ≤ B_q := fun u ↦ by
    have h₁ := dnnSelectorProfile_nonneg_le_one φ (s₁ n) x u
    have h₂ := dnnSelectorProfile_nonneg_le_one φ (s₂ n) x u
    dsimp only [q, B_q, tdnnFirstProjProfile]
    calc |tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ)) *
              dnnSelectorProfile φ (s₁ n) x u +
            tdnnWeight2 (k := k) (s₁ n) (s₂ n) * dnnSelectorProfile φ (s₂ n) x u|
        ≤ |tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ)) *
              dnnSelectorProfile φ (s₁ n) x u| +
            |tdnnWeight2 (k := k) (s₁ n) (s₂ n) * dnnSelectorProfile φ (s₂ n) x u| :=
          abs_add_le _ _
      _ = |tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ))| *
              dnnSelectorProfile φ (s₁ n) x u +
            |tdnnWeight2 (k := k) (s₁ n) (s₂ n)| * dnnSelectorProfile φ (s₂ n) x u := by
          rw [abs_mul (tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ))),
            abs_mul (tdnnWeight2 (k := k) (s₁ n) (s₂ n)), abs_of_nonneg h₁.1, abs_of_nonneg h₂.1]
      _ ≤ |tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ))| * 1 +
            |tdnnWeight2 (k := k) (s₁ n) (s₂ n)| * 1 := by
          gcongr
          · exact h₁.2
          · exact h₂.2
      _ = B_q := by ring
  have hq2_int : Integrable (fun u ↦ q u ^ 2) φ := by
    refine (integrable_const (B_q ^ 2)).mono ((hq_meas.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (q u)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq_abs_le u) 2
  have hqσ_int : Integrable (fun u ↦ q u ^ 2 * σSq u) φ := by
    refine hM.integrable_σSq.bdd_mul (c := B_q ^ 2) ((hq_meas.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (q u)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq_abs_le u) 2
  have hqσ_lo : hD.σSqLo * (∫ u, q u ^ 2 ∂φ) ≤ ∫ u, q u ^ 2 * σSq u ∂φ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hq2_int.const_mul _) hqσ_int ?_
    filter_upwards [hD.ae_mem_support] with u hu
    rw [mul_comm hD.σSqLo]
    exact mul_le_mul_of_nonneg_left (hD.σSq_bounds u hu).1 (sq_nonneg _)
  have hqσ_hi : ∫ u, q u ^ 2 * σSq u ∂φ ≤ hD.σSqHi * (∫ u, q u ^ 2 ∂φ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hqσ_int (hq2_int.const_mul _) ?_
    filter_upwards [hD.ae_mem_support] with u hu
    rw [mul_comm hD.σSqHi]
    exact mul_le_mul_of_nonneg_left (hD.σSq_bounds u hu).2 (sq_nonneg _)
  have hb_nn : 0 ≤ ∫ u, b u ^ 2 ∂φ := integral_nonneg fun _ ↦ sq_nonneg _
  let a : ℝ := tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ))
  let w₂ : ℝ := tdnnWeight2 (k := k) (s₁ n) (s₂ n)
  have hb1_int : Integrable (fun u ↦ dnnFirstProjBias φ μ (s₁ n) x u ^ 2) φ :=
    (memLp_dnnFirstProjBias hM x (s₁ n)).integrable_sq
  have hb2_int : Integrable (fun u ↦ dnnFirstProjBias φ μ (s₂ n) x u ^ 2) φ :=
    (memLp_dnnFirstProjBias hM x (s₂ n)).integrable_sq
  have hb_int : Integrable (fun u ↦ b u ^ 2) φ :=
    (memLp_tdnnFirstProjBias hM x (s₁ n) (s₂ n)).integrable_sq
  have hb_hi : ∫ u, b u ^ 2 ∂φ ≤ C_b / (s₂ n : ℝ) := by
    have hpt : ∀ u, b u ^ 2 ≤ 2 * a ^ 2 * dnnFirstProjBias φ μ (s₁ n) x u ^ 2 +
        2 * w₂ ^ 2 * dnnFirstProjBias φ μ (s₂ n) x u ^ 2 := fun u ↦ by
      dsimp only [b, a, w₂, tdnnFirstProjBias]
      calc (tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ)) *
              dnnFirstProjBias φ μ (s₁ n) x u +
            tdnnWeight2 (k := k) (s₁ n) (s₂ n) * dnnFirstProjBias φ μ (s₂ n) x u) ^ 2
          ≤ 2 * ((tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ)) *
                dnnFirstProjBias φ μ (s₁ n) x u) ^ 2 +
              (tdnnWeight2 (k := k) (s₁ n) (s₂ n) * dnnFirstProjBias φ μ (s₂ n) x u) ^ 2) :=
            add_sq_le
        _ = 2 * (tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ))) ^ 2 *
              dnnFirstProjBias φ μ (s₁ n) x u ^ 2 +
            2 * tdnnWeight2 (k := k) (s₁ n) (s₂ n) ^ 2 *
              dnnFirstProjBias φ μ (s₂ n) x u ^ 2 := by ring
    have ha_le : |a| ≤ W₁ := by
      have hs_ratio : (s₁ n : ℝ) / (s₂ n : ℝ) ≤ 1 :=
        (div_le_one hs₂_pos).mpr (by exact_mod_cast hs₁₂)
      have ha_abs : |a| = |tdnnWeight1 (k := k) (s₁ n) (s₂ n)| * ((s₁ n : ℝ) / (s₂ n : ℝ)) := by
        dsimp only [a]; rw [abs_mul, abs_of_nonneg (div_nonneg hs₁_pos.le hs₂_pos.le)]
      rw [ha_abs]
      exact (mul_le_mul_of_nonneg_right (hW n).1 (div_nonneg hs₁_pos.le hs₂_pos.le)).trans
        (mul_le_of_le_one_right hW₁ hs_ratio)
    have ha2_le : a ^ 2 ≤ W₁ ^ 2 := by
      rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha_le 2
    have hw2_le : w₂ ^ 2 ≤ W₂ ^ 2 := by
      rw [← sq_abs w₂]; exact pow_le_pow_left₀ (abs_nonneg _) (hW n).2 2
    have hinv1_le : ((2 * s₁ n - 1 : ℕ) : ℝ)⁻¹ ≤ (c * (s₂ n : ℝ))⁻¹ := by
      have h1 : c * (s₂ n : ℝ) ≤ ((2 * s₁ n - 1 : ℕ) : ℝ) := by
        have hlo_r := (hK.ratio_bounds n).1
        rw [le_div_iff₀ hs₂_pos] at hlo_r
        have h2s1 : ((2 * s₁ n - 1 : ℕ) : ℝ) = 2 * (s₁ n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hs1_r : (1 : ℝ) ≤ (s₁ n : ℝ) := by exact_mod_cast hs₁
        rw [h2s1]; dsimp only [c]; linarith
      exact inv_anti₀ (mul_pos hc0 hs₂_pos) h1
    have hinv2_le : ((2 * s₂ n - 1 : ℕ) : ℝ)⁻¹ ≤ (s₂ n : ℝ)⁻¹ := by
      have h2s2 : (s₂ n : ℝ) ≤ ((2 * s₂ n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : s₂ n ≤ 2 * s₂ n - 1)
      exact inv_anti₀ hs₂_pos h2s2
    have hb1_le := (integral_dnnFirstProjBias_sq_le hM hM_nn hmu_bdd x hs₁).trans_eq
      (div_eq_mul_inv _ _)
    have hb2_le := (integral_dnnFirstProjBias_sq_le hM hM_nn hmu_bdd x hs₂).trans_eq
      (div_eq_mul_inv _ _)
    calc ∫ u, b u ^ 2 ∂φ
        ≤ ∫ u, (2 * a ^ 2 * dnnFirstProjBias φ μ (s₁ n) x u ^ 2 +
            2 * w₂ ^ 2 * dnnFirstProjBias φ μ (s₂ n) x u ^ 2) ∂φ :=
          integral_mono hb_int ((hb1_int.const_mul _).add (hb2_int.const_mul _)) hpt
      _ = 2 * a ^ 2 * (∫ u, dnnFirstProjBias φ μ (s₁ n) x u ^ 2 ∂φ) +
          2 * w₂ ^ 2 * (∫ u, dnnFirstProjBias φ μ (s₂ n) x u ^ 2 ∂φ) := by
          rw [integral_add (hb1_int.const_mul _) (hb2_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * W₁ ^ 2 * (4 * M_mu ^ 2 * (c * (s₂ n : ℝ))⁻¹) +
          2 * W₂ ^ 2 * (4 * M_mu ^ 2 * (s₂ n : ℝ)⁻¹) := by
          gcongr
          · exact hb1_le.trans (mul_le_mul_of_nonneg_left hinv1_le (by positivity))
          · exact hb2_le.trans (mul_le_mul_of_nonneg_left hinv2_le (by positivity))
      _ = C_b / (s₂ n : ℝ) := by
          dsimp only [C_b]; field_simp [hc0.ne', hs₂_pos.ne']; ring
  rw [hoeffdingProjVar_one_tdnnKernel_eq hM x hs₁ hs₁₂]
  have hlo_final : hD.σSqLo * c_q / (s₂ n : ℝ) ≤ ∫ u, q u ^ 2 * σSq u ∂φ := by
    calc hD.σSqLo * c_q / (s₂ n : ℝ) = hD.σSqLo * (c_q / (s₂ n : ℝ)) := by ring
      _ ≤ hD.σSqLo * (∫ u, q u ^ 2 ∂φ) :=
          mul_le_mul_of_nonneg_left (hq_bds n).1 hD.hσSq_lo.le
      _ ≤ ∫ u, q u ^ 2 * σSq u ∂φ := hqσ_lo
  have hhi_final : (∫ u, q u ^ 2 * σSq u ∂φ) + ∫ u, b u ^ 2 ∂φ ≤
      (hD.σSqHi * C_q + C_b + 1) / (s₂ n : ℝ) := by
    have h1 : ∫ u, q u ^ 2 * σSq u ∂φ ≤ hD.σSqHi * C_q / (s₂ n : ℝ) := by
      calc ∫ u, q u ^ 2 * σSq u ∂φ ≤ hD.σSqHi * (∫ u, q u ^ 2 ∂φ) := hqσ_hi
        _ ≤ hD.σSqHi * (C_q / (s₂ n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hq_bds n).2 hσhi_pos.le
        _ = hD.σSqHi * C_q / (s₂ n : ℝ) := by ring
    calc (∫ u, q u ^ 2 * σSq u ∂φ) + ∫ u, b u ^ 2 ∂φ
        ≤ hD.σSqHi * C_q / (s₂ n : ℝ) + C_b / (s₂ n : ℝ) := add_le_add h1 hb_hi
      _ = (hD.σSqHi * C_q + C_b) / (s₂ n : ℝ) := (add_div _ _ _).symm
      _ ≤ (hD.σSqHi * C_q + C_b + 1) / (s₂ n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hs₂_pos.le
  exact ⟨by linarith, hhi_final⟩

end NonCancellationAndFirstProjBounds

/-! ### 2. TDNN Row-Wise $L^r$ Condition and Hájek Dominance (`lem:tdnn_row_Lr`,
  `thm:TDNN_Hajek_Dominance`) -/

section TdnnHajekDominanceAndLr

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

private lemma abs_add_rpow_le_tdnn {a b q : ℝ} (hq : 0 ≤ q) :
    |a + b| ^ q ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) := by
  let m := max |a| |b|
  have hm0 : 0 ≤ m := le_trans (abs_nonneg a) (le_max_left _ _)
  have hab : |a + b| ≤ 2 * m := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ m + m := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * m := (two_mul m).symm
  have hm_pow : m ^ q ≤ |a| ^ q + |b| ^ q := by
    dsimp only [m]
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) q)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) q)
  calc |a + b| ^ q ≤ (2 * m) ^ q := Real.rpow_le_rpow (abs_nonneg _) hab hq
    _ = (2 : ℝ) ^ q * m ^ q := Real.mul_rpow zero_le_two hm0
    _ ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) :=
        mul_le_mul_of_nonneg_left hm_pow (Real.rpow_nonneg zero_le_two q)

private lemma integral_abs_hoeffdingKernel_one_dnnKernel_rpow_le
    (hM : IsNprModel φ f μ σSq P_XY) (hR : IsResponseMomentCondition φ P_XY)
    {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s) :
    let r : ℝ := 1 + min hR.η 2 / 2
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
        |hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z)| ^ (2 * r)) P_XY ∧
      ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
        |hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z)| ^ (2 * r) ∂P_XY ≤
        ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
          (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2))) / (s : ℝ) := by
  have := hM.prob_φ; have := hM.prob_P_XY
  let r : ℝ := 1 + min hR.η 2 / 2
  have hr1 : 1 < r := by dsimp only [r]; linarith [lt_min hR.hη zero_lt_two]
  have h2r_le : 2 * r ≤ 2 + hR.η := by dsimp only [r]; linarith [min_le_left hR.η 2]
  have h2r_pos : 0 < 2 * r := by linarith
  have h2r_sub : 0 < 2 * r - 2 := by linarith
  let g : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ dnnSelectorProfile φ s x u ^ (2 * r)
  have hg_meas : Measurable g := (measurable_dnnSelectorProfile φ s x).pow_const (2 * r)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    Real.rpow_nonneg (dnnSelectorProfile_nonneg_le_one φ s x u).1 _
  have hg_bdd : ∃ B, ∀ u, g u ≤ B := ⟨1, fun u ↦ by
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
    exact Real.rpow_le_one hbd.1 hbd.2 h2r_pos.le⟩
  have herr_int := hR.integrable_mul_abs_err_rpow hM hM_nn hmu_bdd hg_meas hg_nn hg_bdd
    h2r_pos.le h2r_le
  have herr_le := hR.integral_mul_abs_err_rpow_le hM hM_nn hmu_bdd hg_meas hg_nn hg_bdd
    h2r_pos.le h2r_le
  let b := dnnFirstProjBias φ μ s x
  have hb_meas : Measurable b := measurable_dnnFirstProjBias φ hM.measurable_mu s x
  have hae_supp : ∀ᵐ z ∂P_XY, z.1 ∈ Measure.support φ :=
    hM.measurePreserving_fst.quasiMeasurePreserving.ae Measure.support_mem_ae
  have hb_rpow_int :
      Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ |b z.1| ^ (2 * r)) P_XY := by
    refine (integrable_const ((2 * M_mu) ^ (2 * r))).mono
      (((continuous_abs.measurable.comp (hb_meas.comp measurable_fst)).pow_const
        (2 * r)).aestronglyMeasurable) ?_
    filter_upwards [hae_supp] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hM_nn) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_dnnFirstProjBias_le hM hM_nn hmu_bdd x s hz)
      h2r_pos.le
  have hk_meas : Measurable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z)) :=
    (measurable_hoeffdingKernel P_XY (Measure.dirac ())
      ((measurable_dnnKernel x).comp measurable_fst) 1).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hpt_le : ∀ z : EuclideanSpace ℝ (Fin k) × ℝ,
      |hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z)| ^ (2 * r) ≤
        (2 : ℝ) ^ (2 * r) * (g z.1 * |z.2 - μ z.1| ^ (2 * r) + |b z.1| ^ (2 * r)) := fun z ↦ by
    rw [hoeffdingKernel_one_dnnKernel_eq hM x hs z]
    have htri := abs_add_rpow_le_tdnn (a := dnnSelectorProfile φ s x z.1 * (z.2 - μ z.1))
      (b := b z.1) h2r_pos.le
    have hq_nn := (dnnSelectorProfile_nonneg_le_one φ s x z.1).1
    rw [abs_mul, abs_of_nonneg hq_nn, Real.mul_rpow hq_nn (abs_nonneg _)] at htri
    exact htri
  have hdom_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      (2 : ℝ) ^ (2 * r) * (g z.1 * |z.2 - μ z.1| ^ (2 * r) + |b z.1| ^ (2 * r))) P_XY :=
    (herr_int.add hb_rpow_int).const_mul _
  have hk_r_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      |hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z)| ^ (2 * r)) P_XY := by
    refine hdom_int.mono
      (((continuous_abs.measurable.comp hk_meas).pow_const (2 * r)).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (add_nonneg (mul_nonneg (hg_nn z.1) (Real.rpow_nonneg (abs_nonneg _) _))
          (Real.rpow_nonneg (abs_nonneg _) _)))]
    exact hpt_le z
  have hq_int_le : ∫ u, g u ∂φ ≤ ((2 * s - 1 : ℕ) : ℝ)⁻¹ := by
    rw [show ∫ u, g u ∂φ = (2 * r * ((s - 1 : ℕ) : ℝ) + 1)⁻¹ from
      integral_dnnSelectorProfile_rpow hM x hs h2r_pos]
    have hcast : ((2 * s - 1 : ℕ) : ℝ) = 2 * ((s - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * s - 1 = 2 * (s - 1) + 1)
    have hpos : (0 : ℝ) < ((2 * s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hcast] at hpos ⊢
    exact inv_anti₀ hpos (by nlinarith [Nat.cast_nonneg (α := ℝ) (s - 1)])
  have herr_num_le : ∫ z, g z.1 * |z.2 - μ z.1| ^ (2 * r) ∂P_XY ≤
      (2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) / ((2 * s - 1 : ℕ) : ℝ) := by
    have hC_nn : 0 ≤ (2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (add_nonneg (add_nonneg zero_le_one hR.hCY) (Real.rpow_nonneg hM_nn _))
    exact herr_le.trans ((mul_le_mul_of_nonneg_left hq_int_le hC_nn).trans_eq
      (div_eq_mul_inv _ _).symm)
  have hb_rpow_le : ∫ z, |b z.1| ^ (2 * r) ∂P_XY ≤
      (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2) / ((2 * s - 1 : ℕ) : ℝ) := by
    have hpush : ∫ z, |b z.1| ^ (2 * r) ∂P_XY = ∫ u, |b u| ^ (2 * r) ∂φ :=
      hM.measurePreserving_fst.hasLaw.integral_comp
        ((continuous_abs.measurable.comp hb_meas).pow_const (2 * r)).aestronglyMeasurable
    have hb_phi_int : Integrable (fun u ↦ |b u| ^ (2 * r)) φ := by
      refine (integrable_const ((2 * M_mu) ^ (2 * r))).mono
        (((continuous_abs.measurable.comp hb_meas).pow_const (2 * r)).aestronglyMeasurable) ?_
      filter_upwards [Measure.support_mem_ae (μ := φ)] with u hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hM_nn) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_dnnFirstProjBias_le hM hM_nn hmu_bdd x s hu)
        h2r_pos.le
    have hb_dom : ∀ᵐ u ∂φ, |b u| ^ (2 * r) ≤ (2 * M_mu) ^ (2 * r - 2) * b u ^ 2 := by
      filter_upwards [Measure.support_mem_ae (μ := φ)] with u hu
      have hsplit : |b u| ^ (2 * r) = |b u| ^ (2 * r - 2) * b u ^ 2 := by
        rcases eq_or_lt_of_le (abs_nonneg (b u)) with h0 | hpos
        · rw [← h0, Real.zero_rpow h2r_pos.ne', Real.zero_rpow h2r_sub.ne', zero_mul]
        · rw [← sq_abs (b u), ← Real.rpow_two |b u|, ← Real.rpow_add hpos]
          congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (abs_dnnFirstProjBias_le hM hM_nn hmu_bdd x s hu)
          h2r_sub.le)
        (sq_nonneg _)
    have hb2_int : Integrable (fun u ↦ (2 * M_mu) ^ (2 * r - 2) * b u ^ 2) φ :=
      (memLp_dnnFirstProjBias hM x s).integrable_sq.const_mul _
    calc ∫ z, |b z.1| ^ (2 * r) ∂P_XY = ∫ u, |b u| ^ (2 * r) ∂φ := hpush
      _ ≤ ∫ u, (2 * M_mu) ^ (2 * r - 2) * b u ^ 2 ∂φ :=
          integral_mono_ae hb_phi_int hb2_int hb_dom
      _ = (2 * M_mu) ^ (2 * r - 2) * ∫ u, b u ^ 2 ∂φ := integral_const_mul _ _
      _ ≤ (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2 / ((2 * s - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_dnnFirstProjBias_sq_le hM hM_nn hmu_bdd x hs)
            (Real.rpow_nonneg (mul_nonneg zero_le_two hM_nn) _)
      _ = (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2) / ((2 * s - 1 : ℕ) : ℝ) := by ring
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hs_le_2s1 : (s : ℝ) ≤ ((2 * s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * s - 1)
  have hnum_nn : 0 ≤ (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
      (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (add_nonneg (add_nonneg zero_le_one hR.hCY) (Real.rpow_nonneg hM_nn _)))
        (mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hM_nn) _) (by positivity)))
  refine ⟨hk_r_int, ?_⟩
  calc ∫ z, |hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z)| ^ (2 * r) ∂P_XY
      ≤ ∫ z, (2 : ℝ) ^ (2 * r) * (g z.1 * |z.2 - μ z.1| ^ (2 * r) + |b z.1| ^ (2 * r)) ∂P_XY :=
        integral_mono hk_r_int hdom_int hpt_le
    _ = (2 : ℝ) ^ (2 * r) * ((∫ z, g z.1 * |z.2 - μ z.1| ^ (2 * r) ∂P_XY) +
          ∫ z, |b z.1| ^ (2 * r) ∂P_XY) := by
        rw [integral_const_mul, integral_add herr_int hb_rpow_int]
    _ ≤ (2 : ℝ) ^ (2 * r) * (((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
          (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / ((2 * s - 1 : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        exact (add_le_add herr_num_le hb_rpow_le).trans_eq (add_div _ _ _).symm
    _ = ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
          (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2))) / ((2 * s - 1 : ℕ) : ℝ) := by ring
    _ ≤ ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
          (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2))) / (s : ℝ) :=
        div_le_div_of_nonneg_left hnum_nn hs_pos hs_le_2s1

/-- Quantitative $L^{r_\eta}$ moment bound from `lem:tdnn_row_Lr`:
$\mathbb{E}[(h_{\mathfrak S}^{(1)}(x; Z_1)^2 / \zeta_{\mathfrak S}^1(x))^{r_\eta}]
\lesssim s_2^{r_\eta - 1}$ for $r_\eta = 1 + \frac{1}{2}\min\{\eta, 2\}$. -/
theorem tdnn_row_Lr_moment_bound (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) (hR : IsResponseMomentCondition φ P_XY)
    {s₁ s₂ : ℕ → ℕ} (hK : IsKernelOrderRatio s₁ s₂) (x : EuclideanSpace ℝ (Fin k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      let r : ℝ := 1 + min hR.η 2 / 2
      Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
        (hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
            (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z) ^ 2 /
          hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
            (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1) ^ r) P_XY ∧
      ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
        (hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
            (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z) ^ 2 /
          hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
            (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1) ^ r ∂P_XY ≤
        C * (s₂ n : ℝ) ^ (r - 1) := by
  have := hM.prob_φ; have := hM.prob_P_XY
  obtain ⟨M_mu, hM_nn, hmu_bdd⟩ := hD.abs_mu_le_bound
  obtain ⟨W₁, W₂, hW₁, hW₂, hW⟩ := hK.tdnnWeight_bounds hM.hk
  obtain ⟨c₁, _, hc₁_pos, _, hζ₁_bds⟩ := hoeffdingProjVar_one_tdnnKernel_bounds hM hD hK x
  let r : ℝ := 1 + min hR.η 2 / 2
  have hr1 : 1 < r := by dsimp only [r]; linarith [lt_min hR.hη zero_lt_two]
  have h2r_pos : 0 < 2 * r := by linarith
  let K_dnn : ℝ := (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
    (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2))
  let K_tdnn : ℝ := (2 : ℝ) ^ (2 * r) * (W₁ ^ (2 * r) + W₂ ^ (2 * r)) * K_dnn
  have hK_dnn_pos : 0 < K_dnn := by
    have h1 : 0 < 1 + hR.cY + M_mu ^ (2 * r) := by
      have := hR.hCY; positivity
    have h2 : 0 ≤ (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2) := by positivity
    exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) h1) h2)
  have hK_dnn_nn : 0 ≤ K_dnn := hK_dnn_pos.le
  have hW_sum_pos : 0 < W₁ ^ (2 * r) + W₂ ^ (2 * r) :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg hW₁ _) (Real.rpow_pos_of_pos (by linarith) _)
  have hK_tdnn_pos : 0 < K_tdnn :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hW_sum_pos) hK_dnn_pos
  have hK_tdnn_nn : 0 ≤ K_tdnn := hK_tdnn_pos.le
  refine ⟨K_tdnn / c₁ ^ r, div_pos hK_tdnn_pos (Real.rpow_pos_of_pos hc₁_pos r), fun n ↦ ?_⟩
  have hs₁ : 1 ≤ s₁ n := hK.pos_s₁ n
  have hs₁₂ : s₁ n ≤ s₂ n := (hK.lt_s₁₂ n).le
  have hs₂ : 1 ≤ s₂ n := hs₁.trans hs₁₂
  have hs₁_pos : (0 : ℝ) < (s₁ n : ℝ) := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < (s₂ n : ℝ) := Nat.cast_pos.mpr hs₂
  let ζ₁ : ℝ := hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
    (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1
  have hζn : 0 < ζ₁ := lt_of_lt_of_le (div_pos hc₁_pos hs₂_pos) (hζ₁_bds n).1
  let a : ℝ := tdnnWeight1 (k := k) (s₁ n) (s₂ n) * ((s₁ n : ℝ) / (s₂ n : ℝ))
  let w₂ : ℝ := tdnnWeight2 (k := k) (s₁ n) (s₂ n)
  have h1 := integral_abs_hoeffdingKernel_one_dnnKernel_rpow_le hM hR hM_nn hmu_bdd x hs₁
  have h2 := integral_abs_hoeffdingKernel_one_dnnKernel_rpow_le hM hR hM_nn hmu_bdd x hs₂
  have hdom_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
        (|a| ^ (2 * r) * |hoeffdingKernel P_XY (Measure.dirac ()) (s₁ n) (dnnKernel x) 1
            (fun _ ↦ z)| ^ (2 * r) +
          |w₂| ^ (2 * r) * |hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n) (dnnKernel x) 1
            (fun _ ↦ z)| ^ (2 * r))) P_XY :=
    ((h1.1.const_mul _).add (h2.1.const_mul _)).const_mul _
  have hk_meas : Measurable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z)) :=
    (measurable_hoeffdingKernel P_XY (Measure.dirac ())
      ((measurable_tdnnKernel (s₁ n) (s₂ n) x).comp measurable_fst) 1).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hr_rew : ∀ z : EuclideanSpace ℝ (Fin k) × ℝ,
      (hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
          (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z) ^ 2 / ζ₁) ^ r =
        |hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
          (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z)| ^ (2 * r) / ζ₁ ^ r :=
    fun z ↦ by
      rw [Real.div_rpow (sq_nonneg _) hζn.le, ← sq_abs, ← Real.rpow_two,
        ← Real.rpow_mul (abs_nonneg _), mul_comm 2 r]
  have hpt_le : ∀ z : EuclideanSpace ℝ (Fin k) × ℝ,
      (hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
          (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z) ^ 2 / ζ₁) ^ r ≤
        ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
          (|a| ^ (2 * r) * |hoeffdingKernel P_XY (Measure.dirac ()) (s₁ n) (dnnKernel x) 1
              (fun _ ↦ z)| ^ (2 * r) +
            |w₂| ^ (2 * r) * |hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n) (dnnKernel x) 1
              (fun _ ↦ z)| ^ (2 * r)) := fun z ↦ by
    rw [hr_rew z, hoeffdingKernel_one_tdnnKernel_eq_linear hM x hs₁ hs₁₂ z, div_eq_mul_inv]
    have htri := abs_add_rpow_le_tdnn
      (a := a * hoeffdingKernel P_XY (Measure.dirac ()) (s₁ n) (dnnKernel x) 1 (fun _ ↦ z))
      (b := w₂ * hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n) (dnnKernel x) 1 (fun _ ↦ z))
      h2r_pos.le
    rw [abs_mul a, abs_mul w₂, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at htri
    calc |a * hoeffdingKernel P_XY (Measure.dirac ()) (s₁ n) (dnnKernel x) 1 (fun _ ↦ z) +
            w₂ * hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n) (dnnKernel x) 1 (fun _ ↦ z)| ^
            (2 * r) * (ζ₁ ^ r)⁻¹
        ≤ ((2 : ℝ) ^ (2 * r) * (|a| ^ (2 * r) *
            |hoeffdingKernel P_XY (Measure.dirac ()) (s₁ n) (dnnKernel x) 1 (fun _ ↦ z)| ^
              (2 * r) +
            |w₂| ^ (2 * r) *
            |hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n) (dnnKernel x) 1 (fun _ ↦ z)| ^
              (2 * r))) * (ζ₁ ^ r)⁻¹ :=
          mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr (Real.rpow_nonneg hζn.le _))
      _ = ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) * _ := by ring
  have hk_r_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      (hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z) ^ 2 / ζ₁) ^ r) P_XY := by
    refine hdom_int.mono
      ((((hk_meas.pow_const 2).div_const ζ₁).pow_const r).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (sq_nonneg _) hζn.le) _),
      Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg hζn.le _)) (add_nonneg
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))))]
    exact hpt_le z
  have hρ_le1 : (s₁ n : ℝ) / (s₂ n : ℝ) ≤ 1 := (div_le_one hs₂_pos).mpr (by exact_mod_cast hs₁₂)
  have hρ_pow_le : ((s₁ n : ℝ) / (s₂ n : ℝ)) ^ (2 * r) ≤ (s₁ n : ℝ) / (s₂ n : ℝ) :=
    Real.rpow_le_self_of_le_one (div_nonneg hs₁_pos.le hs₂_pos.le) hρ_le1 (by linarith)
  have ha_pow_le : |a| ^ (2 * r) ≤ W₁ ^ (2 * r) * ((s₁ n : ℝ) / (s₂ n : ℝ)) := by
    have ha_abs : |a| = |tdnnWeight1 (k := k) (s₁ n) (s₂ n)| * ((s₁ n : ℝ) / (s₂ n : ℝ)) := by
      dsimp only [a]; rw [abs_mul, abs_of_nonneg (div_nonneg hs₁_pos.le hs₂_pos.le)]
    rw [ha_abs, Real.mul_rpow (abs_nonneg _) (div_nonneg hs₁_pos.le hs₂_pos.le)]
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hW n).1 h2r_pos.le) hρ_pow_le
      (Real.rpow_nonneg (div_nonneg hs₁_pos.le hs₂_pos.le) _)
      (Real.rpow_nonneg hW₁ _)
  have hw2_pow_le : |w₂| ^ (2 * r) ≤ W₂ ^ (2 * r) :=
    Real.rpow_le_rpow (abs_nonneg _) (hW n).2 h2r_pos.le
  have hterm1_le : |a| ^ (2 * r) * (K_dnn / (s₁ n : ℝ)) ≤
    W₁ ^ (2 * r) * (K_dnn / (s₂ n : ℝ)) := by
    calc |a| ^ (2 * r) * (K_dnn / (s₁ n : ℝ))
        ≤ (W₁ ^ (2 * r) * ((s₁ n : ℝ) / (s₂ n : ℝ))) * (K_dnn / (s₁ n : ℝ)) :=
          mul_le_mul_of_nonneg_right ha_pow_le (div_nonneg hK_dnn_nn hs₁_pos.le)
      _ = W₁ ^ (2 * r) * (K_dnn / (s₂ n : ℝ)) := by field_simp [hs₁_pos.ne', hs₂_pos.ne']
  have hζ_rpow_lo : c₁ ^ r / (s₂ n : ℝ) ^ r ≤ ζ₁ ^ r := by
    rw [← Real.div_rpow hc₁_pos.le hs₂_pos.le]
    exact Real.rpow_le_rpow (div_nonneg hc₁_pos.le hs₂_pos.le) (hζ₁_bds n).1 (by linarith)
  have hint_le : ∫ z, (hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z) ^ 2 / ζ₁) ^ r ∂P_XY ≤
      (K_tdnn / (s₂ n : ℝ)) / (c₁ ^ r / (s₂ n : ℝ) ^ r) := by
    calc ∫ z, (hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
          (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z) ^ 2 / ζ₁) ^ r ∂P_XY
        ≤ ∫ z, ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
            (|a| ^ (2 * r) * |hoeffdingKernel P_XY (Measure.dirac ()) (s₁ n) (dnnKernel x) 1
                (fun _ ↦ z)| ^ (2 * r) +
              |w₂| ^ (2 * r) * |hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n) (dnnKernel x) 1
                (fun _ ↦ z)| ^ (2 * r)) ∂P_XY :=
          integral_mono hk_r_int hdom_int hpt_le
      _ = ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
            (|a| ^ (2 * r) * (∫ z, |hoeffdingKernel P_XY (Measure.dirac ()) (s₁ n) (dnnKernel x) 1
                (fun _ ↦ z)| ^ (2 * r) ∂P_XY) +
              |w₂| ^ (2 * r) * (∫ z,
                |hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n) (dnnKernel x) 1
                (fun _ ↦ z)| ^ (2 * r) ∂P_XY)) := by
          rw [integral_const_mul, integral_add (h1.1.const_mul _) (h2.1.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
            (W₁ ^ (2 * r) * (K_dnn / (s₂ n : ℝ)) + W₂ ^ (2 * r) * (K_dnn / (s₂ n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_nonneg zero_le_two _)
            (Real.rpow_nonneg hζn.le _))
          exact add_le_add
            ((mul_le_mul_of_nonneg_left h1.2 (Real.rpow_nonneg (abs_nonneg _) _)).trans
              hterm1_le)
            (mul_le_mul hw2_pow_le h2.2
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (by linarith : 0 ≤ W₂) _))
      _ = (K_tdnn / (s₂ n : ℝ)) / ζ₁ ^ r := by dsimp only [K_tdnn]; ring
      _ ≤ (K_tdnn / (s₂ n : ℝ)) / (c₁ ^ r / (s₂ n : ℝ) ^ r) :=
          div_le_div_of_nonneg_left (div_nonneg hK_tdnn_nn hs₂_pos.le)
            (div_pos (Real.rpow_pos_of_pos hc₁_pos r) (Real.rpow_pos_of_pos hs₂_pos r))
            hζ_rpow_lo
  have hpow_eq : (K_tdnn / (s₂ n : ℝ)) / (c₁ ^ r / (s₂ n : ℝ) ^ r) =
      (K_tdnn / c₁ ^ r) * (s₂ n : ℝ) ^ (r - 1) := by
    have hsr : (s₂ n : ℝ) ^ r / (s₂ n : ℝ) = (s₂ n : ℝ) ^ (r - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs₂_pos, sub_eq_add_neg]
    rw [← hsr]
    field_simp [hs₂_pos.ne', (Real.rpow_pos_of_pos hc₁_pos r).ne']
  exact ⟨hk_r_int, hint_le.trans_eq hpow_eq⟩

/-- Verification of the row-wise $L^r$ square-LLN condition (`lem:tdnn_row_Lr`) for the
two-scale TDNN kernel. -/
theorem tdnn_row_Lr (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) (hR : IsResponseMomentCondition φ P_XY)
    {s₁ s₂ : ℕ → ℕ} (hK : IsKernelOrderRatio s₁ s₂) (x : EuclideanSpace ℝ (Fin k))
    (hs₂_o : Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    IsRowLrCondition s₂ (fun _ ↦ P_XY) (fun _ ↦ Measure.dirac ())
      (fun n ↦ tdnnKernel (k := k) (s₁ n) (s₂ n) x) := by
  have := hM.prob_φ; have := hM.prob_P_XY
  obtain ⟨c₁, _, hc₁_pos, _, hζ₁_bds⟩ := hoeffdingProjVar_one_tdnnKernel_bounds hM hD hK x
  obtain ⟨C, _, hstep⟩ := tdnn_row_Lr_moment_bound hM hD hR hK x
  have hζ₁_pos : ∀ᶠ n in atTop,
      0 < hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 := by
    refine Eventually.of_forall fun n ↦ ?_
    have hs₂_pos : (0 : ℝ) < (s₂ n : ℝ) :=
      Nat.cast_pos.mpr (by have := hK.pos_s₁ n; have := hK.lt_s₁₂ n; omega)
    exact lt_of_lt_of_le (div_pos hc₁_pos hs₂_pos) (hζ₁_bds n).1
  let r : ℝ := 1 + min hR.η 2 / 2
  have hr1 : 1 < r := by dsimp only [r]; linarith [lt_min hR.hη zero_lt_two]
  have hr2 : r ≤ 2 := by dsimp only [r]; linarith [min_le_right hR.η 2]
  have htop_tend : Tendsto (fun n : ℕ ↦ C * ((s₂ n : ℝ) / (n : ℝ)) ^ (r - 1))
      atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ ((s₂ n : ℝ) / (n : ℝ)) ^ (r - 1)) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow (sub_pos.mpr hr1).ne'] using
        hs₂_o.rpow_const (Or.inr (sub_pos.mpr hr1).le)
    simpa only [mul_zero] using hrpow.const_mul C
  rw [isRowLrCondition_iff]
  refine ⟨hζ₁_pos, r, hr1, hr2, Eventually.of_forall fun n ↦ (hstep n).1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_tend ?_ ?_
  · filter_upwards [hζ₁_pos] with n hζn
    exact div_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (div_nonneg (sq_nonneg _) hζn.le) _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_rpow_pos : (0 : ℝ) < (n : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos hn_pos _
    calc (∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
          (hoeffdingKernel P_XY (Measure.dirac ()) (s₂ n)
              (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 (fun _ ↦ z) ^ 2 /
            hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
              (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1) ^ r ∂P_XY) /
          (n : ℝ) ^ (r - 1)
        ≤ (C * (s₂ n : ℝ) ^ (r - 1)) / (n : ℝ) ^ (r - 1) :=
          div_le_div_of_nonneg_right (hstep n).2 hn_rpow_pos.le
      _ = C * ((s₂ n : ℝ) / (n : ℝ)) ^ (r - 1) := by
          rw [Real.div_rpow (Nat.cast_nonneg _) hn_pos.le]; ring

/-- Verification of `IsAsymptoticHajekDominance` for the two-scale TDNN kernel
(`thm:TDNN_Hajek_Dominance`). -/
theorem tdnn_hajek_dominance (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {s₁ s₂ : ℕ → ℕ}
    (hK : IsKernelOrderRatio s₁ s₂) (x : EuclideanSpace ℝ (Fin k))
    (hs₂_o : Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    IsAsymptoticHajekDominance s₂ (fun _ ↦ P_XY) (fun _ ↦ Measure.dirac ())
      (fun n ↦ tdnnKernel (k := k) (s₁ n) (s₂ n) x) := by
  obtain ⟨c₁, _, hc₁_pos, _, hζ₁_bds⟩ := hoeffdingProjVar_one_tdnnKernel_bounds hM hD hK x
  obtain ⟨C_full, hC_full_pos, hfull_bds⟩ := zetaFullVar_tdnnKernel_le hM hD hK x
  have hs₂_1 : ∀ᶠ n in atTop, 1 ≤ s₂ n :=
    Eventually.of_forall fun n ↦ (hK.pos_s₁ n).trans (hK.lt_s₁₂ n).le
  have hζ₁_pos : ∀ᶠ n in atTop,
      0 < hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 := by
    filter_upwards [hs₂_1] with n hsn
    exact lt_of_lt_of_le (div_pos hc₁_pos (Nat.cast_pos.mpr hsn)) (hζ₁_bds n).1
  rw [isAsymptoticHajekDominance_iff]
  refine ⟨hs₂_1, hs₂_o, hζ₁_pos, ?_⟩
  let B : ℝ := C_full / c₁ + 1
  have hB_tend : Tendsto (fun n : ℕ ↦ ((s₂ n : ℝ) / (n : ℝ)) * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using hs₂_o.mul_const B
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tend
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hs₂_1, hζ₁_pos] with n hsn hζn
  have hs_pos : (0 : ℝ) < (s₂ n : ℝ) := Nat.cast_pos.mpr hsn
  have hsζ_lo : c₁ ≤
      (s₂ n : ℝ) * hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 := by
    have hmul := mul_le_mul_of_nonneg_left (hζ₁_bds n).1 hs_pos.le
    calc c₁ = (s₂ n : ℝ) * (c₁ / (s₂ n : ℝ)) := by field_simp [hs_pos.ne']
      _ ≤ _ := hmul
  have hfull_nn : 0 ≤ zetaFullVar P_XY (Measure.dirac ()) (s₂ n)
      (tdnnKernel (k := k) (s₁ n) (s₂ n) x) := by
    rw [zetaFullVar_def]; exact variance_nonneg _ _
  have hratio_nn : 0 ≤ zetaFullVar P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) /
      ((s₂ n : ℝ) * hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1) :=
    div_nonneg hfull_nn (mul_pos hs_pos hζn).le
  have hratio_le : zetaFullVar P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) /
      ((s₂ n : ℝ) * hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1) ≤ C_full / c₁ :=
    div_le_div₀ (hfull_nn.trans (hfull_bds n)) (hfull_bds n) hc₁_pos hsζ_lo
  have hbr_abs : |zetaFullVar P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) /
      ((s₂ n : ℝ) * hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
        (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1) - 1| ≤ B := by
    rw [abs_le]
    dsimp only [B]
    refine ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left hbr_abs (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end TdnnHajekDominanceAndLr

end Papers.arxiv_2509_12356
