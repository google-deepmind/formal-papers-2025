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
public import Papers.arxiv_2509_12356.GenUStatAssumptions

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2509_12356.HoeffdingDecomp
import Papers.arxiv_2509_12356.HoeffdingVariance
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Two-Scale TDNN Second Moments and First-Order Projection Identities

Formalization of the two-scale distributional nearest-neighbor (TDNN) second-moment bounds and
first-order Hoeffding projection identities (`Parts/Supp_TDNN_HajekDominance.tex`) under standard
Lean axioms.

## Main declarations

- `memLp_embeddedDnnKernel`, `memLp_tdnnKernel`, `integral_embeddedDnnKernel_sq_le`,
  `zetaFullVar_tdnnKernel_le`: $L^2$ integrability, Jensen second-moment bound for
  `embeddedDnnKernel` (`eq:embedded_second_moment_bound`), and $O(1)$ full-kernel variance bound
  for `tdnnKernel` (`eq:tdnn_full_kernel_strategy`).
- `hoeffdingKernel_one_embeddedDnnKernel_eq`, `hoeffdingKernel_one_tdnnKernel_eq_linear`,
  `hoeffdingKernel_one_tdnnKernel_eq`: first-order Hoeffding projection identities
  (`eq:embedded_first_projection_identity`, `eq:tdnn_first_projection_linear_combination`,
  `eq:tdnn_first_projection_qb`).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_TDNN_HajekDominance.tex`) under standard Lean axioms:

- Eq. (8.13): `integral_embeddedDnnKernel_sq_le`.
- Eq. (8.14): `zetaFullVar_tdnnKernel_le`.
- Eq. (8.17): `hoeffdingKernel_one_embeddedDnnKernel_eq`.
- Eq. (8.18), Eq. (8.22):
  `hoeffdingKernel_one_tdnnKernel_eq_linear`, `hoeffdingKernel_one_tdnnKernel_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Second-Moment Bounds for Embedded DNN and TDNN Kernels -/

section SecondMomentBounds

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

private lemma measurePreserving_pi_comp_orderEmb {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s₁ s₂ : ℕ} (ℓ : Fin s₁ ↪o Fin s₂) :
    MeasurePreserving (fun D : Fin s₂ → α ↦ D ∘ ℓ)
      (Measure.pi fun _ : Fin s₂ ↦ μ) (Measure.pi fun _ : Fin s₁ ↦ μ) :=
  TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) ℓ.toEmbedding

private lemma memLp_dnnKernel_comp_orderEmb (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (ℓ : Fin s₁ ↪o Fin s₂) :
    MemLp (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦ dnnKernel x (D ∘ ℓ) ()) 2
      (Measure.pi fun _ ↦ P_XY) := by
  have := hM.prob_P_XY
  exact (memLp_dnnKernel_pi hM x s₁).comp_measurePreserving
    (measurePreserving_pi_comp_orderEmb P_XY ℓ)

private lemma integral_dnnKernel_sq_comp_orderEmb (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (ℓ : Fin s₁ ↪o Fin s₂) :
    ∫ D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ, dnnKernel x (D ∘ ℓ) () ^ 2
      ∂(Measure.pi fun _ ↦ P_XY) = dnnKernelVar P_XY s₁ x := by
  have := hM.prob_P_XY
  have hmp := measurePreserving_pi_comp_orderEmb P_XY ℓ
  have h2 := (memLp_dnnKernel_pi hM x s₁).integrable_sq
  rw [← Function.comp_def (fun D' : Fin s₁ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnKernel x D' () ^ 2), hmp.hasLaw.integral_comp h2.aestronglyMeasurable, dnnKernelVar_def]

/-- Square-integrability of `embeddedDnnKernel s₁ s₂ x` against `P_XY^{⊗ s₂}`. -/
theorem memLp_embeddedDnnKernel (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) (s₁ s₂ : ℕ) :
    MemLp (embeddedDnnKernel s₁ s₂ x) 2 (Measure.pi fun _ ↦ P_XY) := by
  have := hM.prob_P_XY
  have hfun : embeddedDnnKernel s₁ s₂ x = fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      (s₂.choose s₁ : ℝ)⁻¹ * ∑ ℓ : Fin s₁ ↪o Fin s₂, dnnKernel x (D ∘ ℓ) () := by
    ext D; rw [embeddedDnnKernel_def, completeGenUStat_def]
  rw [hfun]
  exact (memLp_finset_sum_fun Finset.univ fun ℓ _ ↦
    memLp_dnnKernel_comp_orderEmb hM x ℓ).const_mul _

/-- Square-integrability of `Function.uncurry (tdnnKernel s₁ s₂ x)` against
`P_XY^{⊗ s₂} × δ_()`. -/
theorem memLp_tdnnKernel (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) (s₁ s₂ : ℕ) :
    MemLp (Function.uncurry (tdnnKernel (k := k) s₁ s₂ x)) 2
      ((Measure.pi fun _ : Fin s₂ ↦ P_XY).prod (Measure.dirac ())) := by
  have := hM.prob_P_XY
  have hpi : MemLp (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      tdnnKernel (k := k) s₁ s₂ x D ()) 2 (Measure.pi fun _ ↦ P_XY) := by
    simp_rw [tdnnKernel_def]
    exact ((memLp_embeddedDnnKernel hM x s₁ s₂).const_mul _).add
      ((memLp_dnnKernel_pi hM x s₂).const_mul _)
  exact hpi.comp_measurePreserving measurePreserving_fst

private lemma embeddedDnnKernel_sq_le {s₁ s₂ : ℕ} (hs₁₂ : s₁ ≤ s₂)
    (x : EuclideanSpace ℝ (Fin k)) (D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) :
    embeddedDnnKernel s₁ s₂ x D ^ 2 ≤
      (s₂.choose s₁ : ℝ)⁻¹ * ∑ ℓ : Fin s₁ ↪o Fin s₂, dnnKernel x (D ∘ ℓ) () ^ 2 := by
  rw [embeddedDnnKernel_def, completeGenUStat_def, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin s₁ ↪o Fin s₂)) (fun _ ↦ (1 : ℝ))
    (fun ℓ ↦ dnnKernel x (D ∘ ℓ) ())
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hpos : (0 : ℝ) < (s₂.choose s₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs₁₂)
  calc (s₂.choose s₁ : ℝ)⁻¹ ^ 2 * (∑ ℓ : Fin s₁ ↪o Fin s₂, dnnKernel x (D ∘ ℓ) ()) ^ 2
      ≤ (s₂.choose s₁ : ℝ)⁻¹ ^ 2 *
          ((s₂.choose s₁ : ℝ) * ∑ ℓ : Fin s₁ ↪o Fin s₂, dnnKernel x (D ∘ ℓ) () ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (s₂.choose s₁ : ℝ)⁻¹ * ∑ ℓ : Fin s₁ ↪o Fin s₂, dnnKernel x (D ∘ ℓ) () ^ 2 := by
        field_simp [hpos.ne']

/-- Jensen second-moment bound for the embedded $s_1$-scale DNN kernel inside an $s_2$-sample
(`eq:embedded_second_moment_bound`):
$\mathbb{E}[\bar{h}_{s_1 \mid s_2}(x; D_{[s_2]})^2] \le \Omega_{s_1}(x)$ for $s_1 \le s_2$. -/
theorem integral_embeddedDnnKernel_sq_le (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₁₂ : s₁ ≤ s₂) :
    ∫ D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ,
      embeddedDnnKernel s₁ s₂ x D ^ 2 ∂(Measure.pi fun _ ↦ P_XY) ≤
      dnnKernelVar P_XY s₁ x := by
  have := hM.prob_P_XY
  let π : Measure (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  have hL_int : Integrable (fun D ↦ embeddedDnnKernel s₁ s₂ x D ^ 2) π :=
    (memLp_embeddedDnnKernel hM x s₁ s₂).integrable_sq
  have hterm_int : ∀ ℓ : Fin s₁ ↪o Fin s₂,
      Integrable (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
        dnnKernel x (D ∘ ℓ) () ^ 2) π := fun ℓ ↦
    (memLp_dnnKernel_comp_orderEmb hM x ℓ).integrable_sq
  have hR_int : Integrable (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      (s₂.choose s₁ : ℝ)⁻¹ * ∑ ℓ : Fin s₁ ↪o Fin s₂, dnnKernel x (D ∘ ℓ) () ^ 2) π :=
    (integrable_finset_sum_fun Finset.univ fun ℓ _ ↦ hterm_int ℓ).const_mul _
  have hpos : (0 : ℝ) < (s₂.choose s₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs₁₂)
  have hterm_eq : ∀ ℓ : Fin s₁ ↪o Fin s₂,
      ∫ D, dnnKernel x (D ∘ ℓ) () ^ 2 ∂π = dnnKernelVar P_XY s₁ x := fun ℓ ↦
    integral_dnnKernel_sq_comp_orderEmb hM x ℓ
  calc ∫ D, embeddedDnnKernel s₁ s₂ x D ^ 2 ∂π
      ≤ ∫ D, (s₂.choose s₁ : ℝ)⁻¹ *
          ∑ ℓ : Fin s₁ ↪o Fin s₂, dnnKernel x (D ∘ ℓ) () ^ 2 ∂π :=
        integral_mono hL_int hR_int (embeddedDnnKernel_sq_le hs₁₂ x)
    _ = (s₂.choose s₁ : ℝ)⁻¹ *
          ∑ ℓ : Fin s₁ ↪o Fin s₂, ∫ D, dnnKernel x (D ∘ ℓ) () ^ 2 ∂π := by
        rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun ℓ _ ↦ hterm_int ℓ]
    _ = (s₂.choose s₁ : ℝ)⁻¹ * ((s₂.choose s₁ : ℝ) * dnnKernelVar P_XY s₁ x) := by
        simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin,
          nsmul_eq_mul]
    _ = dnnKernelVar P_XY s₁ x := by field_simp [hpos.ne']

/-- Uniform $O(1)$ upper bound on the second moment of `embeddedDnnKernel` for $1 \le s_1 \le s_2$.
-/
theorem integral_embeddedDnnKernel_sq_le_bound (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    ∫ D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ,
      embeddedDnnKernel s₁ s₂ x D ^ 2 ∂(Measure.pi fun _ ↦ P_XY) ≤
      M_mu ^ 2 + hD.σSqHi :=
  (integral_embeddedDnnKernel_sq_le hM x hs₁₂).trans
    (integral_dnnKernel_sq_le hM hD hM_nn hmu_bdd x hs₁)

/-- Explicit finite-sample upper bound on `zetaFullVar` for `tdnnKernel` in terms of weight bounds
and design constants. -/
theorem zetaFullVar_tdnnKernel_le_of_weights (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    {C₁ C₂ : ℝ} (hw₁ : |tdnnWeight1 (k := k) s₁ s₂| ≤ C₁)
    (hw₂ : |tdnnWeight2 (k := k) s₁ s₂| ≤ C₂) :
    zetaFullVar P_XY (Measure.dirac ()) s₂ (tdnnKernel (k := k) s₁ s₂ x) ≤
      2 * (C₁ ^ 2 + C₂ ^ 2) * (M_mu ^ 2 + hD.σSqHi) := by
  have := hM.prob_P_XY
  have hs₂ : 1 ≤ s₂ := hs₁.trans hs₁₂
  let π : Measure (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  have h2 := memLp_tdnnKernel hM x s₁ s₂
  have htdnn_sq_int : Integrable (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      tdnnKernel (k := k) s₁ s₂ x D () ^ 2) π := by
    have hpi : MemLp (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
        tdnnKernel (k := k) s₁ s₂ x D ()) 2 π := by
      simp_rw [tdnnKernel_def]
      exact ((memLp_embeddedDnnKernel hM x s₁ s₂).const_mul _).add
        ((memLp_dnnKernel_pi hM x s₂).const_mul _)
    exact hpi.integrable_sq
  have hvar_le : zetaFullVar P_XY (Measure.dirac ()) s₂ (tdnnKernel (k := k) s₁ s₂ x) ≤
      ∫ D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ,
        tdnnKernel (k := k) s₁ s₂ x D () ^ 2 ∂π := by
    rw [zetaFullVar_def]
    have hv := (variance_eq_sub h2).trans_le (sub_le_self _ (sq_nonneg _))
    have hint : ∫ p : (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) × Unit,
          Function.uncurry (tdnnKernel (k := k) s₁ s₂ x) p ^ 2 ∂(π.prod (Measure.dirac ())) =
        ∫ D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ,
          tdnnKernel (k := k) s₁ s₂ x D () ^ 2 ∂π := by
      have hfun : (fun p : (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
          Function.uncurry (tdnnKernel (k := k) s₁ s₂ x) p ^ 2) =
          (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
            tdnnKernel (k := k) s₁ s₂ x D () ^ 2) ∘ Prod.fst := funext fun _ ↦ rfl
      rw [hfun]
      exact (measurePreserving_fst (μ := π) (ν := Measure.dirac ())).hasLaw.integral_comp
        htdnn_sq_int.aestronglyMeasurable
    exact hv.trans_eq hint
  have hemb_int : Integrable (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      2 * C₁ ^ 2 * embeddedDnnKernel s₁ s₂ x D ^ 2) π :=
    (memLp_embeddedDnnKernel hM x s₁ s₂).integrable_sq.const_mul _
  have hdnn_int : Integrable (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      2 * C₂ ^ 2 * dnnKernel x D () ^ 2) π :=
    (memLp_dnnKernel_pi hM x s₂).integrable_sq.const_mul _
  have hw₁_sq : tdnnWeight1 (k := k) s₁ s₂ ^ 2 ≤ C₁ ^ 2 := by
    rw [← sq_abs (tdnnWeight1 (k := k) s₁ s₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) hw₁ 2
  have hw₂_sq : tdnnWeight2 (k := k) s₁ s₂ ^ 2 ≤ C₂ ^ 2 := by
    rw [← sq_abs (tdnnWeight2 (k := k) s₁ s₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) hw₂ 2
  have hpt : ∀ D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ,
      tdnnKernel (k := k) s₁ s₂ x D () ^ 2 ≤
        2 * C₁ ^ 2 * embeddedDnnKernel s₁ s₂ x D ^ 2 +
          2 * C₂ ^ 2 * dnnKernel x D () ^ 2 := fun D ↦ by
    rw [tdnnKernel_def]
    calc (tdnnWeight1 (k := k) s₁ s₂ * embeddedDnnKernel s₁ s₂ x D +
            tdnnWeight2 (k := k) s₁ s₂ * dnnKernel x D ()) ^ 2
        ≤ 2 * ((tdnnWeight1 (k := k) s₁ s₂ * embeddedDnnKernel s₁ s₂ x D) ^ 2 +
            (tdnnWeight2 (k := k) s₁ s₂ * dnnKernel x D ()) ^ 2) := add_sq_le
      _ = 2 * tdnnWeight1 (k := k) s₁ s₂ ^ 2 * embeddedDnnKernel s₁ s₂ x D ^ 2 +
            2 * tdnnWeight2 (k := k) s₁ s₂ ^ 2 * dnnKernel x D () ^ 2 := by ring
      _ ≤ 2 * C₁ ^ 2 * embeddedDnnKernel s₁ s₂ x D ^ 2 +
            2 * C₂ ^ 2 * dnnKernel x D () ^ 2 := by
          gcongr
  have hemb_le := integral_embeddedDnnKernel_sq_le_bound hM hD hM_nn hmu_bdd x hs₁ hs₁₂
  have hdnn_le : ∫ D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ, dnnKernel x D () ^ 2 ∂π ≤
      M_mu ^ 2 + hD.σSqHi := by
    rw [← dnnKernelVar_def]
    exact integral_dnnKernel_sq_le hM hD hM_nn hmu_bdd x hs₂
  calc zetaFullVar P_XY (Measure.dirac ()) s₂ (tdnnKernel (k := k) s₁ s₂ x)
      ≤ ∫ D, tdnnKernel (k := k) s₁ s₂ x D () ^ 2 ∂π := hvar_le
    _ ≤ ∫ D, (2 * C₁ ^ 2 * embeddedDnnKernel s₁ s₂ x D ^ 2 +
          2 * C₂ ^ 2 * dnnKernel x D () ^ 2) ∂π :=
        integral_mono htdnn_sq_int (hemb_int.add hdnn_int) hpt
    _ = 2 * C₁ ^ 2 * (∫ D, embeddedDnnKernel s₁ s₂ x D ^ 2 ∂π) +
          2 * C₂ ^ 2 * (∫ D, dnnKernel x D () ^ 2 ∂π) := by
        rw [integral_add hemb_int hdnn_int, integral_const_mul, integral_const_mul]
    _ ≤ 2 * C₁ ^ 2 * (M_mu ^ 2 + hD.σSqHi) + 2 * C₂ ^ 2 * (M_mu ^ 2 + hD.σSqHi) := by
        gcongr
    _ = 2 * (C₁ ^ 2 + C₂ ^ 2) * (M_mu ^ 2 + hD.σSqHi) := by ring

/-- Uniform $O(1)$ upper bound on the full-kernel variance $\zeta_{\mathfrak{S}}^{s_2}(x)$ of
`tdnnKernel` under `IsKernelOrderRatio` (`eq:tdnn_full_kernel_strategy`). -/
theorem zetaFullVar_tdnnKernel_le (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {s₁ s₂ : ℕ → ℕ}
    (hK : IsKernelOrderRatio s₁ s₂) (x : EuclideanSpace ℝ (Fin k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      zetaFullVar P_XY (Measure.dirac ()) (s₂ n) (tdnnKernel (k := k) (s₁ n) (s₂ n) x) ≤ C := by
  have := hM.prob_φ
  obtain ⟨M_mu, hM_nn, hmu_bdd⟩ := hD.abs_mu_le_bound
  obtain ⟨C₁, C₂, _, _, hW⟩ := hK.tdnnWeight_bounds hM.hk
  have hσhi_pos : 0 < hD.σSqHi := by
    obtain ⟨u, hu⟩ := hD.ae_mem_support.exists
    exact hD.hσSq_lo.trans_le ((hD.σSq_bounds u hu).1.trans (hD.σSq_bounds u hu).2)
  refine ⟨2 * (C₁ ^ 2 + C₂ ^ 2) * (M_mu ^ 2 + hD.σSqHi) + 1, by positivity, fun n ↦ ?_⟩
  have hle := zetaFullVar_tdnnKernel_le_of_weights hM hD hM_nn hmu_bdd x
    (hK.pos_s₁ n) (hK.lt_s₁₂ n).le (hW n).1 (hW n).2
  linarith

end SecondMomentBounds

/-! ### 2. First-Order Hoeffding Projection Identities -/

section FirstProjectionIdentities

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

private lemma integrable_dnnKernel_comp (hM : IsNprModel φ f μ σSq P_XY) {m s : ℕ}
    (x : EuclideanSpace ℝ (Fin k))
    {g : (Fin m → EuclideanSpace ℝ (Fin k) × ℝ) → (Fin s → EuclideanSpace ℝ (Fin k) × ℝ)}
    (hg_meas : Measurable g)
    (hg_int : ∀ i : Fin s,
      Integrable (fun Z' ↦ (g Z' i).2) (Measure.pi fun _ : Fin m ↦ P_XY)) :
    Integrable (fun Z' ↦ dnnKernel x (g Z') ()) (Measure.pi fun _ : Fin m ↦ P_XY) := by
  have := hM.prob_P_XY
  simp_rw [dnnKernel_eq_sum]
  refine integrable_finset_sum_fun Finset.univ fun i _ ↦ ?_
  refine (hg_int i).bdd_mul (c := (1 : ℝ))
    ((measurable_dnnSelector x i).comp hg_meas).aestronglyMeasurable
    (Eventually.of_forall fun Z' ↦ ?_)
  rw [Real.norm_of_nonneg (dnnSelector_nonneg x _ i)]
  exact dnnSelector_le_one x _ i

private lemma integrable_joinTuple_dnnKernel_comp_orderEmb (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₂ : 1 ≤ s₂)
    (z : EuclideanSpace ℝ (Fin k) × ℝ) (ℓ : Fin s₁ ↪o Fin s₂) :
    Integrable (fun Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnKernel x ((joinTuple hs₂ (fun _ ↦ z) Z') ∘ ℓ) ())
      (Measure.pi fun _ : Fin (s₂ - 1) ↦ P_XY) := by
  have := hM.prob_P_XY
  let g : (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) →
      (Fin s₁ → EuclideanSpace ℝ (Fin k) × ℝ) :=
    fun Z' ↦ (joinTuple hs₂ (fun _ ↦ z) Z') ∘ ℓ
  have hg_meas : Measurable g :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (ℓ i)).comp
      ((measurable_joinTuple hs₂).comp (measurable_const.prodMk measurable_id))
  refine integrable_dnnKernel_comp hM x hg_meas fun i ↦ ?_
  rcases Nat.eq_zero_or_pos (ℓ i).1 with hi0 | hipos
  · have hli : ℓ i = Fin.castLE hs₂ 0 := Fin.ext hi0
    have hconst : (fun Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        (g Z' i).2) = fun _ ↦ z.2 := funext fun Z' ↦ by
      simp [g, hli, joinTuple_castAdd]
    rw [hconst]
    exact integrable_const z.2
  · let r : Fin (s₂ - 1) := ⟨(ℓ i).1 - 1, by omega⟩
    have hli : ℓ i = Fin.cast (Nat.add_sub_cancel' hs₂) (Fin.natAdd 1 r) :=
      Fin.ext (by simp [r]; omega)
    have hev : (fun Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        (g Z' i).2) = fun Z' ↦ (Z' r).2 := funext fun Z' ↦ by
      simp [g, hli, joinTuple_natAdd]
    rw [hev]
    exact (measurePreserving_eval (fun _ : Fin (s₂ - 1) ↦ P_XY) r).integrable_comp_of_integrable
      hM.integrable_Y

private lemma integrable_joinTuple_dnnKernel (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s)
    (z : EuclideanSpace ℝ (Fin k) × ℝ) :
    Integrable (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnKernel x (joinTuple hs (fun _ ↦ z) Z') ())
      (Measure.pi fun _ : Fin (s - 1) ↦ P_XY) := by
  let idEmb : Fin s ↪o Fin s :=
    { toFun := id, inj' := Function.injective_id, map_rel_iff' := Iff.rfl }
  have hid : (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnKernel x ((joinTuple hs (fun _ ↦ z) Z') ∘ idEmb) ()) =
      fun Z' ↦ dnnKernel x (joinTuple hs (fun _ ↦ z) Z') () := funext fun _ ↦ rfl
  exact hid ▸ integrable_joinTuple_dnnKernel_comp_orderEmb hM x hs z idEmb

private lemma integrable_joinTuple_embeddedDnnKernel (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₂ : 1 ≤ s₂)
    (z : EuclideanSpace ℝ (Fin k) × ℝ) :
    Integrable (fun Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
      embeddedDnnKernel s₁ s₂ x (joinTuple hs₂ (fun _ ↦ z) Z'))
      (Measure.pi fun _ : Fin (s₂ - 1) ↦ P_XY) := by
  simp_rw [embeddedDnnKernel_def, completeGenUStat_def]
  exact (integrable_finset_sum_fun Finset.univ fun ℓ _ ↦
    integrable_joinTuple_dnnKernel_comp_orderEmb hM x hs₂ z ℓ).const_mul _

private lemma genKernelMean_embeddedDnnKernel_eq (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₁₂ : s₁ ≤ s₂) :
    genKernelMean P_XY (Measure.dirac ()) s₂ (fun D _ ↦ embeddedDnnKernel s₁ s₂ x D) =
      genKernelMean P_XY (Measure.dirac ()) s₁ (dnnKernel x) := by
  have := hM.prob_P_XY
  let π₂ : Measure (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  let π₁ : Measure (Fin s₁ → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  have hint2 : Integrable (fun p : (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      embeddedDnnKernel s₁ s₂ x p.1) (π₂.prod (Measure.dirac ())) :=
    measurePreserving_fst.integrable_comp_of_integrable
      ((memLp_embeddedDnnKernel hM x s₁ s₂).integrable one_le_two)
  have hint1 : Integrable (fun p : (Fin s₁ → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      dnnKernel x p.1 p.2) (π₁.prod (Measure.dirac ())) :=
    (memLp_dnnKernel hM x s₁).integrable one_le_two
  have hmean1 : genKernelMean P_XY (Measure.dirac ()) s₁ (dnnKernel x) =
      ∫ D' : Fin s₁ → EuclideanSpace ℝ (Fin k) × ℝ, dnnKernel x D' () ∂π₁ := by
    rw [genKernelMean_def, integral_prod_symm _ hint1]
    simp_rw [integral_dirac]
  have hterm_int : ∀ ℓ : Fin s₁ ↪o Fin s₂,
      Integrable (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
        dnnKernel x (D ∘ ℓ) ()) π₂ := fun ℓ ↦
    (memLp_dnnKernel_comp_orderEmb hM x ℓ).integrable one_le_two
  have hterm_eq : ∀ ℓ : Fin s₁ ↪o Fin s₂,
      ∫ D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ, dnnKernel x (D ∘ ℓ) () ∂π₂ =
        genKernelMean P_XY (Measure.dirac ()) s₁ (dnnKernel x) := fun ℓ ↦ by
    rw [hmean1]
    exact (measurePreserving_pi_comp_orderEmb P_XY ℓ).hasLaw.integral_comp
      ((memLp_dnnKernel_pi hM x s₁).integrable one_le_two).aestronglyMeasurable
  have hpos : (0 : ℝ) < (s₂.choose s₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs₁₂)
  rw [genKernelMean_def, integral_prod_symm _ hint2]
  simp_rw [integral_dirac, embeddedDnnKernel_def, completeGenUStat_def]
  rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun ℓ _ ↦ hterm_int ℓ]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul]
  field_simp [hpos.ne']

private lemma integral_joinTuple_dnnKernel_comp_orderEmb_hit
    (hM : IsNprModel φ f μ σSq P_XY) (x : EuclideanSpace ℝ (Fin k))
    {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (z : EuclideanSpace ℝ (Fin k) × ℝ)
    {ℓ : Fin s₁ ↪o Fin s₂} (h0 : (ℓ ⟨0, hs₁⟩).1 = 0) :
    ∫ Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnKernel x ((joinTuple (hs₁.trans hs₁₂) (fun _ ↦ z) Z') ∘ ℓ) ()
      ∂(Measure.pi fun _ : Fin (s₂ - 1) ↦ P_XY) =
      ∫ Z'' : Fin (s₁ - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
        dnnKernel x (joinTuple hs₁ (fun _ ↦ z) Z'') ()
        ∂(Measure.pi fun _ : Fin (s₁ - 1) ↦ P_XY) := by
  have := hM.prob_P_XY
  have hs₂ : 1 ≤ s₂ := hs₁.trans hs₁₂
  let emb : Fin (s₁ - 1) ↪ Fin (s₂ - 1) :=
    { toFun := fun j ↦ ⟨(ℓ (Fin.cast (by omega) j.succ)).1 - 1, by
        have hlt : (ℓ ⟨0, hs₁⟩).1 < (ℓ (Fin.cast (by omega) j.succ)).1 :=
          ℓ.strictMono (Fin.mk_lt_mk.mpr (by simp))
        omega⟩
      inj' := fun j₁ j₂ heq ↦ by
        have h1 : 0 < (ℓ (Fin.cast (by omega) j₁.succ)).1 :=
          h0 ▸ ℓ.strictMono (Fin.mk_lt_mk.mpr (by simp))
        have h2 : 0 < (ℓ (Fin.cast (by omega) j₂.succ)).1 :=
          h0 ▸ ℓ.strictMono (Fin.mk_lt_mk.mpr (by simp))
        have hv : (ℓ (Fin.cast (by omega) j₁.succ)).1 - 1 =
            (ℓ (Fin.cast (by omega) j₂.succ)).1 - 1 := Fin.mk.inj heq
        have hfin := ℓ.injective (Fin.ext (by omega) :
          ℓ (Fin.cast (by omega) j₁.succ) = ℓ (Fin.cast (by omega) j₂.succ))
        exact Fin.succ_inj.mp (Fin.ext (by simpa using congrArg Fin.val hfin)) }
  have hmp : MeasurePreserving
      (fun Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦ Z' ∘ emb)
      (Measure.pi fun _ : Fin (s₂ - 1) ↦ P_XY)
      (Measure.pi fun _ : Fin (s₁ - 1) ↦ P_XY) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ P_XY) emb
  have hcomp : (fun Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnKernel x ((joinTuple hs₂ (fun _ ↦ z) Z') ∘ ℓ) ()) =
      (fun Z'' : Fin (s₁ - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        dnnKernel x (joinTuple hs₁ (fun _ ↦ z) Z'') ()) ∘ (fun Z' ↦ Z' ∘ emb) := by
    ext Z'
    congr 1
    ext i : 1
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi : i = Fin.castLE hs₁ 0 := Fin.ext hi0
      have h0' : (ℓ (Fin.castLE hs₁ 0)).1 = 0 := h0
      have hli : ℓ i = Fin.castLE hs₂ 0 := Fin.ext (by rw [hi]; exact h0')
      rw [Function.comp_apply, hli, joinTuple_castAdd, hi, joinTuple_castAdd]
    · let j : Fin (s₁ - 1) := ⟨i.1 - 1, by omega⟩
      have hi : i = Fin.cast (Nat.add_sub_cancel' hs₁) (Fin.natAdd 1 j) :=
        Fin.ext (by simp [j]; omega)
      have hcast_eq : Fin.cast (by omega : (s₁ - 1) + 1 = s₁) j.succ = i :=
        Fin.ext (by simp [j]; omega)
      have hlt : 0 < (ℓ i).1 := h0 ▸ ℓ.strictMono (Fin.mk_lt_mk.mpr (by simp [hipos]))
      have hli : ℓ i = Fin.cast (Nat.add_sub_cancel' hs₂) (Fin.natAdd 1 (emb j)) := by
        apply Fin.ext
        change (ℓ i).1 = 1 + ((ℓ (Fin.cast (by omega) j.succ)).1 - 1)
        rw [hcast_eq]; omega
      rw [Function.comp_apply, hli, joinTuple_natAdd, hi, joinTuple_natAdd]
      rfl
  rw [hcomp]
  exact hmp.hasLaw.integral_comp
    (integrable_joinTuple_dnnKernel hM x hs₁ z).aestronglyMeasurable

private lemma integral_joinTuple_dnnKernel_comp_orderEmb_avoid
    (hM : IsNprModel φ f μ σSq P_XY) (x : EuclideanSpace ℝ (Fin k))
    {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (z : EuclideanSpace ℝ (Fin k) × ℝ)
    {ℓ : Fin s₁ ↪o Fin s₂} (h0 : (ℓ ⟨0, hs₁⟩).1 ≠ 0) :
    ∫ Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnKernel x ((joinTuple (hs₁.trans hs₁₂) (fun _ ↦ z) Z') ∘ ℓ) ()
      ∂(Measure.pi fun _ : Fin (s₂ - 1) ↦ P_XY) =
      genKernelMean P_XY (Measure.dirac ()) s₁ (dnnKernel x) := by
  have := hM.prob_P_XY
  have hs₂ : 1 ≤ s₂ := hs₁.trans hs₁₂
  have hi_pos : ∀ i : Fin s₁, 0 < (ℓ i).1 := fun i ↦ by
    have hle : (ℓ ⟨0, hs₁⟩).1 ≤ (ℓ i).1 := ℓ.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
    omega
  let emb : Fin s₁ ↪ Fin (s₂ - 1) :=
    { toFun := fun i ↦ ⟨(ℓ i).1 - 1, by have := hi_pos i; omega⟩
      inj' := fun i₁ i₂ heq ↦ by
        have h1 := hi_pos i₁
        have h2 := hi_pos i₂
        have hv : (ℓ i₁).1 - 1 = (ℓ i₂).1 - 1 := Fin.mk.inj heq
        exact ℓ.injective (Fin.ext (by omega)) }
  have hmp : MeasurePreserving
      (fun Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦ Z' ∘ emb)
      (Measure.pi fun _ : Fin (s₂ - 1) ↦ P_XY)
      (Measure.pi fun _ : Fin s₁ ↦ P_XY) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ P_XY) emb
  have hcomp : (fun Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnKernel x ((joinTuple hs₂ (fun _ ↦ z) Z') ∘ ℓ) ()) =
      (fun D' : Fin s₁ → EuclideanSpace ℝ (Fin k) × ℝ ↦ dnnKernel x D' ()) ∘
        (fun Z' ↦ Z' ∘ emb) := by
    ext Z'
    congr 1
    ext i : 1
    have h1 := hi_pos i
    have hli : ℓ i = Fin.cast (Nat.add_sub_cancel' hs₂) (Fin.natAdd 1 (emb i)) := by
      apply Fin.ext
      change (ℓ i).1 = 1 + ((ℓ i).1 - 1)
      omega
    rw [Function.comp_apply, hli, joinTuple_natAdd]
    rfl
  have hint1 : Integrable (fun p : (Fin s₁ → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      dnnKernel x p.1 p.2) ((Measure.pi fun _ : Fin s₁ ↦ P_XY).prod (Measure.dirac ())) :=
    (memLp_dnnKernel hM x s₁).integrable one_le_two
  have hmean1 : genKernelMean P_XY (Measure.dirac ()) s₁ (dnnKernel x) =
      ∫ D' : Fin s₁ → EuclideanSpace ℝ (Fin k) × ℝ, dnnKernel x D' ()
        ∂(Measure.pi fun _ : Fin s₁ ↦ P_XY) := by
    rw [genKernelMean_def, integral_prod_symm _ hint1]
    simp_rw [integral_dirac]
  rw [hcomp, hmean1]
  exact hmp.hasLaw.integral_comp
    ((memLp_dnnKernel_pi hM x s₁).integrable one_le_two).aestronglyMeasurable

/-- Exact first-order Hoeffding projection identity for `embeddedDnnKernel`
(`eq:embedded_first_projection_identity`):
$h_{s_1 \mid s_2}^{(1)}(x; z) = \frac{s_1}{s_2} h_{s_1}^{(1)}(x; z)$ for $1 \le s_1 \le s_2$. -/
theorem hoeffdingKernel_one_embeddedDnnKernel_eq (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (z : EuclideanSpace ℝ (Fin k) × ℝ) :
    hoeffdingKernel P_XY (Measure.dirac ()) s₂
        (fun D _ ↦ embeddedDnnKernel s₁ s₂ x D) 1 (fun _ ↦ z) =
      ((s₁ : ℝ) / (s₂ : ℝ)) *
        hoeffdingKernel P_XY (Measure.dirac ()) s₁ (dnnKernel x) 1 (fun _ ↦ z) := by
  have := hM.prob_P_XY
  have hs₂ : 1 ≤ s₂ := hs₁.trans hs₁₂
  let π₁' : Measure (Fin (s₁ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  let π₂' : Measure (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  let A : ℝ := ∫ Z'' : Fin (s₁ - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
    dnnKernel x (joinTuple hs₁ (fun _ ↦ z) Z'') () ∂π₁'
  let θ : ℝ := genKernelMean P_XY (Measure.dirac ()) s₁ (dnnKernel x)
  have h1_eq : hoeffdingKernel P_XY (Measure.dirac ()) s₁ (dnnKernel x) 1 (fun _ ↦ z) =
      A - θ := by
    rw [hoeffdingKernel_one, hoeffdingCondProj_of_le P_XY (Measure.dirac ()) hs₁]
    have hint : Integrable (fun p : (Fin (s₁ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
        dnnKernel x (joinTuple hs₁ (fun _ ↦ z) p.1) p.2) (π₁'.prod (Measure.dirac ())) :=
      measurePreserving_fst.integrable_comp_of_integrable
        (integrable_joinTuple_dnnKernel hM x hs₁ z)
    rw [integral_prod_symm _ hint]
    simp_rw [integral_dirac]
    rfl
  have h2_eq : hoeffdingKernel P_XY (Measure.dirac ()) s₂
      (fun D _ ↦ embeddedDnnKernel s₁ s₂ x D) 1 (fun _ ↦ z) =
      (∫ Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
        embeddedDnnKernel s₁ s₂ x (joinTuple hs₂ (fun _ ↦ z) Z') ∂π₂') - θ := by
    rw [hoeffdingKernel_one, hoeffdingCondProj_of_le P_XY (Measure.dirac ()) hs₂,
      genKernelMean_embeddedDnnKernel_eq hM x hs₁₂]
    have hint : Integrable (fun p : (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
        embeddedDnnKernel s₁ s₂ x (joinTuple hs₂ (fun _ ↦ z) p.1))
        (π₂'.prod (Measure.dirac ())) :=
      measurePreserving_fst.integrable_comp_of_integrable
        (integrable_joinTuple_embeddedDnnKernel hM x (s₁ := s₁) hs₂ z)
    rw [integral_prod_symm _ hint]
    simp_rw [integral_dirac]
    rfl
  let term : (Fin s₁ ↪o Fin s₂) → ℝ := fun ℓ ↦
    ∫ Z' : Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnKernel x ((joinTuple hs₂ (fun _ ↦ z) Z') ∘ ℓ) () ∂π₂'
  let hitSet : Finset (Fin s₁ ↪o Fin s₂) :=
    Finset.univ.filter fun ℓ ↦ (ℓ ⟨0, hs₁⟩).1 = 0
  let avoidSet : Finset (Fin s₁ ↪o Fin s₂) :=
    Finset.univ.filter fun ℓ ↦ ¬ ((ℓ ⟨0, hs₁⟩).1 = 0)
  have hsum_split : ∑ ℓ : Fin s₁ ↪o Fin s₂, term ℓ =
      (∑ ℓ ∈ hitSet, term ℓ) + (∑ ℓ ∈ avoidSet, term ℓ) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ℓ : Fin s₁ ↪o Fin s₂ ↦ (ℓ ⟨0, hs₁⟩).1 = 0) term).symm
  have hhit_sum : ∑ ℓ ∈ hitSet, term ℓ = (hitSet.card : ℝ) * A := by
    have hterm : ∀ ℓ ∈ hitSet, term ℓ = A := fun ℓ hℓ ↦
      integral_joinTuple_dnnKernel_comp_orderEmb_hit hM x hs₁ hs₁₂ z
        (Finset.mem_filter.mp hℓ).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have havoid_sum : ∑ ℓ ∈ avoidSet, term ℓ = (avoidSet.card : ℝ) * θ := by
    have hterm : ∀ ℓ ∈ avoidSet, term ℓ = θ := fun ℓ hℓ ↦
      integral_joinTuple_dnnKernel_comp_orderEmb_avoid hM x hs₁ hs₁₂ z
        (Finset.mem_filter.mp hℓ).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_sum : hitSet.card + avoidSet.card = s₂.choose s₁ := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s₁ ↪o Fin s₂)))
      (p := fun ℓ ↦ (ℓ ⟨0, hs₁⟩).1 = 0)
    simpa [hitSet, avoidSet, card_orderEmbedding_fin] using h
  let ℓ₀ : Fin 1 ↪o Fin s₂ :=
    { toFun := fun _ ↦ ⟨0, hs₂⟩
      inj' := fun _ _ _ ↦ Subsingleton.elim _ _
      map_rel_iff' := by simp }
  have havoid_eq : avoidSet = avoidingTuples s₁ 1 s₂ ℓ₀ := by
    ext ℓ
    simp only [avoidSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_avoidingTuples_iff]
    constructor
    · intro hne
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases Finset.mem_image.mp hy₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨b, _, hb⟩
      have hle : (ℓ ⟨0, hs₁⟩).1 ≤ (ℓ a).1 := ℓ.monotone (Fin.mk_le_mk.mpr (Nat.zero_le a.1))
      have hb0 : (ℓ a).1 = 0 := congrArg Fin.val hb.symm
      omega
    · intro hdisj h0
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image.mpr ⟨⟨0, hs₁⟩, Finset.mem_univ _, Fin.ext h0⟩)
        (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  have havoid_card : avoidSet.card = (s₂ - 1).choose s₁ := by
    rw [havoid_eq, card_avoidingTuples ℓ₀]
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s₁ ≠ 0)
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s₂ ≠ 0)
  simp only [Nat.succ_eq_add_one] at hs₁₂ hcard_sum havoid_card ⊢
  have hhit_card : hitSet.card = m₂.choose m₁ := by
    have hch : (m₂ + 1).choose (m₁ + 1) = m₂.choose m₁ + m₂.choose (m₁ + 1) :=
      Nat.choose_succ_succ m₂ m₁
    have hav : avoidSet.card = m₂.choose (m₁ + 1) := by simpa using havoid_card
    omega
  have hratio : (hitSet.card : ℝ) / ((m₂ + 1).choose (m₁ + 1) : ℝ) =
      ((m₁ + 1 : ℕ) : ℝ) / ((m₂ + 1 : ℕ) : ℝ) := by
    have hch_pos : (0 : ℝ) < ((m₂ + 1).choose (m₁ + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hs₁₂)
    have hm₂_pos : (0 : ℝ) < ((m₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : hitSet.card * (m₂ + 1) = (m₂ + 1).choose (m₁ + 1) * (m₁ + 1) := by
      rw [hhit_card, mul_comm, Nat.add_one_mul_choose_eq, mul_comm]
    have hmul_r : (hitSet.card : ℝ) * ((m₂ + 1 : ℕ) : ℝ) =
        ((m₂ + 1).choose (m₁ + 1) : ℝ) * ((m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    field_simp [hch_pos.ne', hm₂_pos.ne']
    linarith
  have hint_emb : ∫ Z' : Fin ((m₂ + 1) - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
      embeddedDnnKernel (m₁ + 1) (m₂ + 1) x (joinTuple hs₂ (fun _ ↦ z) Z') ∂π₂' =
      ((m₂ + 1).choose (m₁ + 1) : ℝ)⁻¹ * ∑ ℓ : Fin (m₁ + 1) ↪o Fin (m₂ + 1), term ℓ := by
    simp_rw [embeddedDnnKernel_def, completeGenUStat_def]
    rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun ℓ _ ↦
      integrable_joinTuple_dnnKernel_comp_orderEmb hM x hs₂ z ℓ]
  have hch_pos : (0 : ℝ) < ((m₂ + 1).choose (m₁ + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hs₁₂)
  have hcard_r : (avoidSet.card : ℝ) = ((m₂ + 1).choose (m₁ + 1) : ℝ) - (hitSet.card : ℝ) := by
    have hcs : (hitSet.card : ℝ) + (avoidSet.card : ℝ) =
        ((m₂ + 1).choose (m₁ + 1) : ℝ) := by exact_mod_cast hcard_sum
    linarith
  rw [h2_eq, h1_eq, hint_emb, hsum_split, hhit_sum, havoid_sum, hcard_r]
  calc ((m₂ + 1).choose (m₁ + 1) : ℝ)⁻¹ *
        ((hitSet.card : ℝ) * A + (((m₂ + 1).choose (m₁ + 1) : ℝ) - (hitSet.card : ℝ)) * θ) - θ
      = ((hitSet.card : ℝ) / ((m₂ + 1).choose (m₁ + 1) : ℝ)) * (A - θ) := by
        field_simp [hch_pos.ne']; ring
    _ = ((m₁ + 1 : ℕ) : ℝ) / ((m₂ + 1 : ℕ) : ℝ) * (A - θ) := by rw [hratio]

/-- Linear combination identity for the first-order Hoeffding projection of `tdnnKernel`
(`eq:tdnn_first_projection_linear_combination`):
$h_{\mathfrak{S}}^{(1)}(x; z) = w_1^* \frac{s_1}{s_2} h_{s_1}^{(1)}(x; z) +
w_2^* h_{s_2}^{(1)}(x; z)$ for $1 \le s_1 \le s_2$. -/
theorem hoeffdingKernel_one_tdnnKernel_eq_linear (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (z : EuclideanSpace ℝ (Fin k) × ℝ) :
    hoeffdingKernel P_XY (Measure.dirac ()) s₂
        (tdnnKernel (k := k) s₁ s₂ x) 1 (fun _ ↦ z) =
      (tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ))) *
        hoeffdingKernel P_XY (Measure.dirac ()) s₁ (dnnKernel x) 1 (fun _ ↦ z) +
      tdnnWeight2 (k := k) s₁ s₂ *
        hoeffdingKernel P_XY (Measure.dirac ()) s₂ (dnnKernel x) 1 (fun _ ↦ z) := by
  have := hM.prob_P_XY
  have hs₂ : 1 ≤ s₂ := hs₁.trans hs₁₂
  let π₂ : Measure (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  let π₂' : Measure (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  have hemb_int2 : Integrable (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      embeddedDnnKernel s₁ s₂ x D) π₂ :=
    (memLp_embeddedDnnKernel hM x s₁ s₂).integrable one_le_two
  have hdnn_int2 : Integrable (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnKernel x D ()) π₂ :=
    (memLp_dnnKernel_pi hM x s₂).integrable one_le_two
  have htdnn_int2 : Integrable (fun p : (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      tdnnKernel (k := k) s₁ s₂ x p.1 p.2) (π₂.prod (Measure.dirac ())) :=
    (memLp_tdnnKernel hM x s₁ s₂).integrable one_le_two
  have hemb_p_int2 : Integrable (fun p : (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      embeddedDnnKernel s₁ s₂ x p.1) (π₂.prod (Measure.dirac ())) :=
    measurePreserving_fst.integrable_comp_of_integrable hemb_int2
  have hdnn_p_int2 : Integrable (fun p : (Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      dnnKernel x p.1 p.2) (π₂.prod (Measure.dirac ())) :=
    (memLp_dnnKernel hM x s₂).integrable one_le_two
  have hmean_split : genKernelMean P_XY (Measure.dirac ()) s₂ (tdnnKernel (k := k) s₁ s₂ x) =
      tdnnWeight1 (k := k) s₁ s₂ * genKernelMean P_XY (Measure.dirac ()) s₂
        (fun D _ ↦ embeddedDnnKernel s₁ s₂ x D) +
      tdnnWeight2 (k := k) s₁ s₂ *
        genKernelMean P_XY (Measure.dirac ()) s₂ (dnnKernel x) := by
    rw [genKernelMean_def, genKernelMean_def, genKernelMean_def, integral_prod_symm _ htdnn_int2,
      integral_prod_symm _ hemb_p_int2, integral_prod_symm _ hdnn_p_int2]
    simp_rw [integral_dirac, tdnnKernel_def]
    rw [integral_add (hemb_int2.const_mul _) (hdnn_int2.const_mul _),
      integral_const_mul, integral_const_mul]
  have hemb_j := integrable_joinTuple_embeddedDnnKernel hM x (s₁ := s₁) hs₂ z
  have hdnn_j := integrable_joinTuple_dnnKernel hM x hs₂ z
  have htdnn_jp : Integrable (fun p : (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      tdnnKernel (k := k) s₁ s₂ x (joinTuple hs₂ (fun _ ↦ z) p.1) p.2)
      (π₂'.prod (Measure.dirac ())) := by
    have hfun : (fun p : (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
        tdnnKernel (k := k) s₁ s₂ x (joinTuple hs₂ (fun _ ↦ z) p.1) p.2) =
        ((fun Z' ↦ tdnnWeight1 (k := k) s₁ s₂ *
            embeddedDnnKernel s₁ s₂ x (joinTuple hs₂ (fun _ ↦ z) Z') +
          tdnnWeight2 (k := k) s₁ s₂ *
            dnnKernel x (joinTuple hs₂ (fun _ ↦ z) Z') ()) ∘ Prod.fst) := by
      ext p; simp [tdnnKernel_def]
    rw [hfun]
    exact measurePreserving_fst.integrable_comp_of_integrable
      ((hemb_j.const_mul _).add (hdnn_j.const_mul _))
  have hemb_jp : Integrable (fun p : (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      embeddedDnnKernel s₁ s₂ x (joinTuple hs₂ (fun _ ↦ z) p.1))
      (π₂'.prod (Measure.dirac ())) :=
    measurePreserving_fst.integrable_comp_of_integrable hemb_j
  have hdnn_jp : Integrable (fun p : (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      dnnKernel x (joinTuple hs₂ (fun _ ↦ z) p.1) p.2) (π₂'.prod (Measure.dirac ())) :=
    measurePreserving_fst.integrable_comp_of_integrable hdnn_j
  have hcond_split : (∫ p : (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit,
      tdnnKernel (k := k) s₁ s₂ x (joinTuple hs₂ (fun _ ↦ z) p.1) p.2
        ∂(π₂'.prod (Measure.dirac ()))) =
      tdnnWeight1 (k := k) s₁ s₂ * (∫ p : (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit,
        embeddedDnnKernel s₁ s₂ x (joinTuple hs₂ (fun _ ↦ z) p.1)
          ∂(π₂'.prod (Measure.dirac ()))) +
      tdnnWeight2 (k := k) s₁ s₂ * (∫ p : (Fin (s₂ - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit,
        dnnKernel x (joinTuple hs₂ (fun _ ↦ z) p.1) p.2 ∂(π₂'.prod (Measure.dirac ()))) := by
    rw [integral_prod_symm _ htdnn_jp, integral_prod_symm _ hemb_jp, integral_prod_symm _ hdnn_jp]
    simp_rw [integral_dirac, tdnnKernel_def]
    rw [integral_add (hemb_j.const_mul _) (hdnn_j.const_mul _),
      integral_const_mul, integral_const_mul]
  have hsplit : hoeffdingKernel P_XY (Measure.dirac ()) s₂
      (tdnnKernel (k := k) s₁ s₂ x) 1 (fun _ ↦ z) =
      tdnnWeight1 (k := k) s₁ s₂ * hoeffdingKernel P_XY (Measure.dirac ()) s₂
        (fun D _ ↦ embeddedDnnKernel s₁ s₂ x D) 1 (fun _ ↦ z) +
      tdnnWeight2 (k := k) s₁ s₂ *
        hoeffdingKernel P_XY (Measure.dirac ()) s₂ (dnnKernel x) 1 (fun _ ↦ z) := by
    rw [hoeffdingKernel_one, hoeffdingKernel_one, hoeffdingKernel_one,
      hoeffdingCondProj_of_le P_XY (Measure.dirac ()) hs₂,
      hoeffdingCondProj_of_le P_XY (Measure.dirac ()) hs₂,
      hoeffdingCondProj_of_le P_XY (Measure.dirac ()) hs₂, hcond_split, hmean_split]
    ring
  rw [hsplit, hoeffdingKernel_one_embeddedDnnKernel_eq hM x hs₁ hs₁₂ z, mul_assoc]

/-- Exact signal-plus-bias representation of the first-order Hoeffding projection of `tdnnKernel`
(`eq:tdnn_first_projection_qb`):
$h_{\mathfrak{S}}^{(1)}(x; z) = \tilde{q}_{\mathfrak{S}}(z_1)(z_2 - \mu(z_1)) +
\tilde{b}_{\mathfrak{S}}(z_1)$ for $1 \le s_1 \le s_2$. -/
theorem hoeffdingKernel_one_tdnnKernel_eq (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (z : EuclideanSpace ℝ (Fin k) × ℝ) :
    hoeffdingKernel P_XY (Measure.dirac ()) s₂
        (tdnnKernel (k := k) s₁ s₂ x) 1 (fun _ ↦ z) =
      (tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ)) *
          dnnSelectorProfile φ s₁ x z.1 +
        tdnnWeight2 (k := k) s₁ s₂ * dnnSelectorProfile φ s₂ x z.1) * (z.2 - μ z.1) +
      (tdnnWeight1 (k := k) s₁ s₂ * ((s₁ : ℝ) / (s₂ : ℝ)) *
          dnnFirstProjBias φ μ s₁ x z.1 +
        tdnnWeight2 (k := k) s₁ s₂ * dnnFirstProjBias φ μ s₂ x z.1) := by
  rw [hoeffdingKernel_one_tdnnKernel_eq_linear hM x hs₁ hs₁₂ z,
    hoeffdingKernel_one_dnnKernel_eq hM x hs₁ z,
    hoeffdingKernel_one_dnnKernel_eq hM x (hs₁.trans hs₁₂) z]
  ring

end FirstProjectionIdentities

end Papers.arxiv_2509_12356
