module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García Meixide, "Covariance as a
   commutator", arXiv:2508.09102, https://arxiv.org/abs/2508.09102. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09102.HilbertDecomposition
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import Mathlib.Probability.Moments.Variance

/-!
# Pathwise Differentiation, Leibniz Rule, and Nonparametric EIC Calculus

This module develops the scalar canonical-gradient (efficient influence curve, EIC) calculus on
`PaperLib.Statistics.Semiparametric`:

- Scalar wrapper `scalarFun1` and `scalarCanonicalGradient` together with the characterization
  `isCanonicalGradientAt_scalarFun1_of_tendsto` and uniqueness
  `scalarCanonicalGradient_eq_of_tendsto`.
- Algebraic pathwise-derivative closure rules for scalar functionals (`tendsto_diff_quot_const`,
  `tendsto_diff_quot_add`, `tendsto_diff_quot_sub`, `tendsto_diff_quot_const_mul`,
  `tendsto_diff_quot_mul` — the Leibniz rule — and `tendsto_diff_quot_sq`).
- Explicit nonparametric canonical gradients on `probMeasureModel 𝒳` for bounded measurable
  variables: population mean (`scalarCanonicalGradient_mean_probMeasureModel`), product of means
  (`scalarCanonicalGradient_mul_mean_probMeasureModel`), second moment and squared mean, variance
  (`Example: Variance`, `scalarCanonicalGradient_var_probMeasureModel`), and covariance
  (`scalarCanonicalGradient_cov_probMeasureModel`).

## Main declarations

- `Papers.arxiv_2508_09102.scalarFun1`, `scalarCanonicalGradient`
- `Papers.arxiv_2508_09102.tendsto_diff_quot_mul` (Leibniz rule)
- `Papers.arxiv_2508_09102.scalarCanonicalGradient_var_probMeasureModel`
- `Papers.arxiv_2508_09102.scalarCanonicalGradient_cov_probMeasureModel`

## Source correspondence

Source: `arxiv.tex` (`arXiv:2508.09102`).

- Section 2 EIC definition (L81–L86): `scalarFun1`, `scalarCanonicalGradient`,
  `isCanonicalGradientAt_scalarFun1_of_tendsto`.
- Example "Variance" (L133–L151): `scalarCanonicalGradient_sq_mean_probMeasureModel`,
  `scalarCanonicalGradient_mean_sq_probMeasureModel`,
  `scalarCanonicalGradient_var_probMeasureModel`.
- Leibniz rule in Corollary (L223–L224) and Corollary `\label{cor:cov}` (L228–L236):
  `tendsto_diff_quot_mul`, `scalarCanonicalGradient_mul_mean_probMeasureModel`,
  `scalarCanonicalGradient_cov_probMeasureModel`.

## Formalization Notes

See `Papers/arxiv_2508_09102/Errata.lean` for why the EIC operator on functionals cannot be
identified with the Hilbert-space centering operator acting on constants $\eta(c) \in L^2(P)$.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2508_09102

section ScalarGradientBridge

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Embeds a scalar statistical functional `ψ : Measure 𝒳 → ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def scalarFun1 (ψ : Measure 𝒳 → ℝ) (Q : Measure 𝒳) :
    EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ ψ Q

/-- Definitional unfolding of `scalarFun1`. -/
lemma scalarFun1_def (ψ : Measure 𝒳 → ℝ) (Q : Measure 𝒳) :
    scalarFun1 ψ Q = (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ ψ Q :=
  rfl

/-- Coordinate evaluation of `scalarFun1`. -/
@[simp]
theorem scalarFun1_apply (ψ : Measure 𝒳 → ℝ) (Q : Measure 𝒳) (i : Fin 1) :
    (scalarFun1 ψ Q).ofLp i = ψ Q :=
  rfl

/-- Canonical gradient (efficient influence curve) of a scalar functional `ψ : Measure 𝒳 → ℝ`
at `P` relative to model `M`, computed in `Lp ℝ 2 P`. -/
@[expose] noncomputable def scalarCanonicalGradient (M : Set (Measure 𝒳))
    (ψ : Measure 𝒳 → ℝ) (P : Measure 𝒳) [IsProbabilityMeasure P] : Lp ℝ 2 P :=
  canonicalGradient M (scalarFun1 ψ) P 0

/-- Definitional unfolding of `scalarCanonicalGradient`. -/
lemma scalarCanonicalGradient_def (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → ℝ)
    (P : Measure 𝒳) [IsProbabilityMeasure P] :
    scalarCanonicalGradient M ψ P = canonicalGradient M (scalarFun1 ψ) P 0 :=
  rfl

/-- Criterion for `g ∈ semiparametricTangentSpace M P` to be the canonical gradient of `ψ` at `P`
relative to `M` via scalar DQM pathwise limits. -/
theorem isCanonicalGradientAt_scalarFun1_of_tendsto {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → ℝ}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Lp ℝ 2 P}
    (hg_tan : g ∈ semiparametricTangentSpace M P)
    (h_lim : ∀ (P_path : ℝ → Measure 𝒳) (s : Lp ℝ 2 P),
      HasModelDQMScoreAt M P_path P s →
        Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (P_path t) - ψ P)) (𝓝[≠] 0) (𝓝 ⟪g, s⟫_ℝ)) :
    IsCanonicalGradientAt M (scalarFun1 ψ) P (fun _ ↦ g) := by
  refine ⟨fun _ ↦ hg_tan, fun P_path s hs ↦ ?_⟩
  have h_vec : Tendsto
      (fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun _ ↦ t⁻¹ * (ψ (P_path t) - ψ P))) (𝓝[≠] 0)
      (𝓝 ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ ⟪g, s⟫_ℝ))) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.mpr fun _ ↦ h_lim P_path s hs)
  exact h_vec.congr fun t ↦ by
    ext i
    simp [scalarFun1_apply, smul_eq_mul]

/-- Uniqueness identification of `scalarCanonicalGradient M ψ P` from a scalar DQM limit. -/
theorem scalarCanonicalGradient_eq_of_tendsto {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → ℝ}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Lp ℝ 2 P}
    (hg_tan : g ∈ semiparametricTangentSpace M P)
    (h_lim : ∀ (P_path : ℝ → Measure 𝒳) (s : Lp ℝ 2 P),
      HasModelDQMScoreAt M P_path P s →
        Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (P_path t) - ψ P)) (𝓝[≠] 0) (𝓝 ⟪g, s⟫_ℝ)) :
    scalarCanonicalGradient M ψ P = g := by
  have hcanon := (isCanonicalGradientAt_scalarFun1_of_tendsto hg_tan h_lim).eq_canonicalGradient
  exact (congrFun hcanon 0).symm

end ScalarGradientBridge

section PathwiseDerivativeCalculus

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Constant functionals have pathwise derivative `0` against any score `s`. -/
theorem tendsto_diff_quot_const (c : ℝ) {P : Measure 𝒳} (s : Lp ℝ 2 P) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (c - c)) (𝓝[≠] 0) (𝓝 ⟪(0 : Lp ℝ 2 P), s⟫_ℝ) := by
  simp

/-- Pathwise additivity of scalar difference quotients. -/
theorem tendsto_diff_quot_add {ψ₁ ψ₂ : Measure 𝒳 → ℝ} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} {g₁ g₂ s : Lp ℝ 2 P}
    (h₁ : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ₁ (P_path t) - ψ₁ P)) (𝓝[≠] 0) (𝓝 ⟪g₁, s⟫_ℝ))
    (h₂ : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ₂ (P_path t) - ψ₂ P)) (𝓝[≠] 0) (𝓝 ⟪g₂, s⟫_ℝ)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((ψ₁ (P_path t) + ψ₂ (P_path t)) - (ψ₁ P + ψ₂ P)))
      (𝓝[≠] 0) (𝓝 ⟪g₁ + g₂, s⟫_ℝ) := by
  rw [inner_add_left]
  refine (h₁.add h₂).congr fun t ↦ ?_
  ring

/-- Pathwise subtraction rule for scalar difference quotients. -/
theorem tendsto_diff_quot_sub {ψ₁ ψ₂ : Measure 𝒳 → ℝ} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} {g₁ g₂ s : Lp ℝ 2 P}
    (h₁ : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ₁ (P_path t) - ψ₁ P)) (𝓝[≠] 0) (𝓝 ⟪g₁, s⟫_ℝ))
    (h₂ : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ₂ (P_path t) - ψ₂ P)) (𝓝[≠] 0) (𝓝 ⟪g₂, s⟫_ℝ)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((ψ₁ (P_path t) - ψ₂ (P_path t)) - (ψ₁ P - ψ₂ P)))
      (𝓝[≠] 0) (𝓝 ⟪g₁ - g₂, s⟫_ℝ) := by
  rw [inner_sub_left]
  refine (h₁.sub h₂).congr fun t ↦ ?_
  ring

/-- Pathwise scalar multiplication rule for scalar difference quotients. -/
theorem tendsto_diff_quot_const_mul (c : ℝ) {ψ : Measure 𝒳 → ℝ} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} {g s : Lp ℝ 2 P}
    (h : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (P_path t) - ψ P)) (𝓝[≠] 0) (𝓝 ⟪g, s⟫_ℝ)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (c * ψ (P_path t) - c * ψ P))
      (𝓝[≠] 0) (𝓝 ⟪c • g, s⟫_ℝ) := by
  rw [real_inner_smul_left]
  refine (h.const_mul c).congr fun t ↦ ?_
  ring

/-- Pathwise differentiability along `P_path` implies continuity at `t = 0`. -/
theorem tendsto_eval_of_tendsto_diff_quot {ψ : Measure 𝒳 → ℝ} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} {L : ℝ}
    (h : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (P_path t) - ψ P)) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ ψ (P_path t)) (𝓝[≠] 0) (𝓝 (ψ P)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmul : Tendsto (fun t : ℝ ↦ ψ P + t * (t⁻¹ * (ψ (P_path t) - ψ P)))
      (𝓝[≠] 0) (𝓝 (ψ P + 0 * L)) :=
    tendsto_const_nhds.add (ht.mul h)
  rw [zero_mul, add_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have ht_ne : t ≠ 0 := ht0
  field_simp [ht_ne]
  ring

/-- Leibniz rule for pathwise differentiability of a product of scalar functionals:
$T(\psi_1 \psi_2) = \psi_2(P) \cdot T(\psi_1) + \psi_1(P) \cdot T(\psi_2)$. -/
theorem tendsto_diff_quot_mul {ψ₁ ψ₂ : Measure 𝒳 → ℝ} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} {g₁ g₂ s : Lp ℝ 2 P}
    (h₁ : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ₁ (P_path t) - ψ₁ P)) (𝓝[≠] 0) (𝓝 ⟪g₁, s⟫_ℝ))
    (h₂ : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ₂ (P_path t) - ψ₂ P)) (𝓝[≠] 0) (𝓝 ⟪g₂, s⟫_ℝ)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ₁ (P_path t) * ψ₂ (P_path t) - ψ₁ P * ψ₂ P))
      (𝓝[≠] 0) (𝓝 ⟪ψ₂ P • g₁ + ψ₁ P • g₂, s⟫_ℝ) := by
  have hcont₂ := tendsto_eval_of_tendsto_diff_quot h₂
  have h_prod := (h₁.mul hcont₂).add (h₂.const_mul (ψ₁ P))
  have h_lim : ⟪g₁, s⟫_ℝ * ψ₂ P + ψ₁ P * ⟪g₂, s⟫_ℝ = ⟪ψ₂ P • g₁ + ψ₁ P • g₂, s⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  rw [h_lim] at h_prod
  exact h_prod.congr fun t ↦ by ring

/-- Square rule for pathwise differentiability: $T(\psi^2) = 2\psi(P) \cdot T(\psi)$. -/
theorem tendsto_diff_quot_sq {ψ : Measure 𝒳 → ℝ} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} {g s : Lp ℝ 2 P}
    (h : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (P_path t) - ψ P)) (𝓝[≠] 0) (𝓝 ⟪g, s⟫_ℝ)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (P_path t) ^ 2 - ψ P ^ 2))
      (𝓝[≠] 0) (𝓝 ⟪(2 * ψ P) • g, s⟫_ℝ) := by
  have hmul := tendsto_diff_quot_mul h h
  have htwo : ψ P • g + ψ P • g = (2 * ψ P) • g := by
    rw [← two_smul ℝ (ψ P • g), smul_smul]
  rw [htwo] at hmul
  refine hmul.congr fun t ↦ ?_
  ring

end PathwiseDerivativeCalculus

section NonparametricBoundedEIC

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Every bounded measurable observable belongs to $L^p(P)$ for any finite measure $P$. -/
theorem memLp_of_bounded_measurable {P : Measure 𝒳} [IsFiniteMeasure P]
    {f : 𝒳 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) (p : ℝ≥0∞) :
    MemLp f p P :=
  let ⟨C, hC⟩ := hf_bdd
  MemLp.of_bound hf_meas.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

/-- The pointwise product of two bounded measurable observables belongs to $L^p(P)$ for any
finite measure $P$. -/
theorem memLp_mul_of_bounded_measurable {P : Measure 𝒳} [IsFiniteMeasure P]
    {f g : 𝒳 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (p : ℝ≥0∞) :
    MemLp (fun x ↦ f x * g x) p P := by
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cg, hCg⟩ := hg_bdd
  exact memLp_of_bounded_measurable (hf_meas.mul hg_meas)
    ⟨Cf * Cg, fun x ↦ by
      change |f x * g x| ≤ Cf * Cg
      rw [abs_mul]
      exact mul_le_mul (hCf x) (hCg x) (abs_nonneg _) (le_trans (abs_nonneg _) (hCf x))⟩ p

/-- The pointwise square of a bounded measurable observable belongs to $L^p(P)$ for any finite
measure $P$. -/
theorem memLp_sq_of_bounded_measurable {P : Measure 𝒳} [IsFiniteMeasure P]
    {f : 𝒳 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) (p : ℝ≥0∞) :
    MemLp (fun x ↦ f x ^ 2) p P :=
  let ⟨C, hC⟩ := hf_bdd
  memLp_of_bounded_measurable (hf_meas.pow_const 2)
    ⟨C ^ 2, fun x ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2⟩ p

/-- Along any DQM path in `probMeasureModel 𝒳`, the scalar expectation functional
$Q \mapsto \int f\,\mathrm{d}Q$ for bounded measurable $f$ has pathwise derivative
$\langle T_H f, s \rangle_{L^2(P)}$. -/
theorem tendsto_mean_diff_quot_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf_memLp : MemLp f 2 P := memLp_of_bounded_measurable hf_meas hf_bdd 2)
    {P_path : ℝ → Measure 𝒳} {s : Lp ℝ 2 P}
    (hs : HasModelDQMScoreAt (probMeasureModel 𝒳) P_path P s) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((∫ x, f x ∂(P_path t)) - ∫ x, f x ∂P))
      (𝓝[≠] 0) (𝓝 ⟪centerOp P (hf_memLp.toLp f), s⟫_ℝ) := by
  have hcanon := (isCanonicalGradientAt_meanFunctional1 hf_meas hf_bdd hf_memLp).2 P_path s hs
  have h_coord : Tendsto
      (fun t : ℝ ↦ (t⁻¹ • (meanFunctional1 f (P_path t) - meanFunctional1 f P)).ofLp 0)
      (𝓝[≠] 0)
      (𝓝 ((gradientOperator P (semiparametricTangentSpace (probMeasureModel 𝒳) P)
        (fun _ ↦ (zeroMeanL2 P).starProjection (hf_memLp.toLp f))
        ⟨s, mem_semiparametricTangentSpace_of_mem_tangentSet hs.mem_tangentSet⟩).ofLp 0)) :=
    (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).continuous.tendsto _).comp hcanon
  rw [gradientOperator_apply_apply, ← centerOp_eq_starProjection] at h_coord
  refine h_coord.congr fun t ↦ ?_
  simp [meanFunctional1_apply, smul_eq_mul]

/-- Canonical gradient on `probMeasureModel 𝒳` of the mean functional $Q \mapsto \mathbb{E}_Q[X]$
for bounded measurable $X$. -/
theorem scalarCanonicalGradient_mean_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2) :
    scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ ∫ x, X x ∂Q) P =
      centerOp P (hX_memLp.toLp X) := by
  refine scalarCanonicalGradient_eq_of_tendsto ?_ ?_
  · rw [semiparametricTangentSpace_probMeasureModel]
    exact centerOp_mem_zeroMeanL2 P _
  · intro P_path s hs
    exact tendsto_mean_diff_quot_probMeasureModel hX_meas hX_bdd hX_memLp hs

/-- Canonical gradient on `probMeasureModel 𝒳` of the squared mean
$Q \mapsto (\mathbb{E}_Q[X])^2$ (`arxiv.tex:142`): $T(\mu_X^2) = 2 \mu_X (X - \mu_X)$. -/
theorem scalarCanonicalGradient_mean_sq_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2) :
    scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ (∫ x, X x ∂Q) ^ 2) P =
      (2 * ∫ x, X x ∂P) • centerOp P (hX_memLp.toLp X) := by
  refine scalarCanonicalGradient_eq_of_tendsto ?_ ?_
  · rw [semiparametricTangentSpace_probMeasureModel]
    exact Submodule.smul_mem _ _ (centerOp_mem_zeroMeanL2 P _)
  · intro P_path s hs
    exact tendsto_diff_quot_sq (ψ := fun Q ↦ ∫ x, X x ∂Q)
      (tendsto_mean_diff_quot_probMeasureModel hX_meas hX_bdd hX_memLp hs)

/-- Canonical gradient on `probMeasureModel 𝒳` of the second moment
$Q \mapsto \mathbb{E}_Q[X^2]$ (`arxiv.tex:140`): $T(P(X^2)) = X^2 - P(X^2)$. -/
theorem scalarCanonicalGradient_sq_mean_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hX2_memLp : MemLp (fun x ↦ X x ^ 2) 2 P :=
      memLp_sq_of_bounded_measurable hX_meas hX_bdd 2) :
    scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ ∫ x, X x ^ 2 ∂Q) P =
      centerOp P (hX2_memLp.toLp (fun x ↦ X x ^ 2)) := by
  obtain ⟨C, hC⟩ := hX_bdd
  exact scalarCanonicalGradient_mean_probMeasureModel (hX_meas.pow_const 2)
    ⟨C ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2⟩ hX2_memLp

/-- Example ("Variance", `arxiv.tex:133-151`) on `probMeasureModel 𝒳`: the canonical gradient of
$Q \mapsto \mathrm{Var}_Q(X)$ equals $(X^2 - P(X^2)) - 2\mu_X(X - \mu_X)$, which agrees almost
everywhere with $(X - \mu_X)^2 - \mathrm{Var}_P(X)$. -/
theorem scalarCanonicalGradient_var_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2)
    (hX2_memLp : MemLp (fun x ↦ X x ^ 2) 2 P :=
      memLp_sq_of_bounded_measurable hX_meas hX_bdd 2) :
    scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ Var[X; Q]) P =
      centerOp P (hX2_memLp.toLp (fun x ↦ X x ^ 2)) -
        (2 * ∫ x, X x ∂P) • centerOp P (hX_memLp.toLp X) ∧
    (scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ Var[X; Q]) P : 𝒳 → ℝ) =ᵐ[P]
      fun x ↦ (X x - ∫ y, X y ∂P) ^ 2 - Var[X; P] := by
  obtain ⟨C, hC⟩ := hX_bdd
  have hX2_bdd : ∃ C2 : ℝ, ∀ x, |X x ^ 2| ≤ C2 :=
    ⟨C ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2⟩
  let g := centerOp P (hX2_memLp.toLp (fun x ↦ X x ^ 2)) -
    (2 * ∫ x, X x ∂P) • centerOp P (hX_memLp.toLp X)
  have hg_tan : g ∈ semiparametricTangentSpace (probMeasureModel 𝒳) P := by
    rw [semiparametricTangentSpace_probMeasureModel]
    exact (zeroMeanL2 P).sub_mem (centerOp_mem_zeroMeanL2 P _)
      ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _))
  have hgrad : scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ Var[X; Q]) P = g := by
    refine scalarCanonicalGradient_eq_of_tendsto hg_tan fun P_path s hs ↦ ?_
    have h_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        t⁻¹ * (Var[X; P_path t] - Var[X; P]) =
          t⁻¹ * (((∫ x, X x ^ 2 ∂(P_path t)) - (∫ x, X x ∂(P_path t)) ^ 2) -
            ((∫ x, X x ^ 2 ∂P) - (∫ x, X x ∂P) ^ 2)) := by
      filter_upwards [nhdsWithin_le_nhds hs.2.2.1] with t ht_prob
      have : IsProbabilityMeasure (P_path t) := ht_prob
      have hXt : MemLp X 2 (P_path t) := memLp_of_bounded_measurable hX_meas ⟨C, hC⟩ 2
      rw [variance_eq_sub hXt, variance_eq_sub hX_memLp]
      rfl
    have h_sub := tendsto_diff_quot_sub
      (ψ₁ := fun Q ↦ ∫ x, X x ^ 2 ∂Q) (ψ₂ := fun Q ↦ (∫ x, X x ∂Q) ^ 2)
      (tendsto_mean_diff_quot_probMeasureModel (hX_meas.pow_const 2) hX2_bdd hX2_memLp hs)
      (tendsto_diff_quot_sq (ψ := fun Q ↦ ∫ x, X x ∂Q)
        (tendsto_mean_diff_quot_probMeasureModel hX_meas ⟨C, hC⟩ hX_memLp hs))
    exact h_sub.congr' (h_ev.mono fun _ h ↦ h.symm)
  refine ⟨hgrad, ?_⟩
  rw [hgrad]
  have h1 := Lp.coeFn_sub (centerOp P (hX2_memLp.toLp (fun x ↦ X x ^ 2)))
    ((2 * ∫ x, X x ∂P) • centerOp P (hX_memLp.toLp X))
  have h2 := centerOp_ae_eq P (hX2_memLp.toLp (fun x ↦ X x ^ 2))
  have h3 := Lp.coeFn_smul (2 * ∫ x, X x ∂P) (centerOp P (hX_memLp.toLp X))
  have h4 := centerOp_ae_eq P (hX_memLp.toLp X)
  have h_int2 : expFunctional P (hX2_memLp.toLp (fun x ↦ X x ^ 2)) = ∫ y, X y ^ 2 ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hX2_memLp.coeFn_toLp
  have h_int1 : expFunctional P (hX_memLp.toLp X) = ∫ y, X y ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hX_memLp.coeFn_toLp
  have hvar : Var[X; P] = (∫ y, X y ^ 2 ∂P) - (∫ y, X y ∂P) ^ 2 := by
    rw [variance_eq_sub hX_memLp]
    rfl
  filter_upwards [h1, h2, h3, h4, hX2_memLp.coeFn_toLp, hX_memLp.coeFn_toLp]
    with x h1x h2x h3x h4x hX2x hXx
  rw [h1x, Pi.sub_apply, h2x, hX2x, h_int2, h3x, Pi.smul_apply, smul_eq_mul, h4x, hXx, h_int1,
    hvar]
  ring

/-- Canonical gradient on `probMeasureModel 𝒳` of the product of expectations
$Q \mapsto \mathbb{E}_Q[X] \mathbb{E}_Q[Y]$ (`arxiv.tex:224`):
$T(PX \, PY) = (X - PX) PY + PX (Y - PY)$. -/
theorem scalarCanonicalGradient_mul_mean_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2)
    (hY_memLp : MemLp Y 2 P := memLp_of_bounded_measurable hY_meas hY_bdd 2) :
    scalarCanonicalGradient (probMeasureModel 𝒳)
        (fun Q ↦ (∫ x, X x ∂Q) * (∫ x, Y x ∂Q)) P =
      (∫ x, Y x ∂P) • centerOp P (hX_memLp.toLp X) +
        (∫ x, X x ∂P) • centerOp P (hY_memLp.toLp Y) := by
  refine scalarCanonicalGradient_eq_of_tendsto ?_ ?_
  · rw [semiparametricTangentSpace_probMeasureModel]
    exact (zeroMeanL2 P).add_mem
      ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _))
      ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _))
  · intro P_path s hs
    exact tendsto_diff_quot_mul
      (ψ₁ := fun Q ↦ ∫ x, X x ∂Q) (ψ₂ := fun Q ↦ ∫ x, Y x ∂Q)
      (tendsto_mean_diff_quot_probMeasureModel hX_meas hX_bdd hX_memLp hs)
      (tendsto_mean_diff_quot_probMeasureModel hY_meas hY_bdd hY_memLp hs)

/-- Corollary `cor:cov` (`arxiv.tex:228-236`) on `probMeasureModel 𝒳`:
$T(\mathrm{Cov}_P(X, Y)) = (X - \mu_X)(Y - \mu_Y) - \mathrm{Cov}_P(X, Y)$. -/
theorem scalarCanonicalGradient_cov_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2)
    (hY_memLp : MemLp Y 2 P := memLp_of_bounded_measurable hY_meas hY_bdd 2)
    (hXY_memLp : MemLp (fun x ↦ X x * Y x) 2 P :=
      memLp_mul_of_bounded_measurable hX_meas hX_bdd hY_meas hY_bdd 2) :
    scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ cov[X, Y; Q]) P =
      centerOp P (hXY_memLp.toLp (fun x ↦ X x * Y x)) -
        ((∫ x, Y x ∂P) • centerOp P (hX_memLp.toLp X) +
          (∫ x, X x ∂P) • centerOp P (hY_memLp.toLp Y)) ∧
    (scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ cov[X, Y; Q]) P : 𝒳 → ℝ) =ᵐ[P]
      fun x ↦ (X x - ∫ y, X y ∂P) * (Y x - ∫ y, Y y ∂P) - cov[X, Y; P] := by
  obtain ⟨CX, hCX⟩ := hX_bdd
  obtain ⟨CY, hCY⟩ := hY_bdd
  have hXY_bdd : ∃ CXY : ℝ, ∀ x, |X x * Y x| ≤ CXY :=
    ⟨CX * CY, fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul (hCX x) (hCY x) (abs_nonneg _) (le_trans (abs_nonneg _) (hCX x))⟩
  let g := centerOp P (hXY_memLp.toLp (fun x ↦ X x * Y x)) -
    ((∫ x, Y x ∂P) • centerOp P (hX_memLp.toLp X) +
      (∫ x, X x ∂P) • centerOp P (hY_memLp.toLp Y))
  have hg_tan : g ∈ semiparametricTangentSpace (probMeasureModel 𝒳) P := by
    rw [semiparametricTangentSpace_probMeasureModel]
    exact (zeroMeanL2 P).sub_mem (centerOp_mem_zeroMeanL2 P _)
      ((zeroMeanL2 P).add_mem ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _))
        ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _)))
  have hgrad : scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ cov[X, Y; Q]) P = g := by
    refine scalarCanonicalGradient_eq_of_tendsto hg_tan fun P_path s hs ↦ ?_
    have h_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        t⁻¹ * (cov[X, Y; P_path t] - cov[X, Y; P]) =
          t⁻¹ * (((∫ x, X x * Y x ∂(P_path t)) -
              (∫ x, X x ∂(P_path t)) * (∫ x, Y x ∂(P_path t))) -
            ((∫ x, X x * Y x ∂P) - (∫ x, X x ∂P) * (∫ x, Y x ∂P))) := by
      filter_upwards [nhdsWithin_le_nhds hs.2.2.1] with t ht_prob
      have : IsProbabilityMeasure (P_path t) := ht_prob
      have hXt : MemLp X 2 (P_path t) :=
        memLp_of_bounded_measurable hX_meas ⟨CX, hCX⟩ 2
      have hYt : MemLp Y 2 (P_path t) :=
        memLp_of_bounded_measurable hY_meas ⟨CY, hCY⟩ 2
      rw [covariance_eq_sub hXt hYt, covariance_eq_sub hX_memLp hY_memLp]
      rfl
    have h_sub := tendsto_diff_quot_sub
      (ψ₁ := fun Q ↦ ∫ x, X x * Y x ∂Q) (ψ₂ := fun Q ↦ (∫ x, X x ∂Q) * (∫ x, Y x ∂Q))
      (tendsto_mean_diff_quot_probMeasureModel (hX_meas.mul hY_meas) hXY_bdd hXY_memLp hs)
      (tendsto_diff_quot_mul (ψ₁ := fun Q ↦ ∫ x, X x ∂Q) (ψ₂ := fun Q ↦ ∫ x, Y x ∂Q)
        (tendsto_mean_diff_quot_probMeasureModel hX_meas ⟨CX, hCX⟩ hX_memLp hs)
        (tendsto_mean_diff_quot_probMeasureModel hY_meas ⟨CY, hCY⟩ hY_memLp hs))
    exact h_sub.congr' (h_ev.mono fun _ h ↦ h.symm)
  refine ⟨hgrad, ?_⟩
  rw [hgrad]
  have h1 := Lp.coeFn_sub (centerOp P (hXY_memLp.toLp (fun x ↦ X x * Y x)))
    ((∫ x, Y x ∂P) • centerOp P (hX_memLp.toLp X) +
      (∫ x, X x ∂P) • centerOp P (hY_memLp.toLp Y))
  have h2 := centerOp_ae_eq P (hXY_memLp.toLp (fun x ↦ X x * Y x))
  have h3 := Lp.coeFn_add ((∫ x, Y x ∂P) • centerOp P (hX_memLp.toLp X))
    ((∫ x, X x ∂P) • centerOp P (hY_memLp.toLp Y))
  have h4 := Lp.coeFn_smul (∫ x, Y x ∂P) (centerOp P (hX_memLp.toLp X))
  have h5 := Lp.coeFn_smul (∫ x, X x ∂P) (centerOp P (hY_memLp.toLp Y))
  have h6 := centerOp_ae_eq P (hX_memLp.toLp X)
  have h7 := centerOp_ae_eq P (hY_memLp.toLp Y)
  have h_intXY : expFunctional P (hXY_memLp.toLp (fun x ↦ X x * Y x)) = ∫ y, X y * Y y ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hXY_memLp.coeFn_toLp
  have h_intX : expFunctional P (hX_memLp.toLp X) = ∫ y, X y ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hX_memLp.coeFn_toLp
  have h_intY : expFunctional P (hY_memLp.toLp Y) = ∫ y, Y y ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hY_memLp.coeFn_toLp
  have hcov : cov[X, Y; P] = (∫ y, X y * Y y ∂P) - (∫ y, X y ∂P) * (∫ y, Y y ∂P) := by
    rw [covariance_eq_sub hX_memLp hY_memLp]
    rfl
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, hXY_memLp.coeFn_toLp, hX_memLp.coeFn_toLp,
    hY_memLp.coeFn_toLp] with x h1x h2x h3x h4x h5x h6x h7x hXYx hXx hYx
  rw [h1x, Pi.sub_apply, h2x, hXYx, h_intXY, h3x, Pi.add_apply, h4x, h5x, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6x, h7x, hXx, hYx, h_intX, h_intY, hcov]
  ring

end NonparametricBoundedEIC

end Papers.arxiv_2508_09102
