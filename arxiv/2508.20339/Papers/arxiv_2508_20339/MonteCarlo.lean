module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Monte Carlo Transition Density Estimation, Moments, Strong Law, and Variance Errata

Formalizes the forward and backward Monte Carlo transition estimators, sample data matrices,
probabilistic moments, almost-sure convergence, variance-scaling errata, and reference-box
spectral integral separation for `sub1.tex` (`arXiv:2508.20339v1`)
under standard Lean axioms:

1. **Forward and backward Monte Carlo estimators and data matrices**:
   `forwardDensityEst`, `backwardProbEst`, `forwardDataMatrix` ($\mathcal{D}_F$),
   `backwardDataMatrix` ($\mathcal{D}_B$), the $\delta = 1$ specialization
   `backwardProbEst_eq_forwardDensityEst`, and the reference-box partition sum identity
   `sum_forwardDensityEst_eq`.
2. **Pointwise bounds, $L^2$ integrability, unbiasedness, exact variance, and Strong Law**:
   `forwardDensityEst_nonneg`, `backwardProbEst_nonneg`, `forwardDensityEst_le_inv`,
   `backwardProbEst_le_one`, `memLp_forwardDensityEst`, `integrable_forwardDensityEst`,
   `memLp_backwardProbEst`, `integrable_backwardProbEst`, `integral_forwardDensityEst`,
   `integral_backwardProbEst`, `variance_forwardDensityEst`, `variance_backwardProbEst`,
   `variance_forwardDensityEst_density`, `tendsto_forwardDensityEst_ae`, and
   `tendsto_backwardProbEst_ae`.
3. **Intended-domain i.i.d. witness and variance/standard-deviation errata**:
   `exists_iid_forwardDensityEst_model`, `erratum_paper_variance_formula_neg`, and
   `erratum_var_vs_stdDev_scaling`.
4. **Reference-box spectral expansion integral separation**:
   `setIntegral_spectral_expansion_box` and `re_setIntegral_spectral_expansion_box`.

## Source correspondence

Anchored to `sub1.tex` (`arXiv:2508.20339v1`):

- Step 2 forward and backward density/probability estimation (`\label{step 2}`, lines 224–255)
  and Step 3 Footnote 4 reference-box sum (lines 264–266): `forwardDensityEst`,
  `backwardProbEst`, `forwardDataMatrix`, `backwardDataMatrix`, `sum_forwardDensityEst_eq`,
  `integral_forwardDensityEst`, `integral_backwardProbEst`, `variance_forwardDensityEst`,
  `variance_backwardProbEst`, `tendsto_forwardDensityEst_ae`, `tendsto_backwardProbEst_ae`, and
  `exists_iid_forwardDensityEst_model`.
- Step 2 and Step 4 reference-box spectral integral separation (lines 248–249;
  `\label{eq: ml : backward approx 1}`, lines 383–396): `setIntegral_spectral_expansion_box` and
  `re_setIntegral_spectral_expansion_box`.
- Section 4 Monte Carlo normal approximation (lines 552–563):
  `variance_forwardDensityEst_density`, `erratum_paper_variance_formula_neg`, and
  `erratum_var_vs_stdDev_scaling`.

## Formalization Notes

Two statement discrepancies in `sub1.tex` (`arXiv:2508.20339v1`,
Section 4, lines 558–562):

1. Line 558 states that $\tilde{\rho}_{f,i}(t_j) = (K \delta_i)^{-1} B(K, \rho_{f,i}(t_j)\delta_i)$
   has variance $\rho_{f,i}(t_j)(1 - \rho_{f,i}(t_j)) / (K \delta_i)$. The exact variance of
   $(K \delta)^{-1} \mathrm{Binomial}(K, \rho \delta)$ is $\rho(1 - \rho \delta) / (K \delta)$
   (`variance_forwardDensityEst_density`). Because $\rho$ is a probability density rather than a
   probability, $\rho > 1$ is admissible whenever $\rho \delta \le 1$: for $\rho = 2$,
   $\delta = 1/4$, $K = 10$ ($p = \rho \delta = 1/2 \in [0, 1]$), the expression in line 558
   evaluates to $-4/5 < 0$, whereas the true variance is $2/5 > 0$
   (`erratum_paper_variance_formula_neg`).
2. Lines 558–562 take the Gaussian noise multiplier $D_{jj}$ in $\mathscr{Y}_m = D \varepsilon$
   (with $\varepsilon_j \sim \mathcal{N}(0, 1)$) to be the variance scale rather than the standard
   deviation $\sqrt{\mathrm{Var}(\tilde{\rho}_{f,i}(t_j))}$. Since
   $\mathrm{Var}(d\,\varepsilon) = d^2$ for $\varepsilon \sim \mathcal{N}(0, 1)$, matching
   variance $d = \rho(1 - \rho\delta)/(K\delta)$ requires multiplier $\sqrt{d}$ rather than $d$
   (`erratum_var_vs_stdDev_scaling`).
-/

public section

open scoped ProbabilityTheory

namespace Papers.arxiv_2508_20339

section EstimatorsAndDataMatrices

/-- Forward Monte Carlo transition density estimator at time `t` on bin `B₀` of volume `δ`
from `K` realizations `X r`:
$\tilde{\rho}_f(t) = (K \delta)^{-1} \sum_{r = 0}^{K - 1} \mathbf{1}_{B_0}(X_r(t))$. -/
noncomputable def forwardDensityEst {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B₀ : Set E) (δ : ℝ)
    (K : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ((K : ℝ) * δ)⁻¹ * ∑ r ∈ Finset.range K, B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω)

/-- Definitional function equality for `forwardDensityEst`. -/
lemma forwardDensityEst_def {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B₀ : Set E) (δ : ℝ) (K : ℕ)
    (t : ℝ) :
    forwardDensityEst X B₀ δ K t = fun ω ↦
      ((K : ℝ) * δ)⁻¹ * ∑ r ∈ Finset.range K, B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω) := by
  rfl

/-- Pointwise evaluation of `forwardDensityEst`. -/
@[simp, grind =]
lemma forwardDensityEst_apply {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B₀ : Set E) (δ : ℝ) (K : ℕ)
    (t : ℝ) (ω : Ω) :
    forwardDensityEst X B₀ δ K t ω =
      ((K : ℝ) * δ)⁻¹ * ∑ r ∈ Finset.range K, B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω) := by
  rfl

/-- Backward Monte Carlo transition probability estimator at time `t` into reference box `B`
from `K` realizations `X r`:
$\tilde{\rho}_b(t) = K^{-1} \sum_{r = 0}^{K - 1} \mathbf{1}_{B}(X_r(t))$. -/
noncomputable def backwardProbEst {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B : Set E) (K : ℕ)
    (t : ℝ) (ω : Ω) : ℝ :=
  (K : ℝ)⁻¹ * ∑ r ∈ Finset.range K, B.indicator (fun _ ↦ (1 : ℝ)) (X r t ω)

/-- Definitional function equality for `backwardProbEst`. -/
lemma backwardProbEst_def {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B : Set E) (K : ℕ) (t : ℝ) :
    backwardProbEst X B K t = fun ω ↦
      (K : ℝ)⁻¹ * ∑ r ∈ Finset.range K, B.indicator (fun _ ↦ (1 : ℝ)) (X r t ω) := by
  rfl

/-- Pointwise evaluation of `backwardProbEst`. -/
@[simp, grind =]
lemma backwardProbEst_apply {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B : Set E) (K : ℕ) (t : ℝ)
    (ω : Ω) :
    backwardProbEst X B K t ω =
      (K : ℝ)⁻¹ * ∑ r ∈ Finset.range K, B.indicator (fun _ ↦ (1 : ℝ)) (X r t ω) := by
  rfl

/-- Expresses `backwardProbEst` as the unit-volume specialization `δ = 1` of
`forwardDensityEst`. -/
lemma backwardProbEst_eq_forwardDensityEst {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B : Set E)
    (K : ℕ) (t : ℝ) :
    backwardProbEst X B K t = forwardDensityEst X B 1 K t := by
  ext ω
  simp [backwardProbEst_apply, forwardDensityEst_apply]

/-- Forward Monte Carlo data matrix $\mathcal{D}_F \in \mathbb{R}^{N_t \times N_x}$ recording
the estimated transition densities across sample times `ts` and collocation bins `bins`. -/
noncomputable def forwardDataMatrix {Ω E : Type*} {N_t N_x : ℕ}
    (X : ℕ → ℝ → Ω → E) (bins : Fin N_x → Set E) (δ : Fin N_x → ℝ) (K : ℕ)
    (ts : Fin N_t → ℝ) (ω : Ω) : Matrix (Fin N_t) (Fin N_x) ℝ :=
  Matrix.of fun k i ↦ forwardDensityEst X (bins i) (δ i) K (ts k) ω

/-- Definitional characterization of `forwardDataMatrix`. -/
lemma forwardDataMatrix_def {Ω E : Type*} {N_t N_x : ℕ}
    (X : ℕ → ℝ → Ω → E) (bins : Fin N_x → Set E) (δ : Fin N_x → ℝ) (K : ℕ)
    (ts : Fin N_t → ℝ) (ω : Ω) :
    forwardDataMatrix X bins δ K ts ω =
      Matrix.of fun k i ↦ forwardDensityEst X (bins i) (δ i) K (ts k) ω := by
  rfl

/-- Matrix entry evaluation of `forwardDataMatrix` at time index `k` and bin index `i`. -/
@[simp, grind =]
lemma forwardDataMatrix_apply {Ω E : Type*} {N_t N_x : ℕ}
    (X : ℕ → ℝ → Ω → E) (bins : Fin N_x → Set E) (δ : Fin N_x → ℝ) (K : ℕ)
    (ts : Fin N_t → ℝ) (ω : Ω) (k : Fin N_t) (i : Fin N_x) :
    forwardDataMatrix X bins δ K ts ω k i =
      forwardDensityEst X (bins i) (δ i) K (ts k) ω := by
  rfl

/-- Backward Monte Carlo data matrix $\mathcal{D}_B \in \mathbb{R}^{N_t \times N_x}$ recording
the estimated transition probabilities into reference box `B` across sample times `ts` and
initial-condition ensembles `X i`. -/
noncomputable def backwardDataMatrix {Ω E : Type*} {N_t N_x : ℕ}
    (X : Fin N_x → ℕ → ℝ → Ω → E) (B : Set E) (K : ℕ)
    (ts : Fin N_t → ℝ) (ω : Ω) : Matrix (Fin N_t) (Fin N_x) ℝ :=
  Matrix.of fun k i ↦ backwardProbEst (X i) B K (ts k) ω

/-- Definitional characterization of `backwardDataMatrix`. -/
lemma backwardDataMatrix_def {Ω E : Type*} {N_t N_x : ℕ}
    (X : Fin N_x → ℕ → ℝ → Ω → E) (B : Set E) (K : ℕ)
    (ts : Fin N_t → ℝ) (ω : Ω) :
    backwardDataMatrix X B K ts ω =
      Matrix.of fun k i ↦ backwardProbEst (X i) B K (ts k) ω := by
  rfl

/-- Matrix entry evaluation of `backwardDataMatrix` at time index `k` and collocation index `i`. -/
@[simp, grind =]
lemma backwardDataMatrix_apply {Ω E : Type*} {N_t N_x : ℕ}
    (X : Fin N_x → ℕ → ℝ → Ω → E) (B : Set E) (K : ℕ)
    (ts : Fin N_t → ℝ) (ω : Ω) (k : Fin N_t) (i : Fin N_x) :
    backwardDataMatrix X B K ts ω k i =
      backwardProbEst (X i) B K (ts k) ω := by
  rfl

/-- **Reference-box partition sum identity**: when pairwise disjoint bins `bins i` (`i ∈ s`) of
common volume `δ` partition a reference box `B_ref`, summing `forwardDensityEst` across `i ∈ s`
recovers `δ⁻¹ * backwardProbEst X B_ref K t ω`. -/
theorem sum_forwardDensityEst_eq {Ω E ι : Type*} (X : ℕ → ℝ → Ω → E) (s : Finset ι)
    (bins : ι → Set E) {B_ref : Set E} (hdisj : (s : Set ι).PairwiseDisjoint bins)
    (hpart : (⋃ i ∈ s, bins i) = B_ref) (δ : ℝ) (K : ℕ) (t : ℝ) (ω : Ω) :
    ∑ i ∈ s, forwardDensityEst X (bins i) δ K t ω =
      δ⁻¹ * backwardProbEst X B_ref K t ω := by
  classical
  have hind : ∀ y : E,
      ∑ i ∈ s, (bins i).indicator (fun _ ↦ (1 : ℝ)) y =
        B_ref.indicator (fun _ ↦ (1 : ℝ)) y := by
    intro y
    rw [← hpart]
    by_cases hy : y ∈ ⋃ i ∈ s, bins i
    · rcases Set.mem_iUnion₂.mp hy with ⟨i₀, hi₀s, hyi₀⟩
      rw [Set.indicator_of_mem hy, Finset.sum_eq_single i₀]
      · exact Set.indicator_of_mem hyi₀ _
      · intro j hjs hji₀
        have hyj : y ∉ bins j := Set.disjoint_right.mp (hdisj hjs hi₀s hji₀) hyi₀
        simp [hyj]
      · intro hi₀_not
        exact absurd hi₀s hi₀_not
    · rw [Set.indicator_of_notMem hy]
      refine Finset.sum_eq_zero fun i his ↦ ?_
      have hyi : y ∉ bins i := fun h ↦ hy (Set.mem_biUnion his h)
      simp [hyi]
  simp only [forwardDensityEst_apply, backwardProbEst_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hind]
  rw [mul_inv_rev, mul_assoc]

end EstimatorsAndDataMatrices

section BoundsMomentsAndSLLN

/-- Nonnegativity of `forwardDensityEst` for `0 ≤ δ`. -/
theorem forwardDensityEst_nonneg {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B₀ : Set E) {δ : ℝ}
    (hδ : 0 ≤ δ) (K : ℕ) (t : ℝ) (ω : Ω) :
    0 ≤ forwardDensityEst X B₀ δ K t ω := by
  rw [forwardDensityEst_apply]
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg K) hδ)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Nonnegativity of `backwardProbEst`. -/
theorem backwardProbEst_nonneg {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B : Set E) (K : ℕ) (t : ℝ)
    (ω : Ω) :
    0 ≤ backwardProbEst X B K t ω := by
  have h := congrFun (backwardProbEst_eq_forwardDensityEst X B K t) ω
  rw [h]
  exact forwardDensityEst_nonneg X B zero_le_one K t ω

/-- Upper bound `forwardDensityEst X B₀ δ K t ω ≤ δ⁻¹` whenever `0 ≤ δ`. -/
theorem forwardDensityEst_le_inv {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B₀ : Set E) {δ : ℝ}
    (hδ : 0 ≤ δ) (K : ℕ) (t : ℝ) (ω : Ω) :
    forwardDensityEst X B₀ δ K t ω ≤ δ⁻¹ := by
  rw [forwardDensityEst_apply]
  by_cases hK : K = 0
  · subst hK
    simp [inv_nonneg.mpr hδ]
  · by_cases hδ0 : δ = 0
    · subst hδ0
      simp
    · have hsum :
          ∑ r ∈ Finset.range K, B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω) ≤ (K : ℝ) := by
        calc ∑ r ∈ Finset.range K, B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω)
            ≤ ∑ _r ∈ Finset.range K, (1 : ℝ) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              by_cases hr : X r t ω ∈ B₀ <;> simp [hr]
          _ = (K : ℝ) := by simp
      have hpos : 0 ≤ ((K : ℝ) * δ)⁻¹ := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg K) hδ)
      have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
      calc ((K : ℝ) * δ)⁻¹ * ∑ r ∈ Finset.range K, B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω)
          ≤ ((K : ℝ) * δ)⁻¹ * (K : ℝ) := mul_le_mul_of_nonneg_left hsum hpos
        _ = δ⁻¹ := by field_simp [hKne, hδ0]

/-- Upper bound `backwardProbEst X B K t ω ≤ 1`. -/
theorem backwardProbEst_le_one {Ω E : Type*} (X : ℕ → ℝ → Ω → E) (B : Set E) (K : ℕ) (t : ℝ)
    (ω : Ω) :
    backwardProbEst X B K t ω ≤ 1 := by
  have h := congrFun (backwardProbEst_eq_forwardDensityEst X B K t) ω
  rw [h]
  simpa using forwardDensityEst_le_inv X B zero_le_one K t ω

private lemma cellIndicator_eq_preimage {Ω E : Type*} (Z : Ω → E) (B : Set E) :
    (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω)) = (Z ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases h : Z ω ∈ B <;> simp [h]

private lemma memLp_cellIndicator {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {Z : Ω → E} {B : Set E} (hB : MeasurableSet B) (hZ : Measurable Z) :
    MeasureTheory.MemLp (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω)) 2 μ := by
  rw [cellIndicator_eq_preimage]
  exact (MeasureTheory.memLp_const (1 : ℝ)).indicator (hZ hB).nullMeasurableSet

private lemma integral_cellIndicator {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : MeasureTheory.Measure Ω} {Z : Ω → E} {B : Set E}
    (hB : MeasurableSet B) (hZ : Measurable Z) :
    ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (Z ω) ∂μ = μ.real (Z ⁻¹' B) := by
  rw [cellIndicator_eq_preimage, MeasureTheory.integral_indicator_const (1 : ℝ) (hZ hB),
    smul_eq_mul, mul_one]

private lemma variance_cellIndicator {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Z : Ω → E} {B : Set E} (hB : MeasurableSet B) (hZ : Measurable Z) :
    ProbabilityTheory.variance (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω)) μ =
      μ.real (Z ⁻¹' B) * (1 - μ.real (Z ⁻¹' B)) := by
  have hmem : MeasureTheory.MemLp (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω)) 2 μ :=
    memLp_cellIndicator hB hZ
  rw [ProbabilityTheory.variance_eq_sub hmem]
  have hsq : (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω)) ^ 2 =
      fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω) := by
    ext ω
    by_cases h : Z ω ∈ B <;> simp [h]
  rw [hsq, integral_cellIndicator hB hZ]
  ring

private lemma map_cellIndicator_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Z₁ Z₂ : Ω → E} {B : Set E}
    (hB : MeasurableSet B) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (heq : μ.real (Z₁ ⁻¹' B) = μ.real (Z₂ ⁻¹' B)) :
    μ.map (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z₁ ω)) =
      μ.map (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z₂ ω)) := by
  classical
  have hmeas_eq : μ (Z₁ ⁻¹' B) = μ (Z₂ ⁻¹' B) := by
    rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ (Z₁ ⁻¹' B)),
      ← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ (Z₂ ⁻¹' B))]
    exact congrArg ENNReal.ofReal heq
  have hZm₁ : Measurable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z₁ ω)) :=
    (measurable_const.indicator hB).comp hZ₁
  have hZm₂ : Measurable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z₂ ω)) :=
    (measurable_const.indicator hB).comp hZ₂
  ext s hs
  rw [MeasureTheory.Measure.map_apply hZm₁ hs, MeasureTheory.Measure.map_apply hZm₂ hs]
  have hpre : ∀ (Z : Ω → E),
      (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω)) ⁻¹' s =
        if (0 : ℝ) ∈ s then
          if (1 : ℝ) ∈ s then Set.univ else (Z ⁻¹' B)ᶜ
        else
          if (1 : ℝ) ∈ s then Z ⁻¹' B else ∅ := by
    intro Z
    ext ω
    by_cases hZ : Z ω ∈ B <;> by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
      simp [hZ, h0, h1]
  rw [hpre Z₁, hpre Z₂]
  split_ifs with h0 h1
  · rfl
  · rw [MeasureTheory.measure_compl (hZ₁ hB) (MeasureTheory.measure_ne_top μ _),
      MeasureTheory.measure_compl (hZ₂ hB) (MeasureTheory.measure_ne_top μ _), hmeas_eq]
  · exact hmeas_eq
  · rfl

section ProbabilityMoments

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]

/-- `forwardDensityEst` belongs to $L^2(\mu)$ when `B₀` is measurable and each trajectory
evaluation `X r t` is measurable. -/
theorem memLp_forwardDensityEst {X : ℕ → ℝ → Ω → E} {B₀ : Set E}
    (hB₀ : MeasurableSet B₀) {t : ℝ} (hX : ∀ r, Measurable (X r t)) (δ : ℝ) (K : ℕ) :
    MeasureTheory.MemLp (forwardDensityEst X B₀ δ K t) 2 μ := by
  have hfun : forwardDensityEst X B₀ δ K t =
      (((K : ℝ) * δ)⁻¹) •
        ∑ r ∈ Finset.range K, (fun ω ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω)) := by
    ext ω
    simp [forwardDensityEst_apply]
  rw [hfun]
  refine MeasureTheory.MemLp.const_smul ?_ _
  exact MeasureTheory.memLp_finsetSum' _ fun r _ ↦ memLp_cellIndicator hB₀ (hX r)

/-- `forwardDensityEst` is Bochner integrable when `B₀` is measurable and each trajectory
evaluation `X r t` is measurable. -/
theorem integrable_forwardDensityEst {X : ℕ → ℝ → Ω → E} {B₀ : Set E}
    (hB₀ : MeasurableSet B₀) {t : ℝ} (hX : ∀ r, Measurable (X r t)) (δ : ℝ) (K : ℕ) :
    MeasureTheory.Integrable (forwardDensityEst X B₀ δ K t) μ :=
  (memLp_forwardDensityEst hB₀ hX δ K).integrable one_le_two

/-- `backwardProbEst` belongs to $L^2(\mu)$ when `B` is measurable and each trajectory
evaluation `X r t` is measurable. -/
theorem memLp_backwardProbEst {X : ℕ → ℝ → Ω → E} {B : Set E}
    (hB : MeasurableSet B) {t : ℝ} (hX : ∀ r, Measurable (X r t)) (K : ℕ) :
    MeasureTheory.MemLp (backwardProbEst X B K t) 2 μ := by
  rw [backwardProbEst_eq_forwardDensityEst]
  exact memLp_forwardDensityEst hB hX 1 K

/-- `backwardProbEst` is Bochner integrable when `B` is measurable and each trajectory
evaluation `X r t` is measurable. -/
theorem integrable_backwardProbEst {X : ℕ → ℝ → Ω → E} {B : Set E}
    (hB : MeasurableSet B) {t : ℝ} (hX : ∀ r, Measurable (X r t)) (K : ℕ) :
    MeasureTheory.Integrable (backwardProbEst X B K t) μ :=
  (memLp_backwardProbEst hB hX K).integrable one_le_two

/-- **Unbiasedness of `forwardDensityEst`**: if each trajectory hits `B₀` at time `t` with
probability `p`, then for `0 < K` and `0 < δ`, $\mathbb{E}[\tilde{\rho}_f(t)] = p / \delta$. -/
theorem integral_forwardDensityEst {X : ℕ → ℝ → Ω → E} {B₀ : Set E} {p δ : ℝ} {K : ℕ} {t : ℝ}
    (hB₀ : MeasurableSet B₀) (hX : ∀ r, Measurable (X r t))
    (hprob : ∀ r, μ.real (X r t ⁻¹' B₀) = p) (hK : 0 < K) (hδ : 0 < δ) :
    ∫ ω, forwardDensityEst X B₀ δ K t ω ∂μ = p / δ := by
  simp_rw [forwardDensityEst_apply]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun r _ ↦
      (memLp_cellIndicator hB₀ (hX r)).integrable one_le_two]
  have hsum :
      ∑ r ∈ Finset.range K, ∫ ω, B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω) ∂μ = (K : ℝ) * p := by
    calc ∑ r ∈ Finset.range K, ∫ ω, B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω) ∂μ
        = ∑ _r ∈ Finset.range K, p :=
          Finset.sum_congr rfl fun r _ ↦ by rw [integral_cellIndicator hB₀ (hX r), hprob r]
      _ = (K : ℝ) * p := by simp
  rw [hsum]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hKne, hδ.ne']

/-- **Unbiasedness of `backwardProbEst`**: if each trajectory hits `B` at time `t` with
probability `q`, then for `0 < K`, $\mathbb{E}[\tilde{\rho}_b(t)] = q$. -/
theorem integral_backwardProbEst {X : ℕ → ℝ → Ω → E} {B : Set E} {q : ℝ} {K : ℕ} {t : ℝ}
    (hB : MeasurableSet B) (hX : ∀ r, Measurable (X r t))
    (hprob : ∀ r, μ.real (X r t ⁻¹' B) = q) (hK : 0 < K) :
    ∫ ω, backwardProbEst X B K t ω ∂μ = q := by
  have hfun : ∀ ω, backwardProbEst X B K t ω = forwardDensityEst X B 1 K t ω :=
    congrFun (backwardProbEst_eq_forwardDensityEst X B K t)
  simp_rw [hfun]
  simpa using integral_forwardDensityEst hB hX hprob hK one_pos

/-- **Exact variance of `forwardDensityEst`** under mutually independent trajectories with common
hitting probability `p`: for `0 < K` and `0 < δ`,
$\mathrm{Var}(\tilde{\rho}_f(t)) = p(1 - p) / (K \delta^2)$. -/
theorem variance_forwardDensityEst {X : ℕ → ℝ → Ω → E} {B₀ : Set E} {p δ : ℝ} {K : ℕ} {t : ℝ}
    (hB₀ : MeasurableSet B₀) (hX : ∀ r, Measurable (X r t))
    (hIndep : ProbabilityTheory.iIndepFun (fun r ↦ X r t) μ)
    (hprob : ∀ r, μ.real (X r t ⁻¹' B₀) = p) (hK : 0 < K) (hδ : 0 < δ) :
    ProbabilityTheory.variance (forwardDensityEst X B₀ δ K t) μ =
      p * (1 - p) / ((K : ℝ) * δ ^ 2) := by
  have hfun : forwardDensityEst X B₀ δ K t =
      fun ω ↦ ((K : ℝ) * δ)⁻¹ *
        (∑ r ∈ Finset.range K, fun ω ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω)) ω := by
    ext ω
    simp [forwardDensityEst_apply]
  rw [hfun, ProbabilityTheory.variance_const_mul]
  have hpair : Set.Pairwise (Finset.range K : Set ℕ) fun i j ↦
      (fun ω ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) (X i t ω)) ⟂ᵢ[μ]
        (fun ω ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) (X j t ω)) := by
    intro i _ j _ hij
    exact (hIndep.indepFun hij).comp (measurable_const.indicator hB₀)
      (measurable_const.indicator hB₀)
  rw [ProbabilityTheory.IndepFun.variance_sum (fun r _ ↦ memLp_cellIndicator hB₀ (hX r)) hpair]
  have hsum :
      ∑ r ∈ Finset.range K,
        ProbabilityTheory.variance (fun ω ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω)) μ =
      (K : ℝ) * (p * (1 - p)) := by
    calc ∑ r ∈ Finset.range K,
            ProbabilityTheory.variance (fun ω ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω)) μ
        = ∑ _r ∈ Finset.range K, (p * (1 - p)) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [variance_cellIndicator hB₀ (hX r), hprob r]
      _ = (K : ℝ) * (p * (1 - p)) := by simp
  rw [hsum]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hKne, hδ.ne']

/-- **Exact variance of `backwardProbEst`** under mutually independent trajectories with common
hitting probability `q`: for `0 < K`, $\mathrm{Var}(\tilde{\rho}_b(t)) = q(1 - q) / K$. -/
theorem variance_backwardProbEst {X : ℕ → ℝ → Ω → E} {B : Set E} {q : ℝ} {K : ℕ} {t : ℝ}
    (hB : MeasurableSet B) (hX : ∀ r, Measurable (X r t))
    (hIndep : ProbabilityTheory.iIndepFun (fun r ↦ X r t) μ)
    (hprob : ∀ r, μ.real (X r t ⁻¹' B) = q) (hK : 0 < K) :
    ProbabilityTheory.variance (backwardProbEst X B K t) μ = q * (1 - q) / (K : ℝ) := by
  rw [backwardProbEst_eq_forwardDensityEst X B K t,
    variance_forwardDensityEst hB hX hIndep hprob hK one_pos]
  simp

/-- **Density-parameterized variance of `forwardDensityEst`**: when `p = ρ * δ` with `0 < δ` and
`0 < K`, $\mathrm{Var}(\tilde{\rho}_f(t)) = \rho(1 - \rho \delta) / (K \delta)$. -/
theorem variance_forwardDensityEst_density {X : ℕ → ℝ → Ω → E} {B₀ : Set E}
    {p ρ δ : ℝ} {K : ℕ} {t : ℝ} (hB₀ : MeasurableSet B₀)
    (hX : ∀ r, Measurable (X r t))
    (hIndep : ProbabilityTheory.iIndepFun (fun r ↦ X r t) μ)
    (hprob : ∀ r, μ.real (X r t ⁻¹' B₀) = p) (hp : p = ρ * δ)
    (hK : 0 < K) (hδ : 0 < δ) :
    ProbabilityTheory.variance (forwardDensityEst X B₀ δ K t) μ =
      ρ * (1 - ρ * δ) / ((K : ℝ) * δ) := by
  rw [variance_forwardDensityEst hB₀ hX hIndep hprob hK hδ, hp]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hKne, hδ.ne']

/-- **Strong Law of Large Numbers for `forwardDensityEst`**: if the trajectories `X r t` are
mutually independent with common hitting probability `p` on `B₀`, then for `0 < δ`,
`forwardDensityEst X B₀ δ K t ω → p / δ` almost surely as `K → ∞`. -/
theorem tendsto_forwardDensityEst_ae {X : ℕ → ℝ → Ω → E} {B₀ : Set E} {p δ : ℝ} {t : ℝ}
    (hB₀ : MeasurableSet B₀) (hX : ∀ r, Measurable (X r t))
    (hIndep : ProbabilityTheory.iIndepFun (fun r ↦ X r t) μ)
    (hprob : ∀ r, μ.real (X r t ⁻¹' B₀) = p) (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun K ↦ forwardDensityEst X B₀ δ K t ω)
      Filter.atTop (nhds (p / δ)) := by
  let Y : ℕ → Ω → ℝ := fun r ω ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) (X r t ω)
  have hint : MeasureTheory.Integrable (Y 0) μ :=
    (memLp_cellIndicator hB₀ (hX 0)).integrable one_le_two
  have hpair : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) Y) := fun i j hij ↦
    (hIndep.indepFun hij).comp (measurable_const.indicator hB₀) (measurable_const.indicator hB₀)
  have hident : ∀ r, ProbabilityTheory.IdentDistrib (Y r) (Y 0) μ μ := fun r ↦
    { aemeasurable_fst := ((measurable_const.indicator hB₀).comp (hX r)).aemeasurable
      aemeasurable_snd := ((measurable_const.indicator hB₀).comp (hX 0)).aemeasurable
      map_eq := map_cellIndicator_eq hB₀ (hX r) (hX 0) ((hprob r).trans (hprob 0).symm) }
  have hslln := ProbabilityTheory.strong_law_ae_real Y hint hpair hident
  have hmean : ∫ ω, Y 0 ω ∂μ = p := by
    rw [integral_cellIndicator hB₀ (hX 0), hprob 0]
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  have hdiv := hω.div_const δ
  refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
  simp only [forwardDensityEst_apply, Y]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hKne, hδ.ne']

/-- **Strong Law of Large Numbers for `backwardProbEst`**: if the trajectories `X r t` are
mutually independent with common hitting probability `q` on `B`, then
`backwardProbEst X B K t ω → q` almost surely as `K → ∞`. -/
theorem tendsto_backwardProbEst_ae {X : ℕ → ℝ → Ω → E} {B : Set E} {q : ℝ} {t : ℝ}
    (hB : MeasurableSet B) (hX : ∀ r, Measurable (X r t))
    (hIndep : ProbabilityTheory.iIndepFun (fun r ↦ X r t) μ)
    (hprob : ∀ r, μ.real (X r t ⁻¹' B) = q) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun K ↦ backwardProbEst X B K t ω)
      Filter.atTop (nhds q) := by
  have hfun : ∀ K ω, backwardProbEst X B K t ω = forwardDensityEst X B 1 K t ω :=
    fun K ↦ congrFun (backwardProbEst_eq_forwardDensityEst X B K t)
  simp_rw [hfun]
  simpa using tendsto_forwardDensityEst_ae hB hX hIndep hprob one_pos

end ProbabilityMoments

end BoundsMomentsAndSLLN

section WitnessAndErrata

/-- **Concrete nontrivial i.i.d. witness on `ℕ → EuclideanSpace ℝ (Fin (m + 1))`**:
for any bin volume `0 < δ` and hitting probability `p ∈ [0, 1]`, there exist a nondegenerate
axis-aligned box `B₀ ⊆ EuclideanSpace ℝ (Fin (m + 1))` of exact Lebesgue volume
`ENNReal.ofReal δ`, a probability measure `μ` on `ℕ → EuclideanSpace ℝ (Fin (m + 1))`, and i.i.d.
coordinate trajectories `X r t ω = ω r` hitting `B₀` with exact probability `p`. -/
theorem exists_iid_forwardDensityEst_model (m : ℕ) {δ p : ℝ} (hδ : 0 < δ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (μ : MeasureTheory.Measure (ℕ → EuclideanSpace ℝ (Fin (m + 1))))
      (X : ℕ → ℝ → (ℕ → EuclideanSpace ℝ (Fin (m + 1))) → EuclideanSpace ℝ (Fin (m + 1)))
      (B₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      (∃ a b : Fin (m + 1) → ℝ, (∀ k, a k < b k) ∧ B₀ = {x | ∀ k, a k ≤ x k ∧ x k ≤ b k}) ∧
      MeasurableSet B₀ ∧
      MeasureTheory.volume B₀ = ENNReal.ofReal δ ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ r t, Measurable (X r t)) ∧
      (∀ t, ProbabilityTheory.iIndepFun (fun r ↦ X r t) μ) ∧
      (∀ r t, μ.real (X r t ⁻¹' B₀) = p) := by
  let a : Fin (m + 1) → ℝ := fun _ ↦ 0
  let b : Fin (m + 1) → ℝ := fun k ↦ if k.1 = 0 then δ else 1
  let B₀ : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | ∀ k, a k ≤ x k ∧ x k ≤ b k}
  have hab : ∀ k, a k < b k := fun k ↦ by
    dsimp only [a, b]
    split_ifs
    · exact hδ
    · exact zero_lt_one
  have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin (m + 1)) → Fin (m + 1) → ℝ) ⁻¹'
      (Set.univ.pi fun k ↦ Set.Icc (a k) (b k)) = B₀ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred, B₀]
  have hB₀ : MeasurableSet B₀ := by
    rw [← hpre]
    exact (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.measurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have hvol : MeasureTheory.volume B₀ = ENNReal.ofReal δ := by
    rw [← hpre,
      (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    have hprod : (∏ k : Fin (m + 1), MeasureTheory.volume (Set.Icc (a k) (b k))) =
        ∏ k : Fin (m + 1), ENNReal.ofReal (b k - a k) :=
      Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ sub_nonneg.mpr (hab k).le]
    congr 1
    rw [Fin.prod_univ_succ]
    simp [a, b]
  let x₀ : EuclideanSpace ℝ (Fin (m + 1)) := 0
  let y₀ : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun _ ↦ δ + 1)
  have hx₀ : x₀ ∈ B₀ := fun k ↦ ⟨le_rfl, (hab k).le⟩
  have hy₀ : y₀ ∉ B₀ := by
    intro hy
    have h0 := (hy 0).2
    have hy0_eval : y₀ 0 = δ + 1 := rfl
    have hb0 : b 0 = δ := by simp [b]
    rw [hy0_eval, hb0] at h0
    linarith
  let pI : Set.Icc (0 : ℝ) 1 := ⟨p, hp0, hp1⟩
  let μStep : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
    ProbabilityTheory.bernoulliMeasure x₀ y₀ pI
  let μ : MeasureTheory.Measure (ℕ → EuclideanSpace ℝ (Fin (m + 1))) :=
    MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ μStep
  let X : ℕ → ℝ → (ℕ → EuclideanSpace ℝ (Fin (m + 1))) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun r _ ω ↦ ω r
  refine ⟨μ, X, B₀, ⟨a, b, hab, rfl⟩, hB₀, hvol, inferInstance,
    fun r _ ↦ measurable_pi_apply r,
    fun _ ↦ ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id), ?_⟩
  intro r _
  have hmap : μ.map (fun ω : ℕ → EuclideanSpace ℝ (Fin (m + 1)) ↦ ω r) = μStep :=
    MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ μStep) r
  have hmeas : μ (X r 0 ⁻¹' B₀) = μStep B₀ := by
    rw [← MeasureTheory.Measure.map_apply (measurable_pi_apply r) hB₀, hmap]
  change μ.real (X r 0 ⁻¹' B₀) = p
  rw [MeasureTheory.measureReal_def, hmeas, ← MeasureTheory.measureReal_def]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem pI hB₀ hx₀ hy₀

/-- **Erratum counterexample (missing `δ` in binomial density variance)**:
for density `ρ = 2`, bin volume `δ = 1 / 4`, and sample count `K = 10` (so cell hitting
probability `p = ρ * δ = 1 / 2 ∈ [0, 1]`), a genuine i.i.d. witness on `EuclideanSpace ℝ (Fin 1)`
with `B₀` of Lebesgue volume `1 / 4` has true estimator variance
`ρ * (1 - ρ * δ) / (K * δ) = 2 / 5 > 0`, whereas the expression `ρ * (1 - ρ) / (K * δ)`
evaluates to `-4 / 5 < 0`. -/
theorem erratum_paper_variance_formula_neg :
    ∃ (μ : MeasureTheory.Measure (ℕ → EuclideanSpace ℝ (Fin 1)))
      (X : ℕ → ℝ → (ℕ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
      (B₀ : Set (EuclideanSpace ℝ (Fin 1))),
      MeasurableSet B₀ ∧
      MeasureTheory.volume B₀ = ENNReal.ofReal (1 / 4 : ℝ) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ r, Measurable (X r 0)) ∧
      ProbabilityTheory.iIndepFun (fun r ↦ X r 0) μ ∧
      (∀ r, μ.real (X r 0 ⁻¹' B₀) = (2 : ℝ) * (1 / 4)) ∧
      ProbabilityTheory.variance (forwardDensityEst X B₀ (1 / 4) 10 0) μ =
        (2 : ℝ) * (1 - 2 * (1 / 4)) / ((10 : ℝ) * (1 / 4)) ∧
      ProbabilityTheory.variance (forwardDensityEst X B₀ (1 / 4) 10 0) μ = 2 / 5 ∧
      0 < ProbabilityTheory.variance (forwardDensityEst X B₀ (1 / 4) 10 0) μ ∧
      (2 : ℝ) * (1 - 2) / ((10 : ℝ) * (1 / 4)) = -4 / 5 ∧
      (2 : ℝ) * (1 - 2) / ((10 : ℝ) * (1 / 4)) < 0 := by
  obtain ⟨μ, X, B₀, _, hB₀, hvol, hprobM, hX, hIndep, hprob⟩ :=
    exists_iid_forwardDensityEst_model 0 (δ := 1 / 4) (p := (2 : ℝ) * (1 / 4))
      (by norm_num) (by norm_num) (by norm_num)
  have hvar := variance_forwardDensityEst_density hB₀ (fun r ↦ hX r 0) (hIndep 0)
    (fun r ↦ hprob r 0) rfl (by norm_num : 0 < (10 : ℕ)) (by norm_num : (0 : ℝ) < 1 / 4)
  have hval : ProbabilityTheory.variance (forwardDensityEst X B₀ (1 / 4) 10 0) μ = 2 / 5 := by
    rw [hvar]
    norm_num
  refine ⟨μ, X, B₀, hB₀, hvol, hprobM, fun r ↦ hX r 0, hIndep 0, fun r ↦ hprob r 0,
    by simpa using hvar, hval, by linarith, by norm_num, by norm_num⟩

/-- **Erratum counterexample (variance vs. standard-deviation Gaussian multiplier)**:
for a standard normal random variable `ε` distributed as `gaussianReal 0 1`, scaling by `d`
yields `ProbabilityTheory.variance (fun ε ↦ d * ε) (gaussianReal 0 1) = d ^ 2`. Consequently,
for `ρ = 1 / 2`, `δ = 1 / 2`, `K = 10` (`d = ρ * (1 - ρ * δ) / (K * δ) = 3 / 40`), using `d` as
the multiplier produces variance `d ^ 2 ≠ d`, whereas the standard-deviation multiplier `√d`
recovers exact variance `d`. -/
theorem erratum_var_vs_stdDev_scaling :
    (∀ d : ℝ,
      ProbabilityTheory.variance (fun ε : ℝ ↦ d * ε) (ProbabilityTheory.gaussianReal 0 1) =
        d ^ 2) ∧
    (let ρ : ℝ := 1 / 2
     let δ : ℝ := 1 / 2
     let K : ℕ := 10
     let d : ℝ := ρ * (1 - ρ * δ) / ((K : ℝ) * δ)
     d = 3 / 40 ∧
     ProbabilityTheory.variance (fun ε : ℝ ↦ d * ε) (ProbabilityTheory.gaussianReal 0 1) ≠ d ∧
     ProbabilityTheory.variance (fun ε : ℝ ↦ Real.sqrt d * ε)
       (ProbabilityTheory.gaussianReal 0 1) = d) := by
  have hvar : ∀ d : ℝ,
      ProbabilityTheory.variance (fun ε : ℝ ↦ d * ε) (ProbabilityTheory.gaussianReal 0 1) =
        d ^ 2 := by
    intro d
    rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal]
    simp
  refine ⟨hvar, ?_⟩
  dsimp only
  have hd : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ)) / (((10 : ℕ) : ℝ) * (1 / 2 : ℝ)) =
      3 / 40 := by
    norm_num
  refine ⟨hd, ?_, ?_⟩
  · rw [hvar, hd]
    norm_num
  · rw [hvar, hd, Real.sq_sqrt (by norm_num)]

end WitnessAndErrata

section SpectralExpansionIntegration

/-- **Reference-box spectral expansion integral decomposition**: integrating a finite-mode
spectral expansion `P₀ y + ∑ k ∈ s, c k * P k y * Q k` over a fixed reference box `B` separates
the `y`-integrals of `P₀` and `P k` from the initial-state coefficients `c k` and `Q k`. -/
theorem setIntegral_spectral_expansion_box {E ι L : Type*} [MeasurableSpace E] [RCLike L]
    (ν : MeasureTheory.Measure E) (s : Finset ι) (B : Set E) (P₀ : E → L)
    (c : ι → L) (P : ι → E → L) (Q : ι → L)
    (hP₀ : MeasureTheory.IntegrableOn P₀ B ν)
    (hP : ∀ k ∈ s, MeasureTheory.IntegrableOn (P k) B ν) :
    (∫ y in B, (P₀ y + ∑ k ∈ s, c k * P k y * Q k) ∂ν) =
      (∫ y in B, P₀ y ∂ν) + ∑ k ∈ s, c k * (∫ y in B, P k y ∂ν) * Q k := by
  have hterm_int : ∀ k ∈ s,
      MeasureTheory.Integrable (fun y ↦ c k * P k y * Q k) (ν.restrict B) := fun k hk ↦
    ((hP k hk).const_mul (c k)).mul_const (Q k)
  have hsum_int :
      MeasureTheory.Integrable (fun y ↦ ∑ k ∈ s, c k * P k y * Q k) (ν.restrict B) :=
    MeasureTheory.integrable_finsetSum s hterm_int
  rw [MeasureTheory.integral_add hP₀ hsum_int, MeasureTheory.integral_finsetSum s hterm_int]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]

/-- **Real-part reference-box spectral expansion integral decomposition**: real-part form for
a real stationary density `P₀` and complex-conjugate mode pairs `2 Re[c_k P_k(y) Q_k]`
integrated over a fixed reference box `B`. -/
theorem re_setIntegral_spectral_expansion_box {E ι : Type*} [MeasurableSpace E]
    (ν : MeasureTheory.Measure E) (s : Finset ι) (B : Set E) (P₀ : E → ℝ)
    (c : ι → ℂ) (P : ι → E → ℂ) (Q : ι → ℂ)
    (hP₀ : MeasureTheory.IntegrableOn P₀ B ν)
    (hP : ∀ k ∈ s, MeasureTheory.IntegrableOn (P k) B ν) :
    (∫ y in B, (P₀ y + 2 * ∑ k ∈ s, (c k * P k y * Q k).re) ∂ν) =
      (∫ y in B, P₀ y ∂ν) +
        2 * ∑ k ∈ s, (c k * (∫ y in B, P k y ∂ν) * Q k).re := by
  have hterm_int : ∀ k ∈ s,
      MeasureTheory.Integrable (fun y ↦ (c k * P k y * Q k).re) (ν.restrict B) :=
    fun k hk ↦ Complex.reCLM.integrable_comp (((hP k hk).const_mul (c k)).mul_const (Q k))
  have hsum_int :
      MeasureTheory.Integrable (fun y ↦ 2 * ∑ k ∈ s, (c k * P k y * Q k).re)
        (ν.restrict B) :=
    (MeasureTheory.integrable_finsetSum s hterm_int).const_mul 2
  rw [MeasureTheory.integral_add hP₀ hsum_int, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum s hterm_int]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hcomm : (∫ y in B, (c k * P k y * Q k).re ∂ν) =
      (∫ y in B, c k * P k y * Q k ∂ν).re :=
    Complex.reCLM.integral_comp_comm (((hP k hk).const_mul (c k)).mul_const (Q k))
  rw [hcomm, MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]

end SpectralExpansionIntegration

end Papers.arxiv_2508_20339
