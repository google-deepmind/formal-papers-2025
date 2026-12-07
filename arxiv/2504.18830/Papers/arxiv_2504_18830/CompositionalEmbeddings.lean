module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François-Xavier Briol, Alexandra Gessner,
   Toni Karvonen, Maren Mahsereci, "A Dictionary of Closed-Form Kernel Mean Embeddings",
   arXiv:2504.18830 (v1), https://arxiv.org/abs/2504.18830v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2504_18830.Defs

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4.1: Building Tractable Embeddings from Known Ones

Formalization of Section 4.1 (`main.tex:567-622`) of Briol, Gessner, Karvonen, and Mahsereci
(2025), establishing closed-form kernel mean embedding and double kernel integral rules under
five compositional operations:

1. **Product kernels and product distributions**: $K(x, y) = \prod_j K^j(x_j, y_j)$ against
   product measures $P = \bigotimes_j P_j$ (both binary products and finite-family `Measure.pi`).
2. **Sum kernels and mixture distributions**: $K(x, y) = \sum_{j'} \gamma_{j'} K^{j'}(x, y)$
   against finite mixtures $P = \sum_j w_j P_j$, together with a counterexample and repair for
   the double-integral index typo in `main.tex:592`.
3. **Change of measure (importance sampling)**: expressing $\int f \, \mathrm{d}P$ and $K_P(x)$
   in terms of a reference density $q$ via the likelihood ratio $p / q$.
4. **Change of variable (pushforward)**: pushforward invariance
   $K^{\varphi^{-1}}_{\varphi_\# Q}(x) = K_Q(\varphi^{-1}(x))$ and
   $K^\varphi_P(x) = K_{\varphi_\# P}(\varphi(x))$, together with a counterexample for the
   direction reversal between $P = \varphi_\# Q$ and $K^\varphi(x, y) = K(\varphi(x), \varphi(y))$
   in `main.tex:607-616`.
5. **Matrix-valued kernels**: $K(x, y) = K^{\mathrm{s}}(x, y) B$ for
   $B \in \mathbb{R}^{T \times T}$.

## Main declarations

* `Papers.arxiv_2504_18830.prodKernel`, `Papers.arxiv_2504_18830.prodKernel_mean`,
  `Papers.arxiv_2504_18830.prodKernel_double`: binary product kernels and product measures.
* `Papers.arxiv_2504_18830.piProdKernel`, `Papers.arxiv_2504_18830.piProdKernel_mean`,
  `Papers.arxiv_2504_18830.piProdKernel_double`: finite-family product kernels and measures.
* `Papers.arxiv_2504_18830.mixtureMeasure`, `Papers.arxiv_2504_18830.sumKernel`,
  `Papers.arxiv_2504_18830.mixtureSumKernel_mean`,
  `Papers.arxiv_2504_18830.mixtureSumKernel_double`,
  `Papers.arxiv_2504_18830.mixtureSumKernel_double_paper_counterexample`: mixture/sum rules
  and Equation `(57)` counterexample/repair.
* `Papers.arxiv_2504_18830.changeOfMeasure_integral`,
  `Papers.arxiv_2504_18830.changeOfMeasure_kernelMeanEmbedding`: importance-sampling identities.
* `Papers.arxiv_2504_18830.pushforward_kernelMeanEmbedding_pullback`,
  `Papers.arxiv_2504_18830.pushforward_kernelDoubleIntegral_pullback`,
  `Papers.arxiv_2504_18830.pushforward_kernelMeanEmbedding_forward`,
  `Papers.arxiv_2504_18830.pushforward_kernelMeanEmbedding_paper_counterexample`: pushforward
  change-of-variable rules and Equations `(59)`–`(60)` counterexample/repair.
* `Papers.arxiv_2504_18830.matrixScaledKernel`,
  `Papers.arxiv_2504_18830.matrixScaledKernel_mean`,
  `Papers.arxiv_2504_18830.matrixScaledKernel_double`: matrix-valued kernel identities.

## Source correspondence

* Product kernels and product distributions (Equations `(52)`–`(53)`, `main.tex:570-579`):
  `prodKernel`, `prodKernel_mean`, `prodKernel_double`, `piProdKernel`, `piProdKernel_mean`,
  `piProdKernel_double`.
* Sum kernels and mixture distributions (Equations `(54)`–`(57)`, `main.tex:582-593`):
  `mixtureMeasure`, `sumKernel`, `mixtureSumKernel_mean`, `mixtureSumKernel_double`,
  `mixtureSumKernel_double_paper_counterexample`.
* Change of measure (Equation `(58)`, `main.tex:594-603`): `changeOfMeasure_integral`,
  `changeOfMeasure_kernelMeanEmbedding`.
* Change of variable (Equations `(59)`–`(60)`, `main.tex:606-619`):
  `pushforward_kernelMeanEmbedding_pullback`, `pushforward_kernelDoubleIntegral_pullback`,
  `pushforward_kernelMeanEmbedding_forward`,
  `pushforward_kernelMeanEmbedding_paper_counterexample`.
* Matrix-valued kernels (`main.tex:620`): `matrixScaledKernel`, `matrixScaledKernel_mean`,
  `matrixScaledKernel_double`.

## Formalization Notes

* Sum kernels and mixture distributions (Equation `(57)`, `main.tex:592`): the printed formula
  $K_{PP} = \sum_{j,j'} w_j w_{j'} \gamma_{j''} K^{j''}_{P_j P_j}$ omits $j''$ from the summation
  index and duplicates $P_j$ instead of $P_{j'}$. See `mixtureSumKernel_double` and
  `mixtureSumKernel_double_paper_counterexample`.
* Change of variable (Equations `(59)`–`(60)`, `main.tex:607-616`): for $P = \varphi_\# Q$ with
  $\varphi : \Omega_Q \to \Omega$, the paper defines $K^\varphi(x, y) = K(\varphi(x), \varphi(y))$
  and writes $K^\varphi_P(x) = K_Q(\varphi(x))$, reversing the direction of $\varphi$. Under
  $P = \varphi_\# Q$, the invariance holds for the pullback kernel
  $K^{\varphi^{-1}}(x, y) = K(\varphi^{-1}(x), \varphi^{-1}(y))$, giving
  $K^{\varphi^{-1}}_P(x) = K_Q(\varphi^{-1}(x))$ and $K^{\varphi^{-1}}_{PP} = K_{QQ}$. See
  `pushforward_kernelMeanEmbedding_pullback` and
  `pushforward_kernelMeanEmbedding_paper_counterexample`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Real BigOperators

namespace Papers.arxiv_2504_18830

public section

section ProductKernels

/-- Binary product kernel
$(K_1 \otimes K_2)((x_1, x_2), (y_1, y_2)) = K_1(x_1, y_1) K_2(x_2, y_2)$. -/
@[expose] def prodKernel {Ω₁ Ω₂ : Type*} (K₁ : Ω₁ → Ω₁ → ℝ) (K₂ : Ω₂ → Ω₂ → ℝ)
    (x y : Ω₁ × Ω₂) : ℝ :=
  K₁ x.1 y.1 * K₂ x.2 y.2

theorem prodKernel_def {Ω₁ Ω₂ : Type*} (K₁ : Ω₁ → Ω₁ → ℝ) (K₂ : Ω₂ → Ω₂ → ℝ)
    (x y : Ω₁ × Ω₂) :
    prodKernel K₁ K₂ x y = K₁ x.1 y.1 * K₂ x.2 y.2 := rfl

/-- Kernel mean embedding of a binary product kernel against a product measure $P_1 \otimes P_2$. -/
theorem prodKernel_mean {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (K₁ : Ω₁ → Ω₁ → ℝ) (K₂ : Ω₂ → Ω₂ → ℝ)
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [SigmaFinite P₁] [SigmaFinite P₂]
    (x : Ω₁ × Ω₂) :
    kernelMeanEmbedding (prodKernel K₁ K₂) (P₁.prod P₂) x =
      kernelMeanEmbedding K₁ P₁ x.1 * kernelMeanEmbedding K₂ P₂ x.2 := by
  rw [kernelMeanEmbedding_def, kernelMeanEmbedding_def, kernelMeanEmbedding_def]
  simp_rw [prodKernel_def]
  exact MeasureTheory.integral_prod_mul (K₁ x.1) (K₂ x.2)

/-- Double kernel integral of a binary product kernel against product measures. -/
theorem prodKernel_double {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (K₁ : Ω₁ → Ω₁ → ℝ) (K₂ : Ω₂ → Ω₂ → ℝ)
    (P₁ Q₁ : Measure Ω₁) (P₂ Q₂ : Measure Ω₂)
    [SigmaFinite P₁] [SigmaFinite P₂] [SigmaFinite Q₁] [SigmaFinite Q₂] :
    kernelDoubleIntegral (prodKernel K₁ K₂) (P₁.prod P₂) (Q₁.prod Q₂) =
      kernelDoubleIntegral K₁ P₁ Q₁ * kernelDoubleIntegral K₂ P₂ Q₂ := by
  rw [kernelDoubleIntegral_def, kernelDoubleIntegral_def, kernelDoubleIntegral_def]
  simp_rw [prodKernel_mean K₁ K₂ P₁ P₂]
  exact MeasureTheory.integral_prod_mul (kernelMeanEmbedding K₁ P₁) (kernelMeanEmbedding K₂ P₂)

/-- Finite-family product kernel $K(x, y) = \prod_j K^j(x_j, y_j)$ over a finite index type $\iota$
(supporting both scalar and multivariate block marginals). -/
@[expose] def piProdKernel {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (K : ∀ i, Ω i → Ω i → ℝ) (x y : ∀ i, Ω i) : ℝ :=
  ∏ i, K i (x i) (y i)

theorem piProdKernel_def {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (K : ∀ i, Ω i → Ω i → ℝ) (x y : ∀ i, Ω i) :
    piProdKernel K x y = ∏ i, K i (x i) (y i) := rfl

/-- Kernel mean embedding of a finite-family product kernel against `Measure.pi P`. -/
theorem piProdKernel_mean {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)]
    (K : ∀ i, Ω i → Ω i → ℝ) (P : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (P i)]
    (x : ∀ i, Ω i) :
    kernelMeanEmbedding (piProdKernel K) (Measure.pi P) x =
      ∏ i, kernelMeanEmbedding (K i) (P i) (x i) := by
  rw [kernelMeanEmbedding_def]
  simp_rw [piProdKernel_def, kernelMeanEmbedding_def]
  exact MeasureTheory.integral_fintype_prod_eq_prod (fun i y ↦ K i (x i) y)

/-- Double kernel integral of a finite-family product kernel against `Measure.pi`. -/
theorem piProdKernel_double {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)]
    (K : ∀ i, Ω i → Ω i → ℝ) (P Q : ∀ i, Measure (Ω i))
    [∀ i, SigmaFinite (P i)] [∀ i, SigmaFinite (Q i)] :
    kernelDoubleIntegral (piProdKernel K) (Measure.pi P) (Measure.pi Q) =
      ∏ i, kernelDoubleIntegral (K i) (P i) (Q i) := by
  rw [kernelDoubleIntegral_def]
  simp_rw [piProdKernel_mean K P, kernelDoubleIntegral_def]
  exact MeasureTheory.integral_fintype_prod_eq_prod (fun i x ↦ kernelMeanEmbedding (K i) (P i) x)

end ProductKernels

section MixtureAndSumKernels

/-- Finite weighted mixture measure $P = \sum_j w_j P_j$ for nonnegative weights $w_j \ge 0$. -/
@[expose] noncomputable def mixtureMeasure {Ω : Type*} [MeasurableSpace Ω]
    {J : Type*} [Fintype J] (w : J → ℝ) (P : J → Measure Ω) : Measure Ω :=
  ∑ j, ENNReal.ofReal (w j) • P j

theorem mixtureMeasure_def {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
    (w : J → ℝ) (P : J → Measure Ω) :
    mixtureMeasure w P = ∑ j, ENNReal.ofReal (w j) • P j := rfl

/-- Finite weighted sum kernel $K(x, y) = \sum_{j'} \gamma_{j'} K^{j'}(x, y)$. -/
@[expose] def sumKernel {Ω : Type*} {J' : Type*} [Fintype J']
    (γ : J' → ℝ) (K : J' → Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  ∑ j', γ j' * K j' x y

theorem sumKernel_def {Ω : Type*} {J' : Type*} [Fintype J']
    (γ : J' → ℝ) (K : J' → Ω → Ω → ℝ) (x y : Ω) :
    sumKernel γ K x y = ∑ j', γ j' * K j' x y := rfl

/-- Kernel mean embedding of a sum kernel against a finite mixture measure:
$K_P(x) = \sum_{j, j'} w_j \gamma_{j'} K^{j'}_{P_j}(x)$. -/
theorem mixtureSumKernel_mean {Ω : Type*} [MeasurableSpace Ω]
    {J J' : Type*} [Fintype J] [Fintype J']
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (γ : J' → ℝ)
    (P : J → Measure Ω) (K : J' → Ω → Ω → ℝ) (x : Ω)
    (hInt : ∀ j j', Integrable (K j' x) (P j)) :
    kernelMeanEmbedding (sumKernel γ K) (mixtureMeasure w P) x =
      ∑ j, ∑ j', w j * γ j' * kernelMeanEmbedding (K j') (P j) x := by
  rw [kernelMeanEmbedding_def, mixtureMeasure_def]
  simp_rw [sumKernel_def]
  have hsumInt : ∀ j ∈ Finset.univ,
      Integrable (fun y ↦ ∑ j', γ j' * K j' x y) (ENNReal.ofReal (w j) • P j) := by
    intro j _
    exact (MeasureTheory.integrable_finsetSum Finset.univ fun j' _ ↦
      (hInt j j').const_mul (γ j')).smul_measure (by simp)
  rw [integral_finsetSum_measure hsumInt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j), smul_eq_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun j' _ ↦ (hInt j j').const_mul (γ j'),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [integral_const_mul, kernelMeanEmbedding_def]
  ring

/-- Repaired double kernel integral of a sum kernel against a finite mixture measure:
$K_{PP} = \sum_{j, j', j''} w_j w_{j'} \gamma_{j''} K^{j''}_{P_j P_{j'}}$. -/
theorem mixtureSumKernel_double {Ω : Type*} [MeasurableSpace Ω]
    {J J' : Type*} [Fintype J] [Fintype J']
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (γ : J' → ℝ)
    (P : J → Measure Ω) (K : J' → Ω → Ω → ℝ)
    (hInt : ∀ j j'' x, Integrable (K j'' x) (P j))
    (hIntMean : ∀ j j' j'', Integrable (kernelMeanEmbedding (K j'') (P j)) (P j')) :
    kernelDoubleIntegral (sumKernel γ K) (mixtureMeasure w P) (mixtureMeasure w P) =
      ∑ j, ∑ j', ∑ j'', w j * w j' * γ j'' * kernelDoubleIntegral (K j'') (P j) (P j') := by
  rw [kernelDoubleIntegral_def]
  have hmean : ∀ x, kernelMeanEmbedding (sumKernel γ K) (mixtureMeasure w P) x =
      ∑ j, ∑ j'', w j * γ j'' * kernelMeanEmbedding (K j'') (P j) x :=
    fun x ↦ mixtureSumKernel_mean hw γ P K x (fun j j'' ↦ hInt j j'' x)
  simp_rw [hmean]
  rw [mixtureMeasure_def]
  have houterInt : ∀ j' ∈ Finset.univ,
      Integrable (fun x ↦ ∑ j, ∑ j'', w j * γ j'' * kernelMeanEmbedding (K j'') (P j) x)
        (ENNReal.ofReal (w j') • P j') := by
    intro j' _
    refine (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ ?_).smul_measure (by simp)
    exact MeasureTheory.integrable_finsetSum Finset.univ fun j'' _ ↦
      (hIntMean j j' j'').const_mul (w j * γ j'')
  rw [integral_finsetSum_measure houterInt]
  have hinner : ∀ j',
      ∫ x, (∑ j, ∑ j'', w j * γ j'' * kernelMeanEmbedding (K j'') (P j) x)
        ∂(ENNReal.ofReal (w j') • P j') =
      ∑ j, ∑ j'', w j * w j' * γ j'' * kernelDoubleIntegral (K j'') (P j) (P j') := by
    intro j'
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j'), smul_eq_mul,
      MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j'' _ ↦
          (hIntMean j j' j'').const_mul (w j * γ j''),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j'' _ ↦
        (hIntMean j j' j'').const_mul (w j * γ j''),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j'' _ ↦ ?_
    rw [integral_const_mul, kernelDoubleIntegral_def]
    ring
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Counterexample showing that replacing the cross double integrals $K^{j''}_{P_j P_{j'}}$ by
diagonal terms $K^{j''}_{P_j P_j}$ in
$\sum_{j, j', j''} w_j w_{j'} \gamma_{j''} K^{j''}_{P_j P_j}$ fails for
$P = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and $K(x, y) = x y$, where the true double
integral is $1/4$ while the diagonal-only sum evaluates to $1/2$. -/
theorem mixtureSumKernel_double_paper_counterexample :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let P : Fin 2 → Measure ℝ := ![Measure.dirac 0, Measure.dirac 1]
    let γ : Fin 1 → ℝ := ![1]
    let K : Fin 1 → ℝ → ℝ → ℝ := ![fun x y ↦ x * y]
    kernelDoubleIntegral (sumKernel γ K) (mixtureMeasure w P) (mixtureMeasure w P) = 1 / 4 ∧
      (∑ j : Fin 2, ∑ j' : Fin 2, ∑ j'' : Fin 1,
        w j * w j' * γ j'' * kernelDoubleIntegral (K j'') (P j) (P j)) = 1 / 2 ∧
      (1 / 4 : ℝ) ≠ 1 / 2 := by
  intro w P γ K
  have hw : ∀ j, 0 ≤ w j := by
    intro j; fin_cases j <;> norm_num [w]
  have hK00 : kernelDoubleIntegral (K 0) (P 0) (P 0) = 0 := by
    simp [kernelDoubleIntegral_def, kernelMeanEmbedding_def, K, P]
  have hK01 : kernelDoubleIntegral (K 0) (P 0) (P 1) = 0 := by
    simp [kernelDoubleIntegral_def, kernelMeanEmbedding_def, K, P]
  have hK10 : kernelDoubleIntegral (K 0) (P 1) (P 0) = 0 := by
    simp [kernelDoubleIntegral_def, kernelMeanEmbedding_def, K, P]
  have hK11 : kernelDoubleIntegral (K 0) (P 1) (P 1) = 1 := by
    simp [kernelDoubleIntegral_def, kernelMeanEmbedding_def, K, P]
  have htrue : kernelDoubleIntegral (sumKernel γ K) (mixtureMeasure w P) (mixtureMeasure w P) =
      1 / 4 := by
    rw [mixtureSumKernel_double hw γ P K
      (fun j j'' x ↦ by fin_cases j <;> exact integrable_dirac (by simp))
      (fun j j' j'' ↦ by fin_cases j' <;> exact integrable_dirac (by simp))]
    simp [Fin.sum_univ_two, w, γ, hK00, hK01, hK10, hK11]
    norm_num
  have hprinted : (∑ j : Fin 2, ∑ j' : Fin 2, ∑ j'' : Fin 1,
      w j * w j' * γ j'' * kernelDoubleIntegral (K j'') (P j) (P j)) = 1 / 2 := by
    simp [Fin.sum_univ_two, w, γ, hK00, hK11]
    norm_num
  exact ⟨htrue, hprinted, by norm_num⟩

end MixtureAndSumKernels

section ChangeOfMeasure

/-- Importance-sampling / change-of-measure identity: when $P$ has density $p$ and $Q$ has positive
density $q$ with respect to a reference measure $\mu$,
$\int f(x) p(x) \, \mathrm{d}\mu(x) = \int \frac{f(x) p(x)}{q(x)} q(x) \, \mathrm{d}\mu(x)$. -/
theorem changeOfMeasure_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q f : Ω → ℝ) (hq : ∀ᵐ x ∂μ, q x ≠ 0) :
    ∫ x, f x * p x ∂μ = ∫ x, (f x * p x / q x) * q x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hq] with x hqx
  rw [div_mul_cancel₀ _ hqx]

/-- Importance-sampling representation of the kernel mean embedding $K_P(x)$ under a reference
density $q$: $K_P(x) = \int \frac{K(x, y) p(y)}{q(y)} q(y) \, \mathrm{d}\mu(y)$. -/
theorem changeOfMeasure_kernelMeanEmbedding {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hpm : Measurable p)
    (hq : ∀ᵐ x ∂μ, q x ≠ 0) (K : Ω → Ω → ℝ) (x : Ω) :
    kernelMeanEmbedding K (μ.withDensity fun y ↦ ENNReal.ofReal (p y)) x =
      ∫ y, (K x y * p y / q y) * q y ∂μ := by
  rw [kernelMeanEmbedding_def,
    integral_withDensity_eq_integral_toReal_smul (hpm.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _), smul_eq_mul, mul_comm (p _) (K x _)]
  exact changeOfMeasure_integral μ p q (K x) hq

end ChangeOfMeasure

section ChangeOfVariable

/-- Pushforward invariance of the kernel mean embedding under a measurable equivalence
$\varphi : \Omega_Q \simeq_m \Omega$: for $P = \varphi_\# Q$ and the pullback kernel
$K^{\varphi^{-1}}(x, y) = K(\varphi^{-1}(x), \varphi^{-1}(y))$,
$K^{\varphi^{-1}}_P(x) = K_Q(\varphi^{-1}(x))$. -/
theorem pushforward_kernelMeanEmbedding_pullback {Ω_Q Ω : Type*}
    [MeasurableSpace Ω_Q] [MeasurableSpace Ω]
    (e : Ω_Q ≃ᵐ Ω) (Q : Measure Ω_Q) (K : Ω_Q → Ω_Q → ℝ)
    (hKm : ∀ u, Measurable (K u)) (x : Ω) :
    kernelMeanEmbedding (fun u v ↦ K (e.symm u) (e.symm v)) (Q.map e) x =
      kernelMeanEmbedding K Q (e.symm x) := by
  rw [kernelMeanEmbedding_def, kernelMeanEmbedding_def,
    MeasureTheory.integral_map e.measurable.aemeasurable
      (f := fun y ↦ K (e.symm x) (e.symm y))
      ((hKm (e.symm x)).comp e.symm.measurable).aestronglyMeasurable]
  simp

/-- Pushforward invariance of the double kernel integral: for $P = \varphi_\# Q$ and
$K^{\varphi^{-1}}(x, y) = K(\varphi^{-1}(x), \varphi^{-1}(y))$, $K^{\varphi^{-1}}_{PP} = K_{QQ}$. -/
theorem pushforward_kernelDoubleIntegral_pullback {Ω_Q Ω : Type*}
    [MeasurableSpace Ω_Q] [MeasurableSpace Ω]
    (e : Ω_Q ≃ᵐ Ω) (Q : Measure Ω_Q) (K : Ω_Q → Ω_Q → ℝ)
    (hKm : ∀ u, Measurable (K u))
    (hInt : AEStronglyMeasurable (kernelMeanEmbedding K Q) Q) :
    kernelDoubleIntegral (fun u v ↦ K (e.symm u) (e.symm v)) (Q.map e) (Q.map e) =
      kernelDoubleIntegral K Q Q := by
  rw [kernelDoubleIntegral_def, kernelDoubleIntegral_def]
  simp_rw [pushforward_kernelMeanEmbedding_pullback e Q K hKm]
  have hInt' : AEStronglyMeasurable (fun y ↦ kernelMeanEmbedding K Q (e.symm y)) (Q.map e) := by
    have hcomp : AEStronglyMeasurable (kernelMeanEmbedding K Q ∘ e.symm) (Q.map e) := by
      refine AEStronglyMeasurable.comp_measurable ?_ e.symm.measurable
      rw [Measure.map_map e.symm.measurable e.measurable]
      simpa using hInt
    exact hcomp
  rw [MeasureTheory.integral_map e.measurable.aemeasurable
    (f := fun y ↦ kernelMeanEmbedding K Q (e.symm y)) hInt']
  simp

/-- Forward change-of-variable identity: when $Q = \varphi_\# P$ for a measurable map
$\varphi : \Omega \to \Omega_Q$ and $K^\varphi(x, y) = K(\varphi(x), \varphi(y))$,
$K^\varphi_P(x) = K_Q(\varphi(x))$. -/
theorem pushforward_kernelMeanEmbedding_forward {Ω Ω_Q : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_Q]
    {φ : Ω → Ω_Q} (hφ : Measurable φ) (P : Measure Ω) (K : Ω_Q → Ω_Q → ℝ) (x : Ω)
    (hInt : AEStronglyMeasurable (K (φ x)) (P.map φ)) :
    kernelMeanEmbedding (fun u v ↦ K (φ u) (φ v)) P x =
      kernelMeanEmbedding K (P.map φ) (φ x) := by
  rw [kernelMeanEmbedding_def, kernelMeanEmbedding_def,
    MeasureTheory.integral_map hφ.aemeasurable hInt]

/-- Counterexample showing that for $P = \varphi_\# Q$ with $Q = \mathrm{Unif}[0, 1]$,
$\varphi(t) = 2t$, and $K(x, y) = x y$, defining $K^\varphi(x, y) = K(\varphi(x), \varphi(y))$
gives $K^\varphi_P(1) = 4 \ne 1 = K_Q(\varphi(1))$. -/
theorem pushforward_kernelMeanEmbedding_paper_counterexample :
    let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let φ : ℝ → ℝ := fun t ↦ 2 * t
    let P : Measure ℝ := Q.map φ
    let K : ℝ → ℝ → ℝ := fun x y ↦ x * y
    kernelMeanEmbedding (fun u v ↦ K (φ u) (φ v)) P 1 = 4 ∧
      kernelMeanEmbedding K Q (φ 1) = 1 ∧
      (4 : ℝ) ≠ 1 := by
  intro Q φ P K
  have hQ : kernelMeanEmbedding K Q (φ 1) = 1 := by
    rw [kernelMeanEmbedding_def,
      TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : ∫ y in (0 : ℝ)..1, K (φ 1) y = ∫ y in (0 : ℝ)..1, (2 : ℝ) * y := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp [K, φ]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hP : kernelMeanEmbedding (fun u v ↦ K (φ u) (φ v)) P 1 = 4 := by
    rw [kernelMeanEmbedding_def,
      MeasureTheory.integral_map (by fun_prop : Measurable φ).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)),
      TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : ∫ t in (0 : ℝ)..1, K (φ 1) (φ (φ t)) = ∫ t in (0 : ℝ)..1, (8 : ℝ) * t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [K, φ]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  exact ⟨hP, hQ, by norm_num⟩

end ChangeOfVariable

section MatrixValuedKernels

open scoped Matrix.Norms.Elementwise

/-- Matrix-valued kernel $K(x, y) = K^{\mathrm{s}}(x, y) B$ obtained by scaling a constant matrix
$B \in \mathbb{R}^{T \times T}$ by a scalar kernel $K^{\mathrm{s}}$. -/
@[expose] def matrixScaledKernel {Ω : Type*} {T : Type*}
    (B : Matrix T T ℝ) (Ks : Ω → Ω → ℝ) (x y : Ω) : Matrix T T ℝ :=
  Ks x y • B

theorem matrixScaledKernel_def {Ω : Type*} {T : Type*}
    (B : Matrix T T ℝ) (Ks : Ω → Ω → ℝ) (x y : Ω) :
    matrixScaledKernel B Ks x y = Ks x y • B := rfl

/-- Kernel mean embedding of a matrix-scaled kernel: $K_P(x) = K^{\mathrm{s}}_P(x) B$. -/
theorem matrixScaledKernel_mean {Ω : Type*} [MeasurableSpace Ω] {T : Type*} [Fintype T]
    (B : Matrix T T ℝ) (Ks : Ω → Ω → ℝ) (P : Measure Ω) (x : Ω) :
    kernelMeanEmbedding (matrixScaledKernel B Ks) P x =
      kernelMeanEmbedding Ks P x • B := by
  rw [kernelMeanEmbedding_def, kernelMeanEmbedding_def]
  simp_rw [matrixScaledKernel_def]
  exact integral_smul_const (Ks x) B

/-- Double kernel integral of a matrix-scaled kernel: $K_{PP} = K^{\mathrm{s}}_{PP} B$. -/
theorem matrixScaledKernel_double {Ω : Type*} [MeasurableSpace Ω] {T : Type*} [Fintype T]
    (B : Matrix T T ℝ) (Ks : Ω → Ω → ℝ) (P Q : Measure Ω) :
    kernelDoubleIntegral (matrixScaledKernel B Ks) P Q =
      kernelDoubleIntegral Ks P Q • B := by
  rw [kernelDoubleIntegral_def, kernelDoubleIntegral_def]
  simp_rw [matrixScaledKernel_mean B Ks P]
  exact integral_smul_const (kernelMeanEmbedding Ks P) B

end MatrixValuedKernels

end

end Papers.arxiv_2504_18830
