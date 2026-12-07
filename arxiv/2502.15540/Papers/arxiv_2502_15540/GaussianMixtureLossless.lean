module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Generalization Guarantees for Representation Learning via Data-Dependent
   Gaussian Mixture Priors", arXiv:2502.15540 (v2), https://arxiv.org/abs/2502.15540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GaussianMixtureBounds
public import Papers.arxiv_2502_15540.Defs
public import Papers.arxiv_2502_15540.GaussianMixtureBasics

/-!
# Lossless Gaussian Mixture Regularizer, Alternating E/M-Steps, and Surrogate Analysis

This module formalizes the lossless data-dependent Gaussian mixture variational and
product-of-Gaussians regularizers, optimal E-step Gibbs responsibilities, closed-form M-step
global optimality, constant-normalizer EM surrogate majorizer analysis, convex moving-average
simplex updates, and a concrete counterexample to raw variance stationarity of $D_{\mathrm{est}}$
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_15540.losslessDVar`, `losslessEResp`, `losslessCollapsedVarReg`,
  `losslessOptWeights`, `losslessOptMean`, `losslessOptVar`, `losslessJointOptVar`,
  `simplexConvexUpdate`: lossless variational upper bound, optimal E-step Gibbs responsibilities,
  closed-form M-step global minimizers, and convex moving-average simplex updates.
* `Papers.arxiv_2502_15540.losslessSimpProdIntegral`, `losslessDProdExact`, `losslessDProd`,
  `losslessDEst`, `losslessProdResp`, `losslessTildeResp`, `losslessDEstConstNorm`,
  `losslessEstSurrogate`, `losslessEstOptVar`, `losslessDEst_raw_variance_counterexample`:
  simplified Gaussian product integral, lossless $D_{\mathrm{prod}}$ and $D_{\mathrm{est}}$,
  constant-normalizer EM surrogate majorizer, closed-form M-step optimality, and counterexample.
* `Papers.arxiv_2502_15540.lossless_stochastic_updates_properties`,
  `Papers.arxiv_2502_15540.lossless_raw_var_update_nonpositive_counterexample`: distributional
  properties of §4.1 and App. C.2 stochastic mean/variance/weight updates, counterexample showing
  raw Gaussian noise yields non-positive variance (`≤ 0`) with strictly positive probability, and
  probability-`1` positivity + finite KL repair via `clampedStochasticVarUpdateLaw`.

## Source correspondence

* `arXiv:2502.15540v2`, Section 4.1: lossless variational regularizer, E/M-steps, and updates.
* `arXiv:2502.15540v2`, Appendix C.2: lossless $(D_{\mathrm{var}} + D_{\mathrm{prod}}) / 2$.

## Formalization Notes

* In `arXiv:2502.15540v2`, App. C.2 (`\eqref{eq:optimal_updates_lossless_single_comp}`),
  ${\sigma^{*}_{c,m,j}}^2 = \frac{1}{b_{c,m}} \sum_i (\gamma_{i,c,m} \sigma_{x_i, j}^2 +
  2 \tilde{\gamma}_{i,c,m} (\mu_{x_i, j} - \mu_{c,m,j}^{(t)})^2)$ fails raw
  $\partial D_{\mathrm{est}} / \partial \sigma = 0$ (counterexample at $(1,1,1,1)$ has derivative
  $1/2 \neq 0$ at $\sigma = 1$); it uniquely minimizes the constant-normalizer EM surrogate.
* In `\eqref{eq:updates_lossless_single}` and `\eqref{eq:updates_lossless_single_app}`, adding
  unbounded Gaussian noise $\mathfrak{Z}_2^{(t+1)} \sim \mathcal{N}(\mathbf{0}_d,
  \zeta_2^{(t+1)}\mathrm{I}_d)$ ($\zeta_2^{(t+1)} > 0$) to updated variance causes `≤ 0`
  variance with strictly positive probability (`clampedStochasticVarUpdateLaw` repairs positivity).
-/

public section

namespace Papers.arxiv_2502_15540

open Convexity MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Lossless Variational & EM Surrogate Regularizers, E/M-Steps, and Counterexample -/

section LosslessEM

/-- Lossless mini-batch variational KL upper bound $D_{\mathrm{var}}(\gamma; \alpha, \mu, v)$. -/
noncomputable def losslessDVar {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) : ℝ :=
  ∑ i : Fin b, ∑ m : Fin M, ((γ i).weights m : ℝ) *
    ((klDiv (diagGaussianMeasure (μ_x i) (v_x i))
        (diagGaussianMeasure (μ (y i) m) (v (y i) m))).toReal -
      log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ)))

/-- Definitional unfolding of `losslessDVar`. -/
theorem losslessDVar_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) :
    losslessDVar y μ_x v_x γ α μ v =
      ∑ i : Fin b, ∑ m : Fin M, ((γ i).weights m : ℝ) *
        ((klDiv (diagGaussianMeasure (μ_x i) (v_x i))
            (diagGaussianMeasure (μ (y i) m) (v (y i) m))).toReal -
          log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ))) := by rfl

/-- Optimal E-step Gibbs responsibility simplex $\gamma_i^\star$ for sample $i$. -/
noncomputable def losslessEResp {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0)
    (i : Fin b) : StdSimplex ℝ≥0 (Fin M) :=
  klVariationalResp (diagGaussianMeasure (μ_x i) (v_x i)) (α (y i))
    fun m ↦ diagGaussianMeasure (μ (y i) m) (v (y i) m)

/-- Definitional unfolding of `losslessEResp`. -/
theorem losslessEResp_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) (i : Fin b) :
    losslessEResp y μ_x v_x α μ v i =
      klVariationalResp (diagGaussianMeasure (μ_x i) (v_x i)) (α (y i))
        fun m ↦ diagGaussianMeasure (μ (y i) m) (v (y i) m) := by rfl

/-- Closed-form Gibbs formula for `losslessEResp` under nonzero variances. -/
theorem weights_losslessEResp_coe_apply {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) {v : Fin C → Fin M → Fin d → ℝ≥0}
    (hv : ∀ c m j, v c m j ≠ 0) (i : Fin b) (m : Fin M) :
    ((losslessEResp y μ_x v_x α μ v i).weights m : ℝ) =
      ((α (y i)).weights m : ℝ) *
        exp (-(klDiv (diagGaussianMeasure (μ_x i) (v_x i))
          (diagGaussianMeasure (μ (y i) m) (v (y i) m))).toReal) /
      ∑ m' : Fin M, ((α (y i)).weights m' : ℝ) *
        exp (-(klDiv (diagGaussianMeasure (μ_x i) (v_x i))
          (diagGaussianMeasure (μ (y i) m') (v (y i) m'))).toReal) :=
  weights_klVariationalResp_coe_apply_of_ne_top
    (fun m' ↦ klDiv_diagGaussianMeasure_ne_top (μ_x i) (μ (y i) m') (hv_x i) (hv (y i) m')) m

/-- Collapsed LogSumExp lossless variational regularizer. -/
noncomputable def losslessCollapsedVarReg {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) : ℝ :=
  -∑ i : Fin b, log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
    exp (-(klDiv (diagGaussianMeasure (μ_x i) (v_x i))
      (diagGaussianMeasure (μ (y i) m) (v (y i) m))).toReal))

/-- Definitional unfolding of `losslessCollapsedVarReg`. -/
theorem losslessCollapsedVarReg_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) :
    losslessCollapsedVarReg y μ_x v_x α μ v =
      -∑ i : Fin b, log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
        exp (-(klDiv (diagGaussianMeasure (μ_x i) (v_x i))
          (diagGaussianMeasure (μ (y i) m) (v (y i) m))).toReal)) := by rfl

/-- E-step variational upper bound on mini-batch KL, collapsed LogSumExp identity, and unique
global minimization of `losslessDVar` over responsibility simplices at `losslessEResp`. -/
theorem losslessDVar_eStep_optimality {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) {γ : Fin b → StdSimplex ℝ≥0 (Fin M)}
    {α : Fin C → StdSimplex ℝ≥0 (Fin M)}
    (hsupp : ∀ i m, 0 < (γ i).weights m → 0 < (α (y i)).weights m)
    (μ : Fin C → Fin M → Fin d → ℝ) {v : Fin C → Fin M → Fin d → ℝ≥0}
    (hv : ∀ c m j, v c m j ≠ 0) :
    (∑ i : Fin b, (klDiv (diagGaussianMeasure (μ_x i) (v_x i))
        (diagGaussianMixture (α (y i)) (μ (y i)) (v (y i)))).toReal ≤
      losslessDVar y μ_x v_x γ α μ v) ∧
    (losslessDVar y μ_x v_x (losslessEResp y μ_x v_x α μ v) α μ v =
      losslessCollapsedVarReg y μ_x v_x α μ v) ∧
    (losslessDVar y μ_x v_x (losslessEResp y μ_x v_x α μ v) α μ v ≤
      losslessDVar y μ_x v_x γ α μ v) ∧
    (losslessDVar y μ_x v_x γ α μ v =
        losslessDVar y μ_x v_x (losslessEResp y μ_x v_x α μ v) α μ v ↔
      γ = losslessEResp y μ_x v_x α μ v) := by
  have hfin (i : Fin b) (m : Fin M) :
      klDiv (diagGaussianMeasure (μ_x i) (v_x i))
        (diagGaussianMeasure (μ (y i) m) (v (y i) m)) ≠ ∞ :=
    klDiv_diagGaussianMeasure_ne_top (μ_x i) (μ (y i) m) (hv_x i) (hv (y i) m)
  have hcol : losslessDVar y μ_x v_x (losslessEResp y μ_x v_x α μ v) α μ v =
      losslessCollapsedVarReg y μ_x v_x α μ v := by
    rw [losslessDVar_def, losslessCollapsedVarReg_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sum_mul_klVariationalResp_eq_neg_log_of_ne_top (hfin i)
  have hkl_col : ∑ i : Fin b, (klDiv (diagGaussianMeasure (μ_x i) (v_x i))
        (diagGaussianMixture (α (y i)) (μ (y i)) (v (y i)))).toReal ≤
      losslessCollapsedVarReg y μ_x v_x α μ v := by
    rw [losslessCollapsedVarReg_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [diagGaussianMixture_def]
      exact toReal_klDiv_finiteMixtureMeasure_le_neg_log _ (α (y i)) (hfin i)
  have hpt_le (i : Fin b) :
      -log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
          exp (-(klDiv (diagGaussianMeasure (μ_x i) (v_x i))
            (diagGaussianMeasure (μ (y i) m) (v (y i) m))).toReal)) ≤
        ∑ m : Fin M, ((γ i).weights m : ℝ) *
          ((klDiv (diagGaussianMeasure (μ_x i) (v_x i))
              (diagGaussianMeasure (μ (y i) m) (v (y i) m))).toReal -
            log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ))) := by
    simpa [hfin i] using neg_log_sum_exp_le_variational_bound
      (fun m hm ↦ ⟨hsupp i m hm, hfin i m⟩)
  have hvar_le : losslessDVar y μ_x v_x (losslessEResp y μ_x v_x α μ v) α μ v ≤
      losslessDVar y μ_x v_x γ α μ v := by
    rw [hcol, losslessCollapsedVarReg_def, ← Finset.sum_neg_distrib, losslessDVar_def]
    exact Finset.sum_le_sum fun i _ ↦ hpt_le i
  refine ⟨hkl_col.trans (hcol ▸ hvar_le), hcol, hvar_le,
    ⟨fun heq ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩⟩
  rw [hcol, losslessCollapsedVarReg_def, ← Finset.sum_neg_distrib, losslessDVar_def] at heq
  have hi := (Finset.sum_eq_sum_iff_of_le fun i' _ ↦ hpt_le i').mp heq.symm i (Finset.mem_univ i)
  exact (variational_bound_eq_neg_log_sum_exp_iff fun m hm ↦ ⟨hsupp i m hm, hfin i m⟩).mp
    (by simpa [hfin i] using hi.symm)

/-- Convex moving-average update $(1 - \eta) \alpha + \eta \alpha^*$ on `StdSimplex ℝ≥0 (Fin M)`
for $\eta \in [0, 1]$. -/
noncomputable def simplexConvexUpdate {M : ℕ} (α α_star : StdSimplex ℝ≥0 (Fin M))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : StdSimplex ℝ≥0 (Fin M) where
  weights := Real.toNNReal (1 - η) • α.weights + Real.toNNReal η • α_star.weights
  nonneg _ := by simp
  total := by
    have hab : Real.toNNReal (1 - η) + Real.toNNReal η = 1 := by
      ext; rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hη1),
        Real.coe_toNNReal _ hη0, NNReal.coe_one]; ring
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, α.total_of_fintype, α_star.total_of_fintype, mul_one]
    exact hab

/-- Definitional unfolding of `simplexConvexUpdate`. -/
theorem simplexConvexUpdate_def {M : ℕ} (α α_star : StdSimplex ℝ≥0 (Fin M))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (simplexConvexUpdate α α_star hη0 hη1).weights =
      Real.toNNReal (1 - η) • α.weights + Real.toNNReal η • α_star.weights := by rfl

/-- Real coordinate formula for `simplexConvexUpdate`. -/
@[simp, grind =]
theorem weights_simplexConvexUpdate_coe_apply {M : ℕ} (α α_star : StdSimplex ℝ≥0 (Fin M))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (m : Fin M) :
    ((simplexConvexUpdate α α_star hη0 hη1).weights m : ℝ) =
      (1 - η) * (α.weights m : ℝ) + η * (α_star.weights m : ℝ) := by
  rw [simplexConvexUpdate_def, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    Real.coe_toNNReal _ (sub_nonneg.mpr hη1), Real.coe_toNNReal _ hη0]

/-- Class-gated responsibility $\gamma_{i,c,m} = \gamma_{i,m}$ if $y_i = c$ and $0$ otherwise. -/
noncomputable def losslessClassResp {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (i : Fin b) (c : Fin C) (m : Fin M) : ℝ :=
  if y i = c then ((γ i).weights m : ℝ) else 0

/-- Definitional unfolding of `losslessClassResp`. -/
theorem losslessClassResp_def {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (i : Fin b) (c : Fin C) (m : Fin M) :
    losslessClassResp y γ i c m = if y i = c then ((γ i).weights m : ℝ) else 0 := by rfl

/-- Effective component sample count $b_{c,m} = \sum_{i=1}^b \gamma_{i,c,m}$. -/
noncomputable def losslessCompCount {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C) (m : Fin M) : ℝ :=
  ∑ i : Fin b, losslessClassResp y γ i c m

/-- Definitional unfolding of `losslessCompCount`. -/
theorem losslessCompCount_def {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C) (m : Fin M) :
    losslessCompCount y γ c m = ∑ i : Fin b, losslessClassResp y γ i c m := by rfl

/-- Effective class sample count $b_c = \sum_{m=1}^M b_{c,m}$. -/
noncomputable def losslessClassCount {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C) : ℝ :=
  ∑ m : Fin M, losslessCompCount y γ c m

/-- Definitional unfolding of `losslessClassCount`. -/
theorem losslessClassCount_def {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C) :
    losslessClassCount y γ c = ∑ m : Fin M, losslessCompCount y γ c m := by rfl

private lemma losslessClassResp_nonneg {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (i : Fin b) (c : Fin C) (m : Fin M) :
    0 ≤ losslessClassResp y γ i c m := by
  rw [losslessClassResp_def]; split_ifs <;> positivity

private lemma losslessCompCount_nonneg {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C) (m : Fin M) :
    0 ≤ losslessCompCount y γ c m :=
  Finset.sum_nonneg fun i _ ↦ losslessClassResp_nonneg y γ i c m

/-- Closed-form M-step mixture weight vector $\alpha_{c,m}^* = b_{c,m} / b_c$. -/
noncomputable def losslessOptWeights {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C)
    (hbc : 0 < losslessClassCount y γ c) : StdSimplex ℝ≥0 (Fin M) where
  weights := Finsupp.equivFunOnFinite.symm fun m ↦
    Real.toNNReal (losslessCompCount y γ c m) /
      ∑ m' : Fin M, Real.toNNReal (losslessCompCount y γ c m')
  nonneg _ := by simp
  total := by
    have hcoe : ((∑ m' : Fin M, Real.toNNReal (losslessCompCount y γ c m') : ℝ≥0) : ℝ) =
        losslessClassCount y γ c := by
      rw [NNReal.coe_sum, losslessClassCount_def]
      exact Finset.sum_congr rfl fun m' _ ↦
        Real.coe_toNNReal _ (losslessCompCount_nonneg y γ c m')
    have hZ : ∑ m' : Fin M, Real.toNNReal (losslessCompCount y γ c m') ≠ 0 :=
      NNReal.coe_ne_zero.mp (hcoe.trans_ne hbc.ne')
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ

/-- Real coordinate evaluation $\alpha_{c,m}^* = b_{c,m} / b_c$ of `losslessOptWeights`. -/
@[simp, grind =]
theorem weights_losslessOptWeights_coe_apply {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C)
    (hbc : 0 < losslessClassCount y γ c) (m : Fin M) :
    ((losslessOptWeights y γ c hbc).weights m : ℝ) =
      losslessCompCount y γ c m / losslessClassCount y γ c := by
  dsimp only [losslessOptWeights]
  rw [Finsupp.equivFunOnFinite_symm_apply_apply, NNReal.coe_div, NNReal.coe_sum,
    Real.coe_toNNReal _ (losslessCompCount_nonneg y γ c m), losslessClassCount_def]
  congr 1
  exact Finset.sum_congr rfl fun m' _ ↦ Real.coe_toNNReal _ (losslessCompCount_nonneg y γ c m')

/-- Closed-form M-step mean $\mu_{c,m,j}^* = \frac{1}{b_{c,m}} \sum_{i=1}^b \gamma_{i,c,m}
\mu_{x_i, j}$. -/
noncomputable def losslessOptMean {b C M d : ℕ} (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (γ : Fin b → StdSimplex ℝ≥0 (Fin M))
    (c : Fin C) (m : Fin M) (j : Fin d) : ℝ :=
  (∑ i : Fin b, losslessClassResp y γ i c m * μ_x i j) / losslessCompCount y γ c m

/-- Definitional unfolding of `losslessOptMean`. -/
theorem losslessOptMean_def {b C M d : ℕ} (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (γ : Fin b → StdSimplex ℝ≥0 (Fin M))
    (c : Fin C) (m : Fin M) (j : Fin d) :
    losslessOptMean y μ_x γ c m j =
      (∑ i : Fin b, losslessClassResp y γ i c m * μ_x i j) / losslessCompCount y γ c m := by rfl

/-- Closed-form M-step variance ${\sigma^*_{c,m,j}}^2 = \frac{1}{b_{c,m}} \sum_{i=1}^b
\gamma_{i,c,m} (\sigma_{x_i, j}^2 + (\mu_{x_i, j} - \mu_{c,m,j}^{(t)})^2)$ for fixed prior mean
$\mu_t$. -/
noncomputable def losslessOptVar {b C M d : ℕ} (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (μ_t : Fin C → Fin M → Fin d → ℝ)
    (c : Fin C) (m : Fin M) (j : Fin d) : ℝ≥0 :=
  Real.toNNReal ((∑ i : Fin b, losslessClassResp y γ i c m *
    ((v_x i j : ℝ) + (μ_x i j - μ_t c m j) ^ 2)) / losslessCompCount y γ c m)

/-- Definitional unfolding of `losslessOptVar`. -/
theorem losslessOptVar_def {b C M d : ℕ} (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (μ_t : Fin C → Fin M → Fin d → ℝ)
    (c : Fin C) (m : Fin M) (j : Fin d) :
    losslessOptVar y μ_x v_x γ μ_t c m j =
      Real.toNNReal ((∑ i : Fin b, losslessClassResp y γ i c m *
        ((v_x i j : ℝ) + (μ_x i j - μ_t c m j) ^ 2)) / losslessCompCount y γ c m) := by rfl

/-- Joint M-step optimal variance evaluated at the optimal mean `losslessOptMean`. -/
noncomputable def losslessJointOptVar {b C M d : ℕ} (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) : Fin C → Fin M → Fin d → ℝ≥0 :=
  losslessOptVar y μ_x v_x γ (losslessOptMean y μ_x γ)

/-- Definitional unfolding of `losslessJointOptVar`. -/
theorem losslessJointOptVar_def {b C M d : ℕ} (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) :
    losslessJointOptVar y μ_x v_x γ = losslessOptVar y μ_x v_x γ (losslessOptMean y μ_x γ) := by
  rfl

private lemma log_eq_sub_one_iff_of_pos {r : ℝ} (hr : 0 < r) : log r = r - 1 ↔ r = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hne
  have hlt := add_one_lt_exp (log_ne_zero_of_pos_of_ne_one hr hne)
  rw [exp_log hr] at hlt; linarith

private lemma neg_sum_mul_log_min {M : ℕ} [NeZero M] {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {α : StdSimplex ℝ≥0 (Fin M)} (hα : ∀ m, 0 < α.weights m)
    {α_star : StdSimplex ℝ≥0 (Fin M)}
    (hstar : ∀ m, (α_star.weights m : ℝ) = w m / ∑ m', w m') :
    (-∑ m : Fin M, w m * log (α_star.weights m : ℝ) ≤
      -∑ m : Fin M, w m * log (α.weights m : ℝ)) ∧
    (-∑ m : Fin M, w m * log (α.weights m : ℝ) =
        -∑ m : Fin M, w m * log (α_star.weights m : ℝ) ↔ α = α_star) := by
  set W := ∑ m' : Fin M, w m'
  have hW : 0 < W := Finset.sum_pos (fun m _ ↦ hw m) Finset.univ_nonempty
  have hstar_pos (m : Fin M) : 0 < (α_star.weights m : ℝ) := by
    rw [hstar m]; exact div_pos (hw m) hW
  have hα_pos (m : Fin M) : 0 < (α.weights m : ℝ) := NNReal.coe_pos.mpr (hα m)
  have hwm (m : Fin M) : W * (α_star.weights m : ℝ) = w m := by
    rw [hstar m, mul_div_cancel₀ _ hW.ne']
  have hpt (m : Fin M) :
      w m * (log (α.weights m : ℝ) - log (α_star.weights m : ℝ)) ≤
        W * ((α.weights m : ℝ) - (α_star.weights m : ℝ)) := by
    have hle := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (hα_pos m) (hstar_pos m))) (hw m).le
    rw [← log_div (hα_pos m).ne' (hstar_pos m).ne']
    refine hle.trans_eq ?_
    rw [← hwm m, mul_assoc, mul_sub, mul_div_cancel₀ _ (hstar_pos m).ne', mul_one]
  have hsum_zero : ∑ m : Fin M, W * ((α.weights m : ℝ) - (α_star.weights m : ℝ)) = 0 := by
    have h1 : ∑ m : Fin M, (α.weights m : ℝ) = 1 := by exact_mod_cast α.total_of_fintype
    have h2 : ∑ m : Fin M, (α_star.weights m : ℝ) = 1 := by
      exact_mod_cast α_star.total_of_fintype
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2, sub_self, mul_zero]
  have hsum_diff : ∑ m : Fin M, w m * log (α.weights m : ℝ) -
      ∑ m : Fin M, w m * log (α_star.weights m : ℝ) =
      ∑ m : Fin M, w m * (log (α.weights m : ℝ) - log (α_star.weights m : ℝ)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ (mul_sub _ _ _).symm
  have hmain : ∑ m : Fin M, w m * (log (α.weights m : ℝ) - log (α_star.weights m : ℝ)) ≤ 0 :=
    (Finset.sum_le_sum fun m _ ↦ hpt m).trans_eq hsum_zero
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hsum_eq : ∑ m : Fin M, w m * (log (α.weights m : ℝ) - log (α_star.weights m : ℝ)) =
      ∑ m : Fin M, W * ((α.weights m : ℝ) - (α_star.weights m : ℝ)) := by linarith
  have hall := (Finset.sum_eq_sum_iff_of_le fun m _ ↦ hpt m).mp hsum_eq
  refine StdSimplex.ext (Finsupp.ext fun m ↦ NNReal.eq ?_)
  have hm := hall m (Finset.mem_univ m)
  rw [← log_div (hα_pos m).ne' (hstar_pos m).ne', ← hwm m] at hm
  have hlog : log ((α.weights m : ℝ) / (α_star.weights m : ℝ)) =
      (α.weights m : ℝ) / (α_star.weights m : ℝ) - 1 := by
    have hcancel : W * (α_star.weights m : ℝ) *
        log ((α.weights m : ℝ) / (α_star.weights m : ℝ)) =
        W * (α_star.weights m : ℝ) *
          ((α.weights m : ℝ) / (α_star.weights m : ℝ) - 1) := by
      refine hm.trans ?_
      field_simp [(hstar_pos m).ne']
    exact mul_left_cancel₀ (mul_pos hW (hstar_pos m)).ne' hcancel
  exact (div_eq_one_iff_eq (hstar_pos m).ne').mp
    ((log_eq_sub_one_iff_of_pos (div_pos (hα_pos m) (hstar_pos m))).mp hlog)

private lemma sum_mul_sub_sq_decomp {b : ℕ} (w x : Fin b → ℝ) {W : ℝ}
    (hW : W = ∑ i : Fin b, w i) (hW0 : W ≠ 0) (μ : ℝ) :
    ∑ i : Fin b, w i * (x i - μ) ^ 2 =
      ∑ i : Fin b, w i * (x i - (∑ i' : Fin b, w i' * x i') / W) ^ 2 +
        W * (μ - (∑ i' : Fin b, w i' * x i') / W) ^ 2 := by
  set μs := (∑ i' : Fin b, w i' * x i') / W
  have hpt (i : Fin b) : w i * (x i - μ) ^ 2 =
      w i * (x i - μs) ^ 2 + 2 * (μs - μ) * (w i * x i - w i * μs) + w i * (μ - μs) ^ 2 := by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← hW]
  have hlin : (∑ i : Fin b, w i * x i) - W * μs = 0 := by
    dsimp [μs]; rw [mul_div_cancel₀ _ hW0, sub_self]
  rw [hlin, mul_zero, add_zero]

private lemma mul_log_add_div_min {a s v : ℝ} (ha : 0 < a) (hs : 0 < s) (hv : 0 < v) :
    (a * log (s / a) + s / (s / a) ≤ a * log v + s / v) ∧
    (a * log v + s / v = a * log (s / a) + s / (s / a) ↔ v = s / a) := by
  set vs := s / a
  have hvs : 0 < vs := div_pos hs ha
  have hr : 0 < vs / v := div_pos hvs hv
  have hdiff : (a * log v + s / v) - (a * log vs + s / vs) = a * (vs / v - 1 - log (vs / v)) := by
    have hsvs : s / vs = a := div_div_cancel₀ hs.ne'
    have hsv : s / v = a * (vs / v) := by
      dsimp [vs]; rw [← mul_div_assoc, mul_div_cancel₀ _ ha.ne']
    rw [hsvs, hsv, log_div hvs.ne' hv.ne']; ring
  have hge : 0 ≤ a * (vs / v - 1 - log (vs / v)) :=
    mul_nonneg ha.le (sub_nonneg.mpr (log_le_sub_one_of_pos hr))
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have h0 : vs / v - 1 - log (vs / v) = 0 :=
    (mul_eq_zero.mp (by linarith : a * (vs / v - 1 - log (vs / v)) = 0)).resolve_left ha.ne'
  have hr1 : vs / v = 1 := (log_eq_sub_one_iff_of_pos hr).mp (by linarith)
  exact ((div_eq_one_iff_eq hv.ne').mp hr1).symm

private lemma sum_losslessClassResp_mul {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (F : Fin b → Fin C → Fin M → ℝ) :
    ∑ i : Fin b, ∑ m : Fin M, ((γ i).weights m : ℝ) * F i (y i) m =
      ∑ c : Fin C, ∑ m : Fin M, ∑ i : Fin b, losslessClassResp y γ i c m * F i c m := by
  symm
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [losslessClassResp_def, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private lemma mul_log_div_eq {g a : ℝ} (hg : 0 ≤ g) (ha : 0 < a) :
    g * log (a / g) = g * log a - g * log g := by
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · simp
  · rw [log_div ha.ne' hg_pos.ne', mul_sub]

/-- Unique minimization of the simplex cross-entropy $-\sum_{m=1}^M b_{c,m} \log \alpha_{c,m}$
over positive-weight simplices at $\alpha_{c,m}^* = b_{c,m} / b_c$. -/
theorem losslessOptWeights_min {b C M : ℕ} [NeZero M] (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C)
    (hb : ∀ m : Fin M, 0 < losslessCompCount y γ c m)
    {α_c : StdSimplex ℝ≥0 (Fin M)} (hα : ∀ m : Fin M, 0 < α_c.weights m) :
    let hbc : 0 < losslessClassCount y γ c :=
      (losslessClassCount_def y γ c).symm ▸ Finset.sum_pos (fun m _ ↦ hb m) Finset.univ_nonempty
    (-∑ m : Fin M, losslessCompCount y γ c m *
        log ((losslessOptWeights y γ c hbc).weights m : ℝ) ≤
      -∑ m : Fin M, losslessCompCount y γ c m * log (α_c.weights m : ℝ)) ∧
    (-∑ m : Fin M, losslessCompCount y γ c m * log (α_c.weights m : ℝ) =
        -∑ m : Fin M, losslessCompCount y γ c m *
          log ((losslessOptWeights y γ c hbc).weights m : ℝ) ↔
      α_c = losslessOptWeights y γ c hbc) := by
  intro hbc
  exact neg_sum_mul_log_min hb hα fun m ↦ by
    rw [weights_losslessOptWeights_coe_apply, losslessClassCount_def]

private lemma mStep_unified_min {b C M d : ℕ} [NeZero M]
    (μ_x : Fin b → Fin d → ℝ) (B₁ B₂ : Fin C → Fin M → ℝ)
    (S₁ : Fin C → Fin M → Fin d → ℝ) (w₂ : Fin b → Fin C → Fin M → ℝ)
    {κ C₀ : ℝ} (hκ : 0 < κ) (hB₁ : ∀ c m, 0 < B₁ c m) (hB₂ : ∀ c m, 0 < B₂ c m)
    (hw₂_sum : ∀ c m, B₂ c m = ∑ i : Fin b, w₂ i c m)
    (hw₂_nn : ∀ i c m, 0 ≤ w₂ i c m) (hS₁ : ∀ c m j, 0 < S₁ c m j)
    {α_star : Fin C → StdSimplex ℝ≥0 (Fin M)}
    (hα_star : ∀ c m, ((α_star c).weights m : ℝ) = B₂ c m / ∑ m', B₂ c m')
    {Obj : (Fin C → StdSimplex ℝ≥0 (Fin M)) → (Fin C → Fin M → Fin d → ℝ) →
      (Fin C → Fin M → Fin d → ℝ≥0) → ℝ}
    (hObj : ∀ α μ v, (∀ c m, 0 < (α c).weights m) → (∀ c m j, v c m j ≠ 0) →
      Obj α μ v = C₀ + ∑ c : Fin C, (-∑ m : Fin M, B₂ c m * log ((α c).weights m : ℝ)) +
        κ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
          (B₁ c m * log (v c m j : ℝ) +
            (S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ c m j) ^ 2) / (v c m j : ℝ))) :
    let v_opt (μ : Fin C → Fin M → Fin d → ℝ) (c : Fin C) (m : Fin M) (j : Fin d) : ℝ≥0 :=
      Real.toNNReal ((S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ c m j) ^ 2) / B₁ c m)
    let μ_star (c : Fin C) (m : Fin M) (j : Fin d) : ℝ :=
      (∑ i : Fin b, w₂ i c m * μ_x i j) / B₂ c m
    (∀ μ c m j, v_opt μ c m j ≠ 0) ∧
    (∀ α μ_t v, (∀ c m, 0 < (α c).weights m) → (∀ c m j, v c m j ≠ 0) →
      Obj α_star μ_t (v_opt μ_t) ≤ Obj α μ_t v ∧
      (Obj α μ_t v = Obj α_star μ_t (v_opt μ_t) ↔ α = α_star ∧ v = v_opt μ_t)) ∧
    (∀ α μ v, (∀ c m, 0 < (α c).weights m) → (∀ c m j, v c m j ≠ 0) →
      Obj α_star μ_star (v_opt μ_star) ≤ Obj α μ v ∧
      (Obj α μ v = Obj α_star μ_star (v_opt μ_star) ↔
        α = α_star ∧ μ = μ_star ∧ v = v_opt μ_star)) := by
  intro v_opt μ_star
  have hS_pos (μ : Fin C → Fin M → Fin d → ℝ) (c : Fin C) (m : Fin M) (j : Fin d) :
      0 < S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ c m j) ^ 2 :=
    add_pos_of_pos_of_nonneg (hS₁ c m j)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw₂_nn i c m) (sq_nonneg _))
  have hv_opt_ne (μ : Fin C → Fin M → Fin d → ℝ) (c : Fin C) (m : Fin M) (j : Fin d) :
      v_opt μ c m j ≠ 0 :=
    (Real.toNNReal_pos.mpr (div_pos (hS_pos μ c m j) (hB₁ c m))).ne'
  have hv_opt_coe (μ : Fin C → Fin M → Fin d → ℝ) (c : Fin C) (m : Fin M) (j : Fin d) :
      (v_opt μ c m j : ℝ) =
        (S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ c m j) ^ 2) / B₁ c m :=
    Real.coe_toNNReal _ (div_pos (hS_pos μ c m j) (hB₁ c m)).le
  have hα_star_pos (c : Fin C) (m : Fin M) : 0 < (α_star c).weights m := by
    rw [← NNReal.coe_pos, hα_star c m]
    exact div_pos (hB₂ c m) (Finset.sum_pos (fun m' _ ↦ hB₂ c m') Finset.univ_nonempty)
  have hfixed : ∀ α μ_t v, (∀ c m, 0 < (α c).weights m) → (∀ c m j, v c m j ≠ 0) →
      Obj α_star μ_t (v_opt μ_t) ≤ Obj α μ_t v ∧
      (Obj α μ_t v = Obj α_star μ_t (v_opt μ_t) ↔ α = α_star ∧ v = v_opt μ_t) := by
    intro α μ_t v hα hv
    rw [hObj α μ_t v hα hv, hObj α_star μ_t (v_opt μ_t) hα_star_pos (hv_opt_ne μ_t)]
    have hα_min (c : Fin C) := neg_sum_mul_log_min (hB₂ c) (hα c) (hα_star c)
    have hv_min (c : Fin C) (m : Fin M) (j : Fin d) :=
      mul_log_add_div_min (hB₁ c m) (hS_pos μ_t c m j)
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv c m j)))
    have hsum_α : ∑ c : Fin C, (-∑ m : Fin M, B₂ c m * log ((α_star c).weights m : ℝ)) ≤
        ∑ c : Fin C, (-∑ m : Fin M, B₂ c m * log ((α c).weights m : ℝ)) :=
      Finset.sum_le_sum fun c _ ↦ (hα_min c).1
    have hpt_v (c : Fin C) (m : Fin M) (j : Fin d) :
        B₁ c m * log (v_opt μ_t c m j : ℝ) +
          (S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ_t c m j) ^ 2) /
            (v_opt μ_t c m j : ℝ) ≤
        B₁ c m * log (v c m j : ℝ) +
          (S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ_t c m j) ^ 2) / (v c m j : ℝ) := by
      rw [hv_opt_coe]; exact (hv_min c m j).1
    have hsum_v : ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
          (B₁ c m * log (v_opt μ_t c m j : ℝ) +
            (S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ_t c m j) ^ 2) /
              (v_opt μ_t c m j : ℝ)) ≤
        ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
          (B₁ c m * log (v c m j : ℝ) +
            (S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ_t c m j) ^ 2) /
              (v c m j : ℝ)) :=
      Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun m _ ↦
        Finset.sum_le_sum fun j _ ↦ hpt_v c m j
    have hkv : κ * _ ≤ κ * _ := mul_le_mul_of_nonneg_left hsum_v hκ.le
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩⟩
    have heq_α : ∑ c : Fin C, (-∑ m : Fin M, B₂ c m * log ((α c).weights m : ℝ)) =
        ∑ c : Fin C, (-∑ m : Fin M, B₂ c m * log ((α_star c).weights m : ℝ)) := by linarith
    have heq_v : ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
          (B₁ c m * log (v c m j : ℝ) +
            (S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ_t c m j) ^ 2) / (v c m j : ℝ)) =
        ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
          (B₁ c m * log (v_opt μ_t c m j : ℝ) +
            (S₁ c m j + ∑ i : Fin b, w₂ i c m * (μ_x i j - μ_t c m j) ^ 2) /
              (v_opt μ_t c m j : ℝ)) :=
      mul_left_cancel₀ hκ.ne' (by linarith)
    have hα_eq : α = α_star := funext fun c ↦ (hα_min c).2.mp
      ((Finset.sum_eq_sum_iff_of_le fun c' _ ↦ (hα_min c').1).mp heq_α.symm c
        (Finset.mem_univ c)).symm
    have hv_c := (Finset.sum_eq_sum_iff_of_le fun c' _ ↦ Finset.sum_le_sum fun m' _ ↦
      Finset.sum_le_sum fun j' _ ↦ hpt_v c' m' j').mp heq_v.symm
    refine ⟨hα_eq, funext fun c ↦ funext fun m ↦ funext fun j ↦ NNReal.eq ?_⟩
    have hv_m := (Finset.sum_eq_sum_iff_of_le fun m' _ ↦ Finset.sum_le_sum fun j' _ ↦
      hpt_v c m' j').mp (hv_c c (Finset.mem_univ c)) m (Finset.mem_univ m)
    have hv_j := (Finset.sum_eq_sum_iff_of_le fun j' _ ↦ hpt_v c m j').mp hv_m j
      (Finset.mem_univ j)
    rw [hv_opt_coe] at hv_j ⊢
    exact (hv_min c m j).2.mp hv_j.symm
  refine ⟨hv_opt_ne, hfixed, fun α μ v hα hv ↦ ?_⟩
  have hμ_diff : Obj α μ v - Obj α μ_star v =
      κ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
        B₂ c m * (μ c m j - μ_star c m j) ^ 2 / (v c m j : ℝ) := by
    rw [hObj α μ v hα hv, hObj α μ_star v hα hv]
    have hq (c : Fin C) (m : Fin M) (j : Fin d) :
        ∑ i : Fin b, w₂ i c m * (μ_x i j - μ c m j) ^ 2 =
          ∑ i : Fin b, w₂ i c m * (μ_x i j - μ_star c m j) ^ 2 +
            B₂ c m * (μ c m j - μ_star c m j) ^ 2 :=
      sum_mul_sub_sq_decomp (fun i ↦ w₂ i c m) (fun i ↦ μ_x i j) (hw₂_sum c m)
        (hB₂ c m).ne' (μ c m j)
    simp_rw [hq]
    have hsub (A B D : ℝ) : C₀ + A + κ * B - (C₀ + A + κ * D) = κ * (B - D) := by ring
    rw [hsub]
    congr 1
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm_nn (c : Fin C) (m : Fin M) (j : Fin d) :
      0 ≤ B₂ c m * (μ c m j - μ_star c m j) ^ 2 / (v c m j : ℝ) :=
    div_nonneg (mul_nonneg (hB₂ c m).le (sq_nonneg _)) (NNReal.coe_nonneg _)
  have hμ_ge : Obj α μ_star v ≤ Obj α μ v := by
    have hnn : 0 ≤ κ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
        B₂ c m * (μ c m j - μ_star c m j) ^ 2 / (v c m j : ℝ) :=
      mul_nonneg hκ.le (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun m _ ↦
        Finset.sum_nonneg fun j _ ↦ hterm_nn c m j)
    linarith
  obtain ⟨hfix_le, hfix_iff⟩ := hfixed α μ_star v hα hv
  refine ⟨hfix_le.trans hμ_ge,
    ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by subst h1; subst h2; subst h3; rfl⟩⟩
  have h1 : Obj α μ_star v = Obj α_star μ_star (v_opt μ_star) := by linarith
  obtain ⟨hα_eq, hv_eq⟩ := hfix_iff.mp h1
  have h0 : ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
      B₂ c m * (μ c m j - μ_star c m j) ^ 2 / (v c m j : ℝ) = 0 :=
    mul_left_cancel₀ hκ.ne' (by linarith : κ * _ = κ * 0)
  have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nn c m j).mp h0
  refine ⟨hα_eq, funext fun c ↦ funext fun m ↦ funext fun j ↦ ?_, hv_eq⟩
  have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ Finset.sum_nonneg fun j' _ ↦
    hterm_nn c m' j').mp (hc0 c (Finset.mem_univ c)) m (Finset.mem_univ m)
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nn c m j').mp hm0 j
    (Finset.mem_univ j)
  have hv_pos : 0 < (v c m j : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv c m j))
  have hsq0 : (μ c m j - μ_star c m j) ^ 2 = 0 :=
    ((mul_eq_zero.mp ((div_eq_zero_iff.mp hj0).resolve_right hv_pos.ne')).resolve_left
      (hB₂ c m).ne')
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma losslessDVar_decomp {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (γ : Fin b → StdSimplex ℝ≥0 (Fin M))
    {α : Fin C → StdSimplex ℝ≥0 (Fin M)} (hα : ∀ c m, 0 < (α c).weights m)
    (μ : Fin C → Fin M → Fin d → ℝ) {v : Fin C → Fin M → Fin d → ℝ≥0}
    (hv : ∀ c m j, v c m j ≠ 0) :
    losslessDVar y μ_x v_x γ α μ v =
      (∑ i : Fin b, ∑ m : Fin M, ((γ i).weights m : ℝ) *
          (log ((γ i).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d, (-log (v_x i j : ℝ) - 1))) +
        ∑ c : Fin C, (-∑ m : Fin M, losslessCompCount y γ c m * log ((α c).weights m : ℝ)) +
        2⁻¹ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
          (losslessCompCount y γ c m * log (v c m j : ℝ) +
            ((∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) +
              ∑ i : Fin b, losslessClassResp y γ i c m * (μ_x i j - μ c m j) ^ 2) /
              (v c m j : ℝ)) := by
  rw [losslessDVar_def]
  have hterm (i : Fin b) (m : Fin M) :
      ((γ i).weights m : ℝ) *
        ((klDiv (diagGaussianMeasure (μ_x i) (v_x i))
            (diagGaussianMeasure (μ (y i) m) (v (y i) m))).toReal -
          log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ))) =
      ((γ i).weights m : ℝ) *
          (log ((γ i).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d, (-log (v_x i j : ℝ) - 1)) +
        ((γ i).weights m : ℝ) *
          (-log ((α (y i)).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d,
            (log (v (y i) m j : ℝ) +
              ((v_x i j : ℝ) + (μ_x i j - μ (y i) m j) ^ 2) / (v (y i) m j : ℝ))) := by
    rw [toReal_klDiv_diagGaussianMeasure (μ_x i) (μ (y i) m) (hv_x i) (hv (y i) m), mul_sub,
      mul_log_div_eq (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr (hα (y i) m))]
    have hlog_sum : ∑ j : Fin d, (log ((v (y i) m j : ℝ) / v_x i j) +
        ((v_x i j : ℝ) + (μ_x i j - μ (y i) m j) ^ 2) / v (y i) m j - 1) =
        ∑ j : Fin d, ((-log (v_x i j : ℝ) - 1) +
          (log (v (y i) m j : ℝ) +
            ((v_x i j : ℝ) + (μ_x i j - μ (y i) m j) ^ 2) / v (y i) m j)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [log_div (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv (y i) m j))).ne'
          (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_x i j))).ne']; ring
    rw [hlog_sum, Finset.sum_add_distrib]; ring
  simp_rw [hterm]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  congr 1
  rw [sum_losslessClassResp_mul y γ (fun i c m ↦
    -log ((α c).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d,
      (log (v c m j : ℝ) + ((v_x i j : ℝ) + (μ_x i j - μ c m j) ^ 2) / (v c m j : ℝ)))]
  have hsplit : ∀ c m, ∑ i : Fin b, losslessClassResp y γ i c m *
      (-log ((α c).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d,
        (log (v c m j : ℝ) + ((v_x i j : ℝ) + (μ_x i j - μ c m j) ^ 2) / (v c m j : ℝ))) =
      -(losslessCompCount y γ c m * log ((α c).weights m : ℝ)) +
        2⁻¹ * ∑ j : Fin d, (losslessCompCount y γ c m * log (v c m j : ℝ) +
          ((∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) +
            ∑ i : Fin b, losslessClassResp y γ i c m * (μ_x i j - μ c m j) ^ 2) /
            (v c m j : ℝ)) := by
    intro c m
    simp_rw [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul,
      ← losslessCompCount_def]
    congr 1
    simp_rw [mul_left_comm _ (2⁻¹ : ℝ), ← Finset.mul_sum]
    congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, ← losslessCompCount_def]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_div_assoc', mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
  simp_rw [Finset.sum_add_distrib]

/-- Closed-form M-step optimality for `losslessDVar`: both fixed-$\mu^{(t)}$ variance/weight
minimization and joint global minimization over all $(\alpha, \mu, v > 0)$. -/
theorem losslessDVar_mStep_optimality {b C M d : ℕ} [NeZero M]
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (γ : Fin b → StdSimplex ℝ≥0 (Fin M))
    (hb : ∀ c m, 0 < losslessCompCount y γ c m) :
    let hbc (c : Fin C) : 0 < losslessClassCount y γ c :=
      (losslessClassCount_def y γ c).symm ▸ Finset.sum_pos (fun m _ ↦ hb c m) Finset.univ_nonempty
    let α_star (c : Fin C) := losslessOptWeights y γ c (hbc c)
    let μ_star := losslessOptMean y μ_x γ
    let v_joint := losslessJointOptVar y μ_x v_x γ
    (∀ μ_t c m j, losslessOptVar y μ_x v_x γ μ_t c m j ≠ 0) ∧
    (∀ α μ_t v, (∀ c m, 0 < (α c).weights m) → (∀ c m j, v c m j ≠ 0) →
      losslessDVar y μ_x v_x γ α_star μ_t (losslessOptVar y μ_x v_x γ μ_t) ≤
        losslessDVar y μ_x v_x γ α μ_t v ∧
      (losslessDVar y μ_x v_x γ α μ_t v =
          losslessDVar y μ_x v_x γ α_star μ_t (losslessOptVar y μ_x v_x γ μ_t) ↔
        α = α_star ∧ v = losslessOptVar y μ_x v_x γ μ_t)) ∧
    (∀ α μ v, (∀ c m, 0 < (α c).weights m) → (∀ c m j, v c m j ≠ 0) →
      losslessDVar y μ_x v_x γ α_star μ_star v_joint ≤ losslessDVar y μ_x v_x γ α μ v ∧
      (losslessDVar y μ_x v_x γ α μ v = losslessDVar y μ_x v_x γ α_star μ_star v_joint ↔
        α = α_star ∧ μ = μ_star ∧ v = v_joint)) := by
  intro hbc α_star μ_star v_joint
  have hS₁ (c : Fin C) (m : Fin M) (j : Fin d) :
      0 < ∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ) := by
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin b)), 0 < losslessClassResp y γ i c m := by
      by_contra! hle
      exact (hb c m).not_ge (by rw [losslessCompCount_def]; exact Finset.sum_nonpos hle)
    obtain ⟨i₀, hi₀, hpos₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (losslessClassResp_nonneg y γ i c m)
      (NNReal.coe_nonneg _)) ⟨i₀, hi₀, mul_pos hpos₀
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_x i₀ j)))⟩
  have hunif := mStep_unified_min μ_x (losslessCompCount y γ) (losslessCompCount y γ)
    (fun c m j ↦ ∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ))
    (losslessClassResp y γ) (by norm_num : (0 : ℝ) < 2⁻¹) hb hb
    (fun c m ↦ losslessCompCount_def y γ c m) (losslessClassResp_nonneg y γ) hS₁
    (α_star := α_star) (fun c m ↦ by
      rw [weights_losslessOptWeights_coe_apply, losslessClassCount_def])
    (Obj := fun α μ v ↦ losslessDVar y μ_x v_x γ α μ v)
    (fun α μ v hα hv ↦ losslessDVar_decomp y μ_x hv_x γ hα μ hv)
  have hv_eq (μ_t : Fin C → Fin M → Fin d → ℝ) :
      (fun c m j ↦ Real.toNNReal (((∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) +
        ∑ i : Fin b, losslessClassResp y γ i c m * (μ_x i j - μ_t c m j) ^ 2) /
          losslessCompCount y γ c m)) = losslessOptVar y μ_x v_x γ μ_t := by
    ext c m j; rw [losslessOptVar_def, ← Finset.sum_add_distrib]
    congr 1; congr 1; congr 1; exact Finset.sum_congr rfl fun (i : Fin b) _ ↦
      (mul_add (losslessClassResp y γ i c m) (v_x i j : ℝ) ((μ_x i j - μ_t c m j) ^ 2)).symm
  have hμ_eq : (fun c m j ↦ (∑ i : Fin b, losslessClassResp y γ i c m * μ_x i j) /
      losslessCompCount y γ c m) = μ_star := rfl
  rcases hunif with ⟨h1, h2, h3⟩
  refine ⟨fun μ_t c m j ↦ hv_eq μ_t ▸ h1 μ_t c m j,
    fun α μ_t v hα hv ↦ by simpa only [hv_eq μ_t] using h2 α μ_t v hα hv,
    fun α μ v hα hv ↦ by
      have h3' := h3 α μ v hα hv
      rw [hμ_eq] at h3'
      dsimp only at h3'
      rw [hv_eq μ_star, ← losslessJointOptVar_def] at h3'; exact h3'⟩

/-- Exact Bromiley exponential-over-root formula for $t_{i,m}$. -/
theorem diagGaussianProductIntegral_lossless_eq {d : ℕ}
    (μ_p μ_q : Fin d → ℝ) {v_p v_q : Fin d → ℝ≥0} (hv_q : ∀ j, v_q j ≠ 0) :
    diagGaussianProductIntegral μ_p μ_q v_p v_q =
      exp (-∑ j : Fin d, (μ_p j - μ_q j) ^ 2 / (2 * ((v_p j : ℝ) + v_q j))) /
        sqrt (∏ j : Fin d, (2 * π * ((v_p j : ℝ) + v_q j))) :=
  diagGaussianProductIntegral_eq_exp_div_sqrt μ_p μ_q fun j ↦
    add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _)
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_q j)))

/-- Simplified Gaussian product integral $t'_{i,m}$ omitting encoder variance in the sum. -/
noncomputable def losslessSimpProdIntegral {d : ℕ}
    (μ_p μ_q : Fin d → ℝ) (v_q : Fin d → ℝ≥0) : ℝ :=
  exp (-∑ j : Fin d, (μ_p j - μ_q j) ^ 2 / (2 * (v_q j : ℝ))) /
    sqrt (∏ j : Fin d, (2 * π * (v_q j : ℝ)))

/-- Definitional unfolding of `losslessSimpProdIntegral`. -/
theorem losslessSimpProdIntegral_def {d : ℕ}
    (μ_p μ_q : Fin d → ℝ) (v_q : Fin d → ℝ≥0) :
    losslessSimpProdIntegral μ_p μ_q v_q =
      exp (-∑ j : Fin d, (μ_p j - μ_q j) ^ 2 / (2 * (v_q j : ℝ))) /
        sqrt (∏ j : Fin d, (2 * π * (v_q j : ℝ))) := by rfl

/-- Exact lossless product lower bound $D_{\mathrm{prod}}^{\mathrm{exact}}$ using Bromiley
product integrals $t_{i,m}$. -/
noncomputable def losslessDProdExact {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) : ℝ :=
  -∑ i : Fin b, ((1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_x i j : ℝ)) +
    log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
      diagGaussianProductIntegral (μ_x i) (μ (y i) m) (v_x i) (v (y i) m)))

/-- Definitional unfolding of `losslessDProdExact`. -/
theorem losslessDProdExact_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) :
    losslessDProdExact y μ_x v_x α μ v =
      -∑ i : Fin b, ((1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_x i j : ℝ)) +
        log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
          diagGaussianProductIntegral (μ_x i) (μ (y i) m) (v_x i) (v (y i) m))) := by rfl

/-- `losslessDProdExact` is an exact lower bound on the mini-batch KL regularizer. -/
theorem losslessDProdExact_le_sum_toReal_klDiv {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) {v : Fin C → Fin M → Fin d → ℝ≥0}
    (hv : ∀ c m j, v c m j ≠ 0) :
    losslessDProdExact y μ_x v_x α μ v ≤
      ∑ i : Fin b, (klDiv (diagGaussianMeasure (μ_x i) (v_x i))
        (diagGaussianMixture (α (y i)) (μ (y i)) (v (y i)))).toReal := by
  rw [losslessDProdExact_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlo := (gaussMixtureKl_sandwich (μ_x i) (hv_x i) (α (y i)) (μ (y i)) (hv (y i))).1
  rw [gaussMixtureKlProdBound_def] at hlo; linarith

/-- Simplified lossless $D_{\mathrm{prod}}$ regularizer using $t'_{i,m}$. -/
noncomputable def losslessDProd {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) : ℝ :=
  -∑ i : Fin b, ((1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_x i j : ℝ)) +
    log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
      losslessSimpProdIntegral (μ_x i) (μ (y i) m) (v (y i) m)))

/-- Definitional unfolding of `losslessDProd`. -/
theorem losslessDProd_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) :
    losslessDProd y μ_x v_x α μ v =
      -∑ i : Fin b, ((1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_x i j : ℝ)) +
        log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
          losslessSimpProdIntegral (μ_x i) (μ (y i) m) (v (y i) m))) := by rfl

/-- Lossless average regularizer $D_{\mathrm{est}} = (D_{\mathrm{var}} + D_{\mathrm{prod}})/2$. -/
noncomputable def losslessDEst {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) : ℝ :=
  (losslessDVar y μ_x v_x γ α μ v + losslessDProd y μ_x v_x α μ v) / 2

/-- Definitional unfolding of `losslessDEst`. -/
theorem losslessDEst_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) :
    losslessDEst y μ_x v_x γ α μ v =
      (losslessDVar y μ_x v_x γ α μ v + losslessDProd y μ_x v_x α μ v) / 2 := by rfl

/-- Collapsed evaluation of `losslessDEst` at `losslessEResp`. -/
theorem losslessDEst_losslessEResp {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) {v : Fin C → Fin M → Fin d → ℝ≥0}
    (hv : ∀ c m j, v c m j ≠ 0) :
    losslessDEst y μ_x v_x (losslessEResp y μ_x v_x α μ v) α μ v =
      (losslessCollapsedVarReg y μ_x v_x α μ v + losslessDProd y μ_x v_x α μ v) / 2 := by
  have hsupp (i : Fin b) (m : Fin M) (hm : 0 < (losslessEResp y μ_x v_x α μ v i).weights m) :
      0 < (α (y i)).weights m := by
    obtain ⟨m₀, hm₀⟩ := (α (y i)).support_weights_nonempty
    exact ((weights_klVariationalResp_pos_iff ⟨m₀, pos_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp hm₀), klDiv_diagGaussianMeasure_ne_top _ _ (hv_x i)
        (hv (y i) m₀)⟩ m).mp hm).1
  rw [losslessDEst_def, (losslessDVar_eStep_optimality y μ_x hv_x hsupp μ hv).2.1]

/-- Unnormalized product responsibility weight $\eta_{i,m} = \alpha_{y_i, m}^{(t)}
\exp(-\sum_{j=1}^d (\mu_{x_i, j} - \mu_{y_i, m, j}^{(t)})^2 / (2 \sigma_{y_i, m, j}^{(t)2}))$. -/
noncomputable def losslessProdUnnorm {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (α_t : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ_t : Fin C → Fin M → Fin d → ℝ) (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (i : Fin b) (m : Fin M) : ℝ :=
  ((α_t (y i)).weights m : ℝ) *
    exp (-∑ j : Fin d, (μ_x i j - μ_t (y i) m j) ^ 2 / (2 * (v_t (y i) m j : ℝ)))

/-- Definitional unfolding of `losslessProdUnnorm`. -/
theorem losslessProdUnnorm_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (α_t : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ_t : Fin C → Fin M → Fin d → ℝ) (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (i : Fin b) (m : Fin M) :
    losslessProdUnnorm y μ_x α_t μ_t v_t i m =
      ((α_t (y i)).weights m : ℝ) *
        exp (-∑ j : Fin d, (μ_x i j - μ_t (y i) m j) ^ 2 / (2 * (v_t (y i) m j : ℝ))) := by rfl

/-- Normalized product responsibility simplex $\beta_i$ with weights $\eta_{i,m} /
\sum_{m'} \eta_{i,m'}$. -/
noncomputable def losslessProdResp {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (α_t : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ_t : Fin C → Fin M → Fin d → ℝ) (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (i : Fin b) : StdSimplex ℝ≥0 (Fin M) where
  weights := Finsupp.equivFunOnFinite.symm fun m ↦
    Real.toNNReal (losslessProdUnnorm y μ_x α_t μ_t v_t i m) /
      ∑ m' : Fin M, Real.toNNReal (losslessProdUnnorm y μ_x α_t μ_t v_t i m')
  nonneg _ := by simp
  total := by
    obtain ⟨m₀, hm₀⟩ := (α_t (y i)).support_weights_nonempty
    have hnn (m : Fin M) : 0 ≤ losslessProdUnnorm y μ_x α_t μ_t v_t i m :=
      mul_nonneg (NNReal.coe_nonneg _) (exp_pos _).le
    have hpos : 0 < ∑ m' : Fin M, losslessProdUnnorm y μ_x α_t μ_t v_t i m' :=
      Finset.sum_pos' (fun m _ ↦ hnn m) ⟨m₀, Finset.mem_univ m₀, mul_pos
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀))) (exp_pos _)⟩
    have hcoe : ((∑ m' : Fin M,
        Real.toNNReal (losslessProdUnnorm y μ_x α_t μ_t v_t i m') : ℝ≥0) : ℝ) =
        ∑ m' : Fin M, losslessProdUnnorm y μ_x α_t μ_t v_t i m' := by
      rw [NNReal.coe_sum]; exact Finset.sum_congr rfl fun m' _ ↦ Real.coe_toNNReal _ (hnn m')
    have hZ := NNReal.coe_ne_zero.mp (hcoe.trans_ne hpos.ne')
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ

/-- Definitional unfolding of `losslessProdResp`. -/
theorem losslessProdResp_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (α_t : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ_t : Fin C → Fin M → Fin d → ℝ) (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (i : Fin b) :
    (losslessProdResp y μ_x α_t μ_t v_t i).weights = Finsupp.equivFunOnFinite.symm fun m ↦
      Real.toNNReal (losslessProdUnnorm y μ_x α_t μ_t v_t i m) /
        ∑ m' : Fin M, Real.toNNReal (losslessProdUnnorm y μ_x α_t μ_t v_t i m') := by rfl

/-- Real coordinate evaluation of `losslessProdResp`. -/
@[simp, grind =]
theorem weights_losslessProdResp_coe_apply {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (α_t : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ_t : Fin C → Fin M → Fin d → ℝ) (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (i : Fin b) (m : Fin M) :
    ((losslessProdResp y μ_x α_t μ_t v_t i).weights m : ℝ) =
      losslessProdUnnorm y μ_x α_t μ_t v_t i m /
        ∑ m' : Fin M, losslessProdUnnorm y μ_x α_t μ_t v_t i m' := by
  have hnn (m' : Fin M) : 0 ≤ losslessProdUnnorm y μ_x α_t μ_t v_t i m' :=
    mul_nonneg (NNReal.coe_nonneg _) (exp_pos _).le
  rw [losslessProdResp_def, Finsupp.equivFunOnFinite_symm_apply_apply, NNReal.coe_div,
    NNReal.coe_sum, Real.coe_toNNReal _ (hnn m)]
  congr 1; exact Finset.sum_congr rfl fun m' _ ↦ Real.coe_toNNReal _ (hnn m')

/-- Averaged responsibility simplex $\tilde{\gamma}_i = (\gamma_i + \beta_i) / 2$. -/
noncomputable def losslessTildeResp {b M : ℕ}
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (i : Fin b) : StdSimplex ℝ≥0 (Fin M) :=
  simplexConvexUpdate (γ i) (β i) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)

/-- Definitional unfolding of `losslessTildeResp`. -/
theorem losslessTildeResp_def {b M : ℕ}
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (i : Fin b) :
    losslessTildeResp γ β i = simplexConvexUpdate (γ i) (β i)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) := by rfl

/-- Class-gated identity $\tilde{\gamma}_{i,c,m} = (\gamma_{i,c,m} + \beta_{i,c,m}) / 2$. -/
@[simp, grind =]
theorem losslessClassResp_losslessTildeResp {b C M : ℕ} (y : Fin b → Fin C)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (i : Fin b) (c : Fin C) (m : Fin M) :
    losslessClassResp y (losslessTildeResp γ β) i c m =
      (losslessClassResp y γ i c m + losslessClassResp y β i c m) / 2 := by
  simp only [losslessClassResp_def, losslessTildeResp_def, weights_simplexConvexUpdate_coe_apply]
  split_ifs <;> ring

/-- Constant-normalizer $D_{\mathrm{est}}$ where the prefactor
$(\prod_j 2\pi v_{t, y_i, m, j})^{1/2}$ of $t'_{i,m}$ is frozen at $v_t$. -/
noncomputable def losslessDEstConstNorm {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) : ℝ :=
  (losslessDVar y μ_x v_x γ α μ v +
    (-∑ i : Fin b, ((1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_x i j : ℝ)) +
      log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
        (exp (-∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v (y i) m j : ℝ))) /
          sqrt (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ)))))))) / 2

/-- Definitional unfolding of `losslessDEstConstNorm`. -/
theorem losslessDEstConstNorm_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) :
    losslessDEstConstNorm y μ_x v_x v_t γ α μ v =
      (losslessDVar y μ_x v_x γ α μ v +
        (-∑ i : Fin b, ((1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_x i j : ℝ)) +
          log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
            (exp (-∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v (y i) m j : ℝ))) /
              sqrt (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ)))))))) / 2 := by rfl

/-- Constant-normalizer EM surrogate majorizer of `losslessDEstConstNorm` with frozen $v_t$ and
responsibilities $(\gamma, \beta)$. -/
noncomputable def losslessEstSurrogate {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) : ℝ :=
  (losslessDVar y μ_x v_x γ α μ v +
    (-∑ i : Fin b, (1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_x i j : ℝ)) +
      ∑ i : Fin b, ∑ m : Fin M, ((β i).weights m : ℝ) *
        ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v (y i) m j : ℝ))) +
          (1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) -
          log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))))) / 2

/-- Definitional unfolding of `losslessEstSurrogate`. -/
theorem losslessEstSurrogate_def {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) :
    losslessEstSurrogate y μ_x v_x v_t γ β α μ v =
      (losslessDVar y μ_x v_x γ α μ v +
        (-∑ i : Fin b, (1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_x i j : ℝ)) +
          ∑ i : Fin b, ∑ m : Fin M, ((β i).weights m : ℝ) *
            ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v (y i) m j : ℝ))) +
              (1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) -
              log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))))) / 2 := by rfl

/-- Majorization inequality `losslessDEstConstNorm ≤ losslessEstSurrogate` (and at $v = v_t$,
`losslessDEst ≤ losslessEstSurrogate`). -/
theorem losslessDEstConstNorm_le_losslessEstSurrogate {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    {v_t : Fin C → Fin M → Fin d → ℝ≥0} (hv_t : ∀ c m j, v_t c m j ≠ 0)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) {α : Fin C → StdSimplex ℝ≥0 (Fin M)}
    (hsupp : ∀ i m, 0 < (β i).weights m → 0 < (α (y i)).weights m)
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) :
    losslessDEstConstNorm y μ_x v_x v_t γ α μ v ≤
      losslessEstSurrogate y μ_x v_x v_t γ β α μ v ∧
    losslessDEst y μ_x v_x γ α μ v_t ≤
      losslessEstSurrogate y μ_x v_x v_t γ β α μ v_t := by
  have hmain (v' : Fin C → Fin M → Fin d → ℝ≥0) :
      losslessDEstConstNorm y μ_x v_x v_t γ α μ v' ≤
        losslessEstSurrogate y μ_x v_x v_t γ β α μ v' := by
    rw [losslessDEstConstNorm_def, losslessEstSurrogate_def]
    suffices hsum : ∑ i : Fin b, -log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
          (exp (-∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v' (y i) m j : ℝ))) /
            sqrt (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))))) ≤
        ∑ i : Fin b, ∑ m : Fin M, ((β i).weights m : ℝ) *
          ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v' (y i) m j : ℝ))) +
            (1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) -
            log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))) by
      rw [Finset.sum_add_distrib, neg_add]
      rw [Finset.sum_neg_distrib] at hsum; linarith
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let t (m : Fin M) : ℝ := exp (-∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 /
      (2 * (v' (y i) m j : ℝ))) / sqrt (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ)))
    have hprod_pos (m : Fin M) : 0 < ∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ)) :=
      Finset.prod_pos fun j _ ↦ mul_pos two_pi_pos
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_t (y i) m j)))
    have ht_pos (m : Fin M) : 0 < t m := div_pos (exp_pos _) (sqrt_pos.mpr (hprod_pos m))
    obtain ⟨m₀, hm₀⟩ := (β i).support_weights_nonempty
    have hm₀_pos : 0 < (β i).weights m₀ := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀)
    set S := ∑ m : Fin M, ((α (y i)).weights m : ℝ) * t m
    have hS_pos : 0 < S := Finset.sum_pos' (fun m _ ↦ mul_nonneg (NNReal.coe_nonneg _)
      (ht_pos m).le) ⟨m₀, Finset.mem_univ m₀,
        mul_pos (NNReal.coe_pos.mpr (hsupp i m₀ hm₀_pos)) (ht_pos m₀)⟩
    have hpt (m : Fin M) : ((β i).weights m : ℝ) *
        (-log S - ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v' (y i) m j : ℝ))) +
          (1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) -
          log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ)))) ≤
        (((α (y i)).weights m : ℝ) * t m) / S - ((β i).weights m : ℝ) := by
      by_cases hβ0 : (β i).weights m = 0
      · simp only [hβ0, NNReal.coe_zero, zero_mul, sub_zero]
        exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (ht_pos m).le) hS_pos.le
      · have hβ_pos : 0 < ((β i).weights m : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hβ0)
        have hα_pos : 0 < ((α (y i)).weights m : ℝ) :=
          NNReal.coe_pos.mpr (hsupp i m (pos_iff_ne_zero.mpr hβ0))
        set r := (((α (y i)).weights m : ℝ) * t m) / (((β i).weights m : ℝ) * S)
        have hr_pos : 0 < r := div_pos (mul_pos hα_pos (ht_pos m)) (mul_pos hβ_pos hS_pos)
        have hlog_r : log r = -log S -
            ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v' (y i) m j : ℝ))) +
              (1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) -
              log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))) := by
          dsimp [r, t]
          rw [log_div (mul_pos hα_pos (ht_pos m)).ne' (mul_pos hβ_pos hS_pos).ne',
            log_mul hα_pos.ne' (ht_pos m).ne', log_mul hβ_pos.ne' hS_pos.ne',
            log_div (exp_pos _).ne' (sqrt_pos.mpr (hprod_pos m)).ne', log_exp,
            log_sqrt (hprod_pos m).le, log_div hα_pos.ne' hβ_pos.ne']; ring
        rw [← hlog_r]
        have hle := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr_pos) hβ_pos.le
        refine hle.trans_eq ?_
        dsimp [r]; rw [mul_sub, mul_one]; field_simp [hβ_pos.ne']
    have hsum_le := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hpt m
    have hβ_one : ∑ m : Fin M, ((β i).weights m : ℝ) = 1 := by
      exact_mod_cast (β i).total_of_fintype
    have hrhs :
        ∑ m : Fin M, ((((α (y i)).weights m : ℝ) * t m) / S - ((β i).weights m : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hS_pos.ne', hβ_one, sub_self]
    have hlhs : ∑ m : Fin M, ((β i).weights m : ℝ) *
        (-log S - ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v' (y i) m j : ℝ))) +
          (1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) -
          log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ)))) =
        -log S - ∑ m : Fin M, ((β i).weights m : ℝ) *
          ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v' (y i) m j : ℝ))) +
            (1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) -
            log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hβ_one, one_mul]
    change -log S ≤ _
    linarith
  exact ⟨hmain v, hmain v_t⟩

/-- Closed-form variance update ${\sigma^*_{c,m,j}}^2 = \frac{1}{b_{c,m}} \sum_{i=1}^b
(\gamma_{i,c,m} \sigma_{x_i, j}^2 + 2 \tilde{\gamma}_{i,c,m}
(\mu_{x_i, j} - \mu_{c,m,j}^{(t)})^2)$ for `losslessEstSurrogate`. -/
noncomputable def losslessEstOptVar {b C M d : ℕ} (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (μ_t : Fin C → Fin M → Fin d → ℝ)
    (c : Fin C) (m : Fin M) (j : Fin d) : ℝ≥0 :=
  Real.toNNReal ((∑ i : Fin b, (losslessClassResp y γ i c m * (v_x i j : ℝ) +
    2 * losslessClassResp y (losslessTildeResp γ β) i c m * (μ_x i j - μ_t c m j) ^ 2)) /
      losslessCompCount y γ c m)

/-- Definitional unfolding of `losslessEstOptVar`. -/
theorem losslessEstOptVar_def {b C M d : ℕ} (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (μ_t : Fin C → Fin M → Fin d → ℝ)
    (c : Fin C) (m : Fin M) (j : Fin d) :
    losslessEstOptVar y μ_x v_x γ β μ_t c m j =
      Real.toNNReal ((∑ i : Fin b, (losslessClassResp y γ i c m * (v_x i j : ℝ) +
        2 * losslessClassResp y (losslessTildeResp γ β) i c m * (μ_x i j - μ_t c m j) ^ 2)) /
          losslessCompCount y γ c m) := by rfl

private lemma losslessEstSurrogate_decomp {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M))
    {α : Fin C → StdSimplex ℝ≥0 (Fin M)} (hα : ∀ c m, 0 < (α c).weights m)
    (μ : Fin C → Fin M → Fin d → ℝ) {v : Fin C → Fin M → Fin d → ℝ≥0}
    (hv : ∀ c m j, v c m j ≠ 0) :
    losslessEstSurrogate y μ_x v_x v_t γ β α μ v =
      2⁻¹ * ((∑ i : Fin b, ∑ m : Fin M, ((γ i).weights m : ℝ) *
          (log ((γ i).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d, (-log (v_x i j : ℝ) - 1))) -
        (∑ i : Fin b, (1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_x i j : ℝ))) +
        ∑ i : Fin b, ∑ m : Fin M, ((β i).weights m : ℝ) *
          ((1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) +
            log ((β i).weights m : ℝ))) +
      ∑ c : Fin C, (-∑ m : Fin M,
        losslessCompCount y (losslessTildeResp γ β) c m * log ((α c).weights m : ℝ)) +
      2⁻¹ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
        ((2⁻¹ * losslessCompCount y γ c m) * log (v c m j : ℝ) +
          ((2⁻¹ * ∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) +
            ∑ i : Fin b, losslessClassResp y (losslessTildeResp γ β) i c m *
              (μ_x i j - μ c m j) ^ 2) / (v c m j : ℝ)) := by
  rw [losslessEstSurrogate_def, losslessDVar_decomp y μ_x hv_x γ hα μ hv]
  have hβ_term (i : Fin b) (m : Fin M) :
      ((β i).weights m : ℝ) *
        ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v (y i) m j : ℝ))) +
          (1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) -
          log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))) =
      ((β i).weights m : ℝ) *
        ((1 / 2 : ℝ) * log (∏ j : Fin d, (2 * π * (v_t (y i) m j : ℝ))) +
          log ((β i).weights m : ℝ)) +
      ((β i).weights m : ℝ) *
        (-log ((α (y i)).weights m : ℝ) +
          ∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * (v (y i) m j : ℝ))) := by
    rw [mul_sub, mul_log_div_eq (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr (hα (y i) m))]; ring
  simp_rw [hβ_term]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_losslessClassResp_mul y β (fun i c m ↦
    -log ((α c).weights m : ℝ) +
      ∑ j : Fin d, (μ_x i j - μ c m j) ^ 2 / (2 * (v c m j : ℝ)))]
  have hβ_split : ∀ c m, ∑ i : Fin b, losslessClassResp y β i c m *
      (-log ((α c).weights m : ℝ) +
        ∑ j : Fin d, (μ_x i j - μ c m j) ^ 2 / (2 * (v c m j : ℝ))) =
      -(losslessCompCount y β c m * log ((α c).weights m : ℝ)) +
        ∑ j : Fin d, (∑ i : Fin b, losslessClassResp y β i c m * (μ_x i j - μ c m j) ^ 2) /
          (2 * (v c m j : ℝ)) := by
    intro c m
    simp_rw [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul,
      ← losslessCompCount_def]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [mul_div_assoc', ← Finset.sum_div]
  simp_rw [hβ_split]
  rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  have htilde_count (c : Fin C) (m : Fin M) :
      losslessCompCount y (losslessTildeResp γ β) c m =
        (losslessCompCount y γ c m + losslessCompCount y β c m) / 2 := by
    simp only [losslessCompCount_def, losslessClassResp_losslessTildeResp,
      ← Finset.sum_div, Finset.sum_add_distrib]
  have hα_comb : 2⁻¹ * ∑ c : Fin C, (-∑ m : Fin M,
        losslessCompCount y γ c m * log ((α c).weights m : ℝ)) +
      2⁻¹ * ∑ c : Fin C, ∑ m : Fin M,
        -(losslessCompCount y β c m * log ((α c).weights m : ℝ)) =
      ∑ c : Fin C, (-∑ m : Fin M,
        losslessCompCount y (losslessTildeResp γ β) c m * log ((α c).weights m : ℝ)) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_neg_distrib, ← neg_add, ← Finset.sum_add_distrib, mul_neg]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [htilde_count c m]; ring
  have hv_comb : 2⁻¹ * (2⁻¹ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
        (losslessCompCount y γ c m * log (v c m j : ℝ) +
          ((∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) +
            ∑ i : Fin b, losslessClassResp y γ i c m * (μ_x i j - μ c m j) ^ 2) /
            (v c m j : ℝ))) +
      2⁻¹ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
        (∑ i : Fin b, losslessClassResp y β i c m * (μ_x i j - μ c m j) ^ 2) /
          (2 * (v c m j : ℝ)) =
      2⁻¹ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
        ((2⁻¹ * losslessCompCount y γ c m) * log (v c m j : ℝ) +
          ((2⁻¹ * ∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) +
            ∑ i : Fin b, losslessClassResp y (losslessTildeResp γ β) i c m *
              (μ_x i j - μ c m j) ^ 2) / (v c m j : ℝ)) := by
    rw [← mul_add]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hq_sum : ∑ i : Fin b, losslessClassResp y (losslessTildeResp γ β) i c m *
          (μ_x i j - μ c m j) ^ 2 =
        2⁻¹ * (∑ i : Fin b, losslessClassResp y γ i c m * (μ_x i j - μ c m j) ^ 2 +
          ∑ i : Fin b, losslessClassResp y β i c m * (μ_x i j - μ c m j) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [losslessClassResp_losslessTildeResp]; ring
    have hv_ne : (v c m j : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hv c m j)
    rw [hq_sum]; field_simp [hv_ne]; ring
  linarith

/-- Closed-form M-step optimality for `losslessEstSurrogate`: both fixed-$\mu^{(t)}$
variance/weight minimization and joint global minimization over all $(\alpha, \mu, v > 0)$. -/
theorem losslessEstSurrogate_mStep_optimality {b C M d : ℕ} [NeZero M]
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (v_t : Fin C → Fin M → Fin d → ℝ≥0)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M))
    (hb : ∀ c m, 0 < losslessCompCount y γ c m) :
    let tildeγ := losslessTildeResp γ β
    let htilde_bc (c : Fin C) : 0 < losslessClassCount y tildeγ c := by
      rw [losslessClassCount_def]
      refine Finset.sum_pos (fun m _ ↦ ?_) Finset.univ_nonempty
      have hge : losslessCompCount y γ c m / 2 ≤ losslessCompCount y tildeγ c m := by
        simp only [losslessCompCount_def, tildeγ, losslessClassResp_losslessTildeResp,
          ← Finset.sum_div]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
          le_add_of_nonneg_right (losslessClassResp_nonneg y β i c m)) (by norm_num)
      linarith [hb c m]
    let α_star (c : Fin C) := losslessOptWeights y tildeγ c (htilde_bc c)
    let μ_star := losslessOptMean y μ_x tildeγ
    let v_joint := losslessEstOptVar y μ_x v_x γ β μ_star
    (∀ μ_0 c m j, losslessEstOptVar y μ_x v_x γ β μ_0 c m j ≠ 0) ∧
    (∀ α μ_0 v, (∀ c m, 0 < (α c).weights m) → (∀ c m j, v c m j ≠ 0) →
      losslessEstSurrogate y μ_x v_x v_t γ β α_star μ_0
          (losslessEstOptVar y μ_x v_x γ β μ_0) ≤
        losslessEstSurrogate y μ_x v_x v_t γ β α μ_0 v ∧
      (losslessEstSurrogate y μ_x v_x v_t γ β α μ_0 v =
          losslessEstSurrogate y μ_x v_x v_t γ β α_star μ_0
            (losslessEstOptVar y μ_x v_x γ β μ_0) ↔
        α = α_star ∧ v = losslessEstOptVar y μ_x v_x γ β μ_0)) ∧
    (∀ α μ v, (∀ c m, 0 < (α c).weights m) → (∀ c m j, v c m j ≠ 0) →
      losslessEstSurrogate y μ_x v_x v_t γ β α_star μ_star v_joint ≤
        losslessEstSurrogate y μ_x v_x v_t γ β α μ v ∧
      (losslessEstSurrogate y μ_x v_x v_t γ β α μ v =
          losslessEstSurrogate y μ_x v_x v_t γ β α_star μ_star v_joint ↔
        α = α_star ∧ μ = μ_star ∧ v = v_joint)) := by
  intro tildeγ htilde_bc α_star μ_star v_joint
  have hB₁ (c : Fin C) (m : Fin M) : 0 < 2⁻¹ * losslessCompCount y γ c m := by
    linarith [hb c m]
  have hB₂ (c : Fin C) (m : Fin M) : 0 < losslessCompCount y tildeγ c m := by
    have hge : losslessCompCount y γ c m / 2 ≤ losslessCompCount y tildeγ c m := by
      simp only [losslessCompCount_def, tildeγ, losslessClassResp_losslessTildeResp,
        ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
        le_add_of_nonneg_right (losslessClassResp_nonneg y β i c m)) (by norm_num)
    linarith [hb c m]
  have hS₁ (c : Fin C) (m : Fin M) (j : Fin d) :
      0 < 2⁻¹ * ∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ) := by
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin b)), 0 < losslessClassResp y γ i c m := by
      by_contra! hle
      exact (hb c m).not_ge (by rw [losslessCompCount_def]; exact Finset.sum_nonpos hle)
    obtain ⟨i₀, hi₀, hpos₀⟩ := hex
    exact mul_pos (by norm_num) (Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (losslessClassResp_nonneg y γ i c m) (NNReal.coe_nonneg _))
      ⟨i₀, hi₀, mul_pos hpos₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_x i₀ j)))⟩)
  have hunif := mStep_unified_min μ_x
    (fun c m ↦ 2⁻¹ * losslessCompCount y γ c m) (losslessCompCount y tildeγ)
    (fun c m j ↦ 2⁻¹ * ∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ))
    (losslessClassResp y tildeγ) (by norm_num : (0 : ℝ) < 2⁻¹) hB₁ hB₂
    (fun c m ↦ losslessCompCount_def y tildeγ c m) (losslessClassResp_nonneg y tildeγ) hS₁
    (α_star := α_star) (fun c m ↦ by
      rw [weights_losslessOptWeights_coe_apply, losslessClassCount_def])
    (Obj := fun α μ v ↦ losslessEstSurrogate y μ_x v_x v_t γ β α μ v)
    (fun α μ v hα hv ↦ losslessEstSurrogate_decomp y μ_x hv_x v_t γ β hα μ hv)
  have hv_eq (μ_0 : Fin C → Fin M → Fin d → ℝ) :
      (fun c m j ↦ Real.toNNReal
        (((2⁻¹ * ∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) +
          ∑ i : Fin b, losslessClassResp y tildeγ i c m * (μ_x i j - μ_0 c m j) ^ 2) /
          (2⁻¹ * losslessCompCount y γ c m))) =
      losslessEstOptVar y μ_x v_x γ β μ_0 := by
    ext c m j; rw [losslessEstOptVar_def]; congr 1
    rw [Finset.mul_sum]
    have hsum_eq : (∑ i : Fin b, 2⁻¹ * (losslessClassResp y γ i c m * (v_x i j : ℝ))) +
        ∑ i : Fin b, losslessClassResp y tildeγ i c m * (μ_x i j - μ_0 c m j) ^ 2 =
        2⁻¹ * ∑ i : Fin b, (losslessClassResp y γ i c m * (v_x i j : ℝ) +
          2 * losslessClassResp y tildeγ i c m * (μ_x i j - μ_0 c m j) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, mul_div_mul_left _ _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)]
  have hμ_eq : (fun c m j ↦ (∑ i : Fin b, losslessClassResp y tildeγ i c m * μ_x i j) /
      losslessCompCount y tildeγ c m) = μ_star := rfl
  rcases hunif with ⟨h1, h2, h3⟩
  refine ⟨fun μ_0 c m j ↦ hv_eq μ_0 ▸ h1 μ_0 c m j,
    fun α μ_0 v hα hv ↦ by simpa only [hv_eq μ_0] using h2 α μ_0 v hα hv,
    fun α μ v hα hv ↦ by
      have h3' := h3 α μ v hα hv
      rw [hμ_eq] at h3'
      dsimp only at h3'
      rw [hv_eq μ_star] at h3'; exact h3'⟩

/-- Compiling counterexample to raw variance stationarity $\partial D_{\mathrm{est}} /
\partial \sigma = 0$ at `losslessEstOptVar`: on $(b, C, M, d) = (1, 1, 1, 1)$ with
$\mu_{x_1} = \mu^{(t)} = 0$ and $\sigma_{x_1} = 1$, `losslessEstOptVar` yields variance $1$,
whereas raw `losslessDEst` has derivative $1/2 \neq 0$ with respect to $\sigma$ at $\sigma = 1$
and achieves a strictly smaller value at $\sigma = 1 / \sqrt{2}$ (variance $1/2$). -/
theorem losslessDEst_raw_variance_counterexample :
    let y₀ : Fin 1 → Fin 1 := fun _ ↦ 0
    let μ_x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let v_x₀ : Fin 1 → Fin 1 → ℝ≥0 := fun _ _ ↦ 1
    let α₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 1) := fun _ ↦ uniformStdSimplex (Fin 1)
    let γ₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 1) := fun _ ↦ uniformStdSimplex (Fin 1)
    let μ₀ : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let vParam (σ : ℝ) : Fin 1 → Fin 1 → Fin 1 → ℝ≥0 := fun _ _ _ ↦ Real.toNNReal (σ ^ 2)
    let β₀ := losslessProdResp y₀ μ_x₀ α₀ μ₀ (vParam 1)
    losslessEstOptVar y₀ μ_x₀ v_x₀ γ₀ β₀ μ₀ = vParam 1 ∧
    losslessDEst y₀ μ_x₀ v_x₀ γ₀ α₀ μ₀ (vParam (1 / sqrt 2)) <
      losslessDEst y₀ μ_x₀ v_x₀ γ₀ α₀ μ₀ (vParam 1) ∧
    HasDerivAt (fun σ : ℝ ↦ losslessDEst y₀ μ_x₀ v_x₀ γ₀ α₀ μ₀ (vParam σ)) (1 / 2) 1 ∧
    deriv (fun σ : ℝ ↦ losslessDEst y₀ μ_x₀ v_x₀ γ₀ α₀ μ₀ (vParam σ)) 1 ≠ 0 := by
  intro y₀ μ_x₀ v_x₀ α₀ γ₀ μ₀ vParam β₀
  have hw1 (s : StdSimplex ℝ≥0 (Fin 1)) : (s.weights 0 : ℝ) = 1 := by
    exact_mod_cast StdSimplex.weights_apply_eq_one s 0
  have hv_opt : losslessEstOptVar y₀ μ_x₀ v_x₀ γ₀ β₀ μ₀ = vParam 1 := by
    ext c m j; fin_cases c; fin_cases m; fin_cases j
    simp [losslessEstOptVar_def, losslessCompCount_def, losslessClassResp_def, y₀, μ_x₀, v_x₀,
      γ₀, μ₀, vParam]
  have heval {σ : ℝ} (hσ : 0 < σ) :
      losslessDEst y₀ μ_x₀ v_x₀ γ₀ α₀ μ₀ (vParam σ) = log σ + 4⁻¹ * (σ ^ 2)⁻¹ - 2⁻¹ := by
    have hvσ : ∀ j : Fin 1, vParam σ 0 0 j ≠ 0 := fun _ ↦
      (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
    have hv1 : ∀ j : Fin 1, v_x₀ 0 j ≠ 0 := fun _ ↦ one_ne_zero
    have hdvar : losslessDVar y₀ μ_x₀ v_x₀ γ₀ α₀ μ₀ (vParam σ) =
        log σ + (2 * σ ^ 2)⁻¹ - 2⁻¹ := by
      rw [losslessDVar_def, Fin.sum_univ_one, Fin.sum_univ_one,
        toReal_klDiv_diagGaussianMeasure _ _ hv1 hvσ, Fin.sum_univ_one]
      simp only [γ₀, α₀, y₀, μ_x₀, v_x₀, μ₀, vParam, hw1, NNReal.coe_one,
        Real.coe_toNNReal _ (sq_nonneg σ), div_one, log_one, sub_zero, one_mul, zero_pow
          two_ne_zero, add_zero]
      rw [sq, log_mul hσ.ne' hσ.ne', ← sq]; ring
    have hdprod : losslessDProd y₀ μ_x₀ v_x₀ α₀ μ₀ (vParam σ) = log σ - 2⁻¹ := by
      rw [losslessDProd_def, Fin.sum_univ_one, Fin.prod_univ_one, Fin.sum_univ_one,
        losslessSimpProdIntegral_def, Fin.sum_univ_one, Fin.prod_univ_one]
      simp only [α₀, y₀, μ_x₀, v_x₀, μ₀, vParam, hw1, NNReal.coe_one,
        Real.coe_toNNReal _ (sq_nonneg σ), pow_one, mul_one, one_mul, sub_self,
        zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, one_div]
      have hsqrt : sqrt (2 * π * σ ^ 2) = sqrt (2 * π) * σ := by
        rw [sqrt_mul two_pi_pos.le, sqrt_sq hσ.le]
      rw [hsqrt, log_mul two_pi_pos.ne' (exp_pos 1).ne', log_exp, log_inv,
        log_mul (sqrt_pos.mpr two_pi_pos).ne' hσ.ne', log_sqrt two_pi_pos.le]; ring
    rw [losslessDEst_def, hdvar, hdprod]; ring
  have hlog2 : (1 / 2 : ℝ) < log 2 := by
    have hlt := log_lt_log (by norm_num) (by
      linarith [add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)] : (1 / 2 : ℝ) < exp (-1 / 2))
    rw [one_div, log_inv, log_exp] at hlt; linarith
  have hlt_val : losslessDEst y₀ μ_x₀ v_x₀ γ₀ α₀ μ₀ (vParam (1 / sqrt 2)) <
      losslessDEst y₀ μ_x₀ v_x₀ γ₀ α₀ μ₀ (vParam 1) := by
    have hs2 : 0 < 1 / sqrt 2 := div_pos one_pos (sqrt_pos.mpr two_pos)
    rw [heval hs2, heval one_pos]
    have hsq2 : (1 / sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, sq_sqrt two_pos.le]
    rw [hsq2, one_div, log_inv, log_sqrt two_pos.le, log_one]; linarith
  have hderiv_g : HasDerivAt (fun σ : ℝ ↦ log σ + 4⁻¹ * (σ ^ 2)⁻¹ - 2⁻¹) (1 / 2) 1 := by
    have h1 := Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
    have h2 := ((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num : (1 : ℝ) ^ 2 ≠ 0)).const_mul
      (4⁻¹ : ℝ)
    have h3 := (h1.add h2).sub (hasDerivAt_const (1 : ℝ) (2⁻¹ : ℝ))
    convert h3 using 1; norm_num
  have hderiv : HasDerivAt (fun σ : ℝ ↦ losslessDEst y₀ μ_x₀ v_x₀ γ₀ α₀ μ₀ (vParam σ))
      (1 / 2) 1 :=
    hderiv_g.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun σ hσ ↦ heval hσ)
  exact ⟨hv_opt, hlt_val, hderiv, by rw [hderiv.deriv]; norm_num⟩

end LosslessEM

/-! ### Lossless §4.1 and App. C.2 Stochastic Mean/Variance Updates and Positivity Repair -/

section LosslessStochasticUpdates

/-- Effective component count under averaged responsibilities $\tilde{\gamma} = (\gamma + \beta)/2$
remains strictly positive whenever $b_{c,m}(\gamma) > 0$. -/
theorem losslessCompCount_tilde_pos {b C M : ℕ} (y : Fin b → Fin C)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) {c : Fin C} {m : Fin M}
    (hb : 0 < losslessCompCount y γ c m) :
    0 < losslessCompCount y (losslessTildeResp γ β) c m := by
  have hge : losslessCompCount y γ c m / 2 ≤ losslessCompCount y (losslessTildeResp γ β) c m := by
    simp only [losslessCompCount_def, losslessClassResp_losslessTildeResp, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
      le_add_of_nonneg_right (losslessClassResp_nonneg y β i c m)) (by norm_num)
  linarith

/-- Distributional properties for both §4.1 (`eq:updates_lossless_single`) and App. C.2
(`eq:updates_lossless_single_app`) lossless stochastic EM updates: convex mixture weight updates,
exact Gaussian mean laws, strictly positive failure probability for non-positive variance under raw
Gaussian noise, and probability-`1` positivity + finite KL under clamped variance updates. -/
theorem lossless_stochastic_updates_properties {b C M d : ℕ} [NeZero M] (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0} (hv_x : ∀ i j, v_x i j ≠ 0)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0)
    (hb : ∀ c m, 0 < losslessCompCount y γ c m) (η₁ η₂ : ℝ) {η₃ : ℝ} (hη₃₀ : 0 ≤ η₃)
    (hη₃₁ : η₃ ≤ 1) (ζ₁ : ℝ≥0) {ζ₂ v_min : ℝ≥0} (hζ₂ : ζ₂ ≠ 0) (hv_min : v_min ≠ 0)
    (c : Fin C) (m : Fin M) :
    let tildeγ := losslessTildeResp γ β
    let hbc : 0 < losslessClassCount y γ c := (losslessClassCount_def y γ c).symm ▸
      Finset.sum_pos (fun m' _ ↦ hb c m') Finset.univ_nonempty
    let htb : 0 < losslessClassCount y tildeγ c := (losslessClassCount_def y tildeγ c).symm ▸
      Finset.sum_pos (fun m' _ ↦ losslessCompCount_tilde_pos y γ β (hb c m')) Finset.univ_nonempty
    (0 < (simplexConvexUpdate (α c) (losslessOptWeights y γ c hbc) hη₃₀ hη₃₁).weights m ↔
      0 < (α c).weights m ∨ 0 < η₃) ∧
    (0 < (simplexConvexUpdate (α c) (losslessOptWeights y tildeγ c htb) hη₃₀ hη₃₁).weights m ↔
      0 < (α c).weights m ∨ 0 < η₃) ∧
    (stochasticMeanUpdateLaw (μ c m) (losslessOptMean y μ_x γ c m) η₁ ζ₁ =
      diagGaussianMeasure (vecConvexUpdate (μ c m) (losslessOptMean y μ_x γ c m) η₁)
        (fun _ ↦ ζ₁)) ∧
    (stochasticMeanUpdateLaw (μ c m) (losslessOptMean y μ_x tildeγ c m) η₁ ζ₁ =
      diagGaussianMeasure (vecConvexUpdate (μ c m) (losslessOptMean y μ_x tildeγ c m) η₁)
        (fun _ ↦ ζ₁)) ∧
    (∀ j, 0 < rawStochasticVarUpdateLaw (v c m) (losslessOptVar y μ_x v_x γ μ c m) η₂ ζ₂
      {w | w j ≤ 0}) ∧
    (∀ j, 0 < rawStochasticVarUpdateLaw (v c m) (losslessEstOptVar y μ_x v_x γ β μ c m) η₂ ζ₂
      {w | w j ≤ 0}) ∧
    (clampedStochasticVarUpdateLaw v_min (v c m) (losslessOptVar y μ_x v_x γ μ c m) η₂ ζ₂
      {v' | ∀ j, v_min ≤ v' j ∧ v' j ≠ 0} = 1) ∧
    (∀ i μ', ∀ᵐ v' ∂clampedStochasticVarUpdateLaw v_min (v c m)
        (losslessEstOptVar y μ_x v_x γ β μ c m) η₂ ζ₂,
      klDiv (diagGaussianMeasure (μ_x i) (v_x i)) (diagGaussianMeasure μ' v') ≠ ∞) := by
  intro tildeγ hbc htb
  have hsim (a : StdSimplex ℝ≥0 (Fin M)) (ha : 0 < (a.weights m : ℝ)) :
      0 < (simplexConvexUpdate (α c) a hη₃₀ hη₃₁).weights m ↔ 0 < (α c).weights m ∨ 0 < η₃ := by
    rw [← NNReal.coe_pos, ← NNReal.coe_pos (r := (α c).weights m),
      weights_simplexConvexUpdate_coe_apply]
    rcases eq_or_lt_of_le hη₃₀ with rfl | hη3pos
    · simp
    · exact ⟨fun _ ↦ Or.inr hη3pos, fun _ ↦ add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hη₃₁) (NNReal.coe_nonneg _)) (mul_pos hη3pos ha)⟩
  refine ⟨hsim _ (by rw [weights_losslessOptWeights_coe_apply]; exact div_pos (hb c m) hbc),
    hsim _ (by rw [weights_losslessOptWeights_coe_apply];
                exact div_pos (losslessCompCount_tilde_pos y γ β (hb c m)) htb),
    stochasticMeanUpdateLaw_eq_diagGaussianMeasure _ _ η₁ ζ₁,
    stochasticMeanUpdateLaw_eq_diagGaussianMeasure _ _ η₁ ζ₁,
    fun j ↦ rawStochasticVarUpdateLaw_nonpos_pos _ _ η₂ hζ₂ j,
    fun j ↦ rawStochasticVarUpdateLaw_nonpos_pos _ _ η₂ hζ₂ j,
    clampedStochasticVarUpdateLaw_prob_pos hv_min _ _ η₂ ζ₂, fun i μ' ↦
      (clampedStochasticVarUpdateLaw_ae_pos_and_klDiv_ne_top hv_min (μ_x i) μ' (hv_x i) _ _ η₂
        ζ₂).2⟩

/-- Counterexample showing raw §4.1 and App. C.2 stochastic variance updates with Gaussian noise
$\zeta_2 = 1$ produce non-positive variance (`≤ 0`) with strictly positive probability on
$(b, C, M, d) = (1, 1, 1, 1)$, while the clamped update preserves positivity (`1`) everywhere. -/
theorem lossless_raw_var_update_nonpositive_counterexample :
    let y₀ : Fin 1 → Fin 1 := fun _ ↦ 0; let μ_x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let v_x₀ : Fin 1 → Fin 1 → ℝ≥0 := fun _ _ ↦ 1
    let α₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 1) := fun _ ↦ uniformStdSimplex (Fin 1)
    let γ₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 1) := fun _ ↦ uniformStdSimplex (Fin 1)
    let μ₀ : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let v₀ : Fin 1 → Fin 1 → Fin 1 → ℝ≥0 := fun _ _ _ ↦ 1
    0 < rawStochasticVarUpdateLaw (v₀ 0 0) (losslessOptVar y₀ μ_x₀ v_x₀ γ₀ μ₀ 0 0) (1 / 2) 1
      {w | w 0 ≤ 0} ∧
    0 < rawStochasticVarUpdateLaw (v₀ 0 0) (losslessEstOptVar y₀ μ_x₀ v_x₀ γ₀
        (losslessProdResp y₀ μ_x₀ α₀ μ₀ v₀) μ₀ 0 0) (1 / 2) 1 {w | w 0 ≤ 0} ∧
    clampedStochasticVarUpdateLaw (1 / 10) (v₀ 0 0) (losslessEstOptVar y₀ μ_x₀ v_x₀ γ₀
        (losslessProdResp y₀ μ_x₀ α₀ μ₀ v₀) μ₀ 0 0) (1 / 2) 1
      {v' | ∀ j, (1 / 10 : ℝ≥0) ≤ v' j ∧ v' j ≠ 0} = 1 :=
  ⟨rawStochasticVarUpdateLaw_nonpos_pos _ _ (1 / 2) one_ne_zero 0,
   rawStochasticVarUpdateLaw_nonpos_pos _ _ (1 / 2) one_ne_zero 0,
   clampedStochasticVarUpdateLaw_prob_pos (by norm_num : (1 / 10 : ℝ≥0) ≠ 0) _ _ (1 / 2) 1⟩

end LosslessStochasticUpdates

end Papers.arxiv_2502_15540

