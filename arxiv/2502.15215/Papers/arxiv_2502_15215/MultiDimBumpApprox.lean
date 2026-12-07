module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhun Park, Insung Kong, Yongchan Choi,
   Chanmoo Park, Yongdai Kim, "Tensor Product Neural Networks for Functional ANOVA Model",
   arXiv:2502.15215 (v5), https://arxiv.org/abs/2502.15215. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2502_15215.Defs
public import Papers.arxiv_2502_15215.DensityPartition
public import Papers.arxiv_2502_15215.OneDimApproximation

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multi-Dimensional Sigmoid Bump Approximation (`|S| = d`)

Formalization of the multi-dimensional tensor-product sigmoid bump basis, normalized approximation
$f_{\mathcal{E}, S}$, uniform $O(|S| / K)$ approximation error bound, and exact coordinatewise
zero-expectation identity from Appendix A.2 (`|S| = d`) of Park–Kong–Choi–Park–Kim, "Tensor
Product Neural Networks for Functional ANOVA Model" (`arXiv:2502.15215v5`).

## Main declarations

* `Papers.«arxiv-2502.15215».multiBumpBasis`: tensor product of 1D sigmoid bump basis functions
  $\ell_{\mathbf{k}}(\mathbf{x}_S) = \prod_{j \in S} \ell_{j, k_j}(x_j)$, forming a continuous
  nonnegative partition of unity on $\mathbb{R}^S$.
* `Papers.«arxiv-2502.15215».multiBumpCoeff`, `Papers.«arxiv-2502.15215».multiBumpApprox`:
  normalized coefficients $\delta_{\mathbf{k}}$ and the multi-dimensional bump approximation
  $f_{\mathcal{E}, S}$ (`\label{eq:mult_f}`).
* `Papers.«arxiv-2502.15215».multiDimErrorConst`,
  `Papers.«arxiv-2502.15215».multiDim_bump_error_bound`: uniform $O(L \cdot |S| / K)$
  approximation bound $|g_{0, S}(\mathbf{z}) - f_{\mathcal{E}, S}(\mathbf{z})| \le C_S |S| / K$.
* `Papers.«arxiv-2502.15215».sum_multiBumpCoeff_mul_integral_eq_zero`,
  `Papers.«arxiv-2502.15215».sumToZero_multiBumpApprox`: exact vanishing along every coordinate
  $j_0 \in S$ when $g_{0, S}$ satisfies `SumToZero`.

## Source correspondence

* Appendix A.2 (`main.tex:1413-1440`, `\label{eq:mult_f}`): `multiBumpBasis`, `multiBumpCoeff`,
  `multiBumpApprox`, `multiDim_bump_error_bound`.
* Appendix A.2 (`main.tex:1471`): `sum_multiBumpCoeff_mul_integral_eq_zero`,
  `sumToZero_multiBumpApprox`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_15215

section MultiDimBumpBasis

/-- Multi-dimensional tensor product of 1D sigmoid bump basis functions over `S`:
$\ell_{\mathbf{k}}(\mathbf{z}) = \prod_{j \in S} \ell_{j, k_j}(z_j)$. -/
def multiBumpBasis {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : S → Fin K) (z : S → ℝ) : ℝ :=
  ∏ j : S, bumpBasis (χ j) γ K (k j) (z j)

/-- Unfolding lemma for `multiBumpBasis`. -/
lemma multiBumpBasis_def {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : S → Fin K) :
    multiBumpBasis χ γ K k = fun z ↦ ∏ j : S, bumpBasis (χ j) γ K (k j) (z j) := rfl

/-- Pointwise evaluation of `multiBumpBasis`. -/
@[simp, grind =]
lemma multiBumpBasis_apply {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : S → Fin K) (z : S → ℝ) :
    multiBumpBasis χ γ K k z = ∏ j : S, bumpBasis (χ j) γ K (k j) (z j) := rfl

/-- Each `multiBumpBasis` function is continuous on `S → ℝ`. -/
lemma continuous_multiBumpBasis {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : S → Fin K) : Continuous (multiBumpBasis χ γ K k) :=
  continuous_finsetProd Finset.univ fun j _ ↦
    (continuous_bumpBasis (χ j) γ K (k j)).comp (continuous_apply j)

/-- Each `multiBumpBasis` function is measurable on `S → ℝ`. -/
lemma measurable_multiBumpBasis {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : S → Fin K) : Measurable (multiBumpBasis χ γ K k) :=
  (continuous_multiBumpBasis χ γ K k).measurable

/-- For `0 < γ` and monotone coordinate partitions, `multiBumpBasis` is nonnegative. -/
lemma multiBumpBasis_nonneg {p : ℕ} {S : Finset (Fin p)} {χ : S → ℕ → ℝ} {γ : ℝ} {K : ℕ}
    (hγ : 0 < γ) (hχ : ∀ j : S, MonotoneOn (χ j) (Set.Iic K)) (k : S → Fin K) (z : S → ℝ) :
    0 ≤ multiBumpBasis χ γ K k z :=
  Finset.prod_nonneg fun j _ ↦ bumpBasis_nonneg hγ (hχ j) (k j) (z j)

/-- Every `multiBumpBasis` function is bounded in absolute value by `1`. -/
lemma abs_multiBumpBasis_le_one {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : S → Fin K) (z : S → ℝ) :
    |multiBumpBasis χ γ K k z| ≤ 1 := by
  rw [multiBumpBasis_apply, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _)
    fun j _ ↦ abs_bumpBasis_le_one (χ j) γ K (k j) (z j)

/-- Each `multiBumpBasis` function is integrable under the product measure on `S → ℝ`. -/
lemma integrable_multiBumpBasis {p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : S → Fin K) :
    Integrable (multiBumpBasis χ γ K k) (Measure.pi fun j : S ↦ μ j.1) :=
  Integrable.of_bound (measurable_multiBumpBasis χ γ K k).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_multiBumpBasis_le_one χ γ K k z)

/-- For `1 ≤ K`, the multi-dimensional bump functions form a partition of unity on `S → ℝ`. -/
lemma sum_multiBumpBasis_eq_one {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) {K : ℕ}
    (hK : 1 ≤ K) (z : S → ℝ) :
    ∑ k : S → Fin K, multiBumpBasis χ γ K k z = 1 := by
  simp_rw [multiBumpBasis_apply]
  rw [← Fintype.prod_sum (fun j (r : Fin K) ↦ bumpBasis (χ j) γ K r (z j))]
  exact Finset.prod_eq_one fun j _ ↦ sum_bumpBasis_eq_one (χ j) γ hK (z j)

/-- Expectation of `multiBumpBasis` factors as the product of coordinate expectations. -/
lemma integral_multiBumpBasis_eq_prod {p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : S → Fin K) :
    ∫ y : S → ℝ, multiBumpBasis χ γ K k y ∂(Measure.pi fun j : S ↦ μ j.1) =
      ∏ j : S, ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1) := by
  simp_rw [multiBumpBasis_apply]
  exact integral_fintype_prod_eq_prod
    (μ := fun j : S ↦ μ j.1) (fun j t ↦ bumpBasis (χ j) γ K (k j) t)

/-- Positivity of the expectation of `multiBumpBasis` for quantile partitions on bounded-density
intervals. -/
lemma integral_multiBumpBasis_pos {p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] {S : Finset (Fin p)} (a b pL pU : S → ℝ)
    (ρ : S → ℝ → ℝ)
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {K : ℕ} (hK : 1 ≤ K) (k : S → Fin K) :
    let χ : S → ℕ → ℝ := fun j ↦ quantilePartition (μ j.1) (a j) (b j) K
    let γ : ℝ := (K : ℝ)⁻¹ ^ 3
    0 < ∫ y : S → ℝ, multiBumpBasis χ γ K k y ∂(Measure.pi fun j : S ↦ μ j.1) := by
  intro χ γ
  rw [integral_multiBumpBasis_eq_prod]
  exact Finset.prod_pos fun j _ ↦
    integral_bumpBasis_pos (hμ j) (hab j) (hpL j) (hρm j) (hρb j) hK (k j)

end MultiDimBumpBasis

section MultiDimBumpApprox

/-- Normalized expectation coefficient $\delta_{\mathbf{k}}$ of `g` against the tensor-product
bump basis function `multiBumpBasis χ γ K k`. -/
def multiBumpCoeff {p : ℕ} (μ : Fin p → Measure ℝ) {S : Finset (Fin p)}
    (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ) (g : (S → ℝ) → ℝ) (k : S → Fin K) : ℝ :=
  (∫ y : S → ℝ, multiBumpBasis χ γ K k y * g y ∂(Measure.pi fun j : S ↦ μ j.1)) /
    (∫ y : S → ℝ, multiBumpBasis χ γ K k y ∂(Measure.pi fun j : S ↦ μ j.1))

/-- Unfolding lemma for `multiBumpCoeff`. -/
lemma multiBumpCoeff_def {p : ℕ} (μ : Fin p → Measure ℝ) {S : Finset (Fin p)}
    (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ) (g : (S → ℝ) → ℝ) :
    multiBumpCoeff μ χ γ K g = fun k ↦
      (∫ y : S → ℝ, multiBumpBasis χ γ K k y * g y ∂(Measure.pi fun j : S ↦ μ j.1)) /
        (∫ y : S → ℝ, multiBumpBasis χ γ K k y ∂(Measure.pi fun j : S ↦ μ j.1)) := rfl

/-- Pointwise evaluation of `multiBumpCoeff`. -/
@[simp, grind =]
lemma multiBumpCoeff_apply {p : ℕ} (μ : Fin p → Measure ℝ) {S : Finset (Fin p)}
    (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ) (g : (S → ℝ) → ℝ) (k : S → Fin K) :
    multiBumpCoeff μ χ γ K g k =
      (∫ y : S → ℝ, multiBumpBasis χ γ K k y * g y ∂(Measure.pi fun j : S ↦ μ j.1)) /
        (∫ y : S → ℝ, multiBumpBasis χ γ K k y ∂(Measure.pi fun j : S ↦ μ j.1)) := rfl

/-- Multi-dimensional bump ensemble approximation (`\label{eq:mult_f}`):
$f_{\mathcal{E}, S}(\mathbf{z}) = \sum_{\mathbf{k}} \delta_{\mathbf{k}}
\ell_{\mathbf{k}}(\mathbf{z})$. -/
def multiBumpApprox {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (δ : (S → Fin K) → ℝ) (z : S → ℝ) : ℝ :=
  ∑ k : S → Fin K, δ k * multiBumpBasis χ γ K k z

/-- Unfolding lemma for `multiBumpApprox`. -/
lemma multiBumpApprox_def {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (δ : (S → Fin K) → ℝ) :
    multiBumpApprox χ γ K δ = fun z ↦ ∑ k : S → Fin K, δ k * multiBumpBasis χ γ K k z := rfl

/-- Pointwise evaluation of `multiBumpApprox`. -/
@[simp, grind =]
lemma multiBumpApprox_apply {p : ℕ} {S : Finset (Fin p)} (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (δ : (S → Fin K) → ℝ) (z : S → ℝ) :
    multiBumpApprox χ γ K δ z = ∑ k : S → Fin K, δ k * multiBumpBasis χ γ K k z := rfl

private lemma ae_mem_box_of_withDensity {p : ℕ} {S : Finset (Fin p)} {μ : Fin p → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {a b : S → ℝ} {ρ : S → ℝ → ℝ}
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x))) :
    ∀ᵐ y ∂(Measure.pi fun j : S ↦ μ j.1), ∀ j : S, y j ∈ Set.Icc (a j) (b j) := by
  rw [Filter.eventually_all]
  intro j
  exact Measure.tendsto_eval_ae_ae.eventually (ae_mem_Icc_of_withDensity_Icc (hμ j))

private lemma aestronglyMeasurable_of_lipschitzOn_box {p : ℕ} {S : Finset (Fin p)}
    {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)] {a b : S → ℝ} {ρ : S → ℝ → ℝ}
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    {L : ℝ≥0} {g : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g {z : S → ℝ | ∀ j : S, z j ∈ Set.Icc (a j) (b j)}) :
    AEStronglyMeasurable g (Measure.pi fun j : S ↦ μ j.1) := by
  let ν : Measure (S → ℝ) := Measure.pi fun j : S ↦ μ j.1
  let box : Set (S → ℝ) := Set.univ.pi fun j : S ↦ Set.Icc (a j) (b j)
  have hbox_eq : {z : S → ℝ | ∀ j : S, z j ∈ Set.Icc (a j) (b j)} = box := by
    ext z
    simp only [box, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  have hae : ∀ᵐ y ∂ν, y ∈ box := by
    filter_upwards [ae_mem_box_of_withDensity hμ] with y hy
    simpa only [box, Set.mem_pi, Set.mem_univ, forall_true_left] using hy
  have hrest : ν.restrict box = ν := Measure.restrict_eq_self_of_ae_mem hae
  change AEStronglyMeasurable g ν
  rw [← hrest]
  have hLip' : LipschitzOnWith L g box := hbox_eq ▸ hLip
  exact hLip'.continuousOn.aestronglyMeasurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

/-- Any function Lipschitz on the support box $\prod_{j \in S} [a_j, b_j]$ is integrable against
the product measure. -/
lemma integrable_of_lipschitzOn_box {p : ℕ} {S : Finset (Fin p)} {μ : Fin p → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {a b : S → ℝ} {ρ : S → ℝ → ℝ}
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) {L : ℝ≥0} {g : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g {z : S → ℝ | ∀ j : S, z j ∈ Set.Icc (a j) (b j)}) :
    Integrable g (Measure.pi fun j : S ↦ μ j.1) := by
  let z₀ : S → ℝ := fun j ↦ a j
  have hz₀ : z₀ ∈ {z : S → ℝ | ∀ j : S, z j ∈ Set.Icc (a j) (b j)} := fun j ↦
    ⟨le_rfl, (hab j).le⟩
  let D : ℝ := ∑ j : S, (b j - a j)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hab j).le
  refine Integrable.of_bound (aestronglyMeasurable_of_lipschitzOn_box hμ hLip)
    (|g z₀| + (L : ℝ) * D) ?_
  filter_upwards [ae_mem_box_of_withDensity hμ] with y hy
  have hdist : dist y z₀ ≤ D := by
    rw [dist_pi_le_iff hD]
    intro j
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hy j).1)]
    exact (sub_le_sub_right (hy j).2 (a j)).trans
      (Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (hab i).le) (Finset.mem_univ j))
  have hgd : |g y - g z₀| ≤ (L : ℝ) * D := by
    have hd : |g y - g z₀| ≤ (L : ℝ) * dist y z₀ := by
      simpa [Real.dist_eq] using hLip.dist_le_mul y hy z₀ hz₀
    exact hd.trans (mul_le_mul_of_nonneg_left hdist L.2)
  rw [Real.norm_eq_abs]
  have h1 : |g y| ≤ |g z₀| + |g y - g z₀| := by
    simpa [add_comm] using abs_add_le (g y - g z₀) (g z₀)
  linarith

private lemma integrable_multiBumpBasis_mul {p : ℕ} {S : Finset (Fin p)} {μ : Fin p → Measure ℝ}
    (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    {g : (S → ℝ) → ℝ} (hg : Integrable g (Measure.pi fun j : S ↦ μ j.1)) (k : S → Fin K) :
    Integrable (fun y ↦ multiBumpBasis χ γ K k y * g y) (Measure.pi fun j : S ↦ μ j.1) := by
  refine hg.bdd_mul (c := 1) (measurable_multiBumpBasis χ γ K k).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact abs_multiBumpBasis_le_one χ γ K k y

/-- Uniform coordinate error constant $\max_{j \in S} C_j$ for the multi-dimensional bump
approximation on nonempty `S`. -/
def multiDimErrorConst {p : ℕ} {S : Finset (Fin p)} (hS : 1 ≤ S.card)
    (a b pL pU : S → ℝ) : ℝ :=
  let _hne : Nonempty S := Finset.Nonempty.coe_sort (Finset.card_pos.mp hS)
  Finset.univ.sup' Finset.univ_nonempty fun j : S ↦ oneDimErrorConst (a j) (b j) (pL j) (pU j)

/-- Unfolding lemma for `multiDimErrorConst`. -/
lemma multiDimErrorConst_def {p : ℕ} {S : Finset (Fin p)} (hS : 1 ≤ S.card)
    (a b pL pU : S → ℝ) :
    multiDimErrorConst hS a b pL pU =
      let _hne : Nonempty S := Finset.Nonempty.coe_sort (Finset.card_pos.mp hS)
      Finset.univ.sup' Finset.univ_nonempty
        fun j : S ↦ oneDimErrorConst (a j) (b j) (pL j) (pU j) := rfl

/-- Each 1D error constant is bounded above by `multiDimErrorConst`. -/
lemma oneDimErrorConst_le_multiDimErrorConst {p : ℕ} {S : Finset (Fin p)} (hS : 1 ≤ S.card)
    (a b pL pU : S → ℝ) (j : S) :
    oneDimErrorConst (a j) (b j) (pL j) (pU j) ≤ multiDimErrorConst hS a b pL pU := by
  rw [multiDimErrorConst_def]
  exact Finset.le_sup' (fun i : S ↦ oneDimErrorConst (a i) (b i) (pL i) (pU i))
    (Finset.mem_univ j)

/-- Positivity of `multiDimErrorConst` on bounded-density intervals with `1 ≤ S.card`. -/
lemma multiDimErrorConst_pos {p : ℕ} {S : Finset (Fin p)} (hS : 1 ≤ S.card)
    {a b pL pU : S → ℝ} (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hpLU : ∀ j : S, pL j ≤ pU j) :
    0 < multiDimErrorConst hS a b pL pU := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hS
  have h1 := oneDimErrorConst_pos (hab ⟨j₀, hj₀⟩) (hpL ⟨j₀, hj₀⟩) (hpLU ⟨j₀, hj₀⟩)
  exact h1.trans_le (oneDimErrorConst_le_multiDimErrorConst hS a b pL pU ⟨j₀, hj₀⟩)

private lemma integrable_multiBumpBasis_mul_abs_sub {p : ℕ} {S : Finset (Fin p)}
    {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {a b : S → ℝ} {ρ : S → ℝ → ℝ}
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ) (k : S → Fin K)
    {z : S → ℝ} (hz : ∀ j : S, z j ∈ Set.Icc (a j) (b j)) (j : S) :
    Integrable (fun y : S → ℝ ↦ multiBumpBasis χ γ K k y * |z j - y j|)
      (Measure.pi fun i : S ↦ μ i.1) := by
  have hc : Continuous fun y : S → ℝ ↦ multiBumpBasis χ γ K k y * |z j - y j| :=
    (continuous_multiBumpBasis χ γ K k).mul
      (continuous_abs.comp (continuous_const.sub (continuous_apply j)))
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable (b j - a j) ?_
  filter_upwards [ae_mem_box_of_withDensity hμ] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  have hbd : |z j - y j| ≤ b j - a j := by
    rw [abs_le]
    exact ⟨by linarith [(hz j).1, (hy j).2], by linarith [(hz j).2, (hy j).1]⟩
  calc
    |multiBumpBasis χ γ K k y| * |z j - y j| ≤ 1 * (b j - a j) :=
      mul_le_mul (abs_multiBumpBasis_le_one χ γ K k y) hbd (abs_nonneg _) zero_le_one
    _ = b j - a j := one_mul _

private lemma integral_multiBumpBasis_mul_abs_sub_div {p : ℕ} {S : Finset (Fin p)}
    {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {a b pL pU : S → ℝ} {ρ : S → ℝ → ℝ}
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {K : ℕ} (hK : 1 ≤ K) (z : S → ℝ) (k : S → Fin K) (j : S) :
    let χ : S → ℕ → ℝ := fun i ↦ quantilePartition (μ i.1) (a i) (b i) K
    let γ : ℝ := (K : ℝ)⁻¹ ^ 3
    let ν : Measure (S → ℝ) := Measure.pi fun i : S ↦ μ i.1
    (∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν) / (∫ y, multiBumpBasis χ γ K k y ∂ν) =
      (∫ t, bumpBasis (χ j) γ K (k j) t * |z j - t| ∂(μ j.1)) /
        (∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1)) := by
  intro χ γ ν
  let f : S → ℝ → ℝ := fun i t ↦
    if i = j then bumpBasis (χ j) γ K (k j) t * |z j - t|
    else bumpBasis (χ i) γ K (k i) t
  have hnum_eq : ∀ y : S → ℝ, multiBumpBasis χ γ K k y * |z j - y j| = ∏ i : S, f i (y i) :=
    fun y ↦ by
      rw [multiBumpBasis_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (y i)) (Finset.mem_univ j)]
      have hfj : f j (y j) = bumpBasis (χ j) γ K (k j) (y j) * |z j - y j| := by simp [f]
      have hprod : ∏ i ∈ Finset.univ.erase j, bumpBasis (χ i) γ K (k i) (y i) =
          ∏ i ∈ Finset.univ.erase j, f i (y i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [f, Finset.ne_of_mem_erase hi]
      rw [hfj, hprod]
      ring
  have hnum : ∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν =
      (∏ i ∈ Finset.univ.erase j, ∫ t, bumpBasis (χ i) γ K (k i) t ∂(μ i.1)) *
        (∫ t, bumpBasis (χ j) γ K (k j) t * |z j - t| ∂(μ j.1)) := by
    simp_rw [hnum_eq]
    rw [integral_fintype_prod_eq_prod f,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hfj : ∫ t, f j t ∂(μ j.1) =
        ∫ t, bumpBasis (χ j) γ K (k j) t * |z j - t| ∂(μ j.1) := by simp [f]
    have hprod : ∏ i ∈ Finset.univ.erase j, ∫ t, f i t ∂(μ i.1) =
        ∏ i ∈ Finset.univ.erase j, ∫ t, bumpBasis (χ i) γ K (k i) t ∂(μ i.1) :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [f, Finset.ne_of_mem_erase hi]
    rw [hfj, hprod, mul_comm]
  have hden : ∫ y, multiBumpBasis χ γ K k y ∂ν =
      (∏ i ∈ Finset.univ.erase j, ∫ t, bumpBasis (χ i) γ K (k i) t ∂(μ i.1)) *
        (∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1)) := by
    rw [integral_multiBumpBasis_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
  have hP0 : ∏ i ∈ Finset.univ.erase j, ∫ t, bumpBasis (χ i) γ K (k i) t ∂(μ i.1) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦
      integral_bumpBasis_pos (hμ i) (hab i) (hpL i) (hρm i) (hρb i) hK (k i)).ne'
  rw [hnum, hden, mul_div_mul_left _ _ hP0]

private lemma sum_multiBumpBasis_mul_coord_ratio_le {p : ℕ} {S : Finset (Fin p)}
    {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {a b pL pU : S → ℝ} {ρ : S → ℝ → ℝ}
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {K : ℕ} (hK : 2 ≤ K) {z : S → ℝ} (hz : ∀ j : S, z j ∈ Set.Icc (a j) (b j)) (j : S) :
    let χ : S → ℕ → ℝ := fun i ↦ quantilePartition (μ i.1) (a i) (b i) K
    let γ : ℝ := (K : ℝ)⁻¹ ^ 3
    let ν : Measure (S → ℝ) := Measure.pi fun i : S ↦ μ i.1
    ∑ k : S → Fin K, multiBumpBasis χ γ K k z *
      ((∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν) /
        (∫ y, multiBumpBasis χ γ K k y ∂ν)) ≤
      oneDimErrorConst (a j) (b j) (pL j) (pU j) / (K : ℝ) := by
  intro χ γ ν
  have hK1 : 1 ≤ K := by omega
  let w : Fin K → ℝ := fun r ↦
    (∫ t, bumpBasis (χ j) γ K r t * |z j - t| ∂(μ j.1)) /
      (∫ t, bumpBasis (χ j) γ K r t ∂(μ j.1))
  have hratio : ∀ k : S → Fin K,
      multiBumpBasis χ γ K k z *
        ((∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν) /
          (∫ y, multiBumpBasis χ γ K k y ∂ν)) =
        multiBumpBasis χ γ K k z * w (k j) := fun k ↦ by
    rw [integral_multiBumpBasis_mul_abs_sub_div hμ hab hpL hρm hρb hK1 z k j]
  simp_rw [hratio]
  let g : S → Fin K → ℝ := fun i r ↦
    if i = j then bumpBasis (χ j) γ K r (z j) * w r else bumpBasis (χ i) γ K r (z i)
  have hprod_eq : ∀ k : S → Fin K,
      multiBumpBasis χ γ K k z * w (k j) = ∏ i : S, g i (k i) := fun k ↦ by
    rw [multiBumpBasis_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (k i)) (Finset.mem_univ j)]
    have hgj : g j (k j) = bumpBasis (χ j) γ K (k j) (z j) * w (k j) := by simp [g]
    have hprod : ∏ i ∈ Finset.univ.erase j, bumpBasis (χ i) γ K (k i) (z i) =
        ∏ i ∈ Finset.univ.erase j, g i (k i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [g, Finset.ne_of_mem_erase hi]
    rw [hgj, hprod]
    ring
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hsum_j : ∑ r : Fin K, g j r =
      ∑ r : Fin K, bumpBasis (χ j) γ K r (z j) * w r := by
    refine Finset.sum_congr rfl fun r _ ↦ by simp [g]
  have hprod_one : ∏ i ∈ Finset.univ.erase j, ∑ r : Fin K, g i r = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hsum_i : ∑ r : Fin K, g i r = ∑ r : Fin K, bumpBasis (χ i) γ K r (z i) :=
      Finset.sum_congr rfl fun r _ ↦ by simp [g, Finset.ne_of_mem_erase hi]
    rw [hsum_i, sum_bumpBasis_eq_one (χ i) γ hK1 (z i)]
  rw [hsum_j, hprod_one, mul_one]
  exact oneDim_weighted_abs_diff_le (hμ j) (hab j) (hpL j) (hρm j) (hρb j) hK (hz j)

/-- Uniform $O(L \cdot |S| / K)$ approximation error bound for the multi-dimensional bump
approximation `multiBumpApprox` on $\prod_{j \in S} [a_j, b_j]$. -/
theorem multiDim_bump_error_bound {p : ℕ} {S : Finset (Fin p)} (hS : 1 ≤ S.card)
    {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (a b pL pU : S → ℝ) (ρ : S → ℝ → ℝ)
    (hX : ∀ j : S, X j.1 = Set.Icc (a j) (b j))
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {L : ℝ≥0} {g₀S : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g₀S {z : S → ℝ | ∀ j : S, z j ∈ X j.1})
    {K : ℕ} (hK : 2 ≤ K) {z : S → ℝ} (hz : ∀ j : S, z j ∈ X j.1) :
    let χ : S → ℕ → ℝ := fun j ↦ quantilePartition (μ j.1) (a j) (b j) K
    let γ : ℝ := (K : ℝ)⁻¹ ^ 3
    |g₀S z - multiBumpApprox χ γ K (multiBumpCoeff μ χ γ K g₀S) z| ≤
      (L : ℝ) * multiDimErrorConst hS a b pL pU * (S.card : ℝ) / (K : ℝ) := by
  intro χ γ
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hγ : 0 < γ := pow_pos (inv_pos.mpr hKpos) 3
  have hχ : ∀ j : S, MonotoneOn (χ j) (Set.Iic K) := fun j ↦ by
    have hns : NullSingletonClass (μ j.1) := nullSingletonClass_withDensity_Icc (hμ j)
    exact (strictMonoOn_quantilePartition (measure_compl_Icc_eq_zero (hμ j)) hK1).monotoneOn
  have hLip_box : LipschitzOnWith L g₀S {w : S → ℝ | ∀ j : S, w j ∈ Set.Icc (a j) (b j)} := by
    have hset : {w : S → ℝ | ∀ j : S, w j ∈ X j.1} =
        {w : S → ℝ | ∀ j : S, w j ∈ Set.Icc (a j) (b j)} := by
      ext w
      simp [hX]
    exact hset ▸ hLip
  have hz_box : ∀ j : S, z j ∈ Set.Icc (a j) (b j) := fun j ↦ (hX j) ▸ hz j
  let ν : Measure (S → ℝ) := Measure.pi fun j : S ↦ μ j.1
  have hg_int : Integrable g₀S ν := integrable_of_lipschitzOn_box hμ hab hLip_box
  have hg_aem : AEStronglyMeasurable g₀S ν := aestronglyMeasurable_of_lipschitzOn_box hμ hLip_box
  have hae_box := ae_mem_box_of_withDensity hμ
  let z₀ : S → ℝ := fun j ↦ a j
  have hz₀_box : ∀ j : S, z₀ j ∈ Set.Icc (a j) (b j) := fun j ↦ ⟨le_rfl, (hab j).le⟩
  let D : ℝ := ∑ j : S, (b j - a j)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hab j).le
  have hterm : ∀ k : S → Fin K,
      |g₀S z - multiBumpCoeff μ χ γ K g₀S k| ≤
        (L : ℝ) * ∑ j : S, (∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν) /
          (∫ y, multiBumpBasis χ γ K k y ∂ν) := fun k ↦ by
    have hden_pos : 0 < ∫ y, multiBumpBasis χ γ K k y ∂ν :=
      integral_multiBumpBasis_pos μ a b pL pU ρ hμ hab hpL hρm hρb hK1 k
    have hint_bb := integrable_multiBumpBasis μ χ γ K k
    have hint_1 : Integrable (fun y ↦ multiBumpBasis χ γ K k y * g₀S z) ν :=
      hint_bb.mul_const (g₀S z)
    have hint_2 : Integrable (fun y ↦ multiBumpBasis χ γ K k y * g₀S y) ν :=
      integrable_multiBumpBasis_mul χ γ K hg_int k
    have hnum_eq : g₀S z * (∫ y, multiBumpBasis χ γ K k y ∂ν) -
        ∫ y, multiBumpBasis χ γ K k y * g₀S y ∂ν =
        ∫ y, multiBumpBasis χ γ K k y * (g₀S z - g₀S y) ∂ν := by
      rw [mul_comm (g₀S z), ← integral_mul_const, ← integral_sub hint_1 hint_2]
      congr 1 with y; ring
    have h_abs_eq : |g₀S z - multiBumpCoeff μ χ γ K g₀S k| =
        |∫ y, multiBumpBasis χ γ K k y * (g₀S z - g₀S y) ∂ν| /
          (∫ y, multiBumpBasis χ γ K k y ∂ν) := by
      have hden_ne : (∫ y, multiBumpBasis χ γ K k y ∂ν) ≠ 0 := hden_pos.ne'
      have hsub_div : g₀S z - multiBumpCoeff μ χ γ K g₀S k =
          (g₀S z * (∫ y, multiBumpBasis χ γ K k y ∂ν) -
            ∫ y, multiBumpBasis χ γ K k y * g₀S y ∂ν) /
            (∫ y, multiBumpBasis χ γ K k y ∂ν) := by
        rw [multiBumpCoeff_apply]
        dsimp only [ν] at hden_ne ⊢
        field_simp [hden_ne]
      rw [hsub_div, hnum_eq, abs_div, abs_of_pos hden_pos]
    have h_int_diff : Integrable (fun y ↦ multiBumpBasis χ γ K k y * |g₀S z - g₀S y|) ν := by
      refine (hint_bb.mul_const (|g₀S z| + |g₀S z₀| + (L : ℝ) * D)).mono'
        ((measurable_multiBumpBasis χ γ K k).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.sub hg_aem).norm) ?_
      filter_upwards [hae_box] with y hy
      have hbb0 := multiBumpBasis_nonneg hγ hχ k y
      have hdist : dist y z₀ ≤ D := by
        rw [dist_pi_le_iff hD]
        intro j
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hy j).1)]
        exact (sub_le_sub_right (hy j).2 (a j)).trans
          (Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (hab i).le) (Finset.mem_univ j))
      have hyz₀ : |g₀S y - g₀S z₀| ≤ (L : ℝ) * D := by
        have hd : |g₀S y - g₀S z₀| ≤ (L : ℝ) * dist y z₀ := by
          simpa [Real.dist_eq] using hLip_box.dist_le_mul y hy z₀ hz₀_box
        exact hd.trans (mul_le_mul_of_nonneg_left hdist L.2)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbb0, abs_abs]
      refine mul_le_mul_of_nonneg_left ?_ hbb0
      have htri1 : |g₀S z - g₀S y| ≤ |g₀S z - g₀S z₀| + |g₀S z₀ - g₀S y| :=
        abs_sub_le (g₀S z) (g₀S z₀) (g₀S y)
      have htri2 : |g₀S z - g₀S z₀| ≤ |g₀S z| + |g₀S z₀| := abs_sub (g₀S z) (g₀S z₀)
      rw [abs_sub_comm (g₀S z₀) (g₀S y)] at htri1
      linarith
    have h_int_sum_mem : ∀ j ∈ (Finset.univ : Finset S),
        Integrable (fun y ↦ multiBumpBasis χ γ K k y * |z j - y j|) ν := fun j _ ↦
      integrable_multiBumpBasis_mul_abs_sub hμ χ γ K k hz_box j
    have h_int_sum : Integrable
        (fun y ↦ (L : ℝ) * ∑ j : S, multiBumpBasis χ γ K k y * |z j - y j|) ν :=
      (integrable_finsetSum Finset.univ h_int_sum_mem).const_mul (L : ℝ)
    have h_int_abs : |∫ y, multiBumpBasis χ γ K k y * (g₀S z - g₀S y) ∂ν| ≤
        (L : ℝ) * ∑ j : S, ∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν := by
      calc
        |∫ y, multiBumpBasis χ γ K k y * (g₀S z - g₀S y) ∂ν|
          ≤ ∫ y, ‖multiBumpBasis χ γ K k y * (g₀S z - g₀S y)‖ ∂ν := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y ↦ multiBumpBasis χ γ K k y * (g₀S z - g₀S y))
        _ = ∫ y, multiBumpBasis χ γ K k y * |g₀S z - g₀S y| ∂ν := by
            congr 1 with y
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multiBumpBasis_nonneg hγ hχ k y)]
        _ ≤ ∫ y, (L : ℝ) * ∑ j : S, multiBumpBasis χ γ K k y * |z j - y j| ∂ν := by
            refine integral_mono_ae h_int_diff h_int_sum ?_
            filter_upwards [hae_box] with y hy
            have hbb0 := multiBumpBasis_nonneg hγ hχ k y
            have hd_pi : dist z y ≤ ∑ j : S, |z j - y j| := by
              rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
              intro j
              rw [Real.dist_eq]
              exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (z i - y i)) (Finset.mem_univ j)
            have hlip_y : |g₀S z - g₀S y| ≤ (L : ℝ) * ∑ j : S, |z j - y j| := by
              have hd : |g₀S z - g₀S y| ≤ (L : ℝ) * dist z y := by
                simpa [Real.dist_eq] using hLip_box.dist_le_mul z hz_box y hy
              exact hd.trans (mul_le_mul_of_nonneg_left hd_pi L.2)
            calc
              multiBumpBasis χ γ K k y * |g₀S z - g₀S y|
                ≤ multiBumpBasis χ γ K k y * ((L : ℝ) * ∑ j : S, |z j - y j|) :=
                  mul_le_mul_of_nonneg_left hlip_y hbb0
              _ = (L : ℝ) * ∑ j : S, multiBumpBasis χ γ K k y * |z j - y j| := by
                  have h1 : multiBumpBasis χ γ K k y * ((L : ℝ) * ∑ j : S, |z j - y j|) =
                      ∑ j : S, multiBumpBasis χ γ K k y * ((L : ℝ) * |z j - y j|) := by
                    rw [← mul_assoc, Finset.mul_sum]
                    simp_rw [mul_assoc]
                  have h2 : (L : ℝ) * ∑ j : S, multiBumpBasis χ γ K k y * |z j - y j| =
                      ∑ j : S, (L : ℝ) * (multiBumpBasis χ γ K k y * |z j - y j|) :=
                    Finset.mul_sum _ _ _
                  rw [h1, h2]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  ring
        _ = (L : ℝ) * ∑ j : S, ∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν := by
            rw [integral_const_mul, integral_finsetSum Finset.univ h_int_sum_mem]
    rw [h_abs_eq, ← Finset.sum_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right h_int_abs hden_pos.le
  have hsum_eq : g₀S z - multiBumpApprox χ γ K (multiBumpCoeff μ χ γ K g₀S) z =
      ∑ k : S → Fin K,
        multiBumpBasis χ γ K k z * (g₀S z - multiBumpCoeff μ χ γ K g₀S k) := by
    rw [multiBumpApprox_apply]
    calc
      g₀S z - ∑ k : S → Fin K, multiBumpCoeff μ χ γ K g₀S k * multiBumpBasis χ γ K k z
        = (∑ k : S → Fin K, multiBumpBasis χ γ K k z) * g₀S z -
            ∑ k : S → Fin K, multiBumpCoeff μ χ γ K g₀S k * multiBumpBasis χ γ K k z := by
          rw [sum_multiBumpBasis_eq_one χ γ hK1 z, one_mul]
      _ = ∑ k : S → Fin K, (multiBumpBasis χ γ K k z * g₀S z -
            multiBumpBasis χ γ K k z * multiBumpCoeff μ χ γ K g₀S k) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          congr 1 with k; ring
      _ = ∑ k : S → Fin K,
            multiBumpBasis χ γ K k z * (g₀S z - multiBumpCoeff μ χ γ K g₀S k) := by
          congr 1 with k; ring
  have hcoord_sum :
      ∑ j : S, oneDimErrorConst (a j) (b j) (pL j) (pU j) / (K : ℝ) ≤
        multiDimErrorConst hS a b pL pU * (S.card : ℝ) / (K : ℝ) := by
    calc
      ∑ j : S, oneDimErrorConst (a j) (b j) (pL j) (pU j) / (K : ℝ)
        ≤ ∑ _j : S, multiDimErrorConst hS a b pL pU / (K : ℝ) :=
          Finset.sum_le_sum fun j _ ↦
            div_le_div_of_nonneg_right
              (oneDimErrorConst_le_multiDimErrorConst hS a b pL pU j) hKpos.le
      _ = multiDimErrorConst hS a b pL pU * (S.card : ℝ) / (K : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum_eq]
  calc
    |∑ k : S → Fin K, multiBumpBasis χ γ K k z * (g₀S z - multiBumpCoeff μ χ γ K g₀S k)|
      ≤ ∑ k : S → Fin K, |multiBumpBasis χ γ K k z * (g₀S z - multiBumpCoeff μ χ γ K g₀S k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : S → Fin K, multiBumpBasis χ γ K k z * |g₀S z - multiBumpCoeff μ χ γ K g₀S k| := by
        congr 1 with k
        rw [abs_mul, abs_of_nonneg (multiBumpBasis_nonneg hγ hχ k z)]
    _ ≤ ∑ k : S → Fin K, multiBumpBasis χ γ K k z *
          ((L : ℝ) * ∑ j : S, (∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν) /
            (∫ y, multiBumpBasis χ γ K k y ∂ν)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hterm k) (multiBumpBasis_nonneg hγ hχ k z)
    _ = (L : ℝ) * ∑ j : S, ∑ k : S → Fin K, multiBumpBasis χ γ K k z *
          ((∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν) /
            (∫ y, multiBumpBasis χ γ K k y ∂ν)) := by
        have hswap :
            (∑ k : S → Fin K, multiBumpBasis χ γ K k z *
              ((L : ℝ) * ∑ j : S, (∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν) /
                (∫ y, multiBumpBasis χ γ K k y ∂ν))) =
              ∑ k : S → Fin K, ∑ j : S, (L : ℝ) * (multiBumpBasis χ γ K k z *
                ((∫ y, multiBumpBasis χ γ K k y * |z j - y j| ∂ν) /
                  (∫ y, multiBumpBasis χ γ K k y ∂ν))) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hswap, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
    _ ≤ (L : ℝ) * ∑ j : S, oneDimErrorConst (a j) (b j) (pL j) (pU j) / (K : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) L.2
        exact sum_multiBumpBasis_mul_coord_ratio_le hμ hab hpL hρm hρb hK hz_box j
    _ ≤ (L : ℝ) * (multiDimErrorConst hS a b pL pU * (S.card : ℝ) / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoord_sum L.2
    _ = (L : ℝ) * multiDimErrorConst hS a b pL pU * (S.card : ℝ) / (K : ℝ) := by ring

private lemma integral_pi_eq_marginalIntegral_univ {p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] {S : Finset (Fin p)} (h : (S → ℝ) → ℝ) :
    ∫ y : S → ℝ, h y ∂(Measure.pi fun j : S ↦ μ j.1) =
      marginalIntegral (fun j : S ↦ μ j.1) Finset.univ h 0 := by
  let eSub : ↥(Finset.univ : Finset S) ≃ S :=
    { toFun := fun j ↦ j.1
      invFun := fun j ↦ ⟨j, Finset.mem_univ j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : (↥(Finset.univ : Finset S) → ℝ) ≃ᵐ (S → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : S ↦ ℝ) eSub
  have hmp : MeasurePreserving e
      (Measure.pi fun j : ↥(Finset.univ : Finset S) ↦ μ j.1.1)
      (Measure.pi fun j : S ↦ μ j.1) :=
    measurePreserving_piCongrLeft eSub (μ := fun j : S ↦ μ j.1)
  rw [← hmp.integral_comp', marginalIntegral_apply]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  apply congrArg h
  ext j
  have heq : Function.updateFinset (0 : S → ℝ) Finset.univ y j = y ⟨j, Finset.mem_univ j⟩ := by
    simp [Function.updateFinset]
  have heq2 : e y (eSub ⟨j, Finset.mem_univ j⟩) = y ⟨j, Finset.mem_univ j⟩ :=
    MeasurableEquiv.piCongrLeft_apply_apply eSub (β := fun _ : S ↦ ℝ) y ⟨j, Finset.mem_univ j⟩
  rw [heq, ← heq2]
  rfl

private lemma integral_erase_bumpBasis_mul_eq_zero {p : ℕ} {X : Fin p → Set ℝ}
    {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {S : Finset (Fin p)} (a b : S → ℝ) (ρ : S → ℝ → ℝ)
    (hX : ∀ j : S, X j.1 = Set.Icc (a j) (b j))
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    {g₀S : (S → ℝ) → ℝ} (hg_int : Integrable g₀S (Measure.pi fun j : S ↦ μ j.1))
    (hsz : SumToZero X μ S g₀S) (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : S → Fin K) (j₀ : S) :
    ∫ y : S → ℝ,
      (∏ j ∈ Finset.univ.erase j₀, bumpBasis (χ j) γ K (k j) (y j)) * g₀S y
      ∂(Measure.pi fun j : S ↦ μ j.1) = 0 := by
  let B : (S → ℝ) → ℝ := fun y ↦ ∏ j ∈ Finset.univ.erase j₀, bumpBasis (χ j) γ K (k j) (y j)
  have hB_meas : Measurable B :=
    Finset.measurable_prod (Finset.univ.erase j₀) fun j _ ↦
      (measurable_bumpBasis (χ j) γ K (k j)).comp (measurable_pi_apply j)
  have hB_bd : ∀ y : S → ℝ, ‖B y‖ ≤ 1 := fun y ↦ by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      fun j _ ↦ abs_bumpBasis_le_one (χ j) γ K (k j) (y j)
  have h_int : Integrable (fun y ↦ B y * g₀S y) (Measure.pi fun j : S ↦ μ j.1) :=
    hg_int.bdd_mul (c := 1) hB_meas.aestronglyMeasurable (ae_of_all _ hB_bd)
  let W : Finset S := Finset.univ.erase j₀
  have hdisj : Disjoint W ({j₀} : Finset S) :=
    Finset.disjoint_singleton_right.mpr (Finset.notMem_erase j₀ Finset.univ)
  have hunion : W ∪ {j₀} = Finset.univ := by
    ext j
    simp only [W, Finset.mem_union, Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton]
    tauto
  let eSub : ↥(W ∪ {j₀}) ≃ S :=
    { toFun := fun j ↦ j.1
      invFun := fun j ↦ ⟨j, hunion ▸ Finset.mem_univ j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : (↥(W ∪ {j₀}) → ℝ) ≃ᵐ (S → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : S ↦ ℝ) eSub
  have hmp : MeasurePreserving e
      (Measure.pi fun j : ↥(W ∪ {j₀}) ↦ μ j.1.1)
      (Measure.pi fun j : S ↦ μ j.1) :=
    measurePreserving_piCongrLeft eSub (μ := fun j : S ↦ μ j.1)
  have hint_union : Integrable
      (fun y : ↥(W ∪ {j₀}) → ℝ ↦
        (B * g₀S) (Function.updateFinset (0 : S → ℝ) (W ∪ {j₀}) y))
      (Measure.pi fun v : ↥(W ∪ {j₀}) ↦ μ v.1.1) := by
    have heq : (fun y : ↥(W ∪ {j₀}) → ℝ ↦
        (B * g₀S) (Function.updateFinset (0 : S → ℝ) (W ∪ {j₀}) y)) = fun y ↦ (B * g₀S) (e y) := by
      funext y
      refine congrArg (B * g₀S) ?_
      ext j
      have hmem : j ∈ W ∪ {j₀} := hunion ▸ Finset.mem_univ j
      have h1 : Function.updateFinset (0 : S → ℝ) (W ∪ {j₀}) y j = y ⟨j, hmem⟩ := by
        simp only [Function.updateFinset, hmem, ↓reduceDIte]
      have h2 : e y (eSub ⟨j, hmem⟩) = y ⟨j, hmem⟩ :=
        MeasurableEquiv.piCongrLeft_apply_apply eSub (β := fun _ : S ↦ ℝ) y ⟨j, hmem⟩
      rw [h1, ← h2]
      rfl
    rw [heq]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr h_int
  have hsupp_S : ∀ j : S, μ j.1 (X j.1)ᶜ = 0 := fun j ↦ by
    rw [hX j]
    exact measure_compl_Icc_eq_zero (hμ j)
  rw [show (fun y ↦ B y * g₀S y) = B * g₀S from rfl,
    integral_pi_eq_marginalIntegral_univ μ (B * g₀S), ← hunion,
    marginalIntegral_union (fun j : S ↦ μ j.1) hdisj hint_union, marginalIntegral_apply]
  simp_rw [marginalIntegral_singleton]
  have hae_W : ∀ᵐ w ∂(Measure.pi fun v : W ↦ μ v.1.1), ∀ v : W, w v ∈ X v.1.1 := by
    rw [Filter.eventually_all]
    intro v
    exact Measure.tendsto_eval_ae_ae.eventually (mem_ae_iff.mpr (hsupp_S v.1))
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_W] with w hw
  let u : S → ℝ := Function.updateFinset (0 : S → ℝ) W w
  have hB_const : ∀ t : ℝ, B (Function.update u j₀ t) = B u := fun t ↦ by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hupd_eq : ∀ t : ℝ, (B * g₀S) (Function.update u j₀ t) =
      B u * g₀S (Function.update u j₀ t) := fun t ↦ by
    dsimp only [Pi.mul_apply]
    rw [hB_const t]
  change (∫ t, (B * g₀S) (Function.update u j₀ t) ∂(μ j₀.1)) = 0
  simp_rw [hupd_eq, integral_const_mul]
  have hu : ∀ i : S, i ≠ j₀ → u i ∈ X i.1 := fun i hi ↦ by
    have hiW : i ∈ W := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hui : u i = w ⟨i, hiW⟩ := by simp [u, Function.updateFinset, hiW]
    rw [hui]
    exact hw ⟨i, hiW⟩
  have hg0 : ∫ t, g₀S (Function.update u j₀ t) ∂(μ j₀.1) = 0 := by
    rw [← setIntegral_eq_integral_of_measure_compl_eq_zero (hsupp_S j₀)]
    exact hsz j₀ u hu
  rw [hg0, mul_zero]

/-- Crucial coordinatewise zero-expectation identity for `multiBumpCoeff` (Appendix A.2,
`main.tex:1471`): for any coordinate $j_0 \in S$ and any fixing of the remaining bump indices,
$\sum_{r=1}^K \delta_{\mathbf{k}[j_0 \mapsto r]}\, \mathbb{E}[\ell_{j_0, r}] = 0$. -/
lemma sum_multiBumpCoeff_mul_integral_eq_zero {p : ℕ} {S : Finset (Fin p)}
    {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (a b pL pU : S → ℝ) (ρ : S → ℝ → ℝ)
    (hX : ∀ j : S, X j.1 = Set.Icc (a j) (b j))
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {L : ℝ≥0} {g₀S : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g₀S {z : S → ℝ | ∀ j : S, z j ∈ X j.1})
    (hsz : SumToZero X μ S g₀S) {K : ℕ} (hK : 1 ≤ K) (k : S → Fin K) (j₀ : S) :
    let χ : S → ℕ → ℝ := fun j ↦ quantilePartition (μ j.1) (a j) (b j) K
    let γ : ℝ := (K : ℝ)⁻¹ ^ 3
    ∑ r : Fin K,
      multiBumpCoeff μ χ γ K g₀S (Function.update k j₀ r) *
        (∫ t, bumpBasis (χ j₀) γ K r t ∂(μ j₀.1)) = 0 := by
  intro χ γ
  have hLip_box : LipschitzOnWith L g₀S {w : S → ℝ | ∀ j : S, w j ∈ Set.Icc (a j) (b j)} := by
    have hset : {w : S → ℝ | ∀ j : S, w j ∈ X j.1} =
        {w : S → ℝ | ∀ j : S, w j ∈ Set.Icc (a j) (b j)} := by
      ext w; simp [hX]
    exact hset ▸ hLip
  let ν : Measure (S → ℝ) := Measure.pi fun j : S ↦ μ j.1
  have hg_int : Integrable g₀S ν := integrable_of_lipschitzOn_box hμ hab hLip_box
  let P₀ : ℝ := ∏ j ∈ Finset.univ.erase j₀, ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1)
  have hP0_pos : 0 < P₀ :=
    Finset.prod_pos fun j _ ↦
      integral_bumpBasis_pos (hμ j) (hab j) (hpL j) (hρm j) (hρb j) hK (k j)
  have hden : ∀ r : Fin K,
      ∫ y, multiBumpBasis χ γ K (Function.update k j₀ r) y ∂ν =
        P₀ * ∫ t, bumpBasis (χ j₀) γ K r t ∂(μ j₀.1) := fun r ↦ by
    rw [integral_multiBumpBasis_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
    have hprod : ∏ j ∈ Finset.univ.erase j₀,
        ∫ t, bumpBasis (χ j) γ K (Function.update k j₀ r j) t ∂(μ j.1) = P₀ :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod, mul_comm]
  have hterm : ∀ r : Fin K,
      multiBumpCoeff μ χ γ K g₀S (Function.update k j₀ r) *
          (∫ t, bumpBasis (χ j₀) γ K r t ∂(μ j₀.1)) =
        (∫ y, multiBumpBasis χ γ K (Function.update k j₀ r) y * g₀S y ∂ν) / P₀ := fun r ↦ by
    have hr_pos : 0 < ∫ t, bumpBasis (χ j₀) γ K r t ∂(μ j₀.1) :=
      integral_bumpBasis_pos (hμ j₀) (hab j₀) (hpL j₀) (hρm j₀) (hρb j₀) hK r
    rw [multiBumpCoeff_apply, hden r]
    dsimp only [ν]
    have hr_ne : (∫ t, bumpBasis (χ j₀) γ K r t ∂(μ j₀.1)) ≠ 0 := hr_pos.ne'
    have hP0_ne : P₀ ≠ 0 := hP0_pos.ne'
    field_simp
  simp_rw [hterm, ← Finset.sum_div]
  rw [← integral_finsetSum Finset.univ fun r _ ↦
    integrable_multiBumpBasis_mul χ γ K hg_int (Function.update k j₀ r)]
  have hsum_y : ∀ y : S → ℝ,
      (∑ r : Fin K, multiBumpBasis χ γ K (Function.update k j₀ r) y * g₀S y) =
        (∏ j ∈ Finset.univ.erase j₀, bumpBasis (χ j) γ K (k j) (y j)) * g₀S y := fun y ↦ by
    have hfact : ∀ r : Fin K, multiBumpBasis χ γ K (Function.update k j₀ r) y =
        (∏ j ∈ Finset.univ.erase j₀, bumpBasis (χ j) γ K (k j) (y j)) *
          bumpBasis (χ j₀) γ K r (y j₀) := fun r ↦ by
      rw [multiBumpBasis_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        Function.update_self]
      have hprod : ∏ j ∈ Finset.univ.erase j₀,
          bumpBasis (χ j) γ K (Function.update k j₀ r j) (y j) =
          ∏ j ∈ Finset.univ.erase j₀, bumpBasis (χ j) γ K (k j) (y j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod, mul_comm]
    simp_rw [hfact]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_bumpBasis_eq_one (χ j₀) γ hK (y j₀), mul_one]
  simp_rw [hsum_y,
    integral_erase_bumpBasis_mul_eq_zero a b ρ hX hμ hg_int hsz χ γ K k j₀, zero_div]

/-- The multi-dimensional bump approximation `multiBumpApprox` constructed from `multiBumpCoeff`
of a `SumToZero` function satisfies `SumToZero` itself. -/
lemma sumToZero_multiBumpApprox {p : ℕ} {S : Finset (Fin p)}
    {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (a b pL pU : S → ℝ) (ρ : S → ℝ → ℝ)
    (hX : ∀ j : S, X j.1 = Set.Icc (a j) (b j))
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {L : ℝ≥0} {g₀S : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g₀S {z : S → ℝ | ∀ j : S, z j ∈ X j.1})
    (hsz : SumToZero X μ S g₀S) {K : ℕ} (hK : 1 ≤ K) :
    let χ : S → ℕ → ℝ := fun j ↦ quantilePartition (μ j.1) (a j) (b j) K
    let γ : ℝ := (K : ℝ)⁻¹ ^ 3
    SumToZero X μ S (multiBumpApprox χ γ K (multiBumpCoeff μ χ γ K g₀S)) := by
  intro χ γ j₀ z _
  have hcompl : μ j₀.1 (X j₀.1)ᶜ = 0 := by
    rw [hX j₀]; exact measure_compl_Icc_eq_zero (hμ j₀)
  rw [setIntegral_eq_integral_of_measure_compl_eq_zero hcompl]
  simp_rw [multiBumpApprox_apply]
  have hi_k : ∀ k : S → Fin K,
      Integrable (fun t ↦ multiBumpCoeff μ χ γ K g₀S k *
        multiBumpBasis χ γ K k (Function.update z j₀ t)) (μ j₀.1) := fun k ↦ by
    have hcont : Continuous fun t ↦ multiBumpCoeff μ χ γ K g₀S k *
        multiBumpBasis χ γ K k (Function.update z j₀ t) := by
      refine continuous_const.mul ((continuous_multiBumpBasis χ γ K k).comp ?_)
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i = j₀
      · subst hi; simpa using continuous_id'
      · simpa [hi] using continuous_const
    exact Integrable.of_bound hcont.measurable.aestronglyMeasurable
      (|multiBumpCoeff μ χ γ K g₀S k| * 1) (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_multiBumpBasis_le_one χ γ K k _) (abs_nonneg _))
  rw [integral_finsetSum Finset.univ fun k _ ↦ hi_k k]
  let e : ((S → Fin K) ≃ ({i : S // i ≠ j₀} → Fin K) × Fin K) :=
    { toFun := fun k ↦ (fun i ↦ k i.1, k j₀)
      invFun := fun q i ↦ if hi : i = j₀ then q.2 else q.1 ⟨i, hi⟩
      left_inv := fun k ↦ funext fun i ↦ by
        by_cases hi : i = j₀ <;> simp [hi]
      right_inv := fun ⟨k', r⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.2]) (by simp) }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k' _ ↦ ?_
  let kBase : S → Fin K := fun i ↦ if hi : i = j₀ then ⟨0, hK⟩ else k' ⟨i, hi⟩
  have hterm : ∀ r : Fin K,
      (∫ t, multiBumpCoeff μ χ γ K g₀S (e.symm (k', r)) *
          multiBumpBasis χ γ K (e.symm (k', r)) (Function.update z j₀ t) ∂(μ j₀.1)) =
        (∏ i ∈ Finset.univ.erase j₀, bumpBasis (χ i) γ K (kBase i) (z i)) *
          (multiBumpCoeff μ χ γ K g₀S (Function.update kBase j₀ r) *
            ∫ t, bumpBasis (χ j₀) γ K r t ∂(μ j₀.1)) := fun r ↦ by
    have he_upd : e.symm (k', r) = Function.update kBase j₀ r := by
      funext i
      by_cases hi : i = j₀
      · subst hi; simp [e]
      · simp [e, kBase, hi]
    rw [he_upd]
    have hbb : ∀ t : ℝ, multiBumpBasis χ γ K (Function.update kBase j₀ r)
        (Function.update z j₀ t) =
        (∏ i ∈ Finset.univ.erase j₀, bumpBasis (χ i) γ K (kBase i) (z i)) *
          bumpBasis (χ j₀) γ K r t := fun t ↦ by
      rw [multiBumpBasis_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        Function.update_self, Function.update_self]
      have hprod : ∏ i ∈ Finset.univ.erase j₀,
          bumpBasis (χ i) γ K (Function.update kBase j₀ r i) (Function.update z j₀ t i) =
          ∏ i ∈ Finset.univ.erase j₀, bumpBasis (χ i) γ K (kBase i) (z i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hne := Finset.ne_of_mem_erase hi
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
      rw [hprod, mul_comm]
    simp_rw [hbb]
    have hpull : ∀ t : ℝ,
        multiBumpCoeff μ χ γ K g₀S (Function.update kBase j₀ r) *
          ((∏ i ∈ Finset.univ.erase j₀, bumpBasis (χ i) γ K (kBase i) (z i)) *
            bumpBasis (χ j₀) γ K r t) =
        ((∏ i ∈ Finset.univ.erase j₀, bumpBasis (χ i) γ K (kBase i) (z i)) *
          multiBumpCoeff μ χ γ K g₀S (Function.update kBase j₀ r)) *
          bumpBasis (χ j₀) γ K r t := fun t ↦ by ring
    simp_rw [hpull, integral_const_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_multiBumpCoeff_mul_integral_eq_zero a b pL pU ρ hX hμ hab hpL hρm hρb hLip hsz hK
    kBase j₀, mul_zero]

end MultiDimBumpApprox

end Papers.arxiv_2502_15215
