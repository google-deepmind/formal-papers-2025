module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_14123.Defs
public import Papers.arxiv_2510_14123.LagrangianBridgeMultiD

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Dimensional Dynamics with `(λ, Λ)`-Convex Interaction Potentials

Lagrangian free-energy and cross-term dissipation identities `(6.1)`–`(6.2)` together with
hypocoercive exponential decay in arbitrary spatial dimension `d ≥ 1` for bounded radial
communication weights (`Proposition 6.1(i)`, `LT_hydro_final_v2.tex:2467-2481`) of José A. Carrillo,
Young-Pil Choi, Dowan Koo, and Oliver Tse, *Exponential and algebraic decay in Euler--alignment
system with nonlocal interaction forces* (`arXiv:2510.14123v2`, Sections 6 and 6.1). Weakly
singular weights (`Proposition 6.1(ii)`) and Eulerian convergence (`Theorem 1.3`) belong to
`MultiDConvexMain.lean`.

## Main declarations

- Section 1 (Free energy & cross-term dissipation identities `(6.1)` and `(6.2)`):
  `freeEnergyMultiD`, `crossTermMultiD`, `l2DeviationMultiD`,
  `IsLagrangianSolMultiD.integrable_quadratics`,
  `IsLagrangianSolMultiD.l2DeviationMultiD_eq_prod`,
  `IsLagrangianSolMultiD.continuousOn_observables`, `hasDerivWithinAt_freeEnergyMultiD`,
  `hasDerivWithinAt_crossTermMultiD`.
- Section 2 (Bounded communication weights, `Proposition 6.1(i)`): `prop_6_1_i`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Papers.arxiv_2510_14123

/-! ### Section 1: Multi-dimensional free energy, cross term, and `L²` deviation -/

/-- Multi-dimensional Lagrangian free energy functional `(6.1)`:
`F(t) = ∬ (W(η(t, x) - η(t, y)) - W(0)) dμ₀ dμ₀ + (1/2) ∬ ‖v(t, x) - v(t, y)‖² dμ₀ dμ₀`. -/
noncomputable def freeEnergyMultiD {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∫ p, (W (η t p.1 - η t p.2) - W 0) ∂(μ₀.prod μ₀) +
    (1 / 2 : ℝ) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂(μ₀.prod μ₀)

/-- Unfolding identity for `freeEnergyMultiD`. -/
theorem freeEnergyMultiD_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    freeEnergyMultiD W μ₀ η v = fun t ↦
      ∫ p, (W (η t p.1 - η t p.2) - W 0) ∂(μ₀.prod μ₀) +
        (1 / 2 : ℝ) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂(μ₀.prod μ₀) := by rfl

/-- Pointwise evaluation of `freeEnergyMultiD`. -/
@[simp]
theorem freeEnergyMultiD_apply {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    freeEnergyMultiD W μ₀ η v t =
      ∫ p, (W (η t p.1 - η t p.2) - W 0) ∂(μ₀.prod μ₀) +
        (1 / 2 : ℝ) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂(μ₀.prod μ₀) := by rfl

/-- Multi-dimensional position--velocity cross term `(6.2)`:
`I_cross(t) = ∬ ⟨η(t, x) - η(t, y), v(t, x) - v(t, y)⟩ dμ₀ dμ₀`. -/
noncomputable def crossTermMultiD {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∫ p, inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2) ∂(μ₀.prod μ₀)

/-- Unfolding identity for `crossTermMultiD`. -/
theorem crossTermMultiD_def {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    crossTermMultiD μ₀ η v = fun t ↦
      ∫ p, inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2) ∂(μ₀.prod μ₀) := by rfl

/-- Pointwise evaluation of `crossTermMultiD`. -/
@[simp]
theorem crossTermMultiD_apply {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    crossTermMultiD μ₀ η v t =
      ∫ p, inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2) ∂(μ₀.prod μ₀) := by rfl

/-- Multi-dimensional `L²` position--velocity deviation functional `L(t)` (`(6.9)`):
`L(t) = ∬ (‖η(t, x) - η(t, y)‖² + ‖v(t, x) - v(t, y)‖²) dμ₀(y) dμ₀(x)`. -/
noncomputable def l2DeviationMultiD {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∫ x, ∫ y, (‖η t x - η t y‖ ^ 2 + ‖v t x - v t y‖ ^ 2) ∂μ₀ ∂μ₀

/-- Unfolding identity for `l2DeviationMultiD`. -/
theorem l2DeviationMultiD_def {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    l2DeviationMultiD μ₀ η v = fun t ↦
      ∫ x, ∫ y, (‖η t x - η t y‖ ^ 2 + ‖v t x - v t y‖ ^ 2) ∂μ₀ ∂μ₀ := by rfl

/-- Pointwise evaluation of `l2DeviationMultiD`. -/
@[simp]
theorem l2DeviationMultiD_apply {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    l2DeviationMultiD μ₀ η v t =
      ∫ x, ∫ y, (‖η t x - η t y‖ ^ 2 + ‖v t x - v t y‖ ^ 2) ∂μ₀ ∂μ₀ := by rfl

private noncomputable def accMultiD {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ → ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(∫ y, gradient W (η τ x - η τ y) ∂densityMeasure ρ₀) -
    ∫ y, φ ‖η τ x - η τ y‖ • (v τ x - v τ y) ∂densityMeasure ρ₀

private lemma norm_sub_sq_le_two_add {E : Type*} [SeminormedAddCommGroup E] (a b : E)
    {Ma Mb : ℝ} (ha : ‖a‖ ^ 2 ≤ Ma) (hb : ‖b‖ ^ 2 ≤ Mb) : ‖a - b‖ ^ 2 ≤ 2 * (Ma + Mb) := by
  nlinarith [norm_sub_le a b, sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b)]

private lemma abs_inner_sub_le_two_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a₁ a₂ b₁ b₂ : E) {M₁ M₂ : ℝ} (h₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≤ M₁)
    (h₂ : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 ≤ M₂) : |inner ℝ (a₁ - a₂) (b₁ - b₂)| ≤ 2 * (M₁ + M₂) := by
  have ha : ‖a₁ - a₂‖ ^ 2 ≤ 2 * (M₁ + M₂) :=
    norm_sub_sq_le_two_add a₁ a₂ (by linarith [sq_nonneg ‖b₁‖]) (by linarith [sq_nonneg ‖b₂‖])
  have hb : ‖b₁ - b₂‖ ^ 2 ≤ 2 * (M₁ + M₂) :=
    norm_sub_sq_le_two_add b₁ b₂ (by linarith [sq_nonneg ‖a₁‖]) (by linarith [sq_nonneg ‖a₂‖])
  exact (abs_real_inner_le_norm _ _).trans
    (by nlinarith [sq_nonneg (‖a₁ - a₂‖ - ‖b₁ - b₂‖), norm_nonneg (a₁ - a₂), norm_nonneg (b₁ - b₂)])

private lemma mem_Icc_nhdsWithin_Ici {t T : ℝ} (hT : t < T) :
    Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici 0] t :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Set.Iio T, Iio_mem_nhds hT, fun _ hu ↦ ⟨hu.2, le_of_lt hu.1⟩⟩

private lemma integral_prod_sub_left_symm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} [SFinite μ]
    {w : α → E} {F : α × α → E}
    (hint : Integrable (fun p : α × α ↦ inner ℝ (w p.1) (F p)) (μ.prod μ))
    (hsymm : ∀ x y, F (y, x) = -F (x, y)) :
    2 * ∫ p : α × α, inner ℝ (w p.1) (F p) ∂(μ.prod μ) =
      ∫ p : α × α, inner ℝ (w p.1 - w p.2) (F p) ∂(μ.prod μ) := by
  have hint2 : Integrable (fun p : α × α ↦ inner ℝ (w p.2) (F p)) (μ.prod μ) := by
    refine hint.swap.neg.congr (.of_forall fun ⟨x, y⟩ ↦ ?_)
    simp only [Pi.neg_apply, Function.comp_apply, Prod.swap, hsymm x y, inner_neg_right, neg_neg]
  have hswap : ∫ p : α × α, inner ℝ (w p.1) (F p) ∂(μ.prod μ) =
      -(∫ p : α × α, inner ℝ (w p.2) (F p) ∂(μ.prod μ)) := by
    nth_rw 1 [← integral_prod_swap]
    rw [show (fun p : α × α ↦ inner ℝ (w p.swap.1) (F p.swap)) =
        fun p ↦ -(inner ℝ (w p.2) (F p)) from
        funext fun ⟨x, y⟩ ↦ by simp only [Prod.swap, hsymm x y, inner_neg_right],
      integral_neg]
  have hdiff : ∫ p : α × α, inner ℝ (w p.1 - w p.2) (F p) ∂(μ.prod μ) =
      (∫ p : α × α, inner ℝ (w p.1) (F p) ∂(μ.prod μ)) -
        ∫ p : α × α, inner ℝ (w p.2) (F p) ∂(μ.prod μ) := by
    rw [← integral_sub hint hint2]
    exact integral_congr_ae (.of_forall fun _ ↦ inner_sub_left _ _ _)
  linarith

/-- Product-measure integrability of quadratic and dissipative observables. -/
theorem IsLagrangianSolMultiD.integrable_quadratics {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖η t p.1 - η t p.2‖ ^ 2) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖v t p.1 - v t p.2‖ ^ 2) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      W (η t p.1 - η t p.2) - W 0) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖ ^ 2)
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ ‖η t p.1 - η t p.2‖ * inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hφ' := (isCommWeight_iff φ).mp hφ
  obtain ⟨M, hMint, hM⟩ := h.moment_bound t ht
  obtain ⟨G, hGint, hG⟩ := h.align_bound t ht
  have hdomM : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (M p.1 + M p.2)) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
    ((hMint.comp_fst (densityMeasure ρ₀)).add (hMint.comp_snd (densityMeasure ρ₀))).const_mul 2
  have hη_m : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      η t p.1 - η t p.2) :=
    ((h.continuous_eta t).comp continuous_fst).sub ((h.continuous_eta t).comp continuous_snd)
  have hv_m : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v t p.1 - v t p.2) :=
    ((h.continuous_v t).comp continuous_fst).sub ((h.continuous_v t).comp continuous_snd)
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖η t p.1 - η t p.2‖ ^ 2) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine hdomM.mono' (hη_m.norm.pow 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le_two_add _ _
      (by linarith [hM t ⟨ht, le_rfl⟩ p.1, sq_nonneg ‖v t p.1‖])
      (by linarith [hM t ⟨ht, le_rfl⟩ p.2, sq_nonneg ‖v t p.2‖])
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖v t p.1 - v t p.2‖ ^ 2) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine hdomM.mono' (hv_m.norm.pow 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le_two_add _ _
      (by linarith [hM t ⟨ht, le_rfl⟩ p.1, sq_nonneg ‖η t p.1‖])
      (by linarith [hM t ⟨ht, le_rfl⟩ p.2, sq_nonneg ‖η t p.2‖])
  have h3 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      W (η t p.1 - η t p.2) - W 0) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine (h1.const_mul (Lam / 2)).mono'
      ((hW'.2.2.1.continuous.comp hη_m).sub continuous_const).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hqb := hW.quadratic_bounds (η t p.1 - η t p.2)
    rw [Real.norm_of_nonneg (le_trans (by positivity [hW'.1]) hqb.1)]; exact hqb.2
  have h4 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine hdomM.mono' (hη_m.inner hv_m).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_inner_sub_le_two_add _ _ _ _ (hM t ⟨ht, le_rfl⟩ p.1) (hM t ⟨ht, le_rfl⟩ p.2)
  have hφ_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ ‖η t p.1 - η t p.2‖) := hφ.measurable_comp_norm.comp hη_m.measurable
  have hGsum := hGint.add hGint.swap
  have hG_bd : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (‖η t p.1‖ + ‖v t p.1‖ + (‖η t p.2‖ + ‖v t p.2‖)) *
        (φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖) ≤ G p + G p.swap := fun p ↦ by
    have hφ0 := hφ'.1 _ (norm_nonneg (η t p.1 - η t p.2))
    have hw0 := mul_nonneg hφ0 (norm_nonneg (v t p.1 - v t p.2))
    have hle1 := hG t ⟨ht, le_rfl⟩ p.1 p.2
    have hle2 := hG t ⟨ht, le_rfl⟩ p.2 p.1
    rw [norm_sub_rev (η t p.2), norm_sub_rev (v t p.2)] at hle2
    have hsum : (‖η t p.1‖ + ‖v t p.1‖) * (φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖) ≤
        G p ∧ (‖η t p.2‖ + ‖v t p.2‖) * (φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖) ≤
        G p.swap := ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) hw0) hle1,
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hw0) hle2⟩
    linarith [hsum.1, hsum.2]
  have h5 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖ ^ 2)
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine hGsum.mono' (hφ_meas.mul (hv_m.norm.pow 2).measurable).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hφ0 := hφ'.1 _ (norm_nonneg (η t p.1 - η t p.2))
    have hw0 := mul_nonneg hφ0 (norm_nonneg (v t p.1 - v t p.2))
    rw [Real.norm_of_nonneg (mul_nonneg hφ0 (sq_nonneg _))]
    calc φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖ ^ 2
        = (φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖) * ‖v t p.1 - v t p.2‖ := by ring
      _ ≤ (φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖) *
            (‖η t p.1‖ + ‖v t p.1‖ + (‖η t p.2‖ + ‖v t p.2‖)) :=
          mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (by linarith [norm_nonneg (η t p.1), norm_nonneg (η t p.2)]))
            hw0
      _ ≤ G p + G p.swap := by linarith [hG_bd p]
  have h6 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ ‖η t p.1 - η t p.2‖ * inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine hGsum.mono' (hφ_meas.mul (hη_m.inner hv_m).measurable).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hφ0 := hφ'.1 _ (norm_nonneg (η t p.1 - η t p.2))
    have hw0 := mul_nonneg hφ0 (norm_nonneg (v t p.1 - v t p.2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ0]
    calc φ ‖η t p.1 - η t p.2‖ * |inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2)|
        ≤ (φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖) * ‖η t p.1 - η t p.2‖ := by
          linarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (η t p.1 - η t p.2)
            (v t p.1 - v t p.2)) hφ0]
      _ ≤ (φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖) *
            (‖η t p.1‖ + ‖v t p.1‖ + (‖η t p.2‖ + ‖v t p.2‖)) :=
          mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (by linarith [norm_nonneg (v t p.1), norm_nonneg (v t p.2)]))
            hw0
      _ ≤ G p + G p.swap := by linarith [hG_bd p]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Product-integral representation of `l2DeviationMultiD`. -/
theorem IsLagrangianSolMultiD.l2DeviationMultiD_eq_prod {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {t : ℝ} (ht : 0 ≤ t) :
    l2DeviationMultiD (densityMeasure ρ₀) η v t =
      ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) +
        ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
  have := h.isProbabilityMeasure
  obtain ⟨h1, h2, _⟩ := h.integrable_quadratics hW hφ ht
  rw [l2DeviationMultiD_apply, ← integral_prod _ (h1.fun_add h2), integral_add h1 h2]

/-- Continuity of `freeEnergyMultiD`, `crossTermMultiD`, and `l2DeviationMultiD` on `[0, ∞)`. -/
theorem IsLagrangianSolMultiD.continuousOn_observables {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) :
    ContinuousOn (freeEnergyMultiD W (densityMeasure ρ₀) η v) (Set.Ici 0) ∧
    ContinuousOn (crossTermMultiD (densityMeasure ρ₀) η v) (Set.Ici 0) ∧
    ContinuousOn (l2DeviationMultiD (densityMeasure ρ₀) η v) (Set.Ici 0) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hIcc : ∀ T ≥ 0,
      ContinuousOn (freeEnergyMultiD W (densityMeasure ρ₀) η v) (Set.Icc 0 T) ∧
      ContinuousOn (crossTermMultiD (densityMeasure ρ₀) η v) (Set.Icc 0 T) ∧
      ContinuousOn (l2DeviationMultiD (densityMeasure ρ₀) η v) (Set.Icc 0 T) := fun T hT ↦ by
    obtain ⟨M, hMint, hM⟩ := h.moment_bound T hT
    have hdomM : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (M p.1 + M p.2)) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
      ((hMint.comp_fst (densityMeasure ρ₀)).add (hMint.comp_snd (densityMeasure ρ₀))).const_mul 2
    have hη_c : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        η q.1 q.2.1 - η q.1 q.2.2) :=
      (h.eta_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
        (h.eta_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hv_c : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        v q.1 q.2.1 - v q.1 q.2.2) :=
      (h.v_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
        (h.v_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hc_η2 : ContinuousOn
        (fun s ↦ ∫ p, ‖η s p.1 - η s p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)))
        (Set.Icc 0 T) := by
      refine MeasureTheory.continuousOn_of_dominated
        (fun s hs ↦ (h.integrable_quadratics hW hφ hs.1).1.aestronglyMeasurable)
        (fun s hs ↦ .of_forall fun p ↦ ?_) hdomM
        (.of_forall fun _ ↦ ((hη_c.comp (continuous_id.prodMk continuous_const)).norm.pow
          2).continuousOn)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sub_sq_le_two_add _ _
        (by linarith [hM s hs p.1, sq_nonneg ‖v s p.1‖])
        (by linarith [hM s hs p.2, sq_nonneg ‖v s p.2‖])
    have hc_v2 : ContinuousOn
        (fun s ↦ ∫ p, ‖v s p.1 - v s p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)))
        (Set.Icc 0 T) := by
      refine MeasureTheory.continuousOn_of_dominated
        (fun s hs ↦ (h.integrable_quadratics hW hφ hs.1).2.1.aestronglyMeasurable)
        (fun s hs ↦ .of_forall fun p ↦ ?_) hdomM
        (.of_forall fun _ ↦ ((hv_c.comp (continuous_id.prodMk continuous_const)).norm.pow
          2).continuousOn)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sub_sq_le_two_add _ _
        (by linarith [hM s hs p.1, sq_nonneg ‖η s p.1‖])
        (by linarith [hM s hs p.2, sq_nonneg ‖η s p.2‖])
    have hc_W : ContinuousOn
        (fun s ↦ ∫ p, (W (η s p.1 - η s p.2) - W 0) ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)))
        (Set.Icc 0 T) := by
      refine MeasureTheory.continuousOn_of_dominated
        (fun s hs ↦ (h.integrable_quadratics hW hφ hs.1).2.2.1.aestronglyMeasurable)
        (fun s hs ↦ .of_forall fun p ↦ ?_) (hdomM.const_mul (Lam / 2))
        (.of_forall fun _ ↦ (((hW'.2.2.1.continuous.comp hη_c).sub continuous_const).comp
          (continuous_id.prodMk continuous_const)).continuousOn)
      have hqb := hW.quadratic_bounds (η s p.1 - η s p.2)
      rw [Real.norm_of_nonneg (le_trans (by positivity [hW'.1]) hqb.1)]
      exact hqb.2.trans (mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_add _ _
        (by linarith [hM s hs p.1, sq_nonneg ‖v s p.1‖])
        (by linarith [hM s hs p.2, sq_nonneg ‖v s p.2‖]))
        (by linarith [hW'.1, hW'.2.1]))
    have hc_cr : ContinuousOn (crossTermMultiD (densityMeasure ρ₀) η v) (Set.Icc 0 T) := by
      rw [crossTermMultiD_def]
      refine MeasureTheory.continuousOn_of_dominated
        (fun s hs ↦ (h.integrable_quadratics hW hφ hs.1).2.2.2.1.aestronglyMeasurable)
        (fun s hs ↦ .of_forall fun p ↦ ?_) hdomM
        (.of_forall fun _ ↦ ((hη_c.inner hv_c).comp
          (continuous_id.prodMk continuous_const)).continuousOn)
      rw [Real.norm_eq_abs]
      exact abs_inner_sub_le_two_add _ _ _ _ (hM s hs p.1) (hM s hs p.2)
    exact ⟨by rw [freeEnergyMultiD_def]; exact hc_W.add (continuousOn_const.mul hc_v2),
      hc_cr, (hc_η2.add hc_v2).congr fun s hs ↦ h.l2DeviationMultiD_eq_prod hW hφ hs.1⟩
  have lift_Ici : ∀ {g : ℝ → ℝ}, (∀ T ≥ 0, ContinuousOn g (Set.Icc 0 T)) →
      ContinuousOn g (Set.Ici 0) := fun hg t ht ↦
    ((hg (t + 1) (by linarith [show (0 : ℝ) ≤ t from ht])) t
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_Icc_nhdsWithin_Ici (by linarith))
  exact ⟨lift_Ici fun T hT ↦ (hIcc T hT).1,
    lift_Ici fun T hT ↦ (hIcc T hT).2.1,
    lift_Ici fun T hT ↦ (hIcc T hT).2.2⟩

/-- Shared domination and symmetrization for `⟨w τ x - w τ y, accMultiD τ x - accMultiD τ y⟩`. -/
private theorem IsLagrangianSolMultiD.force_pair_symm_and_bound {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {T : ℝ} (hT : 0 ≤ T)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hw_cont : ∀ τ ∈ Set.Icc 0 T, Continuous (w τ))
    (hw_M : ∀ τ ∈ Set.Icc 0 T, ∀ x, ‖w τ x‖ ^ 2 ≤ ‖η τ x‖ ^ 2 + ‖v τ x‖ ^ 2)
    (hw_G : ∀ τ ∈ Set.Icc 0 T, ∀ x y,
      ‖w τ x‖ * (φ ‖η τ x - η τ y‖ * ‖v τ x - v τ y‖) ≤
        (1 + ‖η τ x‖ + ‖v τ x‖) * (φ ‖η τ x - η τ y‖ * ‖v τ x - v τ y‖)) :
    ∃ B : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable B ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ∧
      (∀ᵐ p ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)), ∀ τ ∈ Set.Icc 0 T,
        |inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.1 - accMultiD W φ ρ₀ η v τ p.2)| ≤
          B p) ∧
      (∀ τ ∈ Set.Icc 0 T,
        ∫ p, inner ℝ (w τ p.1 - w τ p.2)
          (accMultiD W φ ρ₀ η v τ p.1 - accMultiD W φ ρ₀ η v τ p.2)
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) =
        -(∫ p, inner ℝ (w τ p.1 - w τ p.2) (gradient W (η τ p.1 - η τ p.2))
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) -
          ∫ p, φ ‖η τ p.1 - η τ p.2‖ * inner ℝ (w τ p.1 - w τ p.2) (v τ p.1 - v τ p.2)
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hφ' := (isCommWeight_iff φ).mp hφ
  have hLam0 : 0 ≤ Lam := le_trans hW'.1.le hW'.2.1
  obtain ⟨M, hMint, hM⟩ := h.moment_bound T hT
  obtain ⟨G, hGint, hG⟩ := h.align_bound T hT
  have hMnn : ∀ x, 0 ≤ M x := fun x ↦ le_trans (by positivity) (hM 0 ⟨le_rfl, hT⟩ x)
  set C_M : ℝ := ∫ z, (1 + M z) ∂densityMeasure ρ₀
  have h1M : Integrable (fun z ↦ 1 + M z) (densityMeasure ρ₀) :=
    (integrable_const (1 : ℝ)).fun_add hMint
  have hCM_nn : 0 ≤ C_M := integral_nonneg fun z ↦ add_nonneg zero_le_one (hMnn z)
  set G1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ z, G (x, z) ∂densityMeasure ρ₀
  have hG1_int : Integrable G1 (densityMeasure ρ₀) := hGint.integral_prod_left
  set B : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    Lam * ((4 + 2 * C_M) * (2 + M p.1 + M p.2)) +
      G1 p.1 + G1 p.2 + G1 p.1 * (1 + M p.2) + (1 + M p.1) * G1 p.2
  have hB_int : Integrable B ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    have hlin : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Lam * ((4 + 2 * C_M) * (2 + M p.1 + M p.2)))
        ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
      (((((integrable_const (2 : ℝ)).fun_add (hMint.comp_fst (densityMeasure ρ₀))).fun_add
        (hMint.comp_snd (densityMeasure ρ₀))).const_mul (4 + 2 * C_M))).const_mul Lam
    exact (((hlin.fun_add (hG1_int.comp_fst (densityMeasure ρ₀))).fun_add
      (hG1_int.comp_snd (densityMeasure ρ₀))).fun_add (hG1_int.mul_prod h1M)).fun_add
      (h1M.mul_prod hG1_int)
  have hnorm_W : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x,
      ‖∫ z, gradient W (η τ x - η τ z) ∂densityMeasure ρ₀‖ ≤ Lam * ‖η τ x‖ + Lam * C_M :=
    fun τ hτ x ↦ by
      have hrhs : Integrable (fun z ↦ Lam * ‖η τ x‖ + Lam * (1 + M z)) (densityMeasure ρ₀) :=
        (integrable_const _).fun_add (h1M.const_mul Lam)
      have hdom : ∀ z, ‖gradient W (η τ x - η τ z)‖ ≤ Lam * ‖η τ x‖ + Lam * (1 + M z) := fun z ↦ by
        have hz : ‖η τ z‖ ≤ 1 + M z := by
          nlinarith [hM τ hτ z, sq_nonneg ‖v τ z‖, sq_nonneg (‖η τ z‖ - 1)]
        calc ‖gradient W (η τ x - η τ z)‖ ≤ Lam * ‖η τ x - η τ z‖ := hW.norm_gradient_le _
          _ ≤ Lam * (‖η τ x‖ + ‖η τ z‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hLam0
          _ ≤ Lam * ‖η τ x‖ + Lam * (1 + M z) := by nlinarith
      calc ‖∫ z, gradient W (η τ x - η τ z) ∂densityMeasure ρ₀‖
          ≤ ∫ z, ‖gradient W (η τ x - η τ z)‖ ∂densityMeasure ρ₀ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, (Lam * ‖η τ x‖ + Lam * (1 + M z)) ∂densityMeasure ρ₀ :=
            integral_mono (hrhs.mono' (hW.continuous_gradient.comp
              (continuous_const.sub (h.continuous_eta τ))).norm.aestronglyMeasurable
              (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom z))
              hrhs hdom
        _ = Lam * ‖η τ x‖ + Lam * C_M := by
            rw [integral_add (integrable_const _) (h1M.const_mul Lam), integral_const,
              probReal_univ, one_smul, integral_const_mul]
  have hA_bd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (fun z ↦ G (x, z)) (densityMeasure ρ₀) →
      ‖∫ z, φ ‖η τ x - η τ z‖ • (v τ x - v τ z) ∂densityMeasure ρ₀‖ ≤ G1 x ∧
      ‖w τ x‖ * ‖∫ z, φ ‖η τ x - η τ z‖ • (v τ x - v τ z) ∂densityMeasure ρ₀‖ ≤ G1 x :=
    fun τ hτ x hGx ↦ by
      have hma : AEStronglyMeasurable (fun z ↦ φ ‖η τ x - η τ z‖ • (v τ x - v τ z))
          (densityMeasure ρ₀) :=
        ((hφ.measurable_comp_norm.comp
          (continuous_const.sub (h.continuous_eta τ)).measurable).aestronglyMeasurable).smul
          (continuous_const.sub (h.continuous_v τ)).aestronglyMeasurable
      have hd1 : ∀ z, ‖φ ‖η τ x - η τ z‖ • (v τ x - v τ z)‖ ≤ G (x, z) := fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hφ'.1 _ (norm_nonneg _))]
        exact (le_mul_of_one_le_left (mul_nonneg (hφ'.1 _ (norm_nonneg _)) (norm_nonneg _))
          (by linarith [norm_nonneg (η τ x), norm_nonneg (v τ x)])).trans (hG τ hτ x z)
      have hd2 : ∀ z, ‖w τ x‖ * ‖φ ‖η τ x - η τ z‖ • (v τ x - v τ z)‖ ≤ G (x, z) := fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hφ'.1 _ (norm_nonneg _))]
        exact (hw_G τ hτ x z).trans (hG τ hτ x z)
      refine ⟨(norm_integral_le_integral_norm _).trans (integral_mono
        (hGx.mono' hma.norm (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hd1 z)) hGx hd1), ?_⟩
      calc ‖w τ x‖ * ‖∫ z, φ ‖η τ x - η τ z‖ • (v τ x - v τ z) ∂densityMeasure ρ₀‖
          ≤ ‖w τ x‖ * ∫ z, ‖φ ‖η τ x - η τ z‖ • (v τ x - v τ z)‖ ∂densityMeasure ρ₀ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
        _ = ∫ z, ‖w τ x‖ * ‖φ ‖η τ x - η τ z‖ • (v τ x - v τ z)‖ ∂densityMeasure ρ₀ :=
            (integral_const_mul _ _).symm
        _ ≤ G1 x := integral_mono (hGx.mono' (hma.norm.const_mul _) (.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact hd2 z)) hGx hd2
  have hB_ae_norm : ∀ᵐ p ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)), ∀ τ ∈ Set.Icc (0 : ℝ) T,
      (‖w τ p.1‖ + ‖w τ p.2‖) *
        (‖accMultiD W φ ρ₀ η v τ p.1‖ + ‖accMultiD W φ ρ₀ η v τ p.2‖) ≤ B p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGint.prod_right_ae,
      Measure.quasiMeasurePreserving_snd.ae hGint.prod_right_ae] with p hGx hGy τ hτ
    set W1 := ∫ z, gradient W (η τ p.1 - η τ z) ∂densityMeasure ρ₀
    set W2 := ∫ z, gradient W (η τ p.2 - η τ z) ∂densityMeasure ρ₀
    set A1 := ∫ z, φ ‖η τ p.1 - η τ z‖ • (v τ p.1 - v τ z) ∂densityMeasure ρ₀
    set A2 := ∫ z, φ ‖η τ p.2 - η τ z‖ • (v τ p.2 - v τ z) ∂densityMeasure ρ₀
    have hg1 : ‖accMultiD W φ ρ₀ η v τ p.1‖ ≤ ‖W1‖ + ‖A1‖ :=
      (norm_sub_le _ _).trans (by rw [norm_neg])
    have hg2 : ‖accMultiD W φ ρ₀ η v τ p.2‖ ≤ ‖W2‖ + ‖A2‖ :=
      (norm_sub_le _ _).trans (by rw [norm_neg])
    have hw1 : ‖w τ p.1‖ ≤ 1 + M p.1 := by
      nlinarith [hw_M τ hτ p.1, hM τ hτ p.1, sq_nonneg (‖w τ p.1‖ - 1)]
    have hw2 : ‖w τ p.2‖ ≤ 1 + M p.2 := by
      nlinarith [hw_M τ hτ p.2, hM τ hτ p.2, sq_nonneg (‖w τ p.2‖ - 1)]
    have hWprod : (‖w τ p.1‖ + ‖w τ p.2‖) * (‖W1‖ + ‖W2‖) ≤
        Lam * ((4 + 2 * C_M) * (2 + M p.1 + M p.2)) := by
      have h1 : (‖w τ p.1‖ + ‖w τ p.2‖) * (‖W1‖ + ‖W2‖) ≤
          (‖w τ p.1‖ + ‖w τ p.2‖) * (Lam * (‖η τ p.1‖ + ‖η τ p.2‖ + 2 * C_M)) :=
        mul_le_mul_of_nonneg_left (by linarith [hnorm_W τ hτ p.1, hnorm_W τ hτ p.2]) (by positivity)
      have hquad : (‖w τ p.1‖ + ‖w τ p.2‖) * (‖η τ p.1‖ + ‖η τ p.2‖ + 2 * C_M) ≤
          (4 + 2 * C_M) * (2 + M p.1 + M p.2) := by
        have hwe : (‖w τ p.1‖ + ‖w τ p.2‖) * (‖η τ p.1‖ + ‖η τ p.2‖) ≤ 2 * (M p.1 + M p.2) := by
          nlinarith [hw_M τ hτ p.1, hw_M τ hτ p.2, hM τ hτ p.1, hM τ hτ p.2,
            sq_nonneg (‖w τ p.1‖ - ‖η τ p.1‖), sq_nonneg (‖w τ p.2‖ - ‖η τ p.2‖),
            sq_nonneg (‖w τ p.1‖ - ‖η τ p.2‖), sq_nonneg (‖w τ p.2‖ - ‖η τ p.1‖),
            sq_nonneg ‖v τ p.1‖, sq_nonneg ‖v τ p.2‖]
        nlinarith [norm_nonneg (w τ p.1), norm_nonneg (w τ p.2)]
      exact h1.trans (by
        rw [← mul_assoc (‖w τ p.1‖ + ‖w τ p.2‖), mul_comm (‖w τ p.1‖ + ‖w τ p.2‖) Lam, mul_assoc]
        exact mul_le_mul_of_nonneg_left hquad hLam0)
    have ha21 : ‖w τ p.2‖ * ‖A1‖ ≤ G1 p.1 * (1 + M p.2) := by
      rw [mul_comm (G1 p.1)]
      exact mul_le_mul hw2 (hA_bd τ hτ p.1 hGx).1 (norm_nonneg _) (by linarith [hMnn p.2])
    have ha12 : ‖w τ p.1‖ * ‖A2‖ ≤ (1 + M p.1) * G1 p.2 :=
      mul_le_mul hw1 (hA_bd τ hτ p.2 hGy).1 (norm_nonneg _) (by linarith [hMnn p.1])
    have hexp := mul_le_mul_of_nonneg_left (add_le_add hg1 hg2)
      (add_nonneg (norm_nonneg (w τ p.1)) (norm_nonneg (w τ p.2)))
    simp only [B]
    linarith [(hA_bd τ hτ p.1 hGx).2, (hA_bd τ hτ p.2 hGy).2]
  have hB_ae : ∀ᵐ p ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)), ∀ τ ∈ Set.Icc (0 : ℝ) T,
      |inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.1 - accMultiD W φ ρ₀ η v τ p.2)| ≤
        B p :=
    hB_ae_norm.mono fun p hp τ hτ ↦ (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (norm_sub_le _ _) (norm_sub_le _ _) (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hp τ hτ))
  refine ⟨B, hB_int, hB_ae, fun τ hτ ↦ ?_⟩
  obtain ⟨hint_W, hint_A⟩ := h.integrable_forces_prod hW hφ hτ.1
  have hm_g : AEStronglyMeasurable (accMultiD W φ ρ₀ η v τ) (densityMeasure ρ₀) :=
    hint_W.integral_prod_left.aestronglyMeasurable.neg.sub
      hint_A.integral_prod_left.aestronglyMeasurable
  have hm_dw : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      w τ p.1 - w τ p.2) :=
    ((hw_cont τ hτ).comp continuous_fst).sub ((hw_cont τ hτ).comp continuous_snd)
  have hint_wg1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.1))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine hB_int.mono' (hm_dw.aestronglyMeasurable.inner hm_g.comp_fst) ?_
    filter_upwards [hB_ae_norm] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_sub_le _ _)
      (le_add_of_nonneg_right (norm_nonneg (accMultiD W φ ρ₀ η v τ p.2))) (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hp τ hτ))
  have hint_wg2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.2))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine hint_wg1.swap.neg.congr (.of_forall fun p ↦ ?_)
    simp only [Pi.neg_apply, Function.comp_apply, Prod.swap]
    rw [show w τ p.2 - w τ p.1 = -(w τ p.1 - w τ p.2) by abel, inner_neg_left, neg_neg]
  have hwg2_eq : ∫ p, inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.2)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) =
      -(∫ p, inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.1)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) := by
    rw [← integral_prod_swap]
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inner ℝ (w τ p.swap.1 - w τ p.swap.2) (accMultiD W φ ρ₀ η v τ p.swap.2)) =
        fun p ↦ -(inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.1)) from
        funext fun ⟨x, y⟩ ↦ by
          simp only [Prod.swap, show w τ y - w τ x = -(w τ x - w τ y) by abel, inner_neg_left],
      integral_neg]
  have hint_w : Integrable (w τ) (densityMeasure ρ₀) := by
    refine h1M.mono' (hw_cont τ hτ).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    nlinarith [hw_M τ hτ x, hM τ hτ x, sq_nonneg (‖w τ x‖ - 1)]
  have hint_g : Integrable (accMultiD W φ ρ₀ η v τ) (densityMeasure ρ₀) :=
    hint_W.integral_prod_left.fun_neg.sub hint_A.integral_prod_left
  have hg_zero : ∫ x, accMultiD W φ ρ₀ η v τ x ∂densityMeasure ρ₀ = 0 := by
    have hW0 : ∫ x, ∫ z, gradient W (η τ x - η τ z) ∂densityMeasure ρ₀ ∂densityMeasure ρ₀ = 0 := by
      rw [← integral_prod _ hint_W]
      exact integral_prod_eq_zero_of_antisymm fun x z ↦ by
        rw [show η τ z - η τ x = -(η τ x - η τ z) by abel, hW.gradient_neg]
    have hA0 : ∫ x, ∫ z, φ ‖η τ x - η τ z‖ • (v τ x - v τ z)
        ∂densityMeasure ρ₀ ∂densityMeasure ρ₀ = 0 := by
      rw [← integral_prod _ hint_A]
      exact integral_prod_eq_zero_of_antisymm fun x z ↦ by
        rw [norm_sub_rev, show v τ z - v τ x = -(v τ x - v τ z) by abel, smul_neg]
    simp only [accMultiD]
    rw [integral_sub hint_W.integral_prod_left.fun_neg hint_A.integral_prod_left,
      integral_neg, hW0, hA0, neg_zero, sub_zero]
  set w_c := ∫ y, w τ y ∂densityMeasure ρ₀
  have hslice : ∀ x, ∫ y, inner ℝ (w τ x - w τ y) (accMultiD W φ ρ₀ η v τ x)
      ∂densityMeasure ρ₀ =
      inner ℝ (w τ x) (accMultiD W φ ρ₀ η v τ x) -
        inner ℝ w_c (accMultiD W φ ρ₀ η v τ x) := fun x ↦ by
    have hsw : (fun y ↦ inner ℝ (w τ y) (accMultiD W φ ρ₀ η v τ x)) =
        fun y ↦ inner ℝ (accMultiD W φ ρ₀ η v τ x) (w τ y) := funext fun _ ↦ real_inner_comm _ _
    have hin : Integrable (fun y ↦ inner ℝ (w τ y) (accMultiD W φ ρ₀ η v τ x))
        (densityMeasure ρ₀) :=
      hsw ▸ (innerSL ℝ (accMultiD W φ ρ₀ η v τ x)).integrable_comp hint_w
    have hcomm : ∫ y, inner ℝ (w τ y) (accMultiD W φ ρ₀ η v τ x) ∂densityMeasure ρ₀ =
        inner ℝ w_c (accMultiD W φ ρ₀ η v τ x) := by
      have h1 := (innerSL ℝ (accMultiD W φ ρ₀ η v τ x)).integral_comp_comm hint_w
      simp only [innerSL_apply_apply] at h1
      rw [hsw, h1, real_inner_comm]
    rw [show (fun y ↦ inner ℝ (w τ x - w τ y) (accMultiD W φ ρ₀ η v τ x)) =
        fun y ↦ inner ℝ (w τ x) (accMultiD W φ ρ₀ η v τ x) -
          inner ℝ (w τ y) (accMultiD W φ ρ₀ η v τ x) from funext fun _ ↦ inner_sub_left _ _ _,
      integral_sub (integrable_const _) hin, integral_const, probReal_univ, one_smul, hcomm]
  have hint_wc_g : Integrable (fun x ↦ inner ℝ w_c (accMultiD W φ ρ₀ η v τ x))
      (densityMeasure ρ₀) := (innerSL ℝ w_c).integrable_comp hint_g
  have hint_wx_gx : Integrable (fun x ↦ inner ℝ (w τ x) (accMultiD W φ ρ₀ η v τ x))
      (densityMeasure ρ₀) := by
    have hp := hint_wg1.integral_prod_left
    rw [funext hslice] at hp
    exact (show (fun x ↦ inner ℝ (w τ x) (accMultiD W φ ρ₀ η v τ x) -
        inner ℝ w_c (accMultiD W φ ρ₀ η v τ x) + inner ℝ w_c (accMultiD W φ ρ₀ η v τ x)) =
        fun x ↦ inner ℝ (w τ x) (accMultiD W φ ρ₀ η v τ x) from
        funext fun _ ↦ sub_add_cancel _ _) ▸ hp.fun_add hint_wc_g
  have hwg1_eq : ∫ p, inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.1)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) =
      ∫ x, inner ℝ (w τ x) (accMultiD W φ ρ₀ η v τ x) ∂densityMeasure ρ₀ := by
    rw [integral_prod _ hint_wg1, funext hslice, integral_sub hint_wx_gx hint_wc_g]
    have h0 := (innerSL ℝ w_c).integral_comp_comm hint_g
    simp only [innerSL_apply_apply, hg_zero, inner_zero_right] at h0
    rw [h0, sub_zero]
  have hint_wW : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (w τ p.1) (gradient W (η τ p.1 - η τ p.2)))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine ((((hMint.comp_fst (densityMeasure ρ₀)).fun_add
      (hMint.comp_snd (densityMeasure ρ₀))).const_mul 2).const_mul Lam).mono'
      (((hw_cont τ hτ).comp continuous_fst).inner (hW.continuous_gradient.comp
        (((h.continuous_eta τ).comp continuous_fst).sub
          ((h.continuous_eta τ).comp continuous_snd)))).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have hcs := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hW.norm_gradient_le (η τ p.1 - η τ p.2)) (norm_nonneg (w τ p.1)))
    have hsq : ‖w τ p.1‖ * ‖η τ p.1 - η τ p.2‖ ≤ 2 * (M p.1 + M p.2) := by
      nlinarith [norm_sub_le (η τ p.1) (η τ p.2), hw_M τ hτ p.1, hM τ hτ p.1, hM τ hτ p.2,
        sq_nonneg (‖w τ p.1‖ - ‖η τ p.1‖), sq_nonneg (‖w τ p.1‖ - ‖η τ p.2‖),
        sq_nonneg ‖v τ p.1‖, sq_nonneg ‖v τ p.2‖, norm_nonneg (w τ p.1)]
    exact hcs.trans (by
      rw [← mul_assoc, mul_comm (‖w τ p.1‖) Lam, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq hLam0)
  have hint_wA : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (w τ p.1) (φ ‖η τ p.1 - η τ p.2‖ • (v τ p.1 - v τ p.2)))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine hGint.mono'
      (((hw_cont τ hτ).comp continuous_fst).aestronglyMeasurable.inner hint_A.aestronglyMeasurable)
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg (hφ'.1 _ (norm_nonneg _))]
      exact (hw_G τ hτ p.1 p.2).trans (hG τ hτ p.1 p.2))
  have hwxgx_split : ∫ x, inner ℝ (w τ x) (accMultiD W φ ρ₀ η v τ x) ∂densityMeasure ρ₀ =
      -(∫ p, inner ℝ (w τ p.1) (gradient W (η τ p.1 - η τ p.2))
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) -
        ∫ p, inner ℝ (w τ p.1) (φ ‖η τ p.1 - η τ p.2‖ • (v τ p.1 - v τ p.2))
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    rw [integral_prod _ hint_wW, integral_prod _ hint_wA,
      ← integral_neg, ← integral_sub hint_wW.integral_prod_left.fun_neg hint_wA.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [hint_W.prod_right_ae, hint_A.prod_right_ae] with x hWx hAx
    simp only [accMultiD, inner_sub_right, inner_neg_right]
    have hc1 := (innerSL ℝ (w τ x)).integral_comp_comm hWx
    have hc2 := (innerSL ℝ (w τ x)).integral_comp_comm hAx
    simp only [innerSL_apply_apply] at hc1 hc2
    rw [hc1, hc2]
  have hsym_W := integral_prod_sub_left_symm hint_wW fun x y ↦ by
    rw [show η τ y - η τ x = -(η τ x - η τ y) by abel, hW.gradient_neg]
  have hsym_A := integral_prod_sub_left_symm hint_wA fun x y ↦ by
    rw [norm_sub_rev, show v τ y - v τ x = -(v τ x - v τ y) by abel, smul_neg]
  have hsym_A' : 2 * ∫ p, inner ℝ (w τ p.1) (φ ‖η τ p.1 - η τ p.2‖ • (v τ p.1 - v τ p.2))
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) =
      ∫ p, φ ‖η τ p.1 - η τ p.2‖ * inner ℝ (w τ p.1 - w τ p.2) (v τ p.1 - v τ p.2)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    rw [hsym_A]
    exact integral_congr_ae (.of_forall fun p ↦ by simp only [inner_smul_right])
  have hsub : ∫ p, inner ℝ (w τ p.1 - w τ p.2)
        (accMultiD W φ ρ₀ η v τ p.1 - accMultiD W φ ρ₀ η v τ p.2)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) =
      (∫ p, inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.1)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) -
        ∫ p, inner ℝ (w τ p.1 - w τ p.2) (accMultiD W φ ρ₀ η v τ p.2)
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    rw [← integral_sub hint_wg1 hint_wg2]
    exact integral_congr_ae (.of_forall fun _ ↦ inner_sub_right _ _ _)
  rw [hsub, hwg2_eq, hwg1_eq, hwxgx_split]
  linarith [hsym_W, hsym_A']

/-- Free energy dissipation identity `(6.1)` (`LT_hydro_final_v2.tex:2487-2492`):
`d/dt F(t) = -∬ φ(‖η(t, x) - η(t, y)‖) ‖v(t, x) - v(t, y)‖² d(μ₀ × μ₀)` for all `t ≥ 0`. -/
theorem hasDerivWithinAt_freeEnergyMultiD {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (freeEnergyMultiD W (densityMeasure ρ₀) η v)
      (-(∫ p, φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖ ^ 2
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))))
      (Set.Ici 0) t := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hφ' := (isCommWeight_iff φ).mp hφ
  have hLam0 : 0 ≤ Lam := le_trans hW'.1.le hW'.2.1
  set T : ℝ := t + 1
  have hT : 0 ≤ T := by linarith
  have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, by linarith⟩
  have hmem_Ici := mem_Icc_nhdsWithin_Ici (by linarith : t < T)
  obtain ⟨M, hMint, hM⟩ := h.moment_bound T hT
  have hae_pos := ae_pos_of_densityMeasure h.rho0_nonneg h.rho0_cont
  have hBW_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Lam * (2 * (M p.1 + M p.2))) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
    (((hMint.comp_fst (densityMeasure ρ₀)).fun_add
      (hMint.comp_snd (densityMeasure ρ₀))).const_mul 2).const_mul Lam
  have hFW_deriv : HasDerivWithinAt
      (fun τ ↦ ∫ p, (W (η τ p.1 - η τ p.2) - W 0) ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)))
      (∫ p, inner ℝ (v t p.1 - v t p.2) (gradient W (η t p.1 - η t p.2))
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)))
      (Set.Ici 0) t := by
    refine (hasDerivWithinAt_integral_Icc_of_dominated
      (F := fun τ p ↦ W (η τ p.1 - η τ p.2) - W 0)
      (F' := fun τ p ↦ inner ℝ (v τ p.1 - v τ p.2) (gradient W (η τ p.1 - η τ p.2)))
      htT (fun τ hτ ↦ (h.integrable_quadratics hW hφ hτ.1).2.2.1.aestronglyMeasurable)
      (h.integrable_quadratics hW hφ ht).2.2.1 hBW_int (.of_forall fun p τ hτ ↦ ?_)
      (.of_forall fun p τ hτ ↦ ?_)).mono_of_mem_nhdsWithin hmem_Ici
    · rw [Real.norm_eq_abs]
      have hcs := (abs_real_inner_le_norm (v τ p.1 - v τ p.2)
        (gradient W (η τ p.1 - η τ p.2))).trans
        (mul_le_mul_of_nonneg_left (hW.norm_gradient_le _) (norm_nonneg _))
      have hsq : ‖v τ p.1 - v τ p.2‖ * ‖η τ p.1 - η τ p.2‖ ≤ 2 * (M p.1 + M p.2) := by
        nlinarith [norm_sub_le (η τ p.1) (η τ p.2), norm_sub_le (v τ p.1) (v τ p.2),
          hM τ hτ p.1, hM τ hτ p.2, sq_nonneg (‖η τ p.1‖ - ‖η τ p.2‖),
          sq_nonneg (‖v τ p.1‖ - ‖v τ p.2‖),
          sq_nonneg (‖v τ p.1 - v τ p.2‖ - ‖η τ p.1 - η τ p.2‖),
          norm_nonneg (η τ p.1 - η τ p.2), norm_nonneg (v τ p.1 - v τ p.2)]
      exact hcs.trans (by
        rw [← mul_assoc, mul_comm (‖v τ p.1 - v τ p.2‖) Lam, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq hLam0)
    · have hsub := (h.hasDerivAt_eta τ hτ.1 p.1).sub (h.hasDerivAt_eta τ hτ.1 p.2)
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp
        (hW.hasGradientAt (η τ p.1 - η τ p.2))).comp_hasDerivAt τ hsub
      change HasDerivAt (fun u ↦ W (η u p.1 - η u p.2))
        ((InnerProductSpace.toDual ℝ _ (gradient W (η τ p.1 - η τ p.2))) (v τ p.1 - v τ p.2)) τ
        at hfd
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hfd
      exact (hfd.sub_const (W 0)).hasDerivWithinAt
  obtain ⟨B, hB_int, hB_ae, hB_symm⟩ := h.force_pair_symm_and_bound hW hφ hT v
    (fun τ _ ↦ h.continuous_v τ) (fun τ _ x ↦ by linarith [sq_nonneg ‖η τ x‖])
    (fun τ _ x y ↦ mul_le_mul_of_nonneg_right
      (by linarith [norm_nonneg (η τ x)])
      (mul_nonneg (hφ'.1 _ (norm_nonneg _)) (norm_nonneg _)))
  have hFK_deriv : HasDerivWithinAt
      (fun τ ↦ ∫ p, ‖v τ p.1 - v τ p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)))
      (∫ p, 2 * inner ℝ (v t p.1 - v t p.2)
        (accMultiD W φ ρ₀ η v t p.1 - accMultiD W φ ρ₀ η v t p.2)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)))
      (Set.Ici 0) t := by
    have h1 : ∀ τ ∈ Set.Icc (0 : ℝ) T,
        AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖v τ p.1 - v τ p.2‖ ^ 2) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
      fun τ hτ ↦ (h.integrable_quadratics hW hφ hτ.1).2.1.aestronglyMeasurable
    have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v t p.1 - v t p.2‖ ^ 2) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
      (h.integrable_quadratics hW hφ ht).2.1
    refine (hasDerivWithinAt_integral_Icc_of_dominated
      (F := fun τ p ↦ ‖v τ p.1 - v τ p.2‖ ^ 2)
      (F' := fun τ p ↦ 2 * inner ℝ (v τ p.1 - v τ p.2)
        (accMultiD W φ ρ₀ η v τ p.1 - accMultiD W φ ρ₀ η v τ p.2))
      (B := fun p ↦ 2 * B p)
      htT h1 h2 (hB_int.const_mul 2) ?_ ?_).mono_of_mem_nhdsWithin hmem_Ici
    · filter_upwards [hB_ae] with p hp τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hp τ hτ) (by norm_num)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_pos,
        Measure.quasiMeasurePreserving_snd.ae hae_pos] with p hx1 hx2 τ hτ
      have hdv := (h.hasDerivAt_v τ hτ.1 p.1 hx1).sub (h.hasDerivAt_v τ hτ.1 p.2 hx2)
      have hin := HasDerivAt.inner ℝ hdv hdv
      have hin' : HasDerivAt (fun u ↦ ‖v u p.1 - v u p.2‖ ^ 2)
          (2 * inner ℝ (v τ p.1 - v τ p.2)
            (accMultiD W φ ρ₀ η v τ p.1 - accMultiD W φ ρ₀ η v τ p.2)) τ := by
        convert hin using 1
        · ext u; exact (real_inner_self_eq_norm_sq _).symm
        · dsimp only [accMultiD]
          rw [Pi.sub_apply, real_inner_comm _ (v τ p.1 - v τ p.2), two_mul]
      exact hin'.hasDerivWithinAt
  have hsym := hB_symm t htT
  have hK_val : (1 / 2 : ℝ) * ∫ p, 2 * inner ℝ (v t p.1 - v t p.2)
        (accMultiD W φ ρ₀ η v t p.1 - accMultiD W φ ρ₀ η v t p.2)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) =
      -(∫ p, inner ℝ (v t p.1 - v t p.2) (gradient W (η t p.1 - η t p.2))
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) -
        ∫ p, φ ‖η t p.1 - η t p.2‖ * ‖v t p.1 - v t p.2‖ ^ 2
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    rw [integral_const_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by ring, one_mul, hsym]
    simp only [real_inner_self_eq_norm_sq]
  rw [freeEnergyMultiD_def]
  have hsum := hFW_deriv.add (hFK_deriv.const_mul (1 / 2 : ℝ))
  rw [hK_val] at hsum
  exact hsum.congr_deriv (by ring)

/-- Cross-term dissipation inequality `(6.2)` (`LT_hydro_final_v2.tex:2520`):
for every `t ≥ 0`, `crossTermMultiD` has a right-derivative `D_cross(t)` satisfying
`D_cross(t) ≤ ∬ ‖Δv‖² - λ ∬ ‖Δη‖² - ∬ φ(‖Δη‖) ⟨Δη, Δv⟩`. -/
theorem hasDerivWithinAt_crossTermMultiD {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ D : ℝ,
      HasDerivWithinAt (crossTermMultiD (densityMeasure ρ₀) η v) D (Set.Ici 0) t ∧
      D ≤ (∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) -
        lam * (∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) -
        ∫ p, φ ‖η t p.1 - η t p.2‖ * inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2)
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hφ' := (isCommWeight_iff φ).mp hφ
  set T : ℝ := t + 1
  have hT : 0 ≤ T := by linarith
  have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, by linarith⟩
  have hmem_Ici := mem_Icc_nhdsWithin_Ici (by linarith : t < T)
  obtain ⟨M, hMint, hM⟩ := h.moment_bound T hT
  have hae_pos := ae_pos_of_densityMeasure h.rho0_nonneg h.rho0_cont
  obtain ⟨B, hB_int, hB_ae, hB_symm⟩ := h.force_pair_symm_and_bound hW hφ hT η
    (fun τ _ ↦ h.continuous_eta τ) (fun τ _ x ↦ by linarith [sq_nonneg ‖v τ x‖])
    (fun τ _ x y ↦ mul_le_mul_of_nonneg_right
      (by linarith [norm_nonneg (v τ x)])
      (mul_nonneg (hφ'.1 _ (norm_nonneg _)) (norm_nonneg _)))
  set Btot : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ 2 * (M p.1 + M p.2) + B p
  have hBtot_int : Integrable Btot ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
    (((hMint.comp_fst (densityMeasure ρ₀)).fun_add
      (hMint.comp_snd (densityMeasure ρ₀))).const_mul 2).fun_add hB_int
  have hderiv : HasDerivWithinAt (crossTermMultiD (densityMeasure ρ₀) η v)
      (∫ p, (‖v t p.1 - v t p.2‖ ^ 2 + inner ℝ (η t p.1 - η t p.2)
        (accMultiD W φ ρ₀ η v t p.1 - accMultiD W φ ρ₀ η v t p.2))
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) (Set.Ici 0) t := by
    rw [crossTermMultiD_def]
    have h1 : ∀ τ ∈ Set.Icc (0 : ℝ) T,
        AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          inner ℝ (η τ p.1 - η τ p.2) (v τ p.1 - v τ p.2))
          ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
      fun τ hτ ↦ (h.integrable_quadratics hW hφ hτ.1).2.2.2.1.aestronglyMeasurable
    have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2))
        ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
      (h.integrable_quadratics hW hφ ht).2.2.2.1
    refine (hasDerivWithinAt_integral_Icc_of_dominated
      (μ := (densityMeasure ρ₀).prod (densityMeasure ρ₀))
      (F := fun τ p ↦ inner ℝ (η τ p.1 - η τ p.2) (v τ p.1 - v τ p.2))
      (F' := fun τ p ↦ ‖v τ p.1 - v τ p.2‖ ^ 2 +
        inner ℝ (η τ p.1 - η τ p.2) (accMultiD W φ ρ₀ η v τ p.1 - accMultiD W φ ρ₀ η v τ p.2))
      (B := Btot)
      htT h1 h2 hBtot_int ?_ ?_).mono_of_mem_nhdsWithin hmem_Ici
    · filter_upwards [hB_ae] with p hp τ hτ
      rw [Real.norm_eq_abs]
      have hv2 : |‖v τ p.1 - v τ p.2‖ ^ 2| ≤ 2 * (M p.1 + M p.2) := by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact norm_sub_sq_le_two_add _ _
          (by linarith [hM τ hτ p.1, sq_nonneg ‖η τ p.1‖])
          (by linarith [hM τ hτ p.2, sq_nonneg ‖η τ p.2‖])
      exact (abs_add_le _ _).trans (add_le_add hv2 (hp τ hτ))
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_pos,
        Measure.quasiMeasurePreserving_snd.ae hae_pos] with p hx1 hx2 τ hτ
      have hdη := (h.hasDerivAt_eta τ hτ.1 p.1).fun_sub (h.hasDerivAt_eta τ hτ.1 p.2)
      have hdv := (h.hasDerivAt_v τ hτ.1 p.1 hx1).fun_sub (h.hasDerivAt_v τ hτ.1 p.2 hx2)
      have hin := HasDerivAt.inner ℝ hdη hdv
      rw [real_inner_self_eq_norm_sq, add_comm] at hin
      exact hin.hasDerivWithinAt
  obtain ⟨h1, h2, _, _, _, _⟩ := h.integrable_quadratics hW hφ ht
  have hint_gpair : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (η t p.1 - η t p.2) (accMultiD W φ ρ₀ η v t p.1 - accMultiD W φ ρ₀ η v t p.2))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine hB_int.mono' ((((h.continuous_eta t).comp continuous_fst).sub
      ((h.continuous_eta t).comp continuous_snd)).aestronglyMeasurable.inner ?_)
      (hB_ae.mono fun p hp ↦ by rw [Real.norm_eq_abs]; exact hp t htT)
    obtain ⟨hint_W, hint_A⟩ := h.integrable_forces_prod hW hφ ht
    have hmg := hint_W.integral_prod_left.aestronglyMeasurable.neg.sub
      hint_A.integral_prod_left.aestronglyMeasurable
    exact hmg.comp_fst.sub hmg.comp_snd
  have hint_Wpair : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (η t p.1 - η t p.2) (gradient W (η t p.1 - η t p.2)))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    refine (h1.const_mul Lam).mono'
      ((((h.continuous_eta t).comp continuous_fst).sub
        ((h.continuous_eta t).comp continuous_snd)).inner
        (hW.continuous_gradient.comp (((h.continuous_eta t).comp continuous_fst).sub
          ((h.continuous_eta t).comp continuous_snd)))).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hW.norm_gradient_le _) (norm_nonneg _)).trans_eq (by ring))
  have hW_coerc : lam * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ≤
      ∫ p, inner ℝ (η t p.1 - η t p.2) (gradient W (η t p.1 - η t p.2))
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
    rw [← integral_const_mul]
    refine integral_mono (h1.const_mul lam) hint_Wpair fun p ↦ ?_
    simpa [hW.gradient_zero, real_inner_comm] using (hW'.2.2.2.2 (η t p.1 - η t p.2) 0).1
  refine ⟨_, hderiv, ?_⟩
  rw [integral_add h2 hint_gpair, hB_symm t htT]
  linarith

/-! ### Section 2: Bounded communication weights (`Proposition 6.1(i)`, `LT_hydro_final_v2.tex`) -/

/-- **Proposition 6.1(i)** (`LT_hydro_final_v2.tex:2467-2476`): if `φ` is bounded both below by
`ψ_m > 0` and above by `ψ_M` on `[0, ∞)`, then the multi-dimensional `L²` position--velocity
deviation `l2DeviationMultiD` decays exponentially as `t → ∞`. -/
theorem prop_6_1_i {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {ψ_m ψ_M : ℝ} (hψm : 0 < ψ_m)
    (hlow : ∀ r ≥ 0, ψ_m ≤ φ r) (hup : ∀ r ≥ 0, φ r ≤ ψ_M) :
    ∃ C > 0, ∃ γ > 0, ∀ t ≥ 0,
      l2DeviationMultiD (densityMeasure ρ₀) η v t ≤ C * Real.exp (-γ * t) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hφ' := (isCommWeight_iff φ).mp hφ
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hW'.1 hW'.2.1
  have hψM_nn : 0 ≤ ψ_M := le_trans hψm.le (le_trans (hlow 0 le_rfl) (hup 0 le_rfl))
  set K : ℝ := 1 + ψ_M ^ 2 / (2 * lam)
  have hK : 0 < K := by positivity [hW'.1]
  set ζ : ℝ := (1 / 2 : ℝ) * min (min (lam / 2) (1 / 2)) (ψ_m / K)
  have hζ_pos : 0 < ζ := by positivity [hW'.1]
  have hζ_lt_lam2 : ζ < lam / 2 :=
    (mul_lt_of_lt_one_left (lt_min (lt_min (by positivity [hW'.1]) (by norm_num)) (by positivity))
      (by norm_num : (1 / 2 : ℝ) < 1)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hζ_lt_half : ζ < 1 / 2 :=
    (mul_lt_of_lt_one_left (lt_min (lt_min (by positivity [hW'.1]) (by norm_num)) (by positivity))
      (by norm_num : (1 / 2 : ℝ) < 1)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hζ_lt_psi : ζ < ψ_m / K :=
    (mul_lt_of_lt_one_left (lt_min (lt_min (by positivity [hW'.1]) (by norm_num)) (by positivity))
      (by norm_num : (1 / 2 : ℝ) < 1)).trans_le (min_le_right _ _)
  set c1 : ℝ := 2 * ψ_m - ζ * (2 + ψ_M ^ 2 / lam)
  set c2 : ℝ := lam * ζ / Lam
  have hc1_pos : 0 < c1 := by
    have hK_bd : ζ * K < ψ_m := (lt_div_iff₀ hK).mp hζ_lt_psi
    have hc1_eq : c1 = 2 * (ψ_m - ζ * K) := by simp only [c1, K]; field_simp [hW'.1.ne']
    linarith
  have hc2_pos : 0 < c2 := div_pos (mul_pos hW'.1 hζ_pos) hLam_pos
  set E_ζ : ℝ → ℝ := fun t ↦
    freeEnergyMultiD W (densityMeasure ρ₀) η v t + ζ * crossTermMultiD (densityMeasure ρ₀) η v t
  set γ : ℝ := min c1 c2 / 2
  have hγ_pos : 0 < γ := half_pos (lt_min hc1_pos hc2_pos)
  have hE_cont : ContinuousOn E_ζ (Set.Ici 0) :=
    (h.continuousOn_observables hW hφ).1.add
      (continuousOn_const.mul (h.continuousOn_observables hW hφ).2.1)
  have hbounds : ∀ t ≥ 0,
      min (lam / 2 - ζ / 2) (1 / 2 - ζ / 2) * l2DeviationMultiD (densityMeasure ρ₀) η v t ≤ E_ζ t ∧
      E_ζ t ≤ 2 * freeEnergyMultiD W (densityMeasure ρ₀) η v t := fun t ht ↦ by
    obtain ⟨h1, h2, h3, h4, _⟩ := h.integrable_quadratics hW hφ ht
    have hW_low : (lam / 2) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ≤
        ∫ p, (W (η t p.1 - η t p.2) - W 0) ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
      rw [← integral_const_mul]
      exact integral_mono (h1.const_mul (lam / 2)) h3 fun p ↦ (hW.quadratic_bounds _).1
    have hcr_abs : |crossTermMultiD (densityMeasure ρ₀) η v t| ≤
        (1 / 2 : ℝ) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) +
          (1 / 2 : ℝ) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
      have hpw : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          |inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2)| ≤
            (1 / 2 : ℝ) * ‖η t p.1 - η t p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖v t p.1 - v t p.2‖ ^ 2 := fun p ↦
        (abs_real_inner_le_norm _ _).trans (by
          nlinarith [sq_nonneg (‖η t p.1 - η t p.2‖ - ‖v t p.1 - v t p.2‖)])
      calc |crossTermMultiD (densityMeasure ρ₀) η v t|
          ≤ ∫ p, |inner ℝ (η t p.1 - η t p.2) (v t p.1 - v t p.2)|
              ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
            rw [crossTermMultiD_apply]; exact abs_integral_le_integral_abs
        _ ≤ ∫ p, ((1 / 2 : ℝ) * ‖η t p.1 - η t p.2‖ ^ 2 +
              (1 / 2 : ℝ) * ‖v t p.1 - v t p.2‖ ^ 2)
              ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
            integral_mono h4.abs ((h1.const_mul _).fun_add (h2.const_mul _)) hpw
        _ = (1 / 2 : ℝ) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2
                ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) +
              (1 / 2 : ℝ) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2
                ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
            rw [integral_add (h1.const_mul _) (h2.const_mul _),
              integral_const_mul, integral_const_mul]
    have hm_low : min (lam / 2 - ζ / 2) (1 / 2 - ζ / 2) *
        (∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) +
          ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) ≤
        (lam / 2 - ζ / 2) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) +
          (1 / 2 - ζ / 2) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
      have hi1 : 0 ≤ ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hi2 : 0 ≤ ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hi1)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hi2)
    have hab := abs_le.mp hcr_abs
    have hhi1 : 0 ≤ ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hhi2 : 0 ≤ ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    refine ⟨?_, ?_⟩
    · rw [h.l2DeviationMultiD_eq_prod hW hφ ht]
      have hζc : -ζ * ((1 / 2 : ℝ) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) +
          (1 / 2 : ℝ) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) ≤
          ζ * crossTermMultiD (densityMeasure ρ₀) η v t := by nlinarith
      simp only [E_ζ, freeEnergyMultiD_apply]; linarith
    · have hcr_le : ζ * crossTermMultiD (densityMeasure ρ₀) η v t ≤
          ζ * ((1 / 2 : ℝ) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2
              ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) +
            (1 / 2 : ℝ) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2
              ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) :=
        mul_le_mul_of_nonneg_left hab.2 hζ_pos.le
      simp only [E_ζ, freeEnergyMultiD_apply]; nlinarith
  have hode : ∀ s : ℝ, s ∈ Set.Ici (0 : ℝ) → ∃ E' : ℝ,
      HasDerivWithinAt E_ζ E' (Set.Ici s) s ∧ E' ≤ -γ * E_ζ s := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := h.integrable_quadratics hW hφ hs0
    obtain ⟨D, hD_deriv, hD_le⟩ := hasDerivWithinAt_crossTermMultiD h hW hφ hs0
    have hF_deriv := hasDerivWithinAt_freeEnergyMultiD h hW hφ hs0
    have hE_deriv : HasDerivWithinAt E_ζ
        (-(∫ p, φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ ^ 2
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) + ζ * D) (Set.Ici s) s :=
      (hF_deriv.add (hD_deriv.const_mul ζ)).mono (Set.Ici_subset_Ici.mpr hs0)
    have hdiss : ψ_m * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ≤
        ∫ p, φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ ^ 2
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
      rw [← integral_const_mul]
      exact integral_mono (h2.const_mul ψ_m) h5 fun p ↦
        mul_le_mul_of_nonneg_right (hlow _ (norm_nonneg _)) (sq_nonneg _)
    have hyoung : -(∫ p, φ ‖η s p.1 - η s p.2‖ * inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2)
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) ≤
        (lam / 2) * ∫ p, ‖η s p.1 - η s p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) +
          (ψ_M ^ 2 / (2 * lam)) * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
      have hpw : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          -(φ ‖η s p.1 - η s p.2‖ * inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2)) ≤
            (lam / 2) * ‖η s p.1 - η s p.2‖ ^ 2 +
              (ψ_M ^ 2 / (2 * lam)) * ‖v s p.1 - v s p.2‖ ^ 2 := fun p ↦ by
        have hφ0 := hφ'.1 _ (norm_nonneg (η s p.1 - η s p.2))
        have hφM := hup _ (norm_nonneg (η s p.1 - η s p.2))
        have hcs := abs_real_inner_le_norm (η s p.1 - η s p.2) (v s p.1 - v s p.2)
        have hsq : 0 ≤ (lam * ‖η s p.1 - η s p.2‖ - ψ_M * ‖v s p.1 - v s p.2‖) ^ 2 := sq_nonneg _
        have h2ψ : ψ_M * ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ ≤
            (lam / 2) * ‖η s p.1 - η s p.2‖ ^ 2 +
              (ψ_M ^ 2 / (2 * lam)) * ‖v s p.1 - v s p.2‖ ^ 2 := by
          have hmul : 2 * lam * (ψ_M * ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) ≤
              2 * lam * ((lam / 2) * ‖η s p.1 - η s p.2‖ ^ 2 +
                (ψ_M ^ 2 / (2 * lam)) * ‖v s p.1 - v s p.2‖ ^ 2) := by
            have hr : 2 * lam * ((lam / 2) * ‖η s p.1 - η s p.2‖ ^ 2 +
                (ψ_M ^ 2 / (2 * lam)) * ‖v s p.1 - v s p.2‖ ^ 2) =
                lam ^ 2 * ‖η s p.1 - η s p.2‖ ^ 2 + ψ_M ^ 2 * ‖v s p.1 - v s p.2‖ ^ 2 := by
              field_simp [hW'.1.ne']
            linarith
          exact le_of_mul_le_mul_left hmul (by positivity [hW'.1])
        have habs : |φ ‖η s p.1 - η s p.2‖ * inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2)| ≤
            ψ_M * ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ := by
          rw [abs_mul, abs_of_nonneg hφ0]
          calc φ ‖η s p.1 - η s p.2‖ * |inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2)|
              ≤ ψ_M * (‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) :=
                mul_le_mul hφM hcs (abs_nonneg _) hψM_nn
            _ = ψ_M * ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ := by ring
        linarith [(abs_le.mp habs).1]
      rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (h1.const_mul _) (h2.const_mul _)]
      exact integral_mono h6.neg ((h1.const_mul _).fun_add (h2.const_mul _)) hpw
    have hW_up : ∫ p, (W (η s p.1 - η s p.2) - W 0)
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ≤
        (Lam / 2) * ∫ p, ‖η s p.1 - η s p.2‖ ^ 2
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
      rw [← integral_const_mul]
      exact integral_mono h3 (h1.const_mul (Lam / 2)) fun p ↦ (hW.quadratic_bounds _).2
    have hW_int_nn : 0 ≤ ∫ p, (W (η s p.1 - η s p.2) - W 0)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
      integral_nonneg fun p ↦ le_trans (by positivity [hW'.1]) (hW.quadratic_bounds _).1
    have hE_le : -(∫ p, φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ ^ 2
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) + ζ * D ≤
        -c1 * ((1 / 2 : ℝ) * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) -
          c2 * ∫ p, (W (η s p.1 - η s p.2) - W 0)
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
      have hc1_eq : ζ * (1 + ψ_M ^ 2 / (2 * lam)) - ψ_m = -(c1 / 2) := by
        simp only [c1]; field_simp [hW'.1.ne']; ring
      have hc2_eq : lam * ζ / 2 = c2 * (Lam / 2) := by simp only [c2]; field_simp [hLam_pos.ne']
      have hD_bd : ζ * D ≤ ζ * ((1 + ψ_M ^ 2 / (2 * lam)) *
          ∫ p, ‖v s p.1 - v s p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) -
          (lam / 2) * ∫ p, ‖η s p.1 - η s p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) :=
        mul_le_mul_of_nonneg_left (by linarith) hζ_pos.le
      have hstep1 : -(∫ p, φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) + ζ * D ≤
          -(c1 / 2) * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
              ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) -
            (lam * ζ / 2) * ∫ p, ‖η s p.1 - η s p.2‖ ^ 2
              ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
        have hmul1 : -(c1 / 2) * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
              ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) =
            (ζ * (1 + ψ_M ^ 2 / (2 * lam)) - ψ_m) *
              ∫ p, ‖v s p.1 - v s p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
          rw [hc1_eq]
        have hmul2 : -ψ_m * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
              ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) +
            ζ * ((1 + ψ_M ^ 2 / (2 * lam)) * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
                ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) -
              (lam / 2) * ∫ p, ‖η s p.1 - η s p.2‖ ^ 2
                ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) =
            (ζ * (1 + ψ_M ^ 2 / (2 * lam)) - ψ_m) *
              ∫ p, ‖v s p.1 - v s p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) -
              (lam * ζ / 2) * ∫ p, ‖η s p.1 - η s p.2‖ ^ 2
                ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by ring
        linarith
      have hstep2 : c2 * ∫ p, (W (η s p.1 - η s p.2) - W 0)
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ≤
          (lam * ζ / 2) * ∫ p, ‖η s p.1 - η s p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
        calc c2 * ∫ p, (W (η s p.1 - η s p.2) - W 0)
              ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))
            ≤ c2 * ((Lam / 2) * ∫ p, ‖η s p.1 - η s p.2‖ ^ 2
                ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) :=
              mul_le_mul_of_nonneg_left hW_up hc2_pos.le
          _ = (lam * ζ / 2) * ∫ p, ‖η s p.1 - η s p.2‖ ^ 2
                ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by rw [← mul_assoc, hc2_eq]
      linarith
    have hF_bd : min c1 c2 * freeEnergyMultiD W (densityMeasure ρ₀) η v s ≤
        c1 * ((1 / 2 : ℝ) * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) +
          c2 * ∫ p, (W (η s p.1 - η s p.2) - W 0)
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
      rw [freeEnergyMultiD_apply, mul_add]
      have hv_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
          ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
        mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [add_comm (c1 * _)]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) hW_int_nn)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hv_nonneg)
    have hE_up := (hbounds s hs0).2
    refine ⟨_, hE_deriv, ?_⟩
    have hm_le : min c1 c2 * (E_ζ s / 2) ≤
        min c1 c2 * freeEnergyMultiD W (densityMeasure ρ₀) η v s :=
      mul_le_mul_of_nonneg_left (by linarith) (le_min hc1_pos.le hc2_pos.le)
    have hγ_eq : γ * E_ζ s = min c1 c2 * (E_ζ s / 2) := by simp only [γ]; ring
    linarith
  let E' : ℝ → ℝ := fun x ↦ if hx : 0 ≤ x then (hode x hx).choose else 0
  have hE'_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt E_ζ (E' s) (Set.Ici s) s :=
    fun s hs ↦ by
      have hs0 : 0 ≤ s := hs
      obtain ⟨hD, hle⟩ := (hode s hs).choose_spec
      convert hD using 1
      change (if hx : 0 ≤ s then (hode s hx).choose else 0) = (hode s hs).choose
      exact dite_eq_left hs0
  have hE'_le : ∀ s ∈ Set.Ici (0 : ℝ), E' s ≤ -γ * E_ζ s := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs
    obtain ⟨_, hle⟩ := (hode s hs).choose_spec
    convert hle using 1
    change (if hx : 0 ≤ s then (hode s hx).choose else 0) = (hode s hs).choose
    exact dite_eq_left hs0
  have hgron : ∀ t ≥ 0, E_ζ t ≤ E_ζ 0 * Real.exp (-γ * t) := fun t ht ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hE_cont hE'_deriv hE'_le ht
  set c_low : ℝ := min (lam / 2 - ζ / 2) (1 / 2 - ζ / 2)
  have hc_low : 0 < c_low := lt_min (by linarith) (by linarith)
  set C : ℝ := (max (E_ζ 0) 0 + 1) / c_low
  refine ⟨C, by positivity, γ, hγ_pos, fun t ht ↦ ?_⟩
  have h1 : c_low * l2DeviationMultiD (densityMeasure ρ₀) η v t ≤ E_ζ 0 * Real.exp (-γ * t) :=
    (hbounds t ht).1.trans (hgron t ht)
  have h2 : E_ζ 0 * Real.exp (-γ * t) ≤ (max (E_ζ 0) 0 + 1) * Real.exp (-γ * t) :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left (E_ζ 0) 0]) (Real.exp_pos _).le
  have hdiv : l2DeviationMultiD (densityMeasure ρ₀) η v t ≤
      ((max (E_ζ 0) 0 + 1) * Real.exp (-γ * t)) / c_low :=
    (le_div_iff₀ hc_low).mpr (by rw [mul_comm]; linarith)
  simpa only [C, div_mul_eq_mul_div] using hdiv

end Papers.arxiv_2510_14123
end
