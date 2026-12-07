module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Giovanni S. Alberti,
   Matteo Santacesaria, "MAD: Manifold Attracted Diffusion", arXiv:2509.24710 (v3),
   https://arxiv.org/abs/2509.24710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24710.VoronoiRegion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Extended Score of Mixtures of Dirac Delta Distributions

This module formalizes Lemma 3.3 (`lem:Dirac_mix`) from Elbrächter–Alberti–Santacesaria
(`arXiv:2509.24710` v2), computing the extended score `H_0(p)(x)` of a finite convex mixture
`p = ∑_{i=1}^n c_i δ_{μ_i}` of Dirac delta distributions in terms of the closed Voronoi regions
`W_i` and piecewise Voronoi weights `z_i(x)` (provided together with `diracMixture` by
`Papers.«arxiv-2509.24710».VoronoiRegion`).

## Main declarations

- `mixtureGaussianTerm`, `mixtureNormalizedWeight`: unnormalized and normalized Gaussian mixture
  weights `h_i(x)` and `w_i(x)`.
- `score_measureGaussianConv_diracMixture`,
  `differentiableAt_score_measureGaussianConv_diracMixture`,
  `deriv_gamma_smul_score_measureGaussianConv_diracMixture`,
  `tendsto_deriv_gamma_smul_score_diracMixture_zero`: score of `p * g_γ` and `γ → 0⁺` derivative
  vanishing.
- `hasExtendedScore_diracMixture_of_pos`, `extendedScore_diracMixture_of_pos`: injectivity-free
  unified formula for `H_0(p)(x)` for arbitrary centers `μ : Fin n → ℝ^d`.
- `tendsto_mixtureNormalizedWeight_voronoiWeight`, `hasExtendedScore_diracMixture`,
  `extendedScore_diracMixture`: convergence of `w_i(x)` to `z_i(x)` and `H_0(p)(x)` for distinct
  centers, plus `exists_not_extendedScore_eq_voronoiWeight_of_not_injective` and
  `exists_diracMixture_two_center_witness`.

## Source correspondence

- `sec:concept`, `lem:Dirac_mix` (`arxiv-v2.tex`): `hasExtendedScore_diracMixture_of_pos`,
  `extendedScore_diracMixture_of_pos`, `hasExtendedScore_diracMixture`, `extendedScore_diracMixture`
  (building on `diracMixture`, `voronoiRegion`, and `voronoiWeight` from `VoronoiRegion`).
- `sec:proofs`, proof of `lem:Dirac_mix`: `mixtureGaussianTerm`, `mixtureNormalizedWeight`,
  `score_measureGaussianConv_diracMixture`,
  `deriv_gamma_smul_score_measureGaussianConv_diracMixture`,
  `tendsto_deriv_gamma_smul_score_diracMixture_zero`,
  `tendsto_mixtureNormalizedWeight_voronoiWeight`.

## Formalization notes

- Lemma 3.3 (`lem:Dirac_mix`, `arXiv:2509.24710` v2) assumes `c_i ∈ ℝ_+` (`0 < c i`, used when
  dividing by `c_k^2` and `c_i`) and implicitly assumes distinct centers `μ_1, …, μ_n`
  (`Function.Injective μ`, needed for `z_i(x) = 1` on `interior W_i`, see
  `exists_not_extendedScore_eq_voronoiWeight_of_not_injective`). Both hypotheses are stated
  explicitly in the piecewise theorems, while the unified formula holds without injectivity
  (`hasExtendedScore_diracMixture_of_pos`, `extendedScore_diracMixture_of_pos`).
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology InnerProductSpace
open scoped Gradient

@[expose] public section

noncomputable section

/-! ### Gaussian mixture weights and score of `p * g_γ` -/

/-- Unnormalized Gaussian mixture weight `h_i(x) = c_i exp(-‖x - μ_i‖² / (2γ))`. -/
def mixtureGaussianTerm {d n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c i * Real.exp (-‖x - μ i‖ ^ 2 / (2 * γ))

theorem mixtureGaussianTerm_def {d n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    mixtureGaussianTerm c μ γ i x = c i * Real.exp (-‖x - μ i‖ ^ 2 / (2 * γ)) :=
  rfl

/-- Normalized Gaussian responsibility weight `w_i(x) = h_i(x) / ∑_{j=1}^n h_j(x)`. -/
def mixtureNormalizedWeight {d n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mixtureGaussianTerm c μ γ i x / ∑ j : Fin n, mixtureGaussianTerm c μ γ j x

theorem mixtureNormalizedWeight_def {d n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    mixtureNormalizedWeight c μ γ i x =
      mixtureGaussianTerm c μ γ i x / ∑ j : Fin n, mixtureGaussianTerm c μ γ j x :=
  rfl

private lemma nonempty_fin_of_sum_eq_one {n : ℕ} {c : Fin n → ℝ}
    (hsum : ∑ i : Fin n, c i = 1) : Nonempty (Fin n) := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  simp at hsum

private lemma mixtureGaussianTerm_pos {d n : ℕ} {c : Fin n → ℝ} {i : Fin n} (hci : 0 < c i)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < mixtureGaussianTerm c μ γ i x :=
  mul_pos hci (Real.exp_pos _)

private lemma mixtureGaussianTerm_nonneg {d n : ℕ} {c : Fin n → ℝ} {i : Fin n} (hci : 0 ≤ c i)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mixtureGaussianTerm c μ γ i x :=
  mul_nonneg hci (Real.exp_nonneg _)

private lemma sum_mixtureGaussianTerm_pos {d n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hsum : ∑ i : Fin n, c i = 1) (μ : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ j : Fin n, mixtureGaussianTerm c μ γ j x := by
  obtain ⟨i₀⟩ := nonempty_fin_of_sum_eq_one hsum
  exact lt_of_lt_of_le (mixtureGaussianTerm_pos (hc i₀) μ γ x)
    (Finset.single_le_sum (fun j _ ↦ mixtureGaussianTerm_nonneg (hc j).le μ γ x)
      (Finset.mem_univ i₀))

private lemma hasGradientAt_measureGaussianConv_diracMixture {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (μ : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (measureGaussianConv (diracMixture c μ) γ)
      (-∑ i : Fin n,
        ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * (mixtureGaussianTerm c μ γ i x / γ)) •
          (x - μ i)) x := by
  have hfun : measureGaussianConv (diracMixture c μ) γ =
      ∑ i : Fin n, fun y ↦ c i * gaussianDensity d γ (y - μ i) := by
    ext y; simp [measureGaussianConv_diracMixture hc]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ c i * gaussianDensity d γ (y - μ i))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (-(((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * (mixtureGaussianTerm c μ γ i x / γ)) •
            (x - μ i)))) x := by
    intro i _
    have hg : HasGradientAt (fun y ↦ gaussianDensity d γ (y - μ i))
        (-(γ⁻¹ * gaussianDensity d γ (x - μ i)) • (x - μ i)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_gaussianDensity hγ (x - μ i))).comp x
        ((hasFDerivAt_id x).sub_const (μ i))).congr_fderiv ?_
      ext v; simp
    have hcg : HasGradientAt (fun y ↦ c i * gaussianDensity d γ (y - μ i))
        (c i • (-(γ⁻¹ * gaussianDensity d γ (x - μ i)) • (x - μ i))) x := by
      rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
      simpa using hg.const_mul (c i)
    refine (hasGradientAt_iff_hasFDerivAt.mp hcg).congr_fderiv ?_
    congr 1; rw [smul_smul, ← neg_smul, gaussianDensity_def, mixtureGaussianTerm_def]; congr 1; ring
  convert HasFDerivAt.sum hterm using 1
  simp only [map_neg, map_sum, Finset.sum_neg_distrib]

/-- Score `S(p * g_γ)(x) = -∑_i (w_i(x) / γ) • (x - μ_i)` of a Gaussian-convolved Dirac
mixture. -/
theorem score_measureGaussianConv_diracMixture {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    score (measureGaussianConv (diracMixture c μ) γ) x =
      -∑ i : Fin n, (mixtureNormalizedWeight c μ γ i x / γ) • (x - μ i) := by
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ (hc i).le
  have hgrad := hasGradientAt_measureGaussianConv_diracMixture hc0 μ hγ x
  have hpi : (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hγ) _).ne'
  have hsum_pos := sum_mixtureGaussianTerm_pos hc hsum μ γ x
  have hconv_eq : measureGaussianConv (diracMixture c μ) γ x =
      (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * ∑ i : Fin n, mixtureGaussianTerm c μ γ i x := by
    rw [measureGaussianConv_diracMixture hc0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gaussianDensity_def, mixtureGaussianTerm_def]; ring
  have hconv_ne : measureGaussianConv (diracMixture c μ) γ x ≠ 0 := by
    rw [hconv_eq]; exact mul_ne_zero hpi hsum_pos.ne'
  rw [score_eq_inv_smul_gradient hgrad.differentiableAt hconv_ne, hgrad.gradient, hconv_eq,
    smul_neg, Finset.smul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smul_smul, mixtureNormalizedWeight_def]
  congr 1
  have hsum_ne : ∑ j : Fin n, mixtureGaussianTerm c μ γ j x ≠ 0 := hsum_pos.ne'
  field_simp

/-! ### Derivative in `γ` and limit as `γ → 0⁺` -/

private lemma hasDerivAt_mixtureGaussianTerm {d n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ mixtureGaussianTerm c μ t i x)
      ((‖x - μ i‖ ^ 2 / (2 * γ ^ 2)) * mixtureGaussianTerm c μ γ i x) γ := by
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 γ := by
    simpa using (hasDerivAt_id γ).const_mul (2 : ℝ)
  have hquot : HasDerivAt (fun t : ℝ ↦ -‖x - μ i‖ ^ 2 / (2 * t))
      (-(-‖x - μ i‖ ^ 2 * 2) / (2 * γ) ^ 2) γ := by
    simpa [div_eq_mul_inv] using
      (hasDerivAt_const γ (-‖x - μ i‖ ^ 2)).fun_div h2t (mul_ne_zero two_ne_zero hγ.ne')
  refine ((hquot.exp).const_mul (c i)).congr_deriv ?_
  rw [mixtureGaussianTerm_def]
  have hγ0 : γ ≠ 0 := hγ.ne'
  field_simp

private lemma hasDerivAt_mixtureNormalizedWeight {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ mixtureNormalizedWeight c μ t i x)
      ((∑ j : Fin n, mixtureGaussianTerm c μ γ i x * mixtureGaussianTerm c μ γ j x *
        (‖x - μ i‖ ^ 2 - ‖x - μ j‖ ^ 2)) /
        (2 * γ ^ 2 * (∑ j : Fin n, mixtureGaussianTerm c μ γ j x) ^ 2)) γ := by
  have hden : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin n, mixtureGaussianTerm c μ t j x)
      (∑ j : Fin n, (‖x - μ j‖ ^ 2 / (2 * γ ^ 2)) * mixtureGaussianTerm c μ γ j x) γ := by
    rw [show (fun t : ℝ ↦ ∑ j : Fin n, mixtureGaussianTerm c μ t j x) =
        ∑ j : Fin n, fun t : ℝ ↦ mixtureGaussianTerm c μ t j x by ext t; simp]
    exact HasDerivAt.sum fun j _ ↦ hasDerivAt_mixtureGaussianTerm c μ hγ j x
  refine ((hasDerivAt_mixtureGaussianTerm c μ hγ i x).fun_div hden
    (sum_mixtureGaussianTerm_pos hc hsum μ γ x).ne').congr_deriv ?_
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hnum_alg :
      ((‖x - μ i‖ ^ 2 / (2 * γ ^ 2)) * mixtureGaussianTerm c μ γ i x) *
          (∑ j : Fin n, mixtureGaussianTerm c μ γ j x) -
        mixtureGaussianTerm c μ γ i x *
          (∑ j : Fin n, (‖x - μ j‖ ^ 2 / (2 * γ ^ 2)) * mixtureGaussianTerm c μ γ j x) =
      (∑ j : Fin n, mixtureGaussianTerm c μ γ i x * mixtureGaussianTerm c μ γ j x *
        (‖x - μ i‖ ^ 2 - ‖x - μ j‖ ^ 2)) / (2 * γ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp
  rw [hnum_alg, div_div]

private lemma gamma_smul_score_measureGaussianConv_diracMixture {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    γ • score (measureGaussianConv (diracMixture c μ) γ) x =
      -∑ i : Fin n, mixtureNormalizedWeight c μ γ i x • (x - μ i) := by
  rw [score_measureGaussianConv_diracMixture hc hsum μ hγ x, smul_neg, Finset.smul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smul_smul, mul_div_cancel₀ _ hγ.ne']

/-- Differentiability of `t ↦ S(p * g_t)(x)` at every `γ > 0` for a Dirac mixture `p`. -/
theorem differentiableAt_score_measureGaussianConv_diracMixture {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun t ↦ score (measureGaussianConv (diracMixture c μ) t) x) γ := by
  have hev : (fun t ↦ score (measureGaussianConv (diracMixture c μ) t) x) =ᶠ[nhds γ]
      (fun t ↦ t⁻¹ • (-∑ i : Fin n, mixtureNormalizedWeight c μ t i x • (x - μ i))) := by
    filter_upwards [lt_mem_nhds hγ] with t ht
    rw [← gamma_smul_score_measureGaussianConv_diracMixture hc hsum μ ht x, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
  refine DifferentiableAt.congr_of_eventuallyEq ((differentiableAt_inv hγ.ne').smul ?_) hev
  rw [show (fun t : ℝ ↦ -∑ i : Fin n, mixtureNormalizedWeight c μ t i x • (x - μ i)) =
      -∑ i : Fin n, fun t : ℝ ↦ mixtureNormalizedWeight c μ t i x • (x - μ i) by ext t; simp]
  exact (DifferentiableAt.sum fun i _ ↦
    (hasDerivAt_mixtureNormalizedWeight hc hsum μ hγ i x).differentiableAt.smul_const (x - μ i)).neg

/-- Explicit derivative `(d/dγ)(γ S(p * g_γ)(x))` for a Dirac mixture `p` and `γ > 0`. -/
theorem deriv_gamma_smul_score_measureGaussianConv_diracMixture {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun t ↦ t • score (measureGaussianConv (diracMixture c μ) t) x) γ =
      -∑ i : Fin n,
        ((∑ j : Fin n, mixtureGaussianTerm c μ γ i x * mixtureGaussianTerm c μ γ j x *
          (‖x - μ i‖ ^ 2 - ‖x - μ j‖ ^ 2)) /
          (2 * γ ^ 2 * (∑ j : Fin n, mixtureGaussianTerm c μ γ j x) ^ 2)) • (x - μ i) := by
  have hev : (fun t ↦ t • score (measureGaussianConv (diracMixture c μ) t) x) =ᶠ[nhds γ]
      (fun t ↦ -∑ i : Fin n, mixtureNormalizedWeight c μ t i x • (x - μ i)) := by
    filter_upwards [lt_mem_nhds hγ] with t ht
    exact gamma_smul_score_measureGaussianConv_diracMixture hc hsum μ ht x
  have hderiv : HasDerivAt (fun t ↦ -∑ i : Fin n, mixtureNormalizedWeight c μ t i x • (x - μ i))
      (-∑ i : Fin n,
        ((∑ j : Fin n, mixtureGaussianTerm c μ γ i x * mixtureGaussianTerm c μ γ j x *
          (‖x - μ i‖ ^ 2 - ‖x - μ j‖ ^ 2)) /
          (2 * γ ^ 2 * (∑ j : Fin n, mixtureGaussianTerm c μ γ j x) ^ 2)) • (x - μ i)) γ := by
    rw [show (fun t : ℝ ↦ -∑ i : Fin n, mixtureNormalizedWeight c μ t i x • (x - μ i)) =
        -∑ i : Fin n, fun t : ℝ ↦ mixtureNormalizedWeight c μ t i x • (x - μ i) by ext t; simp]
    exact (HasDerivAt.sum fun i _ ↦
      (hasDerivAt_mixtureNormalizedWeight hc hsum μ hγ i x).smul_const (x - μ i)).neg
  exact (hderiv.congr_of_eventuallyEq hev).deriv

private lemma tendsto_finset_sum_nhds {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_exp_neg_div_nhdsGT_zero {Δ : ℝ} (hΔ : 0 < Δ) :
    Filter.Tendsto (fun γ : ℝ ↦ Real.exp (-Δ / γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hΔ) tendsto_inv_nhdsGT_zero)).congr
    fun γ ↦ by simp [div_eq_mul_inv]

private lemma tendsto_inv_sq_mul_exp_neg_div_nhdsGT_zero {Δ : ℝ} (hΔ : 0 < Δ) :
    Filter.Tendsto (fun γ : ℝ ↦ γ⁻¹ ^ 2 * Real.exp (-Δ / γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hconst := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Filter.Tendsto.const_mul_atTop hΔ tendsto_inv_nhdsGT_zero)).const_mul (Δ⁻¹ ^ 2)
  rw [mul_zero] at hconst
  refine hconst.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (_ : 0 < γ)
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  rw [Function.comp_apply, show -(Δ * γ⁻¹) = -Δ / γ by ring]
  field_simp

private lemma exp_sub_norm_sq_div {d : ℕ} (x a b : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : γ ≠ 0) :
    Real.exp (-‖x - a‖ ^ 2 / (2 * γ)) / Real.exp (-‖x - b‖ ^ 2 / (2 * γ)) =
      Real.exp (-((‖x - a‖ ^ 2 - ‖x - b‖ ^ 2) / 2) / γ) := by
  rw [← Real.exp_sub]; congr 1; field_simp; ring

/-- The derivative `(d/dγ)(γ S(p * g_γ)(x))` vanishes as `γ → 0⁺` for every Dirac mixture `p`. -/
theorem tendsto_deriv_gamma_smul_score_diracMixture_zero {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun γ ↦ deriv (fun t ↦ t • score (measureGaussianConv (diracMixture c μ) t) x) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hne : Nonempty (Fin n) := nonempty_fin_of_sum_eq_one hsum
  obtain ⟨k, hxk⟩ := exists_mem_voronoiRegion μ x
  have hcongr : (fun γ ↦ deriv (fun t ↦ t • score (measureGaussianConv (diracMixture c μ) t) x) γ)
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun γ ↦ -∑ i : Fin n,
        ((∑ j : Fin n, mixtureGaussianTerm c μ γ i x * mixtureGaussianTerm c μ γ j x *
          (‖x - μ i‖ ^ 2 - ‖x - μ j‖ ^ 2)) /
          (2 * γ ^ 2 * (∑ j : Fin n, mixtureGaussianTerm c μ γ j x) ^ 2)) • (x - μ i)) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact deriv_gamma_smul_score_measureGaussianConv_diracMixture hc hsum μ hγ x
  rw [tendsto_congr' hcongr, show (0 : EuclideanSpace ℝ (Fin d)) =
    -∑ i : Fin n, (0 : ℝ) • (x - μ i) by simp]
  refine Filter.Tendsto.neg (tendsto_finset_sum_nhds Finset.univ fun i _ ↦ ?_)
  refine Filter.Tendsto.smul_const ?_ (x - μ i)
  rw [show (0 : ℝ) = ∑ j : Fin n, (0 : ℝ) by simp]
  simp only [Finset.sum_div]
  refine tendsto_finset_sum_nhds Finset.univ fun j _ ↦ ?_
  by_cases hnorm : ‖x - μ i‖ = ‖x - μ j‖
  · simp [hnorm]
  · have hxk' : ∀ j : Fin n, ‖x - μ k‖ ≤ ‖x - μ j‖ := (mem_voronoiRegion_iff μ k x).mp hxk
    have hstrict : ‖x - μ k‖ ^ 2 < ‖x - μ i‖ ^ 2 ∨ ‖x - μ k‖ ^ 2 < ‖x - μ j‖ ^ 2 := by
      rcases lt_or_eq_of_le (hxk' i) with hlt | heq1
      · exact Or.inl (pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num))
      · rcases lt_or_eq_of_le (hxk' j) with hlt | heq2
        · exact Or.inr (pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num))
        · exact False.elim (hnorm (heq1.symm.trans heq2))
    let Δ : ℝ := (‖x - μ i‖ ^ 2 + ‖x - μ j‖ ^ 2 - 2 * ‖x - μ k‖ ^ 2) / 2
    have hΔ : 0 < Δ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hxk' i) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hxk' j) 2
      dsimp only [Δ]; rcases hstrict with hlt | hlt <;> linarith
    have hdom :=
      (tendsto_inv_sq_mul_exp_neg_div_nhdsGT_zero hΔ).const_mul (c i * c j / (2 * c k ^ 2))
    rw [mul_zero] at hdom
    have hratio : Filter.Tendsto (fun γ : ℝ ↦
        (mixtureGaussianTerm c μ γ i x * mixtureGaussianTerm c μ γ j x) /
          (2 * γ ^ 2 * (∑ l : Fin n, mixtureGaussianTerm c μ γ l x) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with γ (_ : 0 < γ)
        exact div_nonneg (mul_nonneg (mixtureGaussianTerm_nonneg (hc i).le μ γ x)
          (mixtureGaussianTerm_nonneg (hc j).le μ γ x)) (by positivity)
      · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
        have hk_pos := mixtureGaussianTerm_pos (hc k) μ γ x
        have hk_le : mixtureGaussianTerm c μ γ k x ≤ ∑ l : Fin n, mixtureGaussianTerm c μ γ l x :=
          Finset.single_le_sum (fun l _ ↦ mixtureGaussianTerm_nonneg (hc l).le μ γ x)
            (Finset.mem_univ k)
        refine (div_le_div_of_nonneg_left
          (mul_nonneg (mixtureGaussianTerm_nonneg (hc i).le μ γ x)
            (mixtureGaussianTerm_nonneg (hc j).le μ γ x))
          (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk_pos.le hk_le 2)
            (by positivity))).trans_eq ?_
        simp only [mixtureGaussianTerm_def]
        have hck0 : c k ≠ 0 := (hc k).ne'
        have hγ0 : γ ≠ 0 := hγ.ne'
        have hexp_eq :
            Real.exp (-‖x - μ i‖ ^ 2 / (2 * γ)) * Real.exp (-‖x - μ j‖ ^ 2 / (2 * γ)) /
              (Real.exp (-‖x - μ k‖ ^ 2 / (2 * γ))) ^ 2 = Real.exp (-Δ / γ) := by
          rw [pow_two (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
          congr 1; dsimp only [Δ]; field_simp; ring
        rw [← hexp_eq]; field_simp
    simpa [mul_div_right_comm] using hratio.mul_const (‖x - μ i‖ ^ 2 - ‖x - μ j‖ ^ 2)

/-! ### Convergence of normalized Gaussian weights to Voronoi weights and Lemma 3.3 -/

private lemma tendsto_mixtureGaussianTerm_div_of_not_mem {d n : ℕ} (c : Fin n → ℝ)
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} {a b : Fin n}
    (ha : x ∉ voronoiRegion μ a) (hb : x ∈ voronoiRegion μ b) :
    Filter.Tendsto (fun γ ↦ mixtureGaussianTerm c μ γ a x / mixtureGaussianTerm c μ γ b x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlt : ‖x - μ b‖ < ‖x - μ a‖ := by
    by_contra hnot
    exact ha ((mem_voronoiRegion_iff μ a x).mpr fun l ↦
      (not_lt.mp hnot).trans ((mem_voronoiRegion_iff μ b x).mp hb l))
  have hδ : 0 < (‖x - μ a‖ ^ 2 - ‖x - μ b‖ ^ 2) / 2 := by
    have := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : 2 ≠ 0)
    linarith
  have hdom := (tendsto_exp_neg_div_nhdsGT_zero hδ).const_mul (c a / c b)
  rw [mul_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [mixtureGaussianTerm_def, mixtureGaussianTerm_def, mul_div_mul_comm,
    exp_sub_norm_sq_div x (μ a) (μ b) hγ.ne']

private lemma tendsto_mixtureNormalizedWeight_unified {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ mixtureNormalizedWeight c μ γ i x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (let _ := Classical.propDecidable;
        if x ∈ voronoiRegion μ i then
          c i * (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j)⁻¹
        else 0)) := by
  classical
  dsimp only
  have hne : Nonempty (Fin n) := nonempty_fin_of_sum_eq_one hsum
  by_cases hxi : x ∈ voronoiRegion μ i
  · simp only [hxi, ↓reduceIte]
    have hterm_lim : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        Filter.Tendsto (fun γ ↦ mixtureGaussianTerm c μ γ j x / mixtureGaussianTerm c μ γ i x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (if x ∈ voronoiRegion μ j then c j / c i else 0)) := by
      intro j _
      by_cases hxj : x ∈ voronoiRegion μ j
      · simp only [hxj, ↓reduceIte]
        have hnorm_eq : ‖x - μ j‖ = ‖x - μ i‖ :=
          le_antisymm ((mem_voronoiRegion_iff μ j x).mp hxj i)
            ((mem_voronoiRegion_iff μ i x).mp hxi j)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with γ (_ : 0 < γ)
        rw [mixtureGaussianTerm_def, mixtureGaussianTerm_def, hnorm_eq,
          mul_div_mul_right _ _ (Real.exp_ne_zero _)]
      · simp only [hxj, ↓reduceIte]
        exact tendsto_mixtureGaussianTerm_div_of_not_mem c hxj hxi
    have hsum_lim :
        Filter.Tendsto
          (fun γ ↦ ∑ j : Fin n, mixtureGaussianTerm c μ γ j x / mixtureGaussianTerm c μ γ i x)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j) / c i)) := by
      rw [show (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j) / c i =
          ∑ j : Fin n, if x ∈ voronoiRegion μ j then c j / c i else 0 by
        rw [Finset.sum_div, Finset.sum_filter]]
      exact tendsto_finset_sum_nhds Finset.univ hterm_lim
    have hpos : 0 < ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j :=
      lt_of_lt_of_le (hc i) (Finset.single_le_sum (fun j _ ↦ (hc j).le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩))
    have hinv := hsum_lim.inv₀ (div_pos hpos (hc i)).ne'
    rw [inv_div] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (_ : 0 < γ)
    rw [mixtureNormalizedWeight_def, ← Finset.sum_div, inv_div]
  · simp only [hxi, ↓reduceIte]
    obtain ⟨k, hxk⟩ := exists_mem_voronoiRegion μ x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mixtureGaussianTerm_div_of_not_mem c hxi hxk) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with γ (_ : 0 < γ)
      exact div_nonneg (mixtureGaussianTerm_nonneg (hc i).le μ γ x)
        (sum_mixtureGaussianTerm_pos hc hsum μ γ x).le
    · filter_upwards [self_mem_nhdsWithin] with γ (_ : 0 < γ)
      have hk_le : mixtureGaussianTerm c μ γ k x ≤ ∑ j : Fin n, mixtureGaussianTerm c μ γ j x :=
        Finset.single_le_sum (fun j _ ↦ mixtureGaussianTerm_nonneg (hc j).le μ γ x)
          (Finset.mem_univ k)
      exact div_le_div_of_nonneg_left (mixtureGaussianTerm_nonneg (hc i).le μ γ x)
        (mixtureGaussianTerm_pos (hc k) μ γ x) hk_le

private lemma tendsto_regularizedExtendedScore_diracMixture_of_pos {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ regularizedExtendedScore (diracMixture c μ) γ x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (let _ := Classical.propDecidable;
        -∑ i : Fin n,
          (if x ∈ voronoiRegion μ i then
            c i * (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j)⁻¹
          else 0) • (x - μ i))) := by
  have hlim := ((tendsto_finset_sum_nhds Finset.univ fun i _ ↦
    (tendsto_mixtureNormalizedWeight_unified hc hsum μ i x).smul_const (x - μ i)).neg.add
    (tendsto_deriv_gamma_smul_score_diracMixture_zero hc hsum μ x)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      rw [← gamma_smul_score_measureGaussianConv_diracMixture hc hsum μ hγ x,
        ← regularizedExtendedScore_eq_add_deriv_smul
          (differentiableAt_score_measureGaussianConv_diracMixture hc hsum μ hγ x)])
  simpa using hlim

/-- Injectivity-free Lemma 3.3 (`lem:Dirac_mix`), part 1: every positive convex mixture of Dirac
delta measures belongs to `\widetilde{M}(ℝ^d)` without requiring distinct centers. -/
theorem hasExtendedScore_diracMixture_of_pos {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) :
    HasExtendedScore (diracMixture c μ) :=
  ⟨isProbabilityMeasure_diracMixture (fun i ↦ (hc i).le) hsum μ,
    fun x ↦ ⟨_, tendsto_regularizedExtendedScore_diracMixture_of_pos hc hsum μ x⟩⟩

/-- Injectivity-free Lemma 3.3 (`lem:Dirac_mix`), part 2: for arbitrary centers
`μ : Fin n → ℝ^d`, the extended score of `p = ∑_{i=1}^n c_i δ_{μ_i}` is given by the unified
Voronoi weight `c_i (∑_{j : x ∈ W_j} c_j)⁻¹` on `W_i` and `0` outside `W_i`. -/
theorem extendedScore_diracMixture_of_pos {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    extendedScore (diracMixture c μ) x =
      (let _ := Classical.propDecidable;
      -∑ i : Fin n,
        (if x ∈ voronoiRegion μ i then
          c i * (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j)⁻¹
        else 0) • (x - μ i)) :=
  extendedScore_eq_of_tendsto (tendsto_regularizedExtendedScore_diracMixture_of_pos hc hsum μ x)

private lemma voronoiWeight_eq_unified {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    voronoiWeight c μ i x =
      (let _ := Classical.propDecidable;
      if x ∈ voronoiRegion μ i then
        c i * (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j)⁻¹
      else 0) := by
  classical
  by_cases hxi : x ∈ voronoiRegion μ i
  · simpa [hxi] using voronoiWeight_eq_of_mem_voronoiRegion hμ (hc i).ne' hxi
  · simpa [hxi] using voronoiWeight_eq_zero_of_not_mem c hxi

/-- As `γ → 0⁺`, the normalized Gaussian mixture weight `w_i(x)` converges to the piecewise
Voronoi weight `z_i(x)`. -/
theorem tendsto_mixtureNormalizedWeight_voronoiWeight {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ mixtureNormalizedWeight c μ γ i x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (voronoiWeight c μ i x)) := by
  rw [voronoiWeight_eq_unified hc hμ i x]
  exact tendsto_mixtureNormalizedWeight_unified hc hsum μ i x

/-- Lemma 3.3 (`lem:Dirac_mix`), part 1: every positive convex mixture of Dirac delta measures
at distinct centers `μ_1, …, μ_n` belongs to `\widetilde{M}(ℝ^d)`. -/
theorem hasExtendedScore_diracMixture {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ) :
    HasExtendedScore (diracMixture c μ) := by
  refine ⟨isProbabilityMeasure_diracMixture (fun i ↦ (hc i).le) hsum μ, fun x ↦
    ⟨-∑ i : Fin n, voronoiWeight c μ i x • (x - μ i), ?_⟩⟩
  simp_rw [voronoiWeight_eq_unified hc hμ]
  exact tendsto_regularizedExtendedScore_diracMixture_of_pos hc hsum μ x

/-- Lemma 3.3 (`lem:Dirac_mix`), part 2: the extended score of `p = ∑_{i=1}^n c_i δ_{μ_i}` is
`H_0(p)(x) = -∑_{i=1}^n z_i(x) • (x - μ_i)`. -/
theorem extendedScore_diracMixture {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hsum : ∑ i : Fin n, c i = 1)
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    extendedScore (diracMixture c μ) x = -∑ i : Fin n, voronoiWeight c μ i x • (x - μ i) := by
  rw [extendedScore_diracMixture_of_pos hc hsum μ x]
  simp_rw [← voronoiWeight_eq_unified hc hμ]

/-! ### Non-injective counterexample and concrete two-center witness -/

/-- Without injectivity of the centers `μ`, the piecewise weight `voronoiWeight` (which assigns
weight `1` throughout `interior W_i`) can fail to represent `extendedScore (diracMixture c μ)`:
for `d = 1`, `n = 2`, `μ 0 = μ 1 = 0`, and `c = ![1/2, 1/2]`, both `W_0` and `W_1` equal `ℝ^1`,
so `voronoiWeight` assigns weight `1` to both centers while `extendedScore` uses the unified
weights `1/2` (giving `-x` rather than `-2 • x` at `x ≠ 0`). -/
theorem exists_not_extendedScore_eq_voronoiWeight_of_not_injective :
    ∃ (c : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)),
      (∀ i, 0 < c i) ∧ (∑ i : Fin 2, c i = 1) ∧ ¬ Function.Injective μ ∧
        extendedScore (diracMixture c μ) x ≠ -∑ i : Fin 2, voronoiWeight c μ i x • (x - μ i) := by
  let c : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hc : ∀ i, 0 < c i := fun _ ↦ by norm_num
  have hsum : ∑ i : Fin 2, c i = 1 := by simp [c]
  refine ⟨c, μ, x, hc, hsum, fun h ↦ absurd (@h 0 1 rfl) (by decide), ?_⟩
  have hW : ∀ i : Fin 2, voronoiRegion μ i = Set.univ := fun i ↦ by
    ext y; simp [mem_voronoiRegion_iff, μ]
  have hwt : ∀ i : Fin 2, voronoiWeight c μ i x = 1 := fun i ↦
    voronoiWeight_eq_one_of_mem_interior c (by rw [hW i, interior_univ]; exact Set.mem_univ x)
  rw [extendedScore_diracMixture_of_pos hc hsum μ x]
  simp only [hW, Set.mem_univ, ↓reduceIte, hwt, one_smul, μ, sub_zero, Fin.sum_univ_two, c]
  intro heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  simp [x] at hcoord; norm_num at hcoord

/-- Concrete non-degenerate 2-center witness for Lemma 3.3 (`lem:Dirac_mix`) in `d = 1`, `n = 2`
with centers `μ = ![0, 2]` and weights `c = ![1/3, 2/3]`: `diracMixture c μ ∈ \widetilde{M}(ℝ^1)`,
and `extendedScore (diracMixture c μ)` evaluates to `0` at `0 ∈ interior W_0`, `-1` at
`3 ∈ interior W_1`, and `1/3` at the boundary point `1 ∈ ∂W_0 ∩ ∂W_1` (exercising the boundary
weight `c_i (∑_{j : x ∈ W_j} c_j)⁻¹`). -/
theorem exists_diracMixture_two_center_witness :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, (2 : ℝ) • e]
    let c : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    HasExtendedScore (diracMixture c μ) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (voronoiRegion μ 0) ∧
      (3 : ℝ) • e ∈ interior (voronoiRegion μ 1) ∧
      e ∈ frontier (voronoiRegion μ 0) ∩ frontier (voronoiRegion μ 1) ∧
      extendedScore (diracMixture c μ) 0 = 0 ∧
      extendedScore (diracMixture c μ) ((3 : ℝ) • e) = -e ∧
      extendedScore (diracMixture c μ) e = (1 / 3 : ℝ) • e := by
  intro e μ c
  have he_norm : ‖e‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e]
  have hdist : ∀ a b : ℝ, ‖a • e - b • e‖ = |a - b| := fun a b ↦ by
    rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs]
  have h0e : (0 : EuclideanSpace ℝ (Fin 1)) = (0 : ℝ) • e := (zero_smul ℝ e).symm
  have h1e : e = (1 : ℝ) • e := (one_smul ℝ e).symm
  have hμ0 : μ 0 = (0 : ℝ) • e := by simp [μ]
  have hμ1 : μ 1 = (2 : ℝ) • e := rfl
  have hpt : ∀ a : ℝ, ‖a • e - μ 0‖ = |a| ∧ ‖a • e - μ 1‖ = |a - 2| := fun a ↦
    ⟨by rw [hμ0, hdist, sub_zero], by rw [hμ1, hdist]⟩
  have hc : ∀ i, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hsum : ∑ i : Fin 2, c i = 1 := by rw [Fin.sum_univ_two]; norm_num [c]
  have hμ : Function.Injective μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij) (by simp [μ, e])
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (voronoiRegion μ 0) :=
    (mem_interior_voronoiRegion_iff hμ 0 0).mpr (Fin.forall_fin_two.mpr
      ⟨fun h ↦ absurd rfl h, fun _ ↦ by rw [h0e, (hpt 0).1, (hpt 0).2]; norm_num⟩)
  have h0_not1 : (0 : EuclideanSpace ℝ (Fin 1)) ∉ voronoiRegion μ 1 := fun h ↦ by
    have hle := (mem_voronoiRegion_iff μ 1 0).mp h 0
    rw [h0e, (hpt 0).1, (hpt 0).2] at hle; norm_num at hle
  have h3_int : (3 : ℝ) • e ∈ interior (voronoiRegion μ 1) :=
    (mem_interior_voronoiRegion_iff hμ 1 _).mpr (Fin.forall_fin_two.mpr
      ⟨fun _ ↦ by rw [(hpt 3).1, (hpt 3).2]; norm_num, fun h ↦ absurd rfl h⟩)
  have h3_not0 : (3 : ℝ) • e ∉ voronoiRegion μ 0 := fun h ↦ by
    have hle := (mem_voronoiRegion_iff μ 0 _).mp h 1
    rw [(hpt 3).1, (hpt 3).2] at hle; norm_num at hle
  have h1_mem0 : e ∈ voronoiRegion μ 0 := (mem_voronoiRegion_iff μ 0 e).mpr
    (Fin.forall_fin_two.mpr ⟨le_rfl, by rw [h1e, (hpt 1).1, (hpt 1).2]; norm_num⟩)
  have h1_mem1 : e ∈ voronoiRegion μ 1 := (mem_voronoiRegion_iff μ 1 e).mpr
    (Fin.forall_fin_two.mpr ⟨by rw [h1e, (hpt 1).1, (hpt 1).2]; norm_num, le_rfl⟩)
  have h1_not_int0 : e ∉ interior (voronoiRegion μ 0) := fun h ↦ by
    have hlt := (mem_interior_voronoiRegion_iff hμ 0 e).mp h 1 one_ne_zero
    rw [h1e, (hpt 1).1, (hpt 1).2] at hlt; norm_num at hlt
  have h1_not_int1 : e ∉ interior (voronoiRegion μ 1) := fun h ↦ by
    have hlt := (mem_interior_voronoiRegion_iff hμ 1 e).mp h 0 zero_ne_one
    rw [h1e, (hpt 1).1, (hpt 1).2] at hlt; norm_num at hlt
  have h1_front : e ∈ frontier (voronoiRegion μ 0) ∩ frontier (voronoiRegion μ 1) := by
    rw [Set.mem_inter_iff, frontier, (isClosed_voronoiRegion μ 0).closure_eq,
      frontier, (isClosed_voronoiRegion μ 1).closure_eq]
    exact ⟨⟨h1_mem0, h1_not_int0⟩, ⟨h1_mem1, h1_not_int1⟩⟩
  refine ⟨hasExtendedScore_diracMixture hc hsum hμ, h0_int, h3_int, h1_front, ?_, ?_, ?_⟩
  · rw [extendedScore_diracMixture hc hsum hμ 0, Fin.sum_univ_two,
      voronoiWeight_eq_one_of_mem_interior c h0_int, voronoiWeight_eq_zero_of_not_mem c h0_not1]
    simp [μ]
  · rw [extendedScore_diracMixture hc hsum hμ ((3 : ℝ) • e), Fin.sum_univ_two,
      voronoiWeight_eq_zero_of_not_mem c h3_not0, voronoiWeight_eq_one_of_mem_interior c h3_int]
    simp only [zero_smul, zero_add, one_smul, hμ1]; rw [← sub_smul]; norm_num
  · rw [extendedScore_diracMixture hc hsum hμ e, Fin.sum_univ_two,
      voronoiWeight_eq_of_mem_voronoiRegion hμ (hc 0).ne' h1_mem0,
      voronoiWeight_eq_of_mem_voronoiRegion hμ (hc 1).ne' h1_mem1]
    have hfilt : (let _ := Classical.propDecidable;
        Finset.univ.filter (fun j : Fin 2 ↦ e ∈ voronoiRegion μ j)) = Finset.univ := by
      ext j; fin_cases j <;> simp [h1_mem0, h1_mem1]
    simp only [hfilt, hsum, inv_one, mul_one, hμ0, hμ1, c]
    rw [zero_smul, sub_zero, show e - (2 : ℝ) • e = (-1 : ℝ) • e by
        nth_rw 1 [← one_smul ℝ e]; rw [← sub_smul]; norm_num,
      smul_smul, ← add_smul, ← neg_smul]
    congr 1; norm_num

end

end

end Papers.arxiv_2509_24710
