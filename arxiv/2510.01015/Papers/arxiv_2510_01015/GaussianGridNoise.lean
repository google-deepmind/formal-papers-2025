module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01015.Defs
public import Papers.arxiv_2510_01015.TorusGrid

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# I.i.d. Gaussian Grid Noise and Split-Mass Second-Moment Bounds

Formalizes the distributional properties and second-moment bounds for centered isotropic i.i.d.
Gaussian pixel noise `Papers.arxiv_2510_01015.iidGaussianGrid` on the cyclic $n \times n$
2-torus pixel grid `Papers.arxiv_2510_01015.TorusGrid n` from Lager, Mordant, and Moscovich
(`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`):

1. **Distributional and marginal API**: `Papers.arxiv_2510_01015.isGaussian_iidGaussianGrid`,
   `Papers.arxiv_2510_01015.isProbabilityMeasure_iidGaussianGrid`,
   `Papers.arxiv_2510_01015.iidGaussianGrid_zero`,
   `Papers.arxiv_2510_01015.map_eval_iidGaussianGrid`, and
   `Papers.arxiv_2510_01015.HasLaw.eval_iidGaussianGrid`.
2. **Exact Gaussian law of the total split-mass imbalance**:
   `Papers.arxiv_2510_01015.hasLaw_total_mass_imbalance_iidGaussianGrid` proves that for
   equal-sum images perturbed by independent i.i.d. Gaussian grid noises, `C_S - C_T` follows
   $\mathcal{N}(0, 2 \sigma^2 n^2)$.
3. **Noisy split-mass expectation and second-moment bounds**:
   `Papers.arxiv_2510_01015.splitNegMass_sum_stats` establishes $L^2$ integrability, the clean
   expectation lower bound `splitNegMass μ ν ≤ 𝔼[T]`, and the variance upper bound
   `Var[T] ≤ 2 n^2 \sigma^2` for the noisy negative Mainini split mass;
   `Papers.arxiv_2510_01015.integral_splitNegMass_ge` and
   `Papers.arxiv_2510_01015.integral_splitNegMass_ge_div_sqrt_two_pi` prove the Gaussian
   expectation lower bounds `n^2 √(2 / π) σ ≤ 𝔼[T]` and `n^2 σ / √(2 π) ≤ 𝔼[T]`.

## Main declarations

- **I.i.d. Gaussian grid noise API**:
  `Papers.arxiv_2510_01015.isGaussian_iidGaussianGrid`,
  `Papers.arxiv_2510_01015.isProbabilityMeasure_iidGaussianGrid`,
  `Papers.arxiv_2510_01015.iidGaussianGrid_zero`,
  `Papers.arxiv_2510_01015.map_eval_iidGaussianGrid`,
  `Papers.arxiv_2510_01015.HasLaw.eval_iidGaussianGrid`.
- **Total noisy split-mass imbalance law**:
  `Papers.arxiv_2510_01015.hasLaw_total_mass_imbalance_iidGaussianGrid`.
- **Noisy split-mass expectation and second-moment bounds**:
  `Papers.arxiv_2510_01015.splitNegMass_sum_stats`,
  `Papers.arxiv_2510_01015.integral_splitNegMass_ge`,
  `Papers.arxiv_2510_01015.integral_splitNegMass_ge_div_sqrt_two_pi`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 3.1 and Appendix A (Theorem 3.1, `ICML_camera_ready_for_arxiv.tex:266-286,769-845`):
    `iidGaussianGrid_zero`, `map_eval_iidGaussianGrid`, `HasLaw.eval_iidGaussianGrid`,
    `hasLaw_total_mass_imbalance_iidGaussianGrid`, `splitNegMass_sum_stats`,
    `integral_splitNegMass_ge`, and `integral_splitNegMass_ge_div_sqrt_two_pi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

section GaussianGridNoise

/-- `Papers.arxiv_2510_01015.iidGaussianGrid n σ` is a Gaussian measure. -/
instance isGaussian_iidGaussianGrid (n : ℕ) (σ : ℝ) : IsGaussian (iidGaussianGrid n σ) := by
  rw [iidGaussianGrid_def]; infer_instance

/-- `Papers.arxiv_2510_01015.iidGaussianGrid n σ` is a probability measure. -/
instance isProbabilityMeasure_iidGaussianGrid (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (iidGaussianGrid n σ) := by
  rw [iidGaussianGrid_def]; infer_instance

/-- At noise level `σ = 0`, `Papers.arxiv_2510_01015.iidGaussianGrid n 0` is
`Measure.dirac 0`. -/
@[simp]
theorem iidGaussianGrid_zero (n : ℕ) : iidGaussianGrid n 0 = Measure.dirac 0 := by
  rw [iidGaussianGrid_def, sq, zero_mul, zero_smul,
    TauCeti.Probability.multivariateGaussian_zero_right]

private lemma posSemidef_iidGaussianCov (n : ℕ) (σ : ℝ) :
    (σ ^ 2 • (1 : Matrix (TorusGrid n) (TorusGrid n) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- Coordinate marginal law of `Papers.arxiv_2510_01015.iidGaussianGrid n σ`. -/
@[simp]
theorem map_eval_iidGaussianGrid (n : ℕ) (σ : ℝ) (x : TorusGrid n) :
    (iidGaussianGrid n σ).map (fun z : EuclideanSpace ℝ (TorusGrid n) ↦ z x) =
      gaussianReal 0 (σ ^ 2).toNNReal := by
  simpa only [iidGaussianGrid_def, PiLp.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] using
    (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (TorusGrid n)))
      (posSemidef_iidGaussianCov n σ) (i := x)).map_eq

/-- If `X` has law `Papers.arxiv_2510_01015.iidGaussianGrid n σ`, then every pixel coordinate
`X · x` has centered Gaussian law `gaussianReal 0 (σ ^ 2).toNNReal`. -/
theorem HasLaw.eval_iidGaussianGrid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ}
    (hX : HasLaw X (iidGaussianGrid n σ) P) (x : TorusGrid n) :
    HasLaw (fun ω ↦ X ω x) (gaussianReal 0 (σ ^ 2).toNNReal) P := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (TorusGrid n) ↦ z x) := by fun_prop
  exact (⟨hmeas.aemeasurable, map_eval_iidGaussianGrid n σ x⟩ :
    HasLaw (fun z : EuclideanSpace ℝ (TorusGrid n) ↦ z x)
      (gaussianReal 0 (σ ^ 2).toNNReal) (iidGaussianGrid n σ)).comp hX

private lemma hasLaw_sum_iidGaussianGrid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ}
    (hX : HasLaw X (iidGaussianGrid n σ) P) :
    HasLaw (fun ω ↦ ∑ x : TorusGrid n, X ω x)
      (gaussianReal 0 (σ ^ 2 * (n : ℝ) ^ 2).toNNReal) P := by
  let q : EuclideanSpace ℝ (TorusGrid n) := WithLp.toLp 2 fun _ ↦ 1
  have hinner (z : EuclideanSpace ℝ (TorusGrid n)) : ⟪q, z⟫ = ∑ x : TorusGrid n, z x := by
    simp [q, PiLp.inner_apply]
  have hvar : ⟪q, (σ ^ 2 • (1 : Matrix (TorusGrid n) (TorusGrid n) ℝ)).toEuclideanLin q⟫ =
      σ ^ 2 * (n : ℝ) ^ 2 := by
    have hlin : (σ ^ 2 • (1 : Matrix (TorusGrid n) (TorusGrid n) ℝ)).toEuclideanLin q =
        σ ^ 2 • q := by ext x; simp
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [q, fintype_card_torusGrid]
  have hmap_inner :
      (iidGaussianGrid n σ).map (fun z : EuclideanSpace ℝ (TorusGrid n) ↦ ∑ x, z x) =
        gaussianReal 0 (σ ^ 2 * (n : ℝ) ^ 2).toNNReal := by
    have h := TauCeti.Probability.map_inner_multivariateGaussian 0 q
      (posSemidef_iidGaussianCov n σ)
    rw [← iidGaussianGrid_def, inner_zero_right, hvar] at h
    simpa only [hinner] using h
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (TorusGrid n) ↦ ∑ x : TorusGrid n, z x) := by
    fun_prop
  exact (⟨hmeas.aemeasurable, hmap_inner⟩ :
    HasLaw (fun z : EuclideanSpace ℝ (TorusGrid n) ↦ ∑ x : TorusGrid n, z x)
      (gaussianReal 0 (σ ^ 2 * (n : ℝ) ^ 2).toNNReal) (iidGaussianGrid n σ)).comp hX

/-- Exact `N(0, 2 \sigma^2 n^2)` Gaussian law of the total noisy split-mass imbalance
`C_S - C_T` for equal-sum signals perturbed by independent i.i.d. Gaussian grid noise. -/
theorem hasLaw_total_mass_imbalance_iidGaussianGrid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {σ : ℝ} {μ ν : TorusGrid n → ℝ}
    (hsum : ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x)
    {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hindep : IndepFun ε_μ ε_ν P)
    (hεμ : HasLaw ε_μ (iidGaussianGrid n σ) P)
    (hεν : HasLaw ε_ν (iidGaussianGrid n σ) P) :
    HasLaw
      (fun ω ↦
        splitPosMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x) -
          splitNegMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x))
      (gaussianReal 0 (2 * σ ^ 2 * (n : ℝ) ^ 2).toNNReal) P := by
  have heq : (fun ω ↦
      splitPosMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x) -
        splitNegMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x)) =
      (fun ω ↦ ∑ x : TorusGrid n, ε_μ ω x) + (fun ω ↦ -∑ x : TorusGrid n, ε_ν ω x) := by
    funext ω
    rw [splitPosMass_sub_splitNegMass]
    calc ∑ x : TorusGrid n, (μ x + ε_μ ω x - (ν x + ε_ν ω x))
        = (∑ x, μ x - ∑ x, ν x) + (∑ x, ε_μ ω x + -∑ x, ε_ν ω x) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
      _ = ∑ x, ε_μ ω x + -∑ x, ε_ν ω x := by rw [hsum, sub_self, zero_add]
  have hS1 := hasLaw_sum_iidGaussianGrid hεμ
  have hS2 : HasLaw (fun ω ↦ -∑ x : TorusGrid n, ε_ν ω x)
      (gaussianReal 0 (σ ^ 2 * (n : ℝ) ^ 2).toNNReal) P :=
    (⟨measurable_neg.aemeasurable, by rw [gaussianReal_map_neg, neg_zero]⟩ :
      HasLaw (fun r : ℝ ↦ -r) (gaussianReal 0 (σ ^ 2 * (n : ℝ) ^ 2).toNNReal)
        (gaussianReal 0 (σ ^ 2 * (n : ℝ) ^ 2).toNNReal)).comp (hasLaw_sum_iidGaussianGrid hεν)
  have hind : IndepFun (fun ω ↦ ∑ x : TorusGrid n, ε_μ ω x)
      (fun ω ↦ -∑ x : TorusGrid n, ε_ν ω x) P :=
    hindep.comp (φ := fun z : EuclideanSpace ℝ (TorusGrid n) ↦ ∑ x, z x)
      (ψ := fun z : EuclideanSpace ℝ (TorusGrid n) ↦ -∑ x, z x) (by fun_prop) (by fun_prop)
  have hconv : gaussianReal 0 (σ ^ 2 * (n : ℝ) ^ 2).toNNReal ∗
      gaussianReal 0 (σ ^ 2 * (n : ℝ) ^ 2).toNNReal =
      gaussianReal 0 (2 * σ ^ 2 * (n : ℝ) ^ 2).toNNReal := by
    rw [gaussianReal_conv_gaussianReal, zero_add]
    congr 1; apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  rw [heq, ← hconv]
  exact hind.hasLaw_add hS1 hS2

private lemma indepFun_eval_iidGaussianGrid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ}
    (hX : HasLaw X (iidGaussianGrid n σ) P) {x y : TorusGrid n} (hxy : x ≠ y) :
    IndepFun (fun ω ↦ X ω x) (fun ω ↦ X ω y) P := by
  let A : Matrix Unit (TorusGrid n) ℝ := Matrix.of fun _ z ↦ if z = x then 1 else 0
  let B : Matrix Unit (TorusGrid n) ℝ := Matrix.of fun _ z ↦ if z = y then 1 else 0
  have hcross : A * (σ ^ 2 • (1 : Matrix (TorusGrid n) (TorusGrid n) ℝ)) * B.transpose = 0 := by
    ext _ _; simp [A, B, Matrix.mul_apply, hxy.symm]
  have hind_mat := (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    (posSemidef_iidGaussianCov n σ) hX A B).2 hcross
  have hA (ω : Ω) : (A.toEuclideanLin (X ω)) () = X ω x := by
    simp [A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hB (ω : Ω) : (B.toEuclideanLin (X ω)) () = X ω y := by
    simp [B, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hind_pt := hind_mat.comp (φ := fun f : EuclideanSpace ℝ Unit ↦ f ())
    (ψ := fun f : EuclideanSpace ℝ Unit ↦ f ()) (by fun_prop) (by fun_prop)
  simpa only [Function.comp_def, hA, hB] using hind_pt

private lemma abs_max_add_sub_max_le (a z : ℝ) : |max (a + z) 0 - max a 0| ≤ |z| := by
  rcases le_total (a + z) 0 with h1 | h1 <;> rcases le_total a 0 with h2 | h2
  · simp [h1, h2]
  · simp only [max_eq_right h1, zero_sub, max_eq_left h2]
    rw [abs_neg, abs_of_nonneg h2]; linarith [neg_abs_le z]
  · simp only [max_eq_left h1, max_eq_right h2, sub_zero]
    rw [abs_of_nonneg h1]; linarith [le_abs_self z]
  · simp only [max_eq_left h1, max_eq_left h2, add_sub_cancel_left, le_refl]

private lemma memLp_max_add_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {σ : ℝ} (hZ : HasLaw Z (gaussianReal 0 (σ ^ 2).toNNReal) P) (a : ℝ) :
    MemLp (fun ω ↦ max (a + Z ω) 0) 2 P := by
  have hZ2 : MemLp Z 2 P := hZ.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hsub_meas : AEStronglyMeasurable (fun ω ↦ max (a + Z ω) 0 - max a 0) P :=
    (((measurable_const.add measurable_id).max measurable_const).sub measurable_const
      |>.aestronglyMeasurable).comp_aemeasurable hZ.aemeasurable
  have hsub_memLp : MemLp (fun ω ↦ max (a + Z ω) 0 - max a 0) 2 P :=
    hZ2.mono hsub_meas (ae_of_all P fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_max_add_sub_max_le a (Z ω))
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hadd := hsub_memLp.add (memLp_const (max a 0))
  have heq : ((fun ω ↦ max (a + Z ω) 0 - max a 0) + fun _ ↦ max a 0) =
      fun ω ↦ max (a + Z ω) 0 := by
    funext ω
    exact sub_add_cancel _ _
  rwa [heq] at hadd

private lemma le_integral_max_add_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {σ : ℝ} (hZ : HasLaw Z (gaussianReal 0 (σ ^ 2).toNNReal) P) (a : ℝ) :
    max a 0 ≤ ∫ ω, max (a + Z ω) 0 ∂P := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hZ1 : Integrable Z P := (hZ.memLp (memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl
  have hmax1 : Integrable (fun ω ↦ max (a + Z ω) 0) P :=
    (memLp_max_add_zero hZ a).integrable (by norm_num)
  have hmean : ∫ ω, Z ω ∂P = 0 := by rw [hZ.integral_eq, integral_id_gaussianReal]
  have hge_a : a ≤ ∫ ω, max (a + Z ω) 0 ∂P := by
    calc a = ∫ ω, (a + Z ω) ∂P := by
          rw [integral_add (integrable_const a) hZ1, integral_const, hmean]
          simp [measureReal_def]
      _ ≤ ∫ ω, max (a + Z ω) 0 ∂P :=
          integral_mono ((integrable_const a).add hZ1) hmax1 fun ω ↦ le_max_left _ _
  exact max_le hge_a (integral_nonneg fun _ ↦ le_max_right _ _)

private lemma variance_max_add_zero_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {σ : ℝ} (hZ : HasLaw Z (gaussianReal 0 (σ ^ 2).toNNReal) P) (a : ℝ) :
    Var[fun ω ↦ max (a + Z ω) 0; P] ≤ σ ^ 2 := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hZ2 : MemLp Z 2 P := hZ.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hY2 : MemLp (fun ω ↦ max (a + Z ω) 0) 2 P := memLp_max_add_zero hZ a
  have hsub2 : MemLp (fun ω ↦ max (a + Z ω) 0 - max a 0) 2 P := hY2.sub (memLp_const (max a 0))
  rw [← variance_sub_const hY2.aestronglyMeasurable (max a 0), variance_eq_sub hsub2]
  have hsq_le : ∫ ω, (max (a + Z ω) 0 - max a 0) ^ 2 ∂P ≤ ∫ ω, Z ω ^ 2 ∂P :=
    integral_mono hsub2.integrable_sq hZ2.integrable_sq fun ω ↦
      sq_le_sq.2 (by simpa only [Real.norm_eq_abs] using abs_max_add_sub_max_le a (Z ω))
  have hZ_sq : ∫ ω, Z ω ^ 2 ∂P = σ ^ 2 := by
    have hc := hZ.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    dsimp only [Function.comp_apply] at hc
    rw [hc, TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero,
      Real.coe_toNNReal _ (sq_nonneg σ)]
  simp only [Pi.pow_apply]
  linarith [sq_nonneg (∫ ω, (max (a + Z ω) 0 - max a 0) ∂P)]

private lemma le_integral_abs_add_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (hZ : HasLaw Z (gaussianReal 0 (σ ^ 2).toNNReal) P)
    (a : ℝ) :
    √(2 / Real.pi) * σ ≤ ∫ ω, |a + Z ω| ∂P := by
  have hcomp : ∫ ω, |a + Z ω| ∂P = ∫ x : ℝ, |a + x| ∂gaussianReal 0 (σ ^ 2).toNNReal :=
    hZ.integral_comp (f := fun x : ℝ ↦ |a + x|) (by fun_prop)
  have hneg_eq : ∫ x : ℝ, |a + x| ∂gaussianReal 0 (σ ^ 2).toNNReal =
      ∫ x : ℝ, |a - x| ∂gaussianReal 0 (σ ^ 2).toNNReal := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg]
    rw [integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sub_eq_add_neg])
  have hid1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hint_pos : Integrable (fun x : ℝ ↦ |a + x|) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    ((integrable_const a).add hid1).abs
  have hint_neg : Integrable (fun x : ℝ ↦ |a - x|) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    ((integrable_const a).sub hid1).abs
  have hint_abs : Integrable (fun x : ℝ ↦ 2 * |x|) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 (σ ^ 2).toNNReal).const_mul 2
  have hmono : ∫ x : ℝ, (2 * |x|) ∂gaussianReal 0 (σ ^ 2).toNNReal ≤
      ∫ x : ℝ, (|a + x| + |a - x|) ∂gaussianReal 0 (σ ^ 2).toNNReal := by
    refine integral_mono hint_abs (hint_pos.add hint_neg) fun x ↦ ?_
    calc 2 * |x| = |(a + x) - (a - x)| := by
          rw [show (a + x) - (a - x) = 2 * x by ring, abs_mul]; norm_num
      _ ≤ |a + x| + |a - x| := abs_sub _ _
  rw [integral_add hint_pos hint_neg, ← hneg_eq, ← two_mul, integral_const_mul,
    TauCeti.Probability.integral_abs_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ),
    show 2 * σ ^ 2 / Real.pi = (2 / Real.pi) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hσ] at hmono
  linarith [hcomp]

/-- Second-moment integrability, mean lower bound, and variance upper bound for the noisy Mainini
split mass `splitNegMass (μ + ε_μ) (ν + ε_ν)` under independent i.i.d. Gaussian grid noises. -/
theorem splitNegMass_sum_stats {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (μ ν : TorusGrid n → ℝ) {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hindep : IndepFun ε_μ ε_ν P)
    (hεμ : HasLaw ε_μ (iidGaussianGrid n σ) P)
    (hεν : HasLaw ε_ν (iidGaussianGrid n σ) P) :
    let T : Ω → ℝ := fun ω ↦ splitNegMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x)
    MemLp T 2 P ∧ splitNegMass μ ν ≤ ∫ ω, T ω ∂P ∧ Var[T; P] ≤ 2 * (n : ℝ) ^ 2 * σ ^ 2 := by
  intro T
  have _ : IsProbabilityMeasure P := hεμ.isProbabilityMeasure
  let Yν : TorusGrid n → Ω → ℝ := fun x ω ↦ max (ν x + ε_ν ω x) 0
  let Yμ : TorusGrid n → Ω → ℝ := fun x ω ↦ max (-μ x + -(ε_μ ω x)) 0
  have hYν_mem (x : TorusGrid n) : MemLp (Yν x) 2 P :=
    memLp_max_add_zero (HasLaw.eval_iidGaussianGrid hεν x) (ν x)
  have hnegεμ (x : TorusGrid n) :
      HasLaw (fun ω ↦ -(ε_μ ω x)) (gaussianReal 0 (σ ^ 2).toNNReal) P :=
    (⟨measurable_neg.aemeasurable, by rw [gaussianReal_map_neg, neg_zero]⟩ :
      HasLaw (fun r : ℝ ↦ -r) (gaussianReal 0 (σ ^ 2).toNNReal)
        (gaussianReal 0 (σ ^ 2).toNNReal)).comp (HasLaw.eval_iidGaussianGrid hεμ x)
  have hYμ_mem (x : TorusGrid n) : MemLp (Yμ x) 2 P := memLp_max_add_zero (hnegεμ x) (-μ x)
  have hT_eq : T = (∑ x : TorusGrid n, Yν x) + (∑ x : TorusGrid n, Yμ x) := by
    funext ω
    simp only [T, splitNegMass_def, Pi.add_apply, Finset.sum_apply, Yν, Yμ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring_nf
  have hSν_mem : MemLp (∑ x : TorusGrid n, Yν x) 2 P :=
    memLp_finsetSum' Finset.univ fun x _ ↦ hYν_mem x
  have hSμ_mem : MemLp (∑ x : TorusGrid n, Yμ x) 2 P :=
    memLp_finsetSum' Finset.univ fun x _ ↦ hYμ_mem x
  have hint_T : splitNegMass μ ν ≤ ∫ ω, T ω ∂P := by
    have hsum_int : ∫ ω, T ω ∂P =
        ∑ x : TorusGrid n, (∫ ω, Yν x ω ∂P + ∫ ω, Yμ x ω ∂P) := by
      rw [hT_eq]
      change ∫ ω, ((∑ x : TorusGrid n, Yν x) ω + (∑ x : TorusGrid n, Yμ x) ω) ∂P = _
      rw [integral_add (hSν_mem.integrable (by norm_num)) (hSμ_mem.integrable (by norm_num))]
      simp only [Finset.sum_apply]
      rw [integral_finsetSum Finset.univ fun x _ ↦ (hYν_mem x).integrable (by norm_num),
        integral_finsetSum Finset.univ fun x _ ↦ (hYμ_mem x).integrable (by norm_num),
        ← Finset.sum_add_distrib]
    rw [hsum_int, splitNegMass_def]
    refine Finset.sum_le_sum fun x _ ↦ add_le_add
      (le_integral_max_add_zero (HasLaw.eval_iidGaussianGrid hεν x) (ν x)) ?_
    simpa only [Yμ, neg_add_rev, add_comm (-ε_μ _ _)] using
      le_integral_max_add_zero (hnegεμ x) (-μ x)
  have hpair_ν :
      ((Finset.univ : Finset (TorusGrid n)) : Set (TorusGrid n)).Pairwise
        fun x y ↦ IndepFun (Yν x) (Yν y) P :=
    fun x _ y _ hxy ↦ (indepFun_eval_iidGaussianGrid hεν hxy).comp
      (φ := fun r ↦ max (ν x + r) 0) (ψ := fun r ↦ max (ν y + r) 0) (by fun_prop) (by fun_prop)
  have hpair_μ :
      ((Finset.univ : Finset (TorusGrid n)) : Set (TorusGrid n)).Pairwise
        fun x y ↦ IndepFun (Yμ x) (Yμ y) P :=
    fun x _ y _ hxy ↦ (indepFun_eval_iidGaussianGrid hεμ hxy).comp
      (φ := fun r ↦ max (-μ x + -r) 0) (ψ := fun r ↦ max (-μ y + -r) 0)
      (by fun_prop) (by fun_prop)
  have hind_sums : IndepFun (∑ x : TorusGrid n, Yν x) (∑ x : TorusGrid n, Yμ x) P := by
    have hcomp := hindep.symm.comp
      (φ := fun z : EuclideanSpace ℝ (TorusGrid n) ↦ ∑ x : TorusGrid n, max (ν x + z x) 0)
      (ψ := fun z : EuclideanSpace ℝ (TorusGrid n) ↦ ∑ x : TorusGrid n, max (-μ x + -z x) 0)
      (by fun_prop) (by fun_prop)
    have h1 : ((fun z : EuclideanSpace ℝ (TorusGrid n) ↦
        ∑ x : TorusGrid n, max (ν x + z x) 0) ∘ ε_ν) = ∑ x : TorusGrid n, Yν x := by
      funext ω; simp [Yν]
    have h2 : ((fun z : EuclideanSpace ℝ (TorusGrid n) ↦
        ∑ x : TorusGrid n, max (-μ x + -z x) 0) ∘ ε_μ) = ∑ x : TorusGrid n, Yμ x := by
      funext ω; simp [Yμ]
    rwa [h1, h2] at hcomp
  have hvar_T : Var[T; P] ≤ 2 * (n : ℝ) ^ 2 * σ ^ 2 := by
    rw [hT_eq, hind_sums.variance_add hSν_mem hSμ_mem,
      IndepFun.variance_sum (fun x _ ↦ hYν_mem x) hpair_ν,
      IndepFun.variance_sum (fun x _ ↦ hYμ_mem x) hpair_μ]
    have h1 : ∑ x : TorusGrid n, Var[Yν x; P] ≤ (n : ℝ) ^ 2 * σ ^ 2 :=
      (Finset.sum_le_sum fun x _ ↦ variance_max_add_zero_le
        (HasLaw.eval_iidGaussianGrid hεν x) (ν x)).trans_eq (by simp [fintype_card_torusGrid])
    have h2 : ∑ x : TorusGrid n, Var[Yμ x; P] ≤ (n : ℝ) ^ 2 * σ ^ 2 :=
      (Finset.sum_le_sum fun x _ ↦ variance_max_add_zero_le (hnegεμ x) (-μ x)).trans_eq
        (by simp [fintype_card_torusGrid])
    linarith
  exact ⟨hT_eq ▸ hSν_mem.add hSμ_mem, hint_T, hvar_T⟩

/-- Sharp expectation lower bound for the noisy Mainini split mass
`splitNegMass (μ + ε_μ) (ν + ε_ν)` under equal-sum signals and independent i.i.d. Gaussian grid
noises: `n ^ 2 * √(2 / π) * σ ≤ 𝔼[splitNegMass (μ + ε_μ) (ν + ε_ν)]`. -/
theorem integral_splitNegMass_ge {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 ≤ σ) {μ ν : TorusGrid n → ℝ}
    (hsum : ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x)
    {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hindep : IndepFun ε_μ ε_ν P)
    (hεμ : HasLaw ε_μ (iidGaussianGrid n σ) P)
    (hεν : HasLaw ε_ν (iidGaussianGrid n σ) P) :
    (n : ℝ) ^ 2 * √(2 / Real.pi) * σ ≤
      ∫ ω, splitNegMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x) ∂P := by
  have _ : IsProbabilityMeasure P := hεμ.isProbabilityMeasure
  let S : Ω → ℝ := fun ω ↦ splitPosMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x)
  let T : Ω → ℝ := fun ω ↦ splitNegMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x)
  let D : Ω → ℝ := fun ω ↦ S ω - T ω
  obtain ⟨hT_mem, _, _⟩ := splitNegMass_sum_stats μ ν hindep hεμ hεν
  have hD_law := hasLaw_total_mass_imbalance_iidGaussianGrid hsum hindep hεμ hεν
  have hD_mem : MemLp D 2 P := hD_law.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hS_mem : MemLp S 2 P := (show S = D + T from by funext ω; simp [D]) ▸ hD_mem.add hT_mem
  have hmean_eq : ∫ ω, S ω ∂P = ∫ ω, T ω ∂P := by
    have h0 : ∫ ω, D ω ∂P = 0 := by rw [hD_law.integral_eq, integral_id_gaussianReal]
    have h1 := integral_sub (hS_mem.integrable (by norm_num)) (hT_mem.integrable (by norm_num))
    change ∫ ω, D ω ∂P = ∫ ω, S ω ∂P - ∫ ω, T ω ∂P at h1
    linarith
  have hsum_ST : (fun ω ↦ S ω + T ω) = fun ω ↦
      ∑ x : TorusGrid n, (|μ x + ε_μ ω x| + |ν x + ε_ν ω x|) := by
    funext ω; exact splitPosMass_add_splitNegMass _ _
  have hint_μ (x : TorusGrid n) : Integrable (fun ω ↦ |μ x + ε_μ ω x|) P :=
    ((integrable_const (μ x)).add (((HasLaw.eval_iidGaussianGrid hεμ x).memLp
      (memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl)).abs
  have hint_ν (x : TorusGrid n) : Integrable (fun ω ↦ |ν x + ε_ν ω x|) P :=
    ((integrable_const (ν x)).add (((HasLaw.eval_iidGaussianGrid hεν x).memLp
      (memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl)).abs
  have hpt (x : TorusGrid n) :
      2 * √(2 / Real.pi) * σ ≤ ∫ ω, (|μ x + ε_μ ω x| + |ν x + ε_ν ω x|) ∂P := by
    rw [integral_add (hint_μ x) (hint_ν x)]
    linarith [le_integral_abs_add_gaussian hσ (HasLaw.eval_iidGaussianGrid hεμ x) (μ x),
      le_integral_abs_add_gaussian hσ (HasLaw.eval_iidGaussianGrid hεν x) (ν x)]
  have hint_x (x : TorusGrid n) :
      Integrable (fun ω ↦ |μ x + ε_μ ω x| + |ν x + ε_ν ω x|) P :=
    (hint_μ x).add (hint_ν x)
  have hmean_add : 2 * (n : ℝ) ^ 2 * √(2 / Real.pi) * σ ≤ ∫ ω, (S ω + T ω) ∂P := by
    rw [hsum_ST, integral_finsetSum Finset.univ fun x _ ↦ hint_x x]
    calc 2 * (n : ℝ) ^ 2 * √(2 / Real.pi) * σ
        = ∑ _x : TorusGrid n, (2 * √(2 / Real.pi) * σ) := by
          simp [fintype_card_torusGrid]; ring
      _ ≤ ∑ x : TorusGrid n, ∫ ω, (|μ x + ε_μ ω x| + |ν x + ε_ν ω x|) ∂P :=
          Finset.sum_le_sum fun x _ ↦ hpt x
  rw [integral_add (hS_mem.integrable (by norm_num)) (hT_mem.integrable (by norm_num)),
    hmean_eq] at hmean_add
  change (n : ℝ) ^ 2 * √(2 / Real.pi) * σ ≤ ∫ ω, T ω ∂P
  linarith

/-- Expectation lower bound for the noisy Mainini split mass `splitNegMass (μ + ε_μ) (ν + ε_ν)`
with constant `1 / √(2 * π)`, deduced from `integral_splitNegMass_ge` via
`1 / √(2 * π) ≤ √(2 / π)`. -/
theorem integral_splitNegMass_ge_div_sqrt_two_pi {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {σ : ℝ} (hσ : 0 ≤ σ) {μ ν : TorusGrid n → ℝ}
    (hsum : ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x)
    {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hindep : IndepFun ε_μ ε_ν P)
    (hεμ : HasLaw ε_μ (iidGaussianGrid n σ) P)
    (hεν : HasLaw ε_ν (iidGaussianGrid n σ) P) :
    (n : ℝ) ^ 2 * σ / √(2 * Real.pi) ≤
      ∫ ω, splitNegMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x) ∂P := by
  have hconst : (1 : ℝ) / √(2 * Real.pi) ≤ √(2 / Real.pi) := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity)), ← Real.sqrt_mul (by positivity)]
    have hmul : 2 / Real.pi * (2 * Real.pi) = 4 := by
      rw [div_mul_eq_mul_div, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring,
        mul_div_cancel_right₀ _ Real.pi_ne_zero]
    rw [hmul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hle : (n : ℝ) ^ 2 * σ / √(2 * Real.pi) ≤ (n : ℝ) ^ 2 * √(2 / Real.pi) * σ := by
    calc (n : ℝ) ^ 2 * σ / √(2 * Real.pi)
        = (n : ℝ) ^ 2 * σ * (1 / √(2 * Real.pi)) := by ring
      _ ≤ (n : ℝ) ^ 2 * σ * √(2 / Real.pi) :=
          mul_le_mul_of_nonneg_left hconst (by positivity)
      _ = (n : ℝ) ^ 2 * √(2 / Real.pi) * σ := by ring
  exact hle.trans (integral_splitNegMass_ge hσ hsum hindep hεμ hεν)

end GaussianGridNoise

end Papers.arxiv_2510_01015
