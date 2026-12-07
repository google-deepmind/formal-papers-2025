module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17054.ExplicitAndDiscrete.StiffRelaxation
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Explicit Dirac Reverse SDE Solution and Quadratic Wasserstein Convergence

Formalization in Lean 4 under standard Lean axioms of Section 4.2 (Simplified case: $\rho_0$
Dirac, Theorem 2, Eq. (4.12), Eq. (4.17)--Eq. (4.18)) of `reverse_diff.tex`:

1. Expected origin of a Dirac initial distribution (`ouExpectedOrigin_dirac`).
2. Integrating-factor construction of the explicit reverse SDE process (`ouReverseDiracNoise`,
   `ouReverseDiracProcess`) solving the reverse OU SDE for $\rho_0 = \delta_{x_0}$
   (`isMultiLocalItoProcess_ouReverseDiracCoord`, `hasLaw_ouReverseDiracNoise`,
   `hasLaw_ouReverseDiracProcess`).
3. The marginalized reverse law `ouReverseDiracLaw` starting from any initial distribution
   $q_0 \in \mathcal{P}_2(\mathbb{R}^d)$, its coupling representation
   (`ouReverseDiracLaw_eq_map_process`), exact preservation of `ouForwardMeasure (dirac x₀)`
   (`ouReverseDiracLaw_ouForwardMeasure_dirac`), explicit $W_2^2$ formula
   (`wassersteinEDist_sq_ouReverseDiracLaw_dirac`), and convergence $W_2(q(\cdot, s), \delta_{x_0})
   \to 0$ as $s \to T_*$ (`tendsto_wassersteinEDist_ouReverseDiracLaw`).

## Main declarations

* `Papers.arxiv_2501_17054.ouExpectedOrigin_dirac`,
  `Papers.arxiv_2501_17054.ouReverseDiracNoise`,
  `Papers.arxiv_2501_17054.ouReverseDiracProcess`,
  `Papers.arxiv_2501_17054.isMultiLocalItoProcess_ouReverseDiracCoord`,
  `Papers.arxiv_2501_17054.hasLaw_ouReverseDiracNoise`,
  `Papers.arxiv_2501_17054.hasLaw_ouReverseDiracProcess`.
* `Papers.arxiv_2501_17054.ouReverseDiracLaw`,
  `Papers.arxiv_2501_17054.ouReverseDiracLaw_eq_map_process`,
  `Papers.arxiv_2501_17054.ouReverseDiracLaw_ouForwardMeasure_dirac`,
  `Papers.arxiv_2501_17054.wassersteinEDist_sq_ouReverseDiracLaw_dirac`,
  `Papers.arxiv_2501_17054.tendsto_wassersteinEDist_ouReverseDiracLaw`.

## Source correspondence

`reverse_diff.tex`:
* Section 4.2 (Simplified case: $\rho_0$ Dirac):
  * Theorem 2 (Eq. (4.12)): `ouReverseDiracProcess`,
    `isMultiLocalItoProcess_ouReverseDiracCoord`, `hasLaw_ouReverseDiracNoise`,
    `hasLaw_ouReverseDiracProcess`.
  * Eq. (4.17)--Eq. (4.18): `ouReverseDiracLaw`,
    `wassersteinEDist_sq_ouReverseDiracLaw_dirac`, `tendsto_wassersteinEDist_ouReverseDiracLaw`.

## Formalization Notes

* Because `IsMultiLocalItoProcess` models processes defined globally on $[0, \infty)$ while the
  Dirac reverse drift $\mathrm{csch}(T_* - s)$ blows up at $s = T_*$, `ouReverseDiracProcess`
  smoothly clamps $T_* - s$ past an arbitrary horizon $T_1 < T_*$ via `smoothClampRem` (matching
  Eq. (4.12) on $[0, T_1]$ via `ouReverseDiracProcess_eq_of_le`), while `ouReverseDiracLaw` and
  $W_2$ convergence (`tendsto_wassersteinEDist_ouReverseDiracLaw`) hold over all of $[0, T_*]$.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 3. Explicit Dirac Reverse SDE Solution (Theorem 2) and $W_2$ Convergence -/

section DiracExplicitAndW2

/-- For $\mu_0 = \delta_{x_0}$, the conditional origin $\overline{\mathbf{x}}_0(x, t)$ equals
$x_0$ identically for all $t > 0$ and $x \in \mathbb{R}^d$. -/
theorem ouExpectedOrigin_dirac {d : ℕ} (x₀ : Euc(d)) {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    ouExpectedOrigin (Measure.dirac x₀) t x = x₀ := by
  have hpos : 0 < ouTransitionDensity t x₀ x := ouTransitionDensity_pos ht x₀ x
  rw [ouExpectedOrigin_apply, ouForwardDensity_apply, integral_dirac, integral_dirac, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- Brownian stochastic integral noise process
$$Z_s^{\mathrm{dirac}}(\omega) = \sqrt{2}\,\sinh(\theta(s))
\int_0^s \frac{\mathrm{d}B_r}{\sinh(\theta(r))}$$
(smoothly clamped beyond $T_1 < T_*$) entering Eq. (4.12). -/
def ouReverseDiracNoise {d : ℕ} (T_star : ℝ) (T₁ s : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) : Euc(d) :=
  WithLp.toLp 2 fun k : Fin d ↦
    Real.sqrt 2 * Real.sinh (smoothClampRem T_star (T₁ : ℝ) (s : ℝ)) *
      (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
        (fun r _ ↦ (Real.sinh (smoothClampRem T_star (T₁ : ℝ) (r : ℝ)))⁻¹) s ω

/-- Explicit solution process (Eq. (4.12)) for $\rho_0 = \delta_{x_0}$:
$$\cev{X}_s(\omega) = \frac{\sinh(T_* - s)}{\sinh T_*}\,y_0 + \frac{\sinh s}{\sinh T_*}\,x_0 +
Z_s^{\mathrm{dirac}}(\omega)$$
for $0 \le s \le T_1 < T_*$ (smoothly clamped via `smoothClampRem` beyond $T_1$). -/
def ouReverseDiracProcess {d : ℕ} (T_star : ℝ) (T₁ : ℝ≥0) (x₀ y₀ : Euc(d)) (s : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) : Euc(d) :=
  (Real.sinh (smoothClampRem T_star (T₁ : ℝ) (s : ℝ)) / Real.sinh T_star) • y₀ +
    (Real.sinh (T_star - smoothClampRem T_star (T₁ : ℝ) (s : ℝ)) / Real.sinh T_star) • x₀ +
    ouReverseDiracNoise T_star T₁ s ω

/-- Coordinate projection of `ouReverseDiracProcess`. -/
def ouReverseDiracCoord {d : ℕ} (T_star : ℝ) (T₁ : ℝ≥0) (x₀ y₀ : Euc(d)) (k : Fin d)
    (s : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : ℝ :=
  ouReverseDiracProcess T_star T₁ x₀ y₀ s ω k

/-- Explicit formula Eq. (4.12) on $0 \le s \le T_1 < T_*$. -/
theorem ouReverseDiracProcess_eq_of_le {d : ℕ} {T_star : ℝ} {T₁ s : ℝ≥0}
    (hT : (T₁ : ℝ) < T_star) (hs : s ≤ T₁) (x₀ y₀ : Euc(d)) (ω : MultiWienerSpace (Fin d)) :
    ouReverseDiracProcess T_star T₁ x₀ y₀ s ω =
      (Real.sinh (T_star - (s : ℝ)) / Real.sinh T_star) • y₀ +
        (Real.sinh (s : ℝ) / Real.sinh T_star) • x₀ +
        ouReverseDiracNoise T_star T₁ s ω := by
  have hθ := smoothClampRem_eq_sub hT (NNReal.coe_le_coe.mpr hs)
  rw [ouReverseDiracProcess, hθ, show T_star - (T_star - (s : ℝ)) = (s : ℝ) by ring]

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_ne_zero_of_pos {u : ℝ} (hu : 0 < u) : Real.sinh u ≠ 0 :=
  (sinh_pos_of_pos hu).ne'

private lemma sinh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  have hle : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **SDE verification for Theorem 2 (Eq. (4.12))**: each
coordinate of `ouReverseDiracProcess` is a multi-Brownian Itô process starting at `y₀ k` whose
drift on $0 \le s \le T_1 < T_*$ equals `(ouReverseDrift (Measure.dirac x₀) T_star s (X s ω)) k`
and whose diffusion matrix is $\sqrt{2}\,\mathrm{Id}$. -/
theorem isMultiLocalItoProcess_ouReverseDiracCoord {d : ℕ} {T_star : ℝ} (hT_pos : 0 < T_star)
    {T₁ : ℝ≥0} (hT : (T₁ : ℝ) < T_star) (x₀ y₀ : Euc(d)) (k : Fin d) :
    ∃ (a : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ)
      (b : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ),
      IsMultiLocalItoProcess (ouReverseDiracCoord T_star T₁ x₀ y₀ k) (fun _ ↦ y₀ k) a b ∧
      (∀ s ≤ T₁, ∀ ω,
        a s ω =
          ouReverseDrift (Measure.dirac x₀) T_star (s : ℝ)
            (ouReverseDiracProcess T_star T₁ x₀ y₀ s ω) k) ∧
      (∀ j : Fin d, ∀ s : ℝ≥0, ∀ ω, b j s ω = if j = k then Real.sqrt 2 else 0) := by
  classical
  let θ : ℝ → ℝ := smoothClampRem T_star (T₁ : ℝ)
  let θ' : ℝ → ℝ := smoothClampRemDeriv T_star (T₁ : ℝ)
  have hθ_pos : ∀ r, 0 < θ r := fun r ↦ lt_of_lt_of_le (half_pos (sub_pos.mpr hT))
    (smoothClampRem_ge hT r)
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun r ↦
    (hasDerivAt_smoothClampRem T_star (T₁ : ℝ) r).continuousAt
  have hθ'_cont : Continuous θ' := continuous_smoothClampRemDeriv T_star (T₁ : ℝ)
  have hsh_pos : ∀ r, 0 < Real.sinh (θ r) := fun r ↦ sinh_pos_of_pos (hθ_pos r)
  have hsh_T : Real.sinh T_star ≠ 0 := sinh_ne_zero_of_pos hT_pos
  have hg_cont : Continuous fun r : ℝ≥0 ↦ (Real.sinh (θ (r : ℝ)))⁻¹ :=
    (Real.continuous_sinh.comp (hθ_cont.comp NNReal.continuous_coe)).inv₀
      fun r ↦ (hsh_pos (r : ℝ)).ne'
  have hI_int := isMultiLocalItoProcess_itoIntegral_det k (κ := Fin d) hg_cont
  have hφ_deriv : ∀ r,
      HasDerivAt (fun x ↦ Real.sqrt 2 * Real.sinh (θ x))
        (Real.sqrt 2 * (Real.cosh (θ r) * θ' r)) r := fun r ↦ by
    have hs := (Real.hasDerivAt_sinh (θ r)).comp r (hasDerivAt_smoothClampRem T_star (T₁ : ℝ) r)
    exact hs.const_mul (Real.sqrt 2)
  have hφ'_cont : Continuous fun r ↦ Real.sqrt 2 * (Real.cosh (θ r) * θ' r) :=
    continuous_const.mul ((Real.continuous_cosh.comp hθ_cont).mul hθ'_cont)
  have hZ_proc := isMultiLocalItoProcess_det_mul hI_int
    (fun r ↦ Real.sqrt 2 * Real.sinh (θ r))
    (fun r ↦ Real.sqrt 2 * (Real.cosh (θ r) * θ' r)) hφ_deriv hφ'_cont
  let ψ : ℝ → ℝ := fun r ↦
    (Real.sinh (θ r) / Real.sinh T_star) * y₀ k +
      (Real.sinh (T_star - θ r) / Real.sinh T_star) * x₀ k
  let ψ' : ℝ → ℝ := fun r ↦
    ((Real.cosh (θ r) * θ' r) / Real.sinh T_star) * y₀ k +
      ((Real.cosh (T_star - θ r) * (-θ' r)) / Real.sinh T_star) * x₀ k
  have hψ_deriv : ∀ r, HasDerivAt ψ (ψ' r) r := fun r ↦ by
    have hθr := hasDerivAt_smoothClampRem T_star (T₁ : ℝ) r
    have h1 := (((Real.hasDerivAt_sinh (θ r)).comp r hθr).div_const (Real.sinh T_star)).mul_const
      (y₀ k)
    have hsub : HasDerivAt (fun x ↦ T_star - θ x) (-θ' r) r := by
      simpa using (hasDerivAt_const r T_star).fun_sub hθr
    have h2 := (((Real.hasDerivAt_sinh (T_star - θ r)).comp r hsub).div_const
      (Real.sinh T_star)).mul_const (x₀ k)
    exact h1.add h2
  have hψ'_cont : Continuous ψ' :=
    ((((Real.continuous_cosh.comp hθ_cont).mul hθ'_cont).div_const _).mul continuous_const).add
      ((((Real.continuous_cosh.comp (continuous_const.sub hθ_cont)).mul hθ'_cont.neg).div_const
        _).mul continuous_const)
  have hdet_proc : IsMultiLocalItoProcess (κ := Fin d) (fun s _ ↦ ψ (s : ℝ)) (fun _ ↦ ψ 0)
      (fun s _ ↦ ψ' (s : ℝ)) (fun _ _ _ ↦ 0) :=
    .of_isBoundedMultiItoProcess (isBoundedMultiItoProcess_deterministic ψ ψ' hψ_deriv hψ'_cont)
  have hsum := hdet_proc.add hZ_proc
  have hψ0 : ψ 0 = y₀ k := by
    have h0 := smoothClampRem_eq_sub hT T₁.coe_nonneg
    dsimp only [ψ, θ]
    rw [h0, sub_zero, sub_self, Real.sinh_zero, zero_div, zero_mul, add_zero, div_self hsh_T,
      one_mul]
  let X : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := ouReverseDiracCoord T_star T₁ x₀ y₀ k
  let a : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun s ω ↦
    ψ' (s : ℝ) + ((Real.cosh (θ (s : ℝ)) * θ' (s : ℝ)) / Real.sinh (θ (s : ℝ))) *
      (X s ω - ψ (s : ℝ))
  let b : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun j _ _ ↦
    if j = k then Real.sqrt 2 else 0
  have hX_eq : X = fun (s : ℝ≥0) ω ↦ ψ (s : ℝ) + Real.sqrt 2 * Real.sinh (θ (s : ℝ)) *
      (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
        (fun r _ ↦ (Real.sinh (θ (r : ℝ)))⁻¹) s ω := by
    ext s ω
    simp [X, ouReverseDiracCoord, ouReverseDiracProcess, ouReverseDiracNoise, ψ, θ,
      mul_assoc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hX_pred : IsStronglyPredictable (multiWienerFiltration (Fin d)) X := by
    rw [hX_eq]; exact hsum.isStronglyPredictable_X
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun r ↦ (hψ_deriv r).continuousAt
  have ha_pred : IsStronglyPredictable (multiWienerFiltration (Fin d)) a :=
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hψ'_cont.comp NNReal.continuous_coe)).add <|
      (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ (((Real.continuous_cosh.comp hθ_cont).mul hθ'_cont).div
          (Real.continuous_sinh.comp hθ_cont) (fun r ↦ (hsh_pos r).ne')).comp
          NNReal.continuous_coe)).mul <|
        hX_pred.sub (StronglyAdapted.isStronglyPredictable_of_continuous
          (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hψ_cont.comp NNReal.continuous_coe))
  have hb_pred : ∀ j : Fin d, IsStronglyPredictable (multiWienerFiltration (Fin d)) (b j) :=
    fun j ↦ stronglyMeasurable_const
  refine ⟨a, b, hsum.congr_ae hX_pred ha_pred hb_pred ?_ ?_ ?_ ?_, ?_, fun j s ω ↦ rfl⟩
  · filter_upwards with ω s
    change ψ (s : ℝ) + Real.sqrt 2 * Real.sinh (θ (s : ℝ)) * _ = X s ω
    rw [hX_eq]
  · filter_upwards with ω
    simp only [Pi.add_apply, mul_zero, add_zero, hψ0]
  · intro t
    filter_upwards with ω
    refine .of_forall fun s ↦ ?_
    simp only [Pi.add_apply, mul_zero, a]
    have hs_ne : Real.sinh (θ (s : ℝ)) ≠ 0 := (hsh_pos _).ne'
    have hX_s : X s ω - ψ (s : ℝ) = Real.sqrt 2 * Real.sinh (θ (s : ℝ)) *
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
          (fun r _ ↦ (Real.sinh (θ (r : ℝ)))⁻¹) s ω := by
      rw [hX_eq]; ring
    rw [hX_s]
    field_simp [hs_ne]
    ring
  · intro j t
    filter_upwards with ω
    refine .of_forall fun s ↦ ?_
    simp only [zero_add, b]
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte]
      have hs_ne : Real.sinh (θ (s : ℝ)) ≠ 0 := (hsh_pos _).ne'
      field_simp [hs_ne]
    · simp [hjk]
  · intro s hs ω
    have hs_le : (s : ℝ) ≤ (T₁ : ℝ) := NNReal.coe_le_coe.mpr hs
    have hs_lt : (s : ℝ) < T_star := lt_of_le_of_lt hs_le hT
    have ht_pos : 0 < T_star - (s : ℝ) := sub_pos.mpr hs_lt
    have hθs : θ (s : ℝ) = T_star - (s : ℝ) := smoothClampRem_eq_sub hT hs_le
    have hθ's : θ' (s : ℝ) = -1 := smoothClampRemDeriv_eq_neg_one hT hs_le
    rw [ouReverseDrift_eq_tanh_half_csch (Measure.dirac x₀) hs_lt,
      ouExpectedOrigin_dirac x₀ ht_pos]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    change a s ω =
      (-Real.tanh ((T_star - (s : ℝ)) / 2)) * X s ω +
        (Real.sinh (T_star - (s : ℝ)))⁻¹ * (x₀ k - X s ω)
    have h_alg :
        (-Real.tanh ((T_star - (s : ℝ)) / 2)) * X s ω +
          (Real.sinh (T_star - (s : ℝ)))⁻¹ * (x₀ k - X s ω) =
          -(Real.cosh (T_star - (s : ℝ)) / Real.sinh (T_star - (s : ℝ))) * X s ω +
            (Real.sinh (T_star - (s : ℝ)))⁻¹ * x₀ k := by
      set u : ℝ := T_star - (s : ℝ)
      have hsh_u : Real.sinh u ≠ 0 := (sinh_pos_of_pos ht_pos).ne'
      have hth_eq : Real.tanh (u / 2) = (Real.cosh u - 1) / Real.sinh u := by
        rw [Real.tanh_eq_sinh_div_cosh]
        have he1 : Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by
          have h := Real.cosh_two_mul (u / 2)
          have hsq := Real.cosh_sq (u / 2)
          rw [show 2 * (u / 2) = u by ring] at h
          linarith
        have he2 : Real.sinh u = 2 * Real.sinh (u / 2) * Real.cosh (u / 2) := by
          simpa [show 2 * (u / 2) = u by ring] using Real.sinh_two_mul (u / 2)
        have hch2 : Real.cosh (u / 2) ≠ 0 := (Real.cosh_pos _).ne'
        rw [he1, he2]
        field_simp [hch2]
      rw [hth_eq]
      field_simp [hsh_u]
      ring
    rw [h_alg]
    dsimp only [a, ψ, ψ']
    rw [hθs, hθ's]
    have hsh_u : Real.sinh (T_star - (s : ℝ)) ≠ 0 := (sinh_pos_of_pos ht_pos).ne'
    have h_add :
        Real.sinh (T_star - (s : ℝ)) * Real.cosh (T_star - (T_star - (s : ℝ))) +
          Real.cosh (T_star - (s : ℝ)) * Real.sinh (T_star - (T_star - (s : ℝ))) =
          Real.sinh T_star := by
      rw [← Real.sinh_add]
      congr 1
      ring
    field_simp [hsh_u, hsh_T]
    linear_combination x₀ k * h_add

/-- Exact Gaussian law of `ouReverseDiracNoise T_star T₁ s` for $0 \le s \le T_1 < T_*$:
$$Z_s^{\mathrm{dirac}} \sim \mathcal{N}\!\left(0,\;
2\sinh(T_* - s)\frac{\sinh s}{\sinh T_*}\,\mathrm{Id}\right).$$ -/
theorem hasLaw_ouReverseDiracNoise {d : ℕ} {T_star : ℝ} (hT_pos : 0 < T_star)
    {T₁ s : ℝ≥0} (hT : (T₁ : ℝ) < T_star) (hs : s ≤ T₁) :
    HasLaw (ouReverseDiracNoise (d := d) T_star T₁ s)
      (multivariateGaussian 0
        ((2 * Real.sinh (T_star - (s : ℝ)) * Real.sinh (s : ℝ) / Real.sinh T_star) •
          (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multiWienerMeasure (Fin d)) := by
  let θ : ℝ → ℝ := smoothClampRem T_star (T₁ : ℝ)
  have hθ_pos : ∀ r, 0 < θ r := fun r ↦ lt_of_lt_of_le (half_pos (sub_pos.mpr hT))
    (smoothClampRem_ge hT r)
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun r ↦
    (hasDerivAt_smoothClampRem T_star (T₁ : ℝ) r).continuousAt
  have hsh_pos : ∀ r, 0 < Real.sinh (θ r) := fun r ↦ sinh_pos_of_pos (hθ_pos r)
  have hI_law := hasLaw_itoIntegral_iso_vec (d := d) (fun r ↦ (Real.sinh (θ r))⁻¹)
    ((Real.continuous_sinh.comp hθ_cont).inv₀ fun r ↦ (hsh_pos r).ne') s
  have hsh_s_pos : 0 < Real.sinh (T_star - (s : ℝ)) :=
    sinh_pos_of_pos (by linarith [NNReal.coe_le_coe.mpr hs])
  have hsh_T_pos : 0 < Real.sinh T_star := sinh_pos_of_pos hT_pos
  have hint_eq : ∫ r in (0 : ℝ)..(s : ℝ), ((Real.sinh (θ r))⁻¹) ^ 2 =
      Real.sinh (s : ℝ) / (Real.sinh (T_star - (s : ℝ)) * Real.sinh T_star) := by
    have hcon : EqOn (fun r ↦ ((Real.sinh (θ r))⁻¹) ^ 2)
        (fun r ↦ (Real.sinh (T_star - r))⁻¹ ^ 2) (Set.uIcc 0 (s : ℝ)) := fun r hr ↦ by
      dsimp only
      rw [Set.uIcc_of_le s.coe_nonneg] at hr
      rw [show θ r = T_star - r from
        smoothClampRem_eq_sub hT (hr.2.trans (NNReal.coe_le_coe.mpr hs))]
    rw [intervalIntegral.integral_congr hcon]
    let F : ℝ → ℝ := fun r ↦ Real.cosh (T_star - r) / Real.sinh (T_star - r)
    have hF : ∀ r ∈ Set.uIcc 0 (s : ℝ), HasDerivAt F ((Real.sinh (T_star - r))⁻¹ ^ 2) r :=
      fun r hr ↦ by
        rw [Set.uIcc_of_le s.coe_nonneg] at hr
        have hsub : 0 < T_star - r := by linarith [hr.2, NNReal.coe_le_coe.mpr hs]
        have hsh_r : Real.sinh (T_star - r) ≠ 0 := (sinh_pos_of_pos hsub).ne'
        have h1 : HasDerivAt (fun x ↦ T_star - x) (-1) r := by
          simpa using (hasDerivAt_const r T_star).fun_sub (hasDerivAt_id r)
        have hc := (Real.hasDerivAt_cosh (T_star - r)).comp r h1
        have hs' := (Real.hasDerivAt_sinh (T_star - r)).comp r h1
        refine (hc.div hs' hsh_r).congr_deriv ?_
        dsimp only [Function.comp_apply]
        have hch2 := Real.cosh_sq_sub_sinh_sq (T_star - r)
        field_simp [hsh_r]
        linarith
    have hcont : ContinuousOn (fun r ↦ (Real.sinh (T_star - r))⁻¹ ^ 2) (Set.uIcc 0 (s : ℝ)) := by
      rw [Set.uIcc_of_le s.coe_nonneg]
      exact ContinuousOn.pow (ContinuousOn.inv₀
        (Real.continuous_sinh.comp (continuous_const.sub continuous_id)).continuousOn
        fun r hr ↦ by
          change Real.sinh (T_star - r) ≠ 0
          exact (sinh_pos_of_pos (by linarith [hr.2, NNReal.coe_le_coe.mpr hs])).ne') 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    dsimp only [F]
    rw [sub_zero]
    have h_sub_id : Real.cosh (T_star - (s : ℝ)) * Real.sinh T_star -
        Real.sinh (T_star - (s : ℝ)) * Real.cosh T_star = Real.sinh (s : ℝ) := by
      rw [mul_comm (Real.cosh (T_star - (s : ℝ))) (Real.sinh T_star),
        mul_comm (Real.sinh (T_star - (s : ℝ))) (Real.cosh T_star), ← Real.sinh_sub]
      congr 1
      ring
    field_simp [hsh_s_pos.ne', hsh_T_pos.ne']
    exact h_sub_id
  have hθs : θ (s : ℝ) = T_star - (s : ℝ) :=
    smoothClampRem_eq_sub hT (NNReal.coe_le_coe.mpr hs)
  let c : ℝ := Real.sqrt 2 * Real.sinh (T_star - (s : ℝ))
  have hnoise_eq : ouReverseDiracNoise (d := d) T_star T₁ s = fun ω ↦ 0 + c •
      (WithLp.toLp 2 fun k : Fin d ↦
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
          (fun r _ ↦ (Real.sinh (θ (r : ℝ)))⁻¹) s ω) := by
    ext ω k
    simp only [ouReverseDiracNoise, c, θ, PiLp.smul_apply, zero_add, smul_eq_mul, hθs]
  have hS_psd : ((∫ r in (0 : ℝ)..(s : ℝ), ((Real.sinh (θ r))⁻¹) ^ 2) •
      (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    rw [hint_eq]
    have hnn : 0 ≤ Real.sinh (s : ℝ) / (Real.sinh (T_star - (s : ℝ)) * Real.sinh T_star) :=
      div_nonneg (sinh_nonneg_of_nonneg s.coe_nonneg)
        (mul_nonneg hsh_s_pos.le hsh_T_pos.le)
    exact Matrix.PosSemidef.one.smul hnn
  have hmap := map_add_smul_multivariateGaussian (0 : Euc(d)) hS_psd (0 : Euc(d)) c
  have hcomp : HasLaw (ouReverseDiracNoise (d := d) T_star T₁ s)
      ((multivariateGaussian (0 : Euc(d))
        ((∫ r in (0 : ℝ)..(s : ℝ), ((Real.sinh (θ r))⁻¹) ^ 2) •
          (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun z ↦ 0 + c • z))
      (multiWienerMeasure (Fin d)) := by
    rw [hnoise_eq]
    exact (hasLaw_map (measurable_const.add (measurable_const_smul c)).aemeasurable).fun_comp hI_law
  rw [hmap, zero_add, smul_zero, smul_smul, hint_eq] at hcomp
  have hcov_eq : c ^ 2 * (Real.sinh (s : ℝ) / (Real.sinh (T_star - (s : ℝ)) * Real.sinh T_star)) =
      2 * Real.sinh (T_star - (s : ℝ)) * Real.sinh (s : ℝ) / Real.sinh T_star := by
    dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hsh_s_pos.ne', hsh_T_pos.ne']
  rwa [hcov_eq] at hcomp

/-- **Theorem 2 (Eq. (4.12))** (deterministic starting point):
for $0 \le s \le T_1 < T_*$,
$$\cev{X}_s \sim \mathcal{N}\!\left(\frac{\sinh(T_* - s)}{\sinh T_*}\,y_0 +
\frac{\sinh s}{\sinh T_*}\,x_0,\; 2\sinh(T_* - s)\frac{\sinh s}{\sinh T_*}\,\mathrm{Id}\right).$$
-/
theorem hasLaw_ouReverseDiracProcess {d : ℕ} {T_star : ℝ} (hT_pos : 0 < T_star)
    {T₁ s : ℝ≥0} (hT : (T₁ : ℝ) < T_star) (hs : s ≤ T₁) (x₀ y₀ : Euc(d)) :
    HasLaw (ouReverseDiracProcess T_star T₁ x₀ y₀ s)
      (multivariateGaussian
        ((Real.sinh (T_star - (s : ℝ)) / Real.sinh T_star) • y₀ +
          (Real.sinh (s : ℝ) / Real.sinh T_star) • x₀)
        ((2 * Real.sinh (T_star - (s : ℝ)) * Real.sinh (s : ℝ) / Real.sinh T_star) •
          (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multiWienerMeasure (Fin d)) := by
  let m : Euc(d) :=
    (Real.sinh (T_star - (s : ℝ)) / Real.sinh T_star) • y₀ +
      (Real.sinh (s : ℝ) / Real.sinh T_star) • x₀
  let v : ℝ := 2 * Real.sinh (T_star - (s : ℝ)) * Real.sinh (s : ℝ) / Real.sinh T_star
  have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sinh_nonneg_of_nonneg (by linarith [NNReal.coe_le_coe.mpr hs])))
    (sinh_nonneg_of_nonneg s.coe_nonneg)) (sinh_pos_of_pos hT_pos).le
  have hS_psd : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hv_nn
  have hmap := map_add_smul_multivariateGaussian (0 : Euc(d)) hS_psd m 1
  simp only [one_smul, smul_zero, add_zero, one_pow] at hmap
  have hproc_eq : ouReverseDiracProcess T_star T₁ x₀ y₀ s =
      fun ω ↦ m + ouReverseDiracNoise T_star T₁ s ω := by
    funext ω; exact ouReverseDiracProcess_eq_of_le hT hs x₀ y₀ ω
  rw [hproc_eq]
  change HasLaw (fun ω ↦ m + ouReverseDiracNoise T_star T₁ s ω) _ _
  rw [← hmap]
  exact (hasLaw_map (measurable_const.add measurable_id).aemeasurable).fun_comp
    (hasLaw_ouReverseDiracNoise hT_pos hT hs)

/-- Marginal distribution $q(\cdot, s)$ of `ouReverseDiracProcess` at time $s \in [0, T_*]$ when the
reverse process starts at random $Y_0 \sim q_0$ independent of the driving Brownian motion. -/
def ouReverseDiracLaw {d : ℕ} (q₀ : Measure (Euc(d))) (T_star : ℝ) (x₀ : Euc(d))
    (s : ℝ) : Measure (Euc(d)) :=
  (q₀.prod (stdGaussian (Euc(d)))).map fun p ↦
    (Real.sinh (T_star - s) / Real.sinh T_star) • p.1 +
      (Real.sinh s / Real.sinh T_star) • x₀ +
      Real.sqrt (2 * Real.sinh (T_star - s) * Real.sinh s / Real.sinh T_star) • p.2

/-- For every probability law `q₀`, `ouReverseDiracLaw q₀ T_star x₀ s` is a probability measure. -/
instance isProbabilityMeasure_ouReverseDiracLaw {d : ℕ} (q₀ : Measure (Euc(d)))
    [IsProbabilityMeasure q₀] (T_star : ℝ) (x₀ : Euc(d)) (s : ℝ) :
    IsProbabilityMeasure (ouReverseDiracLaw q₀ T_star x₀ s) :=
  ⟨by rw [ouReverseDiracLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- `ouReverseDiracLaw q₀ T_star x₀ s` equals the pushforward of `q₀.prod (multiWienerMeasure _)`
under `ouReverseDiracProcess` for all $0 \le s \le T_1 < T_*$. -/
theorem ouReverseDiracLaw_eq_map_process {d : ℕ} (q₀ : Measure (Euc(d)))
    {T_star : ℝ} (hT_pos : 0 < T_star) {T₁ s : ℝ≥0}
    (hT : (T₁ : ℝ) < T_star) (hs : s ≤ T₁) (x₀ : Euc(d)) :
    ouReverseDiracLaw q₀ T_star x₀ (s : ℝ) =
      (q₀.prod (multiWienerMeasure (Fin d))).map
        (fun p ↦ ouReverseDiracProcess T_star T₁ x₀ p.1 s p.2) := by
  let a : ℝ := Real.sinh (T_star - (s : ℝ)) / Real.sinh T_star
  let b : Euc(d) := (Real.sinh (s : ℝ) / Real.sinh T_star) • x₀
  let v : ℝ := 2 * Real.sinh (T_star - (s : ℝ)) * Real.sinh (s : ℝ) / Real.sinh T_star
  have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sinh_nonneg_of_nonneg (by linarith [NNReal.coe_le_coe.mpr hs])))
    (sinh_nonneg_of_nonneg s.coe_nonneg)) (sinh_pos_of_pos hT_pos).le
  have hlaw_std : (stdGaussian (Euc(d))).map (fun z : Euc(d) ↦ Real.sqrt v • z) =
      multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have h1 : (stdGaussian (Euc(d))) = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp [multivariateGaussian]
    have hmap := map_add_smul_multivariateGaussian (0 : Euc(d)) Matrix.PosSemidef.one (0 : Euc(d))
      (Real.sqrt v)
    simp only [zero_add, smul_zero, Real.sq_sqrt hv_nn] at hmap
    rwa [h1]
  have hnoise_law := (hasLaw_ouReverseDiracNoise (d := d) hT_pos hT hs).map_eq
  have hmeas_noise : Measurable (ouReverseDiracNoise (d := d) T_star T₁ s) := by
    unfold ouReverseDiracNoise
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (.of_eval fun k ↦ ?_)
    refine measurable_const.mul ?_
    let g : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ :=
      fun r _ ↦ (Real.sinh (smoothClampRem T_star (T₁ : ℝ) (r : ℝ)))⁻¹
    have hg_cont : Continuous fun r : ℝ≥0 ↦ g r default :=
      (Real.continuous_sinh.comp ((continuous_iff_continuousAt.mpr fun r ↦
        (hasDerivAt_smoothClampRem T_star (T₁ : ℝ) r).continuousAt).comp
        NNReal.continuous_coe)).inv₀ fun r ↦
          (sinh_pos_of_pos (lt_of_lt_of_le (half_pos (sub_pos.mpr hT))
            (smoothClampRem_ge hT (r : ℝ)))).ne'
    have hg_pred : IsStronglyPredictable (multiWienerFiltration (Fin d)) g :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ hg_cont)
    have hg_bi : BrownianIntegrable (multiWienerFiltration (Fin d)) (multiWienerMeasure (Fin d))
        g := brownianIntegrable_of_local_bound hg_pred fun T ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg_cont.continuousOn (s := Set.Icc 0 T))
      exact ⟨M, fun r hr _ ↦ by simpa only [Real.norm_eq_abs] using hM r ⟨zero_le, hr⟩⟩
    exact (((isFilteredPreBrownianReal_multiWienerCoord k).isStronglyPredictable_itoIntegral
      (.of_forall (continuous_multiWienerCoord k)) hg_bi).stronglyAdapted s |>.mono
        ((multiWienerFiltration (Fin d)).le s)).measurable
  have hprod_eq :
      (q₀.prod (stdGaussian (Euc(d)))).map (fun p ↦ (p.1, Real.sqrt v • p.2)) =
        (q₀.prod (multiWienerMeasure (Fin d))).map
          (fun p ↦ (p.1, ouReverseDiracNoise T_star T₁ s p.2)) := by
    have hmeas1 : Measurable (fun z : Euc(d) ↦ Real.sqrt v • z) := measurable_const_smul _
    change (q₀.prod (stdGaussian (Euc(d)))).map (Prod.map id fun z : Euc(d) ↦ Real.sqrt v • z) =
      (q₀.prod (multiWienerMeasure (Fin d))).map (Prod.map id (ouReverseDiracNoise T_star T₁ s))
    rw [← Measure.map_prod_map q₀ (stdGaussian (Euc(d))) measurable_id hmeas1,
      ← Measure.map_prod_map q₀ (multiWienerMeasure (Fin d)) measurable_id hmeas_noise,
      Measure.map_id, hlaw_std, hnoise_law]
  let f : Euc(d) × Euc(d) → Euc(d) := fun p ↦ a • p.1 + b + p.2
  have hf : Measurable f := by fun_prop
  have h1 : ouReverseDiracLaw q₀ T_star x₀ (s : ℝ) =
      ((q₀.prod (stdGaussian (Euc(d)))).map (fun p ↦ (p.1, Real.sqrt v • p.2))).map f :=
    (Measure.map_map hf (measurable_fst.prodMk ((measurable_const_smul (Real.sqrt v)).comp
      measurable_snd))).symm
  have h2_comp :
      (fun p : Euc(d) × MultiWienerSpace (Fin d) ↦
          ouReverseDiracProcess T_star T₁ x₀ p.1 s p.2) =
        f ∘ (fun p ↦ (p.1, ouReverseDiracNoise T_star T₁ s p.2)) := by
    funext p; exact ouReverseDiracProcess_eq_of_le hT hs x₀ p.1 p.2
  have h2 : (q₀.prod (multiWienerMeasure (Fin d))).map
      (fun p ↦ ouReverseDiracProcess T_star T₁ x₀ p.1 s p.2) =
      ((q₀.prod (multiWienerMeasure (Fin d))).map
        (fun p ↦ (p.1, ouReverseDiracNoise T_star T₁ s p.2))).map f := by
    rw [h2_comp]
    exact (Measure.map_map hf (measurable_fst.prodMk (hmeas_noise.comp measurable_snd))).symm
  rw [h1, hprod_eq, ← h2]

private lemma integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ ε : Euc(d), ‖ε‖ ^ 2 ∂(stdGaussian (Euc(d))) = (d : ℝ) := by
  have hint : ∀ k : Fin d, Integrable (fun ε : Euc(d) ↦ (ε k) ^ 2) (stdGaussian (Euc(d))) :=
    fun k ↦ by
      have heq : (fun ε : Euc(d) ↦ (ε k) ^ 2) =
          fun ε ↦ ⟪EuclideanSpace.single k (1 : ℝ), ε⟫ ^ 2 := by
        ext ε; simp [EuclideanSpace.inner_single_left]
      rw [heq]
      exact (memLp_inner_stdGaussian _ 2 (by simp)).integrable_sq
  have hnorm_sq : (fun ε : Euc(d) ↦ ‖ε‖ ^ 2) = fun ε ↦ ∑ k : Fin d, (ε k) ^ 2 := by
    ext ε; simp [EuclideanSpace.norm_sq_eq]
  rw [hnorm_sq, integral_finsetSum Finset.univ (fun k _ ↦ hint k)]
  have hterm : ∀ k : Fin d, ∫ ε : Euc(d), (ε k) ^ 2 ∂(stdGaussian (Euc(d))) = 1 := fun k ↦ by
    have heq : (fun ε : Euc(d) ↦ (ε k) ^ 2) =
        fun ε ↦ ⟪EuclideanSpace.single k (1 : ℝ), ε⟫ ^ 2 := by
      ext ε; simp [EuclideanSpace.inner_single_left]
    rw [heq, integral_sq_inner_stdGaussian]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Exact time-reversal preservation for $\rho_0 = \delta_{x_0}$: when $Y_0 \sim \rho(\cdot, T_*)
= \mathcal{N}(\mathrm{e}^{-T_*} x_0, (1 - \mathrm{e}^{-2T_*})\mathrm{Id})$, the marginalized law
`ouReverseDiracLaw` at time $s \in [0, T_*]$ equals
`ouForwardMeasure (Measure.dirac x₀) (T_star - s)`. -/
theorem ouReverseDiracLaw_ouForwardMeasure_dirac {d : ℕ} (x₀ : Euc(d)) {T_star s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s < T_star) :
    ouReverseDiracLaw (ouForwardMeasure (Measure.dirac x₀) T_star) T_star x₀ s =
      ouForwardMeasure (Measure.dirac x₀) (T_star - s) := by
  have hT_pos : 0 < T_star := lt_of_le_of_lt hs0 hsT
  have ht_pos : 0 < T_star - s := sub_pos.mpr hsT
  have hfwd_T : ouForwardMeasure (Measure.dirac x₀) T_star =
      multivariateGaussian (Real.exp (-T_star) • x₀)
        (ouVariance T_star • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [ouForwardMeasure_def, Measure.dirac_bind (ouTransitionKernel T_star).measurable,
      ouTransitionKernel_of_nonneg hT_pos.le,
      ouEuclideanKernelMeasure_eq_multivariateGaussian hT_pos.le x₀]
  have hfwd_t : ouForwardMeasure (Measure.dirac x₀) (T_star - s) =
      multivariateGaussian (Real.exp (-(T_star - s)) • x₀)
        (ouVariance (T_star - s) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [ouForwardMeasure_def, Measure.dirac_bind (ouTransitionKernel (T_star - s)).measurable,
      ouTransitionKernel_of_nonneg ht_pos.le,
      ouEuclideanKernelMeasure_eq_multivariateGaussian ht_pos.le x₀]
  rw [hfwd_T, hfwd_t]
  let a : ℝ := Real.sinh (T_star - s) / Real.sinh T_star
  let b : Euc(d) := (Real.sinh s / Real.sinh T_star) • x₀
  let v : ℝ := 2 * Real.sinh (T_star - s) * Real.sinh s / Real.sinh T_star
  have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sinh_nonneg_of_nonneg ht_pos.le)) (sinh_nonneg_of_nonneg hs0))
    (sinh_pos_of_pos hT_pos).le
  have hS1_psd : (ouVariance T_star • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (ouVariance_pos hT_pos).le
  have hS2_psd : (ouVariance (T_star - s) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (ouVariance_pos ht_pos).le
  have hsh_T_pos : 0 < Real.sinh T_star := sinh_pos_of_pos hT_pos
  set E : ℝ := Real.exp T_star
  set S : ℝ := Real.exp s
  have hE_pos : 0 < E := Real.exp_pos _
  have hS_pos : 0 < S := Real.exp_pos _
  have hE_gt_one : 1 < E := Real.one_lt_exp_iff.mpr hT_pos
  have hEm : Real.exp (-T_star) = 1 / E := by rw [one_div, Real.exp_neg]
  have hSm : Real.exp (-s) = 1 / S := by rw [one_div, Real.exp_neg]
  have hEmS : Real.exp (-(T_star - s)) = S / E := by
    rw [show -(T_star - s) = s + (-T_star) by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  have hESm : Real.exp (T_star - s) = E / S := by
    rw [show T_star - s = T_star + (-s) by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  have hshT_eq : Real.sinh T_star = (E - 1 / E) / 2 := by rw [Real.sinh_eq, hEm]
  have hshs_eq : Real.sinh s = (S - 1 / S) / 2 := by rw [Real.sinh_eq, hSm]
  have hsht_eq : Real.sinh (T_star - s) = (E / S - S / E) / 2 := by rw [Real.sinh_eq, hESm, hEmS]
  have hshT_ne' : E - 1 / E ≠ 0 := by
    intro h; rw [hshT_eq, h, zero_div] at hsh_T_pos; exact lt_irrefl 0 hsh_T_pos
  have hE2_ne : E ^ 2 - 1 ≠ 0 := by
    have : 1 < E ^ 2 := one_lt_pow₀ hE_gt_one (by norm_num)
    linarith
  have hmean_eq : a * Real.exp (-T_star) + Real.sinh s / Real.sinh T_star =
      Real.exp (-(T_star - s)) := by
    dsimp only [a]
    rw [hsht_eq, hshT_eq, hshs_eq, hEm, hEmS]
    field_simp [hshT_ne', hE2_ne, hE_pos.ne', hS_pos.ne']
    ring
  have hcov_eq : a ^ 2 * ouVariance T_star + v = ouVariance (T_star - s) := by
    dsimp only [a, v]
    rw [ouVariance_apply, ouVariance_apply, hsht_eq, hshT_eq, hshs_eq,
      show Real.exp (-2 * T_star) = (1 / E) ^ 2 by
        rw [show -2 * T_star = (-T_star) + (-T_star) by ring, Real.exp_add, hEm]; ring,
      show Real.exp (-2 * (T_star - s)) = (S / E) ^ 2 by
        rw [show -2 * (T_star - s) = (-(T_star - s)) + (-(T_star - s)) by ring, Real.exp_add,
          hEmS]; ring]
    field_simp [hshT_ne', hE2_ne, hE_pos.ne', hS_pos.ne']
    ring
  apply Measure.ext_of_charFun (E := Euc(d))
  ext ξ
  let μ₁ := multivariateGaussian (Real.exp (-T_star) • x₀)
    (ouVariance T_star • (1 : Matrix (Fin d) (Fin d) ℝ))
  let μ₂ := stdGaussian (Euc(d))
  rw [ouReverseDiracLaw, charFun_apply,
    integral_map (by fun_prop : Measurable _).aemeasurable (by fun_prop),
    charFun_multivariateGaussian hS2_psd]
  have hsplit : (fun p : Euc(d) × Euc(d) ↦
      Complex.exp (↑⟪a • p.1 + b + Real.sqrt v • p.2, ξ⟫ * Complex.I)) =
      fun p ↦ Complex.exp (↑⟪b, ξ⟫ * Complex.I) *
        (Complex.exp (↑⟪p.1, a • ξ⟫ * Complex.I) *
          Complex.exp (↑⟪p.2, Real.sqrt v • ξ⟫ * Complex.I)) := by
    ext p
    rw [inner_add_left, inner_add_left]
    simp only [inner_smul_left, conj_trivial]
    rw [← inner_smul_right (x := p.1), ← inner_smul_right (x := p.2)]
    simp only [Complex.ofReal_add]
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    ring
  rw [hsplit]
  change (∫ p : Euc(d) × Euc(d), Complex.exp (↑⟪b, ξ⟫ * Complex.I) *
      (Complex.exp (↑⟪p.1, a • ξ⟫ * Complex.I) *
        Complex.exp (↑⟪p.2, Real.sqrt v • ξ⟫ * Complex.I)) ∂(μ₁.prod μ₂)) = _
  rw [integral_const_mul,
    integral_prod_mul (μ := μ₁) (ν := μ₂)
      (fun x ↦ Complex.exp (↑⟪x, a • ξ⟫ * Complex.I))
      (fun y ↦ Complex.exp (↑⟪y, Real.sqrt v • ξ⟫ * Complex.I)),
    ← charFun_apply, ← charFun_apply]
  have hμ₂ : μ₂ = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp [μ₂, multivariateGaussian]
  rw [charFun_multivariateGaussian hS1_psd, hμ₂,
    charFun_multivariateGaussian Matrix.PosSemidef.one]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hquad1 : (a • ξ).ofLp ⬝ᵥ (ouVariance T_star • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
      (a • ξ).ofLp = a ^ 2 * ouVariance T_star * (ξ.ofLp ⬝ᵥ
        (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ.ofLp) := by
    simp [WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    ring
  have hquad2 : (Real.sqrt v • ξ).ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
      (Real.sqrt v • ξ).ofLp = v * (ξ.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ.ofLp) := by
    simp [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt hv_nn]
  have hquad_tgt : ξ.ofLp ⬝ᵥ (ouVariance (T_star - s) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
      ξ.ofLp = ouVariance (T_star - s) * (ξ.ofLp ⬝ᵥ
        (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ.ofLp) := by
    simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hin1 : ⟪a • ξ, Real.exp (-T_star) • x₀⟫ = (a * Real.exp (-T_star)) * ⟪x₀, ξ⟫ := by
    rw [inner_smul_left, inner_smul_right, real_inner_comm ξ x₀]
    simp [conj_trivial]
    ring
  have hin2 : ⟪b, ξ⟫ = (Real.sinh s / Real.sinh T_star) * ⟪x₀, ξ⟫ := by
    simp only [b, inner_smul_left, conj_trivial]
  have hin_tgt : ⟪ξ, Real.exp (-(T_star - s)) • x₀⟫ =
      Real.exp (-(T_star - s)) * ⟪x₀, ξ⟫ := by
    rw [inner_smul_right, real_inner_comm ξ x₀]
  rw [hquad1, hquad2, hquad_tgt, hin1, hin2, hin_tgt]
  have hc1 : (↑(a * Real.exp (-T_star) + Real.sinh s / Real.sinh T_star) : ℂ) =
      ↑(Real.exp (-(T_star - s))) := congrArg Complex.ofReal hmean_eq
  have hc2 : (↑(a ^ 2 * ouVariance T_star + v) : ℂ) =
      ↑(ouVariance (T_star - s)) := congrArg Complex.ofReal hcov_eq
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow] at hc1 hc2 ⊢
  linear_combination (↑⟪x₀, ξ⟫ * Complex.I) * hc1 -
    (1 / 2 : ℂ) * ↑(ξ.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ.ofLp) * hc2

private lemma integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun ε : Euc(d) ↦ ‖ε‖ ^ 2) (stdGaussian (Euc(d))) := by
  have hint : ∀ k : Fin d, Integrable (fun ε : Euc(d) ↦ (ε k) ^ 2) (stdGaussian (Euc(d))) :=
    fun k ↦ by
      have heq : (fun ε : Euc(d) ↦ (ε k) ^ 2) =
          fun ε ↦ ⟪EuclideanSpace.single k (1 : ℝ), ε⟫ ^ 2 := by
        ext ε; simp [EuclideanSpace.inner_single_left]
      rw [heq]
      exact (memLp_inner_stdGaussian _ 2 (by simp)).integrable_sq
  have hnorm_sq : (fun ε : Euc(d) ↦ ‖ε‖ ^ 2) = fun ε ↦ ∑ k : Fin d, (ε k) ^ 2 := by
    ext ε; simp [EuclideanSpace.norm_sq_eq]
  rw [hnorm_sq]
  exact integrable_finsetSum Finset.univ fun k _ ↦ hint k

/-- **Exact squared $W_2$ distance (Eq. (4.18))**: for any probability measure
$q_0$ on $\mathbb{R}^d$ with finite second moment and any $s \in [0, T_*]$,
$$W_2^2\big(q(\cdot, s), \delta_{x_0}\big) = \int \left\|
\frac{\sinh(T_* - s)}{\sinh T_*}\,y_0 + \left(\frac{\sinh s}{\sinh T_*} - 1\right) x_0
\right\|^2 \mathrm{d}q_0(y_0) + 2\,d\,\sinh(T_* - s)\frac{\sinh s}{\sinh T_*}.$$ -/
theorem wassersteinEDist_sq_ouReverseDiracLaw_dirac {d : ℕ} (q₀ : Measure (Euc(d)))
    [IsProbabilityMeasure q₀] (hq₀ : Integrable (fun y ↦ ‖y‖ ^ 2) q₀)
    {T_star : ℝ} (hT_pos : 0 < T_star) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T_star) (x₀ : Euc(d)) :
    TauCeti.wassersteinEDist 2 (ouReverseDiracLaw q₀ T_star x₀ s) (Measure.dirac x₀) ^ (2 : ℝ) =
      ENNReal.ofReal
        ((∫ y₀ : Euc(d),
            ‖(Real.sinh (T_star - s) / Real.sinh T_star) • y₀ +
              (Real.sinh s / Real.sinh T_star - 1) • x₀‖ ^ 2 ∂q₀) +
          (d : ℝ) * (2 * Real.sinh (T_star - s) * Real.sinh s / Real.sinh T_star)) := by
  let a : ℝ := Real.sinh (T_star - s) / Real.sinh T_star
  let b : ℝ := Real.sinh s / Real.sinh T_star - 1
  let v : ℝ := 2 * Real.sinh (T_star - s) * Real.sinh s / Real.sinh T_star
  have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sinh_nonneg_of_nonneg (sub_nonneg.mpr hsT))) (sinh_nonneg_of_nonneg hs0))
    (sinh_pos_of_pos hT_pos).le
  let c : ℝ := Real.sqrt v
  let m : Euc(d) → Euc(d) := fun y₀ ↦ a • y₀ + b • x₀
  let g : Euc(d) × Euc(d) → Euc(d) := fun p ↦
    a • p.1 + (Real.sinh s / Real.sinh T_star) • x₀ + c • p.2
  have hg_sub : ∀ p : Euc(d) × Euc(d), g p - x₀ = m p.1 + c • p.2 := fun p ↦ by
    dsimp only [g, m, b]
    rw [sub_smul, one_smul]
    abel
  have hm_int : Integrable (fun y₀ : Euc(d) ↦ ‖m y₀‖ ^ 2) q₀ := by
    have hle : ∀ y₀ : Euc(d), ‖m y₀‖ ^ 2 ≤ 2 * (a ^ 2 * ‖y₀‖ ^ 2) + 2 * (b ^ 2 * ‖x₀‖ ^ 2) :=
      fun y₀ ↦ by
        have htri : ‖m y₀‖ ≤ |a| * ‖y₀‖ + |b| * ‖x₀‖ := by
          simpa [m, norm_smul, Real.norm_eq_abs] using norm_add_le (a • y₀) (b • x₀)
        have hsq : ‖m y₀‖ ^ 2 ≤ (|a| * ‖y₀‖ + |b| * ‖x₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (|a| * ‖y₀‖ - |b| * ‖x₀‖), sq_abs a, sq_abs b]
    exact ((hq₀.const_mul (a ^ 2) |>.const_mul 2).add (integrable_const _)).mono'
      ((by fun_prop : Continuous fun y₀ ↦ ‖m y₀‖ ^ 2).aestronglyMeasurable)
      (.of_forall fun y₀ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle y₀)
  have hε_int : Integrable (fun ε : Euc(d) ↦ ‖ε‖ ^ 2) (stdGaussian (Euc(d))) :=
    integrable_norm_sq_stdGaussian d
  have hprod_int : Integrable (fun p : Euc(d) × Euc(d) ↦ ‖g p - x₀‖ ^ 2)
      (q₀.prod (stdGaussian (Euc(d)))) := by
    have hle : ∀ p : Euc(d) × Euc(d), ‖g p - x₀‖ ^ 2 ≤ 2 * ‖m p.1‖ ^ 2 + 2 * (c ^ 2 * ‖p.2‖ ^ 2) :=
      fun p ↦ by
        rw [hg_sub]
        have htri : ‖m p.1 + c • p.2‖ ≤ ‖m p.1‖ + |c| * ‖p.2‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (m p.1) (c • p.2)
        have hsq : ‖m p.1 + c • p.2‖ ^ 2 ≤ (‖m p.1‖ + |c| * ‖p.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖m p.1‖ - |c| * ‖p.2‖), sq_abs c]
    have h1 := ((hm_int.comp_fst (ν := stdGaussian (Euc(d)))).const_mul 2).add
      (((hε_int.comp_snd (μ := q₀)).const_mul (c ^ 2)).const_mul 2)
    exact h1.mono'
      ((by fun_prop : Continuous fun p : Euc(d) × Euc(d) ↦ ‖g p - x₀‖ ^ 2).aestronglyMeasurable)
      (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle p)
  have hdist_eq :
      TauCeti.wassersteinEDist 2 (ouReverseDiracLaw q₀ T_star x₀ s) (Measure.dirac x₀) ^ (2 : ℝ) =
        ∫⁻ p : Euc(d) × Euc(d), ENNReal.ofReal (‖g p - x₀‖ ^ 2)
          ∂(q₀.prod (stdGaussian (Euc(d)))) := by
    rw [TauCeti.wassersteinEDist_comm (by fun_prop : Measurable fun z : Euc(d) × Euc(d) ↦
        edist z.1 z.2)]
    rw [TauCeti.wassersteinEDist_dirac_left (by fun_prop : Measurable fun z : Euc(d) × Euc(d) ↦
        edist z.1 z.2) 2 x₀]
    have hg_meas : Measurable g := by fun_prop
    have he_meas : AEStronglyMeasurable (fun y : Euc(d) ↦ edist x₀ y)
        (ouReverseDiracLaw q₀ T_star x₀ s) :=
      ((measurable_edist (α := Euc(d))).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [ouReverseDiracLaw]
    change eLpNorm (fun y ↦ edist x₀ y) 2 ((q₀.prod (stdGaussian (Euc(d)))).map g) ^ (2 : ℝ) = _
    rw [eLpNorm_map_measure he_meas hg_meas.aemeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
        (he_meas.comp_measurable hg_meas),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, eNorm_eq_self, edist_dist, dist_eq_norm, norm_sub_rev x₀]
    rw [← Real.rpow_two ‖g p - x₀‖, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
  rw [hdist_eq, ← ofReal_integral_eq_lintegral_ofReal hprod_int (.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  rw [integral_prod _ hprod_int]
  have hinner : ∀ y₀ : Euc(d),
      (∫ ε : Euc(d), ‖g (y₀, ε) - x₀‖ ^ 2 ∂(stdGaussian (Euc(d)))) =
        ‖m y₀‖ ^ 2 + (d : ℝ) * v := fun y₀ ↦ by
    have hfun : (fun ε : Euc(d) ↦ ‖g (y₀, ε) - x₀‖ ^ 2) =
        fun ε ↦ ‖m y₀‖ ^ 2 + 2 * c * ⟪m y₀, ε⟫ + c ^ 2 * ‖ε‖ ^ 2 := by
      ext ε
      rw [hg_sub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right]
      ring
    have h1 : Integrable (fun _ : Euc(d) ↦ ‖m y₀‖ ^ 2) (stdGaussian (Euc(d))) :=
      integrable_const _
    have h2 : Integrable (fun ε : Euc(d) ↦ 2 * c * ⟪m y₀, ε⟫) (stdGaussian (Euc(d))) :=
      ((innerSL ℝ (m y₀)).integrable_comp IsGaussian.integrable_id).const_mul _
    have h12 : Integrable (fun ε : Euc(d) ↦ ‖m y₀‖ ^ 2 + 2 * c * ⟪m y₀, ε⟫)
        (stdGaussian (Euc(d))) := h1.add h2
    have h3 : Integrable (fun ε : Euc(d) ↦ c ^ 2 * ‖ε‖ ^ 2) (stdGaussian (Euc(d))) :=
      hε_int.const_mul _
    have hint_cross : ∫ ε : Euc(d), ⟪m y₀, ε⟫ ∂(stdGaussian (Euc(d))) = 0 := by
      change ∫ ε : Euc(d), innerSL ℝ (m y₀) (id ε) ∂(stdGaussian (Euc(d))) = 0
      rw [(innerSL ℝ (m y₀)).integral_comp_comm IsGaussian.integrable_id]
      simp only [id_eq, integral_id_stdGaussian, map_zero]
    rw [hfun, integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ,
      one_smul, integral_const_mul, hint_cross, mul_zero, add_zero, integral_const_mul,
      integral_norm_sq_stdGaussian, Real.sq_sqrt hv_nn]
    ring
  simp_rw [hinner]
  rw [integral_add hm_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul]

/-- **Upper bound (Eq. (4.18)) and convergence (Eq. (4.17))**:
for any probability measure $q_0$ on $\mathbb{R}^d$ with finite second moment,
$$W_2\big(\mathrm{ouReverseDiracLaw}\;q_0\;T_*\;x_0\;s,\;\delta_{x_0}\big)
\xrightarrow{s \to T_*} 0$$
within $s \in [0, T_*]$. -/
theorem tendsto_wassersteinEDist_ouReverseDiracLaw {d : ℕ} (q₀ : Measure (Euc(d)))
    [IsProbabilityMeasure q₀] (hq₀ : Integrable (fun y ↦ ‖y‖ ^ 2) q₀)
    {T_star : ℝ} (hT_pos : 0 < T_star) (x₀ : Euc(d)) :
    Tendsto
      (fun s : ℝ ↦ TauCeti.wassersteinEDist 2 (ouReverseDiracLaw q₀ T_star x₀ s) (Measure.dirac x₀))
      (𝓝[Icc 0 T_star] T_star) (𝓝 0) := by
  have hsq_bound : ∀ s ∈ Icc (0 : ℝ) T_star,
      TauCeti.wassersteinEDist 2 (ouReverseDiracLaw q₀ T_star x₀ s) (Measure.dirac x₀) ^ (2 : ℝ) ≤
        ENNReal.ofReal
          (2 * (Real.sinh (T_star - s) / Real.sinh T_star) ^ 2 * (∫ y : Euc(d), ‖y‖ ^ 2 ∂q₀) +
            2 * (Real.sinh s / Real.sinh T_star - 1) ^ 2 * ‖x₀‖ ^ 2 +
            (d : ℝ) * (2 * Real.sinh (T_star - s) * Real.sinh s / Real.sinh T_star)) := by
    intro s hs
    rw [wassersteinEDist_sq_ouReverseDiracLaw_dirac q₀ hq₀ hT_pos hs.1 hs.2 x₀]
    refine ENNReal.ofReal_le_ofReal ?_
    let a : ℝ := Real.sinh (T_star - s) / Real.sinh T_star
    let b : ℝ := Real.sinh s / Real.sinh T_star - 1
    have hpt : ∀ y₀ : Euc(d), ‖a • y₀ + b • x₀‖ ^ 2 ≤ 2 * a ^ 2 * ‖y₀‖ ^ 2 + 2 * b ^ 2 * ‖x₀‖ ^ 2 :=
      fun y₀ ↦ by
        have htri : ‖a • y₀ + b • x₀‖ ≤ |a| * ‖y₀‖ + |b| * ‖x₀‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (a • y₀) (b • x₀)
        have hsq : ‖a • y₀ + b • x₀‖ ^ 2 ≤ (|a| * ‖y₀‖ + |b| * ‖x₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (|a| * ‖y₀‖ - |b| * ‖x₀‖), sq_abs a, sq_abs b]
    have hint_le : (∫ y₀ : Euc(d), ‖a • y₀ + b • x₀‖ ^ 2 ∂q₀) ≤
        2 * a ^ 2 * (∫ y : Euc(d), ‖y‖ ^ 2 ∂q₀) + 2 * b ^ 2 * ‖x₀‖ ^ 2 := by
      have hm_int : Integrable (fun y₀ : Euc(d) ↦ ‖a • y₀ + b • x₀‖ ^ 2) q₀ := by
        exact ((hq₀.const_mul (2 * a ^ 2)).add (integrable_const _)).mono'
          ((by fun_prop : Continuous fun y₀ ↦ ‖a • y₀ + b • x₀‖ ^ 2).aestronglyMeasurable)
          (.of_forall fun y₀ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y₀)
      calc (∫ y₀ : Euc(d), ‖a • y₀ + b • x₀‖ ^ 2 ∂q₀)
          ≤ ∫ y₀ : Euc(d), (2 * a ^ 2 * ‖y₀‖ ^ 2 + 2 * b ^ 2 * ‖x₀‖ ^ 2) ∂q₀ :=
            integral_mono hm_int ((hq₀.const_mul _).add (integrable_const _)) hpt
        _ = 2 * a ^ 2 * (∫ y : Euc(d), ‖y‖ ^ 2 ∂q₀) + 2 * b ^ 2 * ‖x₀‖ ^ 2 := by
            rw [integral_add (hq₀.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  let bound : ℝ → ℝ := fun s ↦
    2 * (Real.sinh (T_star - s) / Real.sinh T_star) ^ 2 * (∫ y : Euc(d), ‖y‖ ^ 2 ∂q₀) +
      2 * (Real.sinh s / Real.sinh T_star - 1) ^ 2 * ‖x₀‖ ^ 2 +
      (d : ℝ) * (2 * Real.sinh (T_star - s) * Real.sinh s / Real.sinh T_star)
  have hbound_cont : Continuous bound := by
    dsimp only [bound]
    exact ((continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.sub
      continuous_id)).div_const _ |>.pow 2)).mul continuous_const).add
      ((continuous_const.mul (((Real.continuous_sinh.div_const _).sub continuous_const).pow
        2)).mul continuous_const) |>.add
        (continuous_const.mul (((continuous_const.mul
          (Real.continuous_sinh.comp (continuous_const.sub continuous_id))).mul
          Real.continuous_sinh).div_const _))
  have hbound_T : bound T_star = 0 := by
    simp [bound, sub_self, Real.sinh_zero, div_self (sinh_ne_zero_of_pos hT_pos)]
  have hbound_lim : Tendsto (fun s ↦ ENNReal.ofReal (bound s)) (𝓝[Icc 0 T_star] T_star) (𝓝 0) := by
    have h1 : Tendsto bound (𝓝 T_star) (𝓝 0) := by
      simpa [hbound_T] using (hbound_cont.continuousAt (x := T_star)).tendsto
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (h1.mono_left nhdsWithin_le_nhds)).trans (by rw [ENNReal.ofReal_zero])
  have hsq_lim : Tendsto
      (fun s ↦ TauCeti.wassersteinEDist 2 (ouReverseDiracLaw q₀ T_star x₀ s) (Measure.dirac x₀) ^
        (2 : ℝ))
      (𝓝[Icc 0 T_star] T_star) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
      (.of_forall fun _ ↦ zero_le) (eventually_mem_nhdsWithin.mono hsq_bound)
  have h_rpow :
      (fun s ↦ TauCeti.wassersteinEDist 2 (ouReverseDiracLaw q₀ T_star x₀ s) (Measure.dirac x₀)) =
        fun s ↦
          (TauCeti.wassersteinEDist 2 (ouReverseDiracLaw q₀ T_star x₀ s) (Measure.dirac x₀) ^
            (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    ext s; rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  rw [h_rpow]
  exact ((ENNReal.continuous_rpow_const.continuousAt (x := (0 : ℝ≥0∞))).tendsto.comp
    hsq_lim).trans (by rw [ENNReal.zero_rpow_of_pos (by norm_num)])

end DiracExplicitAndW2

end Papers.arxiv_2501_17054

end

