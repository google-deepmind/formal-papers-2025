module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guowei Dai, Yingxin Sun, "Complete spectrum
   of the Robin eigenvalue problem on the ball", arXiv:2510.26331,
   https://arxiv.org/abs/2510.26331. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_26331.Defs
import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.RatioDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bessel and Modified Bessel Robin Characteristic Functions and Their Roots

This module formalizes the analytic theory of the positive- and negative-spectrum Robin
characteristic functions $\widetilde{h}_{\nu+l}(k)$ and $\widehat{h}_{\nu+l}(k)$ and their roots
$k_{\nu+l, m}$ and $\widehat{k}_{\nu+l, 1}$ from Section 3 of Guowei Dai and Yingxin Sun,
*"Complete spectrum of the Robin eigenvalue problem on the ball"* (`arXiv:2510.26331v3`):

1. **Lommel–Turán derivative identities and Lorch Theorems A & B**:
   - Strict positivity of the Lommel quadratic form
     $k^2 J_\mu(k)^2 - 2\mu k J_\mu(k) J_{\mu+1}(k) + k^2 J_{\mu+1}(k)^2 > 0$ for $\mu \ge 0$ and
     $k > 0$.
   - Derivative formula and strict positivity $\widetilde{h}_{\nu+l}'(k) > 0$ between adjacent
     poles $j_{\nu+l, m}$, continuity at $0$, and $\pm\infty$ limits at every pole $j_{\nu+l, m}$.
   - Turán inequality $J_\mu(k) J_{\mu+2}(k) < J_{\mu+1}(k)^2$ and strict decrease of
     $\widetilde{h}_{\nu+l}(k)$ in $l$ when $J_{\nu+l}(k) J_{\nu+l+1}(k) > 0$.
2. **Modified Bessel Robin characteristic function $\widehat{h}_{\nu+l}$ (Lorch Theorem C &
   Freitas–Laugesen Lemma 10)**:
   - Continuity, strict decrease in $k$ on $[0, \infty)$, and range $(-\infty, -l)$ on
     $(0, \infty)$.
   - Strict decrease $\widehat{h}_{\nu+l+1}(k) < \widehat{h}_{\nu+l}(k)$ in $l$ for $k > 0$.
3. **Characteristic roots $k_{\nu+l, m}$ and $\widehat{k}_{\nu+l, 1}$**:
   - Existence, uniqueness, interlacing with Bessel zeros $j_{\nu+l, m}$ and $j_{\nu+l+1, m-1}$,
     and monotonicity and asymptotic limits in $m$, $l$, and $\alpha$.
-/

public section

namespace Papers.arxiv_2510_26331

open Set Filter Real Topology

/-! ## Section 3.1: Lommel–Turán Identities and Monotonicity of $\widetilde{h}_{\nu+l}$ -/

/-- The Lommel quadratic expression
$\frac{1}{2} k^2 J_\mu(k)^2 - \mu k J_\mu(k) J_{\mu+1}(k) + \frac{1}{2} k^2 J_{\mu+1}(k)^2$
whose derivative with respect to $k > 0$ is $k J_\mu(k)^2$. -/
private noncomputable def besselLommelQuad (μ k : ℝ) : ℝ :=
  (1 / 2) * k ^ 2 * besselJ μ k ^ 2 - μ * k * besselJ μ k * besselJ (μ + 1) k +
    (1 / 2) * k ^ 2 * besselJ (μ + 1) k ^ 2

private theorem besselLommelQuad_zero (μ : ℝ) :
    besselLommelQuad μ 0 = 0 := by
  simp [besselLommelQuad]

private theorem hasDerivAt_besselJ_add_one (μ : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (besselJ (μ + 1)) (besselJ μ k - (μ + 1) / k * besselJ (μ + 1) k) k := by
  have h1 : HasDerivAt (besselJ (μ + 1))
      ((μ + 1) / k * besselJ (μ + 1) k - besselJ (μ + 1 + 1) k) k :=
    Real.hasDerivAt_besselJ (μ + 1) hk
  have hrec : 2 * (μ + 1) * besselJ (μ + 1) k =
      k * besselJ (μ + 1 - 1) k + k * besselJ (μ + 1 + 1) k :=
    Real.two_mul_self_mul_besselJ (μ + 1) k
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have h2 : (μ + 1) / k * besselJ (μ + 1) k - besselJ (μ + 1 + 1) k =
      besselJ μ k - (μ + 1) / k * besselJ (μ + 1) k := by
    have hsub : μ + 1 - 1 = μ := by ring
    rw [hsub] at hrec
    apply mul_left_cancel₀ hk_ne
    calc
      k * ((μ + 1) / k * besselJ (μ + 1) k - besselJ (μ + 1 + 1) k)
          = (μ + 1) * besselJ (μ + 1) k - k * besselJ (μ + 1 + 1) k := by
            field_simp [hk_ne]
      _ = k * besselJ μ k - (μ + 1) * besselJ (μ + 1) k := by linarith
      _ = k * (besselJ μ k - (μ + 1) / k * besselJ (μ + 1) k) := by
            field_simp [hk_ne]
  rwa [h2] at h1

private theorem hasDerivAt_mul_besselJ_add_one (μ : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x : ℝ ↦ x * besselJ (μ + 1) x)
      (k * besselJ μ k - μ * besselJ (μ + 1) k) k := by
  have hk_ne : k ≠ 0 := ne_of_gt hk
  refine ((hasDerivAt_id' k).mul (hasDerivAt_besselJ_add_one μ hk)).congr_deriv ?_
  field_simp [hk_ne]
  ring

private theorem hasDerivAt_besselLommelQuad (μ : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (besselLommelQuad μ) (k * besselJ μ k ^ 2) k := by
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hJ0 := Real.hasDerivAt_besselJ μ hk
  have hJ1 := hasDerivAt_besselJ_add_one μ hk
  have h_id := hasDerivAt_id' k
  have h_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * k) k := by
    simpa using hasDerivAt_pow 2 k
  have hJ0_sq : HasDerivAt (fun x : ℝ ↦ besselJ μ x ^ 2)
      (2 * besselJ μ k * (μ / k * besselJ μ k - besselJ (μ + 1) k)) k := by
    refine (hJ0.pow 2).congr_deriv ?_
    ring
  have hJ1_sq : HasDerivAt (fun x : ℝ ↦ besselJ (μ + 1) x ^ 2)
      (2 * besselJ (μ + 1) k * (besselJ μ k - (μ + 1) / k * besselJ (μ + 1) k)) k := by
    refine (hJ1.pow 2).congr_deriv ?_
    ring
  have h_term1 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * x ^ 2 * besselJ μ x ^ 2)
      (((1 / 2) * (2 * k)) * besselJ μ k ^ 2 +
        (1 / 2) * k ^ 2 * (2 * besselJ μ k * (μ / k * besselJ μ k - besselJ (μ + 1) k))) k :=
    (h_sq.const_mul (1 / 2)).mul hJ0_sq
  have h_term2 : HasDerivAt (fun x : ℝ ↦ μ * x * besselJ μ x * besselJ (μ + 1) x)
      (((μ * 1) * besselJ μ k + μ * k * (μ / k * besselJ μ k - besselJ (μ + 1) k)) *
          besselJ (μ + 1) k +
        (μ * k * besselJ μ k) * (besselJ μ k - (μ + 1) / k * besselJ (μ + 1) k)) k :=
    (((h_id.const_mul μ).mul hJ0).mul hJ1)
  have h_term3 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * x ^ 2 * besselJ (μ + 1) x ^ 2)
      (((1 / 2) * (2 * k)) * besselJ (μ + 1) k ^ 2 +
        (1 / 2) * k ^ 2 *
          (2 * besselJ (μ + 1) k * (besselJ μ k - (μ + 1) / k * besselJ (μ + 1) k))) k :=
    (h_sq.const_mul (1 / 2)).mul hJ1_sq
  refine ((h_term1.sub h_term2).add h_term3).congr_deriv ?_
  field_simp [hk_ne]
  ring

private theorem continuous_besselJ_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) :
    Continuous (besselJ μ) := by
  have h_eq : besselJ μ = fun r : ℝ ↦ (r / 2) ^ μ * besselJOrderReduced μ (r ^ 2) := by
    ext r
    exact Real.besselJ_eq_rpow_mul_besselJOrderReduced μ r
  rw [h_eq]
  have h1 : Continuous (fun r : ℝ ↦ (r / 2) ^ μ) :=
    (continuous_id.div_const 2).rpow_const (fun _ ↦ Or.inr hμ)
  have h2 : Continuous (fun r : ℝ ↦ besselJOrderReduced μ (r ^ 2)) :=
    (Real.contDiff_besselJOrderReduced μ).continuous.comp (continuous_id.pow 2)
  exact h1.mul h2

private theorem continuous_besselLommelQuad {μ : ℝ} (hμ : 0 ≤ μ) :
    Continuous (besselLommelQuad μ) := by
  have h0 : Continuous (besselJ μ) := continuous_besselJ_of_nonneg hμ
  have h1 : Continuous (besselJ (μ + 1)) := continuous_besselJ_of_nonneg (by linarith)
  unfold besselLommelQuad
  fun_prop

private theorem besselLommelQuad_pos {μ k : ℝ} (hμ : 0 ≤ μ) (hk : 0 < k) :
    0 < besselLommelQuad μ k := by
  have hμ' : -1 < μ := by linarith
  have h_cont : Continuous (besselLommelQuad μ) := continuous_besselLommelQuad hμ
  have h_diff : DifferentiableOn ℝ (besselLommelQuad μ) (Ioi 0) := fun x hx ↦
    (hasDerivAt_besselLommelQuad μ hx).differentiableAt.differentiableWithinAt
  have h_deriv_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ deriv (besselLommelQuad μ) x := by
    intro x hx
    rw [(hasDerivAt_besselLommelQuad μ hx).deriv]
    exact mul_nonneg (le_of_lt hx) (sq_nonneg _)
  have h_mono : MonotoneOn (besselLommelQuad μ) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) h_cont.continuousOn
    · simpa [interior_Ici] using h_diff
    · simpa [interior_Ici] using h_deriv_nonneg
  let z1 := besselJOrderZero μ 1
  have hz1_pos : 0 < z1 := Real.besselJOrderZero_pos hμ' le_rfl
  have h_strict : StrictMonoOn (besselLommelQuad μ) (Icc 0 z1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 z1) h_cont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_besselLommelQuad μ hx.1).deriv]
    have hJ : 0 < besselJ μ x := Real.besselJ_pos_of_pos_of_lt_first_zero hμ' hx.1 hx.2
    exact mul_pos hx.1 (sq_pos_of_pos hJ)
  rcases le_or_gt k z1 with hkz | hkz
  · have h0_mem : (0 : ℝ) ∈ Icc 0 z1 := ⟨le_rfl, le_of_lt hz1_pos⟩
    have hk_mem : k ∈ Icc 0 z1 := ⟨le_of_lt hk, hkz⟩
    have hlt := h_strict h0_mem hk_mem hk
    rwa [besselLommelQuad_zero] at hlt
  · have h0_mem : (0 : ℝ) ∈ Icc 0 z1 := ⟨le_rfl, le_of_lt hz1_pos⟩
    have hz1_mem : z1 ∈ Icc 0 z1 := ⟨le_of_lt hz1_pos, le_rfl⟩
    have hlt := h_strict h0_mem hz1_mem hz1_pos
    rw [besselLommelQuad_zero] at hlt
    have hle := h_mono (le_of_lt hz1_pos) (le_of_lt hk) (le_of_lt hkz)
    exact lt_of_lt_of_le hlt hle

/-- For $\mu \ge 0$ and $k > 0$, the Lommel quadratic form
$k^2 J_\mu(k)^2 - 2\mu k J_\mu(k) J_{\mu+1}(k) + k^2 J_{\mu+1}(k)^2$ is strictly positive. -/
theorem besselJ_lommel_quadratic_pos {μ k : ℝ} (hμ : 0 ≤ μ) (hk : 0 < k) :
    0 < k ^ 2 * besselJ μ k ^ 2 - 2 * μ * k * besselJ μ k * besselJ (μ + 1) k +
      k ^ 2 * besselJ (μ + 1) k ^ 2 := by
  have h := besselLommelQuad_pos hμ hk
  unfold besselLommelQuad at h
  linarith

/-- Adjacent Bessel functions $J_\mu(k)$ and $J_{\mu+1}(k)$ cannot vanish simultaneously for
$\mu \ge 0$ and $k > 0$ (`Robin_spectral.tex`, line 504). -/
theorem besselJ_add_one_ne_zero_of_besselJ_eq_zero {μ k : ℝ} (hμ : 0 ≤ μ) (hk : 0 < k)
    (hJ : besselJ μ k = 0) :
    besselJ (μ + 1) k ≠ 0 := by
  intro hJ1
  have hpos := besselJ_lommel_quadratic_pos hμ hk
  simp [hJ, hJ1] at hpos

/-- Derivative formula for the positive-spectrum Robin characteristic function
$\widetilde{h}_{\nu+l}(k)$ at any $k > 0$ where $J_{\nu+l}(k) \neq 0$ (`Robin_spectral.tex`,
line 514; Lorch Theorem B). -/
theorem hasDerivAt_tildeH (ν : ℝ) (l : ℕ) {k : ℝ} (hk : 0 < k)
    (hJ : besselJ (ν + (l : ℝ)) k ≠ 0) :
    HasDerivAt (tildeH ν l)
      ((k ^ 2 * besselJ (ν + (l : ℝ)) k ^ 2 -
          2 * (ν + (l : ℝ)) * k * besselJ (ν + (l : ℝ)) k * besselJ (ν + (l : ℝ) + 1) k +
          k ^ 2 * besselJ (ν + (l : ℝ) + 1) k ^ 2) /
        (k * besselJ (ν + (l : ℝ)) k ^ 2)) k := by
  let μ := ν + (l : ℝ)
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have h_num := hasDerivAt_mul_besselJ_add_one μ hk
  have h_den := Real.hasDerivAt_besselJ μ hk
  have h_quot := (h_num.div h_den hJ).sub_const (l : ℝ)
  have h_eq : (fun x : ℝ ↦ x * besselJ (μ + 1) x / besselJ μ x - (l : ℝ)) =ᶠ[𝓝 k] tildeH ν l := by
    filter_upwards [lt_mem_nhds hk] with x hx
    exact (tildeH_of_ne_zero ν l (ne_of_gt hx)).symm
  refine (h_quot.congr_of_eventuallyEq h_eq.symm).congr_deriv ?_
  dsimp only [μ]
  field_simp [hk_ne, hJ]
  ring

/-- For $\nu \ge 0$, $l \in \mathbb{N}$, and $k > 0$ with $J_{\nu+l}(k) \neq 0$, the derivative
$\widetilde{h}_{\nu+l}'(k)$ is strictly positive (`Robin_spectral.tex`, line 514; Lorch
Theorem B). -/
theorem deriv_tildeH_pos {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {k : ℝ} (hk : 0 < k)
    (hJ : besselJ (ν + (l : ℝ)) k ≠ 0) :
    0 < deriv (tildeH ν l) k := by
  have hμ : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
  rw [(hasDerivAt_tildeH ν l hk hJ).deriv]
  exact div_pos (besselJ_lommel_quadratic_pos hμ hk) (mul_pos hk (sq_pos_of_ne_zero hJ))

/-- Representation of $\widetilde{h}_{\nu+l}(k)$ for $k \ge 0$ in terms of the entire order-reduced
Bessel functions $\Phi_{\nu+l+1}(k^2)$ and $\Phi_{\nu+l}(k^2)$. -/
theorem tildeH_eq_besselJOrderReduced_ratio (ν : ℝ) (l : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    tildeH ν l k =
      (k ^ 2 / 2) * besselJOrderReduced (ν + (l : ℝ) + 1) (k ^ 2) /
        besselJOrderReduced (ν + (l : ℝ)) (k ^ 2) - (l : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · simp [tildeH_zero]
  · let μ := ν + (l : ℝ)
    have hk_ne : k ≠ 0 := ne_of_gt hk_pos
    have hhalf_pos : 0 < k / 2 := half_pos hk_pos
    have hhalf_ne : k / 2 ≠ 0 := ne_of_gt hhalf_pos
    have hrpow_ne : (k / 2) ^ μ ≠ 0 := ne_of_gt (rpow_pos_of_pos hhalf_pos μ)
    rw [tildeH_of_ne_zero ν l hk_ne, Real.besselJ_eq_rpow_mul_besselJOrderReduced (μ + 1) k,
      Real.besselJ_eq_rpow_mul_besselJOrderReduced μ k, rpow_add_one hhalf_ne μ]
    have h_alg :
        k * ((k / 2) ^ μ * (k / 2) * besselJOrderReduced (μ + 1) (k ^ 2)) /
            ((k / 2) ^ μ * besselJOrderReduced μ (k ^ 2)) =
          (k ^ 2 / 2) * besselJOrderReduced (μ + 1) (k ^ 2) / besselJOrderReduced μ (k ^ 2) := by
      calc
        k * ((k / 2) ^ μ * (k / 2) * besselJOrderReduced (μ + 1) (k ^ 2)) /
            ((k / 2) ^ μ * besselJOrderReduced μ (k ^ 2))
            = ((k / 2) ^ μ * ((k ^ 2 / 2) * besselJOrderReduced (μ + 1) (k ^ 2))) /
                ((k / 2) ^ μ * besselJOrderReduced μ (k ^ 2)) := by ring
        _ = (k ^ 2 / 2) * besselJOrderReduced (μ + 1) (k ^ 2) /
              besselJOrderReduced μ (k ^ 2) :=
            mul_div_mul_left _ _ hrpow_ne
    rw [h_alg]

/-- Continuity of $\widetilde{h}_{\nu+l}$ on $[0, j_{\nu+l, 1})$ for $\nu \ge 0$
(`Robin_spectral.tex`, lines 514–515). -/
theorem continuousOn_tildeH_Ico_first_zero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) :
    ContinuousOn (tildeH ν l) (Ico 0 (besselJOrderZero (ν + (l : ℝ)) 1)) := by
  let μ := ν + (l : ℝ)
  have hμ : -1 < μ := by
    have : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have h_cont : ContinuousOn
      (fun k : ℝ ↦ (k ^ 2 / 2) * besselJOrderReduced (μ + 1) (k ^ 2) /
        besselJOrderReduced μ (k ^ 2) - (l : ℝ))
      (Ico 0 (besselJOrderZero μ 1)) := by
    have h1 : Continuous (fun k : ℝ ↦ (k ^ 2 / 2) * besselJOrderReduced (μ + 1) (k ^ 2)) :=
      ((continuous_pow 2).div_const 2).mul
        ((Real.contDiff_besselJOrderReduced (μ + 1)).continuous.comp (continuous_pow 2))
    have h2 : Continuous (fun k : ℝ ↦ besselJOrderReduced μ (k ^ 2)) :=
      (Real.contDiff_besselJOrderReduced μ).continuous.comp (continuous_pow 2)
    refine (h1.continuousOn.div h2.continuousOn ?_).sub continuousOn_const
    intro k hk
    exact ne_of_gt (Real.besselJOrderReduced_pos_of_lt_first_zero hμ hk.1 hk.2)
  refine h_cont.congr ?_
  intro k hk
  exact tildeH_eq_besselJOrderReduced_ratio ν l hk.1

/-- For $\mu > -1$ and any $m \ge 1$, $J_\mu$ has no zeros in the open interval
$(j_{\mu, m-1}, j_{\mu, m})$ between consecutive zeros. -/
theorem besselJ_ne_zero_of_mem_Ioo_besselJOrderZero {μ : ℝ} (hμ : -1 < μ) {m : ℕ} (hm : 1 ≤ m)
    {k : ℝ} (hk : k ∈ Ioo (besselJOrderZero μ (m - 1)) (besselJOrderZero μ m)) :
    besselJ μ k ≠ 0 := by
  have hk_pos : 0 < k := lt_of_le_of_lt (Real.besselJOrderZero_nonneg hμ (m - 1)) hk.1
  intro hJ
  obtain ⟨n, _, rfl⟩ := (Real.besselJ_eq_zero_iff_exists_besselJOrderZero hμ hk_pos).mp hJ
  have h1 : m - 1 < n := (Real.strictMono_besselJOrderZero hμ).lt_iff_lt.mp hk.1
  have h2 : n < m := (Real.strictMono_besselJOrderZero hμ).lt_iff_lt.mp hk.2
  omega

/-- Continuity of $\widetilde{h}_{\nu+l}$ on the open interval
$(j_{\nu+l, m-1}, j_{\nu+l, m})$ between consecutive zeros for $\nu \ge 0$ and $m \ge 1$. -/
theorem continuousOn_tildeH_Ioo_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    ContinuousOn (tildeH ν l)
      (Ioo (besselJOrderZero (ν + (l : ℝ)) (m - 1)) (besselJOrderZero (ν + (l : ℝ)) m)) := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  intro k hk
  have hk_pos : 0 < k := lt_of_le_of_lt (Real.besselJOrderZero_nonneg hμ (m - 1)) hk.1
  have hJ : besselJ (ν + (l : ℝ)) k ≠ 0 :=
    besselJ_ne_zero_of_mem_Ioo_besselJOrderZero hμ hm hk
  exact (hasDerivAt_tildeH ν l hk_pos hJ).continuousAt.continuousWithinAt

/-- Strict monotonicity of $\widetilde{h}_{\nu+l}$ on $[0, j_{\nu+l, 1})$ for $\nu \ge 0$
(`Robin_spectral.tex`, line 515; Lorch Theorem B). -/
theorem strictMonoOn_tildeH_Ico_first_zero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) :
    StrictMonoOn (tildeH ν l) (Ico 0 (besselJOrderZero (ν + (l : ℝ)) 1)) := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 _) (continuousOn_tildeH_Ico_first_zero hν l)
  intro k hk
  rw [interior_Ico] at hk
  have hJ : besselJ (ν + (l : ℝ)) k ≠ 0 := by
    apply besselJ_ne_zero_of_mem_Ioo_besselJOrderZero hμ le_rfl
    simpa [Real.besselJOrderZero_zero] using hk
  exact deriv_tildeH_pos hν l hk.1 hJ

/-- Strict monotonicity of $\widetilde{h}_{\nu+l}$ on $(j_{\nu+l, m-1}, j_{\nu+l, m})$ for
$\nu \ge 0$ and $m \ge 1$ (`Robin_spectral.tex`, line 515; Lorch Theorem B). -/
theorem strictMonoOn_tildeH_Ioo_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    StrictMonoOn (tildeH ν l)
      (Ioo (besselJOrderZero (ν + (l : ℝ)) (m - 1)) (besselJOrderZero (ν + (l : ℝ)) m)) := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (continuousOn_tildeH_Ioo_besselJOrderZero hν l hm)
  intro k hk
  rw [interior_Ioo] at hk
  have hk_pos : 0 < k := lt_of_le_of_lt (Real.besselJOrderZero_nonneg hμ (m - 1)) hk.1
  have hJ : besselJ (ν + (l : ℝ)) k ≠ 0 :=
    besselJ_ne_zero_of_mem_Ioo_besselJOrderZero hμ hm hk
  exact deriv_tildeH_pos hν l hk_pos hJ

/-- For $\nu \ge 0$ and $m \ge 2$, the $(m - 1)$-th zero $j_{\nu+l+1, m-1}$ of $J_{\nu+l+1}$ lies
strictly between $j_{\nu+l, m-1}$ and $j_{\nu+l, m}$, and
$\widetilde{h}_{\nu+l}(j_{\nu+l+1, m-1}) = -l$ (`Robin_spectral.tex`, line 625). -/
theorem besselJOrderZero_add_one_mem_Ioo_and_tildeH_eq {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {m : ℕ}
    (hm : 2 ≤ m) :
    besselJOrderZero (ν + (l : ℝ) + 1) (m - 1) ∈
        Ioo (besselJOrderZero (ν + (l : ℝ)) (m - 1)) (besselJOrderZero (ν + (l : ℝ)) m) ∧
      tildeH ν l (besselJOrderZero (ν + (l : ℝ) + 1) (m - 1)) = -(l : ℝ) := by
  let μ := ν + (l : ℝ)
  have hμ : -1 < μ := by
    have : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have hμ1 : -1 < μ + 1 := by linarith
  have hm1 : 1 ≤ m - 1 := by omega
  have h_succ : m - 1 + 1 = m := by omega
  have h_inter := Real.besselJOrderZero_lt_add_one_lt_succ hμ hm1
  rw [h_succ] at h_inter
  refine ⟨h_inter, ?_⟩
  have hz_pos : 0 < besselJOrderZero (μ + 1) (m - 1) := Real.besselJOrderZero_pos hμ1 hm1
  rw [tildeH_of_ne_zero ν l (ne_of_gt hz_pos), Real.besselJ_besselJOrderZero hμ1 hm1]
  ring

private theorem tendsto_neg_slope_besselJ_div {μ : ℝ} (hμ0 : 0 ≤ μ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto
      (fun k : ℝ ↦
        -slope (besselJ μ) (besselJOrderZero μ m) k / (k * besselJ (μ + 1) k))
      (𝓝[≠] (besselJOrderZero μ m)) (𝓝 (1 / besselJOrderZero μ m)) := by
  have hμ : -1 < μ := by linarith
  let z := besselJOrderZero μ m
  have hz_pos : 0 < z := Real.besselJOrderZero_pos hμ hm
  have hJz : besselJ μ z = 0 := Real.besselJ_besselJOrderZero hμ hm
  have hJ1z : besselJ (μ + 1) z ≠ 0 :=
    besselJ_add_one_ne_zero_of_besselJ_eq_zero hμ0 hz_pos hJz
  have h_deriv : HasDerivAt (besselJ μ) (-besselJ (μ + 1) z) z :=
    (Real.hasDerivAt_besselJ μ hz_pos).congr_deriv (by simp [hJz])
  have h_num_cont : Continuous (fun k : ℝ ↦ k * besselJ (μ + 1) k) :=
    continuous_id.mul (continuous_besselJ_of_nonneg (by linarith))
  have h_num_lim : Tendsto (fun k : ℝ ↦ k * besselJ (μ + 1) k) (𝓝[≠] z)
      (𝓝 (z * besselJ (μ + 1) z)) :=
    h_num_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_lim : (- -besselJ (μ + 1) z) / (z * besselJ (μ + 1) z) = 1 / z := by
    field_simp [hJ1z]
  rw [← h_lim]
  exact h_deriv.tendsto_slope.neg.div h_num_lim (mul_ne_zero (ne_of_gt hz_pos) hJ1z)

/-- Left-hand pole limit $\lim_{k \to j_{\nu+l, m}^-} \widetilde{h}_{\nu+l}(k) = +\infty$ for
$\nu \ge 0$ and $m \ge 1$ (`Robin_spectral.tex`, lines 515, 563). -/
theorem tendsto_tildeH_nhdsLT_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    Tendsto (tildeH ν l) (𝓝[<] (besselJOrderZero (ν + (l : ℝ)) m)) atTop := by
  let μ := ν + (l : ℝ)
  have hμ0 : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
  let z := besselJOrderZero μ m
  have hz_pos : 0 < z := Real.besselJOrderZero_pos (by linarith) hm
  have hJz : besselJ μ z = 0 := Real.besselJ_besselJOrderZero (by linarith) hm
  have h_ratio_slope :=
    (tendsto_neg_slope_besselJ_div hμ0 hm).mono_left (nhdsLT_le_nhdsNE z)
  have h_sub_pos : Tendsto (fun k : ℝ ↦ z - k) (𝓝[<] z) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun k : ℝ ↦ z - k) (𝓝 z) (𝓝 (z - z)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : k < z) using sub_pos.mpr hk
  let R : ℝ → ℝ := fun k ↦ besselJ μ k / (k * besselJ (μ + 1) k)
  have hR_eq : ∀ k, R k = (z - k) * (-slope (besselJ μ) z k / (k * besselJ (μ + 1) k)) := by
    intro k
    by_cases hkz : k = z
    · simp [R, hkz, hJz]
    · have hne : k - z ≠ 0 := sub_ne_zero.mpr hkz
      dsimp [R, slope]
      rw [hJz, sub_zero]
      field_simp [hne]
      ring
  have hR_nhds : Tendsto R (𝓝[<] z) (𝓝 0) := by
    rw [show R = fun k ↦ (z - k) * (-slope (besselJ μ) z k / (k * besselJ (μ + 1) k))
      from funext hR_eq]
    simpa using (h_sub_pos.mono_right nhdsWithin_le_nhds).mul h_ratio_slope
  have hR_pos : ∀ᶠ k in 𝓝[<] z, 0 < R k := by
    filter_upwards [self_mem_nhdsWithin,
      h_ratio_slope.eventually (lt_mem_nhds (one_div_pos.mpr hz_pos))] with k (hk : k < z) hpos
    rw [hR_eq k]
    exact mul_pos (sub_pos.mpr hk) hpos
  have hR_gt : Tendsto R (𝓝[<] z) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within R hR_nhds hR_pos
  have h_sub_l : Tendsto (fun k ↦ (R k)⁻¹ - (l : ℝ)) (𝓝[<] z) atTop :=
    Tendsto.atTop_add (tendsto_inv_nhdsGT_zero.comp hR_gt) tendsto_const_nhds
  refine h_sub_l.congr' ?_
  filter_upwards [(lt_mem_nhds hz_pos).filter_mono nhdsWithin_le_nhds] with k hk_pos
  rw [tildeH_of_ne_zero ν l (ne_of_gt hk_pos)]
  dsimp [R]
  rw [inv_div]

/-- Right-hand pole limit $\lim_{k \to j_{\nu+l, m}^+} \widetilde{h}_{\nu+l}(k) = -\infty$ for
$\nu \ge 0$ and $m \ge 1$ (`Robin_spectral.tex`, lines 515, 563). -/
theorem tendsto_tildeH_nhdsGT_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    Tendsto (tildeH ν l) (𝓝[>] (besselJOrderZero (ν + (l : ℝ)) m)) atBot := by
  let μ := ν + (l : ℝ)
  have hμ0 : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
  let z := besselJOrderZero μ m
  have hz_pos : 0 < z := Real.besselJOrderZero_pos (by linarith) hm
  have hJz : besselJ μ z = 0 := Real.besselJ_besselJOrderZero (by linarith) hm
  have h_ratio_slope :=
    (tendsto_neg_slope_besselJ_div hμ0 hm).mono_left (nhdsGT_le_nhdsNE z)
  have h_sub_pos : Tendsto (fun k : ℝ ↦ k - z) (𝓝[>] z) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun k : ℝ ↦ k - z) (𝓝 z) (𝓝 (z - z)) :=
        tendsto_id.sub tendsto_const_nhds
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : z < k) using sub_pos.mpr hk
  let negR : ℝ → ℝ := fun k ↦ -besselJ μ k / (k * besselJ (μ + 1) k)
  have hnegR_eq :
      ∀ k, negR k = (k - z) * (-slope (besselJ μ) z k / (k * besselJ (μ + 1) k)) := by
    intro k
    by_cases hkz : k = z
    · simp [negR, hkz, hJz]
    · have hne : k - z ≠ 0 := sub_ne_zero.mpr hkz
      dsimp [negR, slope]
      rw [hJz, sub_zero]
      field_simp [hne]
  have hnegR_nhds : Tendsto negR (𝓝[>] z) (𝓝 0) := by
    rw [show negR = fun k ↦ (k - z) * (-slope (besselJ μ) z k / (k * besselJ (μ + 1) k))
      from funext hnegR_eq]
    simpa using (h_sub_pos.mono_right nhdsWithin_le_nhds).mul h_ratio_slope
  have hnegR_pos : ∀ᶠ k in 𝓝[>] z, 0 < negR k := by
    filter_upwards [self_mem_nhdsWithin,
      h_ratio_slope.eventually (lt_mem_nhds (one_div_pos.mpr hz_pos))] with k (hk : z < k) hpos
    rw [hnegR_eq k]
    exact mul_pos (sub_pos.mpr hk) hpos
  have hnegR_gt : Tendsto negR (𝓝[>] z) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within negR hnegR_nhds hnegR_pos
  have h_inv : Tendsto (fun k ↦ -(negR k)⁻¹) (𝓝[>] z) atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hnegR_gt)
  have h_sub_l : Tendsto (fun k ↦ -(negR k)⁻¹ + -(l : ℝ)) (𝓝[>] z) atBot :=
    Tendsto.atBot_add h_inv tendsto_const_nhds
  refine h_sub_l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : z < k)
  rw [tildeH_of_ne_zero ν l (ne_of_gt (lt_trans hz_pos hk))]
  dsimp [negR]
  rw [inv_div, div_neg, neg_neg, sub_eq_add_neg]

/-- The Turán quadratic expression
$k^2 (J_{\mu+1}(k)^2 - J_\mu(k) J_{\mu+2}(k))$ whose derivative with respect to $k > 0$ is
$2 k J_{\mu+1}(k)^2$. -/
private noncomputable def besselTuranQuad (μ k : ℝ) : ℝ :=
  (k * besselJ (μ + 1) k) ^ 2 - (k * besselJ μ k) * (k * besselJ (μ + 2) k)

private theorem besselTuranQuad_zero (μ : ℝ) :
    besselTuranQuad μ 0 = 0 := by
  simp [besselTuranQuad]

private theorem hasDerivAt_mul_besselJ (μ : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x : ℝ ↦ x * besselJ μ x)
      ((μ + 1) * besselJ μ k - k * besselJ (μ + 1) k) k := by
  have hk_ne : k ≠ 0 := ne_of_gt hk
  refine ((hasDerivAt_id' k).mul (Real.hasDerivAt_besselJ μ hk)).congr_deriv ?_
  field_simp [hk_ne]
  ring

private theorem hasDerivAt_besselTuranQuad (μ : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (besselTuranQuad μ) (2 * k * besselJ (μ + 1) k ^ 2) k := by
  have h1 := (hasDerivAt_mul_besselJ_add_one μ hk).pow 2
  have h2 := hasDerivAt_mul_besselJ μ hk
  have h3 : HasDerivAt (fun x : ℝ ↦ x * besselJ (μ + 2) x)
      (k * besselJ (μ + 1) k - (μ + 1) * besselJ (μ + 2) k) k := by
    have h := hasDerivAt_mul_besselJ_add_one (μ + 1) hk
    rwa [show μ + 1 + 1 = μ + 2 by ring] at h
  have hrec : 2 * (μ + 1) * besselJ (μ + 1) k =
      k * besselJ μ k + k * besselJ (μ + 2) k := by
    have h := Real.two_mul_self_mul_besselJ (μ + 1) k
    rwa [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring] at h
  refine (h1.sub (h2.mul h3)).congr_deriv ?_
  calc
    2 * (k * besselJ (μ + 1) k) ^ (2 - 1) * (k * besselJ μ k - μ * besselJ (μ + 1) k) -
        (((μ + 1) * besselJ μ k - k * besselJ (μ + 1) k) * (k * besselJ (μ + 2) k) +
          k * besselJ μ k * (k * besselJ (μ + 1) k - (μ + 1) * besselJ (μ + 2) k))
        = k * besselJ (μ + 1) k *
            ((k * besselJ μ k + k * besselJ (μ + 2) k) - 2 * μ * besselJ (μ + 1) k) := by
          ring
    _ = k * besselJ (μ + 1) k *
          (2 * (μ + 1) * besselJ (μ + 1) k - 2 * μ * besselJ (μ + 1) k) := by
          rw [← hrec]
    _ = 2 * k * besselJ (μ + 1) k ^ 2 := by ring

private theorem continuous_besselTuranQuad {μ : ℝ} (hμ : 0 ≤ μ) :
    Continuous (besselTuranQuad μ) := by
  have h0 : Continuous (besselJ μ) := continuous_besselJ_of_nonneg hμ
  have h1 : Continuous (besselJ (μ + 1)) := continuous_besselJ_of_nonneg (by linarith)
  have h2 : Continuous (besselJ (μ + 2)) := continuous_besselJ_of_nonneg (by linarith)
  unfold besselTuranQuad
  fun_prop

/-- Turán's strict inequality $J_\mu(k) J_{\mu+2}(k) < J_{\mu+1}(k)^2$ for Bessel functions with
$\mu \ge 0$ and $k > 0$ (`Robin_spectral.tex`, line 621; Lorch Theorem A). -/
theorem besselJ_turan_pos {μ k : ℝ} (hμ : 0 ≤ μ) (hk : 0 < k) :
    0 < besselJ (μ + 1) k ^ 2 - besselJ μ k * besselJ (μ + 2) k := by
  have hμ1 : -1 < μ + 1 := by linarith
  have h_cont : Continuous (besselTuranQuad μ) := continuous_besselTuranQuad hμ
  have h_mono : MonotoneOn (besselTuranQuad μ) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) h_cont.continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_besselTuranQuad μ hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_besselTuranQuad μ hx).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hx)) (sq_nonneg _)
  let z1 := besselJOrderZero (μ + 1) 1
  have hz1_pos : 0 < z1 := Real.besselJOrderZero_pos hμ1 le_rfl
  have h_strict : StrictMonoOn (besselTuranQuad μ) (Icc 0 z1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 z1) h_cont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_besselTuranQuad μ hx.1).deriv]
    have hJ1 : 0 < besselJ (μ + 1) x := Real.besselJ_pos_of_pos_of_lt_first_zero hμ1 hx.1 hx.2
    exact mul_pos (mul_pos (by norm_num) hx.1) (sq_pos_of_pos hJ1)
  have h_quad_pos : 0 < besselTuranQuad μ k := by
    rcases le_or_gt k z1 with hkz | hkz
    · have hlt := h_strict ⟨le_rfl, le_of_lt hz1_pos⟩ ⟨le_of_lt hk, hkz⟩ hk
      rwa [besselTuranQuad_zero] at hlt
    · have hlt := h_strict ⟨le_rfl, le_of_lt hz1_pos⟩ ⟨le_of_lt hz1_pos, le_rfl⟩ hz1_pos
      rw [besselTuranQuad_zero] at hlt
      exact lt_of_lt_of_le hlt (h_mono (le_of_lt hz1_pos) (le_of_lt hk) (le_of_lt hkz))
  have h_eq : besselTuranQuad μ k =
      k ^ 2 * (besselJ (μ + 1) k ^ 2 - besselJ μ k * besselJ (μ + 2) k) := by
    unfold besselTuranQuad
    ring
  rw [h_eq] at h_quad_pos
  exact pos_of_mul_pos_right h_quad_pos (sq_nonneg k)

/-- Exact difference identity between $\widetilde{h}_{\nu+l}(k)$ and
$\widetilde{h}_{\nu+l+1}(k)$ at any $k \neq 0$ where $J_{\nu+l}(k) \neq 0$ and
$J_{\nu+l+1}(k) \neq 0$. -/
theorem tildeH_sub_tildeH_succ (ν : ℝ) (l : ℕ) {k : ℝ} (hk : k ≠ 0)
    (hJ0 : besselJ (ν + (l : ℝ)) k ≠ 0) (hJ1 : besselJ (ν + (l : ℝ) + 1) k ≠ 0) :
    tildeH ν l k - tildeH ν (l + 1) k =
      1 + k * (besselJ (ν + (l : ℝ) + 1) k ^ 2 -
          besselJ (ν + (l : ℝ)) k * besselJ (ν + (l : ℝ) + 2) k) /
        (besselJ (ν + (l : ℝ)) k * besselJ (ν + (l : ℝ) + 1) k) := by
  rw [tildeH_of_ne_zero ν l hk, tildeH_of_ne_zero ν (l + 1) hk]
  push_cast
  have h1 : ν + ((l : ℝ) + 1) + 1 = ν + (l : ℝ) + 2 := by ring
  have h2 : ν + ((l : ℝ) + 1) = ν + (l : ℝ) + 1 := by ring
  rw [h1, h2]
  field_simp [hJ0, hJ1]
  ring

/-- Lorch Theorem A (`Robin_spectral.tex`, line 621): for $\nu \ge 0$, $l \in \mathbb{N}$, and
$k > 0$ with $J_{\nu+l}(k) J_{\nu+l+1}(k) > 0$,
$\widetilde{h}_{\nu+l+1}(k) < \widetilde{h}_{\nu+l}(k)$. -/
theorem tildeH_succ_lt_tildeH_of_mul_pos {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {k : ℝ} (hk : 0 < k)
    (hmul : 0 < besselJ (ν + (l : ℝ)) k * besselJ (ν + (l : ℝ) + 1) k) :
    tildeH ν (l + 1) k < tildeH ν l k := by
  have hμ : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
  have hJ0 : besselJ (ν + (l : ℝ)) k ≠ 0 := left_ne_zero_of_mul (ne_of_gt hmul)
  have hJ1 : besselJ (ν + (l : ℝ) + 1) k ≠ 0 := right_ne_zero_of_mul (ne_of_gt hmul)
  have hdiff := tildeH_sub_tildeH_succ ν l (ne_of_gt hk) hJ0 hJ1
  have hturan := besselJ_turan_pos hμ hk
  have h_quot_pos :
      0 < k * (besselJ (ν + (l : ℝ) + 1) k ^ 2 -
          besselJ (ν + (l : ℝ)) k * besselJ (ν + (l : ℝ) + 2) k) /
        (besselJ (ν + (l : ℝ)) k * besselJ (ν + (l : ℝ) + 1) k) :=
    div_pos (mul_pos hk hturan) hmul
  linarith

/-- Whenever $k > 0$, $J_{\nu+l}(k) \neq 0$, and $\widetilde{h}_{\nu+l}(k) > -l$, we have
$\widetilde{h}_{\nu+l+1}(k) < \widetilde{h}_{\nu+l}(k)$ (`Robin_spectral.tex`, line 621). -/
theorem tildeH_succ_lt_tildeH_of_neg_natCast_lt {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {k : ℝ}
    (hk : 0 < k) (hJ0 : besselJ (ν + (l : ℝ)) k ≠ 0) (hgt : -(l : ℝ) < tildeH ν l k) :
    tildeH ν (l + 1) k < tildeH ν l k := by
  rw [tildeH_of_ne_zero ν l (ne_of_gt hk)] at hgt
  have h_div_pos : 0 < k * besselJ (ν + (l : ℝ) + 1) k / besselJ (ν + (l : ℝ)) k := by linarith
  have h_prod_pos :
      0 < (k * besselJ (ν + (l : ℝ) + 1) k / besselJ (ν + (l : ℝ)) k) *
        besselJ (ν + (l : ℝ)) k ^ 2 :=
    mul_pos h_div_pos (sq_pos_of_ne_zero hJ0)
  have h_eq :
      (k * besselJ (ν + (l : ℝ) + 1) k / besselJ (ν + (l : ℝ)) k) *
          besselJ (ν + (l : ℝ)) k ^ 2 =
        k * (besselJ (ν + (l : ℝ)) k * besselJ (ν + (l : ℝ) + 1) k) := by
    field_simp [hJ0]
  rw [h_eq] at h_prod_pos
  have hmul : 0 < besselJ (ν + (l : ℝ)) k * besselJ (ν + (l : ℝ) + 1) k :=
    pos_of_mul_pos_right h_prod_pos (le_of_lt hk)
  exact tildeH_succ_lt_tildeH_of_mul_pos hν l hk hmul

/-! ## Section 3.2: Modified Bessel Robin Characteristic Function $\widehat{h}_{\nu+l}$ -/

/-- Continuity of the negative-spectrum Robin characteristic function $\widehat{h}_{\nu+l}$ on
$\mathbb{R}$ for $\nu \ge 0$ (`Robin_spectral.tex`, line 538). -/
theorem continuous_hatH {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) :
    Continuous (hatH ν l) := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have h_eq : hatH ν l = fun k : ℝ ↦ -k * besselIRatio (ν + (l : ℝ)) k - (l : ℝ) :=
    funext (hatH_def ν l)
  rw [h_eq]
  exact (continuous_id.neg.mul (Real.continuous_besselIRatio hμ)).sub continuous_const

/-- Strict decrease of $\widehat{h}_{\nu+l}$ on $[0, \infty)$ for $\nu \ge 0$
(`Robin_spectral.tex`, line 538; Lorch Theorem C). -/
theorem strictAntiOn_hatH_Ici {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) :
    StrictAntiOn (hatH ν l) (Ici 0) := by
  let μ := ν + (l : ℝ)
  have hμ0 : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
  have hμ1 : -1 < μ := by linarith
  have hμ2 : -1 / 2 ≤ μ := by linarith
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [hatH_def, hatH_def]
  have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
  have hR_nonneg : 0 ≤ besselIRatio μ x := Real.besselIRatio_nonneg hμ1 hx
  have hR_lt : besselIRatio μ x < besselIRatio μ y :=
    Real.strictMono_besselIRatio hμ2 hxy
  have h1 : x * besselIRatio μ x ≤ y * besselIRatio μ x :=
    mul_le_mul_of_nonneg_right (le_of_lt hxy) hR_nonneg
  have h2 : y * besselIRatio μ x < y * besselIRatio μ y :=
    mul_lt_mul_of_pos_left hR_lt hy_pos
  linarith

/-- For $\nu \ge 0$ and $k > 0$, $\widehat{h}_{\nu+l}(k) < -l$ (`Robin_spectral.tex`, line 538). -/
theorem hatH_lt_neg_natCast {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {k : ℝ} (hk : 0 < k) :
    hatH ν l k < -(l : ℝ) := by
  have h := strictAntiOn_hatH_Ici hν l (le_refl (0 : ℝ)) (le_of_lt hk) hk
  rwa [hatH_zero] at h

/-- Limit $\lim_{k \to +\infty} \widehat{h}_{\nu+l}(k) = -\infty$ (`Robin_spectral.tex`,
line 659). -/
theorem tendsto_hatH_atTop (ν : ℝ) (l : ℕ) :
    Tendsto (hatH ν l) atTop atBot := by
  have hR : ∀ᶠ k in atTop, (1 / 2 : ℝ) < besselIRatio (ν + (l : ℝ)) k :=
    (Real.tendsto_besselIRatio_atTop (ν + (l : ℝ))).eventually (lt_mem_nhds (by norm_num))
  have h_lin : Tendsto (fun k : ℝ ↦ -(1 / 2 : ℝ) * k - (l : ℝ)) atTop atBot := by
    refine Tendsto.atBot_add ?_ tendsto_const_nhds
    exact tendsto_id.const_mul_atTop_of_neg (by norm_num)
  refine tendsto_atBot_mono' atTop ?_ h_lin
  filter_upwards [hR, eventually_ge_atTop (0 : ℝ)] with k hkR hk0
  rw [hatH_def]
  nlinarith

/-- Three-term recurrence relation for the modified Bessel ratio
$I_{\mu+2}(k) / I_{\mu+1}(k) = (I_{\mu+1}(k) / I_\mu(k))^{-1} - 2(\mu + 1) / k$ for $\mu > -1$ and
$k > 0$. -/
theorem besselIRatio_add_one {μ k : ℝ} (hμ : -1 < μ) (hk : 0 < k) :
    besselIRatio (μ + 1) k = (besselIRatio μ k)⁻¹ - 2 * (μ + 1) / k := by
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hμ1 : -1 < μ + 1 := by linarith
  have hI1 : besselI (μ + 1) k ≠ 0 := ne_of_gt (Real.besselI_pos hμ1 hk)
  have hrec : besselI μ k - besselI (μ + 2) k =
      2 * (μ + 1) / k * besselI (μ + 1) k := by
    have h := Real.besselI_sub_besselI (μ + 1) hk_ne
    rwa [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring] at h
  rw [Real.besselIRatio_eq_div (μ + 1) hk, Real.besselIRatio_eq_div μ hk,
    show μ + 1 + 1 = μ + 2 by ring, inv_div]
  apply mul_left_cancel₀ hI1
  calc
    besselI (μ + 1) k * (besselI (μ + 2) k / besselI (μ + 1) k)
        = besselI (μ + 2) k := mul_div_cancel₀ _ hI1
    _ = besselI μ k - 2 * (μ + 1) / k * besselI (μ + 1) k := by linarith
    _ = besselI (μ + 1) k * (besselI μ k / besselI (μ + 1) k - 2 * (μ + 1) / k) := by
          field_simp [hI1]

/-- Exact difference identity between $\widehat{h}_{\nu+l}(k)$ and $\widehat{h}_{\nu+l+1}(k)$ in
terms of the Riccati derivative of `besselIRatio` (`Robin_spectral.tex`, line 651;
Freitas–Laugesen Lemma 10). -/
theorem hatH_sub_hatH_succ {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {k : ℝ} (hk : 0 < k) :
    hatH ν l k - hatH ν (l + 1) k =
      k / besselIRatio (ν + (l : ℝ)) k * deriv (besselIRatio (ν + (l : ℝ))) k := by
  let μ := ν + (l : ℝ)
  have hμ : -1 < μ := by
    have : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hR_ne : besselIRatio μ k ≠ 0 := ne_of_gt (Real.besselIRatio_pos hμ hk)
  have h_shift : ν + ((l + 1 : ℕ) : ℝ) = μ + 1 := by
    dsimp [μ]
    push_cast
    ring
  rw [hatH_def, hatH_def, h_shift, besselIRatio_add_one hμ hk,
    (Real.hasDerivAt_besselIRatio hμ hk_ne).deriv]
  dsimp only [μ] at hR_ne ⊢
  push_cast
  field_simp [hk_ne, hR_ne]
  ring

/-- Freitas–Laugesen Lemma 10 (`Robin_spectral.tex`, line 651): for $\nu \ge 0$,
$l \in \mathbb{N}$, and $k > 0$, $\widehat{h}_{\nu+l+1}(k) < \widehat{h}_{\nu+l}(k)$. -/
theorem hatH_succ_lt_hatH {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {k : ℝ} (hk : 0 < k) :
    hatH ν (l + 1) k < hatH ν l k := by
  let μ := ν + (l : ℝ)
  have hμ0 : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
  have hdiff := hatH_sub_hatH_succ hν l hk
  have hR_pos : 0 < besselIRatio μ k := Real.besselIRatio_pos (by linarith) hk
  have hd_pos : 0 < deriv (besselIRatio μ) k := Real.deriv_besselIRatio_pos (by linarith) k
  have h_pos : 0 < k / besselIRatio μ k * deriv (besselIRatio μ) k :=
    mul_pos (div_pos hk hR_pos) hd_pos
  linarith

/-! ## Section 3.3: Characteristic Roots $k_{\nu+l, m}$ and $\widehat{k}_{\nu+l, 1}$ -/

/-- Existence and uniqueness of the first positive root $k_{\nu+l, 1} \in (0, j_{\nu+l, 1})$ of
$\widetilde{h}_{\nu+l}(k) = \alpha$ when $\alpha > -l$ and $\nu \ge 0$ (`Robin_spectral.tex`,
Theorem 1.1(a),(d) and Section 3, lines 227, 244, 583). -/
theorem existsUnique_tildeH_eq_Ioo_first_zero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ}
    (hα : -(l : ℝ) < α) :
    ∃! k, k ∈ Ioo 0 (besselJOrderZero (ν + (l : ℝ)) 1) ∧ tildeH ν l k = α := by
  let z1 := besselJOrderZero (ν + (l : ℝ)) 1
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have hz1_pos : 0 < z1 := Real.besselJOrderZero_pos hμ le_rfl
  have h_lim := tendsto_tildeH_nhdsLT_besselJOrderZero hν l (m := 1) le_rfl
  have h_ev : ∀ᶠ k in 𝓝[<] z1, k ∈ Ioo 0 z1 ∧ α ≤ tildeH ν l k :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hz1_pos) (h_lim.eventually_ge_atTop α)
  rcases h_ev.exists with ⟨b, hb_mem, hαb⟩
  have h_cont : ContinuousOn (tildeH ν l) (Icc 0 b) :=
    (continuousOn_tildeH_Ico_first_zero hν l).mono (fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hb_mem.2⟩)
  have h_ivt : α ∈ tildeH ν l '' Icc 0 b := by
    apply intermediate_value_Icc (le_of_lt hb_mem.1) h_cont
    rw [tildeH_zero]
    exact ⟨le_of_lt hα, hαb⟩
  rcases h_ivt with ⟨k, hk_mem, hfk⟩
  have hk_ne : k ≠ 0 := by
    rintro rfl
    rw [tildeH_zero] at hfk
    exact ne_of_lt hα hfk
  have hk_Ioo : k ∈ Ioo 0 z1 :=
    ⟨lt_of_le_of_ne hk_mem.1 (Ne.symm hk_ne), lt_of_le_of_lt hk_mem.2 hb_mem.2⟩
  refine ⟨k, ⟨hk_Ioo, hfk⟩, ?_⟩
  rintro y ⟨hy_Ioo, hfy⟩
  exact (strictMonoOn_tildeH_Ico_first_zero hν l).injOn
    ⟨le_of_lt hy_Ioo.1, hy_Ioo.2⟩ ⟨le_of_lt hk_Ioo.1, hk_Ioo.2⟩ (hfy.trans hfk.symm)

/-- Existence and uniqueness of the $m$-th positive root
$k_{\nu+l, m} \in (j_{\nu+l, m-1}, j_{\nu+l, m})$ of $\widetilde{h}_{\nu+l}(k) = \alpha$ for any
$\alpha \in \mathbb{R}$, $m \ge 2$, and $\nu \ge 0$ (`Robin_spectral.tex`, Theorem 1.1(a),(d) and
Section 3, lines 227, 244, 583–585). -/
theorem existsUnique_tildeH_eq_Ioo_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃! k, k ∈ Ioo (besselJOrderZero (ν + (l : ℝ)) (m - 1))
        (besselJOrderZero (ν + (l : ℝ)) m) ∧
      tildeH ν l k = α := by
  let μ := ν + (l : ℝ)
  have hμ : -1 < μ := by
    have : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  let a := besselJOrderZero μ (m - 1)
  let b := besselJOrderZero μ m
  have hab : a < b := Real.strictMono_besselJOrderZero hμ (by omega)
  have h_bot := tendsto_tildeH_nhdsGT_besselJOrderZero hν l (m := m - 1) (by omega)
  have h_top := tendsto_tildeH_nhdsLT_besselJOrderZero hν l (m := m) (by omega)
  rcases (Filter.Eventually.and (Ioo_mem_nhdsGT hab)
    (h_bot.eventually_le_atBot α)).exists with ⟨x1, hx1_Ioo, hx1_le⟩
  rcases (Filter.Eventually.and (Ioo_mem_nhdsLT hab)
    (h_top.eventually_ge_atTop α)).exists with ⟨x2, hx2_Ioo, hx2_ge⟩
  have h_sub : uIcc x1 x2 ⊆ Ioo a b := fun x hx ↦
    ⟨lt_of_lt_of_le (lt_min hx1_Ioo.1 hx2_Ioo.1) hx.1,
      lt_of_le_of_lt hx.2 (max_lt hx1_Ioo.2 hx2_Ioo.2)⟩
  have h_cont : ContinuousOn (tildeH ν l) (uIcc x1 x2) :=
    (continuousOn_tildeH_Ioo_besselJOrderZero hν l (by omega)).mono h_sub
  have h_ivt : α ∈ tildeH ν l '' uIcc x1 x2 :=
    intermediate_value_uIcc h_cont (mem_uIcc_of_le hx1_le hx2_ge)
  rcases h_ivt with ⟨k, hk_uIcc, hfk⟩
  have hk_Ioo : k ∈ Ioo a b := h_sub hk_uIcc
  refine ⟨k, ⟨hk_Ioo, hfk⟩, ?_⟩
  rintro y ⟨hy_Ioo, hfy⟩
  exact (strictMonoOn_tildeH_Ioo_besselJOrderZero hν l (by omega)).injOn
    hy_Ioo hk_Ioo (hfy.trans hfk.symm)

/-- Existence and uniqueness of the positive root $\widehat{k}_{\nu+l, 1} \in (0, \infty)$ of
$\widehat{h}_{\nu+l}(k) = \alpha$ when $\alpha < -l$ and $\nu \ge 0$ (`Robin_spectral.tex`,
Theorem 1.1(a),(e) and Section 3, lines 227, 538, 585). -/
theorem existsUnique_hatH_eq_Ioi {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ} (hα : α < -(l : ℝ)) :
    ∃! k, k ∈ Ioi (0 : ℝ) ∧ hatH ν l k = α := by
  have h_bot := tendsto_hatH_atTop ν l
  rcases ((eventually_gt_atTop (0 : ℝ)).and (h_bot.eventually_le_atBot α)).exists with
    ⟨b, hb_pos, hfb⟩
  have h_ivt : α ∈ hatH ν l '' Icc 0 b := by
    apply intermediate_value_Icc' (le_of_lt hb_pos) (continuous_hatH hν l).continuousOn
    rw [hatH_zero]
    exact ⟨hfb, le_of_lt hα⟩
  rcases h_ivt with ⟨k, hk_Icc, hfk⟩
  have hk_pos : 0 < k := by
     refine lt_of_le_of_ne hk_Icc.1 ?_
     rintro rfl
     rw [hatH_zero] at hfk
     exact ne_of_gt hα hfk
  refine ⟨k, ⟨hk_pos, hfk⟩, ?_⟩
  rintro y ⟨hy_pos, hfy⟩
  exact (strictAntiOn_hatH_Ici hν l).injOn (le_of_lt hy_pos) (le_of_lt hk_pos) (hfy.trans hfk.symm)

/-- The $m$-th positive-spectrum Robin characteristic root $k_{\nu+l, m}$ solving
$\widetilde{h}_{\nu+l}(k) = \alpha$ (or $k J_{\nu+l+1}(k) - (\alpha + l) J_{\nu+l}(k) = 0$) in
$(0, j_{\nu+l, 1})$ for $m = 1$ (when $\alpha > -l$, and $0$ when $\alpha \le -l$) and in
$(j_{\nu+l, m-1}, j_{\nu+l, m})$ for $m \ge 2$ (`Robin_spectral.tex`, Theorem 1.1(a),(d) and
Section 3, lines 227, 244, 583–585). -/
noncomputable def robinRootPos (ν : ℝ) (l : ℕ) (α : ℝ) (m : ℕ) : ℝ := by
  classical
  exact if m = 0 then 0
  else if m = 1 then
    if h : -(l : ℝ) < α ∧ ∃ k ∈ Ioo 0 (besselJOrderZero (ν + (l : ℝ)) 1), tildeH ν l k = α then
      Classical.choose h.2
    else 0
  else
    if h : ∃ k ∈ Ioo (besselJOrderZero (ν + (l : ℝ)) (m - 1))
        (besselJOrderZero (ν + (l : ℝ)) m), tildeH ν l k = α then
      Classical.choose h
    else 0

/-- The negative-spectrum Robin characteristic root $\widehat{k}_{\nu+l, 1} > 0$ solving
$\widehat{h}_{\nu+l}(k) = \alpha$ (or $\alpha I_{\nu+l}(k) + l I_{\nu+l}(k) + k I_{\nu+l+1}(k) = 0$)
when $\alpha < -l$, and $0$ otherwise (`Robin_spectral.tex`, Theorem 1.1(a),(e) and Section 3,
lines 227, 585). -/
noncomputable def robinRootNeg (ν : ℝ) (l : ℕ) (α : ℝ) : ℝ := by
  classical
  exact if h : α < -(l : ℝ) ∧ ∃ k ∈ Ioi (0 : ℝ), hatH ν l k = α then
    Classical.choose h.2
  else 0

@[simp]
theorem robinRootPos_zero (ν : ℝ) (l : ℕ) (α : ℝ) :
    robinRootPos ν l α 0 = 0 := by
  simp [robinRootPos]

theorem robinRootPos_one_of_le (ν : ℝ) (l : ℕ) {α : ℝ} (hα : α ≤ -(l : ℝ)) :
    robinRootPos ν l α 1 = 0 := by
  have hnot : ¬ (-(l : ℝ) < α) := not_lt.mpr hα
  simp only [robinRootPos, one_ne_zero, ↓reduceIte, hnot, false_and, ↓reduceDIte]

@[simp]
theorem robinRootPos_one_neg_natCast (ν : ℝ) (l : ℕ) :
    robinRootPos ν l (-(l : ℝ)) 1 = 0 :=
  robinRootPos_one_of_le ν l le_rfl

theorem robinRootPos_one_mem_Ioo_and_tildeH_eq {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ}
    (hα : -(l : ℝ) < α) :
    robinRootPos ν l α 1 ∈ Ioo 0 (besselJOrderZero (ν + (l : ℝ)) 1) ∧
      tildeH ν l (robinRootPos ν l α 1) = α := by
  obtain ⟨k, hk, _⟩ := existsUnique_tildeH_eq_Ioo_first_zero hν l hα
  have hex : ∃ k ∈ Ioo 0 (besselJOrderZero (ν + (l : ℝ)) 1), tildeH ν l k = α :=
    ⟨k, hk.1, hk.2⟩
  have hcond : -(l : ℝ) < α ∧ ∃ k ∈ Ioo 0 (besselJOrderZero (ν + (l : ℝ)) 1), tildeH ν l k = α :=
    ⟨hα, hex⟩
  have h_def : robinRootPos ν l α 1 = Classical.choose hex := by
    simp only [robinRootPos, one_ne_zero, ↓reduceIte, hcond, and_self, ↓reduceDIte]
  rw [h_def]
  exact Classical.choose_spec hex

theorem robinRootPos_one_mem_Ioo {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ} (hα : -(l : ℝ) < α) :
    robinRootPos ν l α 1 ∈ Ioo 0 (besselJOrderZero (ν + (l : ℝ)) 1) :=
  (robinRootPos_one_mem_Ioo_and_tildeH_eq hν l hα).1

theorem robinRootPos_one_pos {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ} (hα : -(l : ℝ) < α) :
    0 < robinRootPos ν l α 1 :=
  (robinRootPos_one_mem_Ioo hν l hα).1

theorem robinRootPos_one_lt_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ}
    (hα : -(l : ℝ) < α) :
    robinRootPos ν l α 1 < besselJOrderZero (ν + (l : ℝ)) 1 :=
  (robinRootPos_one_mem_Ioo hν l hα).2

theorem robinRootPos_one_nonneg {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ) :
    0 ≤ robinRootPos ν l α 1 := by
  rcases le_or_gt α (-(l : ℝ)) with hα | hα
  · rw [robinRootPos_one_of_le ν l hα]
  · exact le_of_lt (robinRootPos_one_pos hν l hα)

theorem tildeH_robinRootPos_one {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ} (hα : -(l : ℝ) < α) :
    tildeH ν l (robinRootPos ν l α 1) = α :=
  (robinRootPos_one_mem_Ioo_and_tildeH_eq hν l hα).2

theorem robinBesselResidual_robinRootPos_one {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ}
    (hα : -(l : ℝ) < α) :
    robinBesselResidual ν l α (robinRootPos ν l α 1) = 0 := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have hk := robinRootPos_one_mem_Ioo hν l hα
  have hJ : besselJ (ν + (l : ℝ)) (robinRootPos ν l α 1) ≠ 0 :=
    ne_of_gt (Real.besselJ_pos_of_pos_of_lt_first_zero hμ hk.1 hk.2)
  exact (tildeH_eq_iff_robinBesselResidual_eq_zero (ne_of_gt hk.1) hJ).mp
    (tildeH_robinRootPos_one hν l hα)

theorem eq_robinRootPos_one_of_tildeH_eq {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α k : ℝ}
    (hα : -(l : ℝ) < α) (hk : k ∈ Ioo 0 (besselJOrderZero (ν + (l : ℝ)) 1))
    (heq : tildeH ν l k = α) :
    k = robinRootPos ν l α 1 := by
  have hr := robinRootPos_one_mem_Ioo_and_tildeH_eq hν l hα
  exact (strictMonoOn_tildeH_Ico_first_zero hν l).injOn
    ⟨le_of_lt hk.1, hk.2⟩ ⟨le_of_lt hr.1.1, hr.1.2⟩ (heq.trans hr.2.symm)

theorem robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ)
    {m : ℕ} (hm : 2 ≤ m) :
    robinRootPos ν l α m ∈ Ioo (besselJOrderZero (ν + (l : ℝ)) (m - 1))
        (besselJOrderZero (ν + (l : ℝ)) m) ∧
      tildeH ν l (robinRootPos ν l α m) = α := by
  obtain ⟨k, hk, _⟩ := existsUnique_tildeH_eq_Ioo_besselJOrderZero hν l α hm
  have hex : ∃ k ∈ Ioo (besselJOrderZero (ν + (l : ℝ)) (m - 1))
      (besselJOrderZero (ν + (l : ℝ)) m), tildeH ν l k = α :=
    ⟨k, hk.1, hk.2⟩
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have h_def : robinRootPos ν l α m = Classical.choose hex := by
    simp only [robinRootPos, hm0, hm1, ↓reduceIte, hex, ↓reduceDIte]
  rw [h_def]
  exact Classical.choose_spec hex

theorem robinRootPos_mem_Ioo_of_two_le {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ) {m : ℕ}
    (hm : 2 ≤ m) :
    robinRootPos ν l α m ∈ Ioo (besselJOrderZero (ν + (l : ℝ)) (m - 1))
      (besselJOrderZero (ν + (l : ℝ)) m) :=
  (robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν l α hm).1

theorem besselJOrderZero_sub_one_lt_robinRootPos {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ)
    {m : ℕ} (hm : 2 ≤ m) :
    besselJOrderZero (ν + (l : ℝ)) (m - 1) < robinRootPos ν l α m :=
  (robinRootPos_mem_Ioo_of_two_le hν l α hm).1

theorem robinRootPos_lt_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    robinRootPos ν l α m < besselJOrderZero (ν + (l : ℝ)) m := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rcases le_or_gt α (-(l : ℝ)) with hα | hα
    · rw [robinRootPos_one_of_le ν l hα]
      exact Real.besselJOrderZero_pos hμ le_rfl
    · exact robinRootPos_one_lt_besselJOrderZero hν l hα
  · exact (robinRootPos_mem_Ioo_of_two_le hν l α hm2).2

theorem robinRootPos_pos_of_two_le {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    0 < robinRootPos ν l α m := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  exact lt_trans (Real.besselJOrderZero_pos hμ (by omega))
    (besselJOrderZero_sub_one_lt_robinRootPos hν l α hm)

theorem tildeH_robinRootPos_of_two_le {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ) {m : ℕ}
    (hm : 2 ≤ m) :
    tildeH ν l (robinRootPos ν l α m) = α :=
  (robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν l α hm).2

theorem robinBesselResidual_robinRootPos_of_two_le {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ)
    {m : ℕ} (hm : 2 ≤ m) :
    robinBesselResidual ν l α (robinRootPos ν l α m) = 0 := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have hk := robinRootPos_mem_Ioo_of_two_le hν l α hm
  have hk_pos : 0 < robinRootPos ν l α m := robinRootPos_pos_of_two_le hν l α hm
  have hJ : besselJ (ν + (l : ℝ)) (robinRootPos ν l α m) ≠ 0 :=
    besselJ_ne_zero_of_mem_Ioo_besselJOrderZero hμ (by omega) hk
  exact (tildeH_eq_iff_robinBesselResidual_eq_zero (ne_of_gt hk_pos) hJ).mp
    (tildeH_robinRootPos_of_two_le hν l α hm)

theorem eq_robinRootPos_of_tildeH_eq {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ) {m : ℕ}
    (hm : 2 ≤ m) {k : ℝ}
    (hk : k ∈ Ioo (besselJOrderZero (ν + (l : ℝ)) (m - 1)) (besselJOrderZero (ν + (l : ℝ)) m))
    (heq : tildeH ν l k = α) :
    k = robinRootPos ν l α m := by
  have hr := robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν l α hm
  exact (strictMonoOn_tildeH_Ioo_besselJOrderZero hν l (by omega)).injOn
    hk hr.1 (heq.trans hr.2.symm)

theorem robinRootNeg_of_le (ν : ℝ) (l : ℕ) {α : ℝ} (hα : -(l : ℝ) ≤ α) :
    robinRootNeg ν l α = 0 := by
  have hnot : ¬ (α < -(l : ℝ)) := not_lt.mpr hα
  simp only [robinRootNeg, hnot, false_and, ↓reduceDIte]

theorem robinRootNeg_pos_and_hatH_eq {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ}
    (hα : α < -(l : ℝ)) :
    0 < robinRootNeg ν l α ∧ hatH ν l (robinRootNeg ν l α) = α := by
  obtain ⟨k, hk, _⟩ := existsUnique_hatH_eq_Ioi hν l hα
  have hex : ∃ k ∈ Ioi (0 : ℝ), hatH ν l k = α := ⟨k, hk.1, hk.2⟩
  have hcond : α < -(l : ℝ) ∧ ∃ k ∈ Ioi (0 : ℝ), hatH ν l k = α := ⟨hα, hex⟩
  have h_def : robinRootNeg ν l α = Classical.choose hex := by
    simp only [robinRootNeg, hcond, and_self, ↓reduceDIte]
  rw [h_def]
  exact Classical.choose_spec hex

theorem robinRootNeg_pos {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ} (hα : α < -(l : ℝ)) :
    0 < robinRootNeg ν l α :=
  (robinRootNeg_pos_and_hatH_eq hν l hα).1

theorem hatH_robinRootNeg {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ} (hα : α < -(l : ℝ)) :
    hatH ν l (robinRootNeg ν l α) = α :=
  (robinRootNeg_pos_and_hatH_eq hν l hα).2

theorem robinModifiedBesselResidual_robinRootNeg {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ}
    (hα : α < -(l : ℝ)) :
    robinModifiedBesselResidual ν l α (robinRootNeg ν l α) = 0 := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  exact (hatH_eq_iff_robinModifiedBesselResidual_eq_zero hμ (robinRootNeg_pos hν l hα)).mp
    (hatH_robinRootNeg hν l hα)

theorem eq_robinRootNeg_of_hatH_eq {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α k : ℝ}
    (hα : α < -(l : ℝ)) (hk : 0 < k) (heq : hatH ν l k = α) :
    k = robinRootNeg ν l α := by
  have hr := robinRootNeg_pos_and_hatH_eq hν l hα
  exact (strictAntiOn_hatH_Ici hν l).injOn
    (le_of_lt hk) (le_of_lt hr.1) (heq.trans hr.2.symm)

/-! ### Refined Interlacing with $j_{\nu+l+1, m-1}$ and Sharp Trichotomy -/

/-- When $\alpha = -l$ and $m \ge 2$, the $m$-th positive root $k_{\nu+l, m}$ coincides with
$j_{\nu+l+1, m-1}$ (`Robin_spectral.tex`, line 625). -/
theorem robinRootPos_neg_natCast_of_two_le {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    robinRootPos ν l (-(l : ℝ)) m = besselJOrderZero (ν + (l : ℝ) + 1) (m - 1) := by
  have hz := besselJOrderZero_add_one_mem_Ioo_and_tildeH_eq hν l hm
  exact (eq_robinRootPos_of_tildeH_eq hν l (-(l : ℝ)) hm hz.1 hz.2).symm

/-- Refined upper-half interlacing (`Robin_spectral.tex`, Theorem 1.1(d) and lines 244, 627): for
$\nu \ge 0$, $m \ge 2$, and $\alpha > -l$,
$j_{\nu+l+1, m-1} < k_{\nu+l, m} < j_{\nu+l, m}$. -/
theorem besselJOrderZero_add_one_lt_robinRootPos {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ}
    (hα : -(l : ℝ) < α) {m : ℕ} (hm : 2 ≤ m) :
    besselJOrderZero (ν + (l : ℝ) + 1) (m - 1) < robinRootPos ν l α m ∧
      robinRootPos ν l α m < besselJOrderZero (ν + (l : ℝ)) m := by
  have hz := besselJOrderZero_add_one_mem_Ioo_and_tildeH_eq hν l hm
  have hr := robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν l α hm
  refine ⟨?_, hr.1.2⟩
  have hlt : tildeH ν l (besselJOrderZero (ν + (l : ℝ) + 1) (m - 1)) <
      tildeH ν l (robinRootPos ν l α m) := by
    rwa [hz.2, hr.2]
  exact ((strictMonoOn_tildeH_Ioo_besselJOrderZero hν l (by omega)).lt_iff_lt hz.1 hr.1).mp hlt

/-- Refined lower-half interlacing: for $\nu \ge 0$, $m \ge 2$, and $\alpha < -l$,
$j_{\nu+l, m-1} < k_{\nu+l, m} < j_{\nu+l+1, m-1}$. -/
theorem robinRootPos_lt_besselJOrderZero_add_one {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ}
    (hα : α < -(l : ℝ)) {m : ℕ} (hm : 2 ≤ m) :
    besselJOrderZero (ν + (l : ℝ)) (m - 1) < robinRootPos ν l α m ∧
      robinRootPos ν l α m < besselJOrderZero (ν + (l : ℝ) + 1) (m - 1) := by
  have hz := besselJOrderZero_add_one_mem_Ioo_and_tildeH_eq hν l hm
  have hr := robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν l α hm
  refine ⟨hr.1.1, ?_⟩
  have hlt : tildeH ν l (robinRootPos ν l α m) <
      tildeH ν l (besselJOrderZero (ν + (l : ℝ) + 1) (m - 1)) := by
    rwa [hr.2, hz.2]
  exact ((strictMonoOn_tildeH_Ioo_besselJOrderZero hν l (by omega)).lt_iff_lt hr.1 hz.1).mp hlt

/-- Counterexample to the strict lower bound $j_{\nu+l+1, m-1} < k_{\nu+l, m}$ when
$\alpha \le -l$ and $m \ge 2$ (`Robin_spectral.tex`, Theorem 1.1(d), line 244; see
`README.md#formalization-notes`). -/
theorem not_besselJOrderZero_add_one_lt_robinRootPos_of_le {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ)
    {α : ℝ} (hα : α ≤ -(l : ℝ)) {m : ℕ} (hm : 2 ≤ m) :
    ¬ (besselJOrderZero (ν + (l : ℝ) + 1) (m - 1) < robinRootPos ν l α m) := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · rw [robinRootPos_neg_natCast_of_two_le hν l hm]
    exact lt_irrefl _
  · exact not_lt.mpr (le_of_lt (robinRootPos_lt_besselJOrderZero_add_one hν l hlt hm).2)

/-- Concrete counterexample at $\nu = 0, l = 0, m = 2, \alpha = -1 \le 0$:
$\neg (j_{1, 1} < k_{0, 2}(-1))$. -/
theorem not_besselJOrderZero_one_lt_robinRootPos_zero_zero_neg_one_two :
    ¬ (besselJOrderZero 1 1 < robinRootPos 0 0 (-1) 2) := by
  simpa using not_besselJOrderZero_add_one_lt_robinRootPos_of_le (ν := 0) le_rfl 0
    (α := -1) (by norm_num) (m := 2) le_rfl

/-- Key separation inequality $k_{\nu+1, 1} < j_{\nu+1, 1} < k_{\nu, 2}$ for $\alpha > 0$
(`Robin_spectral.tex`, line 632). -/
theorem robinRootPos_one_lt_besselJOrderZero_lt_robinRootPos_two {ν : ℝ} (hν : 0 ≤ ν) {α : ℝ}
    (hα : 0 < α) :
    robinRootPos ν 1 α 1 < besselJOrderZero (ν + 1) 1 ∧
      besselJOrderZero (ν + 1) 1 < robinRootPos ν 0 α 2 := by
  have h1 : robinRootPos ν 1 α 1 < besselJOrderZero (ν + (1 : ℕ)) 1 :=
    robinRootPos_one_lt_besselJOrderZero hν 1 (by push_cast; linarith)
  have h2 : besselJOrderZero (ν + (0 : ℕ) + 1) (2 - 1) < robinRootPos ν 0 α 2 :=
    (besselJOrderZero_add_one_lt_robinRootPos hν 0 (by simp [hα]) (by omega)).1
  exact ⟨by simpa using h1, by simpa using h2⟩

/-! ### Monotonicity and Asymptotic Limits in $m$, $l$, and $\alpha$ -/

/-- Strict monotonicity of $k_{\nu+l, m}$ with respect to $m \ge 2$ for any $\alpha \in \mathbb{R}$
and $\nu \ge 0$ (`Robin_spectral.tex`, Theorem 1.1(c), lines 240, 615). -/
theorem robinRootPos_strictMono_m_of_two_le {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ) {m₁ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (h : m₁ < m₂) :
    robinRootPos ν l α m₁ < robinRootPos ν l α m₂ := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have h1 : robinRootPos ν l α m₁ < besselJOrderZero (ν + (l : ℝ)) m₁ :=
    robinRootPos_lt_besselJOrderZero hν l α (by omega)
  have h2 : besselJOrderZero (ν + (l : ℝ)) m₁ ≤ besselJOrderZero (ν + (l : ℝ)) (m₂ - 1) :=
    (Real.strictMono_besselJOrderZero hμ).monotone (by omega)
  have h3 : besselJOrderZero (ν + (l : ℝ)) (m₂ - 1) < robinRootPos ν l α m₂ :=
    besselJOrderZero_sub_one_lt_robinRootPos hν l α (by omega)
  exact lt_trans (lt_of_lt_of_le h1 h2) h3

/-- Strict monotonicity of $k_{\nu+l, m}$ with respect to $m \ge 1$ for any $\alpha \in \mathbb{R}$
and $\nu \ge 0$ (`Robin_spectral.tex`, Theorem 1.1(c), lines 240, 615). -/
theorem robinRootPos_strictMono_m {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (h : m₁ < m₂) :
    robinRootPos ν l α m₁ < robinRootPos ν l α m₂ := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have h1 : robinRootPos ν l α m₁ < besselJOrderZero (ν + (l : ℝ)) m₁ :=
    robinRootPos_lt_besselJOrderZero hν l α hm₁
  have h2 : besselJOrderZero (ν + (l : ℝ)) m₁ ≤ besselJOrderZero (ν + (l : ℝ)) (m₂ - 1) :=
    (Real.strictMono_besselJOrderZero hμ).monotone (by omega)
  have h3 : besselJOrderZero (ν + (l : ℝ)) (m₂ - 1) < robinRootPos ν l α m₂ :=
    besselJOrderZero_sub_one_lt_robinRootPos hν l α (by omega)
  exact lt_trans (lt_of_lt_of_le h1 h2) h3

/-- Divergence $\lim_{m \to \infty} k_{\nu+l, m} = +\infty$ (`Robin_spectral.tex`, Theorem 1.1(c)
and line 619). -/
theorem tendsto_robinRootPos_atTop {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) (α : ℝ) :
    Tendsto (robinRootPos ν l α) atTop atTop := by
  have hμ : -1 < ν + (l : ℝ) := by
    have : 0 ≤ ν + (l : ℝ) := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  have h_sub : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1)
      (fun n ↦ ⟨n + 1, le_rfl⟩)
  have h_zeros : Tendsto (fun m : ℕ ↦ besselJOrderZero (ν + (l : ℝ)) (m - 1)) atTop atTop :=
    (Real.tendsto_besselJOrderZero_atTop hμ).comp h_sub
  refine tendsto_atTop_mono' atTop ?_ h_zeros
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact le_of_lt (besselJOrderZero_sub_one_lt_robinRootPos hν l α hm)

/-- Strict monotonicity of $k_{\nu+l, m}$ with respect to $l$ when $\alpha \ge -l$ and $m \ge 1$
(`Robin_spectral.tex`, Theorem 1.1(c) and line 621). -/
theorem robinRootPos_lt_robinRootPos_succ {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {α : ℝ}
    (hα : -(l : ℝ) ≤ α) {m : ℕ} (hm : 1 ≤ m) :
    robinRootPos ν l α m < robinRootPos ν (l + 1) α m := by
  let μ := ν + (l : ℝ)
  have hμ0 : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
  have hμ : -1 < μ := by linarith
  have h_shift : ν + ((l + 1 : ℕ) : ℝ) = μ + 1 := by dsimp [μ]; push_cast; ring
  have hα_succ : -((l + 1 : ℕ) : ℝ) < α := by push_cast; linarith
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rcases eq_or_lt_of_le hα with rfl | hα_gt
    · rw [robinRootPos_one_neg_natCast]
      exact robinRootPos_one_pos hν (l + 1) hα_succ
    · let k1 := robinRootPos ν l α 1
      let k2 := robinRootPos ν (l + 1) α 1
      have hk1 := robinRootPos_one_mem_Ioo_and_tildeH_eq hν l hα_gt
      have hk2 := robinRootPos_one_mem_Ioo_and_tildeH_eq hν (l + 1) hα_succ
      have hz_lt : besselJOrderZero μ 1 < besselJOrderZero (ν + ((l + 1 : ℕ) : ℝ)) 1 := by
        rw [h_shift]
        exact (Real.besselJOrderZero_lt_add_one_lt_succ hμ le_rfl).1
      have hk1_mem2 : k1 ∈ Ico 0 (besselJOrderZero (ν + ((l + 1 : ℕ) : ℝ)) 1) :=
        ⟨le_of_lt hk1.1.1, lt_trans hk1.1.2 hz_lt⟩
      have hk2_mem2 : k2 ∈ Ico 0 (besselJOrderZero (ν + ((l + 1 : ℕ) : ℝ)) 1) :=
        ⟨le_of_lt hk2.1.1, hk2.1.2⟩
      have hJ0 : besselJ μ k1 ≠ 0 :=
        ne_of_gt (Real.besselJ_pos_of_pos_of_lt_first_zero hμ hk1.1.1 hk1.1.2)
      have h_lt : tildeH ν (l + 1) k1 < tildeH ν (l + 1) k2 := by
        rw [hk2.2, ← hk1.2]
        exact tildeH_succ_lt_tildeH_of_neg_natCast_lt hν l hk1.1.1 hJ0 (by linarith [hk1.2])
      exact ((strictMonoOn_tildeH_Ico_first_zero hν (l + 1)).lt_iff_lt hk1_mem2 hk2_mem2).mp h_lt
  · rcases eq_or_lt_of_le hα with rfl | hα_gt
    · rw [robinRootPos_neg_natCast_of_two_le hν l hm2]
      have h_inter := (besselJOrderZero_add_one_lt_robinRootPos hν (l + 1) hα_succ hm2).1
      have h_order : besselJOrderZero (μ + 1) (m - 1) <
          besselJOrderZero (ν + ((l + 1 : ℕ) : ℝ) + 1) (m - 1) := by
        rw [h_shift]
        exact (Real.besselJOrderZero_lt_add_one_lt_succ (by linarith) (by omega)).1
      exact lt_trans h_order h_inter
    · let k1 := robinRootPos ν l α m
      let k2 := robinRootPos ν (l + 1) α m
      have hk1 := robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν l α hm2
      have hk2 := robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν (l + 1) α hm2
      have hk1_ref := besselJOrderZero_add_one_lt_robinRootPos hν l hα_gt hm2
      have hz_lt : besselJOrderZero μ m < besselJOrderZero (ν + ((l + 1 : ℕ) : ℝ)) m := by
        rw [h_shift]
        exact (Real.besselJOrderZero_lt_add_one_lt_succ hμ (by omega)).1
      have hk1_mem2 : k1 ∈ Ioo (besselJOrderZero (ν + ((l + 1 : ℕ) : ℝ)) (m - 1))
          (besselJOrderZero (ν + ((l + 1 : ℕ) : ℝ)) m) := by
        refine ⟨?_, lt_trans hk1_ref.2 hz_lt⟩
        rw [h_shift]
        exact hk1_ref.1
      have hJ0 : besselJ μ k1 ≠ 0 :=
        besselJ_ne_zero_of_mem_Ioo_besselJOrderZero hμ (by omega) hk1.1
      have h_lt : tildeH ν (l + 1) k1 < tildeH ν (l + 1) k2 := by
        rw [hk2.2, ← hk1.2]
        exact tildeH_succ_lt_tildeH_of_neg_natCast_lt hν l
          (robinRootPos_pos_of_two_le hν l α hm2) hJ0 (by linarith [hk1.2])
      exact ((strictMonoOn_tildeH_Ioo_besselJOrderZero hν (l + 1) (by omega)).lt_iff_lt
        hk1_mem2 hk2.1).mp h_lt

/-- Ordering of the first two positive roots $k_{\nu, 1} < k_{\nu+1, 1} < k_{\nu, 2}$ for
$\alpha > 0$ (`Robin_spectral.tex`, Theorem 1.1(d) and lines 632–640). -/
theorem robinRootPos_first_two_ordering_of_pos {ν : ℝ} (hν : 0 ≤ ν) {α : ℝ} (hα : 0 < α) :
    robinRootPos ν 0 α 1 < robinRootPos ν 1 α 1 ∧
      robinRootPos ν 1 α 1 < robinRootPos ν 0 α 2 := by
  have h1 : robinRootPos ν 0 α 1 < robinRootPos ν 1 α 1 :=
    robinRootPos_lt_robinRootPos_succ hν 0 (by simp [le_of_lt hα]) le_rfl
  have h2 := robinRootPos_one_lt_besselJOrderZero_lt_robinRootPos_two hν hα
  exact ⟨h1, lt_trans h2.1 h2.2⟩

/-- Strict decrease of the negative-spectrum roots
$\widehat{k}_{\nu+i+1, 1} < \widehat{k}_{\nu+i, 1}$ with respect to $i$ when $\alpha < -(i + 1)$
(`Robin_spectral.tex`, Theorem 1.1(e) and lines 651–653). -/
theorem robinRootNeg_succ_lt_robinRootNeg {ν : ℝ} (hν : 0 ≤ ν) (i : ℕ) {α : ℝ}
    (hα : α < -((i + 1 : ℕ) : ℝ)) :
    robinRootNeg ν (i + 1) α < robinRootNeg ν i α := by
  have hα_i : α < -(i : ℝ) := by push_cast at hα; linarith
  let k1 := robinRootNeg ν i α
  let k2 := robinRootNeg ν (i + 1) α
  have hk1 := robinRootNeg_pos_and_hatH_eq hν i hα_i
  have hk2 := robinRootNeg_pos_and_hatH_eq hν (i + 1) hα
  have h_lt : hatH ν (i + 1) k1 < hatH ν (i + 1) k2 := by
    rw [hk2.2, ← hk1.2]
    exact hatH_succ_lt_hatH hν i hk1.1
  exact ((strictAntiOn_hatH_Ici hν (i + 1)).lt_iff_gt (le_of_lt hk1.1) (le_of_lt hk2.1)).mp h_lt

/-- Strict monotonicity of $k_{\nu+l, m}(\alpha)$ with respect to $\alpha$ for $m \ge 2$ and
$\alpha_1 < \alpha_2$ (`Robin_spectral.tex`, Theorem 1.1(d) and line 642). -/
theorem robinRootPos_strictMono_alpha_of_two_le {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {m : ℕ}
    (hm : 2 ≤ m) :
    StrictMono (fun α : ℝ ↦ robinRootPos ν l α m) := by
  intro α1 α2 hlt
  have h1 := robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν l α1 hm
  have h2 := robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν l α2 hm
  have h_f : tildeH ν l (robinRootPos ν l α1 m) < tildeH ν l (robinRootPos ν l α2 m) := by
    rwa [h1.2, h2.2]
  exact ((strictMonoOn_tildeH_Ioo_besselJOrderZero hν l (by omega)).lt_iff_lt h1.1 h2.1).mp h_f

/-- Strict monotonicity of $k_{\nu+l, m}(\alpha)$ with respect to $\alpha \in [-l, \infty)$ for
$m \ge 1$ (`Robin_spectral.tex`, Theorem 1.1(d) and line 642). -/
theorem robinRootPos_strictMonoOn_alpha {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun α : ℝ ↦ robinRootPos ν l α m) (Ici (-(l : ℝ))) := by
  intro α1 (hα1 : -(l : ℝ) ≤ α1) α2 _ hlt
  dsimp only
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hα2 : -(l : ℝ) < α2 := lt_of_le_of_lt hα1 hlt
    rcases eq_or_lt_of_le hα1 with rfl | hα1_gt
    · rw [robinRootPos_one_neg_natCast]
      exact robinRootPos_one_pos hν l hα2
    · have h1 := robinRootPos_one_mem_Ioo_and_tildeH_eq hν l hα1_gt
      have h2 := robinRootPos_one_mem_Ioo_and_tildeH_eq hν l hα2
      have h_f : tildeH ν l (robinRootPos ν l α1 1) < tildeH ν l (robinRootPos ν l α2 1) := by
        rwa [h1.2, h2.2]
      exact ((strictMonoOn_tildeH_Ico_first_zero hν l).lt_iff_lt
        ⟨le_of_lt h1.1.1, h1.1.2⟩ ⟨le_of_lt h2.1.1, h2.1.2⟩).mp h_f
  · exact robinRootPos_strictMono_alpha_of_two_le hν l hm2 hlt

/-- Asymptotic limit $\lim_{\alpha \to +\infty} k_{\nu+l, m}(\alpha) = j_{\nu+l, m}$ for $m \ge 1$
and $\nu \ge 0$ (`Robin_spectral.tex`, Theorem 1.1(d) and line 642). -/
theorem tendsto_robinRootPos_alpha_atTop {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun α : ℝ ↦ robinRootPos ν l α m) atTop
      (𝓝 (besselJOrderZero (ν + (l : ℝ)) m)) := by
  let μ := ν + (l : ℝ)
  have hμ : -1 < μ := by
    have : 0 ≤ μ := add_nonneg hν (Nat.cast_nonneg l)
    linarith
  let a := besselJOrderZero μ (m - 1)
  let b := besselJOrderZero μ m
  have hab : a < b := Real.strictMono_besselJOrderZero hμ (by omega)
  rw [tendsto_order]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let y := max ((a + b) / 2) x
    have hy_Ioo : y ∈ Ioo a b := ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) hx⟩
    filter_upwards [eventually_gt_atTop (max (-(l : ℝ)) (tildeH ν l y))] with α hα
    have hα1 : -(l : ℝ) < α := lt_of_le_of_lt (le_max_left _ _) hα
    have hα2 : tildeH ν l y < α := lt_of_le_of_lt (le_max_right _ _) hα
    have hy_lt : y < robinRootPos ν l α m := by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · have ha0 : a = 0 := by simp [a, Real.besselJOrderZero_zero]
        have hr := robinRootPos_one_mem_Ioo_and_tildeH_eq hν l hα1
        have h_f : tildeH ν l y < tildeH ν l (robinRootPos ν l α 1) := by rwa [hr.2]
        exact ((strictMonoOn_tildeH_Ico_first_zero hν l).lt_iff_lt
          ⟨le_of_lt (ha0 ▸ hy_Ioo.1), hy_Ioo.2⟩ ⟨le_of_lt hr.1.1, hr.1.2⟩).mp h_f
      · have hr := robinRootPos_mem_Ioo_and_tildeH_eq_of_two_le hν l α hm2
        have h_f : tildeH ν l y < tildeH ν l (robinRootPos ν l α m) := by rwa [hr.2]
        exact ((strictMonoOn_tildeH_Ioo_besselJOrderZero hν l hm).lt_iff_lt hy_Ioo hr.1).mp h_f
    exact lt_of_le_of_lt (le_max_right _ _) hy_lt
  · exact Eventually.of_forall (fun α ↦ lt_trans (robinRootPos_lt_besselJOrderZero hν l α hm) hx)

/-- Strict decrease of $\widehat{k}_{\nu+l, 1}(\alpha)$ with respect to $\alpha \in (-\infty, -l)$
(`Robin_spectral.tex`, line 659). -/
theorem robinRootNeg_strictAntiOn_alpha {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) :
    StrictAntiOn (robinRootNeg ν l) (Iio (-(l : ℝ))) := by
  intro α1 (hα1 : α1 < -(l : ℝ)) α2 (hα2 : α2 < -(l : ℝ)) hlt
  have h1 := robinRootNeg_pos_and_hatH_eq hν l hα1
  have h2 := robinRootNeg_pos_and_hatH_eq hν l hα2
  have h_f : hatH ν l (robinRootNeg ν l α1) < hatH ν l (robinRootNeg ν l α2) := by
    rwa [h1.2, h2.2]
  exact ((strictAntiOn_hatH_Ici hν l).lt_iff_gt (le_of_lt h1.1) (le_of_lt h2.1)).mp h_f

/-- Divergence $\lim_{\alpha \to -\infty} \widehat{k}_{\nu+l, 1}(\alpha) = +\infty$
(`Robin_spectral.tex`, line 659). -/
theorem tendsto_robinRootNeg_alpha_atBot {ν : ℝ} (hν : 0 ≤ ν) (l : ℕ) :
    Tendsto (robinRootNeg ν l) atBot atTop := by
  rw [tendsto_atTop]
  intro R
  let R' := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have h_lt : hatH ν l R' < -(l : ℝ) := hatH_lt_neg_natCast hν l hR'_pos
  filter_upwards [eventually_le_atBot (hatH ν l R')] with α hα
  have hα_lt : α < -(l : ℝ) := lt_of_le_of_lt hα h_lt
  have hr := robinRootNeg_pos_and_hatH_eq hν l hα_lt
  have h_le : hatH ν l (robinRootNeg ν l α) ≤ hatH ν l R' := by rwa [hr.2]
  have hR'_le : R' ≤ robinRootNeg ν l α :=
    ((strictAntiOn_hatH_Ici hν l).le_iff_ge (le_of_lt hr.1) (le_of_lt hR'_pos)).mp h_le
  exact le_trans (le_max_left R 1) hR'_le

end Papers.arxiv_2510_26331
