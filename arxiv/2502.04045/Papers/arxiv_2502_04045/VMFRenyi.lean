module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Comparing
   privacy notions for protection against reconstruction attacks in machine learning",
   arXiv:2502.04045 (v1), https://arxiv.org/abs/2502.04045. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04045.Defs
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio

import PaperLib.InformationTheory.Renyi.Gaussian
import PaperLib.InformationTheory.Renyi.Monotonicity
import TauCeti.Probability.Distributions.VonMisesFisher.Moments

/-!
# Rényi Differential Privacy for the von Mises–Fisher Mechanism

Formalization of Section 3.1 and Appendix A.1–A.3
of `arXiv:2502.04045v1` under standard Lean axioms, grounded directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **VMF Rényi Divergence and RDP (Proposition 1 and Footnote 2)**: exact two-center
  Rényi divergence (`renyiDiv_vmfMechMeasure`), monotonicity in the angle between centers
  (`renyiDiv_vmfMechMeasure_mono_angle`, `renyiDiv_vmfMechMeasure_strictMono_angle`), antipodal
  attainment (`renyiDiv_vmfMechMeasure_antipodal`), RDP guarantee (`isRenyiDP_vmfMechMeasure`),
  exact KL divergence and upper bound (`klDiv_vmfMechMeasure`, `klDiv_vmfMechMeasure_le`), and
  the $\alpha \to 1^+$ limits (`tendsto_renyiDiv_vmfMechMeasure_nhdsGT_one`,
  `tendsto_vmfTau_nhdsGT_one`).
- **Parameter Monotonicity (Theorem 1)**: monotonicity of $\tau_\alpha$
  in concentration $\kappa$ (`vmfTauOfOrder_mono_kappa`, `vmfTau_mono_kappa`,
  `vmfTau_mono_kappa_ge_one`) and antitonicity in order $\nu$ and dimension $p$
  (`vmfTauOfOrder_antitone_order`, `vmfTauOfOrder_antitoneOn`, `vmfTau_antitone_dim`).
- **Multi-Variate VMF RDP (Proposition 2)**: product-measure additivity
  (`renyiDiv_multiVmfMechMeasure`), antipodal attainment, RDP guarantee
  (`isRenyiDP_multiVmfMechMeasure`), and KL bound (`klDiv_multiVmfMechMeasure_le`).
- **Flattening Optimality (Proposition 3)**: flattening an $R$-block VMF mechanism
  with equal concentrations $\kappa_i = \kappa$ into a single block $R = 1$, $p_1 = \sum_i p_i$
  minimizes $\tau_\alpha$ (`vmfTau_sum_le_multiVmfTau`, `multiVmfTau_flatten_is_best`).

## Main declarations

- `Papers.arxiv_2502_04045.vmfTauOfOrder`
- `Papers.arxiv_2502_04045.vmfTau`
- `Papers.arxiv_2502_04045.multiVmfTau`
- `Papers.arxiv_2502_04045.renyiDiv_vmfMechMeasure`
- `Papers.arxiv_2502_04045.renyiDiv_vmfMechMeasure_mono_angle`
- `Papers.arxiv_2502_04045.isRenyiDP_vmfMechMeasure`
- `Papers.arxiv_2502_04045.klDiv_vmfMechMeasure`
- `Papers.arxiv_2502_04045.tendsto_vmfTau_nhdsGT_one`
- `Papers.arxiv_2502_04045.vmfTau_mono_kappa_ge_one`
- `Papers.arxiv_2502_04045.vmfTauOfOrder_antitone_order`
- `Papers.arxiv_2502_04045.isRenyiDP_multiVmfMechMeasure`
- `Papers.arxiv_2502_04045.vmfTau_sum_le_multiVmfTau`

## Source correspondence

- Proposition 1 (and Footnote 2): `vmfTau`, `renyiDiv_vmfMechMeasure`,
  `renyiDiv_vmfMechMeasure_mono_angle`, `renyiDiv_vmfMechMeasure_antipodal`,
  `isRenyiDP_vmfMechMeasure`, `klDiv_vmfMechMeasure`, `klDiv_vmfMechMeasure_le`,
  `tendsto_renyiDiv_vmfMechMeasure_nhdsGT_one`, `tendsto_vmfTau_nhdsGT_one`.
- Theorem 1 / Appendix A.1:
  `vmfTauOfOrder_mono_kappa`, `vmfTau_mono_kappa`, `vmfTau_mono_kappa_ge_one`,
  `vmfTauOfOrder_antitone_order`, `vmfTauOfOrder_antitoneOn`, `vmfTau_antitone_dim`.
- Proposition 2 / Appendix A.2: `multiVmfTau`,
  `multiVmfTau_eq_div`, `renyiDiv_multiVmfMechMeasure`, `isRenyiDP_multiVmfMechMeasure`.
- Proposition 3 / Appendix A.3:
  `vmfTau_sum_le_multiVmfTau`, `multiVmfTau_flatten_is_best`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology

namespace Papers.arxiv_2502_04045

/-! ### VMF RDP Parameter $\tau_\alpha$ and Normalized Bessel Helpers -/

section VMFTauDefinitions

/-- General-order VMF Rényi differential privacy parameter $\tau_\alpha(\nu, \kappa)$ for order
$\nu > -1$, concentration $\kappa \ge 0$, and divergence order $\alpha > 1$, continuously extended
by $0$ at $\kappa = 0$ where the VMF mechanism is uniform on the sphere. -/
@[nolint defsWithUnderscore]
noncomputable def vmfTauOfOrder (ν κ α : ℝ) : ℝ :=
  if κ = 0 then 0
  else ν / (α - 1) * Real.log (1 / (2 * α - 1)) +
    1 / (α - 1) * Real.log (Real.besselI ν ((2 * α - 1) * κ) / Real.besselI ν κ)

lemma vmfTauOfOrder_def (ν κ α : ℝ) :
    vmfTauOfOrder ν κ α = if κ = 0 then 0 else ν / (α - 1) * Real.log (1 / (2 * α - 1)) +
      1 / (α - 1) * Real.log (Real.besselI ν ((2 * α - 1) * κ) / Real.besselI ν κ) := by rfl

@[simp, grind =]
lemma vmfTauOfOrder_apply (ν κ α : ℝ) :
    vmfTauOfOrder ν κ α = if κ = 0 then 0 else ν / (α - 1) * Real.log (1 / (2 * α - 1)) +
      1 / (α - 1) * Real.log (Real.besselI ν ((2 * α - 1) * κ) / Real.besselI ν κ) := by rfl

lemma vmfTauOfOrder_zero (ν α : ℝ) : vmfTauOfOrder ν 0 α = 0 := by
  simp [vmfTauOfOrder_apply]

lemma vmfTauOfOrder_of_pos (ν : ℝ) {κ : ℝ} (hκ : 0 < κ) (α : ℝ) :
    vmfTauOfOrder ν κ α = ν / (α - 1) * Real.log (1 / (2 * α - 1)) +
      1 / (α - 1) * Real.log (Real.besselI ν ((2 * α - 1) * κ) / Real.besselI ν κ) := by
  rw [vmfTauOfOrder_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hκ.ne']

/-- Rényi differential privacy bound $\tau_\alpha$ for the $p$-dimensional von Mises–Fisher
mechanism with concentration $\kappa \ge 0$ and order $\alpha > 1$ (Proposition 1),
continuously extended by $0$ at $\kappa = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def vmfTau (p : ℕ) (κ α : ℝ) : ℝ :=
  if κ = 0 then 0
  else ((p : ℝ) / 2 - 1) / (α - 1) * Real.log (1 / (2 * α - 1)) +
    1 / (α - 1) * Real.log (Real.besselI ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) /
      Real.besselI ((p : ℝ) / 2 - 1) κ)

lemma vmfTau_def (p : ℕ) (κ α : ℝ) :
    vmfTau p κ α = if κ = 0 then 0
      else ((p : ℝ) / 2 - 1) / (α - 1) * Real.log (1 / (2 * α - 1)) +
        1 / (α - 1) * Real.log (Real.besselI ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) /
          Real.besselI ((p : ℝ) / 2 - 1) κ) := by rfl

@[simp, grind =]
lemma vmfTau_apply (p : ℕ) (κ α : ℝ) :
    vmfTau p κ α = if κ = 0 then 0
      else ((p : ℝ) / 2 - 1) / (α - 1) * Real.log (1 / (2 * α - 1)) +
        1 / (α - 1) * Real.log (Real.besselI ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) /
          Real.besselI ((p : ℝ) / 2 - 1) κ) := by rfl

lemma vmfTau_eq_vmfTauOfOrder (p : ℕ) (κ α : ℝ) :
    vmfTau p κ α = vmfTauOfOrder ((p : ℝ) / 2 - 1) κ α := by
  rw [vmfTau_apply, vmfTauOfOrder_apply]

lemma vmfTau_zero (p : ℕ) (α : ℝ) : vmfTau p 0 α = 0 := by simp [vmfTau_apply]

lemma vmfTau_of_pos (p : ℕ) {κ : ℝ} (hκ : 0 < κ) (α : ℝ) :
    vmfTau p κ α = ((p : ℝ) / 2 - 1) / (α - 1) * Real.log (1 / (2 * α - 1)) +
      1 / (α - 1) * Real.log (Real.besselI ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) /
        Real.besselI ((p : ℝ) / 2 - 1) κ) := by
  rw [vmfTau_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hκ.ne']

/-- Rényi differential privacy bound $\tau_\alpha$ for the independent $R$-block multi-variate
von Mises–Fisher mechanism (Eq. (7)). -/
@[nolint defsWithUnderscore]
noncomputable def multiVmfTau {R : ℕ} (p : Fin R → ℕ) (κ : Fin R → ℝ) (α : ℝ) : ℝ :=
  ∑ i : Fin R, vmfTau (p i) (κ i) α

lemma multiVmfTau_def {R : ℕ} (p : Fin R → ℕ) (κ : Fin R → ℝ) (α : ℝ) :
    multiVmfTau p κ α = ∑ i : Fin R, vmfTau (p i) (κ i) α := by rfl

@[simp, grind =]
lemma multiVmfTau_apply {R : ℕ} (p : Fin R → ℕ) (κ : Fin R → ℝ) (α : ℝ) :
    multiVmfTau p κ α = ∑ i : Fin R, vmfTau (p i) (κ i) α := by rfl

lemma multiVmfTau_fin_one (p : ℕ) (κ α : ℝ) :
    multiVmfTau (fun _ : Fin 1 ↦ p) (fun _ ↦ κ) α = vmfTau p κ α := by
  simp [multiVmfTau_apply]

/-- Explicit quotient form of `multiVmfTau` matching Eq. (7) when all
block concentrations are strictly positive. -/
theorem multiVmfTau_eq_div {R : ℕ} (p : Fin R → ℕ) {κ : Fin R → ℝ} (hκ : ∀ i, 0 < κ i) (α : ℝ) :
    multiVmfTau p κ α =
      (∑ i : Fin R, (((p i : ℝ) / 2 - 1) * Real.log (1 / (2 * α - 1)) +
        Real.log (Real.besselI ((p i : ℝ) / 2 - 1) ((2 * α - 1) * κ i) /
          Real.besselI ((p i : ℝ) / 2 - 1) (κ i)))) / (α - 1) := by
  rw [multiVmfTau_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vmfTau_of_pos (p i) (hκ i) α]; ring

private lemma nu_gt_neg_one {p : ℕ} (hp : 2 ≤ p) : -1 < (p : ℝ) / 2 - 1 := by
  have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith

private noncomputable def besselNorm (ν x : ℝ) : ℝ := (x / 2) ^ (-ν) * Real.besselI ν x

private lemma besselNorm_pos {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) : 0 < besselNorm ν x :=
  mul_pos (Real.rpow_pos_of_pos (half_pos hx) _) (Real.besselI_pos hν hx)

private lemma hasDerivAt_besselNorm (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselNorm ν) ((x / 2) ^ (-ν) * Real.besselI (ν + 1) x) x :=
  Real.hasDerivAt_rpow_neg_mul_besselI ν hx

private lemma strictMonoOn_besselNorm {ν : ℝ} (hν : -1 < ν) :
    StrictMonoOn (besselNorm ν) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_besselNorm ν (Set.mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hxpos : 0 < x := hx
  rw [(hasDerivAt_besselNorm ν hxpos.ne').deriv]
  exact mul_pos (Real.rpow_pos_of_pos (half_pos hxpos) _) (Real.besselI_pos (by linarith) hxpos)

private lemma log_besselNorm_div {ν r κ : ℝ} (hν : -1 < ν) (hr : 0 < r) (hκ : 0 < κ) :
    Real.log (besselNorm ν r / besselNorm ν κ) =
      ν * Real.log (κ / r) + Real.log (Real.besselI ν r / Real.besselI ν κ) := by
  have hrpow : (r / 2) ^ (-ν) / (κ / 2) ^ (-ν) = (κ / r) ^ ν := by
    rw [← Real.div_rpow (half_pos hr).le (half_pos hκ).le,
      show (r / 2) / (κ / 2) = r / κ by field_simp,
      Real.rpow_neg (div_pos hr hκ).le, ← Real.inv_rpow (div_pos hr hκ).le, inv_div]
  have hfrac : besselNorm ν r / besselNorm ν κ =
      (κ / r) ^ ν * (Real.besselI ν r / Real.besselI ν κ) := by
    dsimp only [besselNorm]; rw [mul_div_mul_comm, hrpow]
  rw [hfrac, Real.log_mul (Real.rpow_pos_of_pos (div_pos hκ hr) _).ne'
      (div_pos (Real.besselI_pos hν hr) (Real.besselI_pos hν hκ)).ne',
    Real.log_rpow (div_pos hκ hr)]

private lemma vmfTauOfOrder_eq_log_besselNorm_div {ν κ α : ℝ} (hν : -1 < ν) (hκ : 0 < κ)
    (hα : 1 < α) :
    vmfTauOfOrder ν κ α =
      (α - 1)⁻¹ * Real.log (besselNorm ν ((2 * α - 1) * κ) / besselNorm ν κ) := by
  have hJ : 0 < (2 * α - 1) * κ := mul_pos (by linarith) hκ
  rw [vmfTauOfOrder_of_pos ν hκ α, log_besselNorm_div hν hJ hκ,
    show κ / ((2 * α - 1) * κ) = 1 / (2 * α - 1) by field_simp [hκ.ne']]
  ring

/-- Nonnegativity of `vmfTauOfOrder ν κ α` for $\nu > -1$, $\kappa \ge 0$, and $\alpha > 1$. -/
theorem vmfTauOfOrder_nonneg {ν κ α : ℝ} (hν : -1 < ν) (hκ : 0 ≤ κ) (hα : 1 < α) :
    0 ≤ vmfTauOfOrder ν κ α := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · simp
  · rw [vmfTauOfOrder_eq_log_besselNorm_div hν hκpos hα]
    have hle : κ ≤ (2 * α - 1) * κ := by nlinarith
    have hg := (strictMonoOn_besselNorm hν).monotoneOn hκpos (lt_of_lt_of_le hκpos hle) hle
    exact mul_nonneg (inv_nonneg.2 (by linarith))
      (Real.log_nonneg ((one_le_div (besselNorm_pos hν hκpos)).2 hg))

/-- Nonnegativity of `vmfTau p κ α` for $p \ge 2$, $\kappa \ge 0$, and $\alpha > 1$. -/
theorem vmfTau_nonneg {p : ℕ} (hp : 2 ≤ p) {κ α : ℝ} (hκ : 0 ≤ κ) (hα : 1 < α) :
    0 ≤ vmfTau p κ α := by
  rw [vmfTau_eq_vmfTauOfOrder]; exact vmfTauOfOrder_nonneg (nu_gt_neg_one hp) hκ hα

/-- Continuity at $\kappa \to 0^+$: `vmfTau p κ α → 0`, matching the extension `vmfTau p 0 α = 0`.
-/
theorem tendsto_vmfTau_nhdsGT_zero {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα : 1 < α) :
    Tendsto (fun κ : ℝ ↦ vmfTau p κ α) (𝓝[>] 0) (𝓝 0) := by
  have hν : -1 < (p : ℝ) / 2 - 1 := nu_gt_neg_one hp
  have hΓ : 0 < (Real.Gamma (((p : ℝ) / 2 - 1) + 1))⁻¹ :=
    inv_pos.2 (Real.Gamma_pos_of_pos (by linarith))
  have h1 := Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero ((p : ℝ) / 2 - 1)
  have hscale : Tendsto (fun κ : ℝ ↦ (2 * α - 1) * κ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_const_mul (2 * α - 1)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      exact mul_pos (by linarith) hκ
  have hdiv : Tendsto (fun κ : ℝ ↦ besselNorm ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) /
      besselNorm ((p : ℝ) / 2 - 1) κ) (𝓝[>] 0) (𝓝 1) := by
    have hq := (h1.comp hscale).div h1 hΓ.ne'
    rw [div_self hΓ.ne'] at hq
    exact hq
  have hlog : Tendsto (fun κ : ℝ ↦ (α - 1)⁻¹ * Real.log
      (besselNorm ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) / besselNorm ((p : ℝ) / 2 - 1) κ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hdiv)
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  rw [vmfTau_eq_vmfTauOfOrder]
  exact (vmfTauOfOrder_eq_log_besselNorm_div hν hκ hα).symm

end VMFTauDefinitions

/-! ### Exact VMF Rényi Divergence, Angle Monotonicity, and Proposition 1 -/

section VMFRenyiDivergence

private lemma inner_sphere_mem_Icc {p : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin p))‖ = 1 := by simp
  have hy : ‖(y : EuclideanSpace ℝ (Fin p))‖ = 1 := by simp
  have h := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin p))
  rw [hx, hy, mul_one] at h; exact abs_le.1 h

private lemma inner_sphere_antipodal {p : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin p)), -(x : EuclideanSpace ℝ (Fin p))⟫ = -1 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin p))‖ = 1 := by simp
  rw [inner_neg_right, real_inner_self_eq_norm_sq, hx, one_pow]

private lemma inner_le_of_arccos_le {p : ℕ}
    {x₁ x₁' x₂ x₂' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hθ : Real.arccos ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫ ≤
      Real.arccos ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫) :
    ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫ ≤
      ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫ := by
  have h1 := inner_sphere_mem_Icc x₁ x₁'; have h2 := inner_sphere_mem_Icc x₂ x₂'
  have hcos := Real.antitoneOn_cos
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hθ
  rwa [Real.cos_arccos h1.1 h1.2, Real.cos_arccos h2.1 h2.2] at hcos

private lemma inner_lt_of_arccos_lt {p : ℕ}
    {x₁ x₁' x₂ x₂' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hθ : Real.arccos ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫ <
      Real.arccos ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫) :
    ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫ <
      ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫ := by
  have h1 := inner_sphere_mem_Icc x₁ x₁'; have h2 := inner_sphere_mem_Icc x₂ x₂'
  have hcos := Real.strictAntiOn_cos
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hθ
  rwa [Real.cos_arccos h1.1 h1.2, Real.cos_arccos h2.1 h2.2] at hcos

private lemma vmfMechMeasure_zero_eq {p : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechMeasure p 0 x = uniformSphereMeasure (EuclideanSpace ℝ (Fin p)) := by
  rw [vmfMechMeasure_apply, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg x le_rfl,
    zero_smul, TauCeti.Probability.vonMisesFisherNaturalMeasure_zero]

private lemma vmfZ_eq {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ)
    (m : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    (∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        Real.exp ⟪κ • (m : EuclideanSpace ℝ (Fin p)), (z : EuclideanSpace ℝ (Fin p))⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) =
      Real.Gamma ((p : ℝ) / 2) * besselNorm ((p : ℝ) / 2 - 1) κ := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := by rwa [finrank_euclideanSpace_fin]
  have hm : κ • (m : EuclideanSpace ℝ (Fin p)) ≠ 0 :=
    smul_ne_zero hκ.ne' (ne_zero_of_mem_sphere one_ne_zero m)
  have hnorm : ‖κ • (m : EuclideanSpace ℝ (Fin p))‖ = κ := by simp [norm_smul, abs_of_pos hκ]
  have h := TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_eq_besselI hd hm
  rw [finrank_euclideanSpace_fin, hnorm] at h
  simpa [besselNorm, mul_assoc] using h

private lemma vmfMechMeasure_eq_withDensity_vmfMechMeasure {p : ℕ} (hp : 2 ≤ p) {κ : ℝ}
    (hκ : 0 < κ) (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechMeasure p κ x =
      (vmfMechMeasure p κ x').withDensity (fun y ↦ ENNReal.ofReal
        (Real.exp ⟪κ • ((x : EuclideanSpace ℝ (Fin p)) - (x' : EuclideanSpace ℝ (Fin p))),
          (y : EuclideanSpace ℝ (Fin p))⟫)) := by
  have hZ_pos : 0 < Real.Gamma ((p : ℝ) / 2) * besselNorm ((p : ℝ) / 2 - 1) κ :=
    mul_pos (Real.Gamma_pos_of_pos (by positivity)) (besselNorm_pos (nu_gt_neg_one hp) hκ)
  rw [vmfMechMeasure_apply, vmfMechMeasure_apply,
    TauCeti.Probability.vonMisesFisherMeasure_of_nonneg x hκ.le,
    TauCeti.Probability.vonMisesFisherMeasure_of_nonneg x' hκ.le,
    TauCeti.Probability.vonMisesFisherNaturalMeasure_eq_withDensity,
    TauCeti.Probability.vonMisesFisherNaturalMeasure_eq_withDensity]
  simp only [TauCeti.Probability.vonMisesFisherNaturalPDF_def,
    TauCeti.Probability.vonMisesFisherNaturalPDFReal_def]
  symm
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [vmfZ_eq hp hκ x, vmfZ_eq hp hκ x',
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ_pos.le)]
  congr 1; rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; rw [smul_sub, inner_sub_left]; ring

private noncomputable def tiltedRadius (κ α c : ℝ) : ℝ :=
  κ * Real.sqrt (1 + 2 * α * (α - 1) * (1 - c))

private lemma one_le_tilted_factor {p : ℕ} {α : ℝ} (hα : 1 < α)
    (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    1 ≤ 1 + 2 * α * (α - 1) *
      (1 - ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫) := by
  have hcs := (inner_sphere_mem_Icc x x').2
  have hpos : 0 ≤ 2 * α * (α - 1) *
      (1 - ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫) :=
    mul_nonneg (by nlinarith) (by linarith)
  linarith

private lemma tiltedRadius_pos {p : ℕ} {κ α : ℝ} (hκ : 0 < κ) (hα : 1 < α)
    (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    0 < tiltedRadius κ α ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫ :=
  mul_pos hκ (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (one_le_tilted_factor hα x x')))

private lemma renyiDiv_vmfMechMeasure_eq_besselNorm {p : ℕ} (hp : 2 ≤ p) {κ α : ℝ} (hκ : 0 < κ)
    (hα : 1 < α) (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (vmfMechMeasure p κ x)
        (vmfMechMeasure p κ x') =
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log (besselNorm ((p : ℝ) / 2 - 1)
        (tiltedRadius κ α ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫) /
        besselNorm ((p : ℝ) / 2 - 1) κ)) := by
  let E := EuclideanSpace ℝ (Fin p)
  have hd : 2 ≤ Module.finrank ℝ E := by rwa [finrank_euclideanSpace_fin]
  have hν : -1 < (p : ℝ) / 2 - 1 := nu_gt_neg_one hp
  have hΓ_pos : 0 < Real.Gamma ((p : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hZ_pos : 0 < Real.Gamma ((p : ℝ) / 2) * besselNorm ((p : ℝ) / 2 - 1) κ :=
    mul_pos hΓ_pos (besselNorm_pos hν hκ)
  set η : E := (α * κ) • (x : E) + ((1 - α) * κ) • (x' : E)
  have hη_norm : ‖η‖ = tiltedRadius κ α ⟪(x : E), (x' : E)⟫ := by
    have hx : ‖(x : E)‖ = 1 := by simp
    have hx' : ‖(x' : E)‖ = 1 := by simp
    have hsq : ‖η‖ ^ 2 = κ ^ 2 * (1 + 2 * α * (α - 1) * (1 - ⟪(x : E), (x' : E)⟫)) := by
      dsimp only [η]
      rw [norm_add_sq_real, norm_smul, norm_smul, hx, hx', inner_smul_left, inner_smul_right]
      simp only [mul_one, Real.norm_eq_abs, sq_abs, starRingEnd_apply, star_trivial]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le]; rfl
  have hη_pos : 0 < ‖η‖ := by rw [hη_norm]; exact tiltedRadius_pos hκ hα x x'
  have hη_int : (∫ y : Metric.sphere (0 : E) 1, Real.exp ⟪η, (y : E)⟫ ∂uniformSphereMeasure E) =
      Real.Gamma ((p : ℝ) / 2) * besselNorm ((p : ℝ) / 2 - 1) ‖η‖ := by
    have h := TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_eq_besselI hd
      (norm_ne_zero_iff.mp hη_pos.ne')
    rw [finrank_euclideanSpace_fin] at h; simpa [besselNorm, mul_assoc] using h
  let g : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (Real.exp ⟪κ • ((x : E) - (x' : E)), (y : E)⟫)
  have hg_meas : Measurable g := by fun_prop
  have _ : IsProbabilityMeasure (vmfMechMeasure p κ x') :=
    isProbabilityMeasure_vmfMechMeasure p hκ.le x'
  have hH : InformationTheory.hellingerIntegral α (vmfMechMeasure p κ x) (vmfMechMeasure p κ x') =
      ENNReal.ofReal (besselNorm ((p : ℝ) / 2 - 1)
        (tiltedRadius κ α ⟪(x : E), (x' : E)⟫) / besselNorm ((p : ℝ) / 2 - 1) κ) := by
    rw [vmfMechMeasure_eq_withDensity_vmfMechMeasure hp hκ x x',
      InformationTheory.hellingerIntegral_withDensity hg_meas.aemeasurable (zero_lt_one.trans hα),
      vmfMechMeasure_apply, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg x' hκ.le,
      TauCeti.Probability.vonMisesFisherNaturalMeasure_eq_withDensity]
    simp only [TauCeti.Probability.vonMisesFisherNaturalPDF_def,
      TauCeti.Probability.vonMisesFisherNaturalPDFReal_def]
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have hfun : (fun y : Metric.sphere (0 : E) 1 ↦
        ((fun z : Metric.sphere (0 : E) 1 ↦ ENNReal.ofReal (Real.exp ⟪κ • (x' : E), (z : E)⟫ /
          ∫ w : Metric.sphere (0 : E) 1, Real.exp ⟪κ • (x' : E), (w : E)⟫
            ∂uniformSphereMeasure E)) * fun z ↦ g z ^ α) y) =
        fun y : Metric.sphere (0 : E) 1 ↦ ENNReal.ofReal (Real.exp ⟪η, (y : E)⟫ /
          (Real.Gamma ((p : ℝ) / 2) * besselNorm ((p : ℝ) / 2 - 1) κ)) := by
      ext y; dsimp only [Pi.mul_apply, g]
      rw [vmfZ_eq hp hκ x', ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ_pos.le)]
      congr 1; rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2
      simp only [η, inner_add_left, inner_sub_left, real_inner_smul_left]; ring
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_inner_uniformSphereMeasure η).div_const _)
      (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le),
      integral_div, hη_int, mul_div_mul_left _ _ hΓ_pos.ne', hη_norm]
  have hr_pos := tiltedRadius_pos hκ hα x x'
  rw [InformationTheory.renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', hH,
    ENNReal.log_ofReal_of_pos (div_pos (besselNorm_pos hν hr_pos) (besselNorm_pos hν hκ)),
    ← EReal.coe_mul, EReal.real_coe_toENNReal]

/-- **Two-center VMF Rényi divergence** (Kitagawa–Takemura, Proposition 3.1, equal-concentration
case): for $p \ge 2$, $\kappa > 0$, $\alpha > 1$, and unit vectors $x, x' \in \mathbb{S}^{p-1}$,
setting $r = \kappa \sqrt{1 + 2\alpha(\alpha - 1)(1 - \langle x, x' \rangle)}$,
$$D_\alpha(\mathrm{VMF}(x, \kappa) \Vert \mathrm{VMF}(x', \kappa)) =
  \frac{\nu}{\alpha - 1} \log\frac{\kappa}{r} +
  \frac{1}{\alpha - 1} \log\frac{I_\nu(r)}{I_\nu(\kappa)}.$$ -/
theorem renyiDiv_vmfMechMeasure {p : ℕ} (hp : 2 ≤ p) {κ α : ℝ} (hκ : 0 < κ) (hα : 1 < α)
    (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    let r := κ * Real.sqrt (1 + 2 * α * (α - 1) *
      (1 - ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫))
    InformationTheory.renyiDiv (ENNReal.ofReal α) (vmfMechMeasure p κ x) (vmfMechMeasure p κ x') =
      ENNReal.ofReal (((p : ℝ) / 2 - 1) / (α - 1) * Real.log (κ / r) +
        1 / (α - 1) * Real.log (Real.besselI ((p : ℝ) / 2 - 1) r /
          Real.besselI ((p : ℝ) / 2 - 1) κ)) := by
  intro r
  rw [renyiDiv_vmfMechMeasure_eq_besselNorm hp hκ hα x x',
    log_besselNorm_div (nu_gt_neg_one hp) (tiltedRadius_pos hκ hα x x') hκ]
  congr 1; dsimp only [tiltedRadius]; ring

/-- **Angle monotonicity of VMF Rényi divergence** (Proposition 1, Footnote 2): for
$p \ge 2$, $\kappa \ge 0$, and $\alpha > 1$, $D_\alpha(\mathrm{VMF}(x, \kappa) \Vert
\mathrm{VMF}(x', \kappa))$ is monotonically increasing in the angle $\arccos\langle x, x' \rangle$
between centers. -/
theorem renyiDiv_vmfMechMeasure_mono_angle {p : ℕ} (hp : 2 ≤ p) {κ α : ℝ} (hκ : 0 ≤ κ)
    (hα : 1 < α) (x₁ x₁' x₂ x₂' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (hθ : Real.arccos ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫ ≤
      Real.arccos ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (vmfMechMeasure p κ x₁)
        (vmfMechMeasure p κ x₁') ≤
      InformationTheory.renyiDiv (ENNReal.ofReal α) (vmfMechMeasure p κ x₂)
        (vmfMechMeasure p κ x₂') := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · rw [vmfMechMeasure_zero_eq x₁, vmfMechMeasure_zero_eq x₁', vmfMechMeasure_zero_eq x₂,
      vmfMechMeasure_zero_eq x₂']
  · have hν := nu_gt_neg_one hp
    have hc_le := inner_le_of_arccos_le hθ
    have h2α : 0 < 2 * α * (α - 1) := mul_pos (by linarith) (by linarith)
    have hr₁ := tiltedRadius_pos hκpos hα x₁ x₁'
    have hr₁₂ :
        tiltedRadius κ α ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫ ≤
        tiltedRadius κ α ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hc_le 1) h2α.le])) hκpos.le
    have hg_le := (strictMonoOn_besselNorm hν).monotoneOn hr₁ (lt_of_lt_of_le hr₁ hr₁₂) hr₁₂
    rw [renyiDiv_vmfMechMeasure_eq_besselNorm hp hκpos hα x₁ x₁',
      renyiDiv_vmfMechMeasure_eq_besselNorm hp hκpos hα x₂ x₂']
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.log_le_log
      (div_pos (besselNorm_pos hν hr₁) (besselNorm_pos hν hκpos))
      (div_le_div_of_nonneg_right hg_le (besselNorm_pos hν hκpos).le))
      (inv_nonneg.2 (by linarith)))

/-- **Strict angle monotonicity of VMF Rényi divergence** for $\kappa > 0$ and $\alpha > 1$. -/
theorem renyiDiv_vmfMechMeasure_strictMono_angle {p : ℕ} (hp : 2 ≤ p) {κ α : ℝ} (hκ : 0 < κ)
    (hα : 1 < α) (x₁ x₁' x₂ x₂' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (hθ : Real.arccos ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫ <
      Real.arccos ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (vmfMechMeasure p κ x₁)
        (vmfMechMeasure p κ x₁') <
      InformationTheory.renyiDiv (ENNReal.ofReal α) (vmfMechMeasure p κ x₂)
        (vmfMechMeasure p κ x₂') := by
  have hν := nu_gt_neg_one hp
  have hc_lt := inner_lt_of_arccos_lt hθ
  have h2α : 0 < 2 * α * (α - 1) := mul_pos (by linarith) (by linarith)
  have hr₁ := tiltedRadius_pos hκ hα x₁ x₁'; have hr₂ := tiltedRadius_pos hκ hα x₂ x₂'
  have hfac₁ : 0 ≤ 1 + 2 * α * (α - 1) *
      (1 - ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫) :=
    le_trans zero_le_one (one_le_tilted_factor hα x₁ x₁')
  have hr₁₂ :
      tiltedRadius κ α ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫ <
      tiltedRadius κ α ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫ :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hfac₁
      (by linarith [mul_lt_mul_of_pos_left (sub_lt_sub_left hc_lt 1) h2α])) hκ
  have hκ_lt_r₂ : κ <
      tiltedRadius κ α ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫ := by
    have hsq1 : 1 ≤ Real.sqrt (1 + 2 * α * (α - 1) *
        (1 - ⟪(x₁ : EuclideanSpace ℝ (Fin p)), (x₁' : EuclideanSpace ℝ (Fin p))⟫)) :=
      Real.one_le_sqrt.2 (one_le_tilted_factor hα x₁ x₁')
    exact lt_of_le_of_lt (le_mul_of_one_le_right hκ.le hsq1) hr₁₂
  have hg_lt := strictMonoOn_besselNorm hν hr₁ hr₂ hr₁₂
  have hg₂_gt := strictMonoOn_besselNorm hν hκ hr₂ hκ_lt_r₂
  have hrhs_pos : 0 < (α - 1)⁻¹ * Real.log (besselNorm ((p : ℝ) / 2 - 1)
      (tiltedRadius κ α ⟪(x₂ : EuclideanSpace ℝ (Fin p)), (x₂' : EuclideanSpace ℝ (Fin p))⟫) /
      besselNorm ((p : ℝ) / 2 - 1) κ) :=
    mul_pos (inv_pos.2 (by linarith))
      (Real.log_pos ((one_lt_div (besselNorm_pos hν hκ)).2 hg₂_gt))
  rw [renyiDiv_vmfMechMeasure_eq_besselNorm hp hκ hα x₁ x₁',
    renyiDiv_vmfMechMeasure_eq_besselNorm hp hκ hα x₂ x₂', ENNReal.ofReal_lt_ofReal_iff hrhs_pos]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log
    (div_pos (besselNorm_pos hν hr₁) (besselNorm_pos hν hκ))
    (div_lt_div_of_pos_right hg_lt (besselNorm_pos hν hκ))) (inv_pos.2 (by linarith))

/-- Exact Rényi divergence attainment at antipodal centers $x' = -x$:
$D_\alpha(\mathrm{VMF}(x, \kappa) \Vert \mathrm{VMF}(-x, \kappa)) = \tau_\alpha$. -/
theorem renyiDiv_vmfMechMeasure_antipodal {p : ℕ} (hp : 2 ≤ p) {κ α : ℝ} (hκ : 0 ≤ κ)
    (hα : 1 < α) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (vmfMechMeasure p κ x)
        (vmfMechMeasure p κ ⟨-(x : EuclideanSpace ℝ (Fin p)), by simp⟩) =
      ENNReal.ofReal (vmfTau p κ α) := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · have _ : Nontrivial (EuclideanSpace ℝ (Fin p)) :=
      ⟨⟨x, 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩
    rw [vmfMechMeasure_zero_eq, vmfMechMeasure_zero_eq, InformationTheory.renyiDiv_self,
      vmfTau_zero, ENNReal.ofReal_zero]
  · have h := renyiDiv_vmfMechMeasure hp hκpos hα x ⟨-(x : EuclideanSpace ℝ (Fin p)), by simp⟩
    dsimp only at h
    have hsqrt : Real.sqrt (1 + 2 * α * (α - 1) * (1 - (-1 : ℝ))) = 2 * α - 1 := by
      rw [show 1 + 2 * α * (α - 1) * (1 - (-1 : ℝ)) = (2 * α - 1) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    rw [inner_sphere_antipodal x, hsqrt] at h
    rw [h, vmfTau_of_pos p hκpos α, show κ * (2 * α - 1) = (2 * α - 1) * κ by ring,
      show κ / ((2 * α - 1) * κ) = 1 / (2 * α - 1) by field_simp [hκpos.ne']]

/-- Upper bound on the Rényi divergence between any two VMF distributions with equal concentration
$\kappa \ge 0$ (Proposition 1). -/
theorem renyiDiv_vmfMechMeasure_le {p : ℕ} (hp : 2 ≤ p) {κ α : ℝ} (hκ : 0 ≤ κ) (hα : 1 < α)
    (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (vmfMechMeasure p κ x)
        (vmfMechMeasure p κ x') ≤ ENNReal.ofReal (vmfTau p κ α) := by
  let xneg : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
    ⟨-(x : EuclideanSpace ℝ (Fin p)), by simp⟩
  have hθ : Real.arccos ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫ ≤
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin p)), (xneg : EuclideanSpace ℝ (Fin p))⟫ := by
    change Real.arccos ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫ ≤
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin p)), -(x : EuclideanSpace ℝ (Fin p))⟫
    rw [inner_sphere_antipodal x, Real.arccos_neg_one]; exact Real.arccos_le_pi _
  exact (renyiDiv_vmfMechMeasure_mono_angle hp hκ hα x x' x xneg hθ).trans_eq
    (renyiDiv_vmfMechMeasure_antipodal hp hκ hα x)

/-- **Proposition 1**: for $p \ge 2$, $\kappa \ge 0$, and $\alpha > 1$,
the $p$-dimensional VMF mechanism satisfies $(\alpha, \tau_\alpha)$-Rényi differential privacy
across all pairs of unit-sphere inputs. -/
theorem isRenyiDP_vmfMechMeasure {p : ℕ} (hp : 2 ≤ p) {κ α : ℝ} (hκ : 0 ≤ κ) (hα : 1 < α) :
    isRenyiDP (fun _ _ ↦ True) (vmfMechMeasure p κ) α (vmfTau p κ α) := by
  rw [isRenyiDP_iff]
  exact ⟨hα, vmfTau_nonneg hp hκ hα, fun x x' _ ↦ renyiDiv_vmfMechMeasure_le hp hκ hα x x'⟩

/-- Exact KL divergence between two $p$-dimensional VMF distributions with equal concentration
$\kappa \ge 0$: $D_1(\mathrm{VMF}(x, \kappa) \Vert \mathrm{VMF}(x', \kappa)) =
\kappa \frac{I_{\nu+1}(\kappa)}{I_\nu(\kappa)} (1 - \langle x, x' \rangle)$. -/
theorem klDiv_vmfMechMeasure {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ)
    (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    InformationTheory.klDiv (vmfMechMeasure p κ x) (vmfMechMeasure p κ x') =
      ENNReal.ofReal (κ * Real.besselIRatio ((p : ℝ) / 2 - 1) κ *
        (1 - ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫)) := by
  let E := EuclideanSpace ℝ (Fin p)
  have _ : Nontrivial E := ⟨⟨x, 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩
  rcases hκ.eq_or_lt with rfl | hκpos
  · rw [vmfMechMeasure_zero_eq x, vmfMechMeasure_zero_eq x', InformationTheory.klDiv_self]; simp
  · have hd : 2 ≤ Module.finrank ℝ E := by rwa [finrank_euclideanSpace_fin]
    have _ : IsProbabilityMeasure (vmfMechMeasure p κ x) :=
      isProbabilityMeasure_vmfMechMeasure p hκpos.le x
    have _ : IsProbabilityMeasure (vmfMechMeasure p κ x') :=
      isProbabilityMeasure_vmfMechMeasure p hκpos.le x'
    let g : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (Real.exp ⟪κ • ((x : E) - (x' : E)), (y : E)⟫)
    have hdens := vmfMechMeasure_eq_withDensity_vmfMechMeasure hp hκpos x x'
    have hac : vmfMechMeasure p κ x ≪ vmfMechMeasure p κ x' := by
      rw [hdens]; exact withDensity_absolutelyContinuous _ _
    have hrn : (vmfMechMeasure p κ x).rnDeriv (vmfMechMeasure p κ x') =ᵐ[vmfMechMeasure p κ x'] g :=
      by rw [hdens]; exact Measure.rnDeriv_withDensity _ (by fun_prop)
    have hllr : llr (vmfMechMeasure p κ x) (vmfMechMeasure p κ x') =ᵐ[vmfMechMeasure p κ x]
        fun y : Metric.sphere (0 : E) 1 ↦ ⟪κ • ((x : E) - (x' : E)), (y : E)⟫ := by
      filter_upwards [hac hrn] with y hy
      simp only [llr_def, hy, g, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    have hint_lin : Integrable
        (fun y : Metric.sphere (0 : E) 1 ↦ ⟪κ • ((x : E) - (x' : E)), (y : E)⟫)
        (vmfMechMeasure p κ x) := by
      rw [vmfMechMeasure_apply, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg x hκpos.le]
      exact (TauCeti.Probability.memLp_inner_vonMisesFisherNaturalMeasure _ _ 1).integrable le_rfl
    rw [InformationTheory.klDiv_of_ac_of_integrable hac (hint_lin.congr hllr.symm),
      probReal_univ, probReal_univ, add_sub_cancel_right, integral_congr_ae hllr,
      vmfMechMeasure_apply, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg x hκpos.le]
    have hη : κ • (x : E) ≠ 0 := smul_ne_zero hκpos.ne' (ne_zero_of_mem_sphere one_ne_zero x)
    have hnorm : ‖κ • (x : E)‖ = κ := by simp [norm_smul, abs_of_pos hκpos]
    have hval := TauCeti.Probability.integral_inner_vonMisesFisherNaturalMeasure hd hη
      (κ • ((x : E) - (x' : E)))
    rw [finrank_euclideanSpace_fin, hnorm] at hval
    rw [hval, Real.besselIRatio_eq_div ((p : ℝ) / 2 - 1) hκpos,
      show ((p : ℝ) / 2 - 1) + 1 = (p : ℝ) / 2 by ring]
    congr 1
    have hx : ‖(x : E)‖ = 1 := by simp
    rw [inner_smul_left, inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, hx, one_pow,
      real_inner_comm (x' : E) (x : E)]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hκpos.ne']

/-- Exact KL divergence attainment at antipodal centers $x' = -x$:
$D_1(\mathrm{VMF}(x, \kappa) \Vert \mathrm{VMF}(-x, \kappa)) =
2\kappa \frac{I_{\nu+1}(\kappa)}{I_\nu(\kappa)}$. -/
theorem klDiv_vmfMechMeasure_antipodal {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    InformationTheory.klDiv (vmfMechMeasure p κ x)
        (vmfMechMeasure p κ ⟨-(x : EuclideanSpace ℝ (Fin p)), by simp⟩) =
      ENNReal.ofReal (2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) κ) := by
  rw [klDiv_vmfMechMeasure hp hκ x ⟨-(x : EuclideanSpace ℝ (Fin p)), by simp⟩,
    inner_sphere_antipodal x]
  congr 1; ring

/-- **KL divergence bound (Proposition 1)**: for $p \ge 2$, $\kappa \ge 0$, and all
$x, x' \in \mathbb{S}^{p-1}$,
$D_1(\mathrm{VMF}(x, \kappa) \Vert \mathrm{VMF}(x', \kappa)) \le
2\kappa \frac{I_{\nu+1}(\kappa)}{I_\nu(\kappa)}$. -/
theorem klDiv_vmfMechMeasure_le {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ)
    (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    InformationTheory.klDiv (vmfMechMeasure p κ x) (vmfMechMeasure p κ x') ≤
      ENNReal.ofReal (2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) κ) := by
  have hcs := (inner_sphere_mem_Icc x x').1
  rw [klDiv_vmfMechMeasure hp hκ x x']
  refine ENNReal.ofReal_le_ofReal ?_
  have hnn : 0 ≤ κ * Real.besselIRatio ((p : ℝ) / 2 - 1) κ :=
    mul_nonneg hκ (Real.besselIRatio_nonneg (nu_gt_neg_one hp) hκ)
  nlinarith

/-- Limit $\lim_{\alpha \to 1^+} D_\alpha(\mathrm{VMF}(x, \kappa) \Vert \mathrm{VMF}(x', \kappa))
= D_1(\mathrm{VMF}(x, \kappa) \Vert \mathrm{VMF}(x', \kappa))$ (Proposition 1). -/
theorem tendsto_renyiDiv_vmfMechMeasure_nhdsGT_one {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ)
    (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    Tendsto (fun α : ℝ ↦ InformationTheory.renyiDiv (ENNReal.ofReal α)
        (vmfMechMeasure p κ x) (vmfMechMeasure p κ x'))
      (𝓝[>] 1) (𝓝 (InformationTheory.klDiv (vmfMechMeasure p κ x) (vmfMechMeasure p κ x'))) := by
  have _ := isProbabilityMeasure_vmfMechMeasure p hκ x
  have _ := isProbabilityMeasure_vmfMechMeasure p hκ x'
  have hfin : InformationTheory.renyiDiv (ENNReal.ofReal 2)
      (vmfMechMeasure p κ x) (vmfMechMeasure p κ x') ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (renyiDiv_vmfMechMeasure_le hp hκ one_lt_two x x')
  exact InformationTheory.tendsto_renyiDiv_ofReal_nhdsGT_one one_lt_two hfin

/-- Limit $\lim_{\alpha \to 1^+} \tau_\alpha = 2\kappa \frac{I_{\nu+1}(\kappa)}{I_\nu(\kappa)}$
for the VMF RDP parameter (Proposition 1). -/
theorem tendsto_vmfTau_nhdsGT_one {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun α : ℝ ↦ vmfTau p κ α) (𝓝[>] 1)
      (𝓝 (2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) κ)) := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · simp
  · have hν := nu_gt_neg_one hp
    let ν : ℝ := (p : ℝ) / 2 - 1
    have h1eq : (2 * (1 : ℝ) - 1) * κ = κ := by ring
    have hlin : HasDerivAt (fun α : ℝ ↦ (2 * α - 1) * κ) (2 * κ) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).const_mul 2).sub_const 1).mul_const κ
    have hb : HasDerivAt (besselNorm ν) ((κ / 2) ^ (-ν) * Real.besselI (ν + 1) κ) κ :=
      hasDerivAt_besselNorm ν hκpos.ne'
    have hlog_b : HasDerivAt (fun x ↦ Real.log (besselNorm ν x))
        (((κ / 2) ^ (-ν) * Real.besselI (ν + 1) κ) / besselNorm ν κ)
        ((fun α : ℝ ↦ (2 * α - 1) * κ) 1) := by
      dsimp only
      rw [h1eq]
      exact hb.log (besselNorm_pos hν hκpos).ne'
    have hlog := hlog_b.comp (1 : ℝ) hlin
    dsimp only [Function.comp_def] at hlog
    have hval : ((κ / 2) ^ (-ν) * Real.besselI (ν + 1) κ) / besselNorm ν κ * (2 * κ) =
        2 * κ * Real.besselIRatio ν κ := by
      rw [Real.besselIRatio_eq_div ν hκpos]
      dsimp only [besselNorm]
      have hpow : (κ / 2) ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos (half_pos hκpos) _).ne'
      have hI : Real.besselI ν κ ≠ 0 := (Real.besselI_pos hν hκpos).ne'
      field_simp [hpow, hI]
    rw [hval] at hlog
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hlog).mono_left
      (nhdsWithin_mono 1 (fun _ hx ↦ (Set.mem_Ioi.mp hx).ne'))
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα' : 1 < α := hα
    have hJ : 0 < (2 * α - 1) * κ := mul_pos (by linarith) hκpos
    rw [slope_def_field, vmfTau_eq_vmfTauOfOrder,
      vmfTauOfOrder_eq_log_besselNorm_div hν hκpos hα', div_eq_inv_mul, h1eq,
      Real.log_div (besselNorm_pos hν hJ).ne' (besselNorm_pos hν hκpos).ne']

end VMFRenyiDivergence

/-! ### Monotonicity of $\tau_\alpha$ in $\kappa$ and $\nu$ (Theorem 1) -/

section VMFMonotonicity

private lemma sum_prod_symm_nonneg {N : ℕ} {f : ℕ → ℕ → ℝ}
    (h : ∀ s₁ s₂, 0 ≤ f s₁ s₂ + f s₂ s₁) :
    0 ≤ ∑ s₁ ∈ Finset.range N, ∑ s₂ ∈ Finset.range N, f s₁ s₂ := by
  set S : ℝ := ∑ s₁ ∈ Finset.range N, ∑ s₂ ∈ Finset.range N, f s₁ s₂
  have h2 : 2 * S = ∑ s₁ ∈ Finset.range N, ∑ s₂ ∈ Finset.range N, (f s₁ s₂ + f s₂ s₁) := by
    calc 2 * S = S + S := by ring
      _ = (∑ s₁ ∈ Finset.range N, ∑ s₂ ∈ Finset.range N, f s₁ s₂) +
            (∑ s₁ ∈ Finset.range N, ∑ s₂ ∈ Finset.range N, f s₂ s₁) := by
          congr 1; exact Finset.sum_comm
      _ = ∑ s₁ ∈ Finset.range N, ∑ s₂ ∈ Finset.range N, (f s₁ s₂ + f s₂ s₁) := by
          simp only [← Finset.sum_add_distrib]
  have hnn : 0 ≤ 2 * S := by
    rw [h2]; exact Finset.sum_nonneg fun s₁ _ ↦ Finset.sum_nonneg fun s₂ _ ↦ h s₁ s₂
  linarith

private lemma hasSum_besselNorm (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun s : ℕ ↦ (x / 2) ^ (2 * s) / ((s.factorial : ℝ) * Real.Gamma (ν + s + 1)))
      (besselNorm ν x) := by
  refine ((Real.hasSum_besselI ν x).mul_left ((x / 2) ^ (-ν))).congr_fun fun s ↦ ?_
  have hpow : (x / 2) ^ (-ν) * (x / 2) ^ ((2 * (s : ℝ) + ν)) = (x / 2) ^ (2 * s) := by
    rw [← Real.rpow_add (half_pos hx), show -ν + (2 * (s : ℝ) + ν) = ((2 * s : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast]
  rw [mul_div_assoc', hpow, show (s : ℝ) + ν + 1 = ν + (s : ℝ) + 1 by ring]

private lemma Gamma_add_nat_eq_prod_mul_Gamma {x : ℝ} (hx : 0 < x) :
    ∀ T : ℕ, Real.Gamma (x + T) = (∏ j ∈ Finset.range T, (x + j)) * Real.Gamma x := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      Finset.prod_range_succ]
    ring

/-- **Theorem 1(i)** in general form: for $\nu > -1$ and
$\alpha > 1$, $\tau_\alpha(\nu, \kappa)$ is monotonically increasing in $\kappa \ge 0$. -/
theorem vmfTauOfOrder_mono_kappa {ν α κ' κ : ℝ} (hν : -1 < ν) (hα : 1 < α)
    (hκ' : 0 ≤ κ') (hle : κ' ≤ κ) :
    vmfTauOfOrder ν κ' α ≤ vmfTauOfOrder ν κ α := by
  rcases hκ'.eq_or_lt with rfl | hκ'pos
  · rw [vmfTauOfOrder_zero]; exact vmfTauOfOrder_nonneg hν hle hα
  · have hκpos : 0 < κ := lt_of_lt_of_le hκ'pos hle
    set q : ℝ := 2 * α - 1
    have hq1 : 1 < q := by linarith
    have hJ : 0 < q * κ := mul_pos (by linarith) hκpos
    have hJ' : 0 < q * κ' := mul_pos (by linarith) hκ'pos
    rw [vmfTauOfOrder_eq_log_besselNorm_div hν hκ'pos hα,
      vmfTauOfOrder_eq_log_besselNorm_div hν hκpos hα]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log
      (div_pos (besselNorm_pos hν hJ') (besselNorm_pos hν hκ'pos)) ?_)
      (inv_nonneg.2 (by linarith))
    rw [div_le_div_iff₀ (besselNorm_pos hν hκ'pos) (besselNorm_pos hν hκpos)]
    have hL := (hasSum_besselNorm ν hJ').tendsto_sum_nat.mul
      (hasSum_besselNorm ν hκpos).tendsto_sum_nat
    have hR := (hasSum_besselNorm ν hJ).tendsto_sum_nat.mul
      (hasSum_besselNorm ν hκ'pos).tendsto_sum_nat
    refine le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun N ↦ ?_)
    let c : ℕ → ℝ := fun s ↦ (((s.factorial : ℝ) * Real.Gamma (ν + s + 1)) * 2 ^ (2 * s))⁻¹
    have hc_nn : ∀ s, 0 ≤ c s := fun s ↦ inv_nonneg.2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity))
    have hterm : ∀ (x : ℝ) (s : ℕ),
        (x / 2) ^ (2 * s) / ((s.factorial : ℝ) * Real.Gamma (ν + s + 1)) = c s * x ^ (2 * s) :=
      fun x s ↦ by
        dsimp only [c]; rw [div_pow, div_div, div_eq_inv_mul, mul_comm ((s.factorial : ℝ) * _)]
    simp_rw [hterm]
    rw [← sub_nonneg, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    refine sum_prod_symm_nonneg fun s₁ s₂ ↦ ?_
    have hfac : (c s₁ * (q * κ) ^ (2 * s₁) * (c s₂ * κ' ^ (2 * s₂)) -
          c s₁ * (q * κ') ^ (2 * s₁) * (c s₂ * κ ^ (2 * s₂))) +
        (c s₂ * (q * κ) ^ (2 * s₂) * (c s₁ * κ' ^ (2 * s₁)) -
          c s₂ * (q * κ') ^ (2 * s₂) * (c s₁ * κ ^ (2 * s₁))) =
        (c s₁ * c s₂) * ((q ^ (2 * s₁) - q ^ (2 * s₂)) *
          (κ ^ (2 * s₁) * κ' ^ (2 * s₂) - κ ^ (2 * s₂) * κ' ^ (2 * s₁))) := by
      simp only [mul_pow]; ring
    rw [hfac]
    refine mul_nonneg (mul_nonneg (hc_nn s₁) (hc_nn s₂)) ?_
    have hpair : ∀ {a b : ℕ}, b ≤ a →
        0 ≤ (q ^ (2 * a) - q ^ (2 * b)) *
          (κ ^ (2 * a) * κ' ^ (2 * b) - κ ^ (2 * b) * κ' ^ (2 * a)) := fun {a b} hab ↦ by
      have hqpow := pow_le_pow_right₀ hq1.le (Nat.mul_le_mul_left 2 hab)
      have hκpow : κ ^ (2 * b) * κ' ^ (2 * a) ≤ κ ^ (2 * a) * κ' ^ (2 * b) := by
        have hdiff : 2 * a = 2 * b + (2 * a - 2 * b) := by omega
        rw [hdiff, pow_add κ, pow_add κ']
        have hpow_le := pow_le_pow_left₀ hκ'pos.le hle (2 * a - 2 * b)
        have hbase : 0 ≤ κ ^ (2 * b) * κ' ^ (2 * b) := by positivity
        nlinarith
      exact mul_nonneg (sub_nonneg.2 hqpow) (sub_nonneg.2 hκpow)
    rcases le_total s₂ s₁ with hle' | hle'
    · exact hpair hle'
    · have hswap := hpair hle'; linarith

/-- **Theorem 1(i)**: for $p \ge 2$ and $\alpha > 1$, $\kappa \mapsto \tau_\alpha(p, \kappa)$ is
monotone increasing on $[0, \infty)$. -/
theorem vmfTau_mono_kappa {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα : 1 < α) :
    MonotoneOn (fun κ : ℝ ↦ vmfTau p κ α) (Set.Ici 0) := by
  intro κ' hκ' κ _ hle
  dsimp only; rw [vmfTau_eq_vmfTauOfOrder, vmfTau_eq_vmfTauOfOrder]
  exact vmfTauOfOrder_mono_kappa (nu_gt_neg_one hp) hα hκ' hle

/-- **Theorem 1(i)**: for $p \ge 2$ and $\alpha > 1$,
$\kappa \mapsto \tau_\alpha(p, \kappa)$ is an increasing function of $\kappa$ on $[1, \infty)$. -/
theorem vmfTau_mono_kappa_ge_one {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα : 1 < α) :
    MonotoneOn (fun κ : ℝ ↦ vmfTau p κ α) (Set.Ici 1) :=
  (vmfTau_mono_kappa hp hα).mono (fun _ h ↦ le_trans zero_le_one h)

/-- **Theorem 1(ii)**: for $\kappa \ge 0$ and
$\alpha > 1$, $\tau_\alpha(\nu, \kappa)$ is monotonically decreasing in order $\nu > -1$. -/
theorem vmfTauOfOrder_antitone_order {κ α ν' ν : ℝ} (hκ : 0 ≤ κ) (hα : 1 < α)
    (hν' : -1 < ν') (hle : ν' ≤ ν) :
    vmfTauOfOrder ν κ α ≤ vmfTauOfOrder ν' κ α := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · simp
  · have hν : -1 < ν := lt_of_lt_of_le hν' hle
    set q : ℝ := 2 * α - 1
    have hq1 : 1 < q := by linarith
    have hJ : 0 < q * κ := mul_pos (by linarith) hκpos
    rw [vmfTauOfOrder_eq_log_besselNorm_div hν hκpos hα,
      vmfTauOfOrder_eq_log_besselNorm_div hν' hκpos hα]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log
      (div_pos (besselNorm_pos hν hJ) (besselNorm_pos hν hκpos)) ?_)
      (inv_nonneg.2 (by linarith))
    rw [div_le_div_iff₀ (besselNorm_pos hν hκpos) (besselNorm_pos hν' hκpos)]
    have hL := (hasSum_besselNorm ν hJ).tendsto_sum_nat.mul
      (hasSum_besselNorm ν' hκpos).tendsto_sum_nat
    have hR := (hasSum_besselNorm ν' hJ).tendsto_sum_nat.mul
      (hasSum_besselNorm ν hκpos).tendsto_sum_nat
    refine le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun N ↦ ?_)
    let w : ℕ → ℝ := fun s ↦ (κ / 2) ^ (2 * s) / (s.factorial : ℝ)
    have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ div_nonneg (by positivity) (Nat.cast_nonneg _)
    have hterm₁ : ∀ (μ : ℝ) (s : ℕ),
        (q * κ / 2) ^ (2 * s) / ((s.factorial : ℝ) * Real.Gamma (μ + s + 1)) =
          q ^ (2 * s) * w s / Real.Gamma (μ + s + 1) := fun μ s ↦ by
      dsimp only [w]; rw [show q * κ / 2 = q * (κ / 2) by ring, mul_pow, mul_div_assoc', div_div]
    have hterm₂ : ∀ (μ : ℝ) (s : ℕ),
        (κ / 2) ^ (2 * s) / ((s.factorial : ℝ) * Real.Gamma (μ + s + 1)) =
          w s / Real.Gamma (μ + s + 1) := fun μ s ↦ by dsimp only [w]; rw [div_div]
    simp_rw [hterm₁, hterm₂]
    rw [← sub_nonneg, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    refine sum_prod_symm_nonneg fun s₁ s₂ ↦ ?_
    have hG₁ : 0 < Real.Gamma (ν + s₁ + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG₂ : 0 < Real.Gamma (ν + s₂ + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG₁' : 0 < Real.Gamma (ν' + s₁ + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG₂' : 0 < Real.Gamma (ν' + s₂ + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hfac :
        (q ^ (2 * s₁) * w s₁ / Real.Gamma (ν' + s₁ + 1) * (w s₂ / Real.Gamma (ν + s₂ + 1)) -
          q ^ (2 * s₁) * w s₁ / Real.Gamma (ν + s₁ + 1) * (w s₂ / Real.Gamma (ν' + s₂ + 1))) +
        (q ^ (2 * s₂) * w s₂ / Real.Gamma (ν' + s₂ + 1) * (w s₁ / Real.Gamma (ν + s₁ + 1)) -
          q ^ (2 * s₂) * w s₂ / Real.Gamma (ν + s₂ + 1) * (w s₁ / Real.Gamma (ν' + s₁ + 1))) =
        w s₁ * w s₂ / (Real.Gamma (ν + s₁ + 1) * Real.Gamma (ν + s₂ + 1) *
            Real.Gamma (ν' + s₁ + 1) * Real.Gamma (ν' + s₂ + 1)) *
          ((q ^ (2 * s₁) - q ^ (2 * s₂)) *
            (Real.Gamma (ν + s₁ + 1) * Real.Gamma (ν' + s₂ + 1) -
              Real.Gamma (ν' + s₁ + 1) * Real.Gamma (ν + s₂ + 1))) := by
      field_simp [hG₁.ne', hG₂.ne', hG₁'.ne', hG₂'.ne']; ring
    rw [hfac]
    refine mul_nonneg (div_nonneg (mul_nonneg (hw_nn s₁) (hw_nn s₂)) (by positivity)) ?_
    have hpair : ∀ {a b : ℕ}, b ≤ a →
        0 ≤ (q ^ (2 * a) - q ^ (2 * b)) *
          (Real.Gamma (ν + a + 1) * Real.Gamma (ν' + b + 1) -
            Real.Gamma (ν' + a + 1) * Real.Gamma (ν + b + 1)) := fun {a b} hab ↦ by
      have hqpow := pow_le_pow_right₀ hq1.le (Nat.mul_le_mul_left 2 hab)
      set T : ℕ := a - b
      have ha_eq : (a : ℝ) = (b : ℝ) + (T : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hab).symm
      have hx : 0 < ν + b + 1 := by linarith
      have hx' : 0 < ν' + b + 1 := by linarith
      have hGa : Real.Gamma (ν + a + 1) =
          (∏ j ∈ Finset.range T, (ν + b + 1 + j)) * Real.Gamma (ν + b + 1) := by
        rw [show ν + (a : ℝ) + 1 = (ν + b + 1) + (T : ℝ) by linarith]
        exact Gamma_add_nat_eq_prod_mul_Gamma hx T
      have hGa' : Real.Gamma (ν' + a + 1) =
          (∏ j ∈ Finset.range T, (ν' + b + 1 + j)) * Real.Gamma (ν' + b + 1) := by
        rw [show ν' + (a : ℝ) + 1 = (ν' + b + 1) + (T : ℝ) by linarith]
        exact Gamma_add_nat_eq_prod_mul_Gamma hx' T
      have hprod : ∏ j ∈ Finset.range T, (ν' + b + 1 + j) ≤
          ∏ j ∈ Finset.range T, (ν + b + 1 + j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
          (fun j _ ↦ by linarith)
      have hGprod : Real.Gamma (ν' + a + 1) * Real.Gamma (ν + b + 1) ≤
          Real.Gamma (ν + a + 1) * Real.Gamma (ν' + b + 1) := by
        rw [hGa, hGa']
        have hGnn := mul_nonneg (Real.Gamma_pos_of_pos hx).le (Real.Gamma_pos_of_pos hx').le
        calc (∏ j ∈ Finset.range T, (ν' + b + 1 + j)) * Real.Gamma (ν' + b + 1) *
              Real.Gamma (ν + b + 1)
            = (∏ j ∈ Finset.range T, (ν' + b + 1 + j)) *
              (Real.Gamma (ν + b + 1) * Real.Gamma (ν' + b + 1)) := by ring
          _ ≤ (∏ j ∈ Finset.range T, (ν + b + 1 + j)) *
              (Real.Gamma (ν + b + 1) * Real.Gamma (ν' + b + 1)) :=
              mul_le_mul_of_nonneg_right hprod hGnn
          _ = (∏ j ∈ Finset.range T, (ν + b + 1 + j)) * Real.Gamma (ν + b + 1) *
              Real.Gamma (ν' + b + 1) := by ring
      exact mul_nonneg (sub_nonneg.2 hqpow) (sub_nonneg.2 hGprod)
    rcases le_total s₂ s₁ with hle' | hle'
    · exact hpair hle'
    · have hswap := hpair hle'; linarith

/-- **Theorem 1(ii)** in `AntitoneOn` form on $(-1, \infty)$. -/
theorem vmfTauOfOrder_antitoneOn {κ α : ℝ} (hκ : 0 ≤ κ) (hα : 1 < α) :
    AntitoneOn (fun ν : ℝ ↦ vmfTauOfOrder ν κ α) (Set.Ioi (-1)) :=
  fun _ hν' _ _ hle ↦ vmfTauOfOrder_antitone_order hκ hα hν' hle

/-- **Theorem 1(ii)** in dimension $p$: for $\kappa \ge 0$, $\alpha > 1$, and $2 \le p_1 \le p_2$,
$\tau_\alpha(p_2, \kappa) \le \tau_\alpha(p_1, \kappa)$. -/
theorem vmfTau_antitone_dim {κ α : ℝ} (hκ : 0 ≤ κ) (hα : 1 < α) {p₁ p₂ : ℕ}
    (hp₁ : 2 ≤ p₁) (hle : p₁ ≤ p₂) :
    vmfTau p₂ κ α ≤ vmfTau p₁ κ α := by
  rw [vmfTau_eq_vmfTauOfOrder, vmfTau_eq_vmfTauOfOrder]
  have hνle : (p₁ : ℝ) / 2 - 1 ≤ (p₂ : ℝ) / 2 - 1 := by
    have hle' : (p₁ : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hle
    linarith
  exact vmfTauOfOrder_antitone_order hκ hα (nu_gt_neg_one hp₁) hνle

end VMFMonotonicity

/-! ### Multi-Variate VMF RDP and Flattening Optimality (Propositions 2 and 3) -/

section MultiVMFAndFlattening

/-- Product-measure additivity of Rényi divergence for the independent multi-variate VMF mechanism
(Proposition 2, Appendix A.2). -/
theorem renyiDiv_multiVmfMechMeasure {R : ℕ} (p : Fin R → ℕ) {κ : Fin R → ℝ}
    (hκ : ∀ i, 0 ≤ κ i) {α : ℝ} (hα : 0 < α)
    (x x' : ∀ i : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p i))) 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (multiVmfMechMeasure p κ x)
        (multiVmfMechMeasure p κ x') =
      ∑ i : Fin R, InformationTheory.renyiDiv (ENNReal.ofReal α)
        (vmfMechMeasure (p i) (κ i) (x i)) (vmfMechMeasure (p i) (κ i) (x' i)) := by
  have _ : ∀ i, IsProbabilityMeasure (vmfMechMeasure (p i) (κ i) (x i)) :=
    fun i ↦ isProbabilityMeasure_vmfMechMeasure (p i) (hκ i) (x i)
  have _ : ∀ i, IsProbabilityMeasure (vmfMechMeasure (p i) (κ i) (x' i)) :=
    fun i ↦ isProbabilityMeasure_vmfMechMeasure (p i) (hκ i) (x' i)
  rw [multiVmfMechMeasure_apply, multiVmfMechMeasure_apply]
  exact InformationTheory.renyiDiv_pi _ _ (ENNReal.ofReal_pos.2 hα).ne'

/-- Upper bound on the Rényi divergence of the independent multi-variate VMF mechanism. -/
theorem renyiDiv_multiVmfMechMeasure_le {R : ℕ} {p : Fin R → ℕ} (hp : ∀ i, 2 ≤ p i)
    {κ : Fin R → ℝ} (hκ : ∀ i, 0 ≤ κ i) {α : ℝ} (hα : 1 < α)
    (x x' : ∀ i : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p i))) 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (multiVmfMechMeasure p κ x)
        (multiVmfMechMeasure p κ x') ≤ ENNReal.ofReal (multiVmfTau p κ α) := by
  rw [renyiDiv_multiVmfMechMeasure p hκ (zero_lt_one.trans hα) x x', multiVmfTau_apply,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ vmfTau_nonneg (hp i) (hκ i) hα)]
  exact Finset.sum_le_sum fun i _ ↦ renyiDiv_vmfMechMeasure_le (hp i) (hκ i) hα (x i) (x' i)

/-- Exact attainment of `multiVmfTau p κ α` at blockwise antipodal centers $x'_i = -x_i$. -/
theorem renyiDiv_multiVmfMechMeasure_antipodal {R : ℕ} {p : Fin R → ℕ} (hp : ∀ i, 2 ≤ p i)
    {κ : Fin R → ℝ} (hκ : ∀ i, 0 ≤ κ i) {α : ℝ} (hα : 1 < α)
    (x : ∀ i : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p i))) 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (multiVmfMechMeasure p κ x)
        (multiVmfMechMeasure p κ (fun i ↦ ⟨-(x i : EuclideanSpace ℝ (Fin (p i))), by simp⟩)) =
      ENNReal.ofReal (multiVmfTau p κ α) := by
  rw [renyiDiv_multiVmfMechMeasure p hκ (zero_lt_one.trans hα), multiVmfTau_apply,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ vmfTau_nonneg (hp i) (hκ i) hα)]
  exact Finset.sum_congr rfl fun i _ ↦ renyiDiv_vmfMechMeasure_antipodal (hp i) (hκ i) hα (x i)

/-- **Proposition 2**: for $p_i \ge 2$, $\kappa_i \ge 0$, and
$\alpha > 1$, the independent multi-variate VMF mechanism satisfies $(\alpha, \tau_\alpha)$-Rényi
differential privacy with $\tau_\alpha = \sum_{i=1}^R \tau_\alpha(p_i, \kappa_i)$. -/
theorem isRenyiDP_multiVmfMechMeasure {R : ℕ} {p : Fin R → ℕ} (hp : ∀ i, 2 ≤ p i)
    {κ : Fin R → ℝ} (hκ : ∀ i, 0 ≤ κ i) {α : ℝ} (hα : 1 < α) :
    isRenyiDP (fun _ _ ↦ True) (multiVmfMechMeasure p κ) α (multiVmfTau p κ α) := by
  rw [isRenyiDP_iff]
  exact ⟨hα, Finset.sum_nonneg fun i _ ↦ vmfTau_nonneg (hp i) (hκ i) hα,
    fun x x' _ ↦ renyiDiv_multiVmfMechMeasure_le hp hκ hα x x'⟩

/-- KL divergence upper bound ($\alpha = 1$) for the independent multi-variate VMF mechanism. -/
theorem klDiv_multiVmfMechMeasure_le {R : ℕ} {p : Fin R → ℕ} (hp : ∀ i, 2 ≤ p i)
    {κ : Fin R → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    (x x' : ∀ i : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p i))) 1) :
    InformationTheory.klDiv (multiVmfMechMeasure p κ x) (multiVmfMechMeasure p κ x') ≤
      ENNReal.ofReal (∑ i : Fin R, 2 * κ i * Real.besselIRatio ((p i : ℝ) / 2 - 1) (κ i)) := by
  have _ : ∀ i, IsProbabilityMeasure (vmfMechMeasure (p i) (κ i) (x i)) :=
    fun i ↦ isProbabilityMeasure_vmfMechMeasure (p i) (hκ i) (x i)
  have _ : ∀ i, IsProbabilityMeasure (vmfMechMeasure (p i) (κ i) (x' i)) :=
    fun i ↦ isProbabilityMeasure_vmfMechMeasure (p i) (hκ i) (x' i)
  rw [← InformationTheory.renyiDiv_one, multiVmfMechMeasure_apply, multiVmfMechMeasure_apply,
    InformationTheory.renyiDiv_pi _ _ one_ne_zero]
  simp_rw [InformationTheory.renyiDiv_one]
  have hnn : ∀ i : Fin R, 0 ≤ 2 * κ i * Real.besselIRatio ((p i : ℝ) / 2 - 1) (κ i) :=
    fun i ↦ mul_nonneg (mul_nonneg zero_le_two (hκ i))
      (Real.besselIRatio_nonneg (nu_gt_neg_one (hp i)) (hκ i))
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn i)]
  exact Finset.sum_le_sum fun i _ ↦ klDiv_vmfMechMeasure_le (hp i) (hκ i) (x i) (x' i)

/-- **Proposition 3**: when all $R \ge 1$ blocks share the same
concentration $\kappa \ge 0$, flattening all blocks into a single sphere of total dimension
$P = \sum_{i=1}^R p_i$ achieves the smallest RDP bound $\tau_\alpha$. -/
theorem vmfTau_sum_le_multiVmfTau {R : ℕ} (hR : 1 ≤ R) {p : Fin R → ℕ} (hp : ∀ i, 2 ≤ p i)
    {κ α : ℝ} (hκ : 0 ≤ κ) (hα : 1 < α) :
    vmfTau (∑ i : Fin R, p i) κ α ≤ multiVmfTau p (fun _ ↦ κ) α := by
  have hi₀ : Fin R := ⟨0, hR⟩
  have hP2 : 2 ≤ ∑ i : Fin R, p i :=
    (hp hi₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ hi₀))
  have hsum : (R : ℝ) * vmfTau (∑ i : Fin R, p i) κ α ≤ multiVmfTau p (fun _ ↦ κ) α := by
    rw [multiVmfTau_apply]
    calc (R : ℝ) * vmfTau (∑ i : Fin R, p i) κ α
        = ∑ _i : Fin R, vmfTau (∑ j : Fin R, p j) κ α := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin R, vmfTau (p i) κ α := Finset.sum_le_sum fun i _ ↦
          vmfTau_antitone_dim hκ hα (hp i)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  calc vmfTau (∑ i : Fin R, p i) κ α
      = 1 * vmfTau (∑ i : Fin R, p i) κ α := (one_mul _).symm
    _ ≤ (R : ℝ) * vmfTau (∑ i : Fin R, p i) κ α :=
        mul_le_mul_of_nonneg_right hR1 (vmfTau_nonneg hP2 hκ hα)
    _ ≤ multiVmfTau p (fun _ ↦ κ) α := hsum

/-- **Proposition 3** in explicit $R = 1$, $p_1 = \sum_i p_i$ form.
-/
theorem multiVmfTau_flatten_is_best {R : ℕ} (hR : 1 ≤ R) {p : Fin R → ℕ} (hp : ∀ i, 2 ≤ p i)
    {κ α : ℝ} (hκ : 0 ≤ κ) (hα : 1 < α) :
    multiVmfTau (fun _ : Fin 1 ↦ ∑ i : Fin R, p i) (fun _ ↦ κ) α ≤
      multiVmfTau p (fun _ ↦ κ) α := by
  rw [multiVmfTau_fin_one]
  exact vmfTau_sum_le_multiVmfTau hR hp hκ hα

end MultiVMFAndFlattening

end Papers.arxiv_2502_04045
