module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Getter, "Digital implementations of
   deep feature extractors are intrinsically informative", arXiv:2502.15004 (v3),
   https://arxiv.org/abs/2502.15004, DOI: https://doi.org/10.1109/SampTA64769.2025.11133552.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15004.LCAPlancherel

import TauCeti.Analysis.Fourier.Pontryagin.DualEval
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# LCA Convolution Operator, $L^1 * L^2 \to L^2$ Fourier Convolution Theorem, and Modulus Domination

This module formalizes the convolution operator $\mathcal{C}_g(f) = f * g$ on $L^2(G)$, the
$L^1 * L^2 \to L^2$ Fourier convolution theorem and Parseval convolution norm identity, the
pointwise modulus operator $\sigma(f) = |f|$ on $L^2(G)$, and the modulus convolution domination
inequality $\|u * (\xi_0 \varphi)\|_2 \le \||u| * \varphi\|_2$ from Section III.A and Appendix D
Eq. (19) of Max Getter, *"Digital implementations of deep feature extractors are intrinsically
informative"* (`arXiv:2502.15004v3`):

1. **Left translation under `lcaFourierEquiv`** (`lcaFourierEquiv_leftTranslation_ae`):
   $\mathcal{F}(L_y u)(\xi) = \overline{\xi(y)}\,(\mathcal{F}u)(\xi)$ almost everywhere on
   $\widehat{G}$.
2. **Convolution operator $\mathcal{C}_g : L^2(G) \to L^2(G)$** (`convOpL1`, `convOp`,
   `norm_convOp_apply_le`, `opNorm_convOp_le`): bounded linear convolution operator on $L^2(G)$
   with Young's inequality $\|\mathcal{C}_g u\|_2 \le \|g\|_1 \|u\|_2$.
3. **$L^1 * L^2 \to L^2$ Fourier convolution theorem and Parseval norm identity**
   (`lcaFourierEquiv_convOp_ae`, `norm_convOp_sq_eq_integral`):
   $\mathcal{F}(\mathcal{C}_g u)(\xi) = (\mathcal{F}u)(\xi)\,\widehat{g}(\xi)$ almost everywhere
   and $\|\mathcal{C}_g u\|_2^2 = \int_{\widehat{G}} |(\mathcal{F}u)(\xi)|^2 |\widehat{g}(\xi)|^2
   \,\mathrm{d}\mu_{\widehat{G}}(\xi)$.
4. **Pointwise modulus $\sigma(u) = |u|$ and Appendix D Eq. (19) modulus domination**
   (`modulusLp`, `convOp_char_mul`, `norm_convOp_le_norm_convOp_modulusLp`,
   `norm_convOp_char_mul_le_norm_convOp_modulusLp`,
   `norm_convOp_char_mul_sq_le_norm_convOp_modulusLp_sq`):
   for $\varphi \in L^1(G, \mathbb{R})$ with $\varphi \ge 0$ a.e. and $\xi_0 \in \widehat{G}$,
   $\|\mathcal{C}_{\xi_0 \varphi} u\|_2^2 \le \|\mathcal{C}_\varphi |u|\|_2^2$.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2502_15004

universe u

section LCAConvolution

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]

/-! ### Section 1: Left Translation on $L^2(G)$ under `lcaFourierEquiv` -/

private lemma memLp_dualCharConj_mul (y : G)
    (ψ : Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)) :
    MemLp (fun ξ ↦ star (ξ y : ℂ) * ψ ξ) 2 (PontryaginDual.plancherelMeasure μG) := by
  refine (Lp.memLp ψ).mono
    ((continuous_star.comp
      (TauCeti.PontryaginDual.continuous_coe_eval_const y)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ))
    (.of_forall fun ξ ↦ by rw [norm_mul, norm_star, Circle.norm_coe, one_mul])

private def dualCharConjMulLp (y : G)
    (ψ : Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)) :
    Lp ℂ 2 (PontryaginDual.plancherelMeasure μG) :=
  (memLp_dualCharConj_mul μG y ψ).toLp (fun ξ ↦ star (ξ y : ℂ) * ψ ξ)

private lemma coeFn_dualCharConjMulLp (y : G)
    (ψ : Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)) :
    (dualCharConjMulLp μG y ψ : PontryaginDual G → ℂ)
      =ᵐ[PontryaginDual.plancherelMeasure μG] fun ξ ↦ star (ξ y : ℂ) * ψ ξ :=
  (memLp_dualCharConj_mul μG y ψ).coeFn_toLp

private lemma norm_dualCharConjMulLp (y : G)
    (ψ : Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)) :
    ‖dualCharConjMulLp μG y ψ‖ = ‖ψ‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (dualCharConjMulLp μG y ψ))
    (Lp.aestronglyMeasurable ψ) ?_
  filter_upwards [coeFn_dualCharConjMulLp μG y ψ] with ξ hξ
  rw [hξ, norm_mul, norm_star, Circle.norm_coe, one_mul]

private lemma continuous_dualCharConjMulLp (y : G) :
    Continuous (dualCharConjMulLp μG y) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : dualCharConjMulLp μG y ψ₁ - dualCharConjMulLp μG y ψ₂ =
      dualCharConjMulLp μG y (ψ₁ - ψ₂) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (dualCharConjMulLp μG y ψ₁) (dualCharConjMulLp μG y ψ₂),
      coeFn_dualCharConjMulLp μG y ψ₁, coeFn_dualCharConjMulLp μG y ψ₂,
      coeFn_dualCharConjMulLp μG y (ψ₁ - ψ₂), Lp.coeFn_sub ψ₁ ψ₂] with ξ h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply, mul_sub]
  rw [hsub, norm_dualCharConjMulLp]

/-- **Left Translation Property of `lcaFourierEquiv μG`**: translating `u ∈ L^2(G)` on the left by
`y : G` multiplies its Plancherel Fourier transform pointwise by `ξ ↦ star (ξ y : ℂ)`. -/
theorem lcaFourierEquiv_leftTranslation_ae (y : G) (u : Lp ℂ 2 μG) :
    (lcaFourierEquiv μG (MeasureTheory.Lp.leftTranslation μG 2 ℂ y u) : PontryaginDual G → ℂ)
      =ᵐ[PontryaginDual.plancherelMeasure μG]
    fun ξ ↦ star (ξ y : ℂ) * (lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ := by
  have heq : lcaFourierEquiv μG (MeasureTheory.Lp.leftTranslation μG 2 ℂ y u) =
      dualCharConjMulLp μG y (lcaFourierEquiv μG u) := by
    have hdense : Dense {v : Lp ℂ 2 μG |
        ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ v =ᵐ[μG] f} :=
      Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)
    refine congrFun (Continuous.ext_on hdense
      ((lcaFourierEquiv μG).continuous.comp
        (MeasureTheory.Lp.leftTranslation μG 2 ℂ y).continuous)
      ((continuous_dualCharConjMulLp μG y).comp (lcaFourierEquiv μG).continuous) ?_) u
    rintro v ⟨f, hfc, hfs, hvf⟩
    let fc : C_c(G, ℂ) := ⟨⟨f, hfc⟩, hfs⟩
    let yfc : C_c(G, ℂ) :=
      ⟨⟨fun x ↦ f (y⁻¹ * x), hfc.comp (continuous_const_mul y⁻¹)⟩,
        hfs.comp_homeomorph (Homeomorph.mulLeft y⁻¹)⟩
    have hv_eq : v = ccToLp μG fc := Lp.ext (hvf.trans (memLp_cc μG fc).coeFn_toLp.symm)
    have htr_eq : MeasureTheory.Lp.leftTranslation μG 2 ℂ y v = ccToLp μG yfc := by
      rw [hv_eq]; apply Lp.ext
      filter_upwards [MeasureTheory.Lp.coeFn_leftTranslation (𝕜 := ℂ) y (ccToLp μG fc),
        (measurePreserving_mul_left μG y⁻¹).quasiMeasurePreserving.ae
          (memLp_cc μG fc).coeFn_toLp,
        (memLp_cc μG yfc).coeFn_toLp] with x h1 h2 h3
      change (MeasureTheory.Lp.leftTranslation μG 2 ℂ y (ccToLp μG fc) : G → ℂ) x =
        ((memLp_cc μG yfc).toLp yfc : G → ℂ) x
      rw [h1, h3]; exact h2
    change lcaFourierEquiv μG (MeasureTheory.Lp.leftTranslation μG 2 ℂ y v) =
      dualCharConjMulLp μG y (lcaFourierEquiv μG v)
    rw [htr_eq, hv_eq]; apply Lp.ext
    filter_upwards [lcaFourierEquiv_cc_ae μG yfc,
      coeFn_dualCharConjMulLp μG y (lcaFourierEquiv μG (ccToLp μG fc)),
      lcaFourierEquiv_cc_ae μG fc] with ξ h1 h2 h3
    change (lcaFourierEquiv μG ((memLp_cc μG yfc).toLp yfc) : PontryaginDual G → ℂ) ξ =
      (dualCharConjMulLp μG y (lcaFourierEquiv μG (ccToLp μG fc)) : PontryaginDual G → ℂ) ξ
    rw [h1, h2]
    change PontryaginDual.l1FourierTransform μG (fun x ↦ f (y⁻¹ * x)) ξ =
      star (ξ y : ℂ) * (lcaFourierEquiv μG ((memLp_cc μG fc).toLp fc) : PontryaginDual G → ℂ) ξ
    rw [h3, PontryaginDual.l1FourierTransform_mul_left, map_inv, Circle.coe_inv_eq_conj,
      RCLike.star_def]
    rfl
  rw [heq]
  exact coeFn_dualCharConjMulLp μG y (lcaFourierEquiv μG u)

/-! ### Section 2: Convolution Operator $\mathcal{C}_g : L^2(G) \to L^2(G)$ -/

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- The convolution operator $\mathcal{C}_g : L^2(G) \to L^2(G)$ associated to an $L^1$ kernel
`g : Lp ℂ 1 μG`, defined via `MeasureTheory.Lp.convolutionL`. -/
def convOpL1 (g : Lp ℂ 1 μG) : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG :=
  MeasureTheory.Lp.convolutionL μG 2 (by norm_num) g

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- The convolution operator $\mathcal{C}_g : L^2(G) \to L^2(G)$ associated to an integrable
function `g : G → ℂ` (Section III.A). On the abelian group $G$,
$(g * u)(x) = \int_G g(y)\,u(y^{-1} x)\,\mathrm{d}\mu_G(y) = (u * g)(x)$. -/
def convOp {g : G → ℂ} (hg : Integrable g μG) : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG :=
  convOpL1 μG (hg.toL1 g)

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- Evaluation of `convOp μG hg u` as an $L^2(G)$-valued Bochner integral of left translates. -/
theorem convOp_apply {g : G → ℂ} (hg : Integrable g μG) (u : Lp ℂ 2 μG) :
    convOp μG hg u = ∫ y, g y • MeasureTheory.Lp.leftTranslation μG 2 ℂ y u ∂μG :=
  MeasureTheory.Lp.convolutionL_toL1 hg u

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- **Young's inequality** for `convOpL1`: `‖convOpL1 μG g u‖ ≤ ‖g‖ * ‖u‖`. -/
theorem norm_convOpL1_apply_le (g : Lp ℂ 1 μG) (u : Lp ℂ 2 μG) :
    ‖convOpL1 μG g u‖ ≤ ‖g‖ * ‖u‖ :=
  MeasureTheory.Lp.norm_convolutionL_apply_le g u

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- **Young's inequality** for `convOp`: `‖convOp μG hg u‖ ≤ (∫ x, ‖g x‖ ∂μG) * ‖u‖`. -/
theorem norm_convOp_apply_le {g : G → ℂ} (hg : Integrable g μG) (u : Lp ℂ 2 μG) :
    ‖convOp μG hg u‖ ≤ (∫ x, ‖g x‖ ∂μG) * ‖u‖ := by
  have hnorm : ‖hg.toL1 g‖ = ∫ x, ‖g x‖ ∂μG := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hg.coeFn_toL1.mono fun x hx ↦ congrArg norm hx)
  rw [← hnorm]
  exact norm_convOpL1_apply_le μG (hg.toL1 g) u

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- Operator norm bound for `convOp`: `‖convOp μG hg‖ ≤ ∫ x, ‖g x‖ ∂μG`. -/
theorem opNorm_convOp_le {g : G → ℂ} (hg : Integrable g μG) :
    ‖convOp μG hg‖ ≤ ∫ x, ‖g x‖ ∂μG :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _)
    (norm_convOp_apply_le μG hg)

/-! ### Section 3: $L^1 * L^2 \to L^2$ Fourier Convolution Theorem and Parseval Norm Identity -/

/-- For any `g ∈ L^1(G, μG)` and `u ∈ L^2(G, μG)`, the pointwise product
`ξ ↦ (lcaFourierEquiv μG u) ξ * l1FourierTransform μG g ξ` belongs to
`L^2(PontryaginDual G, plancherelMeasure μG)`. -/
theorem memLp_two_lcaFourierEquiv_mul_l1FourierTransform
    {g : G → ℂ} (hg : Integrable g μG) (u : Lp ℂ 2 μG) :
    MemLp (fun ξ ↦ (lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ *
      PontryaginDual.l1FourierTransform μG g ξ) 2 (PontryaginDual.plancherelMeasure μG) := by
  let C : ℝ := ∫ x, ‖g x‖ ∂μG
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  refine ((Lp.memLp (lcaFourierEquiv μG u)).const_mul (C : ℂ)).mono
    ((Lp.aestronglyMeasurable (lcaFourierEquiv μG u)).mul
      (PontryaginDual.continuous_l1FourierTransform hg).aestronglyMeasurable)
    (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC, mul_comm C]
  exact mul_le_mul_of_nonneg_left
    (PontryaginDual.norm_l1FourierTransform_le μG g ξ) (norm_nonneg _)

/-- **$L^1 * L^2 \to L^2$ Fourier Convolution Theorem**: for any integrable kernel `g : G → ℂ` and
`u : Lp ℂ 2 μG`, the Plancherel Fourier transform of `convOp μG hg u` is almost everywhere the
pointwise product `(lcaFourierEquiv μG u) ξ * l1FourierTransform μG g ξ`. -/
theorem lcaFourierEquiv_convOp_ae {g : G → ℂ} (hg : Integrable g μG) (u : Lp ℂ 2 μG) :
    (lcaFourierEquiv μG (convOp μG hg u) : PontryaginDual G → ℂ)
      =ᵐ[PontryaginDual.plancherelMeasure μG]
    fun ξ ↦ (lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ *
      PontryaginDual.l1FourierTransform μG g ξ := by
  let μDual := PontryaginDual.plancherelMeasure μG
  have hmem := memLp_two_lcaFourierEquiv_mul_l1FourierTransform μG hg u
  let Ψ : Lp ℂ 2 μDual := hmem.toLp (fun ξ ↦
    (lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ *
      PontryaginDual.l1FourierTransform μG g ξ)
  have heq : lcaFourierEquiv μG (convOp μG hg u) = Ψ := by
    refine ext_inner_right ℂ fun ψ ↦ ?_
    let L : Lp ℂ 2 μG →L[ℂ] ℂ :=
      (innerSL ℂ ψ).comp (lcaFourierEquiv μG).toContinuousLinearEquiv.toContinuousLinearMap
    have hint_tr : Integrable (fun y ↦ g y • MeasureTheory.Lp.leftTranslation μG 2 ℂ y u) μG :=
      MeasureTheory.Lp.integrable_smul_leftTranslation (by norm_num) hg u
    have hcomm : (∫ y, ⟪ψ, lcaFourierEquiv μG
          (g y • MeasureTheory.Lp.leftTranslation μG 2 ℂ y u)⟫_ℂ ∂μG) =
        ⟪ψ, lcaFourierEquiv μG (convOp μG hg u)⟫_ℂ := by
      rw [convOp_apply]; exact L.integral_comp_comm hint_tr
    let φ : PontryaginDual G → ℂ :=
      fun ξ ↦ star ((lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ) * ψ ξ
    have hφ_int : Integrable φ μDual :=
      (Complex.conjLIE.isometry.lipschitzWith.comp_memLp (by simp)
        (Lp.memLp (lcaFourierEquiv μG u))).integrable_mul (Lp.memLp ψ)
    have htr_inner (y : G) :
        ⟪lcaFourierEquiv μG (MeasureTheory.Lp.leftTranslation μG 2 ℂ y u), ψ⟫_ℂ =
          MeasureTheory.lcaInvFourierTransform μDual φ y := by
      rw [L2.inner_def, MeasureTheory.lcaInvFourierTransform_def]
      refine integral_congr_ae ?_
      filter_upwards [lcaFourierEquiv_leftTranslation_ae μG y u] with ξ hξ
      dsimp only [φ]
      rw [RCLike.inner_apply', hξ, RCLike.star_def, map_mul, starRingEnd_self_apply]
      ring
    have hLHS : ⟪lcaFourierEquiv μG (convOp μG hg u), ψ⟫_ℂ =
        ∫ y, star (g y) * MeasureTheory.lcaInvFourierTransform μDual φ y ∂μG := by
      have h1 := congrArg star hcomm.symm
      rw [RCLike.star_def, inner_conj_symm, ← integral_conj] at h1
      refine h1.trans (integral_congr_ae (.of_forall fun y ↦ ?_))
      dsimp only
      rw [LinearIsometryEquiv.map_smul, inner_smul_right, map_mul, inner_conj_symm,
        ← RCLike.star_def, htr_inner y]
    rw [hLHS, integral_conj_mul_lcaInvFourierTransform_of_integrable μG hg hφ_int, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with ξ hξ
    change star (PontryaginDual.l1FourierTransform μG g ξ) *
        (star ((lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ) * ψ ξ) = ⟪Ψ ξ, ψ ξ⟫_ℂ
    rw [RCLike.inner_apply', hξ, RCLike.star_def, map_mul]
    ring
  rw [heq]; exact hmem.coeFn_toLp

/-- Integrability of `ξ ↦ ‖(lcaFourierEquiv μG u) ξ‖ ^ 2 * ‖l1FourierTransform μG g ξ‖ ^ 2` with
respect to `plancherelMeasure μG`. -/
theorem integrable_norm_sq_lcaFourierEquiv_mul
    {g : G → ℂ} (hg : Integrable g μG) (u : Lp ℂ 2 μG) :
    Integrable (fun ξ ↦ ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 *
      ‖PontryaginDual.l1FourierTransform μG g ξ‖ ^ 2)
      (PontryaginDual.plancherelMeasure μG) := by
  have hmem := memLp_two_lcaFourierEquiv_mul_l1FourierTransform μG hg u
  refine ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).congr
    (.of_forall fun ξ ↦ by dsimp only; rw [norm_mul, mul_pow])

/-- **Parseval Convolution Norm Identity**: for any integrable kernel `g : G → ℂ` and
`u : Lp ℂ 2 μG`,
`‖convOp μG hg u‖ ^ 2 = ∫ ξ, ‖(lcaFourierEquiv μG u) ξ‖ ^ 2 * ‖ĝ(ξ)‖ ^ 2`
with respect to `plancherelMeasure μG`. -/
theorem norm_convOp_sq_eq_integral {g : G → ℂ} (hg : Integrable g μG) (u : Lp ℂ 2 μG) :
    ‖convOp μG hg u‖ ^ 2 =
      ∫ ξ, ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 *
        ‖PontryaginDual.l1FourierTransform μG g ξ‖ ^ 2
        ∂(PontryaginDual.plancherelMeasure μG) := by
  have hmem := memLp_two_lcaFourierEquiv_mul_l1FourierTransform μG hg u
  rw [← (lcaFourierEquiv μG).norm_map (convOp μG hg u)]
  have heq : lcaFourierEquiv μG (convOp μG hg u) =
      hmem.toLp (fun ξ ↦ (lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ *
        PontryaginDual.l1FourierTransform μG g ξ) :=
    Lp.ext ((lcaFourierEquiv_convOp_ae μG hg u).trans hmem.coeFn_toLp.symm)
  rw [heq, norm_sq_toLp_eq_integral hmem]
  exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [norm_mul, mul_pow])

/-! ### Section 4: Pointwise Modulus $\sigma(f) = |f|$ and Modulus Convolution Domination -/

end LCAConvolution

section ModulusLp

variable {G : Type u} [MeasurableSpace G] (μG : Measure G)

/-- Taking the pointwise complex-cast norm `x ↦ ((‖u x‖ : ℝ) : ℂ)` preserves `MemLp _ 2 μG`. -/
lemma memLp_modulus (u : Lp ℂ 2 μG) : MemLp (fun x ↦ ((‖u x‖ : ℝ) : ℂ)) 2 μG := by
  refine (Lp.memLp u).mono
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u).norm)
    (.of_forall fun x ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])

/-- Pointwise modulus nonlinearity $\sigma(u) = |u|$ on `Lp ℂ 2 μG` (Section III.A, line 323). -/
def modulusLp (u : Lp ℂ 2 μG) : Lp ℂ 2 μG :=
  (memLp_modulus μG u).toLp (fun x ↦ ((‖u x‖ : ℝ) : ℂ))

/-- Almost-everywhere evaluation of `modulusLp μG u`. -/
theorem coeFn_modulusLp (u : Lp ℂ 2 μG) :
    (modulusLp μG u : G → ℂ) =ᵐ[μG] fun x ↦ ((‖u x‖ : ℝ) : ℂ) :=
  (memLp_modulus μG u).coeFn_toLp

/-- The pointwise modulus of `0` is `0`. -/
@[simp]
theorem modulusLp_zero : modulusLp μG 0 = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_modulusLp μG 0, Lp.coeFn_zero ℂ 2 μG] with x h1 h2
  rw [h1, h2, Pi.zero_apply, norm_zero, Complex.ofReal_zero]

/-- The pointwise modulus preserves the $L^2$ norm: `‖modulusLp μG u‖ = ‖u‖`. -/
@[simp]
theorem norm_modulusLp (u : Lp ℂ 2 μG) : ‖modulusLp μG u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (modulusLp μG u))
    (Lp.aestronglyMeasurable u) ?_
  filter_upwards [coeFn_modulusLp μG u] with x hx
  rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

/-- The pointwise modulus is non-expansive on `Lp ℂ 2 μG`:
`‖modulusLp μG u - modulusLp μG v‖ ≤ ‖u - v‖`. -/
theorem norm_modulusLp_sub_le (u v : Lp ℂ 2 μG) :
    ‖modulusLp μG u - modulusLp μG v‖ ≤ ‖u - v‖ := by
  have hsq_eq (w : Lp ℂ 2 μG) : ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μG := by
    have hw : (Lp.memLp w).toLp w = w := Lp.ext (Lp.memLp w).coeFn_toLp
    simpa [hw] using norm_sq_toLp_eq_integral (Lp.memLp w)
  have hsq : ‖modulusLp μG u - modulusLp μG v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [hsq_eq, hsq_eq]
    refine integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)) ?_
    filter_upwards [Lp.coeFn_sub (modulusLp μG u) (modulusLp μG v),
      coeFn_modulusLp μG u, coeFn_modulusLp μG v, Lp.coeFn_sub u v] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hle := abs_norm_sub_norm_le (u x) (v x)
    nlinarith [abs_nonneg (‖u x‖ - ‖v x‖), norm_nonneg (u x - v x)]
  nlinarith [norm_nonneg (modulusLp μG u - modulusLp μG v), norm_nonneg (u - v)]

/-- The pointwise modulus `modulusLp μG` is $1$-Lipschitz on `Lp ℂ 2 μG`. -/
theorem lipschitzWith_one_modulusLp : LipschitzWith 1 (modulusLp μG) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [dist_eq_norm] using norm_modulusLp_sub_le μG u v

/-- Positive homogeneity of `modulusLp μG` for nonnegative real scalars `c ≥ 0`. -/
theorem modulusLp_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : Lp ℂ 2 μG) :
    modulusLp μG ((c : ℂ) • u) = (c : ℂ) • modulusLp μG u := by
  apply Lp.ext
  filter_upwards [coeFn_modulusLp μG ((c : ℂ) • u), Lp.coeFn_smul (c : ℂ) u,
    Lp.coeFn_smul (c : ℂ) (modulusLp μG u), coeFn_modulusLp μG u] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hc, Complex.ofReal_mul]

private lemma re_inner_le_modulusLp (a b : Lp ℂ 2 μG) :
    RCLike.re ⟪a, b⟫_ℂ ≤ RCLike.re ⟪modulusLp μG a, modulusLp μG b⟫_ℂ := by
  have h1 := RCLike.reCLM (K := ℂ).integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) a b)
  have h2 := RCLike.reCLM (K := ℂ).integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) (modulusLp μG a) (modulusLp μG b))
  change (∫ x, RCLike.re ⟪a x, b x⟫_ℂ ∂μG) = RCLike.re (∫ x, ⟪a x, b x⟫_ℂ ∂μG) at h1
  change (∫ x, RCLike.re ⟪(modulusLp μG a) x, (modulusLp μG b) x⟫_ℂ ∂μG) =
    RCLike.re (∫ x, ⟪(modulusLp μG a) x, (modulusLp μG b) x⟫_ℂ ∂μG) at h2
  rw [L2.inner_def, L2.inner_def, ← h1, ← h2]
  refine integral_mono_ae
    (RCLike.reCLM (K := ℂ).integrable_comp (L2.integrable_inner (𝕜 := ℂ) a b))
    (RCLike.reCLM (K := ℂ).integrable_comp
      (L2.integrable_inner (𝕜 := ℂ) (modulusLp μG a) (modulusLp μG b))) ?_
  filter_upwards [coeFn_modulusLp μG a, coeFn_modulusLp μG b] with x ha hb
  change RCLike.re ⟪a x, b x⟫_ℂ ≤ RCLike.re ⟪(modulusLp μG a) x, (modulusLp μG b) x⟫_ℂ
  rw [ha, hb, RCLike.inner_apply' (𝕜 := ℂ) ((‖a x‖ : ℝ) : ℂ), Complex.conj_ofReal,
    ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm (a x) (b x))

private lemma re_inner_ofReal_smul (a b : Lp ℂ 2 μG) (c : ℝ) :
    RCLike.re ⟪a, (c : ℂ) • b⟫_ℂ = c * RCLike.re ⟪a, b⟫_ℂ := by
  rw [inner_smul_right, RCLike.re_eq_complex_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end ModulusLp

section ModulusConvolutionDomination

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
/-- Pointwise modulus is invariant under character modulation:
`modulusLp μG (charMulLp μG ξ₀ u) = modulusLp μG u`. -/
@[simp]
theorem modulusLp_charMulLp (ξ₀ : PontryaginDual G) (u : Lp ℂ 2 μG) :
    modulusLp μG (charMulLp μG ξ₀ u) = modulusLp μG u := by
  apply Lp.ext
  filter_upwards [coeFn_modulusLp μG (charMulLp μG ξ₀ u),
    coeFn_charMulLp μG ξ₀ u, coeFn_modulusLp μG u] with x h1 h2 h3
  rw [h1, h2, h3, norm_mul, Circle.norm_coe, one_mul]

omit [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.Regular] in
/-- Left translation commutes with the pointwise modulus `modulusLp μG`. -/
theorem leftTranslation_modulusLp (y : G) (u : Lp ℂ 2 μG) :
    MeasureTheory.Lp.leftTranslation μG 2 ℂ y (modulusLp μG u) =
      modulusLp μG (MeasureTheory.Lp.leftTranslation μG 2 ℂ y u) := by
  apply Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_leftTranslation (𝕜 := ℂ) y (modulusLp μG u),
    (measurePreserving_mul_left μG y⁻¹).quasiMeasurePreserving.ae (coeFn_modulusLp μG u),
    coeFn_modulusLp μG (MeasureTheory.Lp.leftTranslation μG 2 ℂ y u),
    MeasureTheory.Lp.coeFn_leftTranslation (𝕜 := ℂ) y u] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
/-- Multiplying an integrable function `g : G → ℂ` by a character `ξ₀ : PontryaginDual G`
preserves integrability. -/
lemma integrable_char_mul (ξ₀ : PontryaginDual G) {g : G → ℂ} (hg : Integrable g μG) :
    Integrable (fun x ↦ (ξ₀ x : ℂ) * g x) μG := by
  refine hg.norm.mono'
    ((continuous_subtype_val.comp (map_continuous ξ₀)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_mul, Circle.norm_coe, one_mul])

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
/-- The $L^1$ Fourier transform of a character-modulated kernel `x ↦ (ξ₀ x : ℂ) * g x` is the
frequency translate `ξ ↦ l1FourierTransform μG g (ξ₀⁻¹ * ξ)`. -/
lemma l1FourierTransform_char_mul (ξ₀ : PontryaginDual G) (g : G → ℂ) (ξ : PontryaginDual G) :
    PontryaginDual.l1FourierTransform μG (fun x ↦ (ξ₀ x : ℂ) * g x) ξ =
      PontryaginDual.l1FourierTransform μG g (ξ₀⁻¹ * ξ) := by
  simp only [PontryaginDual.l1FourierTransform_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change ((ξ₀ x : ℂ) * g x) * star (ξ x : ℂ) = g x * star ((ξ₀⁻¹ * ξ) x : ℂ)
  have hc : star ((ξ₀⁻¹ * ξ) x : ℂ) = (ξ₀ x : ℂ) * star (ξ x : ℂ) := by
    have hmul : ((ξ₀⁻¹ * ξ) x : ℂ) = (ξ₀ x⁻¹ : ℂ) * (ξ x : ℂ) := by
      rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, ← map_inv, Circle.coe_mul]
    have hc0 : star (ξ₀ x⁻¹ : ℂ) = (ξ₀ x : ℂ) := by
      rw [map_inv, Circle.coe_inv_eq_conj, RCLike.star_def, RCLike.conj_conj]
    rw [hmul, star_mul', hc0]
  rw [hc]; ring

/-- **Character Modulation Identity for `convOp`**: convolving `u ∈ L^2(G)` with the modulated
kernel `x ↦ (ξ₀ x : ℂ) * g x` equals `charMulLp μG ξ₀ (convOp μG hg (charMulLp μG ξ₀⁻¹ u))`. -/
theorem convOp_char_mul (ξ₀ : PontryaginDual G) {g : G → ℂ} (hg : Integrable g μG)
    (u : Lp ℂ 2 μG) :
    convOp μG (integrable_char_mul μG ξ₀ hg) u =
      charMulLp μG ξ₀ (convOp μG hg (charMulLp μG ξ₀⁻¹ u)) := by
  let μDual := PontryaginDual.plancherelMeasure μG
  refine (lcaFourierEquiv μG).injective (Lp.ext ?_)
  filter_upwards [lcaFourierEquiv_convOp_ae μG (integrable_char_mul μG ξ₀ hg) u,
    lcaFourierEquiv_charMulLp_ae μG ξ₀ (convOp μG hg (charMulLp μG ξ₀⁻¹ u)),
    (measurePreserving_mul_left μDual ξ₀⁻¹).quasiMeasurePreserving.ae
      (lcaFourierEquiv_convOp_ae μG hg (charMulLp μG ξ₀⁻¹ u)),
    (measurePreserving_mul_left μDual ξ₀⁻¹).quasiMeasurePreserving.ae
      (lcaFourierEquiv_charMulLp_ae μG ξ₀⁻¹ u)] with ξ h1 h2 h3 h4
  rw [h1, l1FourierTransform_char_mul, h2, h3, h4, inv_inv, mul_inv_cancel_left]

/-- Convolving with `x ↦ (ξ₀ x : ℂ) * g x` has the same $L^2$ norm as convolving
`charMulLp μG ξ₀⁻¹ u` with `g`. -/
theorem norm_convOp_char_mul (ξ₀ : PontryaginDual G) {g : G → ℂ} (hg : Integrable g μG)
    (u : Lp ℂ 2 μG) :
    ‖convOp μG (integrable_char_mul μG ξ₀ hg) u‖ =
      ‖convOp μG hg (charMulLp μG ξ₀⁻¹ u)‖ := by
  rw [convOp_char_mul, norm_charMulLp]

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma re_inner_convOp_ofReal_eq (a w : Lp ℂ 2 μG) {φ : G → ℝ} (hφ_int : Integrable φ μG) :
    RCLike.re ⟪a, convOp μG hφ_int.ofReal w⟫_ℂ =
      ∫ y, φ y * RCLike.re ⟪a, MeasureTheory.Lp.leftTranslation μG 2 ℂ y w⟫_ℂ ∂μG := by
  let F : Lp ℂ 2 μG →L[ℝ] ℝ := (RCLike.reCLM (K := ℂ)).comp ((innerSL ℂ a).restrictScalars ℝ)
  have hint_tr : Integrable
      (fun y ↦ (φ y : ℂ) • MeasureTheory.Lp.leftTranslation μG 2 ℂ y w) μG :=
    MeasureTheory.Lp.integrable_smul_leftTranslation (by norm_num) hφ_int.ofReal w
  have hcomm := F.integral_comp_comm hint_tr
  change (∫ y, RCLike.re ⟪a, (φ y : ℂ) • MeasureTheory.Lp.leftTranslation μG 2 ℂ y w⟫_ℂ ∂μG) =
    RCLike.re ⟪a, ∫ y, (φ y : ℂ) • MeasureTheory.Lp.leftTranslation μG 2 ℂ y w ∂μG⟫_ℂ at hcomm
  rw [convOp_apply]
  exact hcomm.symm.trans (integral_congr_ae (.of_forall fun y ↦ re_inner_ofReal_smul μG a _ (φ y)))

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma integrable_mul_re_inner_leftTranslation (a w : Lp ℂ 2 μG)
    {φ : G → ℝ} (hφ_int : Integrable φ μG) :
    Integrable
      (fun y ↦ φ y * RCLike.re ⟪a, MeasureTheory.Lp.leftTranslation μG 2 ℂ y w⟫_ℂ) μG := by
  let F : Lp ℂ 2 μG →L[ℝ] ℝ := (RCLike.reCLM (K := ℂ)).comp ((innerSL ℂ a).restrictScalars ℝ)
  have hint_tr : Integrable
      (fun y ↦ (φ y : ℂ) • MeasureTheory.Lp.leftTranslation μG 2 ℂ y w) μG :=
    MeasureTheory.Lp.integrable_smul_leftTranslation (by norm_num) hφ_int.ofReal w
  exact (F.integrable_comp hint_tr).congr (.of_forall fun y ↦ re_inner_ofReal_smul μG a _ (φ y))

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma re_inner_convOp_ofReal_le_modulusLp (a v : Lp ℂ 2 μG)
    {φ : G → ℝ} (hφ_int : Integrable φ μG) (hφ_nonneg : ∀ᵐ x ∂μG, 0 ≤ φ x) :
    RCLike.re ⟪a, convOp μG hφ_int.ofReal v⟫_ℂ ≤
      RCLike.re ⟪modulusLp μG a, convOp μG hφ_int.ofReal (modulusLp μG v)⟫_ℂ := by
  rw [re_inner_convOp_ofReal_eq μG a v hφ_int,
    re_inner_convOp_ofReal_eq μG (modulusLp μG a) (modulusLp μG v) hφ_int]
  refine integral_mono_ae
    (integrable_mul_re_inner_leftTranslation μG a v hφ_int)
    (integrable_mul_re_inner_leftTranslation μG (modulusLp μG a) (modulusLp μG v) hφ_int) ?_
  filter_upwards [hφ_nonneg] with y hy
  change φ y * RCLike.re ⟪a, MeasureTheory.Lp.leftTranslation μG 2 ℂ y v⟫_ℂ ≤
    φ y * RCLike.re ⟪modulusLp μG a,
      MeasureTheory.Lp.leftTranslation μG 2 ℂ y (modulusLp μG v)⟫_ℂ
  rw [leftTranslation_modulusLp]
  exact mul_le_mul_of_nonneg_left
    (re_inner_le_modulusLp μG a (MeasureTheory.Lp.leftTranslation μG 2 ℂ y v)) hy

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- **Modulus Convolution Domination (Squared)**: for any `u : Lp ℂ 2 μG` and nonnegative integrable
kernel `φ : G → ℝ`,
`‖convOp μG hφ_int.ofReal u‖ ^ 2 ≤ ‖convOp μG hφ_int.ofReal (modulusLp μG u)‖ ^ 2`. -/
theorem norm_convOp_sq_le_norm_convOp_modulusLp_sq (u : Lp ℂ 2 μG)
    {φ : G → ℝ} (hφ_int : Integrable φ μG) (hφ_nonneg : ∀ᵐ x ∂μG, 0 ≤ φ x) :
    ‖convOp μG hφ_int.ofReal u‖ ^ 2 ≤
      ‖convOp μG hφ_int.ofReal (modulusLp μG u)‖ ^ 2 := by
  let b₁ := convOp μG hφ_int.ofReal u
  let b₂ := convOp μG hφ_int.ofReal (modulusLp μG u)
  have hre_symm (x y : Lp ℂ 2 μG) : RCLike.re ⟪x, y⟫_ℂ = RCLike.re ⟪y, x⟫_ℂ := by
    rw [← inner_conj_symm y x, RCLike.conj_re]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) b₁, ← inner_self_eq_norm_sq (𝕜 := ℂ) b₂,
    re_inner_convOp_ofReal_eq μG b₁ u hφ_int,
    re_inner_convOp_ofReal_eq μG b₂ (modulusLp μG u) hφ_int]
  refine integral_mono_ae
    (integrable_mul_re_inner_leftTranslation μG b₁ u hφ_int)
    (integrable_mul_re_inner_leftTranslation μG b₂ (modulusLp μG u) hφ_int) ?_
  filter_upwards [hφ_nonneg] with y hy
  refine mul_le_mul_of_nonneg_left ?_ hy
  rw [hre_symm b₁ _, hre_symm b₂ _, leftTranslation_modulusLp]
  exact re_inner_convOp_ofReal_le_modulusLp μG
    (MeasureTheory.Lp.leftTranslation μG 2 ℂ y u) u hφ_int hφ_nonneg

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- **Modulus Convolution Domination**: for any `u : Lp ℂ 2 μG` and nonnegative integrable kernel
`φ : G → ℝ`, `‖convOp μG hφ_int.ofReal u‖ ≤ ‖convOp μG hφ_int.ofReal (modulusLp μG u)‖`. -/
theorem norm_convOp_le_norm_convOp_modulusLp (u : Lp ℂ 2 μG)
    {φ : G → ℝ} (hφ_int : Integrable φ μG) (hφ_nonneg : ∀ᵐ x ∂μG, 0 ≤ φ x) :
    ‖convOp μG hφ_int.ofReal u‖ ≤
      ‖convOp μG hφ_int.ofReal (modulusLp μG u)‖ := by
  have hsq := norm_convOp_sq_le_norm_convOp_modulusLp_sq μG u hφ_int hφ_nonneg
  nlinarith [norm_nonneg (convOp μG hφ_int.ofReal u),
    norm_nonneg (convOp μG hφ_int.ofReal (modulusLp μG u))]

/-- **Appendix D Eq. (19) Character-Modulated Modulus Convolution Domination (Squared)**: for any
`u : Lp ℂ 2 μG`, character `ξ₀ : PontryaginDual G`, and nonnegative integrable kernel `φ : G → ℝ`,
`‖u * (ξ₀ φ)‖₂² ≤ ‖|u| * φ‖₂²`. -/
theorem norm_convOp_char_mul_sq_le_norm_convOp_modulusLp_sq
    (ξ₀ : PontryaginDual G) (u : Lp ℂ 2 μG)
    {φ : G → ℝ} (hφ_int : Integrable φ μG) (hφ_nonneg : ∀ᵐ x ∂μG, 0 ≤ φ x) :
    ‖convOp μG (integrable_char_mul μG ξ₀ hφ_int.ofReal) u‖ ^ 2 ≤
      ‖convOp μG hφ_int.ofReal (modulusLp μG u)‖ ^ 2 := by
  calc ‖convOp μG (integrable_char_mul μG ξ₀ hφ_int.ofReal) u‖ ^ 2
      = ‖convOp μG hφ_int.ofReal (charMulLp μG ξ₀⁻¹ u)‖ ^ 2 := by rw [norm_convOp_char_mul]
    _ ≤ ‖convOp μG hφ_int.ofReal (modulusLp μG (charMulLp μG ξ₀⁻¹ u))‖ ^ 2 :=
        norm_convOp_sq_le_norm_convOp_modulusLp_sq μG (charMulLp μG ξ₀⁻¹ u) hφ_int hφ_nonneg
    _ = ‖convOp μG hφ_int.ofReal (modulusLp μG u)‖ ^ 2 := by rw [modulusLp_charMulLp]

/-- **Appendix D Eq. (19) Character-Modulated Modulus Convolution Domination**: for any
`u : Lp ℂ 2 μG`, character `ξ₀ : PontryaginDual G`, and nonnegative integrable kernel `φ : G → ℝ`,
`‖u * (ξ₀ φ)‖₂ ≤ ‖|u| * φ‖₂`. -/
theorem norm_convOp_char_mul_le_norm_convOp_modulusLp
    (ξ₀ : PontryaginDual G) (u : Lp ℂ 2 μG)
    {φ : G → ℝ} (hφ_int : Integrable φ μG) (hφ_nonneg : ∀ᵐ x ∂μG, 0 ≤ φ x) :
    ‖convOp μG (integrable_char_mul μG ξ₀ hφ_int.ofReal) u‖ ≤
      ‖convOp μG hφ_int.ofReal (modulusLp μG u)‖ := by
  calc ‖convOp μG (integrable_char_mul μG ξ₀ hφ_int.ofReal) u‖
      = ‖convOp μG hφ_int.ofReal (charMulLp μG ξ₀⁻¹ u)‖ :=
        norm_convOp_char_mul μG ξ₀ hφ_int.ofReal u
    _ ≤ ‖convOp μG hφ_int.ofReal (modulusLp μG (charMulLp μG ξ₀⁻¹ u))‖ :=
        norm_convOp_le_norm_convOp_modulusLp μG (charMulLp μG ξ₀⁻¹ u) hφ_int hφ_nonneg
    _ = ‖convOp μG hφ_int.ofReal (modulusLp μG u)‖ := by rw [modulusLp_charMulLp]

end ModulusConvolutionDomination

end Papers.arxiv_2502_15004
