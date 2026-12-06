module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Güler, Magdalena Toda,
   "Henneberg-Type Minimal Immersions in $\mathbb{R}^4$", arXiv:2512.07852 (v2),
   https://arxiv.org/abs/2512.07852. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import PaperLib.Geometry.MinimalSurface.WeierstrassFourSpace

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Classical Henneberg Surface and Higher-Order Family $\mathcal{H}_{(m,n)}$ in $\mathbb{R}^4$

Formalization of Sections 2, 3.1, and 3.2 of
`Henneberg_arXiv_corrected.tex` (`arXiv:2512.07852v2`):

1. **Classical 3D Henneberg surface (`classicalHennebergForm`, `classicalHennebergCurve`,
   `classicalHennebergSurface`)**: Weierstrass--Enneper data `g(z) = z`, `ω = (1 - z⁻⁴) dz` on
   `ℂ \ {0}`, exact complex primitive, nullity, and minimality away from `z = 0` and `z⁴ = 1`.
2. **Higher-order Henneberg-type family $\mathcal{H}_{(m,n)}$ in $\mathbb{R}^4$
   (`hennebergGeneralData`, `hennebergGeneralCurve`, `hennebergGeneralSurface`)**:
   general Weierstrass data `f(ω) = 2 ω^(-m-n-2) (ω^(2m+2n) - 1)`, `g(ω) = ω^m`, `h(ω) = λ ω^n`
   for odd positive integers `m, n` and `λ ∈ ℂ`, parity nonvanishing of all denominators, complex
   antiderivative `(X₁, X₂, X₃, X₄) + (C₁, C₂, C₃, C₄)`, agreement with the expanded Laurent form
   `f(ω) = 2 (ω^(m+n-2) - ω^(-(m+n+2)))`, reduction to 3D generalized Henneberg data at
   `m = 1, λ = 0`, and conformal minimality `TauCeti.IsMinimalAt` away from the puncture `ω = 0`
   and branch locus `ω^(2m+2n) = 1`.
3. **Specialization `g(ω) = ω`, `h(ω) = λ ω` (`hennebergAddendumBCurve`,
   `hennebergAddendumBSurface`)**: integrated expressions `(k₁, k₂, k₃, k₄)` for
   `f(ω) = 2 (ω^(m+n-2) - ω^(-(m+n+2)))` with `g(ω) = ω`, `h(ω) = λ ω`, termwise
   differentiation, consistency with `(X₁, X₂, X₃, X₄)` at `m = n = 1`, and minimality.

## Main declarations

- `Papers.arxiv_2512_07852.kawakamiWatanabeForm_isNull`,
  `Papers.arxiv_2512_07852.kawakamiWatanabe_eq_weierstrassFour`,
  `Papers.arxiv_2512_07852.weierstrassFourForm_isNull`,
  `Papers.arxiv_2512_07852.regularity_factor_ne_zero_iff`,
  `Papers.arxiv_2512_07852.todaGulerWeierstrass_conformal_minimal`,
  `Papers.arxiv_2512_07852.todaGulerWeierstrass_branch_point`,
  `Papers.arxiv_2512_07852.exists_todaGulerWeierstrass_minimal`,
  `Papers.arxiv_2512_07852.exists_todaGulerWeierstrass_minimal_ball`.
- `Papers.arxiv_2512_07852.classicalHennebergForm`,
  `Papers.arxiv_2512_07852.classicalHennebergForm_def`,
  `Papers.arxiv_2512_07852.classicalHennebergForm_two_eq`,
  `Papers.arxiv_2512_07852.classicalHennebergCurve`,
  `Papers.arxiv_2512_07852.classicalHennebergSurface`,
  `Papers.arxiv_2512_07852.hasDerivAt_classicalHennebergCurve`,
  `Papers.arxiv_2512_07852.isMinimalAt_classicalHennebergSurface`.
- `Papers.arxiv_2512_07852.hennebergGeneralData`,
  `Papers.arxiv_2512_07852.hennebergAddendumAData`,
  `Papers.arxiv_2512_07852.hennebergAddendumAData_def`,
  `Papers.arxiv_2512_07852.hennebergGeneralData_eq_addendumA`,
  `Papers.arxiv_2512_07852.hennebergGeneralCurve`,
  `Papers.arxiv_2512_07852.hennebergGeneralSurface`,
  `Papers.arxiv_2512_07852.hennebergGeneralSurface_add_const`,
  `Papers.arxiv_2512_07852.hennebergGeneralSurface_one_odd_zero`,
  `Papers.arxiv_2512_07852.hasDerivAt_hennebergGeneralCurve`,
  `Papers.arxiv_2512_07852.isMinimalAt_hennebergGeneralSurface`,
  `Papers.arxiv_2512_07852.exists_regular_point_hennebergGeneral`.
- `Papers.arxiv_2512_07852.hennebergAddendumBCurve`,
  `Papers.arxiv_2512_07852.hennebergGeneralCurve_one_one_eq_addendumBCurve`,
  `Papers.arxiv_2512_07852.hennebergAddendumBSurface`,
  `Papers.arxiv_2512_07852.hennebergAddendumBSurface_def`,
  `Papers.arxiv_2512_07852.hasDerivAt_hennebergAddendumBCurve`,
  `Papers.arxiv_2512_07852.isMinimalAt_hennebergAddendumBSurface`.

## Source correspondence

- `Henneberg_arXiv_corrected.tex` (`arXiv:2512.07852v2`):
  - Section 2 (Eq. (2.1), Theorem 2.1): `kawakamiWatanabeForm_isNull`,
    `kawakamiWatanabe_eq_weierstrassFour`, `weierstrassFourForm_isNull`,
    `regularity_factor_ne_zero_iff`, `todaGulerWeierstrass_conformal_minimal`,
    `todaGulerWeierstrass_branch_point`, `exists_todaGulerWeierstrass_minimal`,
    `exists_todaGulerWeierstrass_minimal_ball`
    (bridged to `MinimalSurface.kawakamiWatanabeForm`, `MinimalSurface.weierstrassFourForm`, and
    `MinimalSurface.isMinimalAt_weierstrassFour`).
  - Section 3.1: `classicalHennebergForm`,
    `classicalHennebergForm_def`, `classicalHennebergForm_two_eq`, `classicalHennebergCurve`,
    `classicalHennebergSurface`, `hasDerivAt_classicalHennebergCurve`,
    `isMinimalAt_classicalHennebergSurface`.
  - Section 3.2 (Eq. (3.2) and specialization `g = ω, h = λ ω`,
    Remark 3.2): `hennebergGeneralData`, `hennebergAddendumAData`,
    `hennebergAddendumAData_def`, `hennebergGeneralData_eq_addendumA`, `hennebergGeneralCurve`,
    `hennebergGeneralSurface`, `hennebergGeneralSurface_add_const`,
    `hennebergGeneralSurface_one_odd_zero`, `hasDerivAt_hennebergGeneralCurve`,
    `isMinimalAt_hennebergGeneralSurface`, `exists_regular_point_hennebergGeneral`,
    `hennebergAddendumBCurve`, `hennebergGeneralCurve_one_one_eq_addendumBCurve`,
    `hennebergAddendumBSurface`, `hennebergAddendumBSurface_def`,
    `hasDerivAt_hennebergAddendumBCurve`, `isMinimalAt_hennebergAddendumBSurface`.
-/

public section

open MinimalSurface WithLp
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2512_07852

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

private lemma hasDerivAt_zpow_complex {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    HasDerivAt (fun w : ℂ ↦ w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
  hasDerivAt_zpow k z (Or.inl hz)

private lemma hasDerivAt_zpow_div {z : ℂ} (hz : z ≠ 0) {k : ℤ} (hk : (k : ℂ) ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ w ^ k / (k : ℂ)) (z ^ (k - 1)) z := by
  convert (hasDerivAt_zpow_complex hz k).div_const (k : ℂ) using 1
  field_simp [hk]

private lemma vec3_mk2 (a b c : ℂ) (h : 2 < 3) : (![a, b, c] : Fin 3 → ℂ) ⟨2, h⟩ = c := rfl
private lemma vec4_mk0 (a b c d : ℂ) (h : 0 < 4) : (![a, b, c, d] : Fin 4 → ℂ) ⟨0, h⟩ = a := rfl
private lemma vec4_mk1 (a b c d : ℂ) (h : 1 < 4) : (![a, b, c, d] : Fin 4 → ℂ) ⟨1, h⟩ = b := rfl
private lemma vec4_mk2 (a b c d : ℂ) (h : 2 < 4) : (![a, b, c, d] : Fin 4 → ℂ) ⟨2, h⟩ = c := rfl
private lemma vec4_mk3 (a b c d : ℂ) (h : 3 < 4) : (![a, b, c, d] : Fin 4 → ℂ) ⟨3, h⟩ = d := rfl
private lemma vec4_two (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 2 = c := rfl
private lemma vec4_three (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 3 = d := rfl
private lemma wf_mk0 (f g h : ℂ) (h0 : 0 < 4) :
    weierstrassFourForm f g h ⟨0, h0⟩ = 1 / 2 * f * (1 - g ^ 2 - h ^ 2) := rfl
private lemma wf_mk1 (f g h : ℂ) (h1 : 1 < 4) :
    weierstrassFourForm f g h ⟨1, h1⟩ = Complex.I / 2 * f * (1 + g ^ 2 + h ^ 2) := rfl
private lemma wf_mk2 (f g h : ℂ) (h2 : 2 < 4) : weierstrassFourForm f g h ⟨2, h2⟩ = f * g := rfl
private lemma wf_mk3 (f g h : ℂ) (h3 : 3 < 4) : weierstrassFourForm f g h ⟨3, h3⟩ = f * h := rfl
private lemma kw_mk0 (g₁ g₂ h : ℂ) (h0 : 0 < 4) :
    kawakamiWatanabeForm g₁ g₂ h ⟨0, h0⟩ = 1 / 2 * (1 + g₁ * g₂) * h := rfl
private lemma kw_mk1 (g₁ g₂ h : ℂ) (h1 : 1 < 4) :
    kawakamiWatanabeForm g₁ g₂ h ⟨1, h1⟩ = Complex.I / 2 * (1 - g₁ * g₂) * h := rfl
private lemma kw_mk2 (g₁ g₂ h : ℂ) (h2 : 2 < 4) :
    kawakamiWatanabeForm g₁ g₂ h ⟨2, h2⟩ = 1 / 2 * (g₁ - g₂) * h := rfl
private lemma kw_mk3 (g₁ g₂ h : ℂ) (h3 : 3 < 4) :
    kawakamiWatanabeForm g₁ g₂ h ⟨3, h3⟩ = -(Complex.I / 2) * (g₁ + g₂) * h := rfl

/-! ### Weierstrass--Enneper representation in $\mathbb{R}^4$ -/

section SectionTwoWeierstrass

/-- Built-in nullity `∑ k, φ_k² = 0` of the Kawakami--Watanabe holomorphic 1-form in `ℂ⁴`. -/
theorem kawakamiWatanabeForm_isNull (g₁ g₂ h : ℂ) :
    ∑ k : Fin 4, kawakamiWatanabeForm g₁ g₂ h k ^ 2 = 0 :=
  kawakamiWatanabeForm_null g₁ g₂ h

/-- Algebraic equivalence between the Kawakami--Watanabe 1-form with
`(g₁, g₂, h_KW) = (g + i h, i h - g, f)` and the Toda--Güler `(f, g, h)` 1-form in `ℂ⁴`. -/
theorem kawakamiWatanabe_eq_weierstrassFour (f g h : ℂ) :
    kawakamiWatanabeForm (g + Complex.I * h) (Complex.I * h - g) f =
      weierstrassFourForm f g h := by
  ext k
  fin_cases k
  · simp only [kw_mk0, wf_mk0]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 2 * f * h ^ 2) * hI
  · simp only [kw_mk1, wf_mk1]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(Complex.I / 2) * f * h ^ 2) * hI
  · simp only [kw_mk2, wf_mk2]
    ring
  · simp only [kw_mk3, wf_mk3]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-f * h) * hI

/-- Built-in nullity `∑ k, Φ_k² = 0` of the Toda--Güler `(f, g, h)` holomorphic 1-form in `ℂ⁴`. -/
theorem weierstrassFourForm_isNull (f g h : ℂ) :
    ∑ k : Fin 4, weierstrassFourForm f g h k ^ 2 = 0 :=
  weierstrassFourForm_null f g h

/-- Regularity factor condition (`Henneberg_arXiv_corrected.tex`, Section 2, line 153):
`|f| * (1 + |g|^2 + |h|^2) ≠ 0` if and only if `f ≠ 0`. -/
theorem regularity_factor_ne_zero_iff (f g h : ℂ) :
    ‖f‖ * (1 + ‖g‖ ^ 2 + ‖h‖ ^ 2) ≠ 0 ↔ f ≠ 0 := by
  have hpos : 0 < 1 + ‖g‖ ^ 2 + ‖h‖ ^ 2 := by
    linarith [sq_nonneg ‖g‖, sq_nonneg ‖h‖]
  rw [mul_ne_zero_iff, norm_ne_zero_iff, and_iff_left hpos.ne']

/-- Toda--Güler Weierstrass representation in `ℝ⁴`: the real part of a holomorphic primitive of
`weierstrassFourForm f g h` on an open domain `U ⊆ ℂ` is a conformal minimal immersion at every
point `p` with `f(u + i v) ≠ 0`. -/
theorem todaGulerWeierstrass_conformal_minimal {f g h : ℂ → ℂ} {𝒳 : ℂ → Fin 4 → ℂ}
    {U : Set ℂ} {p : ℝ²} (hU : IsOpen U) (hp : r2ToComplex p ∈ U)
    (h𝒳 : ∀ w ∈ U, ∀ k, HasDerivAt (fun z ↦ 𝒳 z k)
      (weierstrassFourForm (f w) (g w) (h w) k) w)
    (hf : f (r2ToComplex p) ≠ 0) :
    IsConformalAt2D (complexCurveRealPart 𝒳) p ∧
      TauCeti.IsMinimalAt (complexCurveRealPart 𝒳) p :=
  ⟨(isConformalAt2D_complexCurveRealPart_of_null (h𝒳 (r2ToComplex p) hp)
      (weierstrassFourForm_null _ _ _)).1,
    isMinimalAt_weierstrassFour hU hp h𝒳 hf⟩

/-- Branch-point behavior in Theorem 2.1 (`Henneberg_arXiv_corrected.tex`, lines 135–136):
if `f (u + i v) = 0`, then the Weierstrass differential vanishes at `u + i v`, and
`complexCurveRealPart 𝒳` is `C²`, conformal, and harmonic there but not a regular immersion. -/
theorem todaGulerWeierstrass_branch_point {f g h : ℂ → ℂ} {𝒳 : ℂ → Fin 4 → ℂ}
    {U : Set ℂ} {p : ℝ²} (hU : IsOpen U) (hp : r2ToComplex p ∈ U)
    (h𝒳 : ∀ w ∈ U, ∀ k, HasDerivAt (fun z ↦ 𝒳 z k)
      (weierstrassFourForm (f w) (g w) (h w) k) w)
    (hf : f (r2ToComplex p) = 0) :
    weierstrassFourForm (f (r2ToComplex p)) (g (r2ToComplex p)) (h (r2ToComplex p)) = 0 ∧
      ContDiffAt ℝ 2 (complexCurveRealPart 𝒳) p ∧
      IsConformalAt2D (complexCurveRealPart 𝒳) p ∧
      IsHarmonicAt2D (complexCurveRealPart 𝒳) p ∧
      ¬ Function.Injective (fderiv ℝ (complexCurveRealPart 𝒳) p) := by
  have hdiff0 : weierstrassFourForm (f (r2ToComplex p)) (g (r2ToComplex p))
      (h (r2ToComplex p)) = 0 := (weierstrassFourForm_eq_zero_iff _ _ _).mpr hf
  obtain ⟨hcont, hharm⟩ := contDiffAt_and_isHarmonicAt2D_complexCurveRealPart hU hp h𝒳
  obtain ⟨hconf, _⟩ := isConformalAt2D_complexCurveRealPart_of_null (h𝒳 (r2ToComplex p) hp)
    (weierstrassFourForm_null _ _ _)
  refine ⟨hdiff0, hcont, hconf, hharm, ?_⟩
  intro hinj
  have htan0 : paramTangent2D (complexCurveRealPart 𝒳) p 0 = 0 := by
    rw [(paramTangent2D_complexCurveRealPart (h𝒳 (r2ToComplex p) hp)).1, hdiff0]
    ext k
    simp
  have hsingle : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := by
    apply hinj
    change paramTangent2D (complexCurveRealPart 𝒳) p 0 =
      fderiv ℝ (complexCurveRealPart 𝒳) p 0
    rw [htan0, map_zero]
  have h10 : (1 : ℝ) = 0 := by
    have h0 := congrArg (fun v : ℝ² ↦ v 0) hsingle
    simp at h0
  exact one_ne_zero h10

private structure PrimitiveEtale (D : Set ℂ) (E : Type*) where
  base : D
  val : E

private structure DiscreteFiber (E : Type*) where
  val : E

private lemma isExactOn_of_isSimplyConnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ → E} {D : Set ℂ}
    (hDo : IsOpen D) (hDc : IsSimplyConnected D) (hF : DifferentiableOn ℂ F D) :
    Complex.IsExactOn F D := by
  classical
  let _topFiber : TopologicalSpace (DiscreteFiber E) := ⊥
  have _discFiber : DiscreteTopology (DiscreteFiber E) := ⟨rfl⟩
  let _neFiber : Nonempty (DiscreteFiber E) := ⟨⟨0⟩⟩
  let _topEtale : TopologicalSpace (PrimitiveEtale D E) :=
    { IsOpen := fun T ↦ ∀ (z₀ : D) (v₀ : E), ⟨z₀, v₀⟩ ∈ T →
        ∃ (r : ℝ) (_ : 0 < r) (_ : Metric.ball (z₀ : ℂ) r ⊆ D) (P : ℂ → E),
          (∀ w ∈ Metric.ball (z₀ : ℂ) r, HasDerivAt P (F w) w) ∧
          ∀ z : D, (z : ℂ) ∈ Metric.ball (z₀ : ℂ) r → ⟨z, v₀ + (P z - P z₀)⟩ ∈ T
      isOpen_univ := by
        intro z₀ v₀ _
        obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hDo z₀ z₀.2
        obtain ⟨P, hP⟩ := (hF.mono hrD).isExactOn_ball
        exact ⟨r, hr, hrD, P, hP, fun _ _ ↦ trivial⟩
      isOpen_sUnion := by
        intro 𝒮 h𝒮 z₀ v₀ ⟨T, hT, hzT⟩
        obtain ⟨r, hr, hrD, P, hP, hsub⟩ := h𝒮 T hT z₀ v₀ hzT
        exact ⟨r, hr, hrD, P, hP, fun z hz ↦ Set.mem_sUnion_of_mem (hsub z hz) hT⟩
      isOpen_inter := by
        intro T₁ T₂ h₁ h₂ z₀ v₀ ⟨hz₁, hz₂⟩
        obtain ⟨r₁, hr₁, hr₁D, P₁, hP₁, hsub₁⟩ := h₁ z₀ v₀ hz₁
        obtain ⟨r₂, hr₂, hr₂D, P₂, hP₂, hsub₂⟩ := h₂ z₀ v₀ hz₂
        refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_, P₁, ?_, fun z hz ↦ ⟨?_, ?_⟩⟩
        · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁D
        · exact fun w hw ↦ hP₁ w ((Metric.ball_subset_ball (min_le_left _ _)) hw)
        · exact hsub₁ z ((Metric.ball_subset_ball (min_le_left _ _)) hz)
        · have hball₁ : Metric.ball (z₀ : ℂ) (min r₁ r₂) ⊆ Metric.ball (z₀ : ℂ) r₁ :=
            Metric.ball_subset_ball (min_le_left _ _)
          have hball₂ : Metric.ball (z₀ : ℂ) (min r₁ r₂) ⊆ Metric.ball (z₀ : ℂ) r₂ :=
            Metric.ball_subset_ball (min_le_right _ _)
          have hdiff : DifferentiableOn ℂ (fun w ↦ P₁ w - P₂ w)
              (Metric.ball (z₀ : ℂ) (min r₁ r₂)) := fun w hw ↦
            ((hP₁ w (hball₁ hw)).sub (hP₂ w (hball₂ hw))).differentiableAt.differentiableWithinAt
          have hderiv : (Metric.ball (z₀ : ℂ) (min r₁ r₂)).EqOn
              (deriv (fun w ↦ P₁ w - P₂ w)) 0 := fun w hw ↦ by
            have hsub := (hP₁ w (hball₁ hw)).sub (hP₂ w (hball₂ hw))
            change HasDerivAt (fun w ↦ P₁ w - P₂ w) (F w - F w) w at hsub
            rw [sub_self] at hsub
            exact hsub.deriv
          have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
            (convex_ball (z₀ : ℂ) (min r₁ r₂)).isPreconnected hdiff hderiv
            hz (Metric.mem_ball_self (lt_min hr₁ hr₂))
          have h12 : P₁ z - P₁ z₀ = P₂ z - P₂ z₀ := sub_eq_sub_iff_sub_eq_sub.mpr hconst
          rw [h12]
          exact hsub₂ z (hball₂ hz) }
  have hopen_iff : ∀ {x₀ : D} {r : ℝ}, 0 < r → Metric.ball (x₀ : ℂ) r ⊆ D →
      ∀ {P₀ : ℂ → E}, (∀ w ∈ Metric.ball (x₀ : ℂ) r, HasDerivAt P₀ (F w) w) →
      ∀ c : DiscreteFiber E, ∀ {W : Set D},
        W ⊆ Subtype.val ⁻¹' Metric.ball (x₀ : ℂ) r →
        (IsOpen W ↔ IsOpen (PrimitiveEtale.base ⁻¹' W ∩
          {p : PrimitiveEtale D E |
            p.base ∈ Subtype.val ⁻¹' Metric.ball (x₀ : ℂ) r ∧ p.val = P₀ p.base + c.val})) := by
    intro x₀ r hr hrD P₀ hP₀ c W hWV
    constructor
    · intro hW z₀ v₀ ⟨hz₀W, hz₀V, hv₀⟩
      obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
      obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp
        (hW'.inter Metric.isOpen_ball) (z₀ : ℂ) ⟨hz₀W, hz₀V⟩
      refine ⟨δ, hδ, (hδsub.trans Set.inter_subset_right).trans hrD, P₀, ?_, ?_⟩
      · exact fun w hw ↦ hP₀ w (hδsub hw).2
      · intro z hz
        have hzsub := hδsub hz
        refine ⟨hzsub.1, hzsub.2, ?_⟩
        change v₀ + (P₀ z - P₀ z₀) = P₀ z + c.val
        change v₀ = P₀ z₀ + c.val at hv₀
        rw [hv₀]
        abel
    · intro hT
      rw [isOpen_iff_forall_mem_open]
      intro z₀ hz₀
      have hz₀V : z₀ ∈ Subtype.val ⁻¹' Metric.ball (x₀ : ℂ) r := hWV hz₀
      obtain ⟨δ, hδ, _, _, _, hsub⟩ := hT z₀ (P₀ z₀ + c.val) ⟨hz₀, hz₀V, rfl⟩
      refine ⟨Subtype.val ⁻¹' Metric.ball (z₀ : ℂ) δ, ?_,
        Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hδ⟩
      intro z hz
      exact (hsub z hz).1
  let htriv_aux : ∀ {x₀ : D} {r : ℝ}, 0 < r → Metric.ball (x₀ : ℂ) r ⊆ D →
      ∀ {P₀ : ℂ → E}, (∀ w ∈ Metric.ball (x₀ : ℂ) r, HasDerivAt P₀ (F w) w) →
      Bundle.Trivialization (DiscreteFiber E) (PrimitiveEtale.base : PrimitiveEtale D E → D) := by
    intro x₀ r hr hrD P₀ hP₀
    let V : Set D := Subtype.val ⁻¹' Metric.ball (x₀ : ℂ) r
    let U : DiscreteFiber E → Set (PrimitiveEtale D E) :=
      fun c ↦ {p | p.base ∈ V ∧ p.val = P₀ p.base + c.val}
    have hopen_V : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
    have hinj : ∀ c : DiscreteFiber E, (U c).InjOn PrimitiveEtale.base := by
      intro c p hp q hq hpq
      cases p; cases q
      dsimp only at hpq
      subst hpq
      simp only [U, Set.mem_ofPred_eq] at hp hq
      rw [hp.2, hq.2]
    have hsurj : ∀ c : DiscreteFiber E, (U c).SurjOn PrimitiveEtale.base V := by
      intro c z hz
      exact ⟨⟨z, P₀ z + c.val⟩, ⟨hz, rfl⟩, rfl⟩
    have hdisj : Pairwise (Function.onFun Disjoint U) := by
      intro c₁ c₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro p hp₁ hp₂
      apply hne
      cases c₁; cases c₂
      simp only [U, Set.mem_ofPred_eq] at hp₁ hp₂
      congr 1
      exact add_left_cancel (hp₁.2.symm.trans hp₂.2)
    have hexh : PrimitiveEtale.base ⁻¹' V ⊆ ⋃ c, U c := by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨⟨p.val - P₀ p.base⟩, hp, (add_sub_cancel (P₀ p.base) p.val).symm⟩
    let _neMap : Nonempty (D → PrimitiveEtale D E) := ⟨fun z ↦ ⟨z, 0⟩⟩
    exact IsOpen.trivializationDiscrete U V hopen_V
      (fun c {_W} hWV ↦ hopen_iff hr hrD hP₀ c hWV) hinj hsurj hdisj hexh
  have hcov : IsCoveringMap (PrimitiveEtale.base : PrimitiveEtale D E → D) := by
    refine IsFiberBundle.isCoveringMap (F := DiscreteFiber E) fun x₀ ↦ ?_
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hDo x₀ x₀.2
    obtain ⟨P₀, hP₀⟩ := (hF.mono hrD).isExactOn_ball
    exact ⟨htriv_aux hr hrD hP₀, Metric.mem_ball_self hr⟩
  have _scD : SimplyConnectedSpace D := hDc.simplyConnectedSpace
  have _lpcD : LocallyPathConnectedSpace D := hDo.locallyPathConnectedSpace
  obtain ⟨x₀, hx₀⟩ := hDc.nonempty
  obtain ⟨s, ⟨-, hs⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id D) ⟨x₀, hx₀⟩ ⟨⟨x₀, hx₀⟩, 0⟩ rfl
  refine ⟨fun w ↦ if hw : w ∈ D then (s ⟨w, hw⟩).val else 0, fun z₀ hz₀ ↦ ?_⟩
  let z₀' : D := ⟨z₀, hz₀⟩
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hDo z₀ hz₀
  obtain ⟨P₀, hP₀⟩ := (hF.mono hrD).isExactOn_ball
  let V : Set D := Subtype.val ⁻¹' Metric.ball z₀ r
  let c₀ : DiscreteFiber E := ⟨(s z₀').val - P₀ z₀⟩
  let U₀ : Set (PrimitiveEtale D E) := {p | p.base ∈ V ∧ p.val = P₀ p.base + c₀.val}
  have hU₀_open : IsOpen U₀ := by
    have hpre : PrimitiveEtale.base ⁻¹' V ∩ U₀ = U₀ :=
      Set.inter_eq_right.mpr fun p hp ↦ hp.1
    rw [← hpre]
    exact (hopen_iff (x₀ := z₀') hr hrD hP₀ c₀ Set.Subset.rfl).mp
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hs_base : ∀ z : D, (s z).base = z := fun z ↦ congrFun hs z
  have hz₀_mem : z₀' ∈ s ⁻¹' U₀ := by
    refine ⟨?_, ?_⟩
    · simp only [V, Set.mem_preimage, hs_base, z₀', Metric.mem_ball_self hr]
    · simp only [hs_base, z₀', c₀]
      abel
  obtain ⟨W', hW', hW'_eq⟩ := isOpen_induced_iff.mp (hU₀_open.preimage s.continuous)
  have hz₀W' : z₀ ∈ W' := by
    change z₀' ∈ Subtype.val ⁻¹' W'
    rw [hW'_eq]
    exact hz₀_mem
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (hW'.inter Metric.isOpen_ball) z₀
    ⟨hz₀W', Metric.mem_ball_self hr⟩
  have hev : (fun w ↦ if hw : w ∈ D then (s ⟨w, hw⟩).val else 0) =ᶠ[𝓝 z₀]
      fun w ↦ P₀ w + c₀.val := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with w hw
    have hwsub := hδsub hw
    have hwD : w ∈ D := hrD hwsub.2
    have hmem : (⟨w, hwD⟩ : D) ∈ s ⁻¹' U₀ := by
      rw [← hW'_eq]
      exact hwsub.1
    simp only [hwD, ↓reduceDIte]
    have hval := hmem.2
    rw [hs_base] at hval
    exact hval
  exact ((hP₀ z₀ (Metric.mem_ball_self hr)).add_const c₀.val).congr_of_eventuallyEq hev

/-- **Theorem 2.1 (Toda--Güler Weierstrass--Enneper representation in `ℝ⁴`,
`Henneberg_arXiv_corrected.tex`, lines 125–137).**
For any simply connected open domain `D ⊆ ℂ` and holomorphic functions `f, g, h` on `D`,
there exists a holomorphic primitive `𝒳` of `weierstrassFourForm (f w) (g w) (h w)` on `D`
whose real part `X = complexCurveRealPart 𝒳` is a conformal minimal immersion wherever `f ≠ 0`,
and a branched conformal minimal surface (with vanishing differential and non-injective
differential) wherever `f = 0`. -/
theorem exists_todaGulerWeierstrass_minimal {f g h : ℂ → ℂ} {D : Set ℂ}
    (hDo : IsOpen D) (hDc : IsSimplyConnected D)
    (hf : DifferentiableOn ℂ f D)
    (hg : DifferentiableOn ℂ g D)
    (hh : DifferentiableOn ℂ h D) :
    ∃ 𝒳 : ℂ → Fin 4 → ℂ,
      (∀ w ∈ D, ∀ k : Fin 4,
        HasDerivAt (fun z ↦ 𝒳 z k) (weierstrassFourForm (f w) (g w) (h w) k) w) ∧
      ∀ p : ℝ², r2ToComplex p ∈ D →
        (f (r2ToComplex p) ≠ 0 →
          IsConformalAt2D (complexCurveRealPart 𝒳) p ∧
            TauCeti.IsMinimalAt (complexCurveRealPart 𝒳) p) ∧
        (f (r2ToComplex p) = 0 →
          weierstrassFourForm (f (r2ToComplex p)) (g (r2ToComplex p))
            (h (r2ToComplex p)) = 0 ∧
          ContDiffAt ℝ 2 (complexCurveRealPart 𝒳) p ∧
          IsConformalAt2D (complexCurveRealPart 𝒳) p ∧
          IsHarmonicAt2D (complexCurveRealPart 𝒳) p ∧
          ¬ Function.Injective (fderiv ℝ (complexCurveRealPart 𝒳) p)) := by
  have hPhi : DifferentiableOn ℂ (fun w ↦ weierstrassFourForm (f w) (g w) (h w)) D := by
    rw [differentiableOn_pi]
    intro k
    fin_cases k
    · simp only [wf_mk0]
      exact (((differentiableOn_const (1 / 2 : ℂ)).mul hf).mul
        (((differentiableOn_const (1 : ℂ)).sub (hg.pow 2)).sub (hh.pow 2)))
    · simp only [wf_mk1]
      exact (((differentiableOn_const (Complex.I / 2 : ℂ)).mul hf).mul
        (((differentiableOn_const (1 : ℂ)).add (hg.pow 2)).add (hh.pow 2)))
    · simp only [wf_mk2]
      exact hf.mul hg
    · simp only [wf_mk3]
      exact hf.mul hh
  obtain ⟨𝒳, h𝒳⟩ := isExactOn_of_isSimplyConnected hDo hDc hPhi
  have h𝒳k : ∀ w ∈ D, ∀ k : Fin 4,
      HasDerivAt (fun z ↦ 𝒳 z k) (weierstrassFourForm (f w) (g w) (h w) k) w :=
    fun w hw k ↦ hasDerivAt_pi.mp (h𝒳 w hw) k
  refine ⟨𝒳, h𝒳k, fun p hp ↦ ⟨fun hfp ↦ ?_, fun hfp ↦ ?_⟩⟩
  · exact todaGulerWeierstrass_conformal_minimal hDo hp h𝒳k hfp
  · exact todaGulerWeierstrass_branch_point hDo hp h𝒳k hfp

/-- Local existence of the Toda--Güler Weierstrass conformal minimal immersion on any open disk
`Metric.ball c r ⊆ ℂ` for holomorphic data `(f, g, h)`. -/
theorem exists_todaGulerWeierstrass_minimal_ball {f g h : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r))
    (hg : DifferentiableOn ℂ g (Metric.ball c r))
    (hh : DifferentiableOn ℂ h (Metric.ball c r)) :
    ∃ 𝒳 : ℂ → Fin 4 → ℂ,
      (∀ w ∈ Metric.ball c r, ∀ k : Fin 4,
        HasDerivAt (fun z ↦ 𝒳 z k) (weierstrassFourForm (f w) (g w) (h w) k) w) ∧
      ∀ p : ℝ², r2ToComplex p ∈ Metric.ball c r → f (r2ToComplex p) ≠ 0 →
        IsConformalAt2D (complexCurveRealPart 𝒳) p ∧
          TauCeti.IsMinimalAt (complexCurveRealPart 𝒳) p := by
  obtain ⟨𝒳, h𝒳⟩ := exists_weierstrassFourPrimitive_ball hf hg hh
  exact ⟨𝒳, h𝒳, fun p hp hfp ↦
    todaGulerWeierstrass_conformal_minimal Metric.isOpen_ball hp h𝒳 hfp⟩

end SectionTwoWeierstrass

/-! ### Classical 3D Henneberg surface -/

section Classical3D

/-- Classical Weierstrass--Enneper 1-form coefficients in `ℂ³` for the Henneberg surface
`g(z) = z`, `w = (1 - z⁻⁴) dz` (`z ≠ 0`). -/
@[expose, nolint defsWithUnderscore] def classicalHennebergForm (z : ℂ) : Fin 3 → ℂ :=
  ![1 / 2 * (1 - z ^ 2) * (1 - z ^ (-4 : ℤ)),
    Complex.I / 2 * (1 + z ^ 2) * (1 - z ^ (-4 : ℤ)),
    z * (1 - z ^ (-4 : ℤ))]

/-- Unfolding identity for `classicalHennebergForm`. -/
theorem classicalHennebergForm_def (z : ℂ) :
    classicalHennebergForm z =
      ![1 / 2 * (1 - z ^ 2) * (1 - z ^ (-4 : ℤ)),
        Complex.I / 2 * (1 + z ^ 2) * (1 - z ^ (-4 : ℤ)),
        z * (1 - z ^ (-4 : ℤ))] := rfl

/-- Built-in nullity `∑ k, φ_k² = 0` of the classical 3D Henneberg 1-form. -/
theorem classicalHennebergForm_null (z : ℂ) :
    ∑ k : Fin 3, classicalHennebergForm z k ^ 2 = 0 := by
  rw [Fin.sum_univ_three]
  simp only [classicalHennebergForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    (1 / 2 * (1 - z ^ 2) * (1 - z ^ (-4 : ℤ))) ^ 2 +
        (Complex.I / 2 * (1 + z ^ 2) * (1 - z ^ (-4 : ℤ))) ^ 2 +
        (z * (1 - z ^ (-4 : ℤ))) ^ 2
      = (1 - z ^ (-4 : ℤ)) ^ 2 *
          ((1 / 4) * ((1 - z ^ 2) ^ 2 + Complex.I ^ 2 * (1 + z ^ 2) ^ 2) + z ^ 2) := by ring
    _ = 0 := by rw [Complex.I_sq]; ring

/-- In the `(g, dh)` convention for the classical Henneberg surface, the third 1-form component
satisfies `dh = g ω = z (1 - z⁻⁴) dz = (z - z⁻³) dz` on `ℂ \ {0}`. -/
theorem classicalHennebergForm_two_eq {z : ℂ} (hz : z ≠ 0) :
    classicalHennebergForm z 2 = z - z ^ (-3 : ℤ) := by
  change z * (1 - z ^ (-4 : ℤ)) = z - z ^ (-3 : ℤ)
  have hz1 : z = z ^ (1 : ℤ) := (zpow_one z).symm
  have hexp : z * (1 - z ^ (-4 : ℤ)) = z - z ^ (1 : ℤ) * z ^ (-4 : ℤ) := by
    rw [← hz1]; ring
  rw [hexp, ← zpow_add₀ hz, show (1 : ℤ) + -4 = -3 by norm_num]

/-- Complex antiderivative curve in `ℂ³` of the classical Henneberg 1-form on `ℂ \ {0}`. -/
@[expose, nolint defsWithUnderscore] def classicalHennebergCurve (z : ℂ) : Fin 3 → ℂ :=
  ![1 / 2 * (z - z ^ 3 / 3 + z ^ (-3 : ℤ) / 3 - z ^ (-1 : ℤ)),
    Complex.I / 2 * (z + z ^ 3 / 3 + z ^ (-3 : ℤ) / 3 + z ^ (-1 : ℤ)),
    1 / 2 * (z ^ 2 + z ^ (-2 : ℤ))]

/-- Unfolding identity for `classicalHennebergCurve`. -/
theorem classicalHennebergCurve_def (z : ℂ) :
    classicalHennebergCurve z =
      ![1 / 2 * (z - z ^ 3 / 3 + z ^ (-3 : ℤ) / 3 - z ^ (-1 : ℤ)),
        Complex.I / 2 * (z + z ^ 3 / 3 + z ^ (-3 : ℤ) / 3 + z ^ (-1 : ℤ)),
        1 / 2 * (z ^ 2 + z ^ (-2 : ℤ))] := rfl

/-- Differentiating `classicalHennebergCurve` on `ℂ \ {0}` recovers `classicalHennebergForm`. -/
theorem hasDerivAt_classicalHennebergCurve {z : ℂ} (hz : z ≠ 0) (k : Fin 3) :
    HasDerivAt (fun w ↦ classicalHennebergCurve w k) (classicalHennebergForm z k) z := by
  have hid : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h3 : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
  have hm1 : HasDerivAt (fun w : ℂ ↦ w ^ (-1 : ℤ)) ((-1 : ℂ) * z ^ (-2 : ℤ)) z := by
    simpa using hasDerivAt_zpow_complex hz (-1)
  have hm2 : HasDerivAt (fun w : ℂ ↦ w ^ (-2 : ℤ)) ((-2 : ℂ) * z ^ (-3 : ℤ)) z := by
    simpa using hasDerivAt_zpow_complex hz (-2)
  have hm3 : HasDerivAt (fun w : ℂ ↦ w ^ (-3 : ℤ)) ((-3 : ℂ) * z ^ (-4 : ℤ)) z := by
    simpa using hasDerivAt_zpow_complex hz (-3)
  have hz2 : z ^ 2 = z ^ (2 : ℤ) := (zpow_natCast z 2).symm
  have hz1 : z = z ^ (1 : ℤ) := (zpow_one z).symm
  fin_cases k
  · simp only [classicalHennebergCurve, classicalHennebergForm, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    convert (((hid.sub (h3.div_const 3)).add (hm3.div_const 3)).sub hm1).const_mul (1 / 2 : ℂ)
      using 1
    have hexp : 1 / 2 * (1 - z ^ 2) * (1 - z ^ (-4 : ℤ)) =
        1 / 2 - 1 / 2 * z ^ 2 - 1 / 2 * z ^ (-4 : ℤ) + 1 / 2 * (z ^ (2 : ℤ) * z ^ (-4 : ℤ)) := by
      rw [← hz2]; ring
    rw [hexp, ← zpow_add₀ hz, show (2 : ℤ) + -4 = -2 by norm_num]
    ring
  · simp only [classicalHennebergCurve, classicalHennebergForm, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val]
    convert (((hid.add (h3.div_const 3)).add (hm3.div_const 3)).add hm1).const_mul
      (Complex.I / 2) using 1
    have hexp : Complex.I / 2 * (1 + z ^ 2) * (1 - z ^ (-4 : ℤ)) =
        Complex.I / 2 * (1 + z ^ 2 - z ^ (-4 : ℤ) - z ^ (2 : ℤ) * z ^ (-4 : ℤ)) := by
      rw [← hz2]; ring
    rw [hexp, ← zpow_add₀ hz, show (2 : ℤ) + -4 = -2 by norm_num]
    ring
  · simp only [classicalHennebergCurve, classicalHennebergForm, vec3_mk2]
    convert (h2.add hm2).const_mul (1 / 2 : ℂ) using 1
    have hexp : z * (1 - z ^ (-4 : ℤ)) = z - z ^ (1 : ℤ) * z ^ (-4 : ℤ) := by
      rw [← hz1]; ring
    rw [hexp, ← zpow_add₀ hz, show (1 : ℤ) + -4 = -3 by norm_num]
    ring

/-- The **classical Henneberg minimal surface** in `ℝ³`, defined on `ℝ² \ {0}` as
`Re(classicalHennebergCurve (u + i v))`. -/
@[expose, nolint defsWithUnderscore] def classicalHennebergSurface (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 fun k ↦ (classicalHennebergCurve (r2ToComplex p) k).re

/-- Unfolding identity for `classicalHennebergSurface`. -/
theorem classicalHennebergSurface_def (p : ℝ²) :
    classicalHennebergSurface p =
      WithLp.toLp 2 fun k ↦ (classicalHennebergCurve (r2ToComplex p) k).re := rfl

private noncomputable def proj4To3CLM : ℝ⁴ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, x 2]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_four]
      exact le_add_of_nonneg_right (sq_nonneg (x 3)))

/-- The classical Henneberg surface in `ℝ³` is conformal and minimal (`TauCeti.IsMinimalAt`) at
every point `p` with `w = u + i v ≠ 0` and `w⁴ ≠ 1`. -/
theorem isMinimalAt_classicalHennebergSurface {p : ℝ²}
    (hp0 : r2ToComplex p ≠ 0) (hp4 : r2ToComplex p ^ 4 ≠ 1) :
    TauCeti.IsMinimalAt classicalHennebergSurface p := by
  let 𝒳 : ℂ → Fin 4 → ℂ := fun w ↦
    ![classicalHennebergCurve w 0, classicalHennebergCurve w 1, classicalHennebergCurve w 2, 0]
  have h𝒳 : ∀ w ∈ ({0}ᶜ : Set ℂ), ∀ k : Fin 4,
      HasDerivAt (fun z ↦ 𝒳 z k)
        (weierstrassFourForm (1 - w ^ (-4 : ℤ)) w 0 k) w := by
    intro w hω k
    have hω0 : w ≠ 0 := hω
    fin_cases k
    · convert hasDerivAt_classicalHennebergCurve hω0 0 using 1
      · simp only [𝒳, vec4_mk0]
      · simp only [classicalHennebergForm, wf_mk0, Matrix.cons_val_zero]
        ring
    · convert hasDerivAt_classicalHennebergCurve hω0 1 using 1
      · simp only [𝒳, vec4_mk1]
      · simp only [classicalHennebergForm, wf_mk1, Matrix.cons_val_one, Matrix.cons_val]
        ring
    · convert hasDerivAt_classicalHennebergCurve hω0 2 using 1
      · simp only [𝒳, vec4_mk2]
      · simp only [classicalHennebergForm, wf_mk2, Matrix.cons_val]
        ring
    · convert hasDerivAt_const w (0 : ℂ) using 1
      · simp only [𝒳, vec4_mk3]
      · simp only [wf_mk3, mul_zero]
  have hf : 1 - r2ToComplex p ^ (-4 : ℤ) ≠ 0 := by
    intro h0
    have h1 : r2ToComplex p ^ (-4 : ℤ) = 1 := (sub_eq_zero.mp h0).symm
    have hpow4 : r2ToComplex p ^ 4 = 1 := by
      have hmul : r2ToComplex p ^ (4 : ℤ) * r2ToComplex p ^ (-4 : ℤ) = r2ToComplex p ^ (4 : ℤ) := by
        rw [h1, mul_one]
      rw [← zpow_add₀ hp0, show (4 : ℤ) + -4 = 0 by norm_num, zpow_zero] at hmul
      exact (zpow_natCast (r2ToComplex p) 4).trans hmul.symm
    exact hp4 hpow4
  have hsurf : classicalHennebergSurface = proj4To3CLM ∘ complexCurveRealPart 𝒳 := by
    funext q; ext k; fin_cases k <;> rfl
  obtain ⟨hcont4, hharm4⟩ := contDiffAt_and_isHarmonicAt2D_complexCurveRealPart
    isOpen_compl_singleton hp0 h𝒳
  obtain ⟨hconf4, hnorm4⟩ := isConformalAt2D_complexCurveRealPart_of_null (h𝒳 (r2ToComplex p) hp0)
    (weierstrassFourForm_null _ _ _)
  have hcont3 : ContDiffAt ℝ 2 classicalHennebergSurface p := by
    rw [hsurf]; exact proj4To3CLM.contDiff.contDiffAt.comp p hcont4
  have hdiff4 : ∀ q, r2ToComplex q ≠ 0 → DifferentiableAt ℝ (complexCurveRealPart 𝒳) q := by
    intro q hq
    obtain ⟨hcq, _⟩ := contDiffAt_and_isHarmonicAt2D_complexCurveRealPart
      isOpen_compl_singleton hq h𝒳
    exact hcq.differentiableAt (by simp)
  have htan_eq : ∀ q, r2ToComplex q ≠ 0 → ∀ i : Fin 2,
      paramTangent2D classicalHennebergSurface q i =
        proj4To3CLM (paramTangent2D (complexCurveRealPart 𝒳) q i) := by
    intro q hq i
    rw [hsurf, paramTangent2D_def, paramTangent2D_def,
      (proj4To3CLM.hasFDerivAt.comp q (hdiff4 q hq).hasFDerivAt).fderiv]
    rfl
  have htan3_0 : (paramTangent2D (complexCurveRealPart 𝒳) p 0) 3 = 0 := by
    rw [(paramTangent2D_complexCurveRealPart (h𝒳 (r2ToComplex p) hp0)).1]
    rw [weierstrassFourForm_def]
    simp
  have htan3_1 : (paramTangent2D (complexCurveRealPart 𝒳) p 1) 3 = 0 := by
    rw [(paramTangent2D_complexCurveRealPart (h𝒳 (r2ToComplex p) hp0)).2]
    rw [weierstrassFourForm_def]
    simp
  have hinner_eq : ∀ i j : Fin 2,
      ⟪paramTangent2D classicalHennebergSurface p i,
        paramTangent2D classicalHennebergSurface p j⟫ =
      ⟪paramTangent2D (complexCurveRealPart 𝒳) p i,
        paramTangent2D (complexCurveRealPart 𝒳) p j⟫ := by
    intro i j
    rw [htan_eq p hp0 i, htan_eq p hp0 j, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_three, Fin.sum_univ_four]
    have hi3 : (paramTangent2D (complexCurveRealPart 𝒳) p i) 3 = 0 := by
      fin_cases i <;> assumption
    simp [proj4To3CLM, RCLike.inner_apply, hi3]
  have hconf3 : IsConformalAt2D classicalHennebergSurface p := by
    rw [isConformalAt2D_iff, hinner_eq 0 0, hinner_eq 1 1, hinner_eq 0 1]
    exact hconf4
  have htan0_3 : paramTangent2D classicalHennebergSurface p 0 ≠ 0 := by
    intro h0
    have hinner0 : ⟪paramTangent2D (complexCurveRealPart 𝒳) p 0,
        paramTangent2D (complexCurveRealPart 𝒳) p 0⟫ = 0 := by
      rw [← hinner_eq 0 0, h0, inner_zero_left]
    rw [hinner0, weierstrassFourForm_norm_sq] at hnorm4
    have hpos : 0 < 1 + 2 * ‖r2ToComplex p‖ ^ 2 + 2 * ‖(0 : ℂ)‖ ^ 2 +
        ‖r2ToComplex p ^ 2 + (0 : ℂ) ^ 2‖ ^ 2 := by
      nlinarith [sq_nonneg ‖r2ToComplex p‖, sq_nonneg ‖r2ToComplex p ^ 2 + (0 : ℂ) ^ 2‖]
    have hf2 : ‖1 - r2ToComplex p ^ (-4 : ℤ)‖ ^ 2 = 0 := by nlinarith
    exact hf (norm_eq_zero.mp (sq_eq_zero_iff.mp hf2))
  have hcont_r2 : Continuous r2ToComplex :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := r2ToComplex
         map_add' := fun p q ↦ by apply Complex.ext <;> simp [r2ToComplex_def]
         map_smul' := fun c p ↦ by apply Complex.ext <;> simp [r2ToComplex_def] } : ℝ² →ₗ[ℝ] ℂ)
  have hharm3 : IsHarmonicAt2D classicalHennebergSurface p := by
    have hev : ∀ j : Fin 2, (fun q ↦ paramTangent2D classicalHennebergSurface q j) =ᶠ[𝓝 p]
        fun q ↦ proj4To3CLM (paramTangent2D (complexCurveRealPart 𝒳) q j) := by
      intro j
      filter_upwards [(isOpen_ne_fun hcont_r2 continuous_const).mem_nhds hp0] with q hq
      exact htan_eq q hq j
    have hd4 : ∀ j : Fin 2,
        DifferentiableAt ℝ (fun q ↦ paramTangent2D (complexCurveRealPart 𝒳) q j) p :=
      fun j ↦ (hcont4.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.clm_apply
        (differentiableAt_const _)
    have hd2 : ∀ i j : Fin 2, paramSecondDeriv2D classicalHennebergSurface p i j =
        proj4To3CLM (paramSecondDeriv2D (complexCurveRealPart 𝒳) p i j) := by
      intro i j
      rw [paramSecondDeriv2D_def, (hev j).fderiv_eq]
      change (fderiv ℝ (⇑proj4To3CLM ∘ fun q ↦ paramTangent2D (complexCurveRealPart 𝒳) q j) p)
        (EuclideanSpace.single i 1) = _
      rw [(proj4To3CLM.hasFDerivAt.comp p (hd4 j).hasFDerivAt).fderiv]
      rfl
    rw [isHarmonicAt2D_iff, hd2 0 0, hd2 1 1, ← map_add, hharm4, map_zero]
  exact isMinimalAt_of_isConformalAt2D_isHarmonicAt2D hcont3 htan0_3 hconf3 hharm3

end Classical3D

/-! ### Higher-order Henneberg-type surface family $\mathcal{H}_{(m,n)}$ in $\mathbb{R}^4$ -/

section HigherOrderFamily

/-- Parity nonvanishing of all integer exponents/denominators arising in $\mathcal{H}_{(m,n)}$
for odd natural numbers `m, n`. -/
lemma henneberg_denominators_ne_zero {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    ((m : ℤ) + n - 1 ≠ 0) ∧ (3 * (m : ℤ) + n - 1 ≠ 0) ∧ ((m : ℤ) + 3 * n - 1 ≠ 0) ∧
    ((m : ℤ) + n + 1 ≠ 0) ∧ ((m : ℤ) - n - 1 ≠ 0) ∧ ((n : ℤ) - m - 1 ≠ 0) ∧
    (2 * (m : ℤ) + n - 1 ≠ 0) ∧ ((m : ℤ) + 2 * n - 1 ≠ 0) ∧
    ((n : ℤ) + 1 ≠ 0) ∧ ((m : ℤ) + 1 ≠ 0) ∧ ((m : ℤ) + n ≠ 0) := by
  obtain ⟨km, hkm⟩ := hm
  obtain ⟨kn, hkn⟩ := hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- General Weierstrass data `(f, g, h)` for the higher-order Henneberg-type family
$\mathcal{H}_{(m,n)}$:
`f(w) = 2 w^(-m-n-2) (w^(2m+2n) - 1)`, `g(w) = w^m`, `h(w) = λ w^n`. -/
@[expose, nolint defsWithUnderscore] def hennebergGeneralData (m n : ℕ) (lam w : ℂ) : ℂ × ℂ × ℂ :=
  (2 * w ^ (-(m : ℤ) - (n : ℤ) - 2) * (w ^ (2 * m + 2 * n) - 1),
    w ^ m,
    lam * w ^ n)

/-- Unfolding identity for `hennebergGeneralData`. -/
theorem hennebergGeneralData_def (m n : ℕ) (lam w : ℂ) :
    hennebergGeneralData m n lam w =
      (2 * w ^ (-(m : ℤ) - (n : ℤ) - 2) * (w ^ (2 * m + 2 * n) - 1),
        w ^ m,
        lam * w ^ n) := rfl

/-- Expanded Laurent representation of `f(ω)` with identical `(g, h)`
(`Henneberg_arXiv_corrected.tex`, line 245): `f(w) = 2 (w^(m+n-2) - w^(-(m+n+2)))`. -/
@[expose, nolint defsWithUnderscore] def hennebergAddendumAData (m n : ℕ) (lam w : ℂ) : ℂ × ℂ × ℂ :=
  (2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2))),
    w ^ m,
    lam * w ^ n)

/-- Unfolding identity for `hennebergAddendumAData`. -/
theorem hennebergAddendumAData_def (m n : ℕ) (lam w : ℂ) :
    hennebergAddendumAData m n lam w =
      (2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2))),
        w ^ m,
        lam * w ^ n) := rfl

/-- On `ℂ \ {0}`, the factored Weierstrass data `hennebergGeneralData` and the expanded
Laurent data `hennebergAddendumAData` coincide identically. -/
theorem hennebergGeneralData_eq_addendumA (m n : ℕ) (lam : ℂ) {w : ℂ} (hω : w ≠ 0) :
    hennebergGeneralData m n lam w = hennebergAddendumAData m n lam w := by
  simp only [hennebergGeneralData, hennebergAddendumAData, Prod.mk.injEq, and_true]
  have hpow : w ^ (2 * m + 2 * n) = w ^ ((2 * (m : ℤ) + 2 * (n : ℤ))) := by norm_cast
  have he1 : -(m : ℤ) - (n : ℤ) - 2 + (2 * (m : ℤ) + 2 * (n : ℤ)) = (m : ℤ) + (n : ℤ) - 2 := by
    ring
  have he2 : -(m : ℤ) - (n : ℤ) - 2 = -((m : ℤ) + (n : ℤ) + 2) := by ring
  rw [hpow, mul_sub, mul_one, mul_assoc (2 : ℂ), ← zpow_add₀ hω, he1, he2, mul_sub]

/-- Complex antiderivative curve `X(ω) = (X₁, X₂, X₃, X₄)(ω) + (C₁, C₂, C₃, C₄)` in `ℂ⁴` for the
higher-order Henneberg-type family $\mathcal{H}_{(m,n)}$ (Eq. (3.2),
`Henneberg_arXiv_corrected.tex`, lines 213–238). -/
@[expose, nolint defsWithUnderscore]
def hennebergGeneralCurve (m n : ℕ) (lam : ℂ) (C : Fin 4 → ℂ) (w : ℂ) : Fin 4 → ℂ :=
  let a1 : ℤ := (m : ℤ) + n - 1
  let a2 : ℤ := 3 * (m : ℤ) + n - 1
  let a3 : ℤ := (m : ℤ) + 3 * n - 1
  let a4 : ℤ := -((m : ℤ) + n + 1)
  let a5 : ℤ := (m : ℤ) - n - 1
  let a6 : ℤ := (n : ℤ) - m - 1
  let b1 : ℤ := 2 * (m : ℤ) + n - 1
  let b2 : ℤ := -((n : ℤ) + 1)
  let c1 : ℤ := (m : ℤ) + 2 * n - 1
  let c2 : ℤ := -((m : ℤ) + 1)
  ![w ^ a1 / (a1 : ℂ) - w ^ a2 / (a2 : ℂ) - lam ^ 2 * (w ^ a3 / (a3 : ℂ)) -
      w ^ a4 / (a4 : ℂ) + w ^ a5 / (a5 : ℂ) + lam ^ 2 * (w ^ a6 / (a6 : ℂ)) + C 0,
    Complex.I * (w ^ a1 / (a1 : ℂ) + w ^ a2 / (a2 : ℂ) + lam ^ 2 * (w ^ a3 / (a3 : ℂ)) -
      w ^ a4 / (a4 : ℂ) - w ^ a5 / (a5 : ℂ) - lam ^ 2 * (w ^ a6 / (a6 : ℂ))) + C 1,
    2 * (w ^ b1 / (b1 : ℂ) - w ^ b2 / (b2 : ℂ)) + C 2,
    2 * lam * (w ^ c1 / (c1 : ℂ) - w ^ c2 / (c2 : ℂ)) + C 3]

/-- Unfolding identity for `hennebergGeneralCurve`. -/
theorem hennebergGeneralCurve_def (m n : ℕ) (lam : ℂ) (C : Fin 4 → ℂ) (w : ℂ) :
    hennebergGeneralCurve m n lam C w =
      let a1 : ℤ := (m : ℤ) + n - 1
      let a2 : ℤ := 3 * (m : ℤ) + n - 1
      let a3 : ℤ := (m : ℤ) + 3 * n - 1
      let a4 : ℤ := -((m : ℤ) + n + 1)
      let a5 : ℤ := (m : ℤ) - n - 1
      let a6 : ℤ := (n : ℤ) - m - 1
      let b1 : ℤ := 2 * (m : ℤ) + n - 1
      let b2 : ℤ := -((n : ℤ) + 1)
      let c1 : ℤ := (m : ℤ) + 2 * n - 1
      let c2 : ℤ := -((m : ℤ) + 1)
      ![w ^ a1 / (a1 : ℂ) - w ^ a2 / (a2 : ℂ) - lam ^ 2 * (w ^ a3 / (a3 : ℂ)) -
          w ^ a4 / (a4 : ℂ) + w ^ a5 / (a5 : ℂ) + lam ^ 2 * (w ^ a6 / (a6 : ℂ)) + C 0,
        Complex.I * (w ^ a1 / (a1 : ℂ) + w ^ a2 / (a2 : ℂ) + lam ^ 2 * (w ^ a3 / (a3 : ℂ)) -
          w ^ a4 / (a4 : ℂ) - w ^ a5 / (a5 : ℂ) - lam ^ 2 * (w ^ a6 / (a6 : ℂ))) + C 1,
        2 * (w ^ b1 / (b1 : ℂ) - w ^ b2 / (b2 : ℂ)) + C 2,
        2 * lam * (w ^ c1 / (c1 : ℂ) - w ^ c2 / (c2 : ℂ)) + C 3] := rfl

/-- Differentiating `hennebergGeneralCurve m n lam C` on `ℂ \ {0}` for odd `m, n` recovers
`weierstrassFourForm f g h` for `hennebergGeneralData m n lam`. -/
theorem hasDerivAt_hennebergGeneralCurve {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (lam : ℂ) (C : Fin 4 → ℂ) {w : ℂ} (hω : w ≠ 0) (k : Fin 4) :
    let d := hennebergGeneralData m n lam w
    HasDerivAt (fun z ↦ hennebergGeneralCurve m n lam C z k)
      (weierstrassFourForm d.1 d.2.1 d.2.2 k) w := by
  dsimp only
  rw [hennebergGeneralData_eq_addendumA m n lam hω]
  obtain ⟨ha1, ha2, ha3, ha4p, ha5, ha6, hb1, hc1, hn1, hm1, _⟩ :=
    henneberg_denominators_ne_zero hm hn
  have ha1c : (((m : ℤ) + n - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha1
  have ha2c : ((3 * (m : ℤ) + n - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha2
  have ha3c : (((m : ℤ) + 3 * n - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha3
  have ha4c : ((-((m : ℤ) + n + 1) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr ha4p)
  have ha5c : (((m : ℤ) - n - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha5
  have ha6c : (((n : ℤ) - m - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha6
  have hb1c : ((2 * (m : ℤ) + n - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb1
  have hb2c : ((-((n : ℤ) + 1) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr hn1)
  have hc1c : (((m : ℤ) + 2 * n - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc1
  have hc2c : ((-((m : ℤ) + 1) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm1)
  have hgm2 : (w ^ m) ^ 2 = w ^ (2 * (m : ℤ)) := by
    rw [← zpow_natCast w m, ← zpow_natCast (w ^ (m : ℤ)) 2, ← zpow_mul]; congr 1; ring
  have hgn2 : (w ^ n) ^ 2 = w ^ (2 * (n : ℤ)) := by
    rw [← zpow_natCast w n, ← zpow_natCast (w ^ (n : ℤ)) 2, ← zpow_mul]; congr 1; ring
  have hgm : w ^ m = w ^ (m : ℤ) := (zpow_natCast w m).symm
  have hgn : w ^ n = w ^ (n : ℤ) := (zpow_natCast w n).symm
  have he1 : ((m : ℤ) + (n : ℤ) - 2) = (m : ℤ) + n - 1 - 1 := by ring
  have he2 : ((m : ℤ) + (n : ℤ) - 2) + 2 * (m : ℤ) = 3 * (m : ℤ) + n - 1 - 1 := by ring
  have he3 : ((m : ℤ) + (n : ℤ) - 2) + 2 * (n : ℤ) = (m : ℤ) + 3 * n - 1 - 1 := by ring
  have he4 : -((m : ℤ) + (n : ℤ) + 2) = -((m : ℤ) + n + 1) - 1 := by ring
  have he5 : -((m : ℤ) + (n : ℤ) + 2) + 2 * (m : ℤ) = (m : ℤ) - n - 1 - 1 := by ring
  have he6 : -((m : ℤ) + (n : ℤ) + 2) + 2 * (n : ℤ) = (n : ℤ) - m - 1 - 1 := by ring
  fin_cases k
  · simp only [hennebergGeneralCurve, hennebergAddendumAData, wf_mk0, vec4_mk0]
    have hd := ((((((hasDerivAt_zpow_div hω ha1c).sub (hasDerivAt_zpow_div hω ha2c)).sub
      ((hasDerivAt_zpow_div hω ha3c).const_mul (lam ^ 2))).sub
      (hasDerivAt_zpow_div hω ha4c)).add (hasDerivAt_zpow_div hω ha5c)).add
      ((hasDerivAt_zpow_div hω ha6c).const_mul (lam ^ 2))).add (hasDerivAt_const w (C 0))
    convert hd using 1
    rw [mul_pow, hgm2, hgn2, add_zero]
    have hexp : 1 / 2 * (2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2)))) *
        (1 - w ^ (2 * (m : ℤ)) - lam ^ 2 * w ^ (2 * (n : ℤ))) =
        w ^ ((m : ℤ) + (n : ℤ) - 2) -
        w ^ ((m : ℤ) + (n : ℤ) - 2) * w ^ (2 * (m : ℤ)) -
        lam ^ 2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) * w ^ (2 * (n : ℤ))) -
        w ^ (-((m : ℤ) + (n : ℤ) + 2)) +
        w ^ (-((m : ℤ) + (n : ℤ) + 2)) * w ^ (2 * (m : ℤ)) +
        lam ^ 2 * (w ^ (-((m : ℤ) + (n : ℤ) + 2)) * w ^ (2 * (n : ℤ))) := by ring
    rw [hexp, ← zpow_add₀ hω, ← zpow_add₀ hω, ← zpow_add₀ hω, ← zpow_add₀ hω,
      he2, he3, he5, he6, he1, he4]
  · simp only [hennebergGeneralCurve, hennebergAddendumAData, wf_mk1, vec4_mk1]
    have hd := ((((((hasDerivAt_zpow_div hω ha1c).add (hasDerivAt_zpow_div hω ha2c)).add
      ((hasDerivAt_zpow_div hω ha3c).const_mul (lam ^ 2))).sub
      (hasDerivAt_zpow_div hω ha4c)).sub (hasDerivAt_zpow_div hω ha5c)).sub
      ((hasDerivAt_zpow_div hω ha6c).const_mul (lam ^ 2))).const_mul Complex.I |>.add
      (hasDerivAt_const w (C 1))
    convert hd using 1
    rw [mul_pow, hgm2, hgn2, add_zero]
    have hexp : Complex.I / 2 *
        (2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2)))) *
        (1 + w ^ (2 * (m : ℤ)) + lam ^ 2 * w ^ (2 * (n : ℤ))) =
        Complex.I * (w ^ ((m : ℤ) + (n : ℤ) - 2) +
          w ^ ((m : ℤ) + (n : ℤ) - 2) * w ^ (2 * (m : ℤ)) +
          lam ^ 2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) * w ^ (2 * (n : ℤ))) -
          w ^ (-((m : ℤ) + (n : ℤ) + 2)) -
          w ^ (-((m : ℤ) + (n : ℤ) + 2)) * w ^ (2 * (m : ℤ)) -
          lam ^ 2 * (w ^ (-((m : ℤ) + (n : ℤ) + 2)) * w ^ (2 * (n : ℤ)))) := by ring
    rw [hexp, ← zpow_add₀ hω, ← zpow_add₀ hω, ← zpow_add₀ hω, ← zpow_add₀ hω,
      he2, he3, he5, he6, he1, he4]
  · simp only [hennebergGeneralCurve, hennebergAddendumAData, wf_mk2, vec4_mk2]
    have hd := (((hasDerivAt_zpow_div hω hb1c).sub
      (hasDerivAt_zpow_div hω hb2c)).const_mul (2 : ℂ)).add (hasDerivAt_const w (C 2))
    convert hd using 1
    rw [hgm, add_zero]
    have hexp : 2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2))) * w ^ (m : ℤ) =
        2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) * w ^ (m : ℤ) -
          w ^ (-((m : ℤ) + (n : ℤ) + 2)) * w ^ (m : ℤ)) := by ring
    rw [hexp, ← zpow_add₀ hω, ← zpow_add₀ hω]
    congr 2 <;> congr 1 <;> ring
  · simp only [hennebergGeneralCurve, hennebergAddendumAData, wf_mk3, vec4_mk3]
    have hd := (((hasDerivAt_zpow_div hω hc1c).sub
      (hasDerivAt_zpow_div hω hc2c)).const_mul (2 * lam)).add (hasDerivAt_const w (C 3))
    convert hd using 1
    rw [hgn, add_zero]
    have hexp : 2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2))) *
        (lam * w ^ (n : ℤ)) =
        2 * lam * (w ^ ((m : ℤ) + (n : ℤ) - 2) * w ^ (n : ℤ) -
          w ^ (-((m : ℤ) + (n : ℤ) + 2)) * w ^ (n : ℤ)) := by ring
    rw [hexp, ← zpow_add₀ hω, ← zpow_add₀ hω]
    congr 2 <;> congr 1 <;> ring

/-- The **higher-order Henneberg-type minimal surface** $\mathcal{H}_{(m,n)}$ in `ℝ⁴`, defined
as `Re(hennebergGeneralCurve m n lam C (u + i v))`. -/
@[expose, nolint defsWithUnderscore]
def hennebergGeneralSurface (m n : ℕ) (lam : ℂ) (C : Fin 4 → ℂ) (p : ℝ²) : ℝ⁴ :=
  complexCurveRealPart (hennebergGeneralCurve m n lam C) p

/-- Unfolding identity for `hennebergGeneralSurface`. -/
theorem hennebergGeneralSurface_def (m n : ℕ) (lam : ℂ) (C : Fin 4 → ℂ) (p : ℝ²) :
    hennebergGeneralSurface m n lam C p =
      complexCurveRealPart (hennebergGeneralCurve m n lam C) p := rfl

/-- Shifting the additive complex constant `C` in `hennebergGeneralSurface` translates the
immersion in `ℝ⁴` by `(Re(C₁), Re(C₂), Re(C₃), Re(C₄))` (`Henneberg_arXiv_corrected.tex`,
Section 2 & Section 3.2). -/
theorem hennebergGeneralSurface_add_const (m n : ℕ) (lam : ℂ) (C : Fin 4 → ℂ) (p : ℝ²) :
    hennebergGeneralSurface m n lam C p =
      hennebergGeneralSurface m n lam 0 p + WithLp.toLp 2 (fun k ↦ (C k).re) := by
  ext k
  rw [hennebergGeneralSurface_def, hennebergGeneralSurface_def, PiLp.add_apply,
    complexCurveRealPart_apply, complexCurveRealPart_apply]
  fin_cases k <;> simp [hennebergGeneralCurve]

/-- When `m = 1`, `n` is odd, `λ = 0`, and `C 3 = 0`, the second Gauss map vanishes and the fourth
coordinate of `hennebergGeneralSurface 1 n 0 C` vanishes identically, reducing the family to
three-dimensional generalized Henneberg data (`Henneberg_arXiv_corrected.tex`, line 189). -/
theorem hennebergGeneralSurface_one_odd_zero (n : ℕ) {C : Fin 4 → ℂ} (hC3 : (C 3).re = 0)
    (p : ℝ²) :
    (hennebergGeneralData 1 n 0 (r2ToComplex p)).2.2 = 0 ∧
      hennebergGeneralSurface 1 n 0 C p 3 = 0 := by
  refine ⟨by simp [hennebergGeneralData], ?_⟩
  simp [hennebergGeneralSurface, complexCurveRealPart_apply, hennebergGeneralCurve, hC3]

/-- For odd `m, n` and any `λ ∈ ℂ`, $\mathcal{H}_{(m,n)}$ is a conformal minimal immersion
(`TauCeti.IsMinimalAt`) at every point `p` with `w = u + i v ≠ 0` and `w^(2m+2n) ≠ 1`. -/
theorem isMinimalAt_hennebergGeneralSurface {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (lam : ℂ) (C : Fin 4 → ℂ) {p : ℝ²}
    (hp0 : r2ToComplex p ≠ 0) (hpbranch : r2ToComplex p ^ (2 * m + 2 * n) ≠ 1) :
    TauCeti.IsMinimalAt (hennebergGeneralSurface m n lam C) p := by
  refine isMinimalAt_weierstrassFour
    (f := fun w ↦ (hennebergGeneralData m n lam w).1)
    (g := fun w ↦ (hennebergGeneralData m n lam w).2.1)
    (h := fun w ↦ (hennebergGeneralData m n lam w).2.2)
    isOpen_compl_singleton hp0
    (fun w hω k ↦ hasDerivAt_hennebergGeneralCurve hm hn lam C hω k) ?_
  simp only [hennebergGeneralData, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, not_or]
  exact ⟨zpow_ne_zero _ hp0, sub_ne_zero.mpr hpbranch⟩

/-- Non-vacuity witness: for any odd `m, n`, `λ ∈ ℂ`, and translation constant `C`, the
higher-order Henneberg-type family $\mathcal{H}_{(m,n)}$ admits a regular minimal immersion point
away from the puncture `w = 0` and branch locus `w^(2m+2n) = 1`. -/
theorem exists_regular_point_hennebergGeneral {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (lam : ℂ) (C : Fin 4 → ℂ) :
    ∃ p : ℝ², r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ (2 * m + 2 * n) ≠ 1 ∧
      TauCeti.IsMinimalAt (hennebergGeneralSurface m n lam C) p := by
  let p : ℝ² := WithLp.toLp 2 ![(2 : ℝ), 0]
  have hp_eq : r2ToComplex p = (2 : ℂ) := by
    apply Complex.ext
    · simp [p, r2ToComplex_re]
    · simp [p, r2ToComplex_im]
  have hp0 : r2ToComplex p ≠ 0 := by
    rw [hp_eq]
    norm_num
  have hpbranch : r2ToComplex p ^ (2 * m + 2 * n) ≠ 1 := by
    rw [hp_eq]
    intro h1
    have hnorm : ‖(2 : ℂ) ^ (2 * m + 2 * n)‖ = ‖(1 : ℂ)‖ := congrArg norm h1
    rw [norm_pow, Complex.norm_ofNat, norm_one] at hnorm
    have hpos : 0 < 2 * m + 2 * n := by
      have hmpos := hm.pos
      have hnpos := hn.pos
      omega
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (2 * m + 2 * n) :=
      one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hpos)
    linarith
  exact ⟨p, hp0, hpbranch, isMinimalAt_hennebergGeneralSurface hm hn lam C hp0 hpbranch⟩

/-! ### Specialization `g(ω) = ω`, `h(ω) = λ ω` with `f(ω) = 2 (ω^(m+n-2) - ω^(-(m+n+2)))` -/

/-- Weierstrass data `(f, g, h)` for the specialization `f(ω) = 2 (ω^(m+n-2) - ω^(-(m+n+2)))`,
`g(w) = w`, and `h(w) = λ w` (`Henneberg_arXiv_corrected.tex`, lines 250–260). -/
@[expose, nolint defsWithUnderscore] def hennebergAddendumBData (m n : ℕ) (lam w : ℂ) : ℂ × ℂ × ℂ :=
  (2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2))),
    w,
    lam * w)

/-- Unfolding identity for `hennebergAddendumBData`. -/
theorem hennebergAddendumBData_def (m n : ℕ) (lam w : ℂ) :
    hennebergAddendumBData m n lam w =
      (2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2))),
        w,
        lam * w) := rfl

/-- Complex antiderivative curve `(k₁, k₂, k₃, k₄)(ω)` in `ℂ⁴` for the specialization
`g(ω) = ω`, `h(ω) = λ ω` (`Henneberg_arXiv_corrected.tex`, lines 276–293). -/
@[expose, nolint defsWithUnderscore]
def hennebergAddendumBCurve (m n : ℕ) (lam w : ℂ) : Fin 4 → ℂ :=
  let s1 : ℤ := (m : ℤ) + n - 1
  let s2 : ℤ := (m : ℤ) + n + 1
  let s3 : ℤ := -((m : ℤ) + n + 1)
  let s4 : ℤ := -((m : ℤ) + n - 1)
  let s5 : ℤ := (m : ℤ) + n
  let s6 : ℤ := -((m : ℤ) + n)
  let k3 : ℂ := 2 * w ^ s5 / (s5 : ℂ) - 2 * w ^ s6 / (s6 : ℂ)
  ![w ^ s1 / (s1 : ℂ) - (1 + lam ^ 2) * w ^ s2 / (s2 : ℂ) -
      w ^ s3 / (s3 : ℂ) + (1 + lam ^ 2) * w ^ s4 / (s4 : ℂ),
    Complex.I * (w ^ s1 / (s1 : ℂ) + (1 + lam ^ 2) * w ^ s2 / (s2 : ℂ) -
      w ^ s3 / (s3 : ℂ) - (1 + lam ^ 2) * w ^ s4 / (s4 : ℂ)),
    k3,
    lam * k3]

/-- Unfolding identity for `hennebergAddendumBCurve`. -/
theorem hennebergAddendumBCurve_def (m n : ℕ) (lam w : ℂ) :
    hennebergAddendumBCurve m n lam w =
      let s1 : ℤ := (m : ℤ) + n - 1
      let s2 : ℤ := (m : ℤ) + n + 1
      let s3 : ℤ := -((m : ℤ) + n + 1)
      let s4 : ℤ := -((m : ℤ) + n - 1)
      let s5 : ℤ := (m : ℤ) + n
      let s6 : ℤ := -((m : ℤ) + n)
      let k3 : ℂ := 2 * w ^ s5 / (s5 : ℂ) - 2 * w ^ s6 / (s6 : ℂ)
      ![w ^ s1 / (s1 : ℂ) - (1 + lam ^ 2) * w ^ s2 / (s2 : ℂ) -
          w ^ s3 / (s3 : ℂ) + (1 + lam ^ 2) * w ^ s4 / (s4 : ℂ),
        Complex.I * (w ^ s1 / (s1 : ℂ) + (1 + lam ^ 2) * w ^ s2 / (s2 : ℂ) -
          w ^ s3 / (s3 : ℂ) - (1 + lam ^ 2) * w ^ s4 / (s4 : ℂ)),
        k3,
        lam * k3] := rfl

/-- Differentiating `hennebergAddendumBCurve m n lam` on `ℂ \ {0}` for `1 < m + n` recovers
`weierstrassFourForm` of `hennebergAddendumBData m n lam`. -/
theorem hasDerivAt_hennebergAddendumBCurve {m n : ℕ} (hmn : 1 < m + n) (lam : ℂ)
    {w : ℂ} (hω : w ≠ 0) (k : Fin 4) :
    let d := hennebergAddendumBData m n lam w
    HasDerivAt (fun z ↦ hennebergAddendumBCurve m n lam z k)
      (weierstrassFourForm d.1 d.2.1 d.2.2 k) w := by
  dsimp only
  have hs1 : ((m : ℤ) + n - 1 ≠ 0) := by omega
  have hs2 : ((m : ℤ) + n + 1 ≠ 0) := by omega
  have hs5 : ((m : ℤ) + n ≠ 0) := by omega
  have hs1c : (((m : ℤ) + n - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs1
  have hs2c : (((m : ℤ) + n + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs2
  have hs3c : ((-((m : ℤ) + n + 1) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr hs2)
  have hs4c : ((-((m : ℤ) + n - 1) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr hs1)
  have hs5c : (((m : ℤ) + n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs5
  have hs6c : ((-((m : ℤ) + n) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr hs5)
  have hω2 : w ^ 2 = w ^ (2 : ℤ) := (zpow_natCast w 2).symm
  have hb1 : ((m : ℤ) + (n : ℤ) - 2) = (m : ℤ) + n - 1 - 1 := by ring
  have hb2 : ((m : ℤ) + (n : ℤ) - 2) + 2 = (m : ℤ) + n := by ring
  have hb3 : -((m : ℤ) + (n : ℤ) + 2) = -((m : ℤ) + n + 1) - 1 := by ring
  have hb4 : -((m : ℤ) + (n : ℤ) + 2) + 2 = -((m : ℤ) + n - 1) - 1 := by ring
  have hd_k3 : HasDerivAt (fun z ↦ hennebergAddendumBCurve m n lam z 2)
      (2 * (w ^ ((m : ℤ) + n - 2) - w ^ (-((m : ℤ) + n + 2))) * w) w := by
    simp only [hennebergAddendumBCurve, vec4_two]
    have ha : HasDerivAt (fun z ↦ 2 * z ^ ((m : ℤ) + n) / (((m : ℤ) + n : ℤ) : ℂ))
        (2 * w ^ ((m : ℤ) + n - 1)) w := by
      simpa only [mul_div_assoc] using (hasDerivAt_zpow_div hω hs5c).const_mul (2 : ℂ)
    have hb : HasDerivAt (fun z ↦ 2 * z ^ (-((m : ℤ) + n)) / ((-((m : ℤ) + n) : ℤ) : ℂ))
        (2 * w ^ (-((m : ℤ) + n) - 1)) w := by
      simpa only [mul_div_assoc] using (hasDerivAt_zpow_div hω hs6c).const_mul (2 : ℂ)
    convert ha.sub hb using 1
    have hw1 : 2 * (w ^ ((m : ℤ) + n - 2) - w ^ (-((m : ℤ) + n + 2))) * w =
        2 * (w ^ ((m : ℤ) + n - 2) * w ^ (1 : ℤ)) -
          2 * (w ^ (-((m : ℤ) + n + 2)) * w ^ (1 : ℤ)) := by
      rw [zpow_one]; ring
    rw [hw1, ← zpow_add₀ hω, ← zpow_add₀ hω]
    congr 2 <;> congr 1 <;> ring
  fin_cases k
  · simp only [hennebergAddendumBCurve, hennebergAddendumBData, wf_mk0, vec4_mk0]
    have ha := hasDerivAt_zpow_div hω hs1c
    have hb : HasDerivAt (fun z ↦ (1 + lam ^ 2) * z ^ ((m : ℤ) + n + 1) /
        (((m : ℤ) + n + 1 : ℤ) : ℂ)) ((1 + lam ^ 2) * w ^ ((m : ℤ) + n)) w := by
      simpa only [mul_div_assoc, add_sub_cancel_right] using
        (hasDerivAt_zpow_div hω hs2c).const_mul (1 + lam ^ 2)
    have hc := hasDerivAt_zpow_div hω hs3c
    have hd : HasDerivAt (fun z ↦ (1 + lam ^ 2) * z ^ (-((m : ℤ) + n - 1)) /
        ((-((m : ℤ) + n - 1) : ℤ) : ℂ)) ((1 + lam ^ 2) * w ^ (-((m : ℤ) + n - 1) - 1)) w := by
      simpa only [mul_div_assoc] using (hasDerivAt_zpow_div hω hs4c).const_mul (1 + lam ^ 2)
    convert ((ha.sub hb).sub hc).add hd using 1
    have hexp : 1 / 2 * (2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2)))) *
        (1 - w ^ 2 - (lam * w) ^ 2) =
        w ^ ((m : ℤ) + (n : ℤ) - 2) -
        (1 + lam ^ 2) * (w ^ ((m : ℤ) + (n : ℤ) - 2) * w ^ (2 : ℤ)) -
        w ^ (-((m : ℤ) + (n : ℤ) + 2)) +
        (1 + lam ^ 2) * (w ^ (-((m : ℤ) + (n : ℤ) + 2)) * w ^ (2 : ℤ)) := by
      rw [← hω2]; ring
    rw [hexp, ← zpow_add₀ hω, ← zpow_add₀ hω, hb2, hb4, hb1, hb3]
  · simp only [hennebergAddendumBCurve, hennebergAddendumBData, wf_mk1, vec4_mk1]
    have ha := hasDerivAt_zpow_div hω hs1c
    have hb : HasDerivAt (fun z ↦ (1 + lam ^ 2) * z ^ ((m : ℤ) + n + 1) /
        (((m : ℤ) + n + 1 : ℤ) : ℂ)) ((1 + lam ^ 2) * w ^ ((m : ℤ) + n)) w := by
      simpa only [mul_div_assoc, add_sub_cancel_right] using
        (hasDerivAt_zpow_div hω hs2c).const_mul (1 + lam ^ 2)
    have hc := hasDerivAt_zpow_div hω hs3c
    have hd : HasDerivAt (fun z ↦ (1 + lam ^ 2) * z ^ (-((m : ℤ) + n - 1)) /
        ((-((m : ℤ) + n - 1) : ℤ) : ℂ)) ((1 + lam ^ 2) * w ^ (-((m : ℤ) + n - 1) - 1)) w := by
      simpa only [mul_div_assoc] using (hasDerivAt_zpow_div hω hs4c).const_mul (1 + lam ^ 2)
    convert (((ha.add hb).sub hc).sub hd).const_mul Complex.I using 1
    have hexp : Complex.I / 2 *
        (2 * (w ^ ((m : ℤ) + (n : ℤ) - 2) - w ^ (-((m : ℤ) + (n : ℤ) + 2)))) *
        (1 + w ^ 2 + (lam * w) ^ 2) =
        Complex.I * (w ^ ((m : ℤ) + (n : ℤ) - 2) +
          (1 + lam ^ 2) * (w ^ ((m : ℤ) + (n : ℤ) - 2) * w ^ (2 : ℤ)) -
          w ^ (-((m : ℤ) + (n : ℤ) + 2)) -
          (1 + lam ^ 2) * (w ^ (-((m : ℤ) + (n : ℤ) + 2)) * w ^ (2 : ℤ))) := by
      rw [← hω2]; ring
    rw [hexp, ← zpow_add₀ hω, ← zpow_add₀ hω, hb2, hb4, hb1, hb3]
  · simpa [hennebergAddendumBData, wf_mk2] using hd_k3
  · simp only [hennebergAddendumBCurve, hennebergAddendumBData, wf_mk3, vec4_mk3]
    convert hd_k3.const_mul lam using 1
    · simp only [hennebergAddendumBCurve, vec4_two]
    · ring

/-- Real-part surface in `ℝ⁴` associated with `hennebergAddendumBCurve`. -/
@[expose, nolint defsWithUnderscore]
def hennebergAddendumBSurface (m n : ℕ) (lam : ℂ) (p : ℝ²) : ℝ⁴ :=
  complexCurveRealPart (hennebergAddendumBCurve m n lam) p

/-- Unfolding identity for `hennebergAddendumBSurface`. -/
theorem hennebergAddendumBSurface_def (m n : ℕ) (lam : ℂ) (p : ℝ²) :
    hennebergAddendumBSurface m n lam p =
      complexCurveRealPart (hennebergAddendumBCurve m n lam) p := rfl

/-- When `m = n = 1`, the general complex curve `hennebergGeneralCurve 1 1 lam 0` coincides
identically with the specialized curve `hennebergAddendumBCurve 1 1 lam`, verifying the consistency
remark in `Henneberg_arXiv_corrected.tex`, lines 298–305. -/
theorem hennebergGeneralCurve_one_one_eq_addendumBCurve (lam w : ℂ) :
    hennebergGeneralCurve 1 1 lam 0 w = hennebergAddendumBCurve 1 1 lam w := by
  ext k
  fin_cases k <;>
    · simp only [hennebergGeneralCurve, hennebergAddendumBCurve, Nat.cast_one, Pi.zero_apply,
        add_zero]
      norm_num
      ring

/-- For `1 < m + n`, `hennebergAddendumBSurface m n lam` is minimal (`TauCeti.IsMinimalAt`) at every
point `p` with `w = u + i v ≠ 0` and `w^(2*(m+n)) ≠ 1`. -/
theorem isMinimalAt_hennebergAddendumBSurface {m n : ℕ} (hmn : 1 < m + n) (lam : ℂ) {p : ℝ²}
    (hp0 : r2ToComplex p ≠ 0) (hpbranch : r2ToComplex p ^ (2 * (m + n)) ≠ 1) :
    TauCeti.IsMinimalAt (hennebergAddendumBSurface m n lam) p := by
  refine isMinimalAt_weierstrassFour
    (f := fun w ↦ (hennebergAddendumBData m n lam w).1)
    (g := fun w ↦ (hennebergAddendumBData m n lam w).2.1)
    (h := fun w ↦ (hennebergAddendumBData m n lam w).2.2)
    isOpen_compl_singleton hp0
    (fun w hω k ↦ hasDerivAt_hennebergAddendumBCurve hmn lam hω k) ?_
  simp only [hennebergAddendumBData, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
  intro heq
  apply hpbranch
  have hmul : r2ToComplex p ^ ((m : ℤ) + (n : ℤ) + 2) *
      r2ToComplex p ^ ((m : ℤ) + (n : ℤ) - 2) =
      r2ToComplex p ^ ((m : ℤ) + (n : ℤ) + 2) *
      r2ToComplex p ^ (-((m : ℤ) + (n : ℤ) + 2)) := by
    rw [heq]
  rw [← zpow_add₀ hp0, ← zpow_add₀ hp0] at hmul
  have hexp1 : ((m : ℤ) + (n : ℤ) + 2) + ((m : ℤ) + (n : ℤ) - 2) = (2 * (m + n) : ℕ) := by
    push_cast; ring
  have hexp2 : ((m : ℤ) + (n : ℤ) + 2) + -((m : ℤ) + (n : ℤ) + 2) = 0 := by ring
  rw [hexp1, hexp2, zpow_natCast, zpow_zero] at hmul
  exact hmul

end HigherOrderFamily

end Papers.arxiv_2512_07852
