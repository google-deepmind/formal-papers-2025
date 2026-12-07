module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The Schwarz lemma for
   holomorphic and minimal disks at the boundary", arXiv:2509.09471,
   https://arxiv.org/abs/2509.09471. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Ball Automorphisms, Vector Angular Derivatives, and Blaschke Extremals

Foundational components for Section 2 of David Kalaj's *Boundary Schwarz lemmas for holomorphic
and conformal minimal disks* (`arXiv:2509.09471v4`):

1. **Vector-valued nontangential limits and angular derivatives** (`HasNontangentialLimitVec`,
   `HasAngularDerivAtVec`), extending `Complex.stolzRegion` and `Complex.HasAngularDerivAt`
   with rotation invariance, Fréchet chain rule, and inner-product projection.
2. **Blaschke-type extremal family** `B_t` (`blaschkeExtremal`), with holomorphicity, unit-disk
   self-mapping, boundary modulus preservation, closed-disk continuity, and derivatives at `0, 1`.
3. **Standard involutive automorphisms `φ_a` of `𝔹_m ⊂ ℂ^m`** via canonical
   `Complex.unitBallMobius` (`PaperLib.Geometry.BoundedSymmetricDomain.UnitBall`), proving
   `eq:dphi-formula` (`hasFDerivAt_unitBallMobius`), `lem:automorphism-derivatives`
   (`norm_fderiv_unitBallMobius_self`, `norm_fderiv_unitBallMobius_zero_le`,
   `norm_fderiv_unitBallMobius_zero_eq_of_two_le`, `norm_fderiv_unitBallMobius_zero_eq_of_eq_one`,
   `norm_fderiv_unitBallMobius_le`), boundary equality alignment
   (`eq_norm_smul_of_norm_fderiv_unitBallMobius_eq`), and `prop:exact-automorphism-norm`
   (`norm_fderiv_unitBallMobius_eq`).

In Mathlib, `⟪a, w⟫_ℂ` is conjugate-linear in `a` and `ℂ`-linear in `w` (paper `⟨w, a⟩`).
-/

public section

namespace Papers.arxiv_2509_09471

open Filter Metric Set Topology
open scoped InnerProductSpace

/-! ### Section 1: Vector-Valued Nontangential Limits and Angular Derivatives -/

section VectorNontangentialLimit

variable {E : Type*} [NormedAddCommGroup E]

private lemma sub_ne_zero_of_norm_eq_one {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ζ - z ≠ 0 :=
  fun h ↦ (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h, hζ])

private lemma mul_mem_stolzRegion_iff {ζ z : ℂ} {M : ℝ} (hζ : ‖ζ‖ = 1) :
    ζ * z ∈ Complex.stolzRegion ζ M ↔ z ∈ Complex.stolzRegion 1 M := by
  simp only [Complex.mem_stolzRegion_iff, mem_ball_zero_iff, norm_mul, hζ, one_mul]
  rw [show ζ - ζ * z = ζ * (1 - z) by ring, norm_mul, hζ, one_mul]

/-- A vector-valued map `F : ℂ → E` has **nontangential limit** `L` at `ζ` if `F z → L` within
every Stolz region `Complex.stolzRegion ζ M` (`M > 1`). -/
def HasNontangentialLimitVec (F : ℂ → E) (ζ : ℂ) (L : E) : Prop :=
  ∀ M > 1, Tendsto F (𝓝[Complex.stolzRegion ζ M] ζ) (𝓝 L)

/-- Defining formula for `HasNontangentialLimitVec`. -/
theorem hasNontangentialLimitVec_def (F : ℂ → E) (ζ : ℂ) (L : E) :
    HasNontangentialLimitVec F ζ L ↔
      ∀ M > 1, Tendsto F (𝓝[Complex.stolzRegion ζ M] ζ) (𝓝 L) := by rfl

/-- Characterization of `HasNontangentialLimitVec`. -/
@[simp]
theorem hasNontangentialLimitVec_iff {F : ℂ → E} {ζ : ℂ} {L : E} :
    HasNontangentialLimitVec F ζ L ↔
      ∀ M > 1, Tendsto F (𝓝[Complex.stolzRegion ζ M] ζ) (𝓝 L) := by rfl

/-- A nontangential limit at `ζ ∈ sphere 0 1` implies the radial limit along `r ↦ F (r * ζ)`. -/
theorem HasNontangentialLimitVec.tendsto_radial {F : ℂ → E} {ζ : ℂ} {L : E} (hζ : ‖ζ‖ = 1)
    (hF : HasNontangentialLimitVec F ζ L) :
    Tendsto (fun r : ℝ ↦ F ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝 L) :=
  (hF 2 one_lt_two).comp (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const ζ,
     by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        exact Complex.mul_mem_stolzRegion hζ one_lt_two hr0.le hr1⟩)

/-- Nontangential limits at a unit-circle point `ζ` are unique. -/
theorem HasNontangentialLimitVec.unique {F : ℂ → E} {ζ : ℂ} {L₁ L₂ : E} (hζ : ‖ζ‖ = 1)
    (h₁ : HasNontangentialLimitVec F ζ L₁) (h₂ : HasNontangentialLimitVec F ζ L₂) : L₁ = L₂ := by
  have := Complex.stolzRegion_nhdsWithin_neBot hζ one_lt_two
  exact tendsto_nhds_unique (h₁ 2 one_lt_two) (h₂ 2 one_lt_two)

/-- Post-composition with a map continuous at `L` preserves nontangential limits. -/
theorem HasNontangentialLimitVec.comp_continuousAt {E' : Type*} [NormedAddCommGroup E']
    {F : ℂ → E} {g : E → E'} {ζ : ℂ} {L : E}
    (hF : HasNontangentialLimitVec F ζ L) (hg : ContinuousAt g L) :
    HasNontangentialLimitVec (g ∘ F) ζ (g L) :=
  fun M hM ↦ hg.tendsto.comp (hF M hM)

/-- Pre-composing with `z ↦ ζ * z` (`‖ζ‖ = 1`) transfers a nontangential limit
between `ζ` and `1`. -/
theorem HasNontangentialLimitVec.comp_rotation {F : ℂ → E} {ζ : ℂ} {L : E} (hζ : ‖ζ‖ = 1) :
    HasNontangentialLimitVec F ζ L ↔ HasNontangentialLimitVec (fun z ↦ F (ζ * z)) 1 L := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  constructor
  · intro hF M hM
    refine (hF M hM).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using (tendsto_const_nhds (x := ζ)).mul
        ((tendsto_id (x := 𝓝 (1 : ℂ))).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (mul_mem_stolzRegion_iff hζ).mpr hz
  · intro hF M hM
    have hcomp : Tendsto (fun w : ℂ ↦ F (ζ * (ζ⁻¹ * w)))
        (𝓝[Complex.stolzRegion ζ M] ζ) (𝓝 L) := by
      refine (hF M hM).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · simpa [inv_mul_cancel₀ hζ0] using (tendsto_const_nhds (x := ζ⁻¹)).mul
          ((tendsto_id (x := 𝓝 ζ)).mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact (mul_mem_stolzRegion_iff hζ).mp (by simpa [mul_inv_cancel_left₀ hζ0] using hw)
    exact hcomp.congr fun w ↦ by simp [mul_inv_cancel_left₀ hζ0]

/-- Bridge between `HasNontangentialLimitVec` for `E = ℂ` and `Complex.HasNontangentialLimit`. -/
theorem hasNontangentialLimitVec_iff_complex {f : ℂ → ℂ} {ζ L : ℂ} :
    HasNontangentialLimitVec f ζ L ↔ Complex.HasNontangentialLimit f ζ L := by
  simp [hasNontangentialLimitVec_iff, Complex.hasNontangentialLimit_iff]

end VectorNontangentialLimit

section VectorAngularDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A vector-valued map `F : ℂ → E` has **angular derivative** `d` at `ζ` with boundary value `u`
if `‖ζ‖ = 1`, `‖u‖ = 1`, and `(ζ - z)⁻¹ • (u - F z)` has nontangential limit `d` at `ζ`. -/
def HasAngularDerivAtVec (F : ℂ → E) (ζ : ℂ) (u d : E) : Prop :=
  ‖ζ‖ = 1 ∧ ‖u‖ = 1 ∧ HasNontangentialLimitVec (fun z ↦ (ζ - z)⁻¹ • (u - F z)) ζ d

/-- Defining formula for `HasAngularDerivAtVec`. -/
theorem hasAngularDerivAtVec_def (F : ℂ → E) (ζ : ℂ) (u d : E) :
    HasAngularDerivAtVec F ζ u d ↔
      ‖ζ‖ = 1 ∧ ‖u‖ = 1 ∧ HasNontangentialLimitVec (fun z ↦ (ζ - z)⁻¹ • (u - F z)) ζ d := by
  rfl

/-- Characterization of `HasAngularDerivAtVec`. -/
@[simp]
theorem hasAngularDerivAtVec_iff {F : ℂ → E} {ζ : ℂ} {u d : E} :
    HasAngularDerivAtVec F ζ u d ↔
      ‖ζ‖ = 1 ∧ ‖u‖ = 1 ∧ HasNontangentialLimitVec (fun z ↦ (ζ - z)⁻¹ • (u - F z)) ζ d := by
  rfl

/-- Existence of a finite angular derivative implies the nontangential boundary value `u`. -/
theorem HasAngularDerivAtVec.hasNontangentialLimitVec {F : ℂ → E} {ζ : ℂ} {u d : E}
    (h : HasAngularDerivAtVec F ζ u d) : HasNontangentialLimitVec F ζ u := fun M hM ↦ by
  have hsub : Tendsto (fun z : ℂ ↦ ζ - z) (𝓝[Complex.stolzRegion ζ M] ζ) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ζ)).sub
      ((tendsto_id (x := 𝓝 ζ)).mono_left nhdsWithin_le_nhds)
  refine (show Tendsto (fun z : ℂ ↦ u - (ζ - z) • ((ζ - z)⁻¹ • (u - F z)))
      (𝓝[Complex.stolzRegion ζ M] ζ) (𝓝 u) by
    simpa using (tendsto_const_nhds (x := u)).sub (hsub.smul (h.2.2 M hM))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [smul_smul, mul_inv_cancel₀
    (sub_ne_zero_of_norm_eq_one h.1 (Complex.stolzRegion_subset_ball ζ M hz)),
    one_smul, sub_sub_cancel]

/-- Radial difference-quotient limit of a vector-valued angular derivative. -/
theorem HasAngularDerivAtVec.tendsto_radial_smul [Module ℝ E] [IsScalarTower ℝ ℂ E]
    {F : ℂ → E} {ζ : ℂ} {u d : E} (h : HasAngularDerivAtVec F ζ u d) :
    Tendsto (fun r : ℝ ↦ (1 - r : ℝ)⁻¹ • (u - F ((r : ℂ) * ζ))) (𝓝[<] 1) (𝓝 (ζ • d)) := by
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at h
  refine ((tendsto_const_nhds (x := ζ)).smul (h.2.2.tendsto_radial h.1)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
  have hfac : ζ - (r : ℂ) * ζ = ((1 - r : ℝ) : ℂ) * ζ := by push_cast; ring
  have hsmul : ζ • ((ζ - (r : ℂ) * ζ)⁻¹ • (u - F ((r : ℂ) * ζ))) =
      (((1 - r : ℝ)⁻¹ : ℝ) : ℂ) • (u - F ((r : ℂ) * ζ)) := by
    rw [smul_smul, hfac, mul_inv, mul_comm ((1 - r : ℝ) : ℂ)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hζ0, one_mul, Complex.ofReal_inv]
  rw [hsmul, ← Complex.coe_algebraMap, algebraMap_smul]

/-- Radial norm limit of a vector-valued angular derivative using real scalar multiplication. -/
theorem HasAngularDerivAtVec.tendsto_radial_norm [Module ℝ E] [IsScalarTower ℝ ℂ E]
    {F : ℂ → E} {ζ : ℂ} {u d : E} (h : HasAngularDerivAtVec F ζ u d) :
    Tendsto (fun r : ℝ ↦ ‖(1 - r : ℝ)⁻¹ • (u - F ((r : ℂ) * ζ))‖) (𝓝[<] 1) (𝓝 ‖d‖) := by
  simpa [norm_smul, h.1] using h.tendsto_radial_smul.norm

/-- Radial norm-quotient limit of a vector-valued angular derivative. -/
theorem HasAngularDerivAtVec.tendsto_radial_norm_div {F : ℂ → E} {ζ : ℂ} {u d : E}
    (h : HasAngularDerivAtVec F ζ u d) :
    Tendsto (fun r : ℝ ↦ ‖u - F ((r : ℂ) * ζ)‖ / (1 - r)) (𝓝[<] 1) (𝓝 ‖d‖) := by
  refine (h.2.2.tendsto_radial h.1).norm.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
  rw [norm_smul, show ζ - (r : ℂ) * ζ = ((1 - r : ℝ) : ℂ) * ζ by push_cast; ring,
    norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1.le),
    h.1, mul_one, inv_mul_eq_div]

/-- Rotation invariance of vector-valued angular derivatives. -/
theorem HasAngularDerivAtVec.comp_rotation {F : ℂ → E} {ζ : ℂ} {u d : E} (hζ : ‖ζ‖ = 1) :
    HasAngularDerivAtVec F ζ u d ↔
      HasAngularDerivAtVec (fun z ↦ F (ζ * z)) 1 u (ζ • d) := by
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  simp only [hasAngularDerivAtVec_iff, norm_one, true_and, hζ]
  refine and_congr_right fun _ ↦ ?_
  rw [HasNontangentialLimitVec.comp_rotation hζ]
  have hfun : (fun z : ℂ ↦ (1 - z)⁻¹ • (u - F (ζ * z))) =
      fun z ↦ ζ • ((ζ - ζ * z)⁻¹ • (u - F (ζ * z))) := by
    funext z
    rw [smul_smul, show ζ - ζ * z = ζ * (1 - z) by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hζ0, one_mul]
  refine ⟨fun hL ↦ hfun ▸ fun M hM ↦ (tendsto_const_nhds (x := ζ)).smul (hL M hM), fun hL M hM ↦ ?_⟩
  rw [hfun] at hL
  simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hζ0] using
    (tendsto_const_nhds (x := ζ⁻¹)).smul (hL M hM)

/-- Chain rule for a vector-valued angular derivative followed by a Fréchet differentiable map. -/
theorem HasAngularDerivAtVec.comp_hasFDerivAt {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {F : ℂ → E} {g : E → E'} {L : E →L[ℂ] E'} {ζ : ℂ} {u d : E}
    (hF : HasAngularDerivAtVec F ζ u d) (hg : HasFDerivAt g L u) (hgu : ‖g u‖ = 1) :
    HasAngularDerivAtVec (g ∘ F) ζ (g u) (L d) := by
  refine ⟨hF.1, hgu, fun M hM ↦ ?_⟩
  have hlim := (L.continuous.tendsto d).comp (hF.2.2 M hM)
  have hrem : Tendsto (fun z ↦ (ζ - z)⁻¹ • (g u - g (F z)) - L ((ζ - z)⁻¹ • (u - F z)))
      (𝓝[Complex.stolzRegion ζ M] ζ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hpos : 0 < ‖d‖ + 1 := by positivity
    have hδ : 0 < ε / (‖d‖ + 1) := div_pos hε hpos
    have ho := (hg.isLittleO.comp_tendsto (hF.hasNontangentialLimitVec M hM)).bound hδ
    have hbd := (hF.2.2 M hM).norm.eventually (gt_mem_nhds (lt_add_one ‖d‖))
    filter_upwards [ho, hbd] with z hz_o hz_bd
    rw [dist_zero_right, show (ζ - z)⁻¹ • (g u - g (F z)) - L ((ζ - z)⁻¹ • (u - F z)) =
        -((ζ - z)⁻¹ • (g (F z) - g u - L (F z - u))) by
      simp only [map_smul, map_sub, smul_sub, neg_sub]; abel, norm_neg, norm_smul]
    calc ‖(ζ - z)⁻¹‖ * ‖g (F z) - g u - L (F z - u)‖
        ≤ ‖(ζ - z)⁻¹‖ * (ε / (‖d‖ + 1) * ‖F z - u‖) :=
          mul_le_mul_of_nonneg_left hz_o (norm_nonneg _)
      _ = ε / (‖d‖ + 1) * ‖(ζ - z)⁻¹ • (u - F z)‖ := by
          rw [norm_smul, norm_sub_rev (F z) u]; ring
      _ < ε / (‖d‖ + 1) * (‖d‖ + 1) := mul_lt_mul_of_pos_left hz_bd hδ
      _ = ε := div_mul_cancel₀ ε hpos.ne'
  simpa using hrem.add hlim

/-- Bridge between `HasAngularDerivAtVec` for `E = ℂ` and `Complex.HasAngularDerivAt`. -/
theorem hasAngularDerivAtVec_iff_complex {f : ℂ → ℂ} {ζ u d : ℂ} :
    HasAngularDerivAtVec f ζ u d ↔ Complex.HasAngularDerivAt f ζ u d := by
  simp only [hasAngularDerivAtVec_iff, Complex.hasAngularDerivAt_iff,
    hasNontangentialLimitVec_iff_complex, smul_eq_mul, inv_mul_eq_div]

/-- A complex derivative at `ζ` with `‖ζ‖ = 1` and `‖F ζ‖ = 1` yields an angular derivative. -/
theorem hasAngularDerivAtVec_of_hasDerivAt {F : ℂ → E} {ζ : ℂ} {d : E}
    (hF : HasDerivAt F d ζ) (hζ : ‖ζ‖ = 1) (hFζ : ‖F ζ‖ = 1) :
    HasAngularDerivAtVec F ζ (F ζ) d := by
  refine ⟨hζ, hFζ, fun M _ ↦ ?_⟩
  have hle : 𝓝[Complex.stolzRegion ζ M] ζ ≤ 𝓝[≠] ζ :=
    nhdsWithin_mono ζ fun z hz hzeq ↦
      (sub_ne_zero_of_norm_eq_one hζ (Complex.stolzRegion_subset_ball ζ M hz))
        (sub_eq_zero.mpr hzeq.symm)
  refine ((hasDerivAtFilter_iff_tendsto_slope.mp hF).mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  rw [slope_def_module, ← neg_sub ζ z, inv_neg, neg_smul, ← smul_neg, neg_sub]

end VectorAngularDeriv

/-- Inner-product projection of a vector-valued angular derivative to a scalar
angular derivative. -/
theorem HasAngularDerivAtVec.inner_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {F : ℂ → E} {ζ : ℂ} {u d v : E}
    (hF : HasAngularDerivAtVec F ζ u d) (hvu : ⟪v, u⟫_ℂ = 1) :
    Complex.HasAngularDerivAt (fun z ↦ ⟪v, F z⟫_ℂ) ζ 1 ⟪v, d⟫_ℂ :=
  hasAngularDerivAtVec_iff_complex.mp (by
    simpa [Function.comp_def, hvu] using
      hF.comp_hasFDerivAt (innerSL ℂ v).hasFDerivAt (by simp [hvu]))

/-! ### Section 2: Blaschke-Type Extremal Family `B_t` -/

section BlaschkeExtremal

/-- Blaschke-type extremal family `B_t` (`main.tex:93-95`):
`B_t(z) = z * (z + t) / (1 + t * z)` for `t ≠ 1`, and `B_1(z) = z`. -/
noncomputable def blaschkeExtremal (t : ℝ) (z : ℂ) : ℂ :=
  if t = 1 then z else z * (z + (t : ℂ)) / (1 + (t : ℂ) * z)

/-- Defining formula for `blaschkeExtremal`. -/
theorem blaschkeExtremal_def (t : ℝ) (z : ℂ) :
    blaschkeExtremal t z = if t = 1 then z else z * (z + (t : ℂ)) / (1 + (t : ℂ) * z) := by rfl

/-- Evaluation of `blaschkeExtremal` at `t = 1`. -/
@[simp]
theorem blaschkeExtremal_one (z : ℂ) : blaschkeExtremal 1 z = z := by simp [blaschkeExtremal]

/-- Evaluation of `blaschkeExtremal` for `t ≠ 1`. -/
theorem blaschkeExtremal_of_ne_one {t : ℝ} (ht : t ≠ 1) (z : ℂ) :
    blaschkeExtremal t z = z * (z + (t : ℂ)) / (1 + (t : ℂ) * z) := by simp [blaschkeExtremal, ht]

/-- Evaluation of `blaschkeExtremal` at `z = 0`. -/
@[simp]
theorem blaschkeExtremal_zero (t : ℝ) : blaschkeExtremal t 0 = 0 := by
  by_cases ht : t = 1 <;> simp [blaschkeExtremal, ht]

/-- Evaluation of `blaschkeExtremal` at `z = 1` for `t ≥ 0`. -/
theorem blaschkeExtremal_apply_one {t : ℝ} (ht0 : 0 ≤ t) : blaschkeExtremal t 1 = 1 := by
  by_cases ht : t = 1
  · simp [ht]
  · rw [blaschkeExtremal_of_ne_one ht]
    have hden : (1 : ℂ) + (t : ℂ) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (show (0 : ℝ) < 1 + t by linarith).ne'
    simpa [one_mul, mul_one] using div_self hden

private lemma norm_sq_one_add_mul_sub_norm_sq_add (t : ℝ) (z : ℂ) :
    ‖(1 : ℂ) + (t : ℂ) * z‖ ^ 2 - ‖z + (t : ℂ)‖ ^ 2 = (1 - t ^ 2) * (1 - ‖z‖ ^ 2) := by
  have h1 := Complex.normSq_apply ((1 : ℂ) + (t : ℂ) * z)
  have h2 := Complex.normSq_apply (z + (t : ℂ))
  have hz := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq] at h1 h2 hz
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  nlinarith

private lemma one_add_mul_ne_zero_of_lt_one {t : ℝ} {z : ℂ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hz : ‖z‖ ≤ 1) : (1 : ℂ) + (t : ℂ) * z ≠ 0 := by
  intro h0
  have hlt : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]; nlinarith [norm_nonneg z]
  have hge := norm_sub_norm_le (1 : ℂ) (-(t : ℂ) * z)
  simp only [sub_neg_eq_add, neg_mul, norm_one, norm_neg, h0, norm_zero] at hge
  linarith

/-- For `0 ≤ t < 1`, `blaschkeExtremal t` is complex differentiable on `closedBall 0 1`. -/
theorem differentiableAt_blaschkeExtremal_of_lt_one {t : ℝ} {z : ℂ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (blaschkeExtremal t) z := by
  rw [show blaschkeExtremal t = fun w ↦ w * (w + (t : ℂ)) / (1 + (t : ℂ) * w) from
    funext (blaschkeExtremal_of_ne_one ht1.ne)]
  exact (differentiableAt_id.fun_mul
    (differentiableAt_id.fun_add (differentiableAt_const _))).fun_div
    ((differentiableAt_const _).fun_add ((differentiableAt_const _).fun_mul differentiableAt_id))
    (one_add_mul_ne_zero_of_lt_one ht0 ht1 hz)

/-- For `0 ≤ t ≤ 1`, `blaschkeExtremal t` is holomorphic on `ball (0 : ℂ) 1`. -/
theorem differentiableOn_blaschkeExtremal {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DifferentiableOn ℂ (blaschkeExtremal t) (ball (0 : ℂ) 1) := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · rw [show blaschkeExtremal 1 = id from funext blaschkeExtremal_one]; exact differentiableOn_id
  · exact fun z hz ↦ (differentiableAt_blaschkeExtremal_of_lt_one ht0 hlt
      (mem_ball_zero_iff.mp hz).le).differentiableWithinAt

/-- For `0 ≤ t ≤ 1`, `blaschkeExtremal t` maps `ball (0 : ℂ) 1` into `ball (0 : ℂ) 1`. -/
theorem mapsTo_ball_blaschkeExtremal {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    MapsTo (blaschkeExtremal t) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz; rw [mem_ball_zero_iff] at hz ⊢
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simpa using hz
  · rw [blaschkeExtremal_of_ne_one hlt.ne, norm_div, norm_mul, mul_div_assoc]
    have hden : 0 < ‖(1 : ℂ) + (t : ℂ) * z‖ :=
      norm_pos_iff.mpr (one_add_mul_ne_zero_of_lt_one ht0 hlt hz.le)
    have hpos : 0 < (1 - t ^ 2) * (1 - ‖z‖ ^ 2) :=
      mul_pos (by nlinarith) (by nlinarith [norm_nonneg z])
    have hlt_norm : ‖z + (t : ℂ)‖ < ‖(1 : ℂ) + (t : ℂ) * z‖ := by
      nlinarith [norm_sq_one_add_mul_sub_norm_sq_add t z, norm_nonneg (z + (t : ℂ))]
    calc ‖z‖ * (‖z + (t : ℂ)‖ / ‖(1 : ℂ) + (t : ℂ) * z‖)
        ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left ((div_lt_one hden).mpr hlt_norm).le (norm_nonneg z)
      _ < 1 := by simpa using hz

/-- For `0 ≤ t ≤ 1`, `blaschkeExtremal t` preserves the unit circle `‖ζ‖ = 1`. -/
theorem norm_blaschkeExtremal_eq_one_of_mem_sphere {t : ℝ} {ζ : ℂ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hζ : ‖ζ‖ = 1) : ‖blaschkeExtremal t ζ‖ = 1 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simpa using hζ
  · rw [blaschkeExtremal_of_ne_one hlt.ne, norm_div, norm_mul, hζ, one_mul]
    have hden : 0 < ‖(1 : ℂ) + (t : ℂ) * ζ‖ :=
      norm_pos_iff.mpr (one_add_mul_ne_zero_of_lt_one ht0 hlt hζ.le)
    have heq : ‖ζ + (t : ℂ)‖ = ‖(1 : ℂ) + (t : ℂ) * ζ‖ := by
      have hdiff := norm_sq_one_add_mul_sub_norm_sq_add t ζ; rw [hζ] at hdiff
      nlinarith [norm_nonneg (ζ + (t : ℂ))]
    rw [heq, div_self hden.ne']

/-- For `0 ≤ t ≤ 1`, `blaschkeExtremal t` is continuous on `closedBall (0 : ℂ) 1`. -/
theorem continuousOn_closedBall_blaschkeExtremal {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ContinuousOn (blaschkeExtremal t) (closedBall (0 : ℂ) 1) := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · rw [show blaschkeExtremal 1 = id from funext blaschkeExtremal_one]; exact continuousOn_id
  · exact fun z hz ↦ (differentiableAt_blaschkeExtremal_of_lt_one ht0 hlt
      (mem_closedBall_zero_iff.mp hz)).continuousAt.continuousWithinAt

/-- Complex derivative of `blaschkeExtremal t` at `0` equals `t`. -/
theorem hasDerivAt_blaschkeExtremal_zero (t : ℝ) :
    HasDerivAt (blaschkeExtremal t) (t : ℂ) 0 := by
  by_cases ht : t = 1
  · subst ht; simpa [show blaschkeExtremal 1 = id from funext blaschkeExtremal_one] using
      hasDerivAt_id (0 : ℂ)
  · rw [show blaschkeExtremal t = fun z ↦ z * (z + (t : ℂ)) / (1 + (t : ℂ) * z) from
      funext (blaschkeExtremal_of_ne_one ht)]
    have hnum : HasDerivAt (fun z : ℂ ↦ z * (z + (t : ℂ))) (t : ℂ) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul
        ((hasDerivAt_id' (0 : ℂ)).fun_add (hasDerivAt_const 0 (t : ℂ)))
    have hden : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) + (t : ℂ) * z) (t : ℂ) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add
        ((hasDerivAt_const (0 : ℂ) (t : ℂ)).fun_mul (hasDerivAt_id' (0 : ℂ)))
    simpa using hnum.fun_div hden (by norm_num)

/-- Complex derivative of `blaschkeExtremal t` at `1` equals `2 / (1 + t)` for `t ≥ 0`. -/
theorem hasDerivAt_blaschkeExtremal_one {t : ℝ} (ht0 : 0 ≤ t) :
    HasDerivAt (blaschkeExtremal t) ((2 / (1 + t) : ℝ) : ℂ) 1 := by
  by_cases ht : t = 1
  · subst ht
    simpa [show blaschkeExtremal 1 = id from funext blaschkeExtremal_one,
      show ((2 / (1 + (1 : ℝ)) : ℝ) : ℂ) = 1 by norm_num] using hasDerivAt_id (1 : ℂ)
  · rw [show blaschkeExtremal t = fun z ↦ z * (z + (t : ℂ)) / (1 + (t : ℂ) * z) from
      funext (blaschkeExtremal_of_ne_one ht)]
    have hnum : HasDerivAt (fun z : ℂ ↦ z * (z + (t : ℂ))) (2 + (t : ℂ)) 1 := by
      convert (hasDerivAt_id' (1 : ℂ)).fun_mul
        ((hasDerivAt_id' (1 : ℂ)).fun_add (hasDerivAt_const 1 (t : ℂ))) using 1; ring
    have hden : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) + (t : ℂ) * z) (t : ℂ) 1 := by
      simpa using (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_add
        ((hasDerivAt_const (1 : ℂ) (t : ℂ)).fun_mul (hasDerivAt_id' (1 : ℂ)))
    have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (show (0 : ℝ) < 1 + t by linarith).ne'
    convert hnum.fun_div hden (by simpa using h1t) using 1
    push_cast; field_simp [h1t]; ring

end BlaschkeExtremal

/-! ### Section 3: Standard Ball Automorphism `φ_a` on `EuclideanSpace ℂ (Fin m)` -/

section BallAutomorphism

variable {m : ℕ}

private lemma inner_self_complex (x : EuclideanSpace ℂ (Fin m)) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [Complex.ofReal_pow]

private lemma starProj_apply (a w : EuclideanSpace ℂ (Fin m)) :
    (ℂ ∙ a).starProjection w = (⟪a, w⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := by
  rw [Submodule.starProjection_singleton]; push_cast; rfl

private lemma starProj_orth_apply (a w : EuclideanSpace ℂ (Fin m)) :
    (ℂ ∙ a)ᗮ.starProjection w = w - (ℂ ∙ a).starProjection w := by
  rw [Submodule.starProjection_orthogonal]; rfl

private lemma inner_self_starProj_orth (a w : EuclideanSpace ℂ (Fin m)) :
    ⟪a, (ℂ ∙ a)ᗮ.starProjection w⟫_ℂ = 0 := by
  rw [starProj_orth_apply, inner_sub_right, starProj_apply]
  by_cases ha : a = 0
  · simp [ha]
  · rw [inner_smul_right, inner_self_complex,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))),
      sub_self]

private lemma inner_starProj_orth (a v w : EuclideanSpace ℂ (Fin m)) :
    ⟪(ℂ ∙ a).starProjection v, (ℂ ∙ a)ᗮ.starProjection w⟫_ℂ = 0 := by
  rw [starProj_apply, inner_smul_left, inner_self_starProj_orth, mul_zero]

private lemma norm_sq_eq_starProj_sq_add_orth_sq (a w : EuclideanSpace ℂ (Fin m)) :
    ‖w‖ ^ 2 = ‖(ℂ ∙ a).starProjection w‖ ^ 2 + ‖(ℂ ∙ a)ᗮ.starProjection w‖ ^ 2 := by
  have hsum : (ℂ ∙ a).starProjection w + (ℂ ∙ a)ᗮ.starProjection w = w := by
    rw [starProj_orth_apply, add_sub_cancel]
  simpa [pow_two, hsum] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    ((ℂ ∙ a).starProjection w) ((ℂ ∙ a)ᗮ.starProjection w) (inner_starProj_orth a w w)

private lemma norm_sq_smul_starProj_add_smul_orth (a w : EuclideanSpace ℂ (Fin m)) (c₁ c₂ : ℂ) :
    ‖c₁ • (ℂ ∙ a).starProjection w + c₂ • (ℂ ∙ a)ᗮ.starProjection w‖ ^ 2 =
      ‖c₁‖ ^ 2 * ‖(ℂ ∙ a).starProjection w‖ ^ 2 +
        ‖c₂‖ ^ 2 * ‖(ℂ ∙ a)ᗮ.starProjection w‖ ^ 2 := by
  have horth : ⟪c₁ • (ℂ ∙ a).starProjection w, c₂ • (ℂ ∙ a)ᗮ.starProjection w⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_starProj_orth, mul_zero, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simp only [norm_smul] at h; nlinarith [h]

private lemma one_sub_norm_le_norm_one_sub_inner {a w : EuclideanSpace ℂ (Fin m)} (hw : ‖w‖ ≤ 1) :
    1 - ‖a‖ ≤ ‖(1 : ℂ) - ⟪a, w⟫_ℂ‖ := by
  have hcs : ‖⟪a, w⟫_ℂ‖ ≤ ‖a‖ :=
    (norm_inner_le_norm a w).trans (mul_le_of_le_one_right (norm_nonneg a) hw)
  have hrev := norm_sub_norm_le (1 : ℂ) ⟪a, w⟫_ℂ
  simp only [norm_one] at hrev; linarith

/-- Action of `Complex.unitBallMobius ((r : ℂ) • u)` along the complex line `ℂ u`
(`main.tex:480-487, 549-553`). -/
theorem unitBallMobius_smul_unit {u : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ = 1) (r : ℝ) (c : ℂ) :
    Complex.unitBallMobius ((r : ℂ) • u) (c • u) = (((r : ℂ) - c) / (1 - (r : ℂ) * c)) • u := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have ha : (r : ℂ) • u ≠ 0 := fun h0 ↦ hr <| by
      have : ‖(r : ℂ) • u‖ = 0 := by simp [h0]
      simpa [norm_smul, hu] using this
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_complex, hu]; norm_num
    have hinn : ⟪(r : ℂ) • u, c • u⟫_ℂ = (r : ℂ) * c := by
      rw [inner_smul_left, inner_smul_right, huu, mul_one, Complex.conj_ofReal]
    have hnorm : (‖(r : ℂ) • u‖ : ℂ) ^ 2 = (r : ℂ) ^ 2 := by
      rw [norm_smul, Complex.norm_real, hu, mul_one, ← Complex.ofReal_pow, Real.norm_eq_abs,
        sq_abs, Complex.ofReal_pow]
    have hP : ((r : ℂ) * c / (‖(r : ℂ) • u‖ : ℂ) ^ 2) • ((r : ℂ) • u) = c • u := by
      rw [hnorm, smul_smul]; congr 1; field_simp [hrC]
    rw [Complex.unitBallMobius_of_ne_zero ha, hinn, hP, sub_self, smul_zero, sub_zero,
      ← sub_smul, smul_smul, inv_mul_eq_div]

private noncomputable def mobiusDerivCLM (a w : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (1 - ⟪a, w⟫_ℂ)⁻¹ •
    (-(ℂ ∙ a).starProjection - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection +
      (innerSL ℂ a).smulRight (Complex.unitBallMobius a w))

private lemma mobiusDerivCLM_apply (a w v : EuclideanSpace ℂ (Fin m)) :
    mobiusDerivCLM a w v =
      (1 - ⟪a, w⟫_ℂ)⁻¹ •
        (-(ℂ ∙ a).starProjection v -
          (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection v +
          ⟪a, v⟫_ℂ • Complex.unitBallMobius a w) := by
  simp [mobiusDerivCLM]

private lemma hasFDerivAt_unitBallMobius_clm {a w : EuclideanSpace ℂ (Fin m)}
    (hden : (1 : ℂ) - ⟪a, w⟫_ℂ ≠ 0) :
    HasFDerivAt (Complex.unitBallMobius a) (mobiusDerivCLM a w) w := by
  by_cases ha : a = 0
  · subst ha
    have h0 : mobiusDerivCLM (0 : EuclideanSpace ℂ (Fin m)) w =
        -ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) :=
      ContinuousLinearMap.ext fun v ↦ by
        simp [mobiusDerivCLM_apply, Submodule.starProjection_top]
    rw [show Complex.unitBallMobius (0 : EuclideanSpace ℂ (Fin m)) = fun x ↦ -x from
        funext Complex.unitBallMobius_zero_left, h0]
    exact (hasFDerivAt_id w).neg
  · set L : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
      -(ℂ ∙ a).starProjection - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection
    have hfun : Complex.unitBallMobius a = fun x ↦ (1 - ⟪a, x⟫_ℂ)⁻¹ • (a + L x) :=
      funext fun x ↦ by
        rw [Complex.unitBallMobius_of_ne_zero ha]
        simp only [L, FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_smul, Pi.sub_apply,
          Pi.neg_apply, Pi.smul_apply, starProj_orth_apply, starProj_apply, Complex.ofReal_pow]
        abel_nf
    rw [hfun]
    have hc1 : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin m) ↦ (1 : ℂ) - ⟪a, x⟫_ℂ)
        (-(innerSL ℂ a)) w := by
      simpa using (hasFDerivAt_const (1 : ℂ) w).fun_sub (innerSL ℂ a).hasFDerivAt
    have hc : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin m) ↦ (1 - ⟪a, x⟫_ℂ)⁻¹)
        (((1 - ⟪a, w⟫_ℂ) ^ 2)⁻¹ • innerSL ℂ a) w := by
      simpa [Function.comp_def] using (hasDerivAt_inv hden).comp_hasFDerivAt w hc1
    have hN : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin m) ↦ a + L x) L w := by
      simpa using (hasFDerivAt_const a w).fun_add L.hasFDerivAt
    convert hc.smul hN using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hbw : Complex.unitBallMobius a w = (1 - ⟪a, w⟫_ℂ)⁻¹ • (a + L w) := by rw [hfun]
    simp only [mobiusDerivCLM_apply, hbw, L, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
      FunLike.coe_neg, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.neg_apply]
    rw [smul_add, smul_smul, smul_smul]
    congr 1; congr 1
    rw [smul_eq_mul, ← inv_pow]; ring

/-- Explicit Fréchet derivative `D φ_a(w)` (`eq:dphi-formula`, `main.tex:326`) of
`Complex.unitBallMobius a` whenever `1 - ⟪a, w⟫_ℂ ≠ 0`. -/
theorem hasFDerivAt_unitBallMobius {a w : EuclideanSpace ℂ (Fin m)}
    (hden : (1 : ℂ) - ⟪a, w⟫_ℂ ≠ 0) :
    HasFDerivAt (Complex.unitBallMobius a)
      ((1 - ⟪a, w⟫_ℂ)⁻¹ •
        (-(ℂ ∙ a).starProjection - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection +
          (innerSL ℂ a).smulRight (Complex.unitBallMobius a w))) w :=
  hasFDerivAt_unitBallMobius_clm hden

/-- Evaluation of `fderiv ℂ (Complex.unitBallMobius a) w v` (`eq:dphi-formula`, `main.tex:326`)
whenever `1 - ⟪a, w⟫_ℂ ≠ 0`. -/
theorem fderiv_unitBallMobius_apply {a w : EuclideanSpace ℂ (Fin m)}
    (hden : (1 : ℂ) - ⟪a, w⟫_ℂ ≠ 0) (v : EuclideanSpace ℂ (Fin m)) :
    fderiv ℂ (Complex.unitBallMobius a) w v =
      (1 - ⟪a, w⟫_ℂ)⁻¹ •
        (-(ℂ ∙ a).starProjection v -
          (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection v +
          ⟪a, v⟫_ℂ • Complex.unitBallMobius a w) := by
  rw [(hasFDerivAt_unitBallMobius hden).fderiv]
  simp

/-! #### Lemma `lem:automorphism-derivatives` (`main.tex:304-321`) -/

private lemma norm_neg_starProj_sub_sqrt_orth_le {a : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) (v : EuclideanSpace ℂ (Fin m)) :
    ‖-(ℂ ∙ a).starProjection v - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection v‖ ≤
      ‖v‖ := by
  have hs2 : Real.sqrt (1 - ‖a‖ ^ 2) ^ 2 = 1 - ‖a‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg a])
  have hsq :
      ‖-(ℂ ∙ a).starProjection v -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [show -(ℂ ∙ a).starProjection v -
          (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection v =
          (-1 : ℂ) • (ℂ ∙ a).starProjection v +
            (-(Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) • (ℂ ∙ a)ᗮ.starProjection v by
        rw [sub_eq_add_neg, neg_one_smul, neg_smul],
      norm_sq_smul_starProj_add_smul_orth, norm_neg, norm_one, one_pow, one_mul,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hs2,
      norm_sq_eq_starProj_sq_add_orth_sq a v]
    nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖(ℂ ∙ a)ᗮ.starProjection v‖]
  nlinarith [norm_nonneg (-(ℂ ∙ a).starProjection v -
    (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection v), norm_nonneg v]

private lemma exists_unit_ortho_vector (hm : 2 ≤ m) (a : EuclideanSpace ℂ (Fin m)) :
    ∃ u : EuclideanSpace ℂ (Fin m), ‖u‖ = 1 ∧ ⟪a, u⟫_ℂ = 0 := by
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single i0 (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single i1 (1 : ℂ)
  have he0 : ⟪a, e0⟫_ℂ = star (a i0) := by simp [e0, EuclideanSpace.inner_single_right]
  have he1 : ⟪a, e1⟫_ℂ = star (a i1) := by simp [e1, EuclideanSpace.inner_single_right]
  by_cases ha0 : a i0 = 0
  · exact ⟨e0, by simp [e0], by simp [he0, ha0]⟩
  · let w : EuclideanSpace ℂ (Fin m) := star (a i1) • e0 - star (a i0) • e1
    have hw_orth : ⟪a, w⟫_ℂ = 0 := by
      simp [w, inner_sub_right, inner_smul_right, he0, he1, mul_comm]
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hcoord : w i1 = 0 := by simp [h0]
      simp [w, e0, e1, hne.symm, ha0] at hcoord
    refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, by rw [inner_smul_right, hw_orth, mul_zero]⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]

/-- `lem:automorphism-derivatives` (`eq:derivative-at-a`, `main.tex:307`):
for `1 ≤ m` and `‖a‖ < 1`, `‖D φ_a(a)‖ = (1 - ‖a‖²)⁻¹`. -/
theorem norm_fderiv_unitBallMobius_self (hm : 1 ≤ m) {a : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) :
    ‖fderiv ℂ (Complex.unitBallMobius a) a‖ = (1 - ‖a‖ ^ 2)⁻¹ := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hden : (1 : ℂ) - ⟪a, a⟫_ℂ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [(hasFDerivAt_unitBallMobius_clm
    (by rw [hden]; exact Complex.ofReal_ne_zero.mpr h1a.ne')).fderiv]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [mobiusDerivCLM_apply, Complex.unitBallMobius_self, smul_zero, add_zero, norm_smul, hden,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg h1a.le]
    exact mul_le_mul_of_nonneg_left (norm_neg_starProj_sub_sqrt_orth_le ha v)
      (inv_nonneg.mpr h1a.le)
  · by_cases ha0 : a = 0
    · subst ha0
      have h0 : mobiusDerivCLM (0 : EuclideanSpace ℂ (Fin m)) 0 =
          -ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) :=
        ContinuousLinearMap.ext fun v ↦ by
          simp [mobiusDerivCLM_apply, Submodule.starProjection_top]
      simpa [h0] using (mobiusDerivCLM (0 : EuclideanSpace ℂ (Fin m)) 0).le_opNorm
        (EuclideanSpace.single ⟨0, hm⟩ (1 : ℂ))
    · have hle := (mobiusDerivCLM a a).le_opNorm a
      have ha_proj : (ℂ ∙ a).starProjection a = a := by
        rw [starProj_apply, inner_self_complex,
          div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0))),
          one_smul]
      have ha_orth : (ℂ ∙ a)ᗮ.starProjection a = 0 := by
        rw [starProj_orth_apply, ha_proj, sub_self]
      rw [mobiusDerivCLM_apply, Complex.unitBallMobius_self, smul_zero, add_zero, ha_proj,
        ha_orth, smul_zero, sub_zero, norm_smul, hden, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg h1a.le, norm_neg] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr ha0)

private lemma mobiusDerivCLM_zero_apply (a v : EuclideanSpace ℂ (Fin m)) :
    mobiusDerivCLM a 0 v =
      -((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • (ℂ ∙ a).starProjection v -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ℂ ∙ a)ᗮ.starProjection v := by
  rw [mobiusDerivCLM_apply, inner_zero_right, sub_zero, inv_one, one_smul,
    Complex.unitBallMobius_zero_right]
  have hinner : ⟪a, v⟫_ℂ • a = ((‖a‖ ^ 2 : ℝ) : ℂ) • (ℂ ∙ a).starProjection v := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [starProj_apply, smul_smul,
        mul_div_cancel₀ _ (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]
  rw [hinner]; push_cast; rw [neg_smul, sub_smul, one_smul]; abel

/-- `lem:automorphism-derivatives` (`eq:derivative-at-zero`, `main.tex:311`):
for `‖a‖ < 1`, `‖D φ_a(0)‖ ≤ √(1 - ‖a‖²)`. -/
theorem norm_fderiv_unitBallMobius_zero_le {a : EuclideanSpace ℂ (Fin m)} (ha : ‖a‖ < 1) :
    ‖fderiv ℂ (Complex.unitBallMobius a) 0‖ ≤ Real.sqrt (1 - ‖a‖ ^ 2) := by
  rw [(hasFDerivAt_unitBallMobius_clm (by simp)).fderiv]
  have h1a : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hs2 : Real.sqrt (1 - ‖a‖ ^ 2) ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt h1a
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq : ‖mobiusDerivCLM a 0 v‖ ^ 2 ≤ (Real.sqrt (1 - ‖a‖ ^ 2) * ‖v‖) ^ 2 := by
    rw [show mobiusDerivCLM a 0 v =
          (-((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) • (ℂ ∙ a).starProjection v +
            (-(Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) • (ℂ ∙ a)ᗮ.starProjection v by
        rw [mobiusDerivCLM_zero_apply, sub_eq_add_neg, neg_smul, neg_smul],
      norm_sq_smul_starProj_add_smul_orth, norm_neg, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg h1a, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, hs2, norm_sq_eq_starProj_sq_add_orth_sq a v]
    have hle1 : (1 - ‖a‖ ^ 2) ^ 2 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [sq_nonneg ‖a‖]
    have hmul := mul_le_mul_of_nonneg_right hle1 (sq_nonneg ‖(ℂ ∙ a).starProjection v‖)
    linarith
  nlinarith [norm_nonneg (mobiusDerivCLM a 0 v),
    mul_nonneg (Real.sqrt_nonneg (1 - ‖a‖ ^ 2)) (norm_nonneg v)]

/-- `lem:automorphism-derivatives` (`main.tex:313`):
for `2 ≤ m` and `‖a‖ < 1`, `‖D φ_a(0)‖ = √(1 - ‖a‖²)`. -/
theorem norm_fderiv_unitBallMobius_zero_eq_of_two_le (hm : 2 ≤ m) {a : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) :
    ‖fderiv ℂ (Complex.unitBallMobius a) 0‖ = Real.sqrt (1 - ‖a‖ ^ 2) := by
  apply le_antisymm (norm_fderiv_unitBallMobius_zero_le ha)
  rw [(hasFDerivAt_unitBallMobius_clm (by simp)).fderiv]
  obtain ⟨u, hu, horth⟩ := exists_unit_ortho_vector hm a
  have hPu : (ℂ ∙ a).starProjection u = 0 := by rw [starProj_apply, horth, zero_div, zero_smul]
  have hQu : (ℂ ∙ a)ᗮ.starProjection u = u := by rw [starProj_orth_apply, hPu, sub_zero]
  have hle := (mobiusDerivCLM a 0).le_opNorm u
  rw [mobiusDerivCLM_zero_apply, hPu, hQu, smul_zero, zero_sub, norm_neg,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu, mul_one,
    mul_one] at hle
  exact hle

/-- `lem:automorphism-derivatives` (`main.tex:315`):
for `m = 1` and `‖a‖ < 1`, `‖D φ_a(0)‖ = 1 - ‖a‖²`. -/
theorem norm_fderiv_unitBallMobius_zero_eq_of_eq_one (hm : m = 1) {a : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) :
    ‖fderiv ℂ (Complex.unitBallMobius a) 0‖ = 1 - ‖a‖ ^ 2 := by
  subst hm; rw [(hasFDerivAt_unitBallMobius_clm (by simp)).fderiv]
  have h1a : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : mobiusDerivCLM (0 : EuclideanSpace ℂ (Fin 1)) 0 =
        -ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1)) :=
      ContinuousLinearMap.ext fun v ↦ by
        simp [mobiusDerivCLM_apply, Submodule.starProjection_top]
    simp [h0]
  · have ha_proj : (ℂ ∙ a).starProjection a = a := by
      rw [starProj_apply, inner_self_complex,
        div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0))),
        one_smul]
    have ha_orth : (ℂ ∙ a)ᗮ.starProjection a = 0 := by rw [starProj_orth_apply, ha_proj, sub_self]
    have hQ0 : ∀ v : EuclideanSpace ℂ (Fin 1), (ℂ ∙ a)ᗮ.starProjection v = 0 := fun v ↦ by
      have ha_c : a 0 ≠ 0 := fun h0 ↦ ha0 (by ext i; fin_cases i; exact h0)
      rw [show v = (v 0 / a 0) • a by ext i; fin_cases i; simp [div_mul_cancel₀ _ ha_c],
        map_smul, ha_orth, smul_zero]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ h1a fun v ↦ ?_
      have hP : (ℂ ∙ a).starProjection v = v := by
        have := congrArg (v - ·) (hQ0 v)
        rw [starProj_orth_apply, sub_sub_cancel, sub_zero] at this; exact this
      rw [mobiusDerivCLM_zero_apply, hP, hQ0 v, smul_zero, sub_zero, norm_smul, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg h1a]
    · have hle := (mobiusDerivCLM a 0).le_opNorm a
      rw [mobiusDerivCLM_zero_apply, ha_proj, ha_orth, smul_zero, sub_zero,
        norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1a] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr ha0)

private lemma norm_mobiusDerivCLM_le_div {a w : EuclideanSpace ℂ (Fin m)} (ha : ‖a‖ < 1)
    (hw : ‖w‖ ≤ 1) :
    ‖mobiusDerivCLM a w‖ ≤ (1 + ‖a‖) / ‖(1 : ℂ) - ⟪a, w⟫_ℂ‖ := by
  have ha_ball : a ∈ ball (0 : EuclideanSpace ℂ (Fin m)) 1 := mem_ball_zero_iff.mpr ha
  have hw_cl : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin m)) 1 := mem_closedBall_zero_iff.mpr hw
  have hden_pos : 0 < ‖(1 : ℂ) - ⟪a, w⟫_ℂ‖ :=
    norm_pos_iff.mpr (PaperLib.Complex.one_sub_inner_ne_zero_of_mem_ball_closedBall ha_ball hw_cl)
  have hbw : ‖Complex.unitBallMobius a w‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (PaperLib.Complex.mapsTo_closedBall_unitBallMobius ha_ball hw_cl)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [mobiusDerivCLM_apply, norm_smul, norm_inv]
  have h2 : ‖⟪a, v⟫_ℂ • Complex.unitBallMobius a w‖ ≤ ‖a‖ * ‖v‖ := by
    rw [norm_smul]
    exact (mul_le_mul (norm_inner_le_norm a v) hbw (norm_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have hnum := (norm_add_le _ _).trans
    (add_le_add (norm_neg_starProj_sub_sqrt_orth_le ha v) h2)
  calc ‖(1 : ℂ) - ⟪a, w⟫_ℂ‖⁻¹ * _
      ≤ ‖(1 : ℂ) - ⟪a, w⟫_ℂ‖⁻¹ * (‖v‖ + ‖a‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hden_pos.le)
    _ = (1 + ‖a‖) / ‖(1 : ℂ) - ⟪a, w⟫_ℂ‖ * ‖v‖ := by ring

/-- `lem:automorphism-derivatives` (`eq:global-derivative-bound`, `main.tex:319`):
for `‖a‖ < 1` and `w ∈ closedBall 0 1`, `‖D φ_a(w)‖ ≤ (1 + ‖a‖) / (1 - ‖a‖)`. -/
theorem norm_fderiv_unitBallMobius_le {a w : EuclideanSpace ℂ (Fin m)} (ha : ‖a‖ < 1)
    (hw : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin m)) 1) :
    ‖fderiv ℂ (Complex.unitBallMobius a) w‖ ≤ (1 + ‖a‖) / (1 - ‖a‖) := by
  have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have hden :=
    PaperLib.Complex.one_sub_inner_ne_zero_of_mem_ball_closedBall (mem_ball_zero_iff.mpr ha) hw
  rw [(hasFDerivAt_unitBallMobius_clm hden).fderiv]
  exact (norm_mobiusDerivCLM_le_div ha hw').trans
    (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ha)
      (one_sub_norm_le_norm_one_sub_inner hw'))

/-- Boundary derivative alignment (`main.tex:458-473`): if `‖a‖ < 1`, `‖u‖ = 1`, and
`‖D φ_a(u)‖ = (1 + ‖a‖) / (1 - ‖a‖)`, then `a = ‖a‖ • u`. -/
theorem eq_norm_smul_of_norm_fderiv_unitBallMobius_eq {a u : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) (hu : ‖u‖ = 1)
    (heq : ‖fderiv ℂ (Complex.unitBallMobius a) u‖ = (1 + ‖a‖) / (1 - ‖a‖)) :
    a = (‖a‖ : ℂ) • u := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hden_ne : (1 : ℂ) - ⟪a, u⟫_ℂ ≠ 0 :=
      PaperLib.Complex.one_sub_inner_ne_zero_of_mem_ball_closedBall (mem_ball_zero_iff.mpr ha)
        (mem_closedBall_zero_iff.mpr hu.le)
    rw [(hasFDerivAt_unitBallMobius_clm hden_ne).fderiv] at heq
    have hle1 := norm_mobiusDerivCLM_le_div ha hu.le; rw [heq] at hle1
    have hden_eq : ‖(1 : ℂ) - ⟪a, u⟫_ℂ‖ = 1 - ‖a‖ := by
      refine le_antisymm ?_ (one_sub_norm_le_norm_one_sub_inner hu.le)
      rw [div_le_div_iff₀ (sub_pos.mpr ha) (norm_pos_iff.mpr hden_ne)] at hle1
      nlinarith [norm_nonneg a]
    set z : ℂ := ⟪a, u⟫_ℂ
    have hz_le : ‖z‖ ≤ ‖a‖ := by simpa [hu] using norm_inner_le_norm a u
    have hsq : ‖(1 : ℂ) - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
      have h := @norm_sub_sq ℂ _ _ _ _ (1 : ℂ) z
      simp only [norm_one, RCLike.inner_apply, map_one, mul_one, RCLike.re_to_complex] at h
      nlinarith [h]
    have hident : 2 * (‖z‖ - z.re) + (‖a‖ - ‖z‖) * (2 - (‖a‖ + ‖z‖)) = 0 := by
      have hsq' : ‖(1 : ℂ) - z‖ ^ 2 = (1 - ‖a‖) ^ 2 := by rw [hden_eq]
      nlinarith [hsq, hsq']
    have hz_norm : ‖z‖ = ‖a‖ := by nlinarith [Complex.re_le_norm z]
    have hz_re : z.re = ‖a‖ := by nlinarith [Complex.re_le_norm z]
    have hz_im : z.im = 0 := by
      have h := Complex.normSq_apply z; rw [Complex.normSq_eq_norm_sq] at h
      nlinarith [sq_nonneg z.im]
    have hz_eq : z = (‖a‖ : ℂ) := Complex.ext (by simpa using hz_re) (by simpa using hz_im)
    have hdiff_sq : ‖a - (‖a‖ : ℂ) • u‖ ^ 2 = 0 := by
      have h := @norm_sub_sq ℂ _ _ _ _ a ((‖a‖ : ℂ) • u)
      simp only [inner_smul_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg a), hu, mul_one, RCLike.re_to_complex] at h
      have hre : ((‖a‖ : ℂ) * z).re = ‖a‖ ^ 2 := by rw [hz_eq]; simp [sq]
      nlinarith [h, hre]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- Directional variant of `eq_norm_smul_of_norm_fderiv_unitBallMobius_eq`. -/
theorem eq_norm_smul_of_norm_fderiv_unitBallMobius_apply_eq {a u d : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) (hu : ‖u‖ = 1) (hd : d ≠ 0)
    (heq : ‖fderiv ℂ (Complex.unitBallMobius a) u d‖ = (1 + ‖a‖) / (1 - ‖a‖) * ‖d‖) :
    a = (‖a‖ : ℂ) • u := by
  have hge : (1 + ‖a‖) / (1 - ‖a‖) ≤ ‖fderiv ℂ (Complex.unitBallMobius a) u‖ := by
    have hop := (fderiv ℂ (Complex.unitBallMobius a) u).le_opNorm d; rw [heq] at hop
    exact le_of_mul_le_mul_right hop (norm_pos_iff.mpr hd)
  exact eq_norm_smul_of_norm_fderiv_unitBallMobius_eq ha hu
    (le_antisymm (norm_fderiv_unitBallMobius_le ha (mem_closedBall_zero_iff.mpr hu.le)) hge)

/-! #### Proposition `prop:exact-automorphism-norm` (`main.tex:352-370`) -/

private lemma opNorm_rankOne_sub_ortho (hm : 2 ≤ m) {e b : EuclideanSpace ℂ (Fin m)}
    (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) :
    let b_perp := (ℂ ∙ e)ᗮ.starProjection b
    ‖(innerSL ℂ e).smulRight b - (s : ℂ) • (ℂ ∙ e)ᗮ.starProjection‖ =
      Real.sqrt ((‖b‖ ^ 2 + s ^ 2 +
        Real.sqrt ((‖b‖ ^ 2 - s ^ 2) ^ 2 + 4 * s ^ 2 * ‖b_perp‖ ^ 2)) / 2) := by
  intro b_perp
  set T := (innerSL ℂ e).smulRight b - (s : ℂ) • (ℂ ∙ e)ᗮ.starProjection
  set A : ℝ := ‖b‖ ^ 2
  set B : ℝ := s ^ 2
  set C : ℝ := s * ‖b_perp‖
  set D : ℝ := Real.sqrt ((A - B) ^ 2 + 4 * C ^ 2)
  set lam : ℝ := (A + B + D) / 2
  have h4C : 4 * s ^ 2 * ‖b_perp‖ ^ 2 = 4 * C ^ 2 := by dsimp [C]; ring
  rw [h4C]
  have hD_sq : D ^ 2 = (A - B) ^ 2 + 4 * C ^ 2 := Real.sq_sqrt (by positivity)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hlamA : 0 ≤ lam - A := by dsimp [lam]; nlinarith [sq_nonneg C]
  have hlamB : 0 ≤ lam - B := by dsimp [lam]; nlinarith [sq_nonneg C]
  have hlam_nn : 0 ≤ lam := by linarith [sq_nonneg ‖b‖]
  have hprod : (lam - A) * (lam - B) = C ^ 2 := by dsimp [lam]; nlinarith [hD_sq]
  have hsqrt_prod : Real.sqrt (lam - A) * Real.sqrt (lam - B) = C := by
    rw [← Real.sqrt_mul hlamA, hprod, Real.sqrt_sq (by positivity)]
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  have hProj_e : ∀ v, (ℂ ∙ e).starProjection v = ⟪e, v⟫_ℂ • e := fun v ↦ by
    rw [starProj_apply, he]; simp
  have hnorm_v : ∀ v, ‖v‖ ^ 2 = ‖⟪e, v⟫_ℂ‖ ^ 2 + ‖(ℂ ∙ e)ᗮ.starProjection v‖ ^ 2 := fun v ↦ by
    rw [norm_sq_eq_starProj_sq_add_orth_sq e v, hProj_e, norm_smul, he, mul_one]
  have hT_sq : ∀ v, ‖T v‖ ^ 2 = A * ‖⟪e, v⟫_ℂ‖ ^ 2 -
      2 * (star ⟪e, v⟫_ℂ * (s : ℂ) * ⟪b_perp, (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ).re +
      B * ‖(ℂ ∙ e)ᗮ.starProjection v‖ ^ 2 := fun v ↦ by
    have hTv : T v = ⟪e, v⟫_ℂ • b - (s : ℂ) • (ℂ ∙ e)ᗮ.starProjection v := by
      simp only [T, FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, Pi.sub_apply, Pi.smul_apply]
    rw [hTv]
    have hsq := @norm_sub_sq ℂ _ _ _ _ (⟪e, v⟫_ℂ • b) ((s : ℂ) • (ℂ ∙ e)ᗮ.starProjection v)
    have hbu : ⟪b, (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ = ⟪b_perp, (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ := by
      conv_lhs => rw [← show (ℂ ∙ e).starProjection b + (ℂ ∙ e)ᗮ.starProjection b = b by
        rw [starProj_orth_apply, add_sub_cancel]]
      rw [inner_add_left, inner_starProj_orth, zero_add]
    have hinn : ⟪⟪e, v⟫_ℂ • b, (s : ℂ) • (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ =
        star ⟪e, v⟫_ℂ * (s : ℂ) * ⟪b_perp, (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ := by
      rw [inner_smul_left, inner_smul_right, hbu, Complex.star_def, mul_assoc]
    rw [hinn, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le,
      RCLike.re_to_complex] at hsq
    rw [hsq]; dsimp [A, B]; ring
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hre : -((star ⟪e, v⟫_ℂ * (s : ℂ) * ⟪b_perp, (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ).re) ≤
        C * ‖⟪e, v⟫_ℂ‖ * ‖(ℂ ∙ e)ᗮ.starProjection v‖ := by
      have h1 :
          -(star ⟪e, v⟫_ℂ * (s : ℂ) * ⟪b_perp, (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ).re ≤
            ‖star ⟪e, v⟫_ℂ * (s : ℂ) * ⟪b_perp, (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ‖ := by
        simpa using Complex.re_le_norm
          (-(star ⟪e, v⟫_ℂ * (s : ℂ) * ⟪b_perp, (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ))
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hs.le] at h1
      exact h1.trans <| (mul_le_mul_of_nonneg_left
        (norm_inner_le_norm (𝕜 := ℂ) b_perp ((ℂ ∙ e)ᗮ.starProjection v))
        (mul_nonneg (norm_nonneg ⟪e, v⟫_ℂ) hs.le)).trans_eq (by dsimp [C]; ring)
    have hquad : A * ‖⟪e, v⟫_ℂ‖ ^ 2 + 2 * C * ‖⟪e, v⟫_ℂ‖ * ‖(ℂ ∙ e)ᗮ.starProjection v‖ +
        B * ‖(ℂ ∙ e)ᗮ.starProjection v‖ ^ 2 ≤
          lam * (‖⟪e, v⟫_ℂ‖ ^ 2 + ‖(ℂ ∙ e)ᗮ.starProjection v‖ ^ 2) := by
      have hexp : (Real.sqrt (lam - A) * ‖⟪e, v⟫_ℂ‖ -
          Real.sqrt (lam - B) * ‖(ℂ ∙ e)ᗮ.starProjection v‖) ^ 2 =
          (lam - A) * ‖⟪e, v⟫_ℂ‖ ^ 2 - 2 * C * ‖⟪e, v⟫_ℂ‖ * ‖(ℂ ∙ e)ᗮ.starProjection v‖ +
            (lam - B) * ‖(ℂ ∙ e)ᗮ.starProjection v‖ ^ 2 := by
        calc _ = Real.sqrt (lam - A) ^ 2 * ‖⟪e, v⟫_ℂ‖ ^ 2 -
              2 * (Real.sqrt (lam - A) * Real.sqrt (lam - B)) *
                ‖⟪e, v⟫_ℂ‖ * ‖(ℂ ∙ e)ᗮ.starProjection v‖ +
              Real.sqrt (lam - B) ^ 2 * ‖(ℂ ∙ e)ᗮ.starProjection v‖ ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hlamA, Real.sq_sqrt hlamB, hsqrt_prod]
      linarith [sq_nonneg (Real.sqrt (lam - A) * ‖⟪e, v⟫_ℂ‖ -
        Real.sqrt (lam - B) * ‖(ℂ ∙ e)ᗮ.starProjection v‖)]
    have hTv2 : ‖T v‖ ^ 2 ≤ (Real.sqrt lam * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlam_nn, hnorm_v v]; linarith [hT_sq v, hre, hquad]
    nlinarith [norm_nonneg (T v), mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg v)]
  · suffices ∃ v : EuclideanSpace ℂ (Fin m), v ≠ 0 ∧ ‖T v‖ ^ 2 = lam * ‖v‖ ^ 2 by
      obtain ⟨v, hv0, hv_eq⟩ := this
      have hTv : ‖T v‖ = Real.sqrt lam * ‖v‖ := by
        have hsq : ‖T v‖ ^ 2 = (Real.sqrt lam * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlam_nn, hv_eq]
        nlinarith [norm_nonneg (T v), mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg v)]
      exact le_of_mul_le_mul_right (hTv ▸ T.le_opNorm v) (norm_pos_iff.mpr hv0)
    by_cases hbp : b_perp = 0
    · have hlam_max : lam = max A B := by
        have hC0 : C = 0 := by simp [C, hbp]
        have hD_eq : D = |A - B| := by
          dsimp [D]; rw [hC0]; simp [Real.sqrt_sq_eq_abs]
        dsimp [lam]; rw [hD_eq]
        rcases le_total A B with hAB | hBA
        · rw [abs_of_nonpos (sub_nonpos.mpr hAB), max_eq_right hAB]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr hBA), max_eq_left hBA]; ring
      rcases le_total A B with hAB | hBA
      · obtain ⟨u, hu, horth⟩ := exists_unit_ortho_vector hm e
        have hQu : (ℂ ∙ e)ᗮ.starProjection u = u := by
          rw [starProj_orth_apply, hProj_e, horth, zero_smul, sub_zero]
        refine ⟨u, norm_ne_zero_iff.mp (by simp [hu]), ?_⟩
        rw [hT_sq u, horth, hQu, hu, hlam_max, max_eq_right hAB]; simp
      · have he_orth : (ℂ ∙ e)ᗮ.starProjection e = 0 := by
          rw [starProj_orth_apply, hProj_e, hee, one_smul, sub_self]
        refine ⟨e, norm_ne_zero_iff.mp (by simp [he]), ?_⟩
        rw [hT_sq e, hee, he_orth, he, hlam_max, max_eq_left hBA]; simp
    · have hbp_pos : 0 < ‖b_perp‖ := norm_pos_iff.mpr hbp
      have hC_pos : 0 < C := mul_pos hs hbp_pos
      set u0 : EuclideanSpace ℂ (Fin m) := ((‖b_perp‖⁻¹ : ℝ) : ℂ) • b_perp
      have hu0_norm : ‖u0‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hbp_pos.le),
          inv_mul_cancel₀ hbp_pos.ne']
      have hu0_e : ⟪e, u0⟫_ℂ = 0 := by rw [inner_smul_right, inner_self_starProj_orth, mul_zero]
      have hQu0 : (ℂ ∙ e)ᗮ.starProjection u0 = u0 := by
        rw [starProj_orth_apply, hProj_e, hu0_e, zero_smul, sub_zero]
      set x : ℝ := Real.sqrt (lam - B); set y : ℝ := Real.sqrt (lam - A)
      set v : EuclideanSpace ℂ (Fin m) := (x : ℂ) • e - (y : ℂ) • u0
      have hev : ⟪e, v⟫_ℂ = (x : ℂ) := by
        rw [inner_sub_right, inner_smul_right, inner_smul_right, hee, hu0_e, mul_one, mul_zero,
          sub_zero]
      have hQv : (ℂ ∙ e)ᗮ.starProjection v = -((y : ℂ) • u0) := by
        have he_orth : (ℂ ∙ e)ᗮ.starProjection e = 0 := by
          rw [starProj_orth_apply, hProj_e, hee, one_smul, sub_self]
        rw [show v = (x : ℂ) • e + (-(y : ℂ)) • u0 by simp [v, sub_eq_add_neg],
          map_add, map_smul, map_smul, he_orth, hQu0, smul_zero, zero_add, neg_smul]
      have hv_sq : ‖v‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [hnorm_v v, hev, hQv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          hu0_norm, mul_one]
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        have h0 : x ^ 2 + y ^ 2 = 0 := by rw [← hv_sq, hv0]; simp
        have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        exact hC_pos.ne (by rw [← hsqrt_prod, hx0, mul_zero])
      have hbp_Qv : ⟪b_perp, (ℂ ∙ e)ᗮ.starProjection v⟫_ℂ = -((y * ‖b_perp‖ : ℝ) : ℂ) := by
        rw [hQv, inner_neg_right, inner_smul_right, inner_smul_right, inner_self_complex]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hbp_pos.ne']
      refine ⟨v, hv_ne, ?_⟩
      rw [hT_sq v, hev, hbp_Qv, hQv, hv_sq, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_neg, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), hu0_norm, mul_one]
      have hre : (star (x : ℂ) * (s : ℂ) * -((y * ‖b_perp‖ : ℝ) : ℂ)).re = -(C * x * y) := by
        simp only [Complex.star_def, Complex.conj_ofReal, mul_neg, Complex.neg_re]
        have hmul : ((x : ℂ) * (s : ℂ) * ((y * ‖b_perp‖ : ℝ) : ℂ)).re = C * x * y := by
          norm_cast; dsimp [C]; ring
        linarith
      rw [hre]; nlinarith [Real.sq_sqrt hlamB, Real.sq_sqrt hlamA, hsqrt_prod]

/-- `prop:exact-automorphism-norm` (`eq:exact-automorphism-norm`, `main.tex:352-370`):
exact operator norm of `D φ_a(w)` for `2 ≤ m`, `a ∈ ball 0 1 \ {0}`, and `1 - ⟪a, w⟫_ℂ ≠ 0`. -/
theorem norm_fderiv_unitBallMobius_eq (hm : 2 ≤ m) {a w : EuclideanSpace ℂ (Fin m)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin m)) 1) (ha0 : a ≠ 0)
    (hden : (1 : ℂ) - ⟪a, w⟫_ℂ ≠ 0) :
    let r := ‖a‖
    let s := Real.sqrt (1 - r ^ 2)
    let e := ((r⁻¹ : ℝ) : ℂ) • a
    let b := -e + (r : ℂ) • Complex.unitBallMobius a w
    let b_perp := (ℂ ∙ e)ᗮ.starProjection b
    ‖fderiv ℂ (Complex.unitBallMobius a) w‖ =
      ‖(1 : ℂ) - ⟪a, w⟫_ℂ‖⁻¹ *
        Real.sqrt ((‖b‖ ^ 2 + s ^ 2 +
          Real.sqrt ((‖b‖ ^ 2 - s ^ 2) ^ 2 + 4 * s ^ 2 * ‖b_perp‖ ^ 2)) / 2) := by
  intro r s e b b_perp
  have ha' : r < 1 := mem_ball_zero_iff.mp ha
  have hr_pos : 0 < r := norm_pos_iff.mpr ha0
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      inv_mul_cancel₀ hr_pos.ne']
  have ha_eq : a = (r : ℂ) • e := by simp [e, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  have hProj_eq : ∀ v, (ℂ ∙ a).starProjection v = (ℂ ∙ e).starProjection v := fun v ↦ by
    rw [starProj_apply, starProj_apply, he_norm, ha_eq, inner_smul_left,
      Complex.conj_ofReal, smul_smul]
    congr 1
    have hnorm : ((‖(r : ℂ) • e‖ ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, he_norm, mul_one]
      push_cast; rfl
    rw [hnorm]; field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']; simp
  have hQ_eq : ∀ v, (ℂ ∙ a)ᗮ.starProjection v = (ℂ ∙ e)ᗮ.starProjection v := fun v ↦ by
    rw [starProj_orth_apply, starProj_orth_apply, hProj_eq]
  have hderiv_eq : mobiusDerivCLM a w =
      (1 - ⟪a, w⟫_ℂ)⁻¹ • ((innerSL ℂ e).smulRight b - (s : ℂ) • (ℂ ∙ e)ᗮ.starProjection) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [mobiusDerivCLM_apply, FunLike.coe_smul, FunLike.coe_sub,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.smul_apply, Pi.sub_apply]
    rw [hProj_eq, hQ_eq, starProj_apply, he_norm]
    congr 1
    have hinner : ⟪a, v⟫_ℂ = (r : ℂ) * ⟪e, v⟫_ℂ := by
      rw [ha_eq, inner_smul_left, Complex.conj_ofReal]
    rw [hinner, mul_comm (r : ℂ), mul_smul]
    simp only [b, one_pow, Complex.ofReal_one, div_one, smul_add, smul_neg]
    abel
  rw [(hasFDerivAt_unitBallMobius_clm hden).fderiv, hderiv_eq, norm_smul, norm_inv]
  exact congrArg (‖(1 : ℂ) - ⟪a, w⟫_ℂ‖⁻¹ * ·) (opNorm_rankOne_sub_ortho hm he_norm hs_pos)

/-- Special case of `prop:exact-automorphism-norm` at `w = a` (`main.tex:369`), deduced directly
from `norm_fderiv_unitBallMobius_eq`. -/
theorem norm_fderiv_unitBallMobius_self_of_exact (hm : 2 ≤ m) {a : EuclideanSpace ℂ (Fin m)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin m)) 1) (ha0 : a ≠ 0) :
    ‖fderiv ℂ (Complex.unitBallMobius a) a‖ = (1 - ‖a‖ ^ 2)⁻¹ := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hden : (1 : ℂ) - ⟪a, a⟫_ℂ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hex := norm_fderiv_unitBallMobius_eq hm ha ha0
    (by rw [hden]; exact Complex.ofReal_ne_zero.mpr h1a.ne')
  dsimp only at hex
  have hr_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let e : EuclideanSpace ℂ (Fin m) := ((‖a‖⁻¹ : ℝ) : ℂ) • a
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      inv_mul_cancel₀ hr_pos.ne']
  have hb_eq : -e + (‖a‖ : ℂ) • Complex.unitBallMobius a a = -e := by simp
  have hbp : (ℂ ∙ e)ᗮ.starProjection (-e + (‖a‖ : ℂ) • Complex.unitBallMobius a a) = 0 := by
    rw [hb_eq, map_neg, starProj_orth_apply, starProj_apply, inner_self_complex, he_norm,
      one_pow, Complex.ofReal_one, div_one, one_smul, sub_self, neg_zero]
  rw [hex, hden, Complex.norm_real, Real.norm_of_nonneg h1a.le, hbp, hb_eq, norm_neg, he_norm,
    norm_zero, one_pow, Real.sq_sqrt h1a.le, zero_pow two_ne_zero, mul_zero, add_zero,
    Real.sqrt_sq (by nlinarith : 0 ≤ 1 - (1 - ‖a‖ ^ 2)),
    show (1 + (1 - ‖a‖ ^ 2) + (1 - (1 - ‖a‖ ^ 2))) / 2 = 1 by ring, Real.sqrt_one, mul_one]

end BallAutomorphism

end Papers.arxiv_2509_09471
