module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Continuum `d`-Dimensional Euclidean Path-Integral Formulation on `ℝ^d`

Main declarations: `Rd`, `L2Rd`, `continuumCompositePowerOp`, `continuumActionB`,
`continuumSourcedActionB`, `hasFDerivAt_continuumActionB`, `continuum_classical_ward_identity`,
`l2RdBasis`, `whiteNoiseMeasure`, `whiteNoiseField`, `integral_whiteNoiseField_mul`,
`integral_exp_whiteNoiseField`, `continuum_gaussian_collapse`, `continuumUnnormZ'B`,
`continuumZ'B`, `continuumW'B`, `continuumW'B_eq`, `contDiffOn_continuumW'B`, and
`continuum_ward_identity_W'B_fderiv`, under standard Lean axioms.

Source: Sections 2–4 & Appendix A of `arXiv:2501.17138v3` (continuum `ℝ^d` functional integrals,
Eqs. (3)–(10), (16), (22)–(28)).
-/

public section
namespace Papers.arxiv_2501_17138
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped ContDiff BigOperators Topology RealInnerProductSpace ENNReal

section ContinuumActions

/-- `d`-dimensional Euclidean spacetime `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Real `L²(ℝ^d)` Hilbert space of square-integrable continuum fields and sources. -/
noncomputable abbrev L2Rd (d : ℕ) := Lp ℝ 2 (volume : Measure (Rd d))

private theorem norm_sq_l2_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; ext x; rw [RCLike.inner_apply, conj_trivial, sq]

theorem integrable_mul_l2Rd {d : ℕ} (f g : L2Rd d) :
    Integrable (fun x : Rd d ↦ f x * g x) volume :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

theorem integrable_sq_l2Rd {d : ℕ} (f : L2Rd d) :
    Integrable (fun x : Rd d ↦ f x ^ 2) volume := by
  simpa only [sq] using integrable_mul_l2Rd f f

theorem inner_l2Rd_eq_integral {d : ℕ} (f g : L2Rd d) :
    ⟪f, g⟫ = ∫ x : Rd d, f x * g x := by
  rw [L2.inner_def]
  congr 1; ext x; exact real_inner_comm _ _

theorem norm_sq_l2Rd_eq_integral {d : ℕ} (f : L2Rd d) :
    ‖f‖ ^ 2 = ∫ x : Rd d, f x ^ 2 :=
  norm_sq_l2_eq_integral f

/-- Local composite operator `O(x) = φ(x)^n / n!` on `ℝ^d` (Eq. (3)). -/
noncomputable def continuumCompositePowerOp {d : ℕ} (n : ℕ) (φ : Rd d → ℝ) (x : Rd d) : ℝ :=
  φ x ^ n / (Nat.factorial n : ℝ)

theorem continuumCompositePowerOp_two {d : ℕ} (φ : Rd d → ℝ) (x : Rd d) :
    continuumCompositePowerOp 2 φ x = φ x ^ 2 / 2 := by
  simp [continuumCompositePowerOp]

/-- Auxiliary-field continuum Euclidean action (Eq. (6)):
`S_B[φ, B] = S[φ] + ∫_{ℝ^d} (B(x)^2 / 2 - α B(x) O(x)) d^d x`. -/
noncomputable def continuumActionB {d : ℕ} (S : L2Rd d → ℝ) (O : L2Rd d → L2Rd d)
    (α : ℝ) (φ B : L2Rd d) : ℝ :=
  S φ + ∫ x : Rd d, (B x ^ 2 / 2 - α * B x * O φ x)

theorem continuumActionB_eq_inner {d : ℕ} (S : L2Rd d → ℝ) (O : L2Rd d → L2Rd d)
    (α : ℝ) (φ B : L2Rd d) :
    continuumActionB S O α φ B = S φ + (1 / 2 : ℝ) * ‖B‖ ^ 2 - α * ⟪B, O φ⟫ := by
  have h1 : Integrable (fun x : Rd d ↦ B x ^ 2 / 2) volume :=
    (integrable_sq_l2Rd B).div_const 2
  have h2 : Integrable (fun x : Rd d ↦ α * (B x * O φ x)) volume :=
    (integrable_mul_l2Rd B (O φ)).const_mul α
  have heq : (fun x : Rd d ↦ B x ^ 2 / 2 - α * B x * O φ x) =
      fun x ↦ B x ^ 2 / 2 - α * (B x * O φ x) := funext fun x ↦ by ring
  rw [continuumActionB, heq, integral_sub h1 h2, integral_div, integral_const_mul,
    ← norm_sq_l2Rd_eq_integral, ← inner_l2Rd_eq_integral]
  ring

/-- Sourced continuum auxiliary-field action (Eq. (22)):
`S'_B[φ, B, ρ] = S_B[φ, B] + ∫_{ℝ^d} ρ(x) O(x) d^d x`. -/
noncomputable def continuumSourcedActionB {d : ℕ} (S : L2Rd d → ℝ) (O : L2Rd d → L2Rd d)
    (ρ : L2Rd d) (α : ℝ) (φ B : L2Rd d) : ℝ :=
  continuumActionB S O α φ B + ∫ x : Rd d, ρ x * O φ x

theorem continuumSourcedActionB_eq_inner {d : ℕ} (S : L2Rd d → ℝ) (O : L2Rd d → L2Rd d)
    (ρ : L2Rd d) (α : ℝ) (φ B : L2Rd d) :
    continuumSourcedActionB S O ρ α φ B = continuumActionB S O α φ B + ⟪ρ, O φ⟫ := by
  rw [continuumSourcedActionB, inner_l2Rd_eq_integral]

/-- Boundary limit `S'_B|_{ρ = 0} = S_B` (Eq. (23)). -/
theorem continuumSourcedActionB_zero_rho {d : ℕ} (S : L2Rd d → ℝ) (O : L2Rd d → L2Rd d)
    (α : ℝ) (φ B : L2Rd d) :
    continuumSourcedActionB S O 0 α φ B = continuumActionB S O α φ B := by
  simp [continuumSourcedActionB_eq_inner]

/-- Boundary limit `S'_B|_{α = 0} = S + ∫ ρ O + ∫ B^2 / 2` (Eq. (23)). -/
theorem continuumSourcedActionB_zero_alpha {d : ℕ} (S : L2Rd d → ℝ) (O : L2Rd d → L2Rd d)
    (ρ φ B : L2Rd d) :
    continuumSourcedActionB S O ρ 0 φ B =
      (S φ + ∫ x : Rd d, ρ x * O φ x) + (1 / 2 : ℝ) * ‖B‖ ^ 2 := by
  rw [continuumSourcedActionB_eq_inner, continuumActionB_eq_inner, inner_l2Rd_eq_integral ρ (O φ)]
  ring

/-- Exact continuum Fréchet derivative of `B ↦ S_B[φ, B]` (Eq. (8)):
`D_B S_B[φ, B](h) = ⟪B - α • O(φ), h⟫`. -/
theorem hasFDerivAt_continuumActionB {d : ℕ} (S : L2Rd d → ℝ) (O : L2Rd d → L2Rd d)
    (α : ℝ) (φ B : L2Rd d) :
    HasFDerivAt (fun B' ↦ continuumActionB S O α φ B') (innerSL ℝ (B - α • O φ)) B := by
  have heq : (fun B' ↦ continuumActionB S O α φ B') =
      fun B' ↦ S φ + (1 / 2 : ℝ) * ‖B'‖ ^ 2 - α * ⟪B', O φ⟫ :=
    funext fun B' ↦ continuumActionB_eq_inner S O α φ B'
  rw [heq]
  have hnorm : HasFDerivAt (fun B' : L2Rd d ↦ (1 / 2 : ℝ) * ‖B'‖ ^ 2) (innerSL ℝ B) B := by
    convert (hasStrictFDerivAt_norm_sq B).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    ext h
    simp [innerSL_apply_apply]
  have hlin : HasFDerivAt (fun B' : L2Rd d ↦ α * ⟪B', O φ⟫)
      (α • innerSL ℝ (O φ)) B := by
    have hL : (fun B' : L2Rd d ↦ α * ⟪B', O φ⟫) = ⇑(α • innerSL ℝ (O φ)) := by
      ext B'; simp [innerSL_apply_apply, real_inner_comm]
    rw [hL]
    exact ContinuousLinearMap.hasFDerivAt _
  convert ((hnorm.const_add (S φ)).sub hlin) using 1
  ext h
  simp [innerSL_apply_apply]

/-- **Continuum Euler–Lagrange Equation (Eq. (8))**: `D_B S_B = 0 ↔ B = +α • O(φ)`. -/
theorem continuum_eom_B_iff {d : ℕ} (S : L2Rd d → ℝ) (O : L2Rd d → L2Rd d)
    (α : ℝ) (φ B : L2Rd d) :
    fderiv ℝ (fun B' ↦ continuumActionB S O α φ B') B = 0 ↔ B = α • O φ := by
  rw [(hasFDerivAt_continuumActionB S O α φ B).fderiv]
  constructor
  · intro h
    have h0 := congrArg (fun (L : L2Rd d →L[ℝ] ℝ) ↦ L (B - α • O φ)) h
    simp only [zero_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  · intro h; subst h; simp

/-- **Continuum Classical Ward Identity (Eq. (24))**:
`D_B S'_B[φ, B, ρ](h) = ⟪B, h⟫ - α * D_ρ S'_B[φ, B, ρ](h)` for all `h ∈ L²(ℝ^d)`. -/
theorem continuum_classical_ward_identity {d : ℕ} (S : L2Rd d → ℝ) (O : L2Rd d → L2Rd d)
    (ρ : L2Rd d) (α : ℝ) (φ B h : L2Rd d) :
    fderiv ℝ (fun B' ↦ continuumSourcedActionB S O ρ α φ B') B h =
      ⟪B, h⟫ - α * fderiv ℝ (fun ρ' ↦ continuumSourcedActionB S O ρ' α φ B) ρ h := by
  have hB : HasFDerivAt (fun B' ↦ continuumSourcedActionB S O ρ α φ B')
      (innerSL ℝ (B - α • O φ)) B := by
    have heq : (fun B' ↦ continuumSourcedActionB S O ρ α φ B') =
        fun B' ↦ continuumActionB S O α φ B' + ⟪ρ, O φ⟫ :=
      funext fun B' ↦ continuumSourcedActionB_eq_inner S O ρ α φ B'
    rw [heq]
    exact (hasFDerivAt_continuumActionB S O α φ B).add_const _
  have hρ : HasFDerivAt (fun ρ' ↦ continuumSourcedActionB S O ρ' α φ B)
      (innerSL ℝ (O φ)) ρ := by
    have heq : (fun ρ' ↦ continuumSourcedActionB S O ρ' α φ B) =
        fun ρ' ↦ continuumActionB S O α φ B + ⇑(innerSL ℝ (O φ)) ρ' := by
      ext ρ'; rw [continuumSourcedActionB_eq_inner]; simp [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (ContinuousLinearMap.hasFDerivAt _).const_add _
  rw [hB.fderiv, hρ.fderiv]
  simp [innerSL_apply_apply]

/-- Smooth Schwartz Gaussian bump `x ↦ exp (-‖x‖^2 / 2)` on `ℝ^d`. -/
noncomputable def gaussianBump (d : ℕ) (x : Rd d) : ℝ := rexp (-‖x‖ ^ 2 / 2)

theorem memLp_gaussianBump_two (d : ℕ) : MemLp (gaussianBump d) 2 volume := by
  have hm : Measurable (gaussianBump d) := by
    unfold gaussianBump; fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hpres := PiLp.volume_preserving_toLp (Fin d)
  have hcomp : Integrable (fun y : Fin d → ℝ ↦ gaussianBump d (WithLp.toLp 2 y) ^ 2) volume := by
    have heq : (fun y : Fin d → ℝ ↦ gaussianBump d (WithLp.toLp 2 y) ^ 2) =
        fun y : Fin d → ℝ ↦ ∏ i : Fin d, rexp (-y i ^ 2) := funext fun y ↦ by
      simp only [gaussianBump, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [← exp_nat_mul, ← exp_sum]
      congr 1; simp only [Nat.cast_ofNat, ← Finset.sum_neg_distrib]; ring_nf
    rw [heq]
    exact Integrable.fintype_prod fun _ : Fin d ↦ by
      simpa [one_mul] using integrable_exp_neg_mul_sq zero_lt_one
  exact (hpres.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp hcomp

private theorem memLp_gaussianBump_sq_two (d : ℕ) :
    MemLp (fun x : Rd d ↦ gaussianBump d x ^ 2) 2 volume := by
  have hm : Measurable (fun x : Rd d ↦ gaussianBump d x ^ 2) := by
    unfold gaussianBump; fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hpres := PiLp.volume_preserving_toLp (Fin d)
  have hcomp : Integrable
      (fun y : Fin d → ℝ ↦ (gaussianBump d (WithLp.toLp 2 y) ^ 2) ^ 2) volume := by
    have heq : (fun y : Fin d → ℝ ↦ (gaussianBump d (WithLp.toLp 2 y) ^ 2) ^ 2) =
        fun y : Fin d → ℝ ↦ ∏ i : Fin d, rexp (-2 * y i ^ 2) := funext fun y ↦ by
      simp only [gaussianBump, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_sum]
      congr 1
      simp only [Nat.cast_ofNat, ← Finset.mul_sum]
      ring
    rw [heq]
    exact Integrable.fintype_prod fun _ : Fin d ↦ integrable_exp_neg_mul_sq two_pos
  exact (hpres.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp hcomp

theorem memLp_gaussianBump_four (d : ℕ) : MemLp (gaussianBump d) 4 volume := by
  have hm : Measurable (gaussianBump d) := by
    unfold gaussianBump; fun_prop
  have h2 := memLp_gaussianBump_sq_two d
  have heq4 : (fun x : Rd d ↦ (gaussianBump d x ^ 2) ^ 2) = fun x ↦ gaussianBump d x ^ 4 :=
    funext fun x ↦ by ring
  rw [memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable, heq4] at h2
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hlt : ∫⁻ x : Rd d, ‖gaussianBump d x‖ₑ ^ (4 : ℝ) < (∞ : ℝ≥0∞) := by
    have hp := h2.2
    rw [HasFiniteIntegral] at hp
    simpa only [eNorm_pow, ENNReal.rpow_ofNat, ← pow_mul] using hp
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

/-- Canonical nonzero `L²(ℝ^d)` Gaussian test field. -/
noncomputable def gaussianBumpLp (d : ℕ) : L2Rd d :=
  (memLp_gaussianBump_two d).toLp _

/-- Canonical `L²(ℝ^d)` composite square `(1/2) gaussianBump^2` for `λφ⁴` witness. -/
noncomputable def gaussianBumpHalfSqLp (d : ℕ) : L2Rd d :=
  ((memLp_gaussianBump_sq_two d).const_mul (1 / 2 : ℝ)).toLp _

theorem gaussianBumpLp_ne_zero (d : ℕ) : gaussianBumpLp d ≠ 0 := by
  intro h0
  have hnorm : ‖gaussianBumpLp d‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_l2Rd_eq_integral] at hnorm
  have hae : (fun x : Rd d ↦ gaussianBumpLp d x ^ 2) =ᵐ[volume]
      fun x : Rd d ↦ gaussianBump d x ^ 2 := by
    dsimp only [gaussianBumpLp]
    filter_upwards [(memLp_gaussianBump_two d).coeFn_toLp] with x hx; rw [hx]
  rw [integral_congr_ae hae] at hnorm
  have hpres : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have heq : (fun y : Fin d → ℝ ↦ gaussianBump d (WithLp.toLp 2 y) ^ 2) =
      fun y ↦ ∏ i : Fin d, rexp (-y i ^ 2) := funext fun y ↦ by
    simp only [gaussianBump, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← exp_nat_mul, ← exp_sum]
    congr 1; simp only [Nat.cast_ofNat, ← Finset.sum_neg_distrib]; ring_nf
  rw [← hpres.integral_comp' (fun x : Rd d ↦ gaussianBump d x ^ 2)] at hnorm
  change ∫ y : Fin d → ℝ, gaussianBump d (WithLp.toLp 2 y) ^ 2 = 0 at hnorm
  rw [heq, show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
    integral_fintype_prod_eq_prod (f := fun _ x ↦ rexp (-x ^ 2)), Finset.prod_const,
    Finset.card_fin] at hnorm
  have hgauss : ∫ x : ℝ, rexp (-x ^ 2) = √π := by simpa using integral_gaussian (1 : ℝ)
  rw [hgauss] at hnorm
  have hpos : (0 : ℝ) < (√π) ^ d := pow_pos (Real.sqrt_pos.mpr pi_pos) d
  linarith

/-- Continuum `ℝ^d` counterexample to the paper's sign erratum (`B = -α O(φ)` at Eq. (8)):
evaluating `fderiv` at `B = -(1 • gaussianBumpLp d)` gives nonzero instead of `0`. -/
theorem continuum_sign_erratum_counterexample (d : ℕ) :
    let φ := gaussianBumpLp d
    fderiv ℝ (fun B' ↦ continuumActionB (fun _ ↦ 0) id 1 φ B') (-((1 : ℝ) • φ)) ≠ 0 := by
  intro φ h0
  rw [continuum_eom_B_iff] at h0
  simp only [id_eq, one_smul] at h0
  have h2 : (2 : ℝ) • φ = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h0.symm
  have : φ = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact gaussianBumpLp_ne_zero d this

end ContinuumActions

section ContinuumWhiteNoise

private noncomputable def l2RdEquivPi (d : ℕ) :
    Lp ℝ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℝ] L2Rd d :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (PiLp.volume_preserving_ofLp (Fin d))
    (PiLp.volume_preserving_toLp (Fin d)) (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Explicit countable orthonormal Hilbert basis of `L²(ℝ^d)` constructed from tensor products of
1D Hermite functions across `Fin d`. -/
noncomputable def l2RdBasis (d : ℕ) : HilbertBasis (Fin d → ℕ) ℝ (L2Rd d) :=
  HilbertBasis.ofRepr
    ((l2RdEquivPi d).symm.trans (TauCeti.piHilbertBasis fun _ : Fin d ↦
      TauCeti.hermiteHilbertBasis ℝ).repr)

/-- Normalized continuum white-noise probability measure `N(0, I)` for the non-propagating
auxiliary field `B` on `ℝ^d`, realized as the countable product of standard Gaussians along
the Hilbert basis `l2RdBasis d`. -/
noncomputable def whiteNoiseMeasure (d : ℕ) : Measure ((Fin d → ℕ) → ℝ) :=
  Measure.infinitePi fun _ : Fin d → ℕ ↦ gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (whiteNoiseMeasure d) := by
  unfold whiteNoiseMeasure; infer_instance

private noncomputable def wnCoordProj (d : ℕ) (k : Fin d → ℕ) :
    Lp ℝ 2 (whiteNoiseMeasure d) :=
  ((memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : Fin d → ℕ ↦ gaussianReal (0 : ℝ) 1) k)).toLp _

private lemma wnCoordProj_coe (d : ℕ) (k : Fin d → ℕ) :
    ⇑(wnCoordProj d k) =ᵐ[whiteNoiseMeasure d] fun w ↦ w k := by
  unfold wnCoordProj
  exact MemLp.coeFn_toLp _

private lemma wnCoordProj_orthonormal (d : ℕ) : Orthonormal ℝ (wnCoordProj d) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [L2.inner_def]
  have hae : (fun w ↦ ⟪wnCoordProj d j w, wnCoordProj d k w⟫) =ᵐ[whiteNoiseMeasure d]
      fun w ↦ w j * w k := by
    filter_upwards [wnCoordProj_coe d j, wnCoordProj_coe d k] with w hj hk
    rw [hj, hk, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hsq : ∫ w, w j * w j ∂(whiteNoiseMeasure d) =
        ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
      have hmp : MeasurePreserving (Function.eval j) (whiteNoiseMeasure d)
          (gaussianReal (0 : ℝ) 1) :=
        measurePreserving_eval_infinitePi (fun _ : Fin d → ℕ ↦ gaussianReal (0 : ℝ) 1) j
      calc ∫ w, w j * w j ∂(whiteNoiseMeasure d)
          = ∫ w, (w j) ^ 2 ∂(whiteNoiseMeasure d) := by simp [sq]
        _ = ∫ x : ℝ, x ^ 2 ∂(Measure.map (Function.eval j) (whiteNoiseMeasure d)) := by
            simpa [Function.eval] using (integral_map (μ := whiteNoiseMeasure d)
              (φ := Function.eval j) (measurable_pi_apply j).aemeasurable
              (measurable_id.pow_const 2).aestronglyMeasurable (f := fun x : ℝ ↦ x ^ 2)).symm
        _ = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by rw [hmp.map_eq]
    have hvar := variance_of_integral_eq_zero (μ := gaussianReal (0 : ℝ) 1) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at hvar
    rw [hsq]
    simpa [id_eq] using hvar.symm
  · simp only [hjk, ↓reduceIte]
    let s : Finset (Fin d → ℕ) := {j, k}
    have hj_mem : j ∈ s := by simp [s]
    have hk_mem : k ∈ s := by simp [s]
    have hprod : (fun w : (Fin d → ℕ) → ℝ ↦ w j * w k) =
        fun w ↦ (fun y : (Π i : s, ℝ) ↦ y ⟨j, hj_mem⟩ * y ⟨k, hk_mem⟩) (s.restrict w) := rfl
    rw [hprod]
    have hm : AEStronglyMeasurable
        (fun y : (Π i : s, ℝ) ↦ y ⟨j, hj_mem⟩ * y ⟨k, hk_mem⟩)
        (Measure.pi fun _ : s ↦ gaussianReal (0 : ℝ) 1) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    rw [whiteNoiseMeasure,
      integral_restrict_infinitePi (fun _ : Fin d → ℕ ↦ gaussianReal (0 : ℝ) 1) hm]
    have hpair : (fun y : (Π i : s, ℝ) ↦ y ⟨j, hj_mem⟩ * y ⟨k, hk_mem⟩) =
        fun y ↦ ∏ i : s, y i := funext fun y ↦ by
      have hs_eq : (Finset.univ : Finset s) =
          insert ⟨j, hj_mem⟩ {⟨k, hk_mem⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        simpa [s] using hx
      have hne : (⟨j, hj_mem⟩ : s) ∉ ({⟨k, hk_mem⟩} : Finset s) := by
        simp [hjk]
      rw [hs_eq, Finset.prod_insert hne, Finset.prod_singleton]
    rw [hpair, integral_fintype_prod_eq_prod (f := fun (_ : s) (x : ℝ) ↦ x)]
    rw [Finset.prod_eq_zero (i := ⟨j, hj_mem⟩) (Finset.mem_univ _)]
    exact integral_id_gaussianReal

/-- Isometry realizing the white-noise auxiliary field `f ↦ ⟨B, f⟩ = ∫ B(x) f(x) d^d x` as a
centered Gaussian random variable in `L²(whiteNoiseMeasure d)`. -/
noncomputable def whiteNoiseField (d : ℕ) :
    L2Rd d →ₗᵢ[ℝ] Lp ℝ 2 (whiteNoiseMeasure d) :=
  (wnCoordProj_orthonormal d).orthogonalFamily.linearIsometry.comp
    (l2RdBasis d).repr.toLinearIsometry

private theorem whiteNoiseField_apply_basis {d : ℕ} (k : Fin d → ℕ) :
    whiteNoiseField d (l2RdBasis d k) = wnCoordProj d k := by
  change (wnCoordProj_orthonormal d).orthogonalFamily.linearIsometry
    ((l2RdBasis d).repr (l2RdBasis d k)) = wnCoordProj d k
  rw [HilbertBasis.repr_self, OrthogonalFamily.linearIsometry_apply_single]
  simp

/-- **Continuum White-Noise Covariance (Eq. (7))**:
`∫ w, ⟨B(w), f⟩ ⟨B(w), g⟩ dℙ = ∫_{ℝ^d} f(x) g(x) d^d x`, the smeared distributional form of
`⟨B(x) B(y)⟩_0 = δ^d(x - y)`. -/
theorem integral_whiteNoiseField_mul {d : ℕ} (f g : L2Rd d) :
    ∫ w, whiteNoiseField d f w * whiteNoiseField d g w ∂(whiteNoiseMeasure d) =
      ∫ x : Rd d, f x * g x := by
  rw [← inner_l2Rd_eq_integral, ← (whiteNoiseField d).inner_map_map f g, L2.inner_def]
  congr 1; ext w; rw [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem whiteNoiseField_hasSum {d : ℕ} (f : L2Rd d) :
    HasSum (fun k : Fin d → ℕ ↦ (l2RdBasis d).repr f k • wnCoordProj d k)
      (whiteNoiseField d f) := by
  have h := (wnCoordProj_orthonormal d).orthogonalFamily.hasSum_linearIsometry
    ((l2RdBasis d).repr f)
  simpa [whiteNoiseField, LinearIsometry.toSpanSingleton_apply] using h

private lemma integrable_exp_partialSum {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (s : Finset (Fin d → ℕ)) (t : ℝ) :
    Integrable (fun w : (Fin d → ℕ) → ℝ ↦ rexp (t * ∑ k ∈ s, c k * w k))
      (whiteNoiseMeasure d) := by
  have heq : (fun w : (Fin d → ℕ) → ℝ ↦ rexp (t * ∑ k ∈ s, c k * w k)) =
      fun w ↦ (fun y : (Π k : s, ℝ) ↦ ∏ k : s, rexp (t * c k * y k)) (s.restrict w) := by
    ext w
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_coe_sort s]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [mul_assoc]
  rw [heq, whiteNoiseMeasure]
  have hf : Integrable (fun y : (Π k : s, ℝ) ↦ ∏ k : s, rexp (t * c k * y k))
      (Measure.pi fun _ : s ↦ gaussianReal (0 : ℝ) 1) :=
    Integrable.fintype_prod_dep fun k : s ↦ by
      simpa using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * c k))
  have hmp : MeasurePreserving s.restrict
      (Measure.infinitePi fun _ : Fin d → ℕ ↦ gaussianReal (0 : ℝ) 1)
      (Measure.pi fun _ : s ↦ gaussianReal (0 : ℝ) 1) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1, Measure.infinitePi_map_restrict _⟩
  exact hmp.integrable_comp_of_integrable hf

private lemma integral_exp_partialSum {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (s : Finset (Fin d → ℕ)) (t : ℝ) :
    ∫ w : (Fin d → ℕ) → ℝ, rexp (t * ∑ k ∈ s, c k * w k) ∂(whiteNoiseMeasure d) =
      rexp ((1 / 2 : ℝ) * t ^ 2 * ∑ k ∈ s, c k ^ 2) := by
  have heq : (fun w : (Fin d → ℕ) → ℝ ↦ rexp (t * ∑ k ∈ s, c k * w k)) =
      fun w ↦ (fun y : (Π k : s, ℝ) ↦ ∏ k : s, rexp (t * c k * y k)) (s.restrict w) := by
    ext w
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_coe_sort s]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [mul_assoc]
  rw [heq, whiteNoiseMeasure]
  have hm : AEStronglyMeasurable (fun y : (Π k : s, ℝ) ↦ ∏ k : s, rexp (t * c k * y k))
      (Measure.pi fun _ : s ↦ gaussianReal (0 : ℝ) 1) :=
    (Finset.measurable_prod _ fun k _ ↦
      ((measurable_pi_apply k).const_mul _).exp).aestronglyMeasurable
  rw [integral_restrict_infinitePi (fun _ : Fin d → ℕ ↦ gaussianReal (0 : ℝ) 1) hm,
    integral_fintype_prod_eq_prod (f := fun (k : s) (x : ℝ) ↦ rexp (t * c k * x))]
  have hmgf (k : s) : ∫ x : ℝ, rexp (t * c k * x) ∂(gaussianReal (0 : ℝ) 1) =
      rexp ((1 / 2 : ℝ) * t ^ 2 * c k ^ 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * c k)
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    rw [h]; congr 1; ring
  simp_rw [hmgf, ← Real.exp_sum, Finset.sum_coe_sort s (fun k ↦ (1 / 2 : ℝ) * t ^ 2 * c k ^ 2),
    ← Finset.mul_sum]

private lemma abs_exp_sub_exp_le (x y : ℝ) :
    |rexp x - rexp y| ≤ |x - y| * (rexp x + rexp y) := by
  have hle : ∀ a b : ℝ, b ≤ a → rexp a - rexp b ≤ (a - b) * (rexp a + rexp b) := by
    intro a b hba
    have ht : 0 ≤ a - b := sub_nonneg.mpr hba
    have h1 : 1 - (a - b) ≤ rexp (-(a - b)) := by
      linarith [Real.add_one_le_exp (-(a - b))]
    have h2 : (1 - (a - b)) * rexp (a - b) ≤ 1 := by
      calc (1 - (a - b)) * rexp (a - b) ≤ rexp (-(a - b)) * rexp (a - b) :=
            mul_le_mul_of_nonneg_right h1 (exp_pos _).le
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have h3 : rexp (a - b) - 1 ≤ (a - b) * rexp (a - b) := by linarith
    have h4 : rexp a - rexp b = rexp b * (rexp (a - b) - 1) := by
      rw [mul_sub, mul_one, ← exp_add, add_sub_cancel]
    have h5 : rexp a - rexp b ≤ (a - b) * rexp a := by
      rw [h4]
      calc rexp b * (rexp (a - b) - 1) ≤ rexp b * ((a - b) * rexp (a - b)) :=
            mul_le_mul_of_nonneg_left h3 (exp_pos _).le
        _ = (a - b) * (rexp b * rexp (a - b)) := by ring
        _ = (a - b) * rexp a := by rw [← exp_add, add_sub_cancel]
    have h6 : (a - b) * rexp a ≤ (a - b) * (rexp a + rexp b) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) ht
    exact h5.trans h6
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle x y h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h), add_comm]
    exact hle y x h

private lemma lp_coeFn_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ k ∈ s, f k) =ᵐ[μ] ∑ k ∈ s, ⇑(f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x hx hih
    simp only [Pi.add_apply] at hx ⊢
    rw [hx, hih]

theorem integrable_exp_mul_whiteNoiseField {d : ℕ} (f : L2Rd d) (t : ℝ) :
    Integrable (fun w ↦ rexp (t * whiteNoiseField d f w)) (whiteNoiseMeasure d) := by
  let c := (l2RdBasis d).repr f
  let S : Finset (Fin d → ℕ) → ((Fin d → ℕ) → ℝ) → ℝ := fun s w ↦ ∑ k ∈ s, c k * w k
  have hhasSum : Tendsto (fun s : Finset (Fin d → ℕ) ↦ ∑ k ∈ s, c k • wnCoordProj d k)
      atTop (𝓝 (whiteNoiseField d f)) := whiteNoiseField_hasSum f
  have hm := tendstoInMeasure_of_tendsto_Lp hhasSum
  have : IsCountablyGenerated (atTop : Filter (Finset (Fin d → ℕ))) :=
    Filter.atTop_basis.isCountablyGenerated
  obtain ⟨ns, _, hns_ae⟩ := hm.exists_seq_tendsto_ae'
  have hS_ae (s : Finset (Fin d → ℕ)) :
      ⇑(∑ k ∈ s, c k • wnCoordProj d k) =ᵐ[whiteNoiseMeasure d] S s := by
    have h1 := lp_coeFn_finset_sum s (fun k ↦ c k • wnCoordProj d k)
    filter_upwards [h1, ae_all_iff.mpr fun k ↦ (wnCoordProj_coe d k),
      ae_all_iff.mpr fun k ↦ Lp.coeFn_smul (c k) (wnCoordProj d k)] with w hsum hcoe hsmul
    rw [hsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsmul k, Pi.smul_apply, smul_eq_mul, hcoe k]
  have hlim_ae : ∀ᵐ w ∂(whiteNoiseMeasure d),
      Tendsto (fun n ↦ ENNReal.ofReal (rexp (t * S (ns n) w))) atTop
        (𝓝 (ENNReal.ofReal (rexp (t * whiteNoiseField d f w)))) := by
    filter_upwards [hns_ae, ae_all_iff.mpr fun n ↦ hS_ae (ns n)] with w hw hSw
    have ht := (ENNReal.continuous_ofReal.comp (continuous_exp.comp
      (continuous_const_mul t))).continuousAt.tendsto.comp hw
    refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hSw n]
  have hmeas_S (s : Finset (Fin d → ℕ)) : Measurable (S s) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _
  have hlint_bd (n : ℕ) :
      ∫⁻ w, ENNReal.ofReal (rexp (t * S (ns n) w)) ∂(whiteNoiseMeasure d) ≤
        ENNReal.ofReal (rexp ((1 / 2 : ℝ) * t ^ 2 * ‖f‖ ^ 2)) := by
    have hint := integrable_exp_partialSum c (ns n) t
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (exp_pos _).le),
      integral_exp_partialSum]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    have hsum_le : ∑ k ∈ ns n, c k ^ 2 ≤ ‖f‖ ^ 2 := by
      have hc_norm : ‖c‖ ^ 2 = ‖f‖ ^ 2 := by rw [(l2RdBasis d).repr.norm_map]
      rw [← hc_norm]
      have hs := lp.hasSum_norm (p := 2) (by norm_num) c
      have hsum_sq := Summable.sum_le_tsum (ns n) (fun k _ ↦ sq_nonneg (c k))
        (by simpa [Real.norm_eq_abs, sq_abs] using hs.summable)
      have htsum : ∑' k, c k ^ 2 = ‖c‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat] using hs.tsum_eq
      exact hsum_sq.trans_eq htsum
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hfatou :
      ∫⁻ w, ENNReal.ofReal (rexp (t * whiteNoiseField d f w)) ∂(whiteNoiseMeasure d) ≤
        ENNReal.ofReal (rexp ((1 / 2 : ℝ) * t ^ 2 * ‖f‖ ^ 2)) := by
    have h1 := lintegral_liminf_le (u := (atTop : Filter ℕ)) (μ := whiteNoiseMeasure d)
      (fun n ↦ ((hmeas_S (ns n)).const_mul t).exp.ennreal_ofReal)
    have hliminf_ae : (fun w ↦ liminf (fun n ↦ ENNReal.ofReal (rexp (t * S (ns n) w))) atTop)
        =ᵐ[whiteNoiseMeasure d] fun w ↦ ENNReal.ofReal (rexp (t * whiteNoiseField d f w)) := by
      filter_upwards [hlim_ae] with w hw; exact hw.liminf_eq
    rw [lintegral_congr_ae hliminf_ae] at h1
    exact h1.trans (liminf_le_of_frequently_le (Eventually.of_forall hlint_bd).frequently)
  have hm_w : AEStronglyMeasurable (fun w ↦ rexp (t * whiteNoiseField d f w))
      (whiteNoiseMeasure d) :=
    ((Lp.aestronglyMeasurable
      (whiteNoiseField d f)).aemeasurable.const_mul t).exp.aestronglyMeasurable
  refine ⟨hm_w, ?_⟩
  change ∫⁻ w, ‖rexp (t * whiteNoiseField d f w)‖ₑ ∂(whiteNoiseMeasure d) < (∞ : ℝ≥0∞)
  calc ∫⁻ w, ‖rexp (t * whiteNoiseField d f w)‖ₑ ∂(whiteNoiseMeasure d)
      = ∫⁻ w, ENNReal.ofReal (rexp (t * whiteNoiseField d f w)) ∂(whiteNoiseMeasure d) := by
        congr 1; ext w; simp [Real.eNorm_eq_ofReal_abs, abs_of_pos (exp_pos _)]
    _ ≤ ENNReal.ofReal (rexp ((1 / 2 : ℝ) * t ^ 2 * ‖f‖ ^ 2)) := hfatou
    _ < (∞ : ℝ≥0∞) := ENNReal.ofReal_lt_top

/-- **Continuum Auxiliary-Field Exponential Moment**:
`∫ exp(⟨B, f⟩) dℙ_WN = exp((1 / 2) ∫_{ℝ^d} f(x)^2 d^d x)`.
Rigorous path-integral Gaussian elimination over the non-propagating continuum field `B`. -/
theorem integral_exp_whiteNoiseField {d : ℕ} (f : L2Rd d) :
    ∫ w, rexp (whiteNoiseField d f w) ∂(whiteNoiseMeasure d) =
      rexp ((1 / 2 : ℝ) * ∫ x : Rd d, f x ^ 2) := by
  rw [← norm_sq_l2Rd_eq_integral]
  let c := (l2RdBasis d).repr f
  let S : Finset (Fin d → ℕ) → ((Fin d → ℕ) → ℝ) → ℝ := fun s w ↦ ∑ k ∈ s, c k * w k
  have hhasSum : Tendsto (fun s : Finset (Fin d → ℕ) ↦ ∑ k ∈ s, c k • wnCoordProj d k)
      atTop (𝓝 (whiteNoiseField d f)) := whiteNoiseField_hasSum f
  have hS_ae (s : Finset (Fin d → ℕ)) :
      ⇑(∑ k ∈ s, c k • wnCoordProj d k) =ᵐ[whiteNoiseMeasure d] S s := by
    have h1 := lp_coeFn_finset_sum s (fun k ↦ c k • wnCoordProj d k)
    filter_upwards [h1, ae_all_iff.mpr fun k ↦ (wnCoordProj_coe d k),
      ae_all_iff.mpr fun k ↦ Lp.coeFn_smul (c k) (wnCoordProj d k)] with w hsum hcoe hsmul
    rw [hsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsmul k, Pi.smul_apply, smul_eq_mul, hcoe k]
  have hint_W1 : Integrable (fun w ↦ rexp (whiteNoiseField d f w)) (whiteNoiseMeasure d) := by
    simpa only [one_mul] using integrable_exp_mul_whiteNoiseField f 1
  have hint_W2 : Integrable (fun w ↦ rexp (2 * whiteNoiseField d f w)) (whiteNoiseMeasure d) :=
    integrable_exp_mul_whiteNoiseField f 2
  let C : ℝ :=
    (∫ w, rexp (2 * whiteNoiseField d f w) ∂(whiteNoiseMeasure d)) + rexp (2 * ‖f‖ ^ 2)
  have hC : 0 ≤ C := by positivity
  have hsum_le (s : Finset (Fin d → ℕ)) : ∑ k ∈ s, c k ^ 2 ≤ ‖f‖ ^ 2 := by
    have hc_norm : ‖c‖ ^ 2 = ‖f‖ ^ 2 := by rw [(l2RdBasis d).repr.norm_map]
    rw [← hc_norm]
    have hs := lp.hasSum_norm (p := 2) (by norm_num) c
    have hsum_sq := Summable.sum_le_tsum s (fun k _ ↦ sq_nonneg (c k))
      (by simpa [Real.norm_eq_abs, sq_abs] using hs.summable)
    have htsum : ∑' k, c k ^ 2 = ‖c‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat] using hs.tsum_eq
    exact hsum_sq.trans_eq htsum
  have hdiff_bd (s : Finset (Fin d → ℕ)) (ε : ℝ) (hε : 0 < ε) :
      |∫ w, rexp (whiteNoiseField d f w) ∂(whiteNoiseMeasure d) -
        ∫ w, rexp (S s w) ∂(whiteNoiseMeasure d)| ≤
          (1 / (2 * ε)) * ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖ ^ 2 +
            ε * C := by
    have hint_S1 : Integrable (fun w ↦ rexp (S s w)) (whiteNoiseMeasure d) := by
      simpa only [one_mul] using integrable_exp_partialSum c s 1
    have hint_S2 : Integrable (fun w ↦ rexp (2 * S s w)) (whiteNoiseMeasure d) :=
      integrable_exp_partialSum c s 2
    have hL2_eq : (fun w ↦ |whiteNoiseField d f w - S s w| ^ 2) =ᵐ[whiteNoiseMeasure d]
        fun w ↦ (whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k) w ^ 2 := by
      filter_upwards [hS_ae s, Lp.coeFn_sub (whiteNoiseField d f)
        (∑ k ∈ s, c k • wnCoordProj d k)] with w hSw hsub
      rw [hsub, Pi.sub_apply, hSw, sq_abs]
    have hL2_int : Integrable (fun w ↦ |whiteNoiseField d f w - S s w| ^ 2)
        (whiteNoiseMeasure d) := by
      rw [integrable_congr hL2_eq]
      exact (memLp_two_iff_integrable_sq
        (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have hL2_val : ∫ w, |whiteNoiseField d f w - S s w| ^ 2 ∂(whiteNoiseMeasure d) =
        ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖ ^ 2 := by
      rw [integral_congr_ae hL2_eq, ← norm_sq_l2_eq_integral]
    have hpt (w : (Fin d → ℕ) → ℝ) :
        |rexp (whiteNoiseField d f w) - rexp (S s w)| ≤
          (1 / (2 * ε)) * |whiteNoiseField d f w - S s w| ^ 2 +
            ε * (rexp (2 * whiteNoiseField d f w) + rexp (2 * S s w)) := by
      have h1 := abs_exp_sub_exp_le (whiteNoiseField d f w) (S s w)
      have hsq1 : 0 ≤ (|whiteNoiseField d f w - S s w| -
          ε * (rexp (whiteNoiseField d f w) + rexp (S s w))) ^ 2 := sq_nonneg _
      have h2 : |whiteNoiseField d f w - S s w| * (rexp (whiteNoiseField d f w) + rexp (S s w)) ≤
          (1 / (2 * ε)) * |whiteNoiseField d f w - S s w| ^ 2 +
            (ε / 2) * (rexp (whiteNoiseField d f w) + rexp (S s w)) ^ 2 := by
        have : 2 * ε * (|whiteNoiseField d f w - S s w| *
            (rexp (whiteNoiseField d f w) + rexp (S s w))) ≤
            |whiteNoiseField d f w - S s w| ^ 2 +
              ε ^ 2 * (rexp (whiteNoiseField d f w) + rexp (S s w)) ^ 2 := by
          nlinarith
        have h2ε : 0 < 2 * ε := by linarith
        calc |whiteNoiseField d f w - S s w| * (rexp (whiteNoiseField d f w) + rexp (S s w))
            = (2 * ε * (|whiteNoiseField d f w - S s w| *
                (rexp (whiteNoiseField d f w) + rexp (S s w)))) / (2 * ε) := by
              field_simp [h2ε.ne']
          _ ≤ (|whiteNoiseField d f w - S s w| ^ 2 +
                ε ^ 2 * (rexp (whiteNoiseField d f w) + rexp (S s w)) ^ 2) / (2 * ε) :=
              div_le_div_of_nonneg_right this h2ε.le
          _ = (1 / (2 * ε)) * |whiteNoiseField d f w - S s w| ^ 2 +
                (ε / 2) * (rexp (whiteNoiseField d f w) + rexp (S s w)) ^ 2 := by
              field_simp [hε.ne']
      have h3 : (rexp (whiteNoiseField d f w) + rexp (S s w)) ^ 2 ≤
          2 * (rexp (2 * whiteNoiseField d f w) + rexp (2 * S s w)) := by
        have hsq2 : 0 ≤ (rexp (whiteNoiseField d f w) - rexp (S s w)) ^ 2 := sq_nonneg _
        have he1 : rexp (whiteNoiseField d f w) ^ 2 = rexp (2 * whiteNoiseField d f w) := by
          rw [← exp_nat_mul]; simp
        have he2 : rexp (S s w) ^ 2 = rexp (2 * S s w) := by
          rw [← exp_nat_mul]; simp
        linarith
      nlinarith
    have hint_rhs : Integrable (fun w ↦
        (1 / (2 * ε)) * |whiteNoiseField d f w - S s w| ^ 2 +
          ε * (rexp (2 * whiteNoiseField d f w) + rexp (2 * S s w))) (whiteNoiseMeasure d) :=
      (hL2_int.const_mul _).add ((hint_W2.add hint_S2).const_mul _)
    calc |∫ w, rexp (whiteNoiseField d f w) ∂(whiteNoiseMeasure d) -
          ∫ w, rexp (S s w) ∂(whiteNoiseMeasure d)|
        = |∫ w, (rexp (whiteNoiseField d f w) - rexp (S s w)) ∂(whiteNoiseMeasure d)| := by
          rw [integral_sub hint_W1 hint_S1]
      _ ≤ ∫ w, |rexp (whiteNoiseField d f w) - rexp (S s w)| ∂(whiteNoiseMeasure d) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w, ((1 / (2 * ε)) * |whiteNoiseField d f w - S s w| ^ 2 +
            ε * (rexp (2 * whiteNoiseField d f w) + rexp (2 * S s w))) ∂(whiteNoiseMeasure d) :=
          integral_mono (hint_W1.sub hint_S1).abs hint_rhs hpt
      _ = (1 / (2 * ε)) * ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖ ^ 2 +
            ε * ((∫ w, rexp (2 * whiteNoiseField d f w) ∂(whiteNoiseMeasure d)) +
              ∫ w, rexp (2 * S s w) ∂(whiteNoiseMeasure d)) := by
          have ha1 : Integrable (fun w ↦ (1 / (2 * ε)) * |whiteNoiseField d f w - S s w| ^ 2)
              (whiteNoiseMeasure d) := hL2_int.const_mul _
          have ha2 : Integrable (fun w ↦ ε * (rexp (2 * whiteNoiseField d f w) +
              rexp (2 * S s w))) (whiteNoiseMeasure d) := (hint_W2.add hint_S2).const_mul _
          rw [integral_add ha1 ha2, integral_const_mul, hL2_val, integral_const_mul,
            integral_add hint_W2 hint_S2]
      _ ≤ (1 / (2 * ε)) * ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖ ^ 2 +
            ε * C := by
          refine add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) hε.le)
          have hs2 : ∫ w, rexp (2 * S s w) ∂(whiteNoiseMeasure d) =
              rexp (2 * ∑ k ∈ s, c k ^ 2) := by
            simpa only [S, show (1 / 2 : ℝ) * (2 : ℝ) ^ 2 = 2 by norm_num] using
              integral_exp_partialSum c s 2
          rw [hs2]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsum_le s) zero_le_two)
  have htend1 : Tendsto (fun s : Finset (Fin d → ℕ) ↦
      ∫ w, rexp (S s w) ∂(whiteNoiseMeasure d)) atTop
      (𝓝 (∫ w, rexp (whiteNoiseField d f w) ∂(whiteNoiseMeasure d))) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let ε : ℝ := δ / (2 * (C + 1))
    have hε : 0 < ε := by positivity
    have hC1 : 0 < C + 1 := by positivity
    have hεC : ε * C < δ / 2 := by
      have : C / (C + 1) < 1 := (div_lt_one hC1).mpr (by linarith)
      calc ε * C = (δ / 2) * (C / (C + 1)) := by dsimp [ε]; field_simp [hC1.ne']
        _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left this (half_pos hδ)
        _ = δ / 2 := mul_one _
    have hnorm_tend : Tendsto (fun s : Finset (Fin d → ℕ) ↦
        ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun s ↦ ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖)
          atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hhasSum).congr fun s ↦ norm_sub_rev _ _
      simpa using (h0.pow 2)
    rw [Metric.tendsto_atTop] at hnorm_tend
    obtain ⟨s₀, hs₀⟩ := hnorm_tend ((δ / 2) * (2 * ε)) (by positivity)
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have hbd_n : ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖ ^ 2 <
        (δ / 2) * (2 * ε) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
        (sq_nonneg ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖)] using hs₀ s hs
    rw [Real.dist_eq, abs_sub_comm]
    have hterm1 : (1 / (2 * ε)) * ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖ ^ 2 <
        δ / 2 := by
      calc (1 / (2 * ε)) * ‖whiteNoiseField d f - ∑ k ∈ s, c k • wnCoordProj d k‖ ^ 2
          < (1 / (2 * ε)) * ((δ / 2) * (2 * ε)) := mul_lt_mul_of_pos_left hbd_n (by positivity)
        _ = δ / 2 := by field_simp [hε.ne']
    linarith [hdiff_bd s ε hε]
  have htend2 : Tendsto (fun s : Finset (Fin d → ℕ) ↦
      ∫ w, rexp (S s w) ∂(whiteNoiseMeasure d)) atTop (𝓝 (rexp ((1 / 2 : ℝ) * ‖f‖ ^ 2))) := by
    have heq : (fun s : Finset (Fin d → ℕ) ↦ ∫ w, rexp (S s w) ∂(whiteNoiseMeasure d)) =
        fun s ↦ rexp ((1 / 2 : ℝ) * ∑ k ∈ s, c k ^ 2) := funext fun s ↦ by
      simpa only [S, one_mul, one_pow, mul_one] using integral_exp_partialSum c s 1
    rw [heq]
    have hsum_t : Tendsto (fun s : Finset (Fin d → ℕ) ↦ ∑ k ∈ s, c k ^ 2) atTop
        (𝓝 (‖f‖ ^ 2)) := by
      have hc_norm : ‖c‖ ^ 2 = ‖f‖ ^ 2 := by rw [(l2RdBasis d).repr.norm_map]
      rw [← hc_norm]
      have hs := lp.hasSum_norm (p := 2) (by norm_num) c
      unfold HasSum at hs
      rw [SummationFilter.unconditional_filter] at hs
      simpa only [Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat] using hs
    exact continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hsum_t)
  exact tendsto_nhds_unique htend1 htend2

/-- **Continuum Gaussian Collapse (Eq. (16))**:
For any `φ ∈ L⁴(ℝ^d)` and quadratic composite operator `O₂(x) = φ(x)^2 / 2`, integrating the
squared white-noise coupling `(α ⟨B, O₂⟩)^2` yields exact collapse to the local quartic vertex
`(α^2 / 4) ∫_{ℝ^d} φ(x)^4 d^d x`. -/
theorem continuum_gaussian_collapse {d : ℕ} (α : ℝ) (φ : Rd d → ℝ)
    (hφ : MemLp φ 4 volume) :
    let O2_mem : MemLp (fun x ↦ continuumCompositePowerOp 2 φ x) 2 volume := by
      have hm2 : AEStronglyMeasurable (fun x ↦ continuumCompositePowerOp 2 φ x) volume := by
        simp only [continuumCompositePowerOp, Nat.factorial_two, Nat.cast_ofNat, div_eq_mul_inv]
        exact (hφ.aestronglyMeasurable.pow 2).mul_const _
      rw [memLp_two_iff_integrable_sq hm2]
      have h4 : Integrable (fun x : Rd d ↦ (φ x ^ 2) ^ 2) volume := by
        have : (fun x : Rd d ↦ (φ x ^ 2) ^ 2) = fun x ↦ ‖φ x‖ ^ 4 := by
          ext x; rw [Real.norm_eq_abs, ← sq_abs (φ x)]; ring
        rw [this]
        exact hφ.integrable_norm_pow (by norm_num)
      simpa [continuumCompositePowerOp, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        h4.div_const 4
    let O2 : L2Rd d := O2_mem.toLp _
    ∫ w, whiteNoiseField d (α • O2) w ^ 2 ∂(whiteNoiseMeasure d) =
      (α ^ 2 / 4 : ℝ) * ∫ x : Rd d, φ x ^ 4 := by
  intro O2_mem O2
  have h1 : ∫ w, whiteNoiseField d (α • O2) w ^ 2 ∂(whiteNoiseMeasure d) =
      ∫ w, whiteNoiseField d (α • O2) w * whiteNoiseField d (α • O2) w ∂(whiteNoiseMeasure d) := by
    congr 1; ext w; ring
  have hsq : ∫ x : Rd d, (α • O2) x * (α • O2) x = ∫ x : Rd d, (α • O2) x ^ 2 := by
    congr 1; ext x; ring
  rw [h1, integral_whiteNoiseField_mul, hsq, ← norm_sq_l2Rd_eq_integral, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_l2Rd_eq_integral]
  have hae : (fun x : Rd d ↦ O2 x ^ 2) =ᵐ[volume] fun x : Rd d ↦ φ x ^ 4 / 4 := by
    filter_upwards [O2_mem.coeFn_toLp] with x hx
    rw [hx, continuumCompositePowerOp_two]; ring
  rw [integral_congr_ae hae, integral_div]
  ring

end ContinuumWhiteNoise

section ContinuumGeneratingFunctionals

variable (d : ℕ) {Φ : Type*} [MeasurableSpace Φ] (μφ : Measure Φ)
  (S : Φ → ℝ) (φField O : Φ → L2Rd d)

/-- Unnormalized continuum generating functional `Z_un[J_φ, ρ] = ∫ e^{-(S + ⟨ρ,O⟩ + ⟨J_φ,φ⟩)} dμ_φ`
(Eq. (4)). -/
noncomputable def continuumUnnormZ (Jφ ρ : L2Rd d) : ℝ :=
  ∫ φ, rexp (-(S φ + ⟪ρ, O φ⟫ + ⟪Jφ, φField φ⟫)) ∂μφ

/-- Continuum partition function `∫ e^{-S[φ]} dμ_φ`. -/
noncomputable def continuumPartitionS : ℝ := continuumUnnormZ d μφ S φField O 0 0

/-- Normalized continuum generating functional `Z[J_φ, ρ]` (Eq. (4)). -/
noncomputable def continuumZ (Jφ ρ : L2Rd d) : ℝ :=
  continuumUnnormZ d μφ S φField O Jφ ρ / continuumPartitionS d μφ S φField O

/-- Connected continuum generating functional `W[J_φ, ρ] = -log Z[J_φ, ρ]`. -/
noncomputable def continuumW (Jφ ρ : L2Rd d) : ℝ := -log (continuumZ d μφ S φField O Jφ ρ)

/-- Modified continuum action `S_mod = S[φ] - (α^2 / 2) ‖O[φ]‖_{L²(ℝ^d)}^2`. -/
noncomputable def continuumModifiedAction (α : ℝ) (φ : Φ) : ℝ :=
  S φ - (α ^ 2 / 2 : ℝ) * ‖O φ‖ ^ 2

/-- Unnormalized modified continuum generating functional `Z_{mod,un}[J_φ, ρ, α]`. -/
noncomputable def continuumUnnormZMod (Jφ ρ : L2Rd d) (α : ℝ) : ℝ :=
  ∫ φ, rexp (-(continuumModifiedAction d S O α φ + ⟪Jφ, φField φ⟫ + ⟪ρ, O φ⟫)) ∂μφ

/-- Continuum modified-action partition function `Z_{mod}[0, 0, α]`. -/
noncomputable def continuumPartitionMod (α : ℝ) : ℝ :=
  continuumUnnormZMod d μφ S φField O 0 0 α

/-- Normalized modified generating functional `Z_mod[J_φ, ρ, α]`. -/
noncomputable def continuumZMod (Jφ ρ : L2Rd d) (α : ℝ) : ℝ :=
  continuumUnnormZMod d μφ S φField O Jφ ρ α / continuumPartitionMod d μφ S φField O α

/-- Connected modified generating functional `W_mod[J_φ, ρ, α] = -log Z_mod[J_φ, ρ, α]`. -/
noncomputable def continuumWMod (Jφ ρ : L2Rd d) (α : ℝ) : ℝ :=
  -log (continuumZMod d μφ S φField O Jφ ρ α)

/-- Unnormalized sourced auxiliary-field continuum functional `Z'_{B,un}[J_φ, J_B, ρ, α]`
defined as the joint continuum integral over `φ ∈ Φ` and the infinite-dimensional white-noise
field `B` on `ℝ^d` (Eqs. (9), (22)). -/
noncomputable def continuumUnnormZ'B (Jφ JB ρ : L2Rd d) (α : ℝ) : ℝ :=
  ∫ φ, (∫ w, rexp (-(S φ + ⟪ρ, O φ⟫ + ⟪Jφ, φField φ⟫) +
    whiteNoiseField d (α • O φ - JB) w) ∂(whiteNoiseMeasure d)) ∂μφ

/-- Normalization factor `Z'_{B,un}[0, 0, 0, α]`. -/
noncomputable def continuumPartitionB (α : ℝ) : ℝ :=
  continuumUnnormZ'B d μφ S φField O 0 0 0 α

/-- Normalized sourced auxiliary-field continuum generating functional `Z'_B[J_φ, J_B, ρ, α]`
(Eqs. (9), (22)). -/
noncomputable def continuumZ'B (Jφ JB ρ : L2Rd d) (α : ℝ) : ℝ :=
  continuumUnnormZ'B d μφ S φField O Jφ JB ρ α / continuumPartitionB d μφ S φField O α

/-- Connected sourced auxiliary-field continuum generating functional `W'_B[J_φ, J_B, ρ, α]`
(Eqs. (26)–(28)). -/
noncomputable def continuumW'B (Jφ JB ρ : L2Rd d) (α : ℝ) : ℝ :=
  -log (continuumZ'B d μφ S φField O Jφ JB ρ α)

/-- Unsourced auxiliary-field continuum generating functional `Z_B = Z'_B|_{ρ=0}` (Eq. (9)). -/
noncomputable def continuumZB (Jφ JB : L2Rd d) (α : ℝ) : ℝ :=
  continuumZ'B d μφ S φField O Jφ JB 0 α

/-- Connected unsourced auxiliary-field continuum generating functional `W_B = W'_B|_{ρ=0}`. -/
noncomputable def continuumWB (Jφ JB : L2Rd d) (α : ℝ) : ℝ :=
  continuumW'B d μφ S φField O Jφ JB 0 α

/-- **Exact Continuum Gaussian Elimination of the White-Noise Field `B`**:
`Z'_{B,un}[J_φ, J_B, ρ, α] = exp((1 / 2) ‖J_B‖^2) * Z_{mod,un}[J_φ, ρ + α • J_B, α]`. -/
theorem continuumUnnormZ'B_eq_gaussian_eliminated (Jφ JB ρ : L2Rd d) (α : ℝ) :
    continuumUnnormZ'B d μφ S φField O Jφ JB ρ α =
      rexp ((1 / 2 : ℝ) * ‖JB‖ ^ 2) * continuumUnnormZMod d μφ S φField O Jφ (ρ + α • JB) α := by
  rw [continuumUnnormZ'B, continuumUnnormZMod, ← integral_const_mul]
  congr 1; ext φ
  have hconst : (fun w ↦ rexp (-(S φ + ⟪ρ, O φ⟫ + ⟪Jφ, φField φ⟫) +
      whiteNoiseField d (α • O φ - JB) w)) =
      fun w ↦ rexp (-(S φ + ⟪ρ, O φ⟫ + ⟪Jφ, φField φ⟫)) *
        rexp (whiteNoiseField d (α • O φ - JB) w) := funext fun w ↦ exp_add _ _
  rw [hconst, integral_const_mul, integral_exp_whiteNoiseField, ← norm_sq_l2Rd_eq_integral,
    ← exp_add, ← exp_add]
  congr 1
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  simp only [continuumModifiedAction, inner_add_left, real_inner_smul_left]
  rw [real_inner_comm (O φ) JB]
  ring

theorem continuumPartitionB_eq (α : ℝ) :
    continuumPartitionB d μφ S φField O α = continuumPartitionMod d μφ S φField O α := by
  rw [continuumPartitionB, continuumUnnormZ'B_eq_gaussian_eliminated]
  simp [continuumPartitionMod]

theorem continuumZ'B_eq (Jφ JB ρ : L2Rd d) (α : ℝ) :
    continuumZ'B d μφ S φField O Jφ JB ρ α =
      rexp ((1 / 2 : ℝ) * ‖JB‖ ^ 2) * continuumZMod d μφ S φField O Jφ (ρ + α • JB) α := by
  rw [continuumZ'B, continuumUnnormZ'B_eq_gaussian_eliminated, continuumPartitionB_eq,
    continuumZMod, mul_div_assoc]

theorem continuumW'B_eq (Jφ JB ρ : L2Rd d) (α : ℝ)
    (hnum : 0 < continuumUnnormZMod d μφ S φField O Jφ (ρ + α • JB) α)
    (hden : 0 < continuumPartitionMod d μφ S φField O α) :
    continuumW'B d μφ S φField O Jφ JB ρ α =
      -(1 / 2 : ℝ) * ‖JB‖ ^ 2 + continuumWMod d μφ S φField O Jφ (ρ + α • JB) α := by
  rw [continuumW'B, continuumZ'B_eq, continuumWMod,
    log_mul (exp_pos _).ne' (show continuumZMod d μφ S φField O Jφ (ρ + α • JB) α ≠ 0 from
      (div_pos hnum hden).ne'), log_exp]
  ring

theorem continuumZ'B_zero_alpha (Jφ ρ : L2Rd d) :
    continuumZ'B d μφ S φField O Jφ 0 ρ 0 = continuumZ d μφ S φField O Jφ ρ := by
  rw [continuumZ'B_eq]
  simp only [continuumZMod, continuumPartitionMod, continuumZ, continuumPartitionS,
    continuumUnnormZMod, continuumUnnormZ, continuumModifiedAction, one_div, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero, smul_zero, add_zero,
    one_mul]
  congr 2 <;> ext φ <;> congr 1 <;> ring

theorem continuumW'B_zero_alpha (Jφ ρ : L2Rd d) :
    continuumW'B d μφ S φField O Jφ 0 ρ 0 = continuumW d μφ S φField O Jφ ρ := by
  rw [continuumW'B, continuumZ'B_zero_alpha, continuumW]

omit [MeasurableSpace Φ] in
theorem continuumModifiedAction_def (α : ℝ) (φ : Φ) :
    continuumModifiedAction d S O α φ = S φ - (α ^ 2 / 2 : ℝ) * ‖O φ‖ ^ 2 := by
  rw [continuumModifiedAction]

theorem continuumWMod_def (Jφ ρ : L2Rd d) (α : ℝ) :
    continuumWMod d μφ S φField O Jφ ρ α =
      -log (continuumZMod d μφ S φField O Jφ ρ α) := by
  rw [continuumWMod]

theorem continuumZMod_def (Jφ ρ : L2Rd d) (α : ℝ) :
    continuumZMod d μφ S φField O Jφ ρ α =
      continuumUnnormZMod d μφ S φField O Jφ ρ α /
        continuumPartitionMod d μφ S φField O α := by
  rw [continuumZMod]

theorem continuumUnnormZMod_def (Jφ ρ : L2Rd d) (α : ℝ) :
    continuumUnnormZMod d μφ S φField O Jφ ρ α =
      ∫ φ, rexp (-(continuumModifiedAction d S O α φ + ⟪Jφ, φField φ⟫ + ⟪ρ, O φ⟫)) ∂μφ := by
  rw [continuumUnnormZMod]

theorem continuumWB_def (Jφ JB : L2Rd d) (α : ℝ) :
    continuumWB d μφ S φField O Jφ JB α =
      continuumW'B d μφ S φField O Jφ JB 0 α := by
  rw [continuumWB]

theorem continuumWMod_zero_alpha (Jφ ρ : L2Rd d) :
    continuumWMod d μφ S φField O Jφ ρ 0 = continuumW d μφ S φField O Jφ ρ := by
  simp only [continuumWMod, continuumZMod, continuumW, continuumZ, continuumUnnormZMod,
    continuumUnnormZ, continuumPartitionMod, continuumPartitionS, continuumModifiedAction,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, sub_zero]
  congr 4 <;> (ext φ; congr 1; ring)

/-- Open parameter domain in `L²(ℝ^d) × L²(ℝ^d) × ℝ` on which continuum exponential moments
exist. -/
def continuumExpMomentDomain (δ η : ℝ) : Set (L2Rd d × L2Rd d × ℝ) :=
  {p | ‖p.1‖ < η ∧ ‖p.2.1‖ < η ∧ |p.2.2| < δ}

theorem mem_continuumExpMomentDomain {δ η : ℝ} {Jφ ρ : L2Rd d} {α : ℝ} :
    (Jφ, ρ, α) ∈ continuumExpMomentDomain d δ η ↔ ‖Jφ‖ < η ∧ ‖ρ‖ < η ∧ |α| < δ :=
  Iff.rfl

theorem isOpen_continuumExpMomentDomain (δ η : ℝ) :
    IsOpen (continuumExpMomentDomain d δ η) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const))

/-- Extended open parameter domain `D ⊆ L²(ℝ^d)^3 × ℝ` for `(J_φ, J_B, ρ, α)`. -/
def continuumExtMomentDomain (δ η : ℝ) : Set (L2Rd d × L2Rd d × L2Rd d × ℝ) :=
  {q | ‖q.1‖ < η ∧ ‖q.2.2.1 + q.2.2.2 • q.2.1‖ < η ∧ |q.2.2.2| < δ}

theorem mem_continuumExtMomentDomain {δ η : ℝ} {Jφ JB ρ : L2Rd d} {α : ℝ} :
    (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η ↔
      ‖Jφ‖ < η ∧ ‖ρ + α • JB‖ < η ∧ |α| < δ :=
  Iff.rfl

theorem isOpen_continuumExtMomentDomain (δ η : ℝ) :
    IsOpen (continuumExtMomentDomain d δ η) := by
  have h1 : Continuous (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦ q.1) := continuous_fst
  have h2 : Continuous (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦ q.2.2.1 + q.2.2.2 • q.2.1) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).add
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul
        (continuous_fst.comp continuous_snd))
  have h3 : Continuous (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦ q.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact (isOpen_lt (continuous_norm.comp h1) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp h2) continuous_const).inter
      (isOpen_lt (continuous_abs.comp h3) continuous_const))

private noncomputable def contZModKernel (p : L2Rd d × L2Rd d × ℝ)
    (q : ℝ × L2Rd d × L2Rd d) : ℝ :=
  rexp (-q.1 + (p.2.2 ^ 2 / 2) * ‖q.2.2‖ ^ 2 - ⟪p.1, q.2.1⟫ - ⟪p.2.1, q.2.2⟫)

private lemma iteratedFDeriv_const_add_clm_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) (L : E →L[ℝ] ℝ) (p : E) (k : ℕ) :
    iteratedFDeriv ℝ (k + 1 + 1) (fun y ↦ s + L y) p = 0 := by
  ext m
  have hfd : (fun y ↦ fderiv ℝ (fun y' ↦ s + L y') y) = fun _ ↦ L :=
    funext fun _ ↦ (L.hasFDerivAt.const_add s).fderiv
  rw [iteratedFDeriv_succ_apply_right, hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  simp

private theorem norm_iteratedFDeriv_contZModKernel_le {δ η : ℝ} (hδ : 0 < δ)
    {p : L2Rd d × L2Rd d × ℝ} (hp : p ∈ continuumExpMomentDomain d δ η)
    (q : ℝ × L2Rd d × L2Rd d) (i : ℕ) :
    let M := ‖q.2.1‖ + ‖q.2.2‖
    ‖iteratedFDeriv ℝ i (fun p' ↦ contZModKernel d p' q) p‖ ≤
      (Nat.factorial i : ℝ) * (2 + δ) ^ i *
        ((1 + M) ^ (2 * i) * rexp (-q.1 + (δ ^ 2 / 2) * ‖q.2.2‖ ^ 2 + η * M)) := by
  intro M; rcases q with ⟨s, u, v⟩; dsimp only; have hM : 0 ≤ M := by positivity
  let L : (L2Rd d × L2Rd d × ℝ) →L[ℝ] ℝ :=
    -((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ (L2Rd d) (L2Rd d × ℝ)) +
      (innerSL ℝ v).comp ((ContinuousLinearMap.fst ℝ (L2Rd d) ℝ).comp
        (ContinuousLinearMap.snd ℝ (L2Rd d) (L2Rd d × ℝ))))
  have hL_norm : ‖L‖ ≤ M := ContinuousLinearMap.opNorm_le_bound L hM fun p' ↦ by
    have h1 : |⟪u, p'.1⟫| ≤ ‖u‖ * ‖p'‖ :=
      (abs_real_inner_le_norm u p'.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le p') (norm_nonneg u))
    have h2 : |⟪v, p'.2.1⟫| ≤ ‖v‖ * ‖p'‖ :=
      (abs_real_inner_le_norm v p'.2.1).trans
        (mul_le_mul_of_nonneg_left ((norm_fst_le p'.2).trans (norm_snd_le p')) (norm_nonneg v))
    change |-(⟪u, p'.1⟫ + ⟪v, p'.2.1⟫)| ≤ M * ‖p'‖
    rw [abs_neg]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [M]; ring))
  let pα : (L2Rd d × L2Rd d × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (L2Rd d) ℝ).comp
      (ContinuousLinearMap.snd ℝ (L2Rd d) (L2Rd d × ℝ))
  have hpα : ‖pα‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p' ↦ by
    simpa [pα] using (norm_snd_le p'.2).trans (norm_snd_le p')
  let c : ℝ := (1 / 2 : ℝ) * ‖v‖ ^ 2
  have h2c : 2 * c ≤ M ^ 2 := by
    have : ‖v‖ ≤ M := le_add_of_nonneg_left (norm_nonneg u)
    calc 2 * c = ‖v‖ ^ 2 := by dsimp [c]; ring
      _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg v) this 2
  rw [show (fun p' ↦ contZModKernel d p' (s, u, v)) =
      rexp ∘ fun p' ↦ (-s + L p') + c * pα p' ^ 2 from funext fun p' ↦ by
    have hL' : L p' = -(⟪p'.1, u⟫ + ⟪p'.2.1, v⟫) := by
      simp [L, real_inner_comm]
    have hpα' : pα p' = p'.2.2 := rfl
    rw [Function.comp_apply, contZModKernel, hL', hpα']
    congr 1; dsimp only [c]; ring]
  have hp_exp : (-s + L p) + c * pα p ^ 2 ≤ -s + (δ ^ 2 / 2) * ‖v‖ ^ 2 + η * M := by
    have h1 : -⟪u, p.1⟫ ≤ η * ‖u‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm u p.1).trans
        ((mul_le_mul_of_nonneg_left hp.1.le (norm_nonneg u)).trans_eq (mul_comm _ _)))
    have h2 : -⟪v, p.2.1⟫ ≤ η * ‖v‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm v p.2.1).trans
        ((mul_le_mul_of_nonneg_left hp.2.1.le (norm_nonneg v)).trans_eq (mul_comm _ _)))
    have hL_bd : L p ≤ η * M := by
      change -(⟪u, p.1⟫ + ⟪v, p.2.1⟫) ≤ η * (‖u‖ + ‖v‖)
      linarith
    have hα2 : pα p ^ 2 ≤ δ ^ 2 := by nlinarith [abs_lt.mp hp.2.2, show pα p = p.2.2 from rfl]
    linarith [hL_bd, mul_le_mul_of_nonneg_left hα2 (by positivity : 0 ≤ c),
      show c * δ ^ 2 = (δ ^ 2 / 2) * ‖v‖ ^ 2 by dsimp [c]; ring]
  let D : ℝ := (2 + δ) * (1 + M) ^ 2
  have hD1 : 1 ≤ D := by
    have h1 : 1 ≤ 2 + δ := by linarith
    have h2 : 1 ≤ (1 + M) ^ 2 := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞ω) fun p' ↦ (-s + L p') + c * pα p' ^ 2 := by fun_prop
  have hg1_cd : ContDiff ℝ (⊤ : ℕ∞ω) fun p' ↦ -s + L p' := by fun_prop
  have hg2_cd : ContDiff ℝ (⊤ : ℕ∞ω) ((fun α : ℝ ↦ c * α ^ 2) ∘ pα) := by fun_prop
  refine (norm_iteratedFDeriv_comp_le (n := i) (N := (⊤ : ℕ∞ω)) contDiff_exp hg_cd le_top p
    (C := rexp (-s + (δ ^ 2 / 2) * ‖v‖ ^ 2 + η * M)) (D := D)
    (fun j _ ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp,
        norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.mpr hp_exp)
    (fun j hj1 _ ↦ ?_)).trans_eq (by simp only [D, mul_pow, ← pow_mul]; ring)
  have hq_norm (k : ℕ) : ‖iteratedFDeriv ℝ k ((fun α : ℝ ↦ c * α ^ 2) ∘ pα) p‖ ≤
      c * ((Nat.descFactorial 2 k : ℝ) * |pα p| ^ (2 - k)) := by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right pα (contDiff_const.mul (contDiff_id.pow 2) :
      ContDiff ℝ (↑k) fun α : ℝ ↦ c * α ^ 2) p (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.prod_const, Finset.card_fin,
      iteratedDeriv_const_mul (c := c) (f := fun α : ℝ ↦ α ^ 2) (by fun_prop), iteratedDeriv_pow,
      norm_mul, norm_of_nonneg (by positivity : 0 ≤ c), norm_mul,
      norm_of_nonneg (Nat.cast_nonneg _), norm_pow, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hpα)).trans_eq (by ring)
  rw [show (fun p' ↦ (-s + L p') + c * pα p' ^ 2) =
      (fun p' ↦ -s + L p') + ((fun α : ℝ ↦ c * α ^ 2) ∘ pα) from rfl,
    congrFun (iteratedFDeriv_add (i := j) (hg1_cd.of_le le_top) (hg2_cd.of_le le_top)) p,
    Pi.add_apply]
  have hM_le : M ≤ (1 + M) ^ 2 := by nlinarith [sq_nonneg M]
  have hM2_le : M ^ 2 ≤ (1 + M) ^ 2 := pow_le_pow_left₀ hM (by linarith) 2
  rcases j with _ | _ | k
  · omega
  · have h1L : ‖iteratedFDeriv ℝ 1 (fun p' ↦ -s + L p') p‖ ≤ M := by
      rw [norm_iteratedFDeriv_one, (L.hasFDerivAt.const_add (-s)).fderiv]
      exact hL_norm
    have h1Q : c * ((Nat.descFactorial 2 1 : ℝ) * |pα p| ^ (2 - 1)) ≤ δ * M ^ 2 := by
      rw [show (Nat.descFactorial 2 1 : ℝ) = 2 by norm_num, show (2 - 1 : ℕ) = 1 by decide, pow_one]
      have hpαp : |pα p| ≤ δ := hp.2.2.le
      calc c * (2 * |pα p|) = (2 * c) * |pα p| := by ring
        _ ≤ M ^ 2 * δ := mul_le_mul h2c hpαp (abs_nonneg _) (by positivity)
        _ = δ * M ^ 2 := mul_comm _ _
    have hδM : δ * M ^ 2 ≤ δ * (1 + M) ^ 2 := mul_le_mul_of_nonneg_left hM2_le hδ.le
    have h2M : M ≤ 2 * (1 + M) ^ 2 :=
      hM_le.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
    have hD_eq : M + δ * M ^ 2 ≤ D := by
      calc M + δ * M ^ 2 ≤ 2 * (1 + M) ^ 2 + δ * (1 + M) ^ 2 := add_le_add h2M hδM
        _ = D := by dsimp only [D]; ring
    exact ((norm_add_le _ _).trans ((add_le_add h1L ((hq_norm 1).trans h1Q)).trans hD_eq)).trans_eq
      (pow_one D).symm
  · have h2le : (Nat.descFactorial 2 (k + 1 + 1) : ℝ) * |pα p| ^ (2 - (k + 1 + 1)) ≤ 2 := by
      rcases k with _ | k <;> simp
    have h0_L : iteratedFDeriv ℝ (k + 1 + 1) (fun p' ↦ -s + L p') p = 0 :=
      iteratedFDeriv_const_add_clm_eq_zero (-s) L p k
    rw [h0_L, zero_add]
    have hDj : D ≤ D ^ (k + 1 + 1) := by
      simpa using pow_le_pow_right₀ hD1 (by omega : 1 ≤ k + 1 + 1)
    have h2c_le : 2 * c ≤ D := by
      calc 2 * c ≤ M ^ 2 := h2c
        _ ≤ (1 + M) ^ 2 := hM2_le
        _ ≤ (2 + δ) * (1 + M) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    refine (hq_norm (k + 1 + 1)).trans
      ((mul_le_mul_of_nonneg_left h2le (by positivity : 0 ≤ c)).trans ?_)
    calc c * 2 = 2 * c := mul_comm c 2
      _ ≤ D := h2c_le
      _ ≤ D ^ (k + 1 + 1) := hDj

section ExpSmoothContinuum

variable {d μφ S φField O}
  (hS : AEStronglyMeasurable S μφ) (hφF : AEStronglyMeasurable φField μφ)
  (hO : AEStronglyMeasurable O μφ)
  {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
  (hint : ∀ k : ℕ, Integrable (fun φ : Φ ↦ (1 + (‖φField φ‖ + ‖O φ‖)) ^ k *
    rexp (-S φ + (δ ^ 2 / 2) * ‖O φ‖ ^ 2 + η * (‖φField φ‖ + ‖O φ‖))) μφ)
include hS hφF hO hδ hη hint

omit hη in
theorem contDiffOn_continuumUnnormZMod :
    ContDiffOn ℝ ∞ (fun p : L2Rd d × L2Rd d × ℝ ↦
      continuumUnnormZMod d μφ S φField O p.1 p.2.1 p.2.2) (continuumExpMomentDomain d δ η) := by
  let G : (L2Rd d × L2Rd d × ℝ) × (ℝ × L2Rd d × L2Rd d) → ℝ :=
    fun pq ↦ contZModKernel d pq.1 pq.2
  have hG : ContDiff ℝ ∞ G := by
    unfold G contZModKernel
    have h1 : ContDiff ℝ ∞ (fun pq : (L2Rd d × L2Rd d × ℝ) × (ℝ × L2Rd d × L2Rd d) ↦
        -pq.2.1 + (pq.1.2.2 ^ 2 / 2) * ‖pq.2.2.2‖ ^ 2) :=
      (contDiff_fst.comp contDiff_snd).neg.add
        (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).pow 2 |>.div_const 2).mul
          ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).norm_sq ℝ))
    have h2 : ContDiff ℝ ∞ (fun pq : (L2Rd d × L2Rd d × ℝ) × (ℝ × L2Rd d × L2Rd d) ↦
        ⟪pq.1.1, pq.2.2.1⟫) :=
      (contDiff_fst.comp contDiff_fst).inner ℝ
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    have h3 : ContDiff ℝ ∞ (fun pq : (L2Rd d × L2Rd d × ℝ) × (ℝ × L2Rd d × L2Rd d) ↦
        ⟪pq.1.2.1, pq.2.2.2⟫) :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).inner ℝ
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact ((h1.sub h2).sub h3).exp
  let L_inl : (L2Rd d × L2Rd d × ℝ) →L[ℝ] (L2Rd d × L2Rd d × ℝ) × (ℝ × L2Rd d × L2Rd d) :=
    ContinuousLinearMap.inl ℝ (L2Rd d × L2Rd d × ℝ) (ℝ × L2Rd d × L2Rd d)
  let aff (q : ℝ × L2Rd d × L2Rd d) :
      (L2Rd d × L2Rd d × ℝ) →ᴬ[ℝ] (L2Rd d × L2Rd d × ℝ) × (ℝ × L2Rd d × L2Rd d) :=
    { toFun := fun p ↦ (p, q), linear := L_inl.toLinearMap,
      map_vadd' := fun _ _ ↦ by simp [L_inl, vadd_eq_add], cont := by fun_prop }
  let ser (p : L2Rd d × L2Rd d × ℝ) (φ : Φ) (i : ℕ) :=
    (iteratedFDeriv ℝ i G (p, (S φ, φField φ, O φ))).compContinuousLinearMap fun _ ↦ L_inl
  have hcomp (φ : Φ) : HasFTaylorSeriesUpToOn (∞ : ℕ∞ω)
      (fun p' ↦ contZModKernel d p' (S φ, φField φ, O φ)) (ser · φ) Set.univ := by
    have h0 := (((hG.ftaylorSeries).hasFTaylorSeriesUpToOn Set.univ).comp_continuousAffineMap
      (aff (S φ, φField φ, O φ))).of_le (m := (∞ : ℕ∞ω)) (by simp)
    rw [Set.preimage_univ] at h0
    exact h0.congr_series fun k _ p' _ ↦ by
      change (ftaylorSeries ℝ G (p', (S φ, φField φ, O φ)) k).compContinuousLinearMap
        (fun _ ↦ L_inl) = _
      dsimp only [ser]; rw [hG.ftaylorSeries.eq_iteratedFDeriv (by simp)]
  have hm_tri : AEStronglyMeasurable (fun φ ↦ (S φ, φField φ, O φ)) μφ :=
    hS.prodMk (hφF.prodMk hO)
  refine (hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μφ) (n := (∞ : ℕ∞ω))
    (isOpen_continuumExpMomentDomain d δ η)
    (fun p _ i _ ↦ ((ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
      ((hG.continuous_iteratedFDeriv (by simp)).comp
        (Continuous.prodMk_right p))).comp_aestronglyMeasurable hm_tri)
    (Filter.Eventually.of_forall fun φ p hp i _ ↦ by
      change ‖ser p φ i‖ ≤ _
      rw [(hasFTaylorSeriesUpToOn_univ_iff.mp (hcomp φ)).eq_iteratedFDeriv (by simp) p]
      exact norm_iteratedFDeriv_contZModKernel_le d hδ hp _ i)
    (fun i _ ↦ (hint (2 * i)).const_mul ((Nat.factorial i : ℝ) * (2 + δ) ^ i))
    (Filter.Eventually.of_forall fun φ ↦ (hcomp φ).mono (Set.subset_univ _))).contDiffOn.congr
    fun p _ ↦ by
      simp only [continuumUnnormZMod, continuumModifiedAction, contZModKernel]
      congr 1; ext φ; congr 1; ring

omit hη in
theorem integrable_contZModKernel {Jφ ρ : L2Rd d} {α : ℝ}
    (hp : (Jφ, ρ, α) ∈ continuumExpMomentDomain d δ η) :
    Integrable (fun φ : Φ ↦
      rexp (-(continuumModifiedAction d S O α φ + ⟪Jφ, φField φ⟫ + ⟪ρ, O φ⟫))) μφ := by
  have heq : (fun φ : Φ ↦
      rexp (-(continuumModifiedAction d S O α φ + ⟪Jφ, φField φ⟫ + ⟪ρ, O φ⟫))) =
      fun φ ↦ contZModKernel d (Jφ, ρ, α) (S φ, φField φ, O φ) := funext fun φ ↦ by
    simp only [contZModKernel, continuumModifiedAction]; congr 1; ring
  rw [heq]
  have hm : AEStronglyMeasurable
      (fun φ ↦ contZModKernel d (Jφ, ρ, α) (S φ, φField φ, O φ)) μφ := by
    have hm_tri : AEStronglyMeasurable (fun φ ↦ (S φ, φField φ, O φ)) μφ :=
      hS.prodMk (hφF.prodMk hO)
    have hcont : Continuous (fun q : ℝ × L2Rd d × L2Rd d ↦ contZModKernel d (Jφ, ρ, α) q) := by
      unfold contZModKernel; fun_prop
    exact hcont.comp_aestronglyMeasurable hm_tri
  refine (hint 0).mono' hm (Filter.Eventually.of_forall fun φ ↦ ?_)
  have h0 := norm_iteratedFDeriv_contZModKernel_le d hδ hp (S φ, φField φ, O φ) 0
  simpa only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_zero,
    mul_one, one_mul] using h0

omit hη in
theorem continuumUnnormZMod_pos {Jφ ρ : L2Rd d} {α : ℝ}
    (hp : (Jφ, ρ, α) ∈ continuumExpMomentDomain d δ η)
    (hμφ : μφ ≠ 0) :
    0 < continuumUnnormZMod d μφ S φField O Jφ ρ α := by
  rw [continuumUnnormZMod, integral_pos_iff_support_of_nonneg (fun _ ↦ (exp_pos _).le)
      (integrable_contZModKernel hS hφF hO hδ hint hp),
    Function.support_eq_iff (s := Set.univ).mpr ⟨fun _ _ ↦ (exp_pos _).ne', by simp⟩]
  exact Measure.measure_univ_pos.mpr hμφ

theorem continuumPartitionMod_pos {α : ℝ} (hα : |α| < δ) (hμφ : μφ ≠ 0) :
    0 < continuumPartitionMod d μφ S φField O α :=
  continuumUnnormZMod_pos hS hφF hO hδ hint ⟨by simpa, by simpa, hα⟩ hμφ

theorem contDiffOn_continuumWMod (hμφ : μφ ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : L2Rd d × L2Rd d × ℝ ↦
      continuumWMod d μφ S φField O p.1 p.2.1 p.2.2) (continuumExpMomentDomain d δ η) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : L2Rd d × L2Rd d × ℝ ↦
      log (continuumUnnormZMod d μφ S φField O p.1 p.2.1 p.2.2))
      (continuumExpMomentDomain d δ η) :=
    (contDiffOn_continuumUnnormZMod hS hφF hO hδ hint).log fun _ hp ↦
      (continuumUnnormZMod_pos hS hφF hO hδ hint hp hμφ).ne'
  have h2 : ContDiffOn ℝ ∞ (fun p : L2Rd d × L2Rd d × ℝ ↦
      log (continuumPartitionMod d μφ S φField O p.2.2))
      (continuumExpMomentDomain d δ η) := by
    have hf : ContDiff ℝ ∞ (fun α : ℝ ↦ ((0 : L2Rd d), (0 : L2Rd d), α)) :=
      contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    have h0_eq : (fun α : ℝ ↦ continuumUnnormZMod d μφ S φField O 0 0 α) =
        (fun p : L2Rd d × L2Rd d × ℝ ↦ continuumUnnormZMod d μφ S φField O p.1 p.2.1 p.2.2) ∘
          (fun α : ℝ ↦ ((0 : L2Rd d), (0 : L2Rd d), α)) := rfl
    have h0 : ContDiffOn ℝ ∞ (fun α : ℝ ↦
        continuumUnnormZMod d μφ S φField O 0 0 α) {α | |α| < δ} := by
      rw [h0_eq]
      exact (contDiffOn_continuumUnnormZMod hS hφF hO hδ hint).comp hf.contDiffOn
        fun α hα ↦ ⟨by simpa, by simpa, hα⟩
    have hcomp : ContDiffOn ℝ ∞ (fun α : ℝ ↦
        log (continuumUnnormZMod d μφ S φField O 0 0 α)) {α | |α| < δ} :=
      h0.log fun α hα ↦ (continuumPartitionMod_pos hS hφF hO hδ hη hint hα hμφ).ne'
    have hg : ContDiff ℝ ∞ (fun p : L2Rd d × L2Rd d × ℝ ↦ p.2.2) :=
      contDiff_snd.comp contDiff_snd
    have hp_eq : (fun p : L2Rd d × L2Rd d × ℝ ↦
        log (continuumPartitionMod d μφ S φField O p.2.2)) =
        (fun α : ℝ ↦ log (continuumUnnormZMod d μφ S φField O 0 0 α)) ∘
          fun p : L2Rd d × L2Rd d × ℝ ↦ p.2.2 := rfl
    rw [hp_eq]
    exact hcomp.comp hg.contDiffOn fun _ hp ↦ hp.2.2
  refine ((h1.sub h2).neg).congr fun p hp ↦ ?_
  have h1p := continuumUnnormZMod_pos hS hφF hO hδ hint hp hμφ
  have h2p := continuumPartitionMod_pos hS hφF hO hδ hη hint hp.2.2 hμφ
  rw [continuumPartitionMod] at h2p
  rw [continuumWMod, continuumZMod, continuumPartitionMod, log_div h1p.ne' h2p.ne']

theorem contDiffOn_continuumW'B (hμφ : μφ ≠ 0) :
    ContDiffOn ℝ ∞ (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦
      continuumW'B d μφ S φField O q.1 q.2.1 q.2.2.1 q.2.2.2)
      (continuumExtMomentDomain d δ η) := by
  have hmap : MapsTo (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦
      (q.1, q.2.2.1 + q.2.2.2 • q.2.1, q.2.2.2))
      (continuumExtMomentDomain d δ η) (continuumExpMomentDomain d δ η) :=
    fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2⟩
  have hq_cd : ContDiffOn ℝ ∞ (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦
      -(1 / 2 : ℝ) * ‖q.2.1‖ ^ 2) (continuumExtMomentDomain d δ η) :=
    (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)).contDiffOn
  have hlin_cd : ContDiff ℝ ∞ (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦
      (q.1, q.2.2.1 + q.2.2.2 • q.2.1, q.2.2.2)) :=
    contDiff_fst.prodMk
      (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).smul
          (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  refine (hq_cd.add ((contDiffOn_continuumWMod hS hφF hO hδ hη hint hμφ).comp
    hlin_cd.contDiffOn hmap)).congr fun q hq ↦ ?_
  exact continuumW'B_eq d μφ S φField O q.1 q.2.1 q.2.2.1 q.2.2.2
    (continuumUnnormZMod_pos hS hφF hO hδ hint (hmap hq) hμφ)
    (continuumPartitionMod_pos hS hφF hO hδ hη hint hq.2.2 hμφ)

/-- Continuity boundary limit of continuum `W'_B` as `ρ → 0` (Eq. (28)). -/
theorem tendsto_continuumW'B_zero_rho (hμφ : μφ ≠ 0) {Jφ JB : L2Rd d} {α : ℝ}
    (hmem : (Jφ, JB, 0, α) ∈ continuumExtMomentDomain d δ η) :
    Tendsto (fun p : L2Rd d × ℝ ↦ continuumW'B d μφ S φField O Jφ JB p.1 p.2)
      (𝓝 (0, α)) (𝓝 (continuumWB d μφ S φField O Jφ JB α)) := by
  have ht := ((contDiffOn_continuumW'B hS hφF hO hδ hη hint hμφ).continuousOn.continuousAt
    ((isOpen_continuumExtMomentDomain d δ η).mem_nhds hmem)).tendsto.comp
    (by fun_prop : ContinuousAt (fun p : L2Rd d × ℝ ↦ (Jφ, JB, p.1, p.2)) (0, α)).tendsto
  rw [Function.comp_def] at ht
  exact ht

/-- Continuity boundary limit of continuum `W'_B` as `(J_B, α) → (0, 0)` (Eq. (28)). -/
theorem tendsto_continuumW'B_zero_alpha (hμφ : μφ ≠ 0) {Jφ ρ : L2Rd d}
    (hmem : (Jφ, 0, ρ, 0) ∈ continuumExtMomentDomain d δ η) :
    Tendsto (fun p : L2Rd d × ℝ ↦ continuumW'B d μφ S φField O Jφ p.1 ρ p.2)
      (𝓝 (0, 0)) (𝓝 (continuumW d μφ S φField O Jφ ρ)) := by
  have ht := ((contDiffOn_continuumW'B hS hφF hO hδ hη hint hμφ).continuousOn.continuousAt
    ((isOpen_continuumExtMomentDomain d δ η).mem_nhds hmem)).tendsto.comp
    (by fun_prop : ContinuousAt (fun p : L2Rd d × ℝ ↦ (Jφ, p.1, ρ, p.2)) (0, 0)).tendsto
  rw [Function.comp_def] at ht
  rwa [continuumW'B_zero_alpha] at ht

/-- **Continuum Fréchet Ward Identity for `W'_B` (Eq. (27))**:
For all `(J_φ, J_B, ρ, α)` in `continuumExtMomentDomain` and EVERY test direction `h ∈ L²(ℝ^d)`:
`-⟪J_B, h⟫ = D_{J_B} W'_B(h) - α D_ρ W'_B(h)`. -/
theorem continuum_ward_identity_W'B_fderiv (hμφ : μφ ≠ 0) {Jφ JB ρ : L2Rd d} {α : ℝ}
    (hmem : (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η) (h : L2Rd d) :
    -⟪JB, h⟫ = fderiv ℝ (fun JB' ↦ continuumW'B d μφ S φField O Jφ JB' ρ α) JB h -
      α * fderiv ℝ (fun ρ' ↦ continuumW'B d μφ S φField O Jφ JB ρ' α) ρ h := by
  have hG_cd : ContDiffAt ℝ ∞ (fun p : L2Rd d × L2Rd d × ℝ ↦
      continuumWMod d μφ S φField O p.1 p.2.1 p.2.2) (Jφ, ρ + α • JB, α) :=
    (contDiffOn_continuumWMod hS hφF hO hδ hη hint hμφ).contDiffAt
      ((isOpen_continuumExpMomentDomain d δ η).mem_nhds ⟨hmem.1, hmem.2.1, hmem.2.2⟩)
  have hG_diff : DifferentiableAt ℝ (fun r ↦ continuumWMod d μφ S φField O Jφ r α)
      (ρ + α • JB) := by
    simpa only [Function.comp_def] using (hG_cd.differentiableAt (by simp)).comp (ρ + α • JB)
      (by fun_prop : DifferentiableAt ℝ (fun r : L2Rd d ↦ (Jφ, r, α)) (ρ + α • JB))
  have hW' {JB' ρ'} (hq : (Jφ, JB', ρ', α) ∈ continuumExtMomentDomain d δ η) :
      continuumW'B d μφ S φField O Jφ JB' ρ' α =
        -(1 / 2 : ℝ) * ‖JB'‖ ^ 2 + continuumWMod d μφ S φField O Jφ (ρ' + α • JB') α :=
    continuumW'B_eq d μφ S φField O Jφ JB' ρ' α
      (continuumUnnormZMod_pos hS hφF hO hδ hint ⟨hq.1, hq.2.1, hq.2.2⟩ hμφ)
      (continuumPartitionMod_pos hS hφF hO hδ hη hint hq.2.2 hμφ)
  have hopen := (isOpen_continuumExtMomentDomain d δ η).mem_nhds hmem
  have hJB_ev : (fun JB' ↦ continuumW'B d μφ S φField O Jφ JB' ρ α) =ᶠ[𝓝 JB]
      fun JB' ↦ -(1 / 2 : ℝ) * ‖JB'‖ ^ 2 + continuumWMod d μφ S φField O Jφ (ρ + α • JB') α :=
    Filter.Eventually.mono
      ((by fun_prop : Continuous fun JB' : L2Rd d ↦ (Jφ, JB', ρ, α)).continuousAt.preimage_mem_nhds
        hopen) fun _ hq ↦ hW' hq
  have hρ_ev : (fun ρ' ↦ continuumW'B d μφ S φField O Jφ JB ρ' α) =ᶠ[𝓝 ρ]
      fun ρ' ↦ -(1 / 2 : ℝ) * ‖JB‖ ^ 2 + continuumWMod d μφ S φField O Jφ (ρ' + α • JB) α :=
    Filter.Eventually.mono
      ((by fun_prop : Continuous fun ρ' : L2Rd d ↦ (Jφ, JB, ρ', α)).continuousAt.preimage_mem_nhds
        hopen) fun _ hq ↦ hW' hq
  have hnorm_d : HasFDerivAt (fun JB' : L2Rd d ↦ -(1 / 2 : ℝ) * ‖JB'‖ ^ 2) (-innerSL ℝ JB) JB := by
    convert (hasStrictFDerivAt_norm_sq JB).hasFDerivAt.const_mul (-(1 / 2 : ℝ)) using 1
    ext v; simp [innerSL_apply_apply]
  have h1' : HasFDerivAt
      (fun JB' ↦ -(1 / 2 : ℝ) * ‖JB'‖ ^ 2 + continuumWMod d μφ S φField O Jφ (ρ + α • JB') α)
      (-innerSL ℝ JB + (fderiv ℝ (fun r ↦ continuumWMod d μφ S φField O Jφ r α)
        (ρ + α • JB)).comp (α • ContinuousLinearMap.id ℝ (L2Rd d))) JB := by
    convert hnorm_d.add (hG_diff.hasFDerivAt.comp JB
      ((α • ContinuousLinearMap.id ℝ (L2Rd d)).hasFDerivAt.const_add ρ)) using 1
    rfl
  have h2' : HasFDerivAt
      (fun ρ' ↦ -(1 / 2 : ℝ) * ‖JB‖ ^ 2 + continuumWMod d μφ S φField O Jφ (ρ' + α • JB) α)
      ((fderiv ℝ (fun r ↦ continuumWMod d μφ S φField O Jφ r α) (ρ + α • JB)).comp
        (ContinuousLinearMap.id ℝ (L2Rd d))) ρ :=
    (hG_diff.hasFDerivAt.comp ρ ((ContinuousLinearMap.id ℝ (L2Rd d)).hasFDerivAt.add_const
      (α • JB))).const_add (-(1 / 2 : ℝ) * ‖JB‖ ^ 2)
  rw [hJB_ev.fderiv_eq, hρ_ev.fderiv_eq, h1'.fderiv, h2'.fderiv]
  simp [innerSL_apply_apply, smul_eq_mul]

end ExpSmoothContinuum

end ContinuumGeneratingFunctionals
end Papers.arxiv_2501_17138

