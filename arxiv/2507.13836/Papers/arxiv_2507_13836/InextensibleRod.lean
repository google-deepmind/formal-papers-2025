module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13836.ElasticGeodesics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2507_13836.IntegralCalculusHelpers

/-!
# Inextensible Elastic Rod on `H² × H¹ × L²`

Formalization under standard Lean axioms of Section 6.3 in
Laura Weigl, Ronny Bergmann, and Anton Schiela, *"Newton's method for nonlinear mappings into
vector bundles Part II: Application to Variational Problems"* (`arXiv:2507.13836v1`) on the mixed
Sobolev space `H2Curve 1 d × H1Curve 1 d × L2Curve 1 d = H²([0, 1]; ℝ^d) × H¹([0, 1]; ℝ^d) ×
L²([0, 1]; ℝ^d)`.

## Main declarations

- `IsInextensibleRod`, `IsRodBoundaryValid`: inextensibility and clamped sphere boundary
  conditions on `H2Curve 1 d` and `H1Curve 1 d`.
- `rodBendingEnergy`, `rodMixedEnergy`, `rodBendingEnergy_eq_rodMixedEnergy`, `rodLagrangian`,
  `rodLagrangian_eq_rodMixedEnergy`: pure and mixed bending formulations.
- `rodResidual`, `rodEuclideanDeriv`, `rodConnectionTerm`, `rodConnectionTermLiteral`,
  `rodResidual_connection_eq`, `rodConnectionTerm_one_eq_literal`, `hasDerivAt_rodResidual`,
  `rodConnectionTerm_ne_without_stiffness`: equilibrium system, covariant Newton derivative
  decomposition on `H² × H¹ × L²`, and stiffness-factor verification.
- `rodInitY0`, `rodInitY1`, `rodInitV0`, `rodInitV1`, `rodInitV0_mem_sphere`,
  `rodInitV1_mem_sphere`: experimental boundary vectors.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`),
Section 6.3 (lines 909–1073).

## Formalization Notes

- In `contentMain.tex` (`arXiv:2507.13836v1`), Section 6.3, unnumbered display at line 972, the
  displayed connection contribution omits the flexural stiffness factor `σ(s)` multiplying
  `⟪v'(s), (P'(v(s)) δv(s) φ_v(s))'⟫` when evaluating the second component of the mixed system at
  `(0, P'(v) δv φ_v, 0)`. In the numerical experiment at line 976 (`σ ≡ 1`), both formulas agree
  (`rodConnectionTerm_one_eq_literal`). For general stiffness satisfying `0 < σ̲ ≤ σ(s) < σ̄` (such
  as `σ ≡ 2` with `σ̲ = 1`, `σ̄ = 3`), `rodConnectionTerm_ne_without_stiffness` proves that the
  directional derivative uses the `σ`-weighted term `rodConnectionTerm` rather than the unscaled
  `rodConnectionTermLiteral`.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped InnerProductSpace Manifold Topology

namespace Papers.arxiv_2507_13836

/-! ### Inextensible elastic rod -/

section InextensibleRod

private lemma ae_uIoc_of_ae_Ioo_rod {E : Type*} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 → f s = g s := by
  have h1 : ∀ᵐ s ∂volume.restrict (Set.uIoc (0 : ℝ) 1), f s = g s := by
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact h
  exact (ae_restrict_iff' measurableSet_uIoc).mp h1

private lemma memLp_smul_of_continuous {d : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun s ↦ σ s • u s) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine memLp_Ioo_of_norm_le_sum 0 M 0
    ((hσ.aestronglyMeasurable (μ := μ0)).smul hu.aestronglyMeasurable) hu hu ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_smul, Real.norm_eq_abs]
  exact ((mul_le_mul_of_nonneg_right (hM s (Ioo_subset_Icc_self hs))
    (norm_nonneg _))).trans_eq (by ring)

private lemma intervalIntegrable_smul_inner_of_memLp {d : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    {u w : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hw : MemLp w 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun s ↦ σ s * ⟪u s, w s⟫_ℝ) volume 0 1 := by
  have h := intervalIntegrable_inner_of_memLp zero_le_one (memLp_smul_of_continuous hσ hu) hw
  simpa only [inner_smul_left, RCLike.conj_to_real] using h

private lemma integrableOn_inner_cont_l2 {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (g : L2Curve 1 d) :
    IntervalIntegrable (fun s ↦ ⟪(g : ℝ → EuclideanSpace ℝ (Fin d)) s, f s⟫_ℝ) volume 0 1 := by
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hf_mem : MemLp f 2 μ0 := by
    have : IsFiniteMeasure μ0 := ⟨by simp [μ0]⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    refine (memLp_const M).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hM s (Ioo_subset_Icc_self hs)
  exact intervalIntegrable_inner_of_memLp zero_le_one (Lp.memLp g) hf_mem

/-- Pointwise inextensibility constraint `y'(s) ∈ S(0, 1)` for all `s ∈ [0, 1]` on
`y : H2Curve 1 d`. -/
def IsInextensibleRod {d : ℕ} (y : H2Curve 1 d) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, h2CurveDerivExtVal zero_lt_one y s ∈
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Definitional formula for `IsInextensibleRod`. -/
theorem isInextensibleRod_def {d : ℕ} (y : H2Curve 1 d) :
    IsInextensibleRod y =
      ∀ s ∈ Set.Icc (0 : ℝ) 1, h2CurveDerivExtVal zero_lt_one y s ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by rfl

/-- Characterization of `IsInextensibleRod`. -/
theorem isInextensibleRod_iff {d : ℕ} (y : H2Curve 1 d) :
    IsInextensibleRod y ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, h2CurveDerivExtVal zero_lt_one y s ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by exact Iff.rfl

/-- Clamped boundary conditions `y(0) = y_a`, `y(1) = y_b`, `v(0) = v_a`, `v(1) = v_b` with
unit-sphere tangent directions `v(s) ∈ S(0, 1)` along `[0, 1]` for the mixed rod problem on
`H2Curve 1 d × H1Curve 1 d`. -/
def IsRodBoundaryValid {d : ℕ} (ya yb va vb : EuclideanSpace ℝ (Fin d))
    (y : H2Curve 1 d) (v : H1Curve 1 d) : Prop :=
  h2CurveExtVal zero_lt_one y 0 = ya ∧ h2CurveExtVal zero_lt_one y 1 = yb ∧
    h1CurveExtVal zero_lt_one v 0 = va ∧ h1CurveExtVal zero_lt_one v 1 = vb ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, h1CurveExtVal zero_lt_one v s ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Definitional formula for `IsRodBoundaryValid`. -/
theorem isRodBoundaryValid_def {d : ℕ} (ya yb va vb : EuclideanSpace ℝ (Fin d))
    (y : H2Curve 1 d) (v : H1Curve 1 d) :
    IsRodBoundaryValid ya yb va vb y v =
      (h2CurveExtVal zero_lt_one y 0 = ya ∧ h2CurveExtVal zero_lt_one y 1 = yb ∧
        h1CurveExtVal zero_lt_one v 0 = va ∧ h1CurveExtVal zero_lt_one v 1 = vb ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, h1CurveExtVal zero_lt_one v s ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by rfl

/-- Characterization of `IsRodBoundaryValid`. -/
theorem isRodBoundaryValid_iff {d : ℕ} (ya yb va vb : EuclideanSpace ℝ (Fin d))
    (y : H2Curve 1 d) (v : H1Curve 1 d) :
    IsRodBoundaryValid ya yb va vb y v ↔
      h2CurveExtVal zero_lt_one y 0 = ya ∧ h2CurveExtVal zero_lt_one y 1 = yb ∧
        h1CurveExtVal zero_lt_one v 0 = va ∧ h1CurveExtVal zero_lt_one v 1 = vb ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, h1CurveExtVal zero_lt_one v s ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by exact Iff.rfl

/-- Pure bending energy `(1 / 2) * ∫₀¹ σ(s) ‖y''(s)‖² ds` of an inextensible elastic rod
`y : H2Curve 1 d`. -/
noncomputable def rodBendingEnergy {d : ℕ} (σ : ℝ → ℝ) (y : H2Curve 1 d) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, σ s * ‖h2CurveSecondDeriv y s‖ ^ 2

/-- Definitional formula for `rodBendingEnergy`. -/
theorem rodBendingEnergy_def {d : ℕ} (σ : ℝ → ℝ) (y : H2Curve 1 d) :
    rodBendingEnergy σ y =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, σ s * ‖h2CurveSecondDeriv y s‖ ^ 2 := by rfl

/-- Mixed bending energy `(1 / 2) * ∫₀¹ σ(s) ‖v'(s)‖² ds` on `v : H1Curve 1 d`. -/
noncomputable def rodMixedEnergy {d : ℕ} (σ : ℝ → ℝ) (v : H1Curve 1 d) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, σ s * ‖h1CurveVel v s‖ ^ 2

/-- Definitional formula for `rodMixedEnergy`. -/
theorem rodMixedEnergy_def {d : ℕ} (σ : ℝ → ℝ) (v : H1Curve 1 d) :
    rodMixedEnergy σ v = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, σ s * ‖h1CurveVel v s‖ ^ 2 := by rfl

/-- Under the kinematic constraint `y' = v` on `[0, 1]`, `rodBendingEnergy` equals
`rodMixedEnergy`. -/
theorem rodBendingEnergy_eq_rodMixedEnergy {d : ℕ} {σ : ℝ → ℝ} {y : H2Curve 1 d} {v : H1Curve 1 d}
    (hkin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      h2CurveDerivExtVal zero_lt_one y s = h1CurveExtVal zero_lt_one v s) :
    rodBendingEnergy σ y = rodMixedEnergy σ v := by
  rw [rodBendingEnergy_def, rodMixedEnergy_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hSecondAE : h2CurveSecondDeriv y =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h1CurveVel v := by
    filter_upwards [ae_hasDerivAt_h2CurveDerivExtVal zero_lt_one y,
      ae_hasDerivAt_h1CurveExtVal zero_lt_one v,
      ae_restrict_mem measurableSet_Ioo] with s hys hvs hs
    have hnhds : h2CurveDerivExtVal zero_lt_one y =ᶠ[𝓝 s] h1CurveExtVal zero_lt_one v :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦
        hkin t (Ioo_subset_Icc_self ht)
    exact (hys.congr_of_eventuallyEq hnhds.symm).unique hvs
  filter_upwards [ae_uIoc_of_ae_Ioo_rod hSecondAE] with s hs hsmem
  rw [hs hsmem]

/-- Mixed Lagrangian `L(y, v, λ) = ∫₀¹ ((1/2) σ(s) ‖v'(s)‖² + ⟪λ(s), y'(s) - v(s)⟫) ds` on
`H2Curve 1 d × H1Curve 1 d × L2Curve 1 d`. -/
noncomputable def rodLagrangian {d : ℕ} (σ : ℝ → ℝ) (y : H2Curve 1 d) (v : H1Curve 1 d)
    (lam : L2Curve 1 d) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    ((1 / 2 : ℝ) * σ s * ‖h1CurveVel v s‖ ^ 2 +
      ⟪lam s, h2CurveDerivExtVal zero_lt_one y s - h1CurveExtVal zero_lt_one v s⟫_ℝ)

/-- Definitional formula for `rodLagrangian`. -/
theorem rodLagrangian_def {d : ℕ} (σ : ℝ → ℝ) (y : H2Curve 1 d) (v : H1Curve 1 d)
    (lam : L2Curve 1 d) :
    rodLagrangian σ y v lam =
      ∫ s in (0 : ℝ)..1,
        ((1 / 2 : ℝ) * σ s * ‖h1CurveVel v s‖ ^ 2 +
          ⟪lam s, h2CurveDerivExtVal zero_lt_one y s - h1CurveExtVal zero_lt_one v s⟫_ℝ) := by rfl

/-- Under the kinematic constraint `y' = v` on `[0, 1]`, `rodLagrangian` reduces to
`rodMixedEnergy` for every multiplier field `λ : L2Curve 1 d`. -/
theorem rodLagrangian_eq_rodMixedEnergy {d : ℕ} {σ : ℝ → ℝ} {y : H2Curve 1 d} {v : H1Curve 1 d}
    (lam : L2Curve 1 d)
    (hkin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      h2CurveDerivExtVal zero_lt_one y s = h1CurveExtVal zero_lt_one v s) :
    rodLagrangian σ y v lam = rodMixedEnergy σ v := by
  rw [rodLagrangian_def, rodMixedEnergy_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  simp [hkin s hs, mul_assoc]

/-- Mixed equilibrium residual `F(y, v, λ)(φ_y, φ_v, φ_λ)` for the inextensible elastic rod on
`H2Curve 1 d × H1Curve 1 d × L2Curve 1 d`. -/
noncomputable def rodResidual {d : ℕ} (σ : ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (y : H2Curve 1 d) (v : H1Curve 1 d) (lam : L2Curve 1 d)
    (φy : H2Curve 1 d) (φv : H1Curve 1 d) (φlam : L2Curve 1 d) : ℝ :=
  (∫ s in (0 : ℝ)..1,
      (ω (h2CurveExtVal zero_lt_one y s) (h2CurveExtVal zero_lt_one φy s) +
        ⟪lam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ)) +
    (∫ s in (0 : ℝ)..1,
      (σ s * ⟪h1CurveVel v s, h1CurveVel φv s⟫_ℝ -
        ⟪lam s, h1CurveExtVal zero_lt_one φv s⟫_ℝ)) +
    ∫ s in (0 : ℝ)..1,
      ⟪φlam s, h2CurveDerivExtVal zero_lt_one y s - h1CurveExtVal zero_lt_one v s⟫_ℝ

/-- Definitional formula for `rodResidual`. -/
theorem rodResidual_def {d : ℕ} (σ : ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (y : H2Curve 1 d) (v : H1Curve 1 d) (lam : L2Curve 1 d)
    (φy : H2Curve 1 d) (φv : H1Curve 1 d) (φlam : L2Curve 1 d) :
    rodResidual σ ω y v lam φy φv φlam =
      (∫ s in (0 : ℝ)..1,
          (ω (h2CurveExtVal zero_lt_one y s) (h2CurveExtVal zero_lt_one φy s) +
            ⟪lam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ)) +
        (∫ s in (0 : ℝ)..1,
          (σ s * ⟪h1CurveVel v s, h1CurveVel φv s⟫_ℝ -
            ⟪lam s, h1CurveExtVal zero_lt_one φv s⟫_ℝ)) +
        ∫ s in (0 : ℝ)..1,
          ⟪φlam s, h2CurveDerivExtVal zero_lt_one y s - h1CurveExtVal zero_lt_one v s⟫_ℝ := by rfl

/-- Euclidean derivative `F'_{\mathbb{R}^9}(y, v, λ)(δy, δv, δλ)(φ_y, φ_v, φ_λ)` on
`H2Curve 1 d × H1Curve 1 d × L2Curve 1 d`. -/
noncomputable def rodEuclideanDeriv {d : ℕ} (σ : ℝ → ℝ)
    (ω' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (y δy : H2Curve 1 d) (δv : H1Curve 1 d) (δlam : L2Curve 1 d)
    (φy : H2Curve 1 d) (φv : H1Curve 1 d) (φlam : L2Curve 1 d) : ℝ :=
  (∫ s in (0 : ℝ)..1,
      (ω' (h2CurveExtVal zero_lt_one y s) (h2CurveExtVal zero_lt_one δy s)
          (h2CurveExtVal zero_lt_one φy s) +
        ⟪δlam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ)) +
    (∫ s in (0 : ℝ)..1,
      (σ s * ⟪h1CurveVel δv s, h1CurveVel φv s⟫_ℝ -
        ⟪δlam s, h1CurveExtVal zero_lt_one φv s⟫_ℝ)) +
    ∫ s in (0 : ℝ)..1,
      (⟪φlam s, h2CurveDerivExtVal zero_lt_one δy s⟫_ℝ -
        ⟪φlam s, h1CurveExtVal zero_lt_one δv s⟫_ℝ)

/-- Definitional formula for `rodEuclideanDeriv`. -/
theorem rodEuclideanDeriv_def {d : ℕ} (σ : ℝ → ℝ)
    (ω' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (y δy : H2Curve 1 d) (δv : H1Curve 1 d) (δlam : L2Curve 1 d)
    (φy : H2Curve 1 d) (φv : H1Curve 1 d) (φlam : L2Curve 1 d) :
    rodEuclideanDeriv σ ω' y δy δv δlam φy φv φlam =
      (∫ s in (0 : ℝ)..1,
          (ω' (h2CurveExtVal zero_lt_one y s) (h2CurveExtVal zero_lt_one δy s)
              (h2CurveExtVal zero_lt_one φy s) +
            ⟪δlam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ)) +
        (∫ s in (0 : ℝ)..1,
          (σ s * ⟪h1CurveVel δv s, h1CurveVel φv s⟫_ℝ -
            ⟪δlam s, h1CurveExtVal zero_lt_one φv s⟫_ℝ)) +
        ∫ s in (0 : ℝ)..1,
          (⟪φlam s, h2CurveDerivExtVal zero_lt_one δy s⟫_ℝ -
            ⟪φlam s, h1CurveExtVal zero_lt_one δv s⟫_ℝ) := by rfl

/-- Stiffness-weighted connection contribution `∫₀¹ (σ(s) ⟪v'(s), (P'(v(s))δv(s)φ_v(s))'⟫ -
⟪λ(s), P'(v(s))δv(s)φ_v(s)⟫) ds` evaluated via `bilinearEvalH1Curve`. -/
noncomputable def rodConnectionTerm {d : ℕ} (σ : ℝ → ℝ) (v : H1Curve 1 d)
    (lam : L2Curve 1 d)
    (P' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP' : ContDiff ℝ 1 P') (δv φv : H1Curve 1 d) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (σ s * ⟪h1CurveVel v s, h1CurveVel (bilinearEvalH1Curve zero_lt_one P' hP' v δv φv) s⟫_ℝ -
      ⟪lam s, P' (h1CurveExtVal zero_lt_one v s) (h1CurveExtVal zero_lt_one δv s)
        (h1CurveExtVal zero_lt_one φv s)⟫_ℝ)

/-- Definitional formula for `rodConnectionTerm`. -/
theorem rodConnectionTerm_def {d : ℕ} (σ : ℝ → ℝ) (v : H1Curve 1 d)
    (lam : L2Curve 1 d)
    (P' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP' : ContDiff ℝ 1 P') (δv φv : H1Curve 1 d) :
    rodConnectionTerm σ v lam P' hP' δv φv =
      ∫ s in (0 : ℝ)..1,
        (σ s * ⟪h1CurveVel v s,
            h1CurveVel (bilinearEvalH1Curve zero_lt_one P' hP' v δv φv) s⟫_ℝ -
          ⟪lam s, P' (h1CurveExtVal zero_lt_one v s) (h1CurveExtVal zero_lt_one δv s)
            (h1CurveExtVal zero_lt_one φv s)⟫_ℝ) := by rfl

/-- Unscaled connection expression omitting the flexural stiffness factor `σ(s)`. -/
noncomputable def rodConnectionTermLiteral {d : ℕ} (v : H1Curve 1 d) (lam : L2Curve 1 d)
    (P' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP' : ContDiff ℝ 1 P') (δv φv : H1Curve 1 d) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (⟪h1CurveVel v s, h1CurveVel (bilinearEvalH1Curve zero_lt_one P' hP' v δv φv) s⟫_ℝ -
      ⟪lam s, P' (h1CurveExtVal zero_lt_one v s) (h1CurveExtVal zero_lt_one δv s)
        (h1CurveExtVal zero_lt_one φv s)⟫_ℝ)

/-- Definitional formula for `rodConnectionTermLiteral`. -/
theorem rodConnectionTermLiteral_def {d : ℕ} (v : H1Curve 1 d) (lam : L2Curve 1 d)
    (P' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP' : ContDiff ℝ 1 P') (δv φv : H1Curve 1 d) :
    rodConnectionTermLiteral v lam P' hP' δv φv =
      ∫ s in (0 : ℝ)..1,
        (⟪h1CurveVel v s, h1CurveVel (bilinearEvalH1Curve zero_lt_one P' hP' v δv φv) s⟫_ℝ -
          ⟪lam s, P' (h1CurveExtVal zero_lt_one v s) (h1CurveExtVal zero_lt_one δv s)
            (h1CurveExtVal zero_lt_one φv s)⟫_ℝ) := by rfl

/-- Evaluating `rodResidual` at `(0, bilinearEvalH1Curve zero_lt_one P' hP' v δv φv, 0)`
isolates `rodConnectionTerm`. -/
theorem rodResidual_connection_eq {d : ℕ} (σ : ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (y : H2Curve 1 d) (v : H1Curve 1 d) (lam : L2Curve 1 d)
    (P' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP' : ContDiff ℝ 1 P') (δv φv : H1Curve 1 d) :
    rodResidual σ ω y v lam 0 (bilinearEvalH1Curve zero_lt_one P' hP' v δv φv) 0 =
      rodConnectionTerm σ v lam P' hP' δv φv := by
  rw [rodResidual_def, rodConnectionTerm_def]
  have h1 : (∫ s in (0 : ℝ)..1,
      (ω (h2CurveExtVal zero_lt_one y s) (h2CurveExtVal zero_lt_one 0 s) +
        ⟪lam s, h2CurveDerivExtVal zero_lt_one 0 s⟫_ℝ)) = 0 := by
    simp
  have h3 : (∫ s in (0 : ℝ)..1,
      ⟪(0 : L2Curve 1 d) s,
        h2CurveDerivExtVal zero_lt_one y s - h1CurveExtVal zero_lt_one v s⟫_ℝ) = 0 := by
    have hz : ((0 : L2Curve 1 d) : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        0 := Lp.coeFn_zero _ _ _
    rw [intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_uIoc_of_ae_Ioo_rod hz] with s hs hsmem
      exact show _ = (0 : ℝ) by rw [hs hsmem]; simp)]
    simp
  rw [h1, h3, zero_add, add_zero]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [h1CurveExtVal_bilinearEvalH1Curve zero_lt_one P' hP' v δv φv hs]

/-- When `σ ≡ 1`, `rodConnectionTerm` equals `rodConnectionTermLiteral`. -/
theorem rodConnectionTerm_one_eq_literal {d : ℕ} (v : H1Curve 1 d) (lam : L2Curve 1 d)
    (P' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP' : ContDiff ℝ 1 P') (δv φv : H1Curve 1 d) :
    rodConnectionTerm (fun _ ↦ 1) v lam P' hP' δv φv =
      rodConnectionTermLiteral v lam P' hP' δv φv := by
  simp [rodConnectionTerm_def, rodConnectionTermLiteral_def]

private theorem hasDerivAt_rod_y_integral {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    (hω : ContDiff ℝ 1 ω) (y δy φy : H2Curve 1 d) (lam δlam : L2Curve 1 d) :
    HasDerivAt
      (fun ε ↦ ∫ s in (0 : ℝ)..1,
        (ω (h2CurveExtVal zero_lt_one (y + ε • δy) s) (h2CurveExtVal zero_lt_one φy s) +
          ⟪(lam + ε • δlam) s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ))
      (∫ s in (0 : ℝ)..1,
        (fderiv ℝ ω (h2CurveExtVal zero_lt_one y s) (h2CurveExtVal zero_lt_one δy s)
            (h2CurveExtVal zero_lt_one φy s) +
          ⟪δlam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ))
      (0 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : ℝ → ℝ → E := fun ε s ↦ h2CurveExtVal zero_lt_one y s + ε • h2CurveExtVal zero_lt_one δy s
  let G : ℝ → ℝ → ℝ := fun ε s ↦
    ω (c ε s) (h2CurveExtVal zero_lt_one φy s) +
      ⟪lam s + ε • δlam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ
  let G' : ℝ → ℝ → ℝ := fun ε s ↦
    fderiv ℝ ω (c ε s) (h2CurveExtVal zero_lt_one δy s) (h2CurveExtVal zero_lt_one φy s) +
      ⟪δlam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ
  have hy_cont := continuous_h2CurveExtVal zero_lt_one y
  have hδy_cont := continuous_h2CurveExtVal zero_lt_one δy
  have hφy_cont := continuous_h2CurveExtVal zero_lt_one φy
  have hφy'_cont := continuous_h2CurveDerivExtVal zero_lt_one φy
  have hc_cont : Continuous (fun q : ℝ × ℝ ↦ c q.1 q.2) :=
    (hy_cont.comp continuous_snd).add (continuous_fst.smul (hδy_cont.comp continuous_snd))
  have hc_comp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mω', hMω'⟩ := hc_comp.exists_bound_of_continuousOn
    (((hω.continuous_fderiv one_ne_zero).comp hc_cont).continuousOn)
  have hMω'_nn : 0 ≤ Mω' := (norm_nonneg _).trans (hMω' (0, 0) ⟨⟨by norm_num, by norm_num⟩,
    ⟨le_rfl, zero_le_one⟩⟩)
  obtain ⟨Mδy, hMδy⟩ := isCompact_Icc.exists_bound_of_continuousOn hδy_cont.continuousOn
  obtain ⟨Mφy, hMφy⟩ := isCompact_Icc.exists_bound_of_continuousOn hφy_cont.continuousOn
  obtain ⟨Mφy', hMφy'⟩ := isCompact_Icc.exists_bound_of_continuousOn hφy'_cont.continuousOn
  have hMδy_nn : 0 ≤ Mδy := (norm_nonneg _).trans (hMδy 0 ⟨le_rfl, zero_le_one⟩)
  have hMφy_nn : 0 ≤ Mφy := (norm_nonneg _).trans (hMφy 0 ⟨le_rfl, zero_le_one⟩)
  have hMφy'_nn : 0 ≤ Mφy' := (norm_nonneg _).trans (hMφy' 0 ⟨le_rfl, zero_le_one⟩)
  let B : ℝ → ℝ := fun s ↦ Mω' * Mδy * Mφy + Mφy' * ‖δlam s‖
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hlam_m := (Lp.memLp lam).aestronglyMeasurable
  have hδlam_m := (Lp.memLp δlam).aestronglyMeasurable
  have hc0 : Continuous (c 0) := hy_cont.add ((continuous_const (y := (0 : ℝ))).smul hδy_cont)
  have hGm : ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      AEStronglyMeasurable (G ε) (volume.restrict (Set.uIoc 0 1)) := fun ε _ ↦ by
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hcε : Continuous (c ε) := hy_cont.add ((continuous_const (y := ε)).smul hδy_cont)
    have h1 : Continuous (fun s ↦ ω (c ε s) (h2CurveExtVal zero_lt_one φy s)) :=
      (hω.continuous.comp hcε).clm_apply hφy_cont
    exact h1.aestronglyMeasurable.add
      ((hlam_m.add (hδlam_m.const_smul ε)).inner (𝕜 := ℝ) hφy'_cont.aestronglyMeasurable)
  have hGi : IntervalIntegrable (G 0) volume 0 1 := by
    have h1 : IntervalIntegrable (fun s ↦ ω (c 0 s) (h2CurveExtVal zero_lt_one φy s)) volume 0 1 :=
      ((hω.continuous.comp hc0).clm_apply hφy_cont).continuousOn.intervalIntegrable
    exact h1.add ((integrableOn_inner_cont_l2 hφy'_cont lam).congr
      fun s _ ↦ by simp only [zero_smul, add_zero])
  have hG'm : AEStronglyMeasurable (G' 0) (volume.restrict (Set.uIoc 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have h1 : Continuous (fun s ↦ fderiv ℝ ω (c 0 s) (h2CurveExtVal zero_lt_one δy s)
        (h2CurveExtVal zero_lt_one φy s)) :=
      (((hω.continuous_fderiv one_ne_zero).comp hc0).clm_apply hδy_cont).clm_apply hφy_cont
    exact h1.aestronglyMeasurable.add (hδlam_m.inner (𝕜 := ℝ) hφy'_cont.aestronglyMeasurable)
  have hBi : IntervalIntegrable B volume 0 1 := by
    have hδi : IntervalIntegrable (fun s ↦ Mφy' * ‖δlam s‖) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact IntegrableOn.congr_set_ae
        (((Lp.memLp δlam).norm.integrable one_le_two).const_mul Mφy') Ioo_ae_eq_Ioc.symm
    exact intervalIntegrable_const.add hδi
  have hbound : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 1 → ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖G' ε s‖ ≤ B s :=
    Eventually.of_forall fun s hs ε hε ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
      have hsIcc := Set.Ioc_subset_Icc_self hs
      have hq : (ε, s) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := ⟨⟨hε.1.le, hε.2.le⟩, hsIcc⟩
      have h1 : |fderiv ℝ ω (c ε s) (h2CurveExtVal zero_lt_one δy s)
            (h2CurveExtVal zero_lt_one φy s)| ≤ Mω' * Mδy * Mφy :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hMω' _ hq) (hMδy s hsIcc) (norm_nonneg _) hMω'_nn))
          (hMφy s hsIcc) (norm_nonneg _) (mul_nonneg hMω'_nn hMδy_nn))
      have h2 : |⟪δlam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ| ≤ Mφy' * ‖δlam s‖ :=
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hMφy' s hsIcc) (norm_nonneg _))).trans_eq (mul_comm _ _)
      rw [Real.norm_eq_abs]; dsimp only [G', B]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hderiv : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 1 →
      ∀ ε ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun x ↦ G x s) (G' ε s) ε :=
    Eventually.of_forall fun s _ ε _ ↦ by
      have hLderiv : HasDerivAt
          (fun x : ℝ ↦ ⟪lam s + x • δlam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ)
          ⟪δlam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ ε := by
        simpa [inner_add_left, inner_smul_left] using
          (hasDerivAt_const ε ⟪lam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ).fun_add
            ((hasDerivAt_id ε).mul_const ⟪δlam s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ)
      exact (hasDerivAt_clm_apply_const
        ((hω.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε
          (hasDerivAt_const_add_smul (h2CurveExtVal zero_lt_one y s)
            (h2CurveExtVal zero_lt_one δy s) ε))
        (h2CurveExtVal zero_lt_one φy s)).fun_add hLderiv
  have hIntDeriv := hasDerivAt_intervalIntegral_of_dominated_ae hGm hGi hG'm hbound hBi hderiv
  have hFunEq : (fun ε ↦ ∫ s in (0 : ℝ)..1,
      (ω (h2CurveExtVal zero_lt_one (y + ε • δy) s) (h2CurveExtVal zero_lt_one φy s) +
        ⟪(lam + ε • δlam) s, h2CurveDerivExtVal zero_lt_one φy s⟫_ℝ)) =
      fun ε ↦ ∫ s in (0 : ℝ)..1, G ε s := by
    ext ε
    refine intervalIntegral.integral_congr_ae ?_
    have hL : (lam + ε • δlam : L2Curve 1 d) =ᵐ[μ0] fun s ↦ lam s + ε • δlam s :=
      (Lp.coeFn_add lam (ε • δlam)).trans
        (EventuallyEq.rfl.add (Lp.coeFn_smul ε δlam))
    filter_upwards [ae_uIoc_of_ae_Ioo_rod hL] with s hs hsmem
    dsimp only [G, c]
    rw [h2CurveExtVal_add, h2CurveExtVal_smul, hs hsmem]
  rw [hFunEq]
  simpa [G', c] using hIntDeriv

private noncomputable def rodVC {d : ℕ} (v δv : H1Curve 1 d) (ε s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  h1CurveExtVal zero_lt_one v s + ε • h1CurveExtVal zero_lt_one δv s

private noncomputable def rodVW {d : ℕ} (v δv : H1Curve 1 d) (ε s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  h1CurveVel v s + ε • h1CurveVel δv s

private noncomputable def rodVS {d : ℕ} (v δv φ1 : H1Curve 1 d) (lam δlam : L2Curve 1 d) (s : ℝ) :
    ℝ :=
  ‖h1CurveVel v s‖ + ‖h1CurveVel δv s‖ + ‖h1CurveVel φ1 s‖ + ‖lam s‖ + ‖δlam s‖ + 1

private noncomputable def rodVG {d : ℕ} (σ : ℝ → ℝ)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v δv φ1 : H1Curve 1 d) (lam δlam : L2Curve 1 d) (ε s : ℝ) : ℝ :=
  σ s * ⟪rodVW v δv ε s,
    fderiv ℝ P (rodVC v δv ε s) (rodVW v δv ε s) (h1CurveExtVal zero_lt_one φ1 s) +
      P (rodVC v δv ε s) (h1CurveVel φ1 s)⟫_ℝ -
    ⟪lam s + ε • δlam s, P (rodVC v δv ε s) (h1CurveExtVal zero_lt_one φ1 s)⟫_ℝ

private noncomputable def rodVG' {d : ℕ} (σ : ℝ → ℝ)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v δv φ1 : H1Curve 1 d) (lam δlam : L2Curve 1 d) (ε s : ℝ) : ℝ :=
  σ s * (⟪h1CurveVel δv s,
      fderiv ℝ P (rodVC v δv ε s) (rodVW v δv ε s) (h1CurveExtVal zero_lt_one φ1 s) +
        P (rodVC v δv ε s) (h1CurveVel φ1 s)⟫_ℝ +
    ⟪rodVW v δv ε s,
      fderiv ℝ (fderiv ℝ P) (rodVC v δv ε s) (h1CurveExtVal zero_lt_one δv s)
          (rodVW v δv ε s) (h1CurveExtVal zero_lt_one φ1 s) +
        fderiv ℝ P (rodVC v δv ε s) (h1CurveVel δv s) (h1CurveExtVal zero_lt_one φ1 s) +
        fderiv ℝ P (rodVC v δv ε s) (h1CurveExtVal zero_lt_one δv s) (h1CurveVel φ1 s)⟫_ℝ) -
    (⟪lam s + ε • δlam s,
        fderiv ℝ P (rodVC v δv ε s) (h1CurveExtVal zero_lt_one δv s)
          (h1CurveExtVal zero_lt_one φ1 s)⟫_ℝ +
      ⟪δlam s, P (rodVC v δv ε s) (h1CurveExtVal zero_lt_one φ1 s)⟫_ℝ)

private lemma rod_aesmCLM {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {μ : Measure ℝ}
    {f : ℝ → A →L[ℝ] B} {u : ℝ → A}
    (hf : AEStronglyMeasurable f μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t ↦ f t (u t)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hf.prodMk hu)

private lemma rodVC_continuous {d : ℕ} (v δv : H1Curve 1 d) (ε : ℝ) :
    Continuous (rodVC v δv ε) :=
  (continuous_h1CurveExtVal zero_lt_one v).add
    ((continuous_const (y := ε)).smul (continuous_h1CurveExtVal zero_lt_one δv))

private theorem rodVG_aesm {d : ℕ} {σ : ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hσ : Continuous σ) (hP : ContDiff ℝ 2 P) (v δv φ1 : H1Curve 1 d)
    (lam δlam : L2Curve 1 d) (ε : ℝ) :
    AEStronglyMeasurable (rodVG σ P v δv φ1 lam δlam ε) (volume.restrict (Set.uIoc 0 1)) := by
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let E := EuclideanSpace ℝ (Fin d)
  rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hv_m := (memLp_h1CurveVel v).aestronglyMeasurable
  have hδ_m := (memLp_h1CurveVel δv).aestronglyMeasurable
  have hφ_m := (memLp_h1CurveVel φ1).aestronglyMeasurable
  have hw_m := hv_m.add (hδ_m.const_smul ε)
  have hP_c : Continuous (fun s ↦ P (rodVC v δv ε s)) :=
    hP.continuous.comp (rodVC_continuous v δv ε)
  have hDPφ_c : Continuous (fun s ↦
      (fderiv ℝ P (rodVC v δv ε s)).flip (h1CurveExtVal zero_lt_one φ1 s)) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp
      ((hP.continuous_fderiv (by simp)).comp (rodVC_continuous v δv ε))).clm_apply
      (continuous_h1CurveExtVal zero_lt_one φ1)
  have hD_m : AEStronglyMeasurable (fun s ↦
      fderiv ℝ P (rodVC v δv ε s) (rodVW v δv ε s) (h1CurveExtVal zero_lt_one φ1 s) +
        P (rodVC v δv ε s) (h1CurveVel φ1 s)) μ0 :=
    ((rod_aesmCLM (hDPφ_c.aestronglyMeasurable (μ := μ0)) hw_m).add
      (rod_aesmCLM (hP_c.aestronglyMeasurable (μ := μ0)) hφ_m)).congr
      (Eventually.of_forall fun s ↦ by
        simp only [rodVW, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.flip_apply])
  have hT1 := (hσ.aestronglyMeasurable (μ := μ0)).mul (hw_m.inner (𝕜 := ℝ) hD_m)
  have hPφ_m := (hP_c.clm_apply
    (continuous_h1CurveExtVal zero_lt_one φ1)).aestronglyMeasurable (μ := μ0)
  have hlam_m := (Lp.memLp lam).aestronglyMeasurable
  have hδlam_m := (Lp.memLp δlam).aestronglyMeasurable
  exact hT1.sub ((hlam_m.add (hδlam_m.const_smul ε)).inner (𝕜 := ℝ) hPφ_m)

private theorem rodVG'_aesm_zero {d : ℕ} {σ : ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hσ : Continuous σ) (hP : ContDiff ℝ 2 P) (v δv φ1 : H1Curve 1 d)
    (lam δlam : L2Curve 1 d) :
    AEStronglyMeasurable (rodVG' σ P v δv φ1 lam δlam 0) (volume.restrict (Set.uIoc 0 1)) := by
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let E := EuclideanSpace ℝ (Fin d)
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hv_m := (memLp_h1CurveVel v).aestronglyMeasurable
  have hδ_m := (memLp_h1CurveVel δv).aestronglyMeasurable
  have hφ_m := (memLp_h1CurveVel φ1).aestronglyMeasurable
  have hlam_m := (Lp.memLp lam).aestronglyMeasurable
  have hδlam_m := (Lp.memLp δlam).aestronglyMeasurable
  have hδ0_c := continuous_h1CurveExtVal zero_lt_one δv
  have hφ0_c := continuous_h1CurveExtVal zero_lt_one φ1
  have hP_c : Continuous (fun s ↦ P (rodVC v δv 0 s)) :=
    hP.continuous.comp (rodVC_continuous v δv 0)
  have hDP_c : Continuous (fun s ↦ fderiv ℝ P (rodVC v δv 0 s)) :=
    (hP.continuous_fderiv (by simp)).comp (rodVC_continuous v δv 0)
  have hDPφ_c : Continuous (fun s ↦
      (fderiv ℝ P (rodVC v δv 0 s)).flip (h1CurveExtVal zero_lt_one φ1 s)) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp hDP_c).clm_apply hφ0_c
  have hD2Pδφ_c : Continuous (fun s ↦
      (fderiv ℝ (fderiv ℝ P) (rodVC v δv 0 s) (h1CurveExtVal zero_lt_one δv s)).flip
        (h1CurveExtVal zero_lt_one φ1 s)) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp
      (((hDP.continuous_fderiv one_ne_zero).comp (rodVC_continuous v δv 0)).clm_apply
        hδ0_c)).clm_apply hφ0_c
  have hDPδ_c : Continuous (fun s ↦
      fderiv ℝ P (rodVC v δv 0 s) (h1CurveExtVal zero_lt_one δv s)) := hDP_c.clm_apply hδ0_c
  have hA : AEStronglyMeasurable (fun s ↦ ⟪h1CurveVel δv s,
      fderiv ℝ P (rodVC v δv 0 s) (rodVW v δv 0 s) (h1CurveExtVal zero_lt_one φ1 s) +
        P (rodVC v δv 0 s) (h1CurveVel φ1 s)⟫_ℝ) μ0 :=
    (hδ_m.inner (𝕜 := ℝ) ((rod_aesmCLM (hDPφ_c.aestronglyMeasurable (μ := μ0)) hv_m).add
      (rod_aesmCLM (hP_c.aestronglyMeasurable (μ := μ0)) hφ_m))).congr
      (Eventually.of_forall fun _ ↦ by
        simp only [rodVW, Pi.add_apply, zero_smul, add_zero, ContinuousLinearMap.flip_apply])
  have hB : AEStronglyMeasurable (fun s ↦ ⟪rodVW v δv 0 s,
      fderiv ℝ (fderiv ℝ P) (rodVC v δv 0 s) (h1CurveExtVal zero_lt_one δv s)
          (rodVW v δv 0 s) (h1CurveExtVal zero_lt_one φ1 s) +
        fderiv ℝ P (rodVC v δv 0 s) (h1CurveVel δv s) (h1CurveExtVal zero_lt_one φ1 s) +
        fderiv ℝ P (rodVC v δv 0 s) (h1CurveExtVal zero_lt_one δv s) (h1CurveVel φ1 s)⟫_ℝ) μ0 :=
    (hv_m.inner (𝕜 := ℝ) (((rod_aesmCLM (hD2Pδφ_c.aestronglyMeasurable (μ := μ0)) hv_m).add
      (rod_aesmCLM (hDPφ_c.aestronglyMeasurable (μ := μ0)) hδ_m)).add
      (rod_aesmCLM (hDPδ_c.aestronglyMeasurable (μ := μ0)) hφ_m))).congr
      (Eventually.of_forall fun _ ↦ by
        simp only [rodVW, Pi.add_apply, zero_smul, add_zero, ContinuousLinearMap.flip_apply])
  have hC1 := (hlam_m.add (hδlam_m.const_smul (0 : ℝ))).inner (𝕜 := ℝ)
    ((hDPδ_c.clm_apply hφ0_c).aestronglyMeasurable (μ := μ0))
  have hC2 := hδlam_m.inner (𝕜 := ℝ) ((hP_c.clm_apply hφ0_c).aestronglyMeasurable (μ := μ0))
  exact ((hσ.aestronglyMeasurable (μ := μ0)).mul (hA.add hB)).sub (hC1.add hC2)

private theorem rodVG'_main_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P0 : E →L[ℝ] E) (DP : E →L[ℝ] E →L[ℝ] E) (D2P : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (δ0 φ0 w δv φ1 : E) {σs Mσ MP MDP MD2P Kδ Kφ S : ℝ}
    (hMσ_nn : 0 ≤ Mσ) (hMP_nn : 0 ≤ MP) (hMDP_nn : 0 ≤ MDP) (hMD2P_nn : 0 ≤ MD2P)
    (hKδ_nn : 0 ≤ Kδ) (hS0 : 0 ≤ S) (hσ_bd : |σs| ≤ Mσ)
    (hMP_bd : ‖P0‖ ≤ MP) (hMDP_bd : ‖DP‖ ≤ MDP) (hMD2P_bd : ‖D2P‖ ≤ MD2P)
    (hδ0_bd : ‖δ0‖ ≤ Kδ) (hφ0_bd : ‖φ0‖ ≤ Kφ)
    (hw_bd : ‖w‖ ≤ S) (hδ_bd : ‖δv‖ ≤ S) (hφ_bd : ‖φ1‖ ≤ S) :
    |σs * (⟪δv, DP w φ0 + P0 φ1⟫_ℝ + ⟪w, D2P δ0 w φ0 + DP δv φ0 + DP δ0 φ1⟫_ℝ)| ≤
      Mσ * (MDP * Kφ + MP + MD2P * Kδ * Kφ + MDP * Kφ + MDP * Kδ) * S ^ 2 := by
  have hn1 : ‖DP w φ0‖ ≤ MDP * Kφ * S :=
    ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
      (mul_le_mul hMDP_bd hw_bd (norm_nonneg _) hMDP_nn)
      hφ0_bd (norm_nonneg _) (mul_nonneg hMDP_nn hS0))).trans_eq (by ring)
  have hn2 : ‖P0 φ1‖ ≤ MP * S :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hMP_bd hφ_bd (norm_nonneg _) hMP_nn)
  have hn3 : ‖D2P δ0 w φ0‖ ≤ MD2P * Kδ * Kφ * S :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
        (mul_le_mul hMD2P_bd hδ0_bd (norm_nonneg _) hMD2P_nn)
        hw_bd (norm_nonneg _) (mul_nonneg hMD2P_nn hKδ_nn)))
      hφ0_bd (norm_nonneg _) (mul_nonneg (mul_nonneg hMD2P_nn hKδ_nn) hS0))).trans_eq (by ring)
  have hn4 : ‖DP δv φ0‖ ≤ MDP * Kφ * S :=
    ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
      (mul_le_mul hMDP_bd hδ_bd (norm_nonneg _) hMDP_nn)
      hφ0_bd (norm_nonneg _) (mul_nonneg hMDP_nn hS0))).trans_eq (by ring)
  have hn5 : ‖DP δ0 φ1‖ ≤ MDP * Kδ * S :=
    ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
      (mul_le_mul hMDP_bd hδ0_bd (norm_nonneg _) hMDP_nn)
      hφ_bd (norm_nonneg _) (mul_nonneg hMDP_nn hKδ_nn))).trans_eq (by ring)
  have hA : |⟪δv, DP w φ0 + P0 φ1⟫_ℝ| ≤ (MDP * Kφ + MP) * S ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hδ_bd
      ((norm_add_le _ _).trans (add_le_add hn1 hn2)) (norm_nonneg _) hS0).trans_eq (by ring))
  have hB : |⟪w, D2P δ0 w φ0 + DP δv φ0 + DP δ0 φ1⟫_ℝ| ≤
      (MD2P * Kδ * Kφ + MDP * Kφ + MDP * Kδ) * S ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hw_bd
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hn3 hn4)) hn5))
      (norm_nonneg _) hS0).trans_eq (by ring))
  rw [abs_mul]
  exact (mul_le_mul hσ_bd ((abs_add_le _ _).trans (add_le_add hA hB))
    (abs_nonneg _) hMσ_nn).trans_eq (by ring)

private theorem rodVG'_dual_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P0 : E →L[ℝ] E) (DP : E →L[ℝ] E →L[ℝ] E) (δ0 φ0 lamε δlam : E) {MP MDP Kδ Kφ S : ℝ}
    (hMP_nn : 0 ≤ MP) (hMDP_nn : 0 ≤ MDP) (hKδ_nn : 0 ≤ Kδ) (hS0 : 0 ≤ S) (hS1 : 1 ≤ S)
    (hMP_bd : ‖P0‖ ≤ MP) (hMDP_bd : ‖DP‖ ≤ MDP)
    (hδ0_bd : ‖δ0‖ ≤ Kδ) (hφ0_bd : ‖φ0‖ ≤ Kφ)
    (hlamε_bd : ‖lamε‖ ≤ S) (hδlam_bd : ‖δlam‖ ≤ S) :
    |⟪lamε, DP δ0 φ0⟫_ℝ + ⟪δlam, P0 φ0⟫_ℝ| ≤ (MDP * Kδ * Kφ + MP * Kφ) * S ^ 2 := by
  have hn6 : ‖DP δ0 φ0‖ ≤ MDP * Kδ * Kφ :=
    ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
      (mul_le_mul hMDP_bd hδ0_bd (norm_nonneg _) hMDP_nn)
      hφ0_bd (norm_nonneg _) (mul_nonneg hMDP_nn hKδ_nn))).trans_eq (by ring)
  have hn7 : ‖P0 φ0‖ ≤ MP * Kφ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hMP_bd hφ0_bd (norm_nonneg _) hMP_nn)
  have hKφ_nn : 0 ≤ Kφ := (norm_nonneg _).trans hφ0_bd
  have hSsq : S ≤ S ^ 2 := (le_mul_of_one_le_right hS0 hS1).trans_eq (sq _).symm
  have hC1 : |⟪lamε, DP δ0 φ0⟫_ℝ| ≤ MDP * Kδ * Kφ * S ^ 2 :=
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hlamε_bd hn6 (norm_nonneg _) hS0)).trans
      (by rw [mul_comm S]; exact mul_le_mul_of_nonneg_left hSsq (by positivity))
  have hC2 : |⟪δlam, P0 φ0⟫_ℝ| ≤ MP * Kφ * S ^ 2 :=
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hδlam_bd hn7 (norm_nonneg _) hS0)).trans
      (by rw [mul_comm S]; exact mul_le_mul_of_nonneg_left hSsq (by positivity))
  exact ((abs_add_le _ _).trans (add_le_add hC1 hC2)).trans_eq (by ring)

private lemma rodVS_nonneg_bounds {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    1 ≤ a + b + c + d + e + 1 ∧ a + b ≤ a + b + c + d + e + 1 ∧
      b ≤ a + b + c + d + e + 1 ∧ c ≤ a + b + c + d + e + 1 ∧
      d + e ≤ a + b + c + d + e + 1 ∧ e ≤ a + b + c + d + e + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma rodVG'_abs_combine {A B R1 R2 R3 S : ℝ}
    (h1 : |A| ≤ R1 * S ^ 2) (h2 : |B| ≤ (R2 + R3) * S ^ 2) :
    |A - B| ≤ (R1 + R2 + R3) * S ^ 2 :=
  (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by rw [← add_mul, ← add_assoc]))

private theorem rodVG'_norm_le {d : ℕ} {σ : ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (v δv φ1 : H1Curve 1 d) (lam δlam : L2Curve 1 d)
    {Mσ MP MDP MD2P : ℝ} (hMσ_nn : 0 ≤ Mσ) (hMP_nn : 0 ≤ MP) (hMDP_nn : 0 ≤ MDP)
    (hMD2P_nn : 0 ≤ MD2P)
    (hMσ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖σ s‖ ≤ Mσ)
    (hMP : ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ‖P (rodVC v δv q.1 q.2)‖ ≤ MP)
    (hMDP : ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ P (rodVC v δv q.1 q.2)‖ ≤ MDP)
    (hMD2P : ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ P) (rodVC v δv q.1 q.2)‖ ≤ MD2P)
    {s : ℝ} (hs : s ∈ Set.uIoc 0 1) {ε : ℝ} (hε : ε ∈ Metric.ball (0 : ℝ) 1) :
    ‖rodVG' σ P v δv φ1 lam δlam ε s‖ ≤
      (Mσ * (MDP * (TauCeti.sobolevIntervalConst 1 * ‖φ1‖) + MP +
          MD2P * (TauCeti.sobolevIntervalConst 1 * ‖δv‖) *
            (TauCeti.sobolevIntervalConst 1 * ‖φ1‖) +
          MDP * (TauCeti.sobolevIntervalConst 1 * ‖φ1‖) +
          MDP * (TauCeti.sobolevIntervalConst 1 * ‖δv‖)) +
        MDP * (TauCeti.sobolevIntervalConst 1 * ‖δv‖) *
          (TauCeti.sobolevIntervalConst 1 * ‖φ1‖) +
        MP * (TauCeti.sobolevIntervalConst 1 * ‖φ1‖)) *
      rodVS v δv φ1 lam δlam s ^ 2 := by
  have hKδ_nn : 0 ≤ TauCeti.sobolevIntervalConst 1 * ‖δv‖ :=
    mul_nonneg (TauCeti.sobolevIntervalConst_nonneg 1) (norm_nonneg _)
  have hδ0_bd := norm_h1CurveExtVal_le zero_lt_one δv s
  have hφ0_bd := norm_h1CurveExtVal_le zero_lt_one φ1 s
  rw [Set.uIoc_of_le zero_le_one] at hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
  have hsIcc := Set.Ioc_subset_Icc_self hs
  have hq : (ε, s) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := ⟨⟨hε.1.le, hε.2.le⟩, hsIcc⟩
  obtain ⟨hS1, hw0, hδ_bd, hφ_bd, hlam0, hδlam_bd⟩ := rodVS_nonneg_bounds
    (norm_nonneg (h1CurveVel v s)) (norm_nonneg (h1CurveVel δv s))
    (norm_nonneg (h1CurveVel φ1 s)) (norm_nonneg (lam s)) (norm_nonneg (δlam s))
  change 1 ≤ rodVS v δv φ1 lam δlam s at hS1
  change ‖h1CurveVel δv s‖ ≤ rodVS v δv φ1 lam δlam s at hδ_bd
  change ‖h1CurveVel φ1 s‖ ≤ rodVS v δv φ1 lam δlam s at hφ_bd
  change ‖δlam s‖ ≤ rodVS v δv φ1 lam δlam s at hδlam_bd
  have hS0 : 0 ≤ rodVS v δv φ1 lam δlam s := zero_le_one.trans hS1
  have hw_bd : ‖rodVW v δv ε s‖ ≤ rodVS v δv φ1 lam δlam s := by
    have hsm : ‖ε • h1CurveVel δv s‖ ≤ ‖h1CurveVel δv s‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hε.1.le, hε.2.le⟩)
    exact (norm_add_le (h1CurveVel v s) (ε • h1CurveVel δv s)).trans
      ((add_le_add le_rfl hsm).trans hw0)
  have hlamε_bd : ‖lam s + ε • δlam s‖ ≤ rodVS v δv φ1 lam δlam s := by
    have hsm : ‖ε • δlam s‖ ≤ ‖δlam s‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hε.1.le, hε.2.le⟩)
    exact (norm_add_le (lam s) (ε • δlam s)).trans ((add_le_add le_rfl hsm).trans hlam0)
  have hσ_bd : |σ s| ≤ Mσ := by simpa [Real.norm_eq_abs] using hMσ s hsIcc
  have hMain := rodVG'_main_le (P (rodVC v δv ε s)) (fderiv ℝ P (rodVC v δv ε s))
    (fderiv ℝ (fderiv ℝ P) (rodVC v δv ε s))
    (h1CurveExtVal zero_lt_one δv s) (h1CurveExtVal zero_lt_one φ1 s)
    (rodVW v δv ε s) (h1CurveVel δv s) (h1CurveVel φ1 s)
    (σs := σ s) (Kδ := TauCeti.sobolevIntervalConst 1 * ‖δv‖)
    (Kφ := TauCeti.sobolevIntervalConst 1 * ‖φ1‖) (S := rodVS v δv φ1 lam δlam s)
    hMσ_nn hMP_nn hMDP_nn hMD2P_nn hKδ_nn hS0 hσ_bd
    (hMP (ε, s) hq) (hMDP (ε, s) hq) (hMD2P (ε, s) hq) hδ0_bd hφ0_bd hw_bd hδ_bd hφ_bd
  have hDual := rodVG'_dual_le (P (rodVC v δv ε s)) (fderiv ℝ P (rodVC v δv ε s))
    (h1CurveExtVal zero_lt_one δv s) (h1CurveExtVal zero_lt_one φ1 s)
    (lam s + ε • δlam s) (δlam s)
    (Kδ := TauCeti.sobolevIntervalConst 1 * ‖δv‖)
    (Kφ := TauCeti.sobolevIntervalConst 1 * ‖φ1‖) (S := rodVS v δv φ1 lam δlam s)
    hMP_nn hMDP_nn hKδ_nn hS0 hS1 (hMP (ε, s) hq) (hMDP (ε, s) hq)
    hδ0_bd hφ0_bd hlamε_bd hδlam_bd
  rw [Real.norm_eq_abs]; dsimp only [rodVG']
  exact rodVG'_abs_combine hMain hDual

private theorem rodVG_hasDerivAt {d : ℕ} (σ : ℝ → ℝ)
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : ContDiff ℝ 2 P) (v δv φ1 : H1Curve 1 d) (lam δlam : L2Curve 1 d) (s ε : ℝ) :
    HasDerivAt (fun x ↦ rodVG σ P v δv φ1 lam δlam x s) (rodVG' σ P v δv φ1 lam δlam ε s) ε := by
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hcε : HasDerivAt (fun x ↦ rodVC v δv x s) (h1CurveExtVal zero_lt_one δv s) ε :=
    hasDerivAt_const_add_smul (h1CurveExtVal zero_lt_one v s) (h1CurveExtVal zero_lt_one δv s) ε
  have hwε : HasDerivAt (fun x ↦ rodVW v δv x s) (h1CurveVel δv s) ε :=
    hasDerivAt_const_add_smul (h1CurveVel v s) (h1CurveVel δv s) ε
  have hPε : HasDerivAt (fun x ↦ P (rodVC v δv x s))
      (fderiv ℝ P (rodVC v δv ε s) (h1CurveExtVal zero_lt_one δv s)) ε :=
    (hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε hcε
  have hDPε : HasDerivAt (fun x ↦ fderiv ℝ P (rodVC v δv x s))
      (fderiv ℝ (fderiv ℝ P) (rodVC v δv ε s) (h1CurveExtVal zero_lt_one δv s)) ε :=
    (hDP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hcε
  have hDPwε : HasDerivAt (fun x ↦ fderiv ℝ P (rodVC v δv x s) (rodVW v δv x s))
      (fderiv ℝ P (rodVC v δv ε s) (h1CurveVel δv s) +
        fderiv ℝ (fderiv ℝ P) (rodVC v δv ε s) (h1CurveExtVal zero_lt_one δv s)
          (rodVW v δv ε s)) ε :=
    hasDerivAt_clm_apply_fun hDPε hwε
  have hD_φ : HasDerivAt (fun x ↦
        fderiv ℝ P (rodVC v δv x s) (rodVW v δv x s) (h1CurveExtVal zero_lt_one φ1 s) +
          P (rodVC v δv x s) (h1CurveVel φ1 s))
      (fderiv ℝ (fderiv ℝ P) (rodVC v δv ε s) (h1CurveExtVal zero_lt_one δv s)
          (rodVW v δv ε s) (h1CurveExtVal zero_lt_one φ1 s) +
        fderiv ℝ P (rodVC v δv ε s) (h1CurveVel δv s) (h1CurveExtVal zero_lt_one φ1 s) +
        fderiv ℝ P (rodVC v δv ε s) (h1CurveExtVal zero_lt_one δv s) (h1CurveVel φ1 s)) ε := by
    have h1 := (hasDerivAt_clm_apply_const hDPwε (h1CurveExtVal zero_lt_one φ1 s)).fun_add
      (hasDerivAt_clm_apply_const hPε (h1CurveVel φ1 s))
    convert h1 using 1
    simp only [add_apply]; abel
  have hDual : HasDerivAt (fun x ↦
        ⟪lam s + x • δlam s, P (rodVC v δv x s) (h1CurveExtVal zero_lt_one φ1 s)⟫_ℝ)
      (⟪lam s + ε • δlam s, fderiv ℝ P (rodVC v δv ε s) (h1CurveExtVal zero_lt_one δv s)
          (h1CurveExtVal zero_lt_one φ1 s)⟫_ℝ +
        ⟪δlam s, P (rodVC v δv ε s) (h1CurveExtVal zero_lt_one φ1 s)⟫_ℝ) ε :=
    (hasDerivAt_const_add_smul (lam s) (δlam s) ε).inner ℝ
      (hasDerivAt_clm_apply_const hPε (h1CurveExtVal zero_lt_one φ1 s))
  have hInner := (hwε.inner ℝ hD_φ).const_mul (σ s)
  refine (hInner.fun_sub hDual).congr_deriv ?_
  dsimp only [rodVG']; ring

private theorem hasDerivAt_rod_v_integral {d : ℕ} {σ : ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hσ : Continuous σ) (hP : ContDiff ℝ 2 P)
    (v δv : H1Curve 1 d) (φv : TangentH1Curve 1 d zero_lt_one P v)
    (lam δlam : L2Curve 1 d) :
    HasDerivAt
      (fun ε ↦ ∫ s in (0 : ℝ)..1,
        (σ s * ⟪h1CurveVel (v + ε • δv) s,
            h1CurveVel (transportedH1Curve zero_lt_one P (hP.of_le one_le_two)
              (v + ε • δv) φv.1) s⟫_ℝ -
          ⟪(lam + ε • δlam) s,
            h1CurveExtVal zero_lt_one (transportedH1Curve zero_lt_one P (hP.of_le one_le_two)
              (v + ε • δv) φv.1) s⟫_ℝ))
      ((∫ s in (0 : ℝ)..1, (σ s * ⟪h1CurveVel δv s, h1CurveVel φv.1 s⟫_ℝ -
          ⟪δlam s, h1CurveExtVal zero_lt_one φv.1 s⟫_ℝ)) +
        rodConnectionTerm σ v lam (fderiv ℝ P) (hP.fderiv_right (m := 1) le_rfl) δv φv.1)
      (0 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hP1 : ContDiff ℝ 1 P := hP.of_le one_le_two
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hc_cont : Continuous (fun q : ℝ × ℝ ↦ rodVC v δv q.1 q.2) :=
    ((continuous_h1CurveExtVal zero_lt_one v).comp continuous_snd).add
      (continuous_fst.smul ((continuous_h1CurveExtVal zero_lt_one δv).comp continuous_snd))
  have hc_comp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have exbd : ∀ {F : Type} [NormedAddCommGroup F] (f : E → F), Continuous f →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖f (rodVC v δv q.1 q.2)‖ ≤ M := fun f hf ↦ by
    obtain ⟨M, hM⟩ := hc_comp.exists_bound_of_continuousOn (hf.comp hc_cont).continuousOn
    exact ⟨M, (norm_nonneg _).trans (hM (0, 0) ⟨⟨by norm_num, by norm_num⟩,
      ⟨le_rfl, zero_le_one⟩⟩), hM⟩
  obtain ⟨MP, hMP_nn, hMP⟩ := exbd P hP.continuous
  obtain ⟨MDP, hMDP_nn, hMDP⟩ := exbd (fderiv ℝ P) (hP.continuous_fderiv (by simp))
  obtain ⟨MD2P, hMD2P_nn, hMD2P⟩ := exbd (fderiv ℝ (fderiv ℝ P)) (hDP.continuous_fderiv one_ne_zero)
  obtain ⟨Mσ, hMσ⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ.continuousOn
  have hMσ_nn : 0 ≤ Mσ := (norm_nonneg _).trans (hMσ 0 ⟨le_rfl, zero_le_one⟩)
  let Kδ : ℝ := TauCeti.sobolevIntervalConst 1 * ‖δv‖
  let Kφ : ℝ := TauCeti.sobolevIntervalConst 1 * ‖φv.1‖
  let Ktot : ℝ :=
    Mσ * (MDP * Kφ + MP + MD2P * Kδ * Kφ + MDP * Kφ + MDP * Kδ) + MDP * Kδ * Kφ + MP * Kφ
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hS_mem : MemLp (rodVS v δv φv.1 lam δlam) 2 μ0 := by
    have : IsFiniteMeasure μ0 := ⟨by simp [μ0]⟩
    exact (((((memLp_h1CurveVel v).norm.add (memLp_h1CurveVel δv).norm).add
      (memLp_h1CurveVel φv.1).norm).add (Lp.memLp lam).norm).add
      (Lp.memLp δlam).norm).add (memLp_const 1)
  have hBi : IntervalIntegrable (fun s ↦ Ktot * rodVS v δv φv.1 lam δlam s ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact IntegrableOn.congr_set_ae (hS_mem.integrable_sq.const_mul Ktot) Ioo_ae_eq_Ioc.symm
  have hGi : IntervalIntegrable (rodVG σ P v δv φv.1 lam δlam 0) volume 0 1 := by
    have h1' : IntervalIntegrable (fun s ↦ σ s * ⟪rodVW v δv 0 s,
        fderiv ℝ P (rodVC v δv 0 s) (rodVW v δv 0 s) (h1CurveExtVal zero_lt_one φv.1 s) +
          P (rodVC v δv 0 s) (h1CurveVel φv.1 s)⟫_ℝ) volume 0 1 := by
      let ψ := transportedH1Curve zero_lt_one P hP1 v φv.1
      have hi := intervalIntegrable_smul_inner_of_memLp hσ (memLp_h1CurveVel v) (memLp_h1CurveVel ψ)
      refine hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      filter_upwards [ae_uIoc_of_ae_Ioo_rod
        (h1CurveVel_transportedH1Curve zero_lt_one P hP1 v φv.1)] with s hs hsmem
      dsimp only [rodVW, rodVC]; rw [hs hsmem]; simp
    have h2' : IntervalIntegrable (fun s ↦
        ⟪lam s + (0 : ℝ) • δlam s, P (rodVC v δv 0 s) (h1CurveExtVal zero_lt_one φv.1 s)⟫_ℝ)
        volume 0 1 := by
      have hc0 : Continuous (fun s ↦ P (rodVC v δv 0 s) (h1CurveExtVal zero_lt_one φv.1 s)) :=
        (hP.continuous.comp (rodVC_continuous v δv 0)).clm_apply
          (continuous_h1CurveExtVal zero_lt_one φv.1)
      exact (integrableOn_inner_cont_l2 hc0 lam).congr fun s _ ↦ by simp
    exact h1'.sub h2'
  have hIntDeriv := hasDerivAt_intervalIntegral_of_dominated_ae
    (fun ε _ ↦ rodVG_aesm hσ hP v δv φv.1 lam δlam ε)
    hGi
    (rodVG'_aesm_zero hσ hP v δv φv.1 lam δlam)
    (Eventually.of_forall fun _ hs _ hε ↦
      rodVG'_norm_le v δv φv.1 lam δlam hMσ_nn hMP_nn hMDP_nn hMD2P_nn hMσ hMP hMDP hMD2P hs hε)
    hBi
    (Eventually.of_forall fun s _ ε _ ↦ rodVG_hasDerivAt σ hP v δv φv.1 lam δlam s ε)
  have hFunEq : ∀ ε : ℝ, (∫ s in (0 : ℝ)..1,
        (σ s * ⟪h1CurveVel (v + ε • δv) s,
            h1CurveVel (transportedH1Curve zero_lt_one P hP1 (v + ε • δv) φv.1) s⟫_ℝ -
          ⟪(lam + ε • δlam) s,
            h1CurveExtVal zero_lt_one (transportedH1Curve zero_lt_one P hP1
              (v + ε • δv) φv.1) s⟫_ℝ)) =
      ∫ s in (0 : ℝ)..1, rodVG σ P v δv φv.1 lam δlam ε s := fun ε ↦ by
    symm
    refine intervalIntegral.integral_congr_ae ?_
    have hV := (h1CurveVel_add v (ε • δv)).trans (EventuallyEq.rfl.add (h1CurveVel_smul ε δv))
    have hPψ := h1CurveVel_transportedH1Curve zero_lt_one P hP1 (v + ε • δv) φv.1
    have hL : (lam + ε • δlam : L2Curve 1 d) =ᵐ[μ0] fun s ↦ lam s + ε • δlam s :=
      (Lp.coeFn_add lam (ε • δlam)).trans (EventuallyEq.rfl.add (Lp.coeFn_smul ε δlam))
    filter_upwards [ae_uIoc_of_ae_Ioo_rod hV, ae_uIoc_of_ae_Ioo_rod hPψ,
      ae_uIoc_of_ae_Ioo_rod hL] with s hvs hps hls hsmem
    have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hsmem; exact Set.Ioc_subset_Icc_self hsmem
    have hvs' := hvs hsmem; simp only [Pi.add_apply] at hvs'
    dsimp only [rodVG, rodVC, rodVW]
    rw [hvs', hps hsmem, hls hsmem, hvs', h1CurveExtVal_transportedH1Curve zero_lt_one P hP1
      (v + ε • δv) φv.1 hsIcc, h1CurveExtVal_add, h1CurveExtVal_smul]
  refine (hIntDeriv.congr_of_eventuallyEq (Eventually.of_forall hFunEq)).congr_deriv ?_
  let η := bilinearEvalH1Curve zero_lt_one (fderiv ℝ P) hDP v δv φv.1
  have hK1 : IntervalIntegrable (fun s ↦ σ s * ⟪h1CurveVel δv s, h1CurveVel φv.1 s⟫_ℝ) volume 0 1 :=
    intervalIntegrable_smul_inner_of_memLp hσ (memLp_h1CurveVel δv) (memLp_h1CurveVel φv.1)
  have hK2 : IntervalIntegrable (fun s ↦ ⟪δlam s, h1CurveExtVal zero_lt_one φv.1 s⟫_ℝ)
      volume 0 1 :=
    integrableOn_inner_cont_l2 (continuous_h1CurveExtVal zero_lt_one φv.1) δlam
  have hC1 : IntervalIntegrable (fun s ↦ σ s * ⟪h1CurveVel v s, h1CurveVel η s⟫_ℝ) volume 0 1 :=
    intervalIntegrable_smul_inner_of_memLp hσ (memLp_h1CurveVel v) (memLp_h1CurveVel η)
  have hC2 : IntervalIntegrable (fun s ↦ ⟪lam s, fderiv ℝ P (h1CurveExtVal zero_lt_one v s)
      (h1CurveExtVal zero_lt_one δv s) (h1CurveExtVal zero_lt_one φv.1 s)⟫_ℝ) volume 0 1 :=
    integrableOn_inner_cont_l2 ((((hP.continuous_fderiv (by simp)).comp
      (continuous_h1CurveExtVal zero_lt_one v)).clm_apply
      (continuous_h1CurveExtVal zero_lt_one δv)).clm_apply
      (continuous_h1CurveExtVal zero_lt_one φv.1)) lam
  rw [rodConnectionTerm_def, intervalIntegral.integral_sub hK1 hK2,
    intervalIntegral.integral_sub hC1 hC2]
  have hAdd1 : (∫ s in (0 : ℝ)..1, σ s * ⟪h1CurveVel δv s, h1CurveVel φv.1 s⟫_ℝ) +
      (∫ s in (0 : ℝ)..1, σ s * ⟪h1CurveVel v s, h1CurveVel η s⟫_ℝ) =
      ∫ s in (0 : ℝ)..1, (σ s * ⟪h1CurveVel δv s, h1CurveVel φv.1 s⟫_ℝ +
        σ s * ⟪h1CurveVel v s, h1CurveVel η s⟫_ℝ) :=
    (intervalIntegral.integral_add hK1 hC1).symm
  have hAdd2 : (∫ s in (0 : ℝ)..1, ⟪δlam s, h1CurveExtVal zero_lt_one φv.1 s⟫_ℝ) +
      (∫ s in (0 : ℝ)..1, ⟪lam s, fderiv ℝ P (h1CurveExtVal zero_lt_one v s)
        (h1CurveExtVal zero_lt_one δv s) (h1CurveExtVal zero_lt_one φv.1 s)⟫_ℝ) =
      ∫ s in (0 : ℝ)..1, (⟪δlam s, h1CurveExtVal zero_lt_one φv.1 s⟫_ℝ +
        ⟪lam s, fderiv ℝ P (h1CurveExtVal zero_lt_one v s)
          (h1CurveExtVal zero_lt_one δv s) (h1CurveExtVal zero_lt_one φv.1 s)⟫_ℝ) :=
    (intervalIntegral.integral_add hK2 hC2).symm
  have hSubInt : (∫ s in (0 : ℝ)..1, rodVG' σ P v δv φv.1 lam δlam 0 s) =
      (∫ s in (0 : ℝ)..1, (σ s * ⟪h1CurveVel δv s, h1CurveVel φv.1 s⟫_ℝ +
        σ s * ⟪h1CurveVel v s, h1CurveVel η s⟫_ℝ)) -
      (∫ s in (0 : ℝ)..1, (⟪δlam s, h1CurveExtVal zero_lt_one φv.1 s⟫_ℝ +
        ⟪lam s, fderiv ℝ P (h1CurveExtVal zero_lt_one v s)
          (h1CurveExtVal zero_lt_one δv s) (h1CurveExtVal zero_lt_one φv.1 s)⟫_ℝ)) := by
    rw [← intervalIntegral.integral_sub (hK1.add hC1) (hK2.add hC2)]
    refine intervalIntegral.integral_congr_ae ?_
    obtain ⟨hTanVal, hTanVel⟩ := tangentH1Curve_deriv_ae_eq zero_lt_one P hP1 v φv
    have hηVel := h1CurveVel_bilinearEvalH1Curve zero_lt_one (fderiv ℝ P) hDP v δv φv.1
    filter_upwards [ae_uIoc_of_ae_Ioo_rod hTanVel,
      ae_uIoc_of_ae_Ioo_rod hηVel] with s hTs hηs hsmem
    have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hsmem; exact Set.Ioc_subset_Icc_self hsmem
    have hSymm : fderiv ℝ (fderiv ℝ P) (h1CurveExtVal zero_lt_one v s)
          (h1CurveExtVal zero_lt_one δv s) (h1CurveVel v s) (h1CurveExtVal zero_lt_one φv.1 s) =
        fderiv ℝ (fderiv ℝ P) (h1CurveExtVal zero_lt_one v s)
          (h1CurveVel v s) (h1CurveExtVal zero_lt_one δv s) (h1CurveExtVal zero_lt_one φv.1 s) :=
      DFunLike.congr_fun (((hP.contDiffAt (x := h1CurveExtVal zero_lt_one v s)).isSymmSndFDerivAt
        (by simp)).eq (h1CurveExtVal zero_lt_one δv s) (h1CurveVel v s))
        (h1CurveExtVal zero_lt_one φv.1 s)
    dsimp only [rodVG', rodVC, rodVW]
    simp only [zero_smul, add_zero]
    rw [hTs hsmem, hTanVal s hsIcc, hηs hsmem, hSymm, mul_add]
    ring
  rw [hSubInt, ← hAdd1, ← hAdd2]; abel

private theorem hasDerivAt_rod_lam_integral {d : ℕ} (y δy : H2Curve 1 d) (v δv : H1Curve 1 d)
    (φlam : L2Curve 1 d) :
    HasDerivAt
      (fun ε ↦ ∫ s in (0 : ℝ)..1,
        ⟪φlam s, h2CurveDerivExtVal zero_lt_one (y + ε • δy) s -
          h1CurveExtVal zero_lt_one (v + ε • δv) s⟫_ℝ)
      (∫ s in (0 : ℝ)..1,
        (⟪φlam s, h2CurveDerivExtVal zero_lt_one δy s⟫_ℝ -
          ⟪φlam s, h1CurveExtVal zero_lt_one δv s⟫_ℝ))
      (0 : ℝ) := by
  have hy_cont := continuous_h2CurveDerivExtVal zero_lt_one y
  have hδy_cont := continuous_h2CurveDerivExtVal zero_lt_one δy
  have hv_cont := continuous_h1CurveExtVal zero_lt_one v
  have hδv_cont := continuous_h1CurveExtVal zero_lt_one δv
  have hBase : IntervalIntegrable (fun s ↦
      ⟪φlam s, h2CurveDerivExtVal zero_lt_one y s - h1CurveExtVal zero_lt_one v s⟫_ℝ) volume 0 1 :=
    integrableOn_inner_cont_l2 (hy_cont.sub hv_cont) φlam
  have hSlope : IntervalIntegrable (fun s ↦
      ⟪φlam s, h2CurveDerivExtVal zero_lt_one δy s - h1CurveExtVal zero_lt_one δv s⟫_ℝ)
      volume 0 1 :=
    integrableOn_inner_cont_l2 (hδy_cont.sub hδv_cont) φlam
  have hSlopeEq : (∫ s in (0 : ℝ)..1,
      ⟪φlam s, h2CurveDerivExtVal zero_lt_one δy s - h1CurveExtVal zero_lt_one δv s⟫_ℝ) =
      ∫ s in (0 : ℝ)..1, (⟪φlam s, h2CurveDerivExtVal zero_lt_one δy s⟫_ℝ -
        ⟪φlam s, h1CurveExtVal zero_lt_one δv s⟫_ℝ) :=
    intervalIntegral.integral_congr fun s _ ↦ inner_sub_right _ _ _
  let I0 := ∫ s in (0 : ℝ)..1,
    ⟪φlam s, h2CurveDerivExtVal zero_lt_one y s - h1CurveExtVal zero_lt_one v s⟫_ℝ
  let I1 := ∫ s in (0 : ℝ)..1,
    (⟪φlam s, h2CurveDerivExtVal zero_lt_one δy s⟫_ℝ - ⟪φlam s, h1CurveExtVal zero_lt_one δv s⟫_ℝ)
  have hFunEq : ∀ ε : ℝ, (∫ s in (0 : ℝ)..1,
      ⟪φlam s, h2CurveDerivExtVal zero_lt_one (y + ε • δy) s -
        h1CurveExtVal zero_lt_one (v + ε • δv) s⟫_ℝ) = I0 + ε * I1 := fun ε ↦ by
    dsimp only [I0, I1]
    rw [← hSlopeEq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hBase (hSlope.const_mul ε)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [h2CurveDerivExtVal_add, h2CurveDerivExtVal_smul, h1CurveExtVal_add,
      h1CurveExtVal_smul, inner_sub_right, inner_add_right, inner_smul_right]
    ring
  refine (((hasDerivAt_const (0 : ℝ) I0).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const I1)).congr_of_eventuallyEq
      (Eventually.of_forall hFunEq)).congr_deriv (by ring)

/-- Continuous covariant Newton derivative identity for the mixed inextensible rod system on
`H2Curve 1 d × H1Curve 1 d × L2Curve 1 d`. -/
theorem hasDerivAt_rodResidual {d : ℕ} {σ : ℝ → ℝ}
    {ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {y δy φy : H2Curve 1 d} {v δv : H1Curve 1 d}
    {lam δlam φlam : L2Curve 1 d}
    (hσ : Continuous σ) (hω : ContDiff ℝ 1 ω) (hP : ContDiff ℝ 2 P)
    (φv : TangentH1Curve 1 d zero_lt_one P v) :
    HasDerivAt
      (fun ε ↦ rodResidual σ ω (y + ε • δy) (v + ε • δv) (lam + ε • δlam) φy
        (transportedH1Curve zero_lt_one P (hP.of_le one_le_two) (v + ε • δv) φv.1) φlam)
      (rodEuclideanDeriv σ (fderiv ℝ ω) y δy δv δlam φy φv.1 φlam +
        rodConnectionTerm σ v lam (fderiv ℝ P) (hP.fderiv_right (m := 1) le_rfl) δv φv.1)
      (0 : ℝ) := by
  have h1 := hasDerivAt_rod_y_integral hω y δy φy lam δlam
  have h2 := hasDerivAt_rod_v_integral hσ hP v δv φv lam δlam
  have h3 := hasDerivAt_rod_lam_integral y δy v δv φlam
  refine (((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [rodEuclideanDeriv_def]
  abel

/-- `sphereOrthProjDeriv` on `ℝ³` is `ContDiff ℝ 1`. -/
theorem contDiff_sphereOrthProjDeriv_r3 :
    ContDiff ℝ 1 (sphereOrthProjDeriv (E := EuclideanSpace ℝ (Fin 3))) := by
  have h : (sphereOrthProjDeriv (E := EuclideanSpace ℝ (Fin 3))) = fderiv ℝ sphereOrthProj :=
    funext fun y ↦ (fderiv_sphereOrthProj y).symm
  rw [h]; exact contDiff_sphereOrthProj.fderiv_right (m := 1) le_rfl

/-- Smooth inextensible rod configuration on `S² ⊂ ℝ³` in `H2Curve 1 3 × H1Curve 1 3 × L2Curve 1 3`
with valid stiffness `1 ≤ σ(s) = 2 < 3`, kinematic link `y'(s) = v(s) ∈ S²`, and tangent
perturbations vanishing at `{0, 1}`, proving that omitting `σ` from the connection term yields
half the true connection contribution (`-1 / 30` vs `-1 / 15`) and fails to match the true
directional derivative of the transported rod residual. -/
theorem rodConnectionTerm_ne_without_stiffness :
    let σ : ℝ → ℝ := fun _ ↦ 2
    let yFn : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sin s, 1 - Real.cos s, 0]
    let vFn : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.cos s, Real.sin s, 0]
    let δvFn : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (s * (1 - s)) • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1])
    let φvFn : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (s * (1 - s)) • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1])
    let ω₀ : EuclideanSpace ℝ (Fin 3) → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := 0
    ∃ (y : H2Curve 1 3) (v δv : H1Curve 1 3)
      (φv : TangentH1Curve 1 3 zero_lt_one sphereOrthProj v),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, h2CurveExtVal zero_lt_one y s = yFn s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, h2CurveDerivExtVal zero_lt_one y s = vFn s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, h1CurveExtVal zero_lt_one v s = vFn s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, h1CurveExtVal zero_lt_one δv s = δvFn s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, h1CurveExtVal zero_lt_one φv.1 s = φvFn s) ∧
      (0 : ℝ) < 1 ∧
      (∀ s : ℝ, (1 : ℝ) ≤ σ s ∧ σ s < 3) ∧
      IsInextensibleRod y ∧
      IsRodBoundaryValid (yFn 0) (yFn 1) (vFn 0) (vFn 1) y v ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        ⟪h1CurveExtVal zero_lt_one v s, h1CurveExtVal zero_lt_one δv s⟫_ℝ = 0 ∧
        ⟪h1CurveExtVal zero_lt_one v s, h1CurveExtVal zero_lt_one φv.1 s⟫_ℝ = 0) ∧
      h1CurveExtVal zero_lt_one δv 0 = 0 ∧ h1CurveExtVal zero_lt_one δv 1 = 0 ∧
      h1CurveExtVal zero_lt_one φv.1 0 = 0 ∧ h1CurveExtVal zero_lt_one φv.1 1 = 0 ∧
      rodConnectionTermLiteral v 0 sphereOrthProjDeriv
          contDiff_sphereOrthProjDeriv_r3 δv φv.1 =
        (1 / 2 : ℝ) * rodConnectionTerm σ v 0 sphereOrthProjDeriv
          contDiff_sphereOrthProjDeriv_r3 δv φv.1 ∧
      rodConnectionTerm σ v 0 sphereOrthProjDeriv
          contDiff_sphereOrthProjDeriv_r3 δv φv.1 ≠
        rodConnectionTermLiteral v 0 sphereOrthProjDeriv
          contDiff_sphereOrthProjDeriv_r3 δv φv.1 ∧
      HasDerivAt
        (fun ε ↦ rodResidual σ ω₀ y (v + ε • δv) 0 0
          (transportedH1Curve zero_lt_one sphereOrthProj
            (contDiff_sphereOrthProj.of_le one_le_two) (v + ε • δv) φv.1) 0)
        (rodEuclideanDeriv σ (fderiv ℝ ω₀) y 0 δv 0 0 φv.1 0 +
          rodConnectionTerm σ v 0 sphereOrthProjDeriv
            contDiff_sphereOrthProjDeriv_r3 δv φv.1)
        (0 : ℝ) ∧
      ¬ HasDerivAt
        (fun ε ↦ rodResidual σ ω₀ y (v + ε • δv) 0 0
          (transportedH1Curve zero_lt_one sphereOrthProj
            (contDiff_sphereOrthProj.of_le one_le_two) (v + ε • δv) φv.1) 0)
        (rodEuclideanDeriv σ (fderiv ℝ ω₀) y 0 δv 0 0 φv.1 0 +
          rodConnectionTermLiteral v 0 sphereOrthProjDeriv
            contDiff_sphereOrthProjDeriv_r3 δv φv.1)
        (0 : ℝ) := by
  intro σ yFn vFn δvFn φvFn ω₀
  let e₀ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
  let dvFn : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-Real.sin s, Real.cos s, 0]
  have hyEq : yFn = fun s ↦ Real.sin s • e₀ + (1 - Real.cos s) • e₁ := by
    ext s i; fin_cases i <;> simp [yFn, e₀, e₁]
  have hvEq : vFn = fun s ↦ Real.cos s • e₀ + Real.sin s • e₁ := by
    ext s i; fin_cases i <;> simp [vFn, e₀, e₁]
  have hdvEq : ∀ s, dvFn s = (-Real.sin s) • e₀ + Real.cos s • e₁ := fun s ↦ by
    ext i; fin_cases i <;> simp [dvFn, e₀, e₁]
  have hyDeriv : ∀ s : ℝ, HasDerivAt yFn (vFn s) s := fun s ↦ by
    rw [hyEq]
    have hcos : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin s) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_cos s)
    simpa [hvEq] using ((Real.hasDerivAt_sin s).smul_const e₀).fun_add (hcos.smul_const e₁)
  have hvSphere : ∀ s : ℝ, vFn s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun s ↦ by
    have hsq : ‖vFn s‖ ^ 2 = 1 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.isValue, vFn,
        WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      rw [add_comm]; exact Real.sin_sq_add_cos_sq s
    rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg (vFn s)]
  have hvOrtho : ∀ s : ℝ, ⟪vFn s, δvFn s⟫_ℝ = 0 ∧ ⟪vFn s, φvFn s⟫_ℝ = 0 := fun s ↦ by
    have h0 : ⟪vFn s, φvFn s⟫_ℝ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_three, vFn, φvFn]
    exact ⟨h0, h0⟩
  have hdv : ∀ s : ℝ, HasDerivAt vFn (dvFn s) s := fun s ↦ by
    rw [hvEq, hdvEq]
    exact ((Real.hasDerivAt_cos s).smul_const e₀).fun_add ((Real.hasDerivAt_sin s).smul_const e₁)
  have hySmooth : ContDiff ℝ 2 yFn := by
    rw [hyEq]
    exact (Real.contDiff_sin.smul contDiff_const).add
      ((contDiff_const.sub Real.contDiff_cos).smul contDiff_const)
  have hvSmooth : ContDiff ℝ 1 vFn := by
    rw [hvEq]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hφSmooth : ContDiff ℝ 1 φvFn :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const
  obtain ⟨y, hy_val, hy_deriv, _⟩ := exists_h2Curve_of_contDiff zero_lt_one hySmooth
  let v : H1Curve 1 3 := h1CurveOfContDiff zero_lt_one hvSmooth
  let δv : H1Curve 1 3 := h1CurveOfContDiff zero_lt_one hφSmooth
  have hv_val : ∀ s ∈ Set.Icc (0 : ℝ) 1, h1CurveExtVal zero_lt_one v s = vFn s := fun s hs ↦
    h1CurveExtVal_h1CurveOfContDiff zero_lt_one hvSmooth hs
  have hδv_val : ∀ s ∈ Set.Icc (0 : ℝ) 1, h1CurveExtVal zero_lt_one δv s = δvFn s := fun s hs ↦
    h1CurveExtVal_h1CurveOfContDiff zero_lt_one hφSmooth hs
  let φv : TangentH1Curve 1 3 zero_lt_one sphereOrthProj v :=
    ⟨δv, mem_tangentH1CurveSubmodule.mpr fun s ↦ by
      have hs1 := hδv_val s.1 s.2; have hs2 := hv_val s.1 s.2
      rw [h1CurveExtVal_of_mem zero_lt_one δv s.2] at hs1
      rw [h1CurveExtVal_of_mem zero_lt_one v s.2] at hs2
      rw [hs1, hs2]
      exact sphereOrthProj_eq_self_of_inner_eq_zero (hvOrtho s.1).2⟩
  have hConnFun : (fun t : ℝ ↦ sphereOrthProjDeriv (vFn t) (δvFn t) (φvFn t)) =
      fun t : ℝ ↦ -((t * (1 - t)) ^ 2 • vFn t) := by
    ext t
    have hInner1 : ⟪δvFn t, φvFn t⟫_ℝ = (t * (1 - t)) ^ 2 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, δvFn, φvFn, PiLp.smul_apply,
        smul_eq_mul, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, mul_one, zero_add, RCLike.inner_apply, conj_trivial]
      ring
    rw [sphereOrthProjDeriv_apply, hInner1, (hvOrtho t).2, zero_smul, sub_zero]
  have hDConn : ∀ s : ℝ, HasDerivAt (fun t ↦ sphereOrthProjDeriv (vFn t) (δvFn t) (φvFn t))
      (-((2 * (s * (1 - s)) * (1 - 2 * s)) • vFn s + (s * (1 - s)) ^ 2 • dvFn s)) s := fun s ↦ by
    have hPoly : HasDerivAt (fun t : ℝ ↦ (t * (1 - t)) ^ 2)
        (2 * (s * (1 - s)) * (1 - 2 * s)) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * s) s := by
        simpa using (hasDerivAt_id s).fun_sub (hasDerivAt_pow 2 s)
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - t ^ 2) ^ 2)
          ((2 : ℕ) * (s - s ^ 2) ^ (2 - 1) * (1 - 2 * s)) s := h1.pow 2
      have hFun : (fun t : ℝ ↦ (t - t ^ 2) ^ 2) = fun t : ℝ ↦ (t * (1 - t)) ^ 2 := by ext t; ring
      rw [hFun] at h2; convert h2 using 1; ring
    rw [hConnFun]
    convert (hPoly.smul (hdv s)).fun_neg using 1
    abel
  have hIntegrandAE : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
      ⟪h1CurveVel v s, h1CurveVel (bilinearEvalH1Curve zero_lt_one sphereOrthProjDeriv
        contDiff_sphereOrthProjDeriv_r3 v δv φv.1) s⟫_ℝ =
      -(s * (1 - s)) ^ 2 := by
    let hP' := contDiff_sphereOrthProjDeriv_r3
    filter_upwards [ae_hasDerivAt_h1CurveExtVal zero_lt_one v,
      ae_hasDerivAt_h1CurveExtVal zero_lt_one
        (bilinearEvalH1Curve zero_lt_one sphereOrthProjDeriv hP' v δv φv.1),
      ae_restrict_mem measurableSet_Ioo] with s hvs hcs hs
    have hnhds_v : h1CurveExtVal zero_lt_one v =ᶠ[𝓝 s] vFn :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ hv_val t (Ioo_subset_Icc_self ht)
    have hv_eq : h1CurveVel v s = dvFn s := (hvs.congr_of_eventuallyEq hnhds_v.symm).unique (hdv s)
    have hnhds_c : h1CurveExtVal zero_lt_one
        (bilinearEvalH1Curve zero_lt_one sphereOrthProjDeriv hP' v δv φv.1) =ᶠ[𝓝 s]
        fun t ↦ sphereOrthProjDeriv (vFn t) (δvFn t) (φvFn t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ by
        have htIcc := Ioo_subset_Icc_self ht
        rw [h1CurveExtVal_bilinearEvalH1Curve zero_lt_one sphereOrthProjDeriv hP' v δv φv.1 htIcc,
          hv_val t htIcc, hδv_val t htIcc]
    have hc_eq : h1CurveVel (bilinearEvalH1Curve zero_lt_one sphereOrthProjDeriv hP' v δv φv.1) s =
        -((2 * (s * (1 - s)) * (1 - 2 * s)) • vFn s + (s * (1 - s)) ^ 2 • dvFn s) :=
      (hcs.congr_of_eventuallyEq hnhds_c.symm).unique (hDConn s)
    have hdv_v : ⟪dvFn s, vFn s⟫_ℝ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, dvFn, vFn,
        WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, add_zero, RCLike.inner_apply, conj_trivial]
      ring
    have hdv_dv : ⟪dvFn s, dvFn s⟫_ℝ = 1 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, dvFn,
        WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, add_zero, RCLike.inner_apply, conj_trivial]
      have hsq : -Real.sin s * -Real.sin s + Real.cos s * Real.cos s =
          Real.sin s ^ 2 + Real.cos s ^ 2 := by ring
      rw [hsq, Real.sin_sq_add_cos_sq]
    rw [hv_eq, hc_eq, inner_neg_right, inner_add_right, inner_smul_right, inner_smul_right,
      hdv_v, hdv_dv, mul_zero, zero_add, mul_one]
  have hAntiDeriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(t ^ 3 / 3 - t ^ 4 / 2 + t ^ 5 / 5)) (-(s * (1 - s)) ^ 2) s := by
    intro s _
    convert ((((hasDerivAt_pow 3 s).div_const 3).fun_sub
      ((hasDerivAt_pow 4 s).div_const 2)).fun_add
      ((hasDerivAt_pow 5 s).div_const 5)).fun_neg using 1
    ring
  have hIntVal : ∫ s in (0 : ℝ)..1, -(s * (1 - s)) ^ 2 = -(1 / 30 : ℝ) := by
    have hPolyCont : Continuous (fun t : ℝ ↦ -(t * (1 - t)) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hAntiDeriv
      (hPolyCont.intervalIntegrable 0 1)]
    norm_num
  have hLit : rodConnectionTermLiteral v 0 sphereOrthProjDeriv
      contDiff_sphereOrthProjDeriv_r3 δv φv.1 = -(1 / 30 : ℝ) := by
    rw [rodConnectionTermLiteral_def]
    have hIntCongr : (∫ s in (0 : ℝ)..1,
        (⟪h1CurveVel v s, h1CurveVel (bilinearEvalH1Curve zero_lt_one sphereOrthProjDeriv
          contDiff_sphereOrthProjDeriv_r3 v δv φv.1) s⟫_ℝ -
        ⟪(0 : L2Curve 1 3) s, sphereOrthProjDeriv (h1CurveExtVal zero_lt_one v s)
          (h1CurveExtVal zero_lt_one δv s) (h1CurveExtVal zero_lt_one φv.1 s)⟫_ℝ)) =
        ∫ s in (0 : ℝ)..1, -(s * (1 - s)) ^ 2 := by
      have hz : ((0 : L2Curve 1 3) : ℝ → EuclideanSpace ℝ (Fin 3)) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] 0 := Lp.coeFn_zero _ _ _
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_Ioo_rod hIntegrandAE, ae_uIoc_of_ae_Ioo_rod hz] with s hs hzs
        hsmem
      rw [hzs hsmem]; simp [hs hsmem]
    rw [hIntCongr, hIntVal]
  have hTrue : rodConnectionTerm σ v 0 sphereOrthProjDeriv
      contDiff_sphereOrthProjDeriv_r3 δv φv.1 = -(1 / 15 : ℝ) := by
    rw [rodConnectionTerm_def]
    have hIntCongr : (∫ s in (0 : ℝ)..1,
        (σ s * ⟪h1CurveVel v s, h1CurveVel (bilinearEvalH1Curve zero_lt_one sphereOrthProjDeriv
          contDiff_sphereOrthProjDeriv_r3 v δv φv.1) s⟫_ℝ -
        ⟪(0 : L2Curve 1 3) s, sphereOrthProjDeriv (h1CurveExtVal zero_lt_one v s)
          (h1CurveExtVal zero_lt_one δv s) (h1CurveExtVal zero_lt_one φv.1 s)⟫_ℝ)) =
        ∫ s in (0 : ℝ)..1, 2 * (-(s * (1 - s)) ^ 2) := by
      have hz : ((0 : L2Curve 1 3) : ℝ → EuclideanSpace ℝ (Fin 3)) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] 0 := Lp.coeFn_zero _ _ _
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_Ioo_rod hIntegrandAE, ae_uIoc_of_ae_Ioo_rod hz] with s hs hzs
        hsmem
      rw [hzs hsmem]; simp [σ, hs hsmem]
    rw [hIntCongr, intervalIntegral.integral_const_mul, hIntVal]
    norm_num
  have hNe : rodConnectionTerm σ v 0 sphereOrthProjDeriv
        contDiff_sphereOrthProjDeriv_r3 δv φv.1 ≠
      rodConnectionTermLiteral v 0 sphereOrthProjDeriv
        contDiff_sphereOrthProjDeriv_r3 δv φv.1 := by
    rw [hTrue, hLit]; norm_num
  have hDerivRaw := hasDerivAt_rodResidual (σ := σ) (ω := ω₀) (P := sphereOrthProj)
    (y := y) (δy := 0) (φy := 0) (v := v) (δv := δv) (lam := 0) (δlam := 0) (φlam := 0)
    continuous_const contDiff_const contDiff_sphereOrthProj φv
  have hfderivP : fderiv ℝ (sphereOrthProj (E := EuclideanSpace ℝ (Fin 3))) =
      sphereOrthProjDeriv := funext fderiv_sphereOrthProj
  have hDerivTrue : HasDerivAt
      (fun ε ↦ rodResidual σ ω₀ y (v + ε • δv) 0 0
        (transportedH1Curve zero_lt_one sphereOrthProj
          (contDiff_sphereOrthProj.of_le one_le_two) (v + ε • δv) φv.1) 0)
      (rodEuclideanDeriv σ (fderiv ℝ ω₀) y 0 δv 0 0 φv.1 0 +
        rodConnectionTerm σ v 0 sphereOrthProjDeriv
          contDiff_sphereOrthProjDeriv_r3 δv φv.1)
      (0 : ℝ) := by
    refine (hDerivRaw.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
    · simp only [smul_zero, add_zero]
    · simp only [rodEuclideanDeriv_def, rodConnectionTerm_def, hfderivP]
  refine ⟨y, v, δv, φv, hy_val, ?_, hv_val, hδv_val, hδv_val, zero_lt_one,
    fun _ ↦ ⟨by norm_num [σ], by norm_num [σ]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hNe,
    hDerivTrue, fun hFalse ↦ hNe (add_left_cancel (hDerivTrue.unique hFalse))⟩
  · intro s hs; rw [hy_deriv s hs, (hyDeriv s).deriv]
  · intro s hs; rw [hy_deriv s hs, (hyDeriv s).deriv]; exact hvSphere s
  · refine ⟨?_, ?_, ?_, ?_, fun s hs ↦ ?_⟩
    · exact hy_val 0 ⟨le_rfl, zero_le_one⟩
    · exact hy_val 1 ⟨zero_le_one, le_rfl⟩
    · exact hv_val 0 ⟨le_rfl, zero_le_one⟩
    · exact hv_val 1 ⟨zero_le_one, le_rfl⟩
    · rw [hv_val s hs]; exact hvSphere s
  · intro s hs; rw [hv_val s hs, hδv_val s hs]; exact hvOrtho s
  · rw [hδv_val 0 ⟨le_rfl, zero_le_one⟩]; simp [δvFn]
  · rw [hδv_val 1 ⟨zero_le_one, le_rfl⟩]; simp [δvFn]
  · rw [hδv_val 0 ⟨le_rfl, zero_le_one⟩]; simp [δvFn]
  · rw [hδv_val 1 ⟨zero_le_one, le_rfl⟩]; simp [δvFn]
  · rw [hLit, hTrue]; norm_num

/-- Initial left endpoint position `y(0) = (0, 0, 0)` in the inextensible rod experiment. -/
noncomputable def rodInitY0 : EuclideanSpace ℝ (Fin 3) := 0

/-- Definitional formula for `rodInitY0`. -/
theorem rodInitY0_def : rodInitY0 = 0 := by rfl

/-- Initial right endpoint position `y(1) = (4 / 5, 0, 0)` (`(0.8, 0, 0)`). -/
noncomputable def rodInitY1 : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![4 / 5, 0, 0]

/-- Definitional formula for `rodInitY1`. -/
theorem rodInitY1_def : rodInitY1 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![4 / 5, 0, 0] := by rfl

/-- Initial left endpoint tangent direction `v(0) = (√5)⁻¹ (1, 0, 2)`. -/
noncomputable def rodInitV0 : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 5)⁻¹ • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 2])

/-- Definitional formula for `rodInitV0`. -/
theorem rodInitV0_def :
    rodInitV0 = (Real.sqrt 5)⁻¹ • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 2]) := by rfl

/-- Initial right endpoint tangent direction `v(1) = (√(1.64))⁻¹ (1, 0, 0.8)`. -/
noncomputable def rodInitV1 : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (41 / 25))⁻¹ • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 4 / 5])

/-- Definitional formula for `rodInitV1`. -/
theorem rodInitV1_def :
    rodInitV1 =
      (Real.sqrt (41 / 25))⁻¹ • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 4 / 5]) := by rfl

/-- The left endpoint tangent condition `rodInitV0` lies on the unit sphere `S²`. -/
theorem rodInitV0_mem_sphere : rodInitV0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    rodInitV0_def, norm_smul, mul_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 5)),
    inv_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp
  norm_num

/-- The right endpoint tangent condition `rodInitV1` lies on the unit sphere `S²`. -/
theorem rodInitV1_mem_sphere : rodInitV1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    rodInitV1_def, norm_smul, mul_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (41 / 25))),
    inv_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp
  norm_num

end InextensibleRod

end Papers.arxiv_2507_13836
