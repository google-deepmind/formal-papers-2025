module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Diatta, M. Ciss, A. S. Diallo, "Ricci
   Solitons on a family of three dimensional Lorentzian Walker manifolds", arXiv:2508.10217,
   https://arxiv.org/abs/2508.10217. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.WickMetric
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Papers.arxiv_2508_10217.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Pseudo-Riemannian Ricci Solitons and the Coordinate Soliton PDE System

This module formalizes pseudo-Riemannian Ricci solitons (`eq3.1`), gradient Ricci solitons, the
coordinate Lie-derivative formulas (`eq3.2`), and the characterization PDE system `(C1)`–`(C6)` on
three-dimensional Walker manifolds `(U, walkerMetric U f hf ε hε)` from Section 3 of Diatta, Ciss,
and Diallo (`arXiv:2508.10217`).

## Main declarations

* `Papers.arxiv_2508_10217.IsEinsteinMetric`,
  `Papers.arxiv_2508_10217.IsPseudoRicciSoliton`,
  `Papers.arxiv_2508_10217.IsShrinkingSoliton`, `Papers.arxiv_2508_10217.IsSteadySoliton`,
  `Papers.arxiv_2508_10217.IsExpandingSoliton`,
  `Papers.arxiv_2508_10217.IsNontrivialPseudoRicciSoliton`,
  `Papers.arxiv_2508_10217.IsGradientPseudoRicciSoliton`: general pseudo-Riemannian Einstein
  metrics, Ricci solitons `𝓛_X g + ρ = λ g`, non-triviality (non-Einstein), and gradient solitons
  via `TauCeti.Manifold.lorentzGrad`, together with equivalence bridges to
  `PaperLib.Geometry.PseudoRiemannian.Soliton`.
* `Papers.arxiv_2508_10217.walkerFieldCoeff`,
  `Papers.arxiv_2508_10217.contDiffOn_walkerFieldCoeff`,
  `Papers.arxiv_2508_10217.lorentzGrad_walkerMetric`,
  `Papers.arxiv_2508_10217.isEinsteinMetric_walkerMetric_iff`: coordinate extraction for smooth
  vector fields, gradient formula, and Einstein characterization on 3D Walker manifolds.
* `Papers.arxiv_2508_10217.lieDerivMetric_walkerField_dt_dt` through
  `Papers.arxiv_2508_10217.lieDerivMetric_walkerField_dy_dy`: all components of `eq3.2`.
* `Papers.arxiv_2508_10217.IsWalkerSolitonPDE`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_walkerField_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_walkerMetric_iff`: equivalence between `eq3.1`
  and the coordinate PDE system `(C1)`–`(C6)` (with `(C6)` repaired).

## Source correspondence

* Section 3 of Diatta, Ciss, and Diallo (`arXiv:2508.10217`):
  - Equation (3.1): `IsPseudoRicciSoliton`, `IsGradientPseudoRicciSoliton`,
    `IsNontrivialPseudoRicciSoliton`, `IsShrinkingSoliton`, `IsSteadySoliton`,
    `IsExpandingSoliton`.
  - Equation (3.2): `lieDerivMetric_walkerField_dt_dt` through `lieDerivMetric_walkerField_dy_dy`.
  - Conditions `(C1)`–`(C6)`: `IsWalkerSolitonPDE`, `isPseudoRicciSoliton_walkerField_iff`.

## Formalization Notes

In `arXiv:2508.10217`, condition `(C6)` in the proof of Theorem 3.1 (and correspondingly `(C'6)`
and `(C''6)` in the proofs of Corollaries 3.2 and 3.3) writes `2(f C_y + 2 A_y)` instead of
`2(f C_y + A_y)` from `(𝓛_X g_f)(∂_y, ∂_y) = X(f) + 2 f C_y + 2 A_y` (`eq3.2`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Matrix Metric Set TopologicalSpace VectorField
open TauCeti.Manifold hiding IsShrinkingSoliton IsSteadySoliton IsExpandingSoliton
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2508_10217

/-! ### 1. General Pseudo-Riemannian Ricci Solitons and Coordinate Extraction -/

section GeneralSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A smooth nondegenerate pseudo-Riemannian metric `g` is **Einstein** if there exists a constant
`c : ℝ` such that `Ric_p = c g_p` everywhere on `M`. -/
def IsEinsteinMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  ∃ c : ℝ, ∀ p : M, g.leviCivitaConnection.ricciTensor p = c • (g p).toBilinForm

theorem isEinsteinMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsEinsteinMetric g ↔
      let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
      ∃ c : ℝ, ∀ p : M, g.leviCivitaConnection.ricciTensor p = c • (g p).toBilinForm :=
  Iff.rfl

@[simp, grind =]
theorem isEinsteinMetric_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsEinsteinMetric g ↔
      let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
      ∃ c : ℝ, ∀ p : M, g.leviCivitaConnection.ricciTensor p = c • (g p).toBilinForm :=
  Iff.rfl

/-- A **pseudo-Riemannian Ricci soliton** (`eq3.1`): a smooth vector field `X` and real
constant `λ` solving `𝓛_X g + ρ = λ g` on `(M, g)`. -/
structure IsPseudoRicciSoliton (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π p : M, TangentSpace I p) (lam : ℝ) : Prop where
  /-- The soliton vector field `X` is `C^∞`-smooth. -/
  contMDiff : ContMDiff I I.tangent ∞ (fun p : M ↦ TotalSpace.mk' E p (X p))
  /-- The pointwise Ricci soliton equation `𝓛_X g + ρ = λ g`. -/
  soliton_eq :
    let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    ∀ p : M,
      g.lieDerivMetric g.leviCivitaConnection X p + g.leviCivitaConnection.ricciTensor p =
        lam • (g p).toBilinForm

theorem isPseudoRicciSoliton_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π p : M, TangentSpace I p) (lam : ℝ) :
    IsPseudoRicciSoliton g X lam ↔
      ContMDiff I I.tangent ∞ (fun p : M ↦ TotalSpace.mk' E p (X p)) ∧
        let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
        ∀ p : M,
          g.lieDerivMetric g.leviCivitaConnection X p + g.leviCivitaConnection.ricciTensor p =
            lam • (g p).toBilinForm :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp, grind =]
theorem isPseudoRicciSoliton_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π p : M, TangentSpace I p) (lam : ℝ) :
    IsPseudoRicciSoliton g X lam ↔
      ContMDiff I I.tangent ∞ (fun p : M ↦ TotalSpace.mk' E p (X p)) ∧
        let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
        ∀ p : M,
          g.lieDerivMetric g.leviCivitaConnection X p + g.leviCivitaConnection.ricciTensor p =
            lam • (g p).toBilinForm :=
  isPseudoRicciSoliton_def g X lam

/-- A Ricci soliton is **shrinking** when `λ > 0`. -/
def IsShrinkingSoliton (lam : ℝ) : Prop := 0 < lam

theorem isShrinkingSoliton_def (lam : ℝ) : IsShrinkingSoliton lam ↔ 0 < lam := Iff.rfl

@[simp, grind =]
theorem isShrinkingSoliton_iff (lam : ℝ) : IsShrinkingSoliton lam ↔ 0 < lam := Iff.rfl

/-- A Ricci soliton is **steady** when `λ = 0`. -/
def IsSteadySoliton (lam : ℝ) : Prop := lam = 0

theorem isSteadySoliton_def (lam : ℝ) : IsSteadySoliton lam ↔ lam = 0 := Iff.rfl

@[simp, grind =]
theorem isSteadySoliton_iff (lam : ℝ) : IsSteadySoliton lam ↔ lam = 0 := Iff.rfl

/-- A Ricci soliton is **expanding** when `λ < 0`. -/
def IsExpandingSoliton (lam : ℝ) : Prop := lam < 0

theorem isExpandingSoliton_def (lam : ℝ) : IsExpandingSoliton lam ↔ lam < 0 := Iff.rfl

@[simp, grind =]
theorem isExpandingSoliton_iff (lam : ℝ) : IsExpandingSoliton lam ↔ lam < 0 := Iff.rfl

/-- Bridge from `IsShrinkingSoliton` to `TauCeti.Manifold.IsShrinkingSoliton` (plus convention). -/
theorem isShrinkingSoliton_iff_horizon (lam : ℝ) :
    IsShrinkingSoliton lam ↔ TauCeti.Manifold.IsShrinkingSoliton (-lam) := by
  simp [TauCeti.Manifold.isShrinkingSoliton_iff]

/-- Bridge from `IsSteadySoliton` to `TauCeti.Manifold.IsSteadySoliton` (plus convention). -/
theorem isSteadySoliton_iff_horizon (lam : ℝ) :
    IsSteadySoliton lam ↔ TauCeti.Manifold.IsSteadySoliton (-lam) := by
  simp [TauCeti.Manifold.isSteadySoliton_iff]

/-- Bridge from `IsExpandingSoliton` to `TauCeti.Manifold.IsExpandingSoliton` (plus convention). -/
theorem isExpandingSoliton_iff_horizon (lam : ℝ) :
    IsExpandingSoliton lam ↔ TauCeti.Manifold.IsExpandingSoliton (-lam) := by
  simp [TauCeti.Manifold.isExpandingSoliton_iff]

/-- A Ricci soliton `(M, g, X, λ)` is **non-trivial** if `(M, g)` is not Einstein. -/
def IsNontrivialPseudoRicciSoliton (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π p : M, TangentSpace I p) (lam : ℝ) : Prop :=
  IsPseudoRicciSoliton g X lam ∧ ¬ IsEinsteinMetric g

theorem isNontrivialPseudoRicciSoliton_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π p : M, TangentSpace I p) (lam : ℝ) :
    IsNontrivialPseudoRicciSoliton g X lam ↔
      IsPseudoRicciSoliton g X lam ∧ ¬ IsEinsteinMetric g :=
  Iff.rfl

@[simp, grind =]
theorem isNontrivialPseudoRicciSoliton_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π p : M, TangentSpace I p) (lam : ℝ) :
    IsNontrivialPseudoRicciSoliton g X lam ↔
      IsPseudoRicciSoliton g X lam ∧ ¬ IsEinsteinMetric g :=
  Iff.rfl

/-- Any pseudo-Riemannian Ricci soliton with a Killing potential field is Einstein. -/
theorem IsPseudoRicciSoliton.isEinsteinMetric_of_isKillingField
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {X : Π p : M, TangentSpace I p} {lam : ℝ} (hsol : IsPseudoRicciSoliton g X lam)
    (hK : g.IsKillingField g.leviCivitaConnection X) :
    IsEinsteinMetric g := by
  let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  refine ⟨lam, fun p ↦ ?_⟩
  have h := hsol.soliton_eq p
  rw [(g.isKillingField_iff g.leviCivitaConnection X).mp hK p, zero_add] at h
  exact h

/-- Congruence under pointwise equality of vector fields. -/
theorem IsPseudoRicciSoliton.congr_field
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {X Y : Π p : M, TangentSpace I p} {lam : ℝ} (hsol : IsPseudoRicciSoliton g X lam)
    (hXY : X = Y) : IsPseudoRicciSoliton g Y lam :=
  hXY ▸ hsol

/-- A **gradient pseudo-Riemannian Ricci soliton**: a smooth potential function `h : M → ℝ` whose
metric gradient `lorentzGrad g h` satisfies `𝓛_{grad h} g + ρ = λ g`. -/
def IsGradientPseudoRicciSoliton (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (h : M → ℝ) (lam : ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ h ∧ IsPseudoRicciSoliton g (lorentzGrad g h) lam

theorem isGradientPseudoRicciSoliton_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (h : M → ℝ) (lam : ℝ) :
    IsGradientPseudoRicciSoliton g h lam ↔
      ContMDiff I 𝓘(ℝ) ∞ h ∧ IsPseudoRicciSoliton g (lorentzGrad g h) lam :=
  Iff.rfl

@[simp, grind =]
theorem isGradientPseudoRicciSoliton_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (h : M → ℝ) (lam : ℝ) :
    IsGradientPseudoRicciSoliton g h lam ↔
      ContMDiff I 𝓘(ℝ) ∞ h ∧ IsPseudoRicciSoliton g (lorentzGrad g h) lam :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem cmdiff_const_smul_section_iff {c : ℝ} (hc : c ≠ 0)
    (X : Π p : M, TangentSpace I p) :
    CMDiff ∞ (T% (c • X)) ↔ CMDiff ∞ (T% X) := by
  constructor
  · intro hcX
    have heq : X = (c⁻¹) • (c • X) := by
      funext p; change X p = c⁻¹ • (c • X p); rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [heq]
    exact (contMDiff_const (c := c⁻¹)).smul_section hcX
  · intro hX
    exact (contMDiff_const (c := c)).smul_section hX

omit [T2Space M] in
private theorem lieDerivMetric_const_smul_field
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ)
    {X : Π p : M, TangentSpace I p} (hX : CMDiff ∞ (T% X))
    (p : M) (u v : TangentSpace I p) :
    g.lieDerivMetric g.leviCivitaConnection (c • X) p u v =
      c * g.lieDerivMetric g.leviCivitaConnection X p u v := by
  have hc : MDiffAt (fun _ : M ↦ c) p := mdifferentiableAt_const
  have hXd : MDiffAt (T% X) p := (hX p).mdifferentiableAt (by simp)
  have hleib := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hXd hc
  have hcov (w : TangentSpace I p) :
      g.leviCivitaConnection (c • X) p w = c • g.leviCivitaConnection X p w := by
    change g.leviCivitaConnection ((fun _ : M ↦ c) • X) p w = _
    rw [hleib, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
      zero_apply, zero_smul, add_zero]
  rw [g.lieDerivMetric_apply, g.lieDerivMetric_apply, hcov u, hcov v, map_smul, smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul]
  ring

omit [T2Space M] in
private theorem lorentzGrad_const_mul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    lorentzGrad g (fun y ↦ c * h y) = c • lorentzGrad g h := by
  funext p
  refine ((eq_lorentzGrad_iff g (fun y ↦ c * h y) p (c • lorentzGrad g h p)).2 fun w ↦ ?_).symm
  have hhd := (hh p).mdifferentiableAt (by simp)
  have hmul := congrArg (fun L : TangentSpace I p →L[ℝ] ℝ ↦ L w)
    (mvfderiv_mul (mdifferentiableAt_const (c := c)) hhd)
  simp only [smul_apply, mvfderiv_const, smul_zero, add_zero, smul_eq_mul] at hmul
  rw [map_smul, smul_apply, smul_eq_mul, apply_lorentzGrad_apply]
  exact hmul.symm

/-- Bridge from `IsPseudoRicciSoliton` (`𝓛_X g + ρ = λ g`) to
`ContMDiffNondegenerateMetric.IsEtaRicciSoliton` (`𝓛_{(2 • X)} g + 2(-λ) g + 2 ρ = 0`). -/
theorem isPseudoRicciSoliton_iff_isEtaRicciSoliton
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π p : M, TangentSpace I p) (lam : ℝ) :
    IsPseudoRicciSoliton g X lam ↔
      g.IsEtaRicciSoliton ((2 : ℝ) • X) (fun _ _ ↦ (0 : ℝ)) 0 (-lam) := by
  rw [isPseudoRicciSoliton_iff, ContMDiffNondegenerateMetric.isEtaRicciSoliton_iff]
  constructor
  · rintro ⟨hX, heq⟩
    have h2X : CMDiff ∞ (T% ((2 : ℝ) • X)) := (cmdiff_const_smul_section_iff two_ne_zero X).2 hX
    refine ⟨h2X, fun p u v ↦ ?_⟩
    have hp := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I p) ↦ B u v) (heq p)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply] at hp
    rw [lieDerivMetric_const_smul_field g 2 hX p u v]
    linarith
  · rintro ⟨h2X, heq⟩
    have hX : CMDiff ∞ (T% X) := (cmdiff_const_smul_section_iff two_ne_zero X).1 h2X
    refine ⟨hX, fun p ↦ ?_⟩
    ext u v
    have hpt := heq p u v
    rw [lieDerivMetric_const_smul_field g 2 hX p u v] at hpt
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply]
    linarith

/-- Bridge from `IsGradientPseudoRicciSoliton` (`𝓛_{grad h} g + ρ = λ g`) to
`ContMDiffNondegenerateMetric.IsGradientEtaRicciSoliton` (`Hess(2 h) + ρ + (-λ) g = 0`). -/
theorem isGradientPseudoRicciSoliton_iff_isGradientEtaRicciSoliton
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (h : M → ℝ) (lam : ℝ) :
    IsGradientPseudoRicciSoliton g h lam ↔
      g.IsGradientEtaRicciSoliton ((2 : ℝ) • h) (fun _ _ ↦ (0 : ℝ)) 0 (-lam) := by
  have hsm : ContMDiff I 𝓘(ℝ) ∞ h ↔ ContMDiff I 𝓘(ℝ) ∞ ((2 : ℝ) • h) := by
    refine ⟨fun hh ↦ (contMDiff_const (c := (2 : ℝ))).mul hh, fun h2h ↦ ?_⟩
    have heq : h = fun p ↦ (2⁻¹ : ℝ) * ((2 : ℝ) • h) p := by
      funext p; change h p = 2⁻¹ * (2 * h p); ring
    rw [heq]
    exact (contMDiff_const (c := (2⁻¹ : ℝ))).mul h2h
  rw [isGradientPseudoRicciSoliton_iff, isPseudoRicciSoliton_iff_isEtaRicciSoliton,
    ContMDiffNondegenerateMetric.isGradientEtaRicciSoliton_iff]
  constructor
  · rintro ⟨hh, heta⟩
    have h2h : ContMDiff I 𝓘(ℝ) ∞ ((2 : ℝ) • h) := hsm.1 hh
    have hgrad_eq : lorentzGrad g ((2 : ℝ) • h) = (2 : ℝ) • lorentzGrad g h :=
      lorentzGrad_const_mul g 2 hh
    rw [← hgrad_eq] at heta
    have hg :=
      (g.isGradientEtaRicciSoliton_iff_isEtaRicciSoliton_lorentzGrad h2h (fun _ _ ↦ (0 : ℝ)) 0
        (-lam)).2 heta
    exact (ContMDiffNondegenerateMetric.isGradientEtaRicciSoliton_iff g _ _ _ _).1 hg
  · intro hg
    have hh : ContMDiff I 𝓘(ℝ) ∞ h := hsm.2 hg.1
    have h2h : ContMDiff I 𝓘(ℝ) ∞ ((2 : ℝ) • h) := hg.1
    have hgrad_eq : lorentzGrad g ((2 : ℝ) • h) = (2 : ℝ) • lorentzGrad g h :=
      lorentzGrad_const_mul g 2 hh
    have heta :=
      (g.isGradientEtaRicciSoliton_iff_isEtaRicciSoliton_lorentzGrad h2h (fun _ _ ↦ (0 : ℝ)) 0
        (-lam)).1 ((ContMDiffNondegenerateMetric.isGradientEtaRicciSoliton_iff g _ _ _ _).2 hg)
    rw [hgrad_eq] at heta
    exact ⟨hh, heta⟩

end GeneralSoliton

/-- The `i`-th coordinate component of a vector field `X` on `U : Opens E3`, extended by `0`
outside `U`. -/
def walkerFieldCoeff (U : Opens E3) (X : Π p : U, TangentSpace I3 p) (i : Fin 3) (q : E3) : ℝ :=
  let _ := Classical.propDecidable (q ∈ (U : Set E3))
  if hq : q ∈ (U : Set E3) then walkerTangentEquiv ⟨q, hq⟩ (X ⟨q, hq⟩) i else 0

theorem walkerFieldCoeff_def (U : Opens E3) (X : Π p : U, TangentSpace I3 p) (i : Fin 3)
    (q : E3) :
    walkerFieldCoeff U X i q =
      let _ := Classical.propDecidable (q ∈ (U : Set E3))
      if hq : q ∈ (U : Set E3) then walkerTangentEquiv ⟨q, hq⟩ (X ⟨q, hq⟩) i else 0 := by
  rfl

@[simp, grind =]
theorem walkerFieldCoeff_coe (U : Opens E3) (X : Π p : U, TangentSpace I3 p) (i : Fin 3)
    (p : U) :
    walkerFieldCoeff U X i p.1 = walkerTangentEquiv p (X p) i := by
  simp [walkerFieldCoeff_def]

/-- Every vector field `X` on `U` is represented as `walkerField U` of its coordinate functions. -/
theorem walkerField_walkerFieldCoeff (U : Opens E3) (X : Π p : U, TangentSpace I3 p) :
    X = walkerField U (fun q ↦ mkWalkerPt
      (walkerFieldCoeff U X 0 q) (walkerFieldCoeff U X 1 q) (walkerFieldCoeff U X 2 q)) := by
  funext p
  apply (walkerTangentEquiv p).injective
  rw [walkerTangentEquiv_walkerField]
  ext i
  fin_cases i <;> simp

/-- The coordinate component functions `walkerFieldCoeff U X i` of a smooth vector field `X` on
`U : Opens E3` are `C^∞` on `(U : Set E3)`. -/
theorem contDiffOn_walkerFieldCoeff {U : Opens E3} {X : Π p : U, TangentSpace I3 p}
    (hX : ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (X p))) (i : Fin 3) :
    ContDiffOn ℝ ∞ (walkerFieldCoeff U X i) (U : Set E3) := by
  classical
  intro q₀ hq₀
  let p₀ : U := ⟨q₀, hq₀⟩
  let e := trivializationAt E3 (TangentSpace I3 : U → Type _) p₀
  have hp₀ : p₀ ∈ e.baseSet := mem_baseSet_trivializationAt E3 (TangentSpace I3 : U → Type _) p₀
  let sec : U → E3 := fun q ↦ (e ⟨q, X q⟩).2
  have hsec : ContMDiffAt I3 𝓘(ℝ, E3) ∞ sec p₀ :=
    (e.contMDiffAt_section_iff (IB := I3) (n := ∞) (s := X) hp₀).mp (hX p₀)
  have htarget : (extChartAt I3 p₀).target ∈ 𝓝 q₀ := by
    rw [Opens.extChartAt_opens_target]
    exact U.isOpen.mem_nhds hq₀
  have hsymm_mdiff : ContMDiffAt 𝓘(ℝ, E3) I3 ∞ (extChartAt I3 p₀).symm q₀ :=
    (contMDiffOn_extChartAt_symm p₀).contMDiffAt htarget
  have hsymm_p₀ : (extChartAt I3 p₀).symm q₀ = p₀ := by
    change (extChartAt I3 p₀).symm (extChartAt I3 p₀ p₀) = p₀
    exact (extChartAt I3 p₀).left_inv (mem_extChartAt_source p₀)
  have hsec' : ContMDiffAt I3 𝓘(ℝ, E3) ∞ sec ((extChartAt I3 p₀).symm q₀) := by
    simpa only [hsymm_p₀] using hsec
  have hcomp_mdiff : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (sec ∘ (extChartAt I3 p₀).symm) q₀ :=
    hsec'.comp q₀ hsymm_mdiff
  have hcomp_cdiff : ContDiffAt ℝ ∞ (sec ∘ (extChartAt I3 p₀).symm) q₀ :=
    contMDiffAt_iff_contDiffAt.mp hcomp_mdiff
  have hproj_cdiff : ContDiffAt ℝ ∞ (fun z ↦ projE3 i ((sec ∘ (extChartAt I3 p₀).symm) z)) q₀ :=
    (projE3 i).contDiff.contDiffAt.comp q₀ hcomp_cdiff
  have hloc_q : ∀ᶠ q in 𝓝 p₀, walkerTangentEquiv q (X q) = sec q := by
    filter_upwards [e.open_baseSet.mem_nhds hp₀,
      walkerTangentEquiv_trivializationAt_symm p₀] with q hq htriv
    have hclm : e.continuousLinearMapAt ℝ q (X q) = sec q := by
      simp only [e.continuousLinearMapAt_apply ℝ, e.linearMapAt_apply (X q), hq, ↓reduceIte]
      rfl
    have hsymm_eq : e.symm q (sec q) = X q := by
      rw [← hclm, ← e.symmL_apply (R := ℝ) hq]
      exact e.symmL_continuousLinearMapAt hq (X q)
    rw [← hsymm_eq, htriv]
  have htend : Tendsto (extChartAt I3 p₀).symm (𝓝 q₀) (𝓝 p₀) := by
    conv_rhs => rw [← hsymm_p₀]
    exact hsymm_mdiff.continuousAt.tendsto
  have hev : walkerFieldCoeff U X i =ᶠ[𝓝 q₀]
      fun z ↦ projE3 i ((sec ∘ (extChartAt I3 p₀).symm) z) := by
    filter_upwards [U.isOpen.mem_nhds hq₀, htarget, htend.eventually hloc_q] with z hzU hzT hq
    have hcoe : ((extChartAt I3 p₀).symm z : E3) = z := extChartAt_symm_walker p₀ hzT
    have hsub : (⟨z, hzU⟩ : U) = (extChartAt I3 p₀).symm z := Subtype.ext hcoe.symm
    have hq' : walkerTangentEquiv ⟨z, hzU⟩ (X ⟨z, hzU⟩) =
        (sec ∘ (extChartAt I3 p₀).symm) z :=
      (congrArg (fun p : U ↦ walkerTangentEquiv p (X p)) hsub).trans hq
    simp only [walkerFieldCoeff_def, hzU, ↓reduceDIte, projE3_apply, hq']
  exact (hproj_cdiff.congr_of_eventuallyEq hev).contDiffWithinAt

/-- A 3D Walker manifold `(U, walkerMetric U f hf ε hε)` is Einstein if and only if it is
Ricci-flat everywhere on `U`. -/
theorem isEinsteinMetric_walkerMetric_iff {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsEinsteinMetric (walkerMetric U f hf ε hε) ↔
      ∀ p : U, (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p = 0 :=
  (isEinsteinMetric_iff _).trans (isEinstein_const_walkerMetric_iff hf hε)

/-- On a 3D Walker manifold, the metric gradient of a smooth scalar function `h : E3 → ℝ` is
`(h_y - f h_t) ∂_t + ε h_x ∂_x + h_t ∂_y`. -/
theorem lorentzGrad_walkerMetric {U : Opens E3} {f h : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hh : ContDiffOn ℝ ∞ h (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    lorentzGrad (walkerMetric U f hf ε hε) (fun q : U ↦ h q.1) p =
      walkerCoordVec p (mkWalkerPt (partialY h p.1 - f p.1 * partialT h p.1)
        (ε * partialX h p.1) (partialT h p.1)) := by
  rw [lorentzGrad_def, eq_comm, (walkerMetric U f hf ε hε).eq_sharp_iff]
  intro w
  rw [← walkerCoordVec_walkerTangentEquiv p w, walkerMetric_walkerCoordVec hf hε]
  have hcomp_h : (fun q : U ↦ h q.1) = h ∘ Subtype.val := rfl
  have hhd : DifferentiableAt ℝ h p.1 := differentiableAt_of_contDiffOn hh p.2
  change _ = mvfderiv I3 (fun q : U ↦ h q.1) p (walkerCoordVec p (walkerTangentEquiv p w))
  rw [hcomp_h, TauCeti.mvfderiv_comp_apply_of_differentiableAt hhd
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero), mvfderiv_subtype_val_apply,
    walkerCoordVec_def, walkerTangentEquiv_symm_apply]
  let u := walkerTangentEquiv p w
  change walkerBilinCLM ε (f p.1) (mkWalkerPt _ _ _) u = fderiv ℝ h p.1 u
  rw [walkerBilinCLM_apply]
  conv_rhs => rw [eq_sum_walkerBasis u]
  simp only [map_add, map_smul, smul_eq_mul, mkWalkerPt_zero, mkWalkerPt_one, mkWalkerPt_two,
    ← partialCoord_def, ← partialT_def, ← partialX_def, ← partialY_def]
  linear_combination (u 1 * partialX h p.1) * hε

/-! ### 2. Coordinate Lie Derivative Formulas (`eq3.2`) -/

private theorem fderiv_mkWalkerPt_apply {U : Opens E3} {A B C : E3 → ℝ}
    (hA : ContDiffOn ℝ ∞ A (U : Set E3)) (hB : ContDiffOn ℝ ∞ B (U : Set E3))
    (hC : ContDiffOn ℝ ∞ C (U : Set E3)) {p : E3} (hp : p ∈ (U : Set E3)) (k : Fin 3) :
    fderiv ℝ (fun z ↦ mkWalkerPt (A z) (B z) (C z)) p (walkerBasis k) =
      mkWalkerPt (partialCoord k A p) (partialCoord k B p) (partialCoord k C p) := by
  let V : E3 → E3 := fun z ↦ mkWalkerPt (A z) (B z) (C z)
  have hAd := differentiableAt_of_contDiffOn hA hp
  have hBd := differentiableAt_of_contDiffOn hB hp
  have hCd := differentiableAt_of_contDiffOn hC hp
  have hV : DifferentiableAt ℝ V p := by
    have hsum : V = fun z ↦ (A z • walkerBasis 0 + B z • walkerBasis 1) + C z • walkerBasis 2 := by
      funext z; ext m; fin_cases m <;> simp [V, walkerBasis_zero, walkerBasis_one, walkerBasis_two]
    rw [hsum]
    exact ((hAd.smul_const _).add (hBd.smul_const _)).add (hCd.smul_const _)
  have hcomp (m : Fin 3) (φ : E3 → ℝ) (hφ : (projE3 m : E3 → ℝ) ∘ V = φ) :
      fderiv ℝ V p (walkerBasis k) m = partialCoord k φ p := by
    rw [partialCoord_def, ← hφ, ((projE3 m).hasFDerivAt.comp p hV.hasFDerivAt).fderiv]
    simp [projE3_apply]
  ext m
  fin_cases m
  · exact (hcomp 0 A (by funext z; simp [V, projE3_apply])).trans (mkWalkerPt_zero _ _ _).symm
  · exact (hcomp 1 B (by funext z; simp [V, projE3_apply])).trans (mkWalkerPt_one _ _ _).symm
  · exact (hcomp 2 C (by funext z; simp [V, projE3_apply])).trans (mkWalkerPt_two _ _ _).symm

private theorem contDiffOn_mkWalkerPt {U : Opens E3} {A B C : E3 → ℝ}
    (hA : ContDiffOn ℝ ∞ A (U : Set E3)) (hB : ContDiffOn ℝ ∞ B (U : Set E3))
    (hC : ContDiffOn ℝ ∞ C (U : Set E3)) :
    ContDiffOn ℝ ∞ (fun z ↦ mkWalkerPt (A z) (B z) (C z)) (U : Set E3) := by
  have hsum : (fun z ↦ mkWalkerPt (A z) (B z) (C z)) =
      fun z ↦ (A z • walkerBasis 0 + B z • walkerBasis 1) + C z • walkerBasis 2 := by
    funext z; ext m; fin_cases m <;> simp [walkerBasis_zero, walkerBasis_one, walkerBasis_two]
  rw [hsum]
  exact ((hA.smul contDiffOn_const).add (hB.smul contDiffOn_const)).add
    (hC.smul contDiffOn_const)

/-- Unified coordinate Lie-derivative formula `(𝓛_X g_f)(∂_i, ∂_j)` (`eq3.2`) for
`X = A ∂_t + B ∂_x + C ∂_y` on `U : Opens E3`. -/
theorem lieDerivMetric_walkerField_walkerFrameVec {U : Opens E3} {f A B C : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hA : ContDiffOn ℝ ∞ A (U : Set E3))
    (hB : ContDiffOn ℝ ∞ B (U : Set E3)) (hC : ContDiffOn ℝ ∞ C (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) (i j : Fin 3) :
    (walkerMetric U f hf ε hε).lieDerivMetric
        (walkerMetric U f hf ε hε).leviCivitaConnection
        (walkerField U (fun z ↦ mkWalkerPt (A z) (B z) (C z))) p
        (walkerFrameVec U i p) (walkerFrameVec U j p) =
      (if i = 2 ∧ j = 2 then
          A p.1 * partialT f p.1 + B p.1 * partialX f p.1 + C p.1 * partialY f p.1
        else 0) +
        walkerBilinCLM ε (f p.1)
          (mkWalkerPt (partialCoord i A p.1) (partialCoord i B p.1) (partialCoord i C p.1))
          (walkerBasis j) +
        walkerBilinCLM ε (f p.1) (walkerBasis i)
          (mkWalkerPt (partialCoord j A p.1) (partialCoord j B p.1) (partialCoord j C p.1)) := by
  let g := walkerMetric U f hf ε hε
  let cov := g.leviCivitaConnection
  let V : E3 → E3 := fun z ↦ mkWalkerPt (A z) (B z) (C z)
  have hV : ContDiffOn ℝ ∞ V (U : Set E3) := contDiffOn_mkWalkerPt hA hB hC
  have hX_md : MDifferentiableAt I3 I3.tangent (T% (walkerField U V)) p :=
    (contMDiff_walkerField hV).contMDiffAt.mdifferentiableAt (by simp)
  have hXi_md : MDifferentiableAt I3 I3.tangent (T% (walkerFrameVec U i)) p :=
    (contMDiff_walkerFrameVec U i).contMDiffAt.mdifferentiableAt (by simp)
  have hXj_md : MDifferentiableAt I3 I3.tangent (T% (walkerFrameVec U j)) p :=
    (contMDiff_walkerFrameVec U j).contMDiffAt.mdifferentiableAt (by simp)
  rw [g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
    hX_md hXi_md hXj_md]
  have hbr (k : Fin 3) : mlieBracket I3 (walkerField U V) (walkerFrameVec U k) p =
      -walkerCoordVec p
        (mkWalkerPt (partialCoord k A p.1) (partialCoord k B p.1) (partialCoord k C p.1)) := by
    have hfr : walkerFrameVec U k = walkerField U (fun _ ↦ walkerBasis k) := by
      funext q
      rw [walkerFrameVec_def, walkerField_def]
    rw [hfr, mlieBracket_walkerField hV (contDiffOn_const (c := walkerBasis k)) p,
      fderiv_const_apply, zero_apply, zero_sub, walkerCoordVec_neg,
      fderiv_mkWalkerPt_apply hA hB hC p.2 k]
  have hderiv :
      mvfderiv I3 (fun y ↦ g y (walkerFrameVec U i y) (walkerFrameVec U j y)) p
          (walkerField U V p) =
        if i = 2 ∧ j = 2 then
          A p.1 * partialT f p.1 + B p.1 * partialX f p.1 + C p.1 * partialY f p.1
        else 0 := by
    have hfun : (fun y : U ↦ g y (walkerFrameVec U i y) (walkerFrameVec U j y)) =
        fun y ↦ walkerMatrix ε (f y.1) i j := by
      funext y
      exact walkerMetric_walkerFrameVec hf hε y i j
    rw [hfun]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.reduceFinMk, walkerMatrix_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.reduceEq, and_false, false_and,
        and_self, ↓reduceIte, mvfderiv_const, zero_apply]
    change mvfderiv I3 (fun y : U ↦ f y.1) p (walkerField U V p) =
      A p.1 * partialT f p.1 + B p.1 * partialX f p.1 + C p.1 * partialY f p.1
    have hcomp_f : (fun y : U ↦ f y.1) = f ∘ Subtype.val := rfl
    have hfd : DifferentiableAt ℝ f p.1 := differentiableAt_of_contDiffOn hf p.2
    rw [hcomp_f, TauCeti.mvfderiv_comp_apply_of_differentiableAt hfd
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      mvfderiv_subtype_val_apply, walkerField_def, walkerCoordVec_def,
      walkerTangentEquiv_symm_apply]
    change fderiv ℝ f p.1 (V p.1) = _
    conv_lhs => rw [eq_sum_walkerBasis (V p.1)]
    simp only [V, map_add, map_smul, smul_eq_mul, mkWalkerPt_zero, mkWalkerPt_one, mkWalkerPt_two,
      ← partialCoord_def, ← partialT_def, ← partialX_def, ← partialY_def]
  rw [hbr i, hbr j, hderiv]
  dsimp only [g]
  simp only [map_neg, neg_apply, walkerFrameVec_def, walkerField_def,
    walkerMetric_walkerCoordVec hf hε]
  ring

/-- Component `(𝓛_X g_f)(∂_t, ∂_t) = 2 C_t` (`eq3.2`). -/
theorem lieDerivMetric_walkerField_dt_dt {U : Opens E3} {f A B C : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hA : ContDiffOn ℝ ∞ A (U : Set E3))
    (hB : ContDiffOn ℝ ∞ B (U : Set E3)) (hC : ContDiffOn ℝ ∞ C (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).lieDerivMetric
        (walkerMetric U f hf ε hε).leviCivitaConnection
        (walkerField U (fun z ↦ mkWalkerPt (A z) (B z) (C z))) p
        (walkerFrameVec U 0 p) (walkerFrameVec U 0 p) =
      2 * partialT C p.1 := by
  rw [lieDerivMetric_walkerField_walkerFrameVec hf hA hB hC hε p 0 0]
  simp [partialT_def]
  ring

/-- Component `(𝓛_X g_f)(∂_t, ∂_x) = ε B_t + C_x` (`eq3.2`). -/
theorem lieDerivMetric_walkerField_dt_dx {U : Opens E3} {f A B C : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hA : ContDiffOn ℝ ∞ A (U : Set E3))
    (hB : ContDiffOn ℝ ∞ B (U : Set E3)) (hC : ContDiffOn ℝ ∞ C (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).lieDerivMetric
        (walkerMetric U f hf ε hε).leviCivitaConnection
        (walkerField U (fun z ↦ mkWalkerPt (A z) (B z) (C z))) p
        (walkerFrameVec U 0 p) (walkerFrameVec U 1 p) =
      ε * partialT B p.1 + partialX C p.1 := by
  rw [lieDerivMetric_walkerField_walkerFrameVec hf hA hB hC hε p 0 1]
  simp [partialT_def, partialX_def]

/-- Component `(𝓛_X g_f)(∂_t, ∂_y) = A_t + C_y + f C_t` (`eq3.2`). -/
theorem lieDerivMetric_walkerField_dt_dy {U : Opens E3} {f A B C : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hA : ContDiffOn ℝ ∞ A (U : Set E3))
    (hB : ContDiffOn ℝ ∞ B (U : Set E3)) (hC : ContDiffOn ℝ ∞ C (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).lieDerivMetric
        (walkerMetric U f hf ε hε).leviCivitaConnection
        (walkerField U (fun z ↦ mkWalkerPt (A z) (B z) (C z))) p
        (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) =
      partialT A p.1 + partialY C p.1 + f p.1 * partialT C p.1 := by
  rw [lieDerivMetric_walkerField_walkerFrameVec hf hA hB hC hε p 0 2]
  simp [partialT_def, partialY_def]
  ring

/-- Component `(𝓛_X g_f)(∂_x, ∂_x) = 2 ε B_x` (`eq3.2`). -/
theorem lieDerivMetric_walkerField_dx_dx {U : Opens E3} {f A B C : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hA : ContDiffOn ℝ ∞ A (U : Set E3))
    (hB : ContDiffOn ℝ ∞ B (U : Set E3)) (hC : ContDiffOn ℝ ∞ C (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).lieDerivMetric
        (walkerMetric U f hf ε hε).leviCivitaConnection
        (walkerField U (fun z ↦ mkWalkerPt (A z) (B z) (C z))) p
        (walkerFrameVec U 1 p) (walkerFrameVec U 1 p) =
      2 * ε * partialX B p.1 := by
  rw [lieDerivMetric_walkerField_walkerFrameVec hf hA hB hC hε p 1 1]
  simp [partialX_def]
  ring

/-- Component `(𝓛_X g_f)(∂_x, ∂_y) = ε B_y + f C_x + A_x` (`eq3.2`). -/
theorem lieDerivMetric_walkerField_dx_dy {U : Opens E3} {f A B C : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hA : ContDiffOn ℝ ∞ A (U : Set E3))
    (hB : ContDiffOn ℝ ∞ B (U : Set E3)) (hC : ContDiffOn ℝ ∞ C (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).lieDerivMetric
        (walkerMetric U f hf ε hε).leviCivitaConnection
        (walkerField U (fun z ↦ mkWalkerPt (A z) (B z) (C z))) p
        (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) =
      ε * partialY B p.1 + f p.1 * partialX C p.1 + partialX A p.1 := by
  rw [lieDerivMetric_walkerField_walkerFrameVec hf hA hB hC hε p 1 2]
  simp [partialX_def, partialY_def]
  ring

/-- Component `(𝓛_X g_f)(∂_y, ∂_y) = X(f) + 2 f C_y + 2 A_y` (`eq3.2`). -/
theorem lieDerivMetric_walkerField_dy_dy {U : Opens E3} {f A B C : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hA : ContDiffOn ℝ ∞ A (U : Set E3))
    (hB : ContDiffOn ℝ ∞ B (U : Set E3)) (hC : ContDiffOn ℝ ∞ C (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).lieDerivMetric
        (walkerMetric U f hf ε hε).leviCivitaConnection
        (walkerField U (fun z ↦ mkWalkerPt (A z) (B z) (C z))) p
        (walkerFrameVec U 2 p) (walkerFrameVec U 2 p) =
      (A p.1 * partialT f p.1 + B p.1 * partialX f p.1 + C p.1 * partialY f p.1) +
        2 * f p.1 * partialY C p.1 + 2 * partialY A p.1 := by
  rw [lieDerivMetric_walkerField_walkerFrameVec hf hA hB hC hε p 2 2]
  simp [partialY_def]
  ring

/-! ### 3. The Ricci Soliton PDE System `(C1)`–`(C6)` -/

/-- The coordinate PDE system `(C1)`–`(C6)` characterizing `𝓛_X g_f + ρ = λ g_f` on
`U : Opens E3`, with `(C6)` repaired to use `2(f C_y + A_y)` instead of `2(f C_y + 2 A_y)`. -/
def IsWalkerSolitonPDE (U : Opens E3) (f A B C : E3 → ℝ) (ε lam : ℝ) : Prop :=
  ∀ p ∈ (U : Set E3),
    partialT C p = 0 ∧
    ε * partialT B p + partialX C p = 0 ∧
    partialT A p + partialY C p + f p * partialT C p +
      (1 / 2 : ℝ) * partialT (partialT f) p = lam ∧
    2 * ε * partialX B p = ε * lam ∧
    ε * partialY B p + f p * partialX C p + partialX A p +
      (1 / 2 : ℝ) * partialT (partialX f) p = 0 ∧
    (A p * partialT f p + B p * partialX f p + C p * partialY f p) +
      2 * (f p * partialY C p + partialY A p) +
      (1 / (2 * ε)) * (ε * f p * partialT (partialT f) p - partialX (partialX f) p) =
      lam * f p

theorem isWalkerSolitonPDE_def (U : Opens E3) (f A B C : E3 → ℝ) (ε lam : ℝ) :
    IsWalkerSolitonPDE U f A B C ε lam ↔
      ∀ p ∈ (U : Set E3),
        partialT C p = 0 ∧
        ε * partialT B p + partialX C p = 0 ∧
        partialT A p + partialY C p + f p * partialT C p +
          (1 / 2 : ℝ) * partialT (partialT f) p = lam ∧
        2 * ε * partialX B p = ε * lam ∧
        ε * partialY B p + f p * partialX C p + partialX A p +
          (1 / 2 : ℝ) * partialT (partialX f) p = 0 ∧
        (A p * partialT f p + B p * partialX f p + C p * partialY f p) +
          2 * (f p * partialY C p + partialY A p) +
          (1 / (2 * ε)) * (ε * f p * partialT (partialT f) p - partialX (partialX f) p) =
          lam * f p :=
  Iff.rfl

private theorem frame_sum_walkerSpace {U : Opens E3} (p : U) (u : TangentSpace I3 p) :
    u = (walkerTangentEquiv p u 0) • walkerFrameVec U 0 p +
      (walkerTangentEquiv p u 1) • walkerFrameVec U 1 p +
      (walkerTangentEquiv p u 2) • walkerFrameVec U 2 p := by
  rw [← walkerCoordVec_walkerTangentEquiv p u]
  conv_lhs => rw [eq_sum_walkerBasis (walkerTangentEquiv p u)]
  simp [walkerFrameVec_def, walkerField_def]

/-- For smooth coordinate components `A, B, C` on `U`, `X = A ∂_t + B ∂_x + C ∂_y` is a Ricci
soliton `(U, g_f, X, λ)` if and only if `(C1)`–`(C6)` (`IsWalkerSolitonPDE`) hold on `U`. -/
theorem isPseudoRicciSoliton_walkerField_iff {U : Opens E3} {f A B C : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hA : ContDiffOn ℝ ∞ A (U : Set E3))
    (hB : ContDiffOn ℝ ∞ B (U : Set E3)) (hC : ContDiffOn ℝ ∞ C (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε)
        (walkerField U (fun z ↦ mkWalkerPt (A z) (B z) (C z))) lam ↔
      IsWalkerSolitonPDE U f A B C ε lam := by
  let g := walkerMetric U f hf ε hε
  let cov := g.leviCivitaConnection
  let X := walkerField U (fun z ↦ mkWalkerPt (A z) (B z) (C z))
  have hX : ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (X p)) :=
    contMDiff_walkerField (contDiffOn_mkWalkerPt hA hB hC)
  have hcomp_comm (p : U) (i j : Fin 3) :
      g.lieDerivMetric cov X p (walkerFrameVec U i p) (walkerFrameVec U j p) +
          cov.ricciTensor p (walkerFrameVec U i p) (walkerFrameVec U j p) =
        lam * g p (walkerFrameVec U i p) (walkerFrameVec U j p) ↔
      g.lieDerivMetric cov X p (walkerFrameVec U j p) (walkerFrameVec U i p) +
          cov.ricciTensor p (walkerFrameVec U j p) (walkerFrameVec U i p) =
        lam * g p (walkerFrameVec U j p) (walkerFrameVec U i p) := by
    rw [g.lieDerivMetric_comm cov X p,
      g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm p, g.apply_comm p]
  constructor
  · intro hsol p hp
    let q : U := ⟨p, hp⟩
    have hq (i j : Fin 3) :
        g.lieDerivMetric cov X q (walkerFrameVec U i q) (walkerFrameVec U j q) +
            cov.ricciTensor q (walkerFrameVec U i q) (walkerFrameVec U j q) =
          lam * g q (walkerFrameVec U i q) (walkerFrameVec U j q) := by
      have he := congrArg (fun S : LinearMap.BilinForm ℝ (TangentSpace I3 q) ↦
        S (walkerFrameVec U i q) (walkerFrameVec U j q)) (hsol.soliton_eq q)
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.toBilinForm_apply] using he
    have h00 := hq 0 0
    have h01 := hq 0 1
    have h02 := hq 0 2
    have h11 := hq 1 1
    have h12 := hq 1 2
    have h22 := hq 2 2
    rw [lieDerivMetric_walkerField_dt_dt hf hA hB hC hε q, ricciTensor_dt_dt hf hε q,
      walkerMetric_walkerFrameVec hf hε q 0 0] at h00
    rw [lieDerivMetric_walkerField_dt_dx hf hA hB hC hε q, ricciTensor_dt_dx hf hε q,
      walkerMetric_walkerFrameVec hf hε q 0 1] at h01
    rw [lieDerivMetric_walkerField_dt_dy hf hA hB hC hε q, ricciTensor_dt_dy hf hε q,
      walkerMetric_walkerFrameVec hf hε q 0 2] at h02
    rw [lieDerivMetric_walkerField_dx_dx hf hA hB hC hε q, ricciTensor_dx_dx hf hε q,
      walkerMetric_walkerFrameVec hf hε q 1 1] at h11
    rw [lieDerivMetric_walkerField_dx_dy hf hA hB hC hε q, ricciTensor_dx_dy hf hε q,
      walkerMetric_walkerFrameVec hf hε q 1 2] at h12
    rw [lieDerivMetric_walkerField_dy_dy hf hA hB hC hε q, ricciTensor_dy_dy hf hε q,
      walkerMetric_walkerFrameVec hf hε q 2 2] at h22
    simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h00 h01 h02 h11 h12 h22
    have htx : partialX (partialT f) p = partialT (partialX f) p := by
      simp only [partialT_eq, partialX_eq]
      exact partialCoord_comm hf hp 1 0
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro hPDE
    refine ⟨hX, fun p ↦ ?_⟩
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hPDE p.1 p.2
    have htx : partialX (partialT f) p.1 = partialT (partialX f) p.1 := by
      simp only [partialT_eq, partialX_eq]
      exact partialCoord_comm hf p.2 1 0
    have hbasis (i j : Fin 3) :
        g.lieDerivMetric cov X p (walkerFrameVec U i p) (walkerFrameVec U j p) +
            cov.ricciTensor p (walkerFrameVec U i p) (walkerFrameVec U j p) =
          lam * g p (walkerFrameVec U i p) (walkerFrameVec U j p) := by
      fin_cases i <;> fin_cases j <;> dsimp
      · rw [lieDerivMetric_walkerField_dt_dt hf hA hB hC hε p, ricciTensor_dt_dt hf hε p,
          walkerMetric_walkerFrameVec hf hε p 0 0]
        simp [walkerMatrix_def, hc1]
      · rw [lieDerivMetric_walkerField_dt_dx hf hA hB hC hε p, ricciTensor_dt_dx hf hε p,
          walkerMetric_walkerFrameVec hf hε p 0 1]
        simp [walkerMatrix_def, hc2]
      · rw [lieDerivMetric_walkerField_dt_dy hf hA hB hC hε p, ricciTensor_dt_dy hf hε p,
          walkerMetric_walkerFrameVec hf hε p 0 2]
        simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val, mul_one]
        linarith
      · rw [← hcomp_comm p 0 1, lieDerivMetric_walkerField_dt_dx hf hA hB hC hε p,
          ricciTensor_dt_dx hf hε p, walkerMetric_walkerFrameVec hf hε p 0 1]
        simp [walkerMatrix_def, hc2]
      · rw [lieDerivMetric_walkerField_dx_dx hf hA hB hC hε p, ricciTensor_dx_dx hf hε p,
          walkerMetric_walkerFrameVec hf hε p 1 1]
        simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      · rw [lieDerivMetric_walkerField_dx_dy hf hA hB hC hε p, ricciTensor_dx_dy hf hε p,
          walkerMetric_walkerFrameVec hf hε p 1 2]
        simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero]
        linarith
      · rw [← hcomp_comm p 0 2, lieDerivMetric_walkerField_dt_dy hf hA hB hC hε p,
          ricciTensor_dt_dy hf hε p, walkerMetric_walkerFrameVec hf hε p 0 2]
        simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val, mul_one]
        linarith
      · rw [← hcomp_comm p 1 2, lieDerivMetric_walkerField_dx_dy hf hA hB hC hε p,
          ricciTensor_dx_dy hf hε p, walkerMetric_walkerFrameVec hf hε p 1 2]
        simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero]
        linarith
      · rw [lieDerivMetric_walkerField_dy_dy hf hA hB hC hε p, ricciTensor_dy_dy hf hε p,
          walkerMetric_walkerFrameVec hf hε p 2 2]
        simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val]
        linarith
    ext u v
    change g.lieDerivMetric cov X p u v + cov.ricciTensor p u v = lam * g p u v
    conv_lhs => rw [frame_sum_walkerSpace p u, frame_sum_walkerSpace p v]
    conv_rhs => rw [frame_sum_walkerSpace p u, frame_sum_walkerSpace p v]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, add_apply, smul_apply,
      map_add, map_smul, smul_eq_mul]
    have h00 := hbasis 0 0
    have h01 := hbasis 0 1
    have h02 := hbasis 0 2
    have h10 := hbasis 1 0
    have h11 := hbasis 1 1
    have h12 := hbasis 1 2
    have h20 := hbasis 2 0
    have h21 := hbasis 2 1
    have h22 := hbasis 2 2
    linear_combination
      (walkerTangentEquiv p u 0 * walkerTangentEquiv p v 0) * h00 +
      (walkerTangentEquiv p u 0 * walkerTangentEquiv p v 1) * h01 +
      (walkerTangentEquiv p u 0 * walkerTangentEquiv p v 2) * h02 +
      (walkerTangentEquiv p u 1 * walkerTangentEquiv p v 0) * h10 +
      (walkerTangentEquiv p u 1 * walkerTangentEquiv p v 1) * h11 +
      (walkerTangentEquiv p u 1 * walkerTangentEquiv p v 2) * h12 +
      (walkerTangentEquiv p u 2 * walkerTangentEquiv p v 0) * h20 +
      (walkerTangentEquiv p u 2 * walkerTangentEquiv p v 1) * h21 +
      (walkerTangentEquiv p u 2 * walkerTangentEquiv p v 2) * h22

/-- Coordinate PDE characterization for an arbitrary vector field `X` on `U : Opens E3`. -/
theorem isPseudoRicciSoliton_walkerMetric_iff {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1)
    (X : Π p : U, TangentSpace I3 p) (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (X p)) ∧
        IsWalkerSolitonPDE U f
          (walkerFieldCoeff U X 0) (walkerFieldCoeff U X 1) (walkerFieldCoeff U X 2) ε lam := by
  constructor
  · intro hsol
    have hA := contDiffOn_walkerFieldCoeff hsol.contMDiff 0
    have hB := contDiffOn_walkerFieldCoeff hsol.contMDiff 1
    have hC := contDiffOn_walkerFieldCoeff hsol.contMDiff 2
    have hsol' : IsPseudoRicciSoliton (walkerMetric U f hf ε hε)
        (walkerField U (fun q ↦ mkWalkerPt
          (walkerFieldCoeff U X 0 q) (walkerFieldCoeff U X 1 q) (walkerFieldCoeff U X 2 q)))
        lam :=
      IsPseudoRicciSoliton.congr_field hsol (walkerField_walkerFieldCoeff U X)
    exact ⟨hsol.contMDiff,
      (isPseudoRicciSoliton_walkerField_iff hf hA hB hC hε lam).1 hsol'⟩
  · rintro ⟨hX, hPDE⟩
    have hA := contDiffOn_walkerFieldCoeff hX 0
    have hB := contDiffOn_walkerFieldCoeff hX 1
    have hC := contDiffOn_walkerFieldCoeff hX 2
    have hsol' := (isPseudoRicciSoliton_walkerField_iff hf hA hB hC hε lam).2 hPDE
    exact IsPseudoRicciSoliton.congr_field hsol' (walkerField_walkerFieldCoeff U X).symm

end Papers.arxiv_2508_10217

end
