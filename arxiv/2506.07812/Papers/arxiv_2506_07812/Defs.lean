module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Dong-ha Kim, Dowan Koo,
   Eitan Tadmor, "Large-time behavior of pressureless Euler--Poisson equations with background
   states", arXiv:2506.07812, https://arxiv.org/abs/2506.07812, DOI:
   https://doi.org/10.1016/j.physd.2025.134979. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.MaxwellBoltzmannPotential
public import PaperLib.Analysis.Sobolev.TorusSpacetimeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Shared Definitions for `arXiv:2506.07812v1`

Defines global classical solutions on `[0, ∞) × UnitAddCircle` to the damped pressureless
Euler--Poisson system and cold-ion system, uniform bounds, product `L^∞(𝕋)` norms, phase-plane ODE
systems, and Lyapunov functionals.
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace Papers.arxiv_2506_07812

/-- Global classical solution on `[0, ∞) × UnitAddCircle` to the damped pressureless
Euler--Poisson system `\label{main_sys}` with damping `ν > 0`, forcing `k`, and background `c`. -/
def IsClassicalEulerPoisson (ν k : ℝ) (ρ u φ c : ℝ → UnitAddCircle → ℝ) : Prop :=
  0 < ν ∧
    ContinuousOn (UnitAddCircle.spaceTimeLift ρ) (Ici 0 ×ˢ univ) ∧
    ContinuousOn (UnitAddCircle.spaceTimeLift u) (Ici 0 ×ˢ univ) ∧
    ContinuousOn (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv u)) (Ici 0 ×ˢ univ) ∧
    ContinuousOn (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv φ)) (Ici 0 ×ˢ univ) ∧
    ContinuousOn
      (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv (UnitAddCircle.spaceDeriv φ)))
      (Ici 0 ×ˢ univ) ∧
    ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift ρ) (Ioi 0 ×ˢ univ) ∧
    ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift u) (Ioi 0 ×ˢ univ) ∧
    ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv u)) (Ioi 0 ×ˢ univ) ∧
    (∀ t, 0 ≤ t → ContDiff ℝ 2 fun x : ℝ ↦ φ t (x : UnitAddCircle)) ∧
    (∀ t, 0 < t → ∀ x : UnitAddCircle,
      UnitAddCircle.timeDeriv ρ t x +
        UnitAddCircle.spaceDeriv (fun τ y ↦ ρ τ y * u τ y) t x = 0) ∧
    (∀ t, 0 < t → ∀ x : UnitAddCircle,
      UnitAddCircle.timeDeriv u t x + u t x * UnitAddCircle.spaceDeriv u t x =
        -ν * u t x - k * UnitAddCircle.spaceDeriv φ t x) ∧
    (∀ t, 0 ≤ t → ∀ x : UnitAddCircle,
      -(UnitAddCircle.spaceDeriv (UnitAddCircle.spaceDeriv φ) t x) = ρ t x - c t x)

@[simp]
theorem isClassicalEulerPoisson_iff {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ} :
    IsClassicalEulerPoisson ν k ρ u φ c ↔
      0 < ν ∧
        ContinuousOn (UnitAddCircle.spaceTimeLift ρ) (Ici 0 ×ˢ univ) ∧
        ContinuousOn (UnitAddCircle.spaceTimeLift u) (Ici 0 ×ˢ univ) ∧
        ContinuousOn (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv u)) (Ici 0 ×ˢ univ) ∧
        ContinuousOn (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv φ)) (Ici 0 ×ˢ univ) ∧
        ContinuousOn
          (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv (UnitAddCircle.spaceDeriv φ)))
          (Ici 0 ×ˢ univ) ∧
        ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift ρ) (Ioi 0 ×ˢ univ) ∧
        ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift u) (Ioi 0 ×ˢ univ) ∧
        ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv u))
          (Ioi 0 ×ˢ univ) ∧
        (∀ t, 0 ≤ t → ContDiff ℝ 2 fun x : ℝ ↦ φ t (x : UnitAddCircle)) ∧
        (∀ t, 0 < t → ∀ x : UnitAddCircle,
          UnitAddCircle.timeDeriv ρ t x +
            UnitAddCircle.spaceDeriv (fun τ y ↦ ρ τ y * u τ y) t x = 0) ∧
        (∀ t, 0 < t → ∀ x : UnitAddCircle,
          UnitAddCircle.timeDeriv u t x + u t x * UnitAddCircle.spaceDeriv u t x =
            -ν * u t x - k * UnitAddCircle.spaceDeriv φ t x) ∧
        (∀ t, 0 ≤ t → ∀ x : UnitAddCircle,
          -(UnitAddCircle.spaceDeriv (UnitAddCircle.spaceDeriv φ) t x) = ρ t x - c t x) :=
  Iff.rfl

/-- Global classical solution to the cold-ion Maxwell--Boltzmann Euler--Poisson system
`\label{eq:ion}` (`k = 1`, `c = exp φ`, unit initial total mass). -/
def IsClassicalColdIonEulerPoisson (ν : ℝ) (ρ u φ : ℝ → UnitAddCircle → ℝ) : Prop :=
  IsClassicalEulerPoisson ν 1 ρ u φ (fun t x ↦ Real.exp (φ t x)) ∧
    ContinuousOn (UnitAddCircle.spaceTimeLift φ) (Ici 0 ×ˢ univ) ∧
    ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift φ) (Ioi 0 ×ˢ univ) ∧
    ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv φ)) (Ioi 0 ×ˢ univ) ∧
    ContDiffOn ℝ 1
      (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv (UnitAddCircle.spaceDeriv φ)))
      (Ioi 0 ×ˢ univ) ∧
    (∀ t, 0 < t → ContDiff ℝ 2 fun x : ℝ ↦ UnitAddCircle.timeDeriv φ t (x : UnitAddCircle)) ∧
    ∫ x : UnitAddCircle, ρ 0 x = 1

@[simp]
theorem isClassicalColdIonEulerPoisson_iff {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ} :
    IsClassicalColdIonEulerPoisson ν ρ u φ ↔
      IsClassicalEulerPoisson ν 1 ρ u φ (fun t x ↦ Real.exp (φ t x)) ∧
        ContinuousOn (UnitAddCircle.spaceTimeLift φ) (Ici 0 ×ˢ univ) ∧
        ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift φ) (Ioi 0 ×ˢ univ) ∧
        ContDiffOn ℝ 1 (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv φ))
          (Ioi 0 ×ˢ univ) ∧
        ContDiffOn ℝ 1
          (UnitAddCircle.spaceTimeLift (UnitAddCircle.spaceDeriv (UnitAddCircle.spaceDeriv φ)))
          (Ioi 0 ×ˢ univ) ∧
        (∀ t, 0 < t → ContDiff ℝ 2 fun x : ℝ ↦ UnitAddCircle.timeDeriv φ t (x : UnitAddCircle)) ∧
        ∫ x : UnitAddCircle, ρ 0 x = 1 :=
  Iff.rfl

/-- Uniform positive density bounds and `L^∞` velocity-gradient bound `\label{eq:asm}`. -/
def HasDensityVelBounds (ρ u : ℝ → UnitAddCircle → ℝ) (ρMin ρMax M : ℝ) : Prop :=
  0 < ρMin ∧ ρMin ≤ ρMax ∧ 0 < M ∧
    (∀ t, 0 ≤ t → ∀ x : UnitAddCircle, ρMin ≤ ρ t x ∧ ρ t x ≤ ρMax) ∧
    (∀ t, 0 ≤ t → ∀ x : UnitAddCircle, |UnitAddCircle.spaceDeriv u t x| ≤ M)

@[simp]
theorem hasDensityVelBounds_iff {ρ u : ℝ → UnitAddCircle → ℝ} {ρMin ρMax M : ℝ} :
    HasDensityVelBounds ρ u ρMin ρMax M ↔
      0 < ρMin ∧ ρMin ≤ ρMax ∧ 0 < M ∧
        (∀ t, 0 ≤ t → ∀ x : UnitAddCircle, ρMin ≤ ρ t x ∧ ρ t x ≤ ρMax) ∧
        (∀ t, 0 ≤ t → ∀ x : UnitAddCircle, |UnitAddCircle.spaceDeriv u t x| ≤ M) :=
  Iff.rfl

/-- Uniform positive background bounds `cMin ≤ c(t, x) ≤ cMax` `\label{eq:cbd}`. -/
def HasBackgroundBounds (c : ℝ → UnitAddCircle → ℝ) (cMin cMax : ℝ) : Prop :=
  0 < cMin ∧ cMin ≤ cMax ∧ ∀ t, 0 ≤ t → ∀ x : UnitAddCircle, cMin ≤ c t x ∧ c t x ≤ cMax

@[simp]
theorem hasBackgroundBounds_iff {c : ℝ → UnitAddCircle → ℝ} {cMin cMax : ℝ} :
    HasBackgroundBounds c cMin cMax ↔
      0 < cMin ∧ cMin ≤ cMax ∧ ∀ t, 0 ≤ t → ∀ x : UnitAddCircle, cMin ≤ c t x ∧ c t x ≤ cMax :=
  Iff.rfl

/-- Product `L^∞(𝕋)` norm of a 5-tuple of fields on `UnitAddCircle`. -/
def generalQuantNorm5 (f₁ f₂ f₃ f₄ f₅ : UnitAddCircle → ℝ) : ℝ :=
  max (UnitAddCircle.torusLInfNorm f₁) (max (UnitAddCircle.torusLInfNorm f₂)
    (max (UnitAddCircle.torusLInfNorm f₃)
      (max (UnitAddCircle.torusLInfNorm f₄) (UnitAddCircle.torusLInfNorm f₅))))

theorem generalQuantNorm5_def (f₁ f₂ f₃ f₄ f₅ : UnitAddCircle → ℝ) :
    generalQuantNorm5 f₁ f₂ f₃ f₄ f₅ =
      max (UnitAddCircle.torusLInfNorm f₁) (max (UnitAddCircle.torusLInfNorm f₂)
        (max (UnitAddCircle.torusLInfNorm f₃)
          (max (UnitAddCircle.torusLInfNorm f₄) (UnitAddCircle.torusLInfNorm f₅)))) := by
  unfold generalQuantNorm5; rfl

/-- Product `L^∞(𝕋)` norm of a 6-tuple of fields on `UnitAddCircle`. -/
def coldIonQuantNorm6 (f₁ f₂ f₃ f₄ f₅ f₆ : UnitAddCircle → ℝ) : ℝ :=
  max (UnitAddCircle.torusLInfNorm f₁) (generalQuantNorm5 f₂ f₃ f₄ f₅ f₆)

theorem coldIonQuantNorm6_def (f₁ f₂ f₃ f₄ f₅ f₆ : UnitAddCircle → ℝ) :
    coldIonQuantNorm6 f₁ f₂ f₃ f₄ f₅ f₆ =
      max (UnitAddCircle.torusLInfNorm f₁) (generalQuantNorm5 f₂ f₃ f₄ f₅ f₆) := by
  unfold coldIonQuantNorm6; rfl

/-- Global classical solution to the Lagrangian phase-plane ODE system `\label{eq:1sys}`. -/
def IsPhasePlaneSol (ν : ℝ) (w s c : ℝ → ℝ) : Prop :=
  ContinuousOn w (Ici 0) ∧ ContinuousOn s (Ici 0) ∧
    ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (-ν * w t + 1 - c t * s t) t ∧ HasDerivAt s (w t) t

@[simp]
theorem isPhasePlaneSol_iff {ν : ℝ} {w s c : ℝ → ℝ} :
    IsPhasePlaneSol ν w s c ↔
      ContinuousOn w (Ici 0) ∧ ContinuousOn s (Ici 0) ∧
        ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (-ν * w t + 1 - c t * s t) t ∧ HasDerivAt s (w t) t :=
  Iff.rfl

/-- Quadratic phase-plane energy `(cBar / 2) * (s - 1 / cBar)^2 + (1 / 2) * w^2`. -/
def phaseEnergy (cBar s w : ℝ) : ℝ := (cBar / 2) * (s - 1 / cBar) ^ 2 + (1 / 2) * w ^ 2

theorem phaseEnergy_def (cBar s w : ℝ) :
    phaseEnergy cBar s w = (cBar / 2) * (s - 1 / cBar) ^ 2 + (1 / 2) * w ^ 2 := by
  unfold phaseEnergy; rfl

/-- Hypocoercive phase-plane cross term `(s - 1 / cBar) * w`. -/
def phaseCross (cBar s w : ℝ) : ℝ := (s - 1 / cBar) * w

theorem phaseCross_def (cBar s w : ℝ) : phaseCross cBar s w = (s - 1 / cBar) * w := by
  unfold phaseCross; rfl

/-- Hypocoercivity coupling `min (ν / (ν^2 / (2 cBar) + 3 / 2)) (√cBar / 2)`. -/
def phaseLambda (ν cBar : ℝ) : ℝ :=
  min (ν / (ν ^ 2 / (2 * cBar) + 3 / 2)) (Real.sqrt cBar / 2)

theorem phaseLambda_def (ν cBar : ℝ) :
    phaseLambda ν cBar = min (ν / (ν ^ 2 / (2 * cBar) + 3 / 2)) (Real.sqrt cBar / 2) := by
  unfold phaseLambda; rfl

/-- Combined phase-plane Lyapunov functional `phaseEnergy + phaseLambda * phaseCross`. -/
def phaseLyapunov (ν cBar s w : ℝ) : ℝ :=
  phaseEnergy cBar s w + phaseLambda ν cBar * phaseCross cBar s w

theorem phaseLyapunov_def (ν cBar s w : ℝ) :
    phaseLyapunov ν cBar s w =
      phaseEnergy cBar s w + phaseLambda ν cBar * phaseCross cBar s w := by
  unfold phaseLyapunov; rfl

/-- Cold-ion Maxwell--Boltzmann free energy `ℰ(t) = ∫ (1/2 ρ u² + 1/2 (∂_x φ)² + U(φ)) dx`. -/
def coldIonFreeEnergy (ρ u φ : ℝ → UnitAddCircle → ℝ) (t : ℝ) : ℝ :=
  ∫ x : UnitAddCircle, (1 / 2 : ℝ) * ρ t x * u t x ^ 2 +
    (1 / 2 : ℝ) * UnitAddCircle.spaceDeriv φ t x ^ 2 + TauCeti.PDE.maxwellBoltzmannU (φ t x)

theorem coldIonFreeEnergy_def (ρ u φ : ℝ → UnitAddCircle → ℝ) (t : ℝ) :
    coldIonFreeEnergy ρ u φ t = ∫ x : UnitAddCircle, (1 / 2 : ℝ) * ρ t x * u t x ^ 2 +
      (1 / 2 : ℝ) * UnitAddCircle.spaceDeriv φ t x ^ 2 +
      TauCeti.PDE.maxwellBoltzmannU (φ t x) := by
  unfold coldIonFreeEnergy; rfl

/-- Cold-ion crossing functional `𝒞(t) = ∫ u(t, x) ∂_x φ(t, x) dx`. -/
def coldIonCross (u φ : ℝ → UnitAddCircle → ℝ) (t : ℝ) : ℝ :=
  ∫ x : UnitAddCircle, u t x * UnitAddCircle.spaceDeriv φ t x

theorem coldIonCross_def (u φ : ℝ → UnitAddCircle → ℝ) (t : ℝ) :
    coldIonCross u φ t = ∫ x : UnitAddCircle, u t x * UnitAddCircle.spaceDeriv φ t x := by
  unfold coldIonCross; rfl

end Papers.arxiv_2506_07812
