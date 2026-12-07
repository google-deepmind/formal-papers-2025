module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ShallowWater
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the Shallow-Water Dam-Break Problem with a Bed Jump

Core mathematical definitions and API lemmas for Dalal Daw, Marko Nedeljkov, and Sanja Ružičić,
*Maximal dissipation and shallow water flow -- the dam-break problem* (`arXiv:2502.08329`), built on
the canonical one-dimensional Saint-Venant primitive/conservative state carriers (`Fin 2 → ℝ`) and
wave primitives from `PaperLib.Analysis.PDE.ShallowWater`.

## Main declarations

* Step bathymetry & shadow-wave profiles: `bedStep`, `bedSlopeReg`, `shadowWaveCone`.
* Energy, flux & jump admissibility: `swEnergy`, `swEnergyFlux`, `IsStationaryShadowWaveRH`,
  `IsJumpEntropyAdmissible`, `shadowWaveChi`, `shadowWaveChiMax`, `optimalRightDepth`,
  `jumpRightVelocity`, `optimalRightState`, `intervalTotalEnergy`, `shockEnergyProduction`,
  `IsEnergyAdmissibleOn`.
* Elementary waves & left/right wave patterns: `oneShockVelocity`, `oneShockSpeed`,
  `twoShockVelocity`, `twoShockSpeed`, `oneRarefactionVelocity`, `twoRarefactionVelocity`,
  `IsOneShock`, `IsTwoShock`, `IsOneRarefaction`, `IsTwoRarefaction`, `IsNegOneShock`,
  `IsNegOneRarefaction`, `IsNegTwoRarefaction`, `IsNegOneShockTwoRarefaction`,
  `IsNegOneRarefactionTwoRarefaction`, `IsLeftWavePattern`, `IsPosOneRarefactionVacuum`,
  `IsRightVacuumConnection`, `IsRightWavePattern`, `IsRiemannConnection`, `IsDamConnection`.
* Dam-break thresholds & energy functionals: `froudeSq`, `leftCriticalDepth`, `maxDepthPoly`,
  `maxDepthRoot`, `leftShockEnergyProd`, `damEnergyProd`, `branchOneDepth`, `jumpRootResid`,
  `criticalJumpDepth`, `branchOneDomain`, `branchTwoDomain`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329`).
* Section 1–2: `bedStep`, `bedSlopeReg`, `shadowWaveCone`, `IsStationaryShadowWaveRH`,
  `shadowWaveChi`, `shadowWaveChiMax`.
* Section 3 (Eq. (9), Definition 3.1, Definition 3.2; `shallow_variable_2.tex:427-516`):
  `swEnergy`, `swEnergyFlux`, `IsJumpEntropyAdmissible`, `intervalTotalEnergy`,
  `shockEnergyProduction`, `IsEnergyAdmissibleOn`, `optimalRightDepth`, `jumpRightVelocity`,
  `optimalRightState`, `IsRightWavePattern`, `IsRiemannConnection`, `IsDamConnection`.
* Section 3.1–4: `oneShockVelocity`, `oneShockSpeed`,
  `twoShockVelocity`, `twoShockSpeed`, `oneRarefactionVelocity`, `twoRarefactionVelocity`,
  `IsOneShock`, `IsTwoShock`, `IsOneRarefaction`, `IsTwoRarefaction`, `IsNegOneShock`,
  `IsNegOneRarefaction`, `IsNegTwoRarefaction`, `IsNegOneShockTwoRarefaction`,
  `IsNegOneRarefactionTwoRarefaction`, `IsLeftWavePattern`.
* Section 5:
  `IsPosOneRarefactionVacuum`, `IsRightVacuumConnection`, `froudeSq`, `leftCriticalDepth`,
  `maxDepthPoly`, `maxDepthRoot`, `leftShockEnergyProd`, `damEnergyProd`, `branchOneDepth`,
  `jumpRootResid`, `criticalJumpDepth`, `branchOneDomain`, `branchTwoDomain`.

## Formalization Notes

See `README.md#formalization-notes`. In Section 3.1 (lines 666–667) and Section 5 (line 949),
the rarefaction Riemann invariants omit the factor of `2` present in lines 657–660;
`oneRarefactionVelocity` and `twoRarefactionVelocity` use the true shallow-water Riemann
invariants $u_l \pm 2(\sqrt{g h_l} - \sqrt{g h})$. Additionally, the single-$R_1$ exclusion in
Lemma 4.1 and Lemma 5.1 requires supercritical inflow
$\sqrt{g h_l} \le u_l$, and the interior minimizer claim $h_m < \underline{h}$ in the proof of
Theorem 5.1 (line 1168) can fail when $[b]$ is close to $\underline{h}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open PDE.ShallowWater MeasureTheory Set

/-! ### 1. Step bathymetry and simple shadow-wave cone profiles -/

section BathymetryAndCone

/-- Piecewise-constant step bathymetry $b(x) = b_0$ for $x < 0$ and $b(x) = b_1$ for $x \ge 0$. -/
@[expose] def bedStep (b₀ b₁ x : ℝ) : ℝ :=
  if x < 0 then b₀ else b₁

/-- Regularized bed-slope approximation $\partial_x b_\varepsilon(x, t)$ supported on the cone
$-(\varepsilon / 2) t < x \le (\varepsilon / 2) t$. -/
@[expose] def bedSlopeReg (b₀ b₁ ε t x : ℝ) : ℝ :=
  if x ≤ -(ε * t / 2) then 0
  else if x ≤ ε * t / 2 then (b₁ - b₀) / (ε * t)
  else 0

/-- Piecewise-constant simple shadow-wave profile taking value `y₀` for
$x \le -(\varepsilon / 2) t$, `ym` on $-(\varepsilon / 2) t < x \le (\varepsilon / 2) t$, and `y₁`
for $x > (\varepsilon / 2) t$. -/
@[expose] def shadowWaveCone (y₀ ym y₁ ε t x : ℝ) : ℝ :=
  if x ≤ -(ε * t / 2) then y₀
  else if x ≤ ε * t / 2 then ym
  else y₁

section
variable (b₀ b₁ y₀ ym y₁ ε t x : ℝ)

theorem bedStep_def : bedStep b₀ b₁ x = if x < 0 then b₀ else b₁ := rfl

@[simp, grind =] theorem bedStep_of_lt (hx : x < 0) : bedStep b₀ b₁ x = b₀ := by
  simp [bedStep_def, hx]

@[simp, grind =] theorem bedStep_of_not_lt (hx : ¬ x < 0) : bedStep b₀ b₁ x = b₁ := by
  simp [bedStep_def, hx]

theorem bedSlopeReg_def :
    bedSlopeReg b₀ b₁ ε t x =
      if x ≤ -(ε * t / 2) then 0
      else if x ≤ ε * t / 2 then (b₁ - b₀) / (ε * t)
      else 0 := rfl

@[simp, grind =] theorem bedSlopeReg_of_le_left (hx : x ≤ -(ε * t / 2)) :
    bedSlopeReg b₀ b₁ ε t x = 0 := by
  simp only [bedSlopeReg_def]; split_ifs; linarith

@[simp, grind =] theorem bedSlopeReg_of_mid (hx₁ : -(ε * t / 2) < x) (hx₂ : x ≤ ε * t / 2) :
    bedSlopeReg b₀ b₁ ε t x = (b₁ - b₀) / (ε * t) := by
  simp only [bedSlopeReg_def]; split_ifs <;> linarith

@[simp, grind =] theorem bedSlopeReg_of_gt_right (hεt : 0 ≤ ε * t / 2)
    (hx : ε * t / 2 < x) :
    bedSlopeReg b₀ b₁ ε t x = 0 := by
  simp only [bedSlopeReg_def]; split_ifs <;> linarith

theorem shadowWaveCone_def :
    shadowWaveCone y₀ ym y₁ ε t x =
      if x ≤ -(ε * t / 2) then y₀
      else if x ≤ ε * t / 2 then ym
      else y₁ := rfl

@[simp, grind =] theorem shadowWaveCone_of_le_left (hx : x ≤ -(ε * t / 2)) :
    shadowWaveCone y₀ ym y₁ ε t x = y₀ := by
  simp only [shadowWaveCone_def]; split_ifs; linarith

@[simp, grind =] theorem shadowWaveCone_of_mid (hx₁ : -(ε * t / 2) < x) (hx₂ : x ≤ ε * t / 2) :
    shadowWaveCone y₀ ym y₁ ε t x = ym := by
  simp only [shadowWaveCone_def]; split_ifs <;> linarith

@[simp, grind =] theorem shadowWaveCone_of_gt_right (hεt : 0 ≤ ε * t / 2)
    (hx : ε * t / 2 < x) :
    shadowWaveCone y₀ ym y₁ ε t x = y₁ := by
  simp only [shadowWaveCone_def]; split_ifs <;> linarith

end

end BathymetryAndCone

/-! ### 2. Energy, energy flux, and stationary shadow-wave jump conditions -/

section EnergyAndJump

/-- Physical energy functional $\eta(h, u) = h \frac{u^2}{2} + \frac{g}{2} h^2 + b h$ for a
primitive shallow-water state $V = (h, u)$ over bed elevation $b$. -/
@[expose] def swEnergy (g b : ℝ) (V : Fin 2 → ℝ) : ℝ :=
  V 0 * (V 1 ^ 2 / 2) + g / 2 * V 0 ^ 2 + b * V 0

/-- Physical energy flux $Q(h, u) = g u h (h + b) + h \frac{u^3}{2}$ for a primitive shallow-water
state $V = (h, u)$ over bed elevation $b$. -/
@[expose] def swEnergyFlux (g b : ℝ) (V : Fin 2 → ℝ) : ℝ :=
  g * V 1 * V 0 * (V 0 + b) + V 0 * (V 1 ^ 3 / 2)

/-- Stationary shadow-wave Rankine–Hugoniot balance across a bed jump from `b₀` to `b₁` with
non-negative intermediate depth weight `χ ≥ 0`:
$h_1 u_1 = h_0 u_0$ and
$h_1 u_1^2 + \frac{g}{2} h_1^2 - h_0 u_0^2 - \frac{g}{2} h_0^2 = -g (b_1 - b_0) \chi$. -/
@[expose] def IsStationaryShadowWaveRH (g b₀ b₁ : ℝ) (V₀ V₁ : Fin 2 → ℝ) (χ : ℝ) : Prop :=
  0 ≤ χ ∧
    V₁ 0 * V₁ 1 = V₀ 0 * V₀ 1 ∧
    V₁ 0 * V₁ 1 ^ 2 + g / 2 * V₁ 0 ^ 2 - V₀ 0 * V₀ 1 ^ 2 - g / 2 * V₀ 0 ^ 2 =
      -g * (b₁ - b₀) * χ

/-- Lax energy dissipation condition across the bed jump: $h_1 + b_1 \le h_0 + b_0$. -/
@[expose] def IsJumpEntropyAdmissible (b₀ b₁ : ℝ) (V₀ V₁ : Fin 2 → ℝ) : Prop :=
  V₁ 0 + b₁ ≤ V₀ 0 + b₀

/-- Intermediate shadow-wave depth parameter $\chi(h_1)$ determined by the momentum balance across
the bed jump `[b] = b₁ - b₀`. -/
@[expose] def shadowWaveChi (g b₀ b₁ h₀ u₀ h₁ : ℝ) : ℝ :=
  (h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 - h₁ ^ 2 - 2 * h₀ ^ 2 * u₀ ^ 2 / (g * h₁)) / (2 * (b₁ - b₀))

/-- Maximum admissible shadow-wave depth parameter
$\overline{\chi} = (h_0^2 + \frac{2}{g} h_0 u_0^2 - \frac{3}{g^{2/3}} u_0^{4/3} h_0^{4/3}) /
(2(b_1 - b_0))$. -/
@[expose] def shadowWaveChiMax (g b₀ b₁ h₀ u₀ : ℝ) : ℝ :=
  (h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 -
    3 / g ^ ((2 : ℝ) / 3) * u₀ ^ ((4 : ℝ) / 3) * h₀ ^ ((4 : ℝ) / 3)) / (2 * (b₁ - b₀))

/-- Optimal right-hand depth $h_1$ minimizing stationary shadow-wave energy production subject to
$h_1 + b_1 \le h_0 + b_0$. -/
@[expose] def optimalRightDepth (g b₀ b₁ h₀ u₀ : ℝ) : ℝ :=
  let hbar := (h₀ ^ 2 * u₀ ^ 2 / g) ^ ((1 : ℝ) / 3)
  if hbar ≤ h₀ - (b₁ - b₀) then hbar else h₀ - (b₁ - b₀)

/-- Guarded post-jump velocity $u_1 = h_0 u_0 / h_1$ across the bed step, defaulting to $0$ at
dry right depth $h_1 = 0$. -/
@[expose] def jumpRightVelocity (h₀ u₀ h₁ : ℝ) : ℝ :=
  if h₁ = 0 then 0 else h₀ * u₀ / h₁

/-- Optimal right-hand primitive state $(h_1, u_1) = (h_1, h_0 u_0 / h_1)$ across the bed jump. -/
@[expose] def optimalRightState (g b₀ b₁ h₀ u₀ : ℝ) : Fin 2 → ℝ :=
  let h₁ := optimalRightDepth g b₀ b₁ h₀ u₀
  ![h₁, jumpRightVelocity h₀ u₀ h₁]

/-- Total energy $H_{[-L, L]}(V(\cdot, t)) = \int_{-L}^{L} \eta(V(x, t))\,dx$ on $[-L, L]$. -/
@[expose] def intervalTotalEnergy (g : ℝ) (b : ℝ → ℝ) (V : ℝ → ℝ → Fin 2 → ℝ) (L t : ℝ) : ℝ :=
  ∫ x in (-L)..L, swEnergy g (b x) (V x t)

/-- Local energy production $\mathcal{D}(t) = -c'(t)(\eta(V_1) - \eta(V_0)) + (Q(V_1) - Q(V_0))$
across a discontinuity propagating with speed $c'(t)$. -/
@[expose] def shockEnergyProduction (g b₀ b₁ c' : ℝ) (V₀ V₁ : Fin 2 → ℝ) : ℝ :=
  -c' * (swEnergy g b₁ V₁ - swEnergy g b₀ V₀) + (swEnergyFlux g b₁ V₁ - swEnergyFlux g b₀ V₀)

/-- Dafermos energy admissibility criterion on $\mathbb{R} \times (0, T]$: no competing weak
solution `Vbar` agreeing with `V` for $t < \tau$ has strictly smaller forward time derivative of
total energy on $[-L, L]$ at $\tau \in [0, T)$. -/
@[expose] def IsEnergyAdmissibleOn (g : ℝ) (b : ℝ → ℝ) (T : ℝ)
    (IsWeakSol : (ℝ → ℝ → Fin 2 → ℝ) → Prop) (V : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ L > 0,
    (∀ t ∈ Ioc 0 T, ∀ x, L < |x| → V x t = V (-L) t ∨ V x t = V L t) →
    ¬ ∃ Vbar : ℝ → ℝ → Fin 2 → ℝ,
      IsWeakSol Vbar ∧
      ∃ τ ∈ Ico 0 T,
        (∀ t < τ, ∀ x, V x t = Vbar x t) ∧
        ∃ dV dVbar : ℝ,
          HasDerivWithinAt (fun t ↦ intervalTotalEnergy g b V L t) dV (Ici τ) τ ∧
          HasDerivWithinAt (fun t ↦ intervalTotalEnergy g b Vbar L t) dVbar (Ici τ) τ ∧
          dVbar < dV

section
variable (g b b₀ b₁ h₀ u₀ h₁ c' L t : ℝ) (V V₀ V₁ : Fin 2 → ℝ) (χ : ℝ)
  (bFn : ℝ → ℝ) (VField : ℝ → ℝ → Fin 2 → ℝ)

theorem swEnergy_def :
    swEnergy g b V = V 0 * (V 1 ^ 2 / 2) + g / 2 * V 0 ^ 2 + b * V 0 := rfl

@[simp, grind =] theorem swEnergy_pair (h u : ℝ) :
    swEnergy g b ![h, u] = h * (u ^ 2 / 2) + g / 2 * h ^ 2 + b * h := rfl

theorem swEnergyFlux_def :
    swEnergyFlux g b V = g * V 1 * V 0 * (V 0 + b) + V 0 * (V 1 ^ 3 / 2) := rfl

@[simp, grind =] theorem swEnergyFlux_pair (h u : ℝ) :
    swEnergyFlux g b ![h, u] = g * u * h * (h + b) + h * (u ^ 3 / 2) := rfl

theorem isStationaryShadowWaveRH_def :
    IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ =
      (0 ≤ χ ∧
        V₁ 0 * V₁ 1 = V₀ 0 * V₀ 1 ∧
        V₁ 0 * V₁ 1 ^ 2 + g / 2 * V₁ 0 ^ 2 - V₀ 0 * V₀ 1 ^ 2 - g / 2 * V₀ 0 ^ 2 =
          -g * (b₁ - b₀) * χ) := rfl

theorem isStationaryShadowWaveRH_iff :
    IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ ↔
      0 ≤ χ ∧
        V₁ 0 * V₁ 1 = V₀ 0 * V₀ 1 ∧
        V₁ 0 * V₁ 1 ^ 2 + g / 2 * V₁ 0 ^ 2 - V₀ 0 * V₀ 1 ^ 2 - g / 2 * V₀ 0 ^ 2 =
          -g * (b₁ - b₀) * χ := Iff.rfl

theorem isJumpEntropyAdmissible_def :
    IsJumpEntropyAdmissible b₀ b₁ V₀ V₁ = (V₁ 0 + b₁ ≤ V₀ 0 + b₀) := rfl

@[simp, grind =] theorem isJumpEntropyAdmissible_iff :
    IsJumpEntropyAdmissible b₀ b₁ V₀ V₁ ↔ V₁ 0 + b₁ ≤ V₀ 0 + b₀ := Iff.rfl

theorem shadowWaveChi_def :
    shadowWaveChi g b₀ b₁ h₀ u₀ h₁ =
      (h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 - h₁ ^ 2 - 2 * h₀ ^ 2 * u₀ ^ 2 / (g * h₁)) /
        (2 * (b₁ - b₀)) := rfl

theorem shadowWaveChiMax_def :
    shadowWaveChiMax g b₀ b₁ h₀ u₀ =
      (h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 -
        3 / g ^ ((2 : ℝ) / 3) * u₀ ^ ((4 : ℝ) / 3) * h₀ ^ ((4 : ℝ) / 3)) / (2 * (b₁ - b₀)) := rfl

theorem optimalRightDepth_def :
    optimalRightDepth g b₀ b₁ h₀ u₀ =
      let hbar := (h₀ ^ 2 * u₀ ^ 2 / g) ^ ((1 : ℝ) / 3)
      if hbar ≤ h₀ - (b₁ - b₀) then hbar else h₀ - (b₁ - b₀) := rfl

theorem jumpRightVelocity_def :
    jumpRightVelocity h₀ u₀ h₁ = if h₁ = 0 then 0 else h₀ * u₀ / h₁ := rfl

@[simp, grind =] theorem jumpRightVelocity_zero_right :
    jumpRightVelocity h₀ u₀ 0 = 0 := by simp [jumpRightVelocity_def]

theorem jumpRightVelocity_of_ne_zero {h₁ : ℝ} (hh₁ : h₁ ≠ 0) :
    jumpRightVelocity h₀ u₀ h₁ = h₀ * u₀ / h₁ := by simp [jumpRightVelocity_def, hh₁]

theorem optimalRightState_def :
    optimalRightState g b₀ b₁ h₀ u₀ =
      let h₁ := optimalRightDepth g b₀ b₁ h₀ u₀
      ![h₁, jumpRightVelocity h₀ u₀ h₁] := rfl

@[simp, grind =] theorem optimalRightState_zero :
    optimalRightState g b₀ b₁ h₀ u₀ 0 = optimalRightDepth g b₀ b₁ h₀ u₀ := rfl

@[simp, grind =] theorem optimalRightState_one :
    optimalRightState g b₀ b₁ h₀ u₀ 1 =
      jumpRightVelocity h₀ u₀ (optimalRightDepth g b₀ b₁ h₀ u₀) := rfl

theorem intervalTotalEnergy_def :
    intervalTotalEnergy g bFn VField L t =
      ∫ x in (-L)..L, swEnergy g (bFn x) (VField x t) := rfl

theorem shockEnergyProduction_def :
    shockEnergyProduction g b₀ b₁ c' V₀ V₁ =
      -c' * (swEnergy g b₁ V₁ - swEnergy g b₀ V₀) +
        (swEnergyFlux g b₁ V₁ - swEnergyFlux g b₀ V₀) := rfl

end

end EnergyAndJump

/-! ### 3. Elementary waves for the homogeneous shallow-water system -/

section ElementaryWaves

/-- Post-shock velocity along the $1$-shock curve $S_1$ from $(h_l, u_l)$ to depth $h > h_l$. -/
@[expose] def oneShockVelocity (g hₗ uₗ h : ℝ) : ℝ :=
  uₗ - Real.sqrt (g / 2 * (1 / h + 1 / hₗ)) * (h - hₗ)

/-- Propagation speed of a $1$-shock connecting $(h_l, u_l)$ to depth $h > h_l$. -/
@[expose] def oneShockSpeed (g hₗ uₗ h : ℝ) : ℝ :=
  uₗ - Real.sqrt (g * (h + hₗ) * h / (2 * hₗ))

/-- Post-shock velocity along the $2$-shock curve $S_2$ from $(h_l, u_l)$ to depth $h < h_l$. -/
@[expose] def twoShockVelocity (g hₗ uₗ h : ℝ) : ℝ :=
  uₗ - Real.sqrt (g / 2 * (1 / h + 1 / hₗ)) * (hₗ - h)

/-- Propagation speed of a $2$-shock connecting $(h_l, u_l)$ to depth $h < h_l$. -/
@[expose] def twoShockSpeed (g hₗ uₗ h : ℝ) : ℝ :=
  uₗ + Real.sqrt (g * (h + hₗ) * h / (2 * hₗ))

/-- Velocity along the $1$-rarefaction curve $R_1$ from $(h_l, u_l)$ to depth $h < h_l$. -/
@[expose] def oneRarefactionVelocity (g hₗ uₗ h : ℝ) : ℝ :=
  uₗ + 2 * Real.sqrt (g * hₗ) - 2 * Real.sqrt (g * h)

/-- Velocity along the $2$-rarefaction curve $R_2$ from $(h_l, u_l)$ to depth $h > h_l$. -/
@[expose] def twoRarefactionVelocity (g hₗ uₗ h : ℝ) : ℝ :=
  uₗ - 2 * Real.sqrt (g * hₗ) + 2 * Real.sqrt (g * h)

/-- Primitive state transition $V_r$ connected to $V_l$ by an admissible $1$-shock $S_1$. -/
@[expose] def IsOneShock (g : ℝ) (Vₗ Vᵣ : Fin 2 → ℝ) : Prop :=
  0 < Vₗ 0 ∧ Vₗ 0 < Vᵣ 0 ∧ Vᵣ 1 = oneShockVelocity g (Vₗ 0) (Vₗ 1) (Vᵣ 0)

/-- Primitive state transition $V_r$ connected to $V_l$ by an admissible $2$-shock $S_2$. -/
@[expose] def IsTwoShock (g : ℝ) (Vₗ Vᵣ : Fin 2 → ℝ) : Prop :=
  0 < Vᵣ 0 ∧ Vᵣ 0 < Vₗ 0 ∧ Vᵣ 1 = twoShockVelocity g (Vₗ 0) (Vₗ 1) (Vᵣ 0)

/-- Primitive state transition $V_r$ connected to $V_l$ by a $1$-rarefaction wave $R_1$. -/
@[expose] def IsOneRarefaction (g : ℝ) (Vₗ Vᵣ : Fin 2 → ℝ) : Prop :=
  0 < Vᵣ 0 ∧ Vᵣ 0 < Vₗ 0 ∧ Vᵣ 1 = oneRarefactionVelocity g (Vₗ 0) (Vₗ 1) (Vᵣ 0)

/-- Primitive state transition $V_r$ connected to $V_l$ by a $2$-rarefaction wave $R_2$. -/
@[expose] def IsTwoRarefaction (g : ℝ) (Vₗ Vᵣ : Fin 2 → ℝ) : Prop :=
  0 < Vₗ 0 ∧ Vₗ 0 < Vᵣ 0 ∧ Vᵣ 1 = twoRarefactionVelocity g (Vₗ 0) (Vₗ 1) (Vᵣ 0)

/-- Single negative-speed $1$-shock on $x < 0$. -/
@[expose] def IsNegOneShock (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) : Prop :=
  IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) < 0

/-- Single negative-speed $1$-rarefaction wave on $x < 0$. -/
@[expose] def IsNegOneRarefaction (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) : Prop :=
  IsOneRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 0 < 0

/-- Single negative-speed $2$-rarefaction wave on $x < 0$. -/
@[expose] def IsNegTwoRarefaction (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) : Prop :=
  IsTwoRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 1 < 0

/-- Composite negative-speed wave pattern $S_1 + R_2$ on $x < 0$ via intermediate state $V_*$. -/
@[expose] def IsNegOneShockTwoRarefaction (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) : Prop :=
  ∃ Vm : Fin 2 → ℝ,
    IsNegOneShock g Vₗ Vm ∧
    IsNegTwoRarefaction g Vm V₀ ∧
    swEigenvalues g Vm 1 ≤ swEigenvalues g V₀ 1

/-- Composite negative-speed wave pattern $R_1 + R_2$ on $x < 0$ via intermediate state $V_*$. -/
@[expose] def IsNegOneRarefactionTwoRarefaction (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) : Prop :=
  ∃ Vm : Fin 2 → ℝ,
    IsNegOneRarefaction g Vₗ Vm ∧
    IsNegTwoRarefaction g Vm V₀ ∧
    swEigenvalues g Vm 1 ≤ swEigenvalues g V₀ 1

/-- Right-hand positive-speed wave pattern connecting $V_1 = (h_1, u_1)$ ($h_1 > 0$) to dry vacuum
$(0, 0)$ via a $1$-rarefaction wave to $(0, u_1 + 2\sqrt{g h_1})$ followed by vacuum. -/
@[expose] def IsPosOneRarefactionVacuum (g : ℝ) (V₁ : Fin 2 → ℝ) : Prop :=
  0 < V₁ 0 ∧ 0 < V₁ 1 ∧ 0 ≤ swEigenvalues g V₁ 0

/-- Admissible left-hand wave configuration on $x < 0$ connecting $V_l$ to $V_0$ with non-positive
wave speeds: constant state, $S_1$, $S_2$, $R_1$, $R_2$, $S_1 + R_2$, $R_1 + R_2$, $S_1 + S_2$, or
$R_1 + S_2$. -/
@[expose] def IsLeftWavePattern (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) : Prop :=
  V₀ = Vₗ ∨
    (IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0) ∨
    (IsTwoShock g Vₗ V₀ ∧ twoShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0) ∨
    (IsOneRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 0 ≤ 0) ∨
    (IsTwoRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 1 ≤ 0) ∨
    (∃ Vm : Fin 2 → ℝ,
      IsOneShock g Vₗ Vm ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ 0 ∧
      IsTwoRarefaction g Vm V₀ ∧ swEigenvalues g V₀ 1 ≤ 0 ∧
      swEigenvalues g Vm 1 ≤ swEigenvalues g V₀ 1) ∨
    (∃ Vm : Fin 2 → ℝ,
      IsOneRarefaction g Vₗ Vm ∧ swEigenvalues g Vm 0 ≤ 0 ∧
      IsTwoRarefaction g Vm V₀ ∧ swEigenvalues g V₀ 1 ≤ 0 ∧
      swEigenvalues g Vm 1 ≤ swEigenvalues g V₀ 1) ∨
    (∃ Vm : Fin 2 → ℝ,
      IsOneShock g Vₗ Vm ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ 0 ∧
      IsTwoShock g Vm V₀ ∧ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0) ≤ 0 ∧
      oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0)) ∨
    (∃ Vm : Fin 2 → ℝ,
      IsOneRarefaction g Vₗ Vm ∧ swEigenvalues g Vm 0 ≤ 0 ∧
      IsTwoShock g Vm V₀ ∧ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0) ≤ 0 ∧
      swEigenvalues g Vm 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0))

/-- Admissible right-hand wave configuration on $x > 0$ connecting $V_1$ to $V_r$ with
non-negative wave speeds: constant state, $S_1$, $S_2$, $R_1$, $R_2$, $S_1 + R_2$, $R_1 + R_2$,
$S_1 + S_2$, $R_1 + S_2$, or $1$-rarefaction followed by vacuum when $V_r = (0, 0)$. -/
@[expose] def IsRightWavePattern (g : ℝ) (V₁ Vᵣ : Fin 2 → ℝ) : Prop :=
  V₁ = Vᵣ ∨
    (IsOneShock g V₁ Vᵣ ∧ 0 ≤ oneShockSpeed g (V₁ 0) (V₁ 1) (Vᵣ 0)) ∨
    (IsTwoShock g V₁ Vᵣ ∧ 0 ≤ twoShockSpeed g (V₁ 0) (V₁ 1) (Vᵣ 0)) ∨
    (IsOneRarefaction g V₁ Vᵣ ∧ 0 ≤ swEigenvalues g V₁ 0) ∨
    (IsTwoRarefaction g V₁ Vᵣ ∧ 0 ≤ swEigenvalues g V₁ 1) ∨
    (∃ Vm : Fin 2 → ℝ,
      IsOneShock g V₁ Vm ∧ 0 ≤ oneShockSpeed g (V₁ 0) (V₁ 1) (Vm 0) ∧
      IsTwoRarefaction g Vm Vᵣ ∧ 0 ≤ swEigenvalues g Vm 1 ∧
      swEigenvalues g Vm 1 ≤ swEigenvalues g Vᵣ 1) ∨
    (∃ Vm : Fin 2 → ℝ,
      IsOneRarefaction g V₁ Vm ∧ 0 ≤ swEigenvalues g V₁ 0 ∧
      IsTwoRarefaction g Vm Vᵣ ∧ 0 ≤ swEigenvalues g Vm 1 ∧
      swEigenvalues g Vm 1 ≤ swEigenvalues g Vᵣ 1) ∨
    (∃ Vm : Fin 2 → ℝ,
      IsOneShock g V₁ Vm ∧ 0 ≤ oneShockSpeed g (V₁ 0) (V₁ 1) (Vm 0) ∧
      IsTwoShock g Vm Vᵣ ∧ 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (Vᵣ 0) ∧
      oneShockSpeed g (V₁ 0) (V₁ 1) (Vm 0) ≤ twoShockSpeed g (Vm 0) (Vm 1) (Vᵣ 0)) ∨
    (∃ Vm : Fin 2 → ℝ,
      IsOneRarefaction g V₁ Vm ∧ 0 ≤ swEigenvalues g V₁ 0 ∧
      IsTwoShock g Vm Vᵣ ∧ 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (Vᵣ 0) ∧
      swEigenvalues g Vm 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (Vᵣ 0)) ∨
    (Vᵣ = ![0, 0] ∧ IsPosOneRarefactionVacuum g V₁)

/-- Admissible right-hand connection from $V_1$ to dry vacuum $(0, 0)$ on $x > 0$: either the dry
limit state $V_1 = (0, 0)$ or a $1$-rarefaction wave to $(0, u_1 + 2\sqrt{g h_1})$ followed by
vacuum. -/
@[expose] def IsRightVacuumConnection (g : ℝ) (V₁ : Fin 2 → ℝ) : Prop :=
  V₁ = ![0, 0] ∨ IsPosOneRarefactionVacuum g V₁

/-- General Riemann-problem connection $(V_0, V_1)$ across the bed jump $(b_0, b_1)$ connecting
left data $V_l$ to right data $V_r$ via non-positive-speed left waves, an entropy-admissible
stationary shadow wave, and non-negative-speed right waves. -/
@[expose] def IsRiemannConnection (g b₀ b₁ : ℝ) (Vₗ V₀ V₁ Vᵣ : Fin 2 → ℝ) : Prop :=
  IsLeftWavePattern g Vₗ V₀ ∧
    (∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ) ∧
    IsJumpEntropyAdmissible b₀ b₁ V₀ V₁ ∧
    IsRightWavePattern g V₁ Vᵣ

/-- Admissible dam-break connection $(V_0, V_1)$ across the bed step $(b_0, b_1)$ connecting
left state $V_l$ to right vacuum $(0, 0)$ via non-positive-speed left waves, an entropy-admissible
stationary shadow wave, and a non-negative-speed right vacuum connection. -/
@[expose] def IsDamConnection (g b₀ b₁ : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) : Prop :=
  IsLeftWavePattern g Vₗ V₀ ∧
    (∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ) ∧
    IsJumpEntropyAdmissible b₀ b₁ V₀ V₁ ∧
    IsRightVacuumConnection g V₁

section
variable (g b₀ b₁ hₗ uₗ h : ℝ) (Vₗ Vᵣ V₀ V₁ : Fin 2 → ℝ)

theorem oneShockVelocity_def :
    oneShockVelocity g hₗ uₗ h = uₗ - Real.sqrt (g / 2 * (1 / h + 1 / hₗ)) * (h - hₗ) := rfl

theorem oneShockSpeed_def :
    oneShockSpeed g hₗ uₗ h = uₗ - Real.sqrt (g * (h + hₗ) * h / (2 * hₗ)) := rfl

theorem twoShockVelocity_def :
    twoShockVelocity g hₗ uₗ h = uₗ - Real.sqrt (g / 2 * (1 / h + 1 / hₗ)) * (hₗ - h) := rfl

theorem twoShockSpeed_def :
    twoShockSpeed g hₗ uₗ h = uₗ + Real.sqrt (g * (h + hₗ) * h / (2 * hₗ)) := rfl

theorem oneRarefactionVelocity_def :
    oneRarefactionVelocity g hₗ uₗ h =
      uₗ + 2 * Real.sqrt (g * hₗ) - 2 * Real.sqrt (g * h) := rfl

theorem twoRarefactionVelocity_def :
    twoRarefactionVelocity g hₗ uₗ h =
      uₗ - 2 * Real.sqrt (g * hₗ) + 2 * Real.sqrt (g * h) := rfl

theorem isOneShock_iff :
    IsOneShock g Vₗ Vᵣ ↔
      0 < Vₗ 0 ∧ Vₗ 0 < Vᵣ 0 ∧ Vᵣ 1 = oneShockVelocity g (Vₗ 0) (Vₗ 1) (Vᵣ 0) := Iff.rfl

theorem isTwoShock_iff :
    IsTwoShock g Vₗ Vᵣ ↔
      0 < Vᵣ 0 ∧ Vᵣ 0 < Vₗ 0 ∧ Vᵣ 1 = twoShockVelocity g (Vₗ 0) (Vₗ 1) (Vᵣ 0) := Iff.rfl

theorem isOneRarefaction_iff :
    IsOneRarefaction g Vₗ Vᵣ ↔
      0 < Vᵣ 0 ∧ Vᵣ 0 < Vₗ 0 ∧ Vᵣ 1 = oneRarefactionVelocity g (Vₗ 0) (Vₗ 1) (Vᵣ 0) := Iff.rfl

theorem isTwoRarefaction_iff :
    IsTwoRarefaction g Vₗ Vᵣ ↔
      0 < Vₗ 0 ∧ Vₗ 0 < Vᵣ 0 ∧ Vᵣ 1 = twoRarefactionVelocity g (Vₗ 0) (Vₗ 1) (Vᵣ 0) := Iff.rfl

theorem isNegOneShock_iff :
    IsNegOneShock g Vₗ V₀ ↔
      IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) < 0 := Iff.rfl

theorem isNegOneRarefaction_iff :
    IsNegOneRarefaction g Vₗ V₀ ↔
      IsOneRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 0 < 0 := Iff.rfl

theorem isNegTwoRarefaction_iff :
    IsNegTwoRarefaction g Vₗ V₀ ↔
      IsTwoRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 1 < 0 := Iff.rfl

theorem isPosOneRarefactionVacuum_iff :
    IsPosOneRarefactionVacuum g V₁ ↔
      0 < V₁ 0 ∧ 0 < V₁ 1 ∧ 0 ≤ swEigenvalues g V₁ 0 := Iff.rfl

theorem isLeftWavePattern_iff :
    IsLeftWavePattern g Vₗ V₀ ↔
      V₀ = Vₗ ∨
        (IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0) ∨
        (IsTwoShock g Vₗ V₀ ∧ twoShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0) ∨
        (IsOneRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 0 ≤ 0) ∨
        (IsTwoRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 1 ≤ 0) ∨
        (∃ Vm : Fin 2 → ℝ,
          IsOneShock g Vₗ Vm ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ 0 ∧
          IsTwoRarefaction g Vm V₀ ∧ swEigenvalues g V₀ 1 ≤ 0 ∧
          swEigenvalues g Vm 1 ≤ swEigenvalues g V₀ 1) ∨
        (∃ Vm : Fin 2 → ℝ,
          IsOneRarefaction g Vₗ Vm ∧ swEigenvalues g Vm 0 ≤ 0 ∧
          IsTwoRarefaction g Vm V₀ ∧ swEigenvalues g V₀ 1 ≤ 0 ∧
          swEigenvalues g Vm 1 ≤ swEigenvalues g V₀ 1) ∨
        (∃ Vm : Fin 2 → ℝ,
          IsOneShock g Vₗ Vm ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ 0 ∧
          IsTwoShock g Vm V₀ ∧ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0) ≤ 0 ∧
          oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0)) ∨
        (∃ Vm : Fin 2 → ℝ,
          IsOneRarefaction g Vₗ Vm ∧ swEigenvalues g Vm 0 ≤ 0 ∧
          IsTwoShock g Vm V₀ ∧ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0) ≤ 0 ∧
          swEigenvalues g Vm 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0)) := Iff.rfl

theorem isRightWavePattern_iff :
    IsRightWavePattern g V₁ Vᵣ ↔
      V₁ = Vᵣ ∨
        (IsOneShock g V₁ Vᵣ ∧ 0 ≤ oneShockSpeed g (V₁ 0) (V₁ 1) (Vᵣ 0)) ∨
        (IsTwoShock g V₁ Vᵣ ∧ 0 ≤ twoShockSpeed g (V₁ 0) (V₁ 1) (Vᵣ 0)) ∨
        (IsOneRarefaction g V₁ Vᵣ ∧ 0 ≤ swEigenvalues g V₁ 0) ∨
        (IsTwoRarefaction g V₁ Vᵣ ∧ 0 ≤ swEigenvalues g V₁ 1) ∨
        (∃ Vm : Fin 2 → ℝ,
          IsOneShock g V₁ Vm ∧ 0 ≤ oneShockSpeed g (V₁ 0) (V₁ 1) (Vm 0) ∧
          IsTwoRarefaction g Vm Vᵣ ∧ 0 ≤ swEigenvalues g Vm 1 ∧
          swEigenvalues g Vm 1 ≤ swEigenvalues g Vᵣ 1) ∨
        (∃ Vm : Fin 2 → ℝ,
          IsOneRarefaction g V₁ Vm ∧ 0 ≤ swEigenvalues g V₁ 0 ∧
          IsTwoRarefaction g Vm Vᵣ ∧ 0 ≤ swEigenvalues g Vm 1 ∧
          swEigenvalues g Vm 1 ≤ swEigenvalues g Vᵣ 1) ∨
        (∃ Vm : Fin 2 → ℝ,
          IsOneShock g V₁ Vm ∧ 0 ≤ oneShockSpeed g (V₁ 0) (V₁ 1) (Vm 0) ∧
          IsTwoShock g Vm Vᵣ ∧ 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (Vᵣ 0) ∧
          oneShockSpeed g (V₁ 0) (V₁ 1) (Vm 0) ≤ twoShockSpeed g (Vm 0) (Vm 1) (Vᵣ 0)) ∨
        (∃ Vm : Fin 2 → ℝ,
          IsOneRarefaction g V₁ Vm ∧ 0 ≤ swEigenvalues g V₁ 0 ∧
          IsTwoShock g Vm Vᵣ ∧ 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (Vᵣ 0) ∧
          swEigenvalues g Vm 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (Vᵣ 0)) ∨
        (Vᵣ = ![0, 0] ∧ IsPosOneRarefactionVacuum g V₁) := Iff.rfl

theorem isRightVacuumConnection_iff :
    IsRightVacuumConnection g V₁ ↔
      V₁ = ![0, 0] ∨ IsPosOneRarefactionVacuum g V₁ := Iff.rfl

theorem isRiemannConnection_iff :
    IsRiemannConnection g b₀ b₁ Vₗ V₀ V₁ Vᵣ ↔
      IsLeftWavePattern g Vₗ V₀ ∧
        (∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ) ∧
        IsJumpEntropyAdmissible b₀ b₁ V₀ V₁ ∧
        IsRightWavePattern g V₁ Vᵣ := Iff.rfl

theorem isDamConnection_iff :
    IsDamConnection g b₀ b₁ Vₗ V₀ V₁ ↔
      IsLeftWavePattern g Vₗ V₀ ∧
        (∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ) ∧
        IsJumpEntropyAdmissible b₀ b₁ V₀ V₁ ∧
        IsRightVacuumConnection g V₁ := Iff.rfl

/-- `IsDamConnection` is the dry-vacuum specialization $V_r = (0, 0)$ of general Riemann
connections (`IsRiemannConnection`). -/
theorem isRiemannConnection_vacuum_iff :
    IsRiemannConnection g b₀ b₁ Vₗ V₀ V₁ ![0, 0] ↔ IsDamConnection g b₀ b₁ Vₗ V₀ V₁ := by
  rw [isRiemannConnection_iff, isDamConnection_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [isRightWavePattern_iff, isRightVacuumConnection_iff]
  constructor
  · rintro (rfl | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hR, _⟩ | ⟨hR, _⟩ |
        ⟨Vm, _, _, hR, _⟩ | ⟨Vm, _, _, hR, _⟩ | ⟨Vm, _, _, hS, _⟩ |
        ⟨Vm, _, _, hS, _⟩ | ⟨_, hvac⟩)
    · exact Or.inl rfl
    · exfalso; have h0 : 0 < V₁ 0 := hS.1; have h1 : V₁ 0 < 0 := hS.2.1; linarith
    · exfalso; exact lt_irrefl (0 : ℝ) hS.1
    · exfalso; exact lt_irrefl (0 : ℝ) hR.1
    · exfalso; have h0 : 0 < V₁ 0 := hR.1; have h1 : V₁ 0 < 0 := hR.2.1; linarith
    · exfalso; have h0 : 0 < Vm 0 := hR.1; have h1 : Vm 0 < 0 := hR.2.1; linarith
    · exfalso; have h0 : 0 < Vm 0 := hR.1; have h1 : Vm 0 < 0 := hR.2.1; linarith
    · exfalso; exact lt_irrefl (0 : ℝ) hS.1
    · exfalso; exact lt_irrefl (0 : ℝ) hS.1
    · exact Or.inr hvac
  · rintro (rfl | hvac)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hvac⟩))))))))

end

end ElementaryWaves

/-! ### 4. Dam-break critical depths and total energy production functionals -/

section DamBreakDefs

/-- Squared Froude number $\mathrm{Fr}^2 = \frac{u^2}{g h}$. -/
@[expose] def froudeSq (g h u : ℝ) : ℝ :=
  u ^ 2 / (g * h)

/-- Lower depth threshold $\tilde{h}$ for a non-positive $1$-shock speed $c_1(h_0) \le 0$ with
$h_0 \ge h_l$: equal to $\frac{h_l}{2}(\sqrt{1 + 8z} - 1)$ when $z = u_l^2 / (g h_l) > 1$ and
$h_l$ when $z \le 1$. -/
@[expose] def leftCriticalDepth (g hₗ uₗ : ℝ) : ℝ :=
  let z := froudeSq g hₗ uₗ
  if 1 < z then (1 / 2) * hₗ * (Real.sqrt (1 + 8 * z) - 1) else hₗ

/-- Cubic polynomial $f(h_0) = h_0^3 - h_l h_0^2 - (h_l^2 + \frac{2}{g} u_l^2 h_l) h_0 + h_l^3$
governing the sign of the post-shock velocity $u_0(h_0)$ for $h_0 \ge h_l$. -/
@[expose] def maxDepthPoly (g hₗ uₗ h₀ : ℝ) : ℝ :=
  h₀ ^ 3 - hₗ * h₀ ^ 2 - (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ) * h₀ + hₗ ^ 3

/-- Upper depth threshold $\underline{h}$, defined as the largest root of `maxDepthPoly g hₗ uₗ`
in $[h_l, \infty)$. -/
@[expose] def maxDepthRoot (g hₗ uₗ : ℝ) : ℝ :=
  sSup {h₀ : ℝ | hₗ ≤ h₀ ∧ maxDepthPoly g hₗ uₗ h₀ ≤ 0}

/-- Left-hand $1$-shock energy production
$\tilde{H}(h_0) = -c_1(h_0)\bigl(\eta_{b_0}(h_0, u_0(h_0)) - \eta_{b_0}(h_l, u_l)\bigr)$. -/
@[expose] def leftShockEnergyProd (g b₀ hₗ uₗ h₀ : ℝ) : ℝ :=
  -oneShockSpeed g hₗ uₗ h₀ *
    (swEnergy g b₀ ![h₀, oneShockVelocity g hₗ uₗ h₀] - swEnergy g b₀ ![hₗ, uₗ])

/-- Non-constant part of the total energy production $E(h_0) = \tilde{H}(h_0) + Q_{b_1}(h_1, u_1)$
with guarded $u_1 = h_0 u_0(h_0) / h_1$. -/
@[expose] def damEnergyProd (g b₀ b₁ hₗ uₗ h₀ h₁ : ℝ) : ℝ :=
  leftShockEnergyProd g b₀ hₗ uₗ h₀ +
    swEnergyFlux g b₁ ![h₁, jumpRightVelocity h₀ (oneShockVelocity g hₗ uₗ h₀) h₁]

/-- Interior branch depth $\bar{h}_1(h_0) = \sqrt[3]{h_0^2 u_0(h_0)^2 / g}$ along the $1$-shock
curve $u_0(h_0)$. -/
@[expose] def branchOneDepth (g hₗ uₗ h₀ : ℝ) : ℝ :=
  (h₀ ^ 2 * oneShockVelocity g hₗ uₗ h₀ ^ 2 / g) ^ ((1 : ℝ) / 3)

/-- Residual $r(h_0) = \sqrt[3]{h_0^2 u_0(h_0)^2 / g} - h_0 + (b_1 - b_0)$ whose sign separates the
interior branch $h_1 = \bar{h}_1(h_0)$ ($r(h_0) \le 0$) from the boundary branch
$h_1 = h_0 - [b]$ ($r(h_0) > 0$). -/
@[expose] def jumpRootResid (g b₀ b₁ hₗ uₗ h₀ : ℝ) : ℝ :=
  (h₀ ^ 2 * oneShockVelocity g hₗ uₗ h₀ ^ 2 / g) ^ ((1 : ℝ) / 3) - h₀ + (b₁ - b₀)

/-- Threshold depth $\hat{h} \in [\tilde{h}, \underline{h}]$ at which $r(h_0)$ becomes
non-positive (solving $r(\hat{h}) = 0$ when $r(\tilde{h}) > 0$, and equal to $\tilde{h}$ when
$r(\tilde{h}) \le 0$). -/
@[expose] def criticalJumpDepth (g b₀ b₁ hₗ uₗ : ℝ) : ℝ :=
  sInf {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) |
    jumpRootResid g b₀ b₁ hₗ uₗ h₀ ≤ 0}

/-- Admissible domain $\{h_0 \in [\tilde{h}, \underline{h}] \mid r(h_0) \le 0\}$ for the first
energy branch $h_1 = \bar{h}_1(h_0)$. -/
@[expose] def branchOneDomain (g b₀ b₁ hₗ uₗ : ℝ) : Set ℝ :=
  {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) |
    jumpRootResid g b₀ b₁ hₗ uₗ h₀ ≤ 0}

/-- Admissible domain $\mathcal{M}_2$ for the entropy-boundary branch $h_1 = h_0 - [b]$. -/
@[expose] def branchTwoDomain (g b₀ b₁ hₗ uₗ : ℝ) : Set ℝ :=
  {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ) |
    let y := froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀)
    (b₁ - b₀) / h₀ ≤ (3 - Real.sqrt (1 + 8 * y)) / 2 ∧ y ≤ 1}

section
variable (g b₀ b₁ hₗ uₗ h₀ h₁ : ℝ)

theorem froudeSq_def : froudeSq g hₗ uₗ = uₗ ^ 2 / (g * hₗ) := rfl

theorem leftCriticalDepth_def :
    leftCriticalDepth g hₗ uₗ =
      let z := froudeSq g hₗ uₗ
      if 1 < z then (1 / 2) * hₗ * (Real.sqrt (1 + 8 * z) - 1) else hₗ := rfl

theorem maxDepthPoly_def :
    maxDepthPoly g hₗ uₗ h₀ =
      h₀ ^ 3 - hₗ * h₀ ^ 2 - (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ) * h₀ + hₗ ^ 3 := rfl

theorem maxDepthRoot_def :
    maxDepthRoot g hₗ uₗ = sSup {h₀ : ℝ | hₗ ≤ h₀ ∧ maxDepthPoly g hₗ uₗ h₀ ≤ 0} := rfl

theorem leftShockEnergyProd_def :
    leftShockEnergyProd g b₀ hₗ uₗ h₀ =
      -oneShockSpeed g hₗ uₗ h₀ *
        (swEnergy g b₀ ![h₀, oneShockVelocity g hₗ uₗ h₀] - swEnergy g b₀ ![hₗ, uₗ]) := rfl

theorem damEnergyProd_def :
    damEnergyProd g b₀ b₁ hₗ uₗ h₀ h₁ =
      leftShockEnergyProd g b₀ hₗ uₗ h₀ +
        swEnergyFlux g b₁ ![h₁, jumpRightVelocity h₀ (oneShockVelocity g hₗ uₗ h₀) h₁] := rfl

theorem damEnergyProd_zero_right :
    damEnergyProd g b₀ b₁ hₗ uₗ h₀ 0 = leftShockEnergyProd g b₀ hₗ uₗ h₀ := by
  simp [damEnergyProd_def, swEnergyFlux_pair]

theorem damEnergyProd_of_ne_zero {h₁ : ℝ} (hh₁ : h₁ ≠ 0) :
    damEnergyProd g b₀ b₁ hₗ uₗ h₀ h₁ =
      leftShockEnergyProd g b₀ hₗ uₗ h₀ +
        swEnergyFlux g b₁ ![h₁, h₀ * oneShockVelocity g hₗ uₗ h₀ / h₁] := by
  rw [damEnergyProd_def, jumpRightVelocity_of_ne_zero _ _ hh₁]

theorem branchOneDepth_def :
    branchOneDepth g hₗ uₗ h₀ =
      (h₀ ^ 2 * oneShockVelocity g hₗ uₗ h₀ ^ 2 / g) ^ ((1 : ℝ) / 3) := rfl

theorem jumpRootResid_def :
    jumpRootResid g b₀ b₁ hₗ uₗ h₀ =
      (h₀ ^ 2 * oneShockVelocity g hₗ uₗ h₀ ^ 2 / g) ^ ((1 : ℝ) / 3) - h₀ + (b₁ - b₀) := rfl

theorem criticalJumpDepth_def :
    criticalJumpDepth g b₀ b₁ hₗ uₗ =
      sInf {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) |
        jumpRootResid g b₀ b₁ hₗ uₗ h₀ ≤ 0} := rfl

theorem branchOneDomain_def :
    branchOneDomain g b₀ b₁ hₗ uₗ =
      {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) |
        jumpRootResid g b₀ b₁ hₗ uₗ h₀ ≤ 0} := rfl

theorem branchTwoDomain_def :
    branchTwoDomain g b₀ b₁ hₗ uₗ =
      {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ) |
        let y := froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀)
        (b₁ - b₀) / h₀ ≤ (3 - Real.sqrt (1 + 8 * y)) / 2 ∧ y ≤ 1} := rfl

end

end DamBreakDefs

end Papers.arxiv_2502_08329
