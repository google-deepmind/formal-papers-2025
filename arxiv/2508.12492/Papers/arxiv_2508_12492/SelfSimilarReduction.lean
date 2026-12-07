module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.RadialNavierStokes

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Similar Reduction, Critical-Point ODEs, and Asymptotics

Formalization of Section 3 (Theorem `thm:ss`, Section 3.1 critical points, initial-data properties,
Runge–Kutta example values, and large-`y` asymptotics) of Nedeljkov and Ružičić
(`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex` lines 582–781 and 917–954):

1. **Self-similar ansatz and coupled ODE system**:
   - Similarity variable `ssSimilarityVar`, density `ssRho`, velocity `ssVelOfW`, outflow/inflow
     sign characterizations `ssVelOfW_pos_iff` and `ssVelOfW_neg_iff`, diagnostic `ssH`, coupled
     ODE residuals `ssODEMassRes` and `ssODEMomRes`, solution predicate `IsSelfSimilarODEOn`, and
     collapse initial-condition predicate `HasCollapseInitCond`.
   - Exact derivative identity `hasDerivAt_R_mul_W_mul_cube`, gravitational mass formulas
     `g_ss_formula`, `ss_gravityMass_eq_of_tendsto`, `ss_gravityMass_eq`,
     `ss_spacetime_gravityMass_eq`, spacetime residual reductions `radialMassResidual_ss`,
     `radialMomentumResidual_ss`, `radialMomentumResidual_inviscid_ss`, and the self-similar
     reduction theorem `selfSimilar_solves_radSys`.
2. **Collapse initial data, Section 3.1 critical-point ODEs, and large-`y` asymptotics**:
   - Boundary evaluation `collapseInit_spacetime_values`, initial slope sign
     `collapseInit_implies_R_deriv_neg`, and explicit Runge–Kutta example evaluation
     `example_rungeKutta_init`.
   - Inviscid isothermal and pressureless reductions `inviscid_isothermal_ss_ode`,
     `inviscid_isothermal_ss_ode_of_eulerPoisson`, `inviscid_pressureless_ss_ode`,
     `inviscid_pressureless_ss_ode_of_eulerPoisson`.
   - Exact singular isothermal sphere `exact_isothermal_sol_2_div_y_sq`, large-`y` / `t → 0⁺`
     asymptotic compatibility `tendsto_ss_at_zero_time` and `tendsto_W''_zero_atTop_of_assym_inf`,
     and the `H'` ODE identities `hasDerivAt_ssH_of_ode` and `ssH_deriv_at_zero`.

## Main declarations

- `Papers.arxiv_2508_12492.ssSimilarityVar`, `Papers.arxiv_2508_12492.ssRho`,
  `Papers.arxiv_2508_12492.ssVelOfW`, `Papers.arxiv_2508_12492.ssH`,
  `Papers.arxiv_2508_12492.IsSelfSimilarODEOn`,
  `Papers.arxiv_2508_12492.HasCollapseInitCond`,
  `Papers.arxiv_2508_12492.selfSimilar_solves_radSys`,
  `Papers.arxiv_2508_12492.collapseInit_spacetime_values`,
  `Papers.arxiv_2508_12492.collapseInit_implies_R_deriv_neg`
- `Papers.arxiv_2508_12492.inviscid_isothermal_ss_ode`,
  `Papers.arxiv_2508_12492.inviscid_pressureless_ss_ode`,
  `Papers.arxiv_2508_12492.exact_isothermal_sol_2_div_y_sq`,
  `Papers.arxiv_2508_12492.tendsto_ss_at_zero_time`,
  `Papers.arxiv_2508_12492.tendsto_W''_zero_atTop_of_assym_inf`,
  `Papers.arxiv_2508_12492.hasDerivAt_ssH_of_ode`,
  `Papers.arxiv_2508_12492.ssH_deriv_at_zero`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex`:
- Section 3: `ssSimilarityVar`, `ssRho`,
  `ssVelOfW`, `ssH`, `IsSelfSimilarODEOn`, `HasCollapseInitCond`, `hasDerivAt_R_mul_W_mul_cube`,
  `ss_gravityMass_eq`, `ss_spacetime_gravityMass_eq`, `selfSimilar_solves_radSys`,
  `collapseInit_spacetime_values`, `collapseInit_implies_R_deriv_neg`.
- Section 3.1 (`\label{ode_p}` and sonic/critical points): `inviscid_isothermal_ss_ode`,
  `inviscid_isothermal_ss_ode_of_eulerPoisson`, `inviscid_pressureless_ss_ode`,
  `inviscid_pressureless_ss_ode_of_eulerPoisson`.
- Section 3.2 (Remark on `W > -1`, singular isothermal
  sphere, Example 3.1, and `H'` equation): `ssVelOfW_pos_iff`, `exact_isothermal_sol_2_div_y_sq`,
  `tendsto_ss_at_zero_time`, `tendsto_W''_zero_atTop_of_assym_inf`, `example_rungeKutta_init`,
  `hasDerivAt_ssH_of_ode`, `ssH_deriv_at_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_12492

open Filter MeasureTheory Topology

section SelfSimilarAnsatzAndODE

/-- Similarity variable `y = r / t`. -/
def ssSimilarityVar (r t : ℝ) : ℝ := r / t

theorem ssSimilarityVar_def (r t : ℝ) : ssSimilarityVar r t = r / t := rfl

@[simp]
theorem ssSimilarityVar_zero_left (t : ℝ) : ssSimilarityVar 0 t = 0 := by
  simp [ssSimilarityVar_def]

/-- Self-similar density ansatz `ρ(r, t) = (1 / t²) R(r / t)`. -/
def ssRho (R : ℝ → ℝ) (r t : ℝ) : ℝ := (1 / t ^ 2) * R (r / t)

theorem ssRho_def (R : ℝ → ℝ) (r t : ℝ) : ssRho R r t = (1 / t ^ 2) * R (r / t) := rfl

@[simp]
theorem ssRho_const_zero (r t : ℝ) : ssRho (fun _ ↦ 0) r t = 0 := by
  simp [ssRho_def]

/-- Velocity profile `V(y) = y (W(y) + 1)` reconstructed from `W(y) = (V(y) - y) / y`. -/
def ssVelOfW (W : ℝ → ℝ) (y : ℝ) : ℝ := y * (W y + 1)

theorem ssVelOfW_def (W : ℝ → ℝ) (y : ℝ) : ssVelOfW W y = y * (W y + 1) := rfl

@[simp]
theorem ssVelOfW_zero_right (W : ℝ → ℝ) : ssVelOfW W 0 = 0 := by
  simp [ssVelOfW_def]

@[simp]
theorem ssVelOfW_neg_one (y : ℝ) : ssVelOfW (fun _ ↦ -1) y = 0 := by
  simp [ssVelOfW_def]

/-- For `y > 0`, the self-similar velocity `V(y) = y (W(y) + 1)` is positive (outflow) if and only
if `-1 < W(y)`. -/
theorem ssVelOfW_pos_iff {W : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    0 < ssVelOfW W y ↔ -1 < W y := by
  rw [ssVelOfW_def, mul_pos_iff_of_pos_left hy]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `y > 0`, the self-similar velocity `V(y) = y (W(y) + 1)` is negative (inflow) if and only
if `W(y) < -1`. -/
theorem ssVelOfW_neg_iff {W : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    ssVelOfW W y < 0 ↔ W y < -1 := by
  rw [ssVelOfW_def]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Auxiliary diagnostic function `H(y) = W'(y) y + 3 W(y) + 1`. -/
def ssH (W W' : ℝ → ℝ) (y : ℝ) : ℝ := W' y * y + 3 * W y + 1

theorem ssH_def (W W' : ℝ → ℝ) (y : ℝ) : ssH W W' y = W' y * y + 3 * W y + 1 := rfl

@[simp]
theorem ssH_const_neg_third (y : ℝ) :
    ssH (fun _ ↦ (-1 / 3 : ℝ)) (fun _ ↦ 0) y = 0 := by
  rw [ssH_def]
  ring

/-- Residual of the first self-similar ODE: `R' W y + R (W' y + 3 W + 1)`. -/
def ssODEMassRes (y r r' w w' : ℝ) : ℝ :=
  r' * w * y + r * (w' * y + 3 * w + 1)

theorem ssODEMassRes_def (y r r' w w' : ℝ) :
    ssODEMassRes y r r' w w' = r' * w * y + r * (w' * y + 3 * w + 1) := rfl

theorem ssODEMassRes_eq_zero_iff (y r r' w w' : ℝ) :
    ssODEMassRes y r r' w w' = 0 ↔ r' * w * y = -r * (w' * y + 3 * w + 1) := by
  rw [ssODEMassRes_def]
  constructor <;> intro h <;> linarith

/-- Residual of the second self-similar ODE with pressure parameter `A`. -/
def ssODEMomRes (A y r w w' w'' : ℝ) : ℝ :=
  w'' * w * y ^ 2 -
    ((1 / 2) * (w * y) ^ 2 * (w' * y + w + 1 - r) +
      (w' * y + 1) ^ 2 + 4 * w + 3 * w ^ 2 - (A / 2) * (w' * y + 3 * w + 1))

theorem ssODEMomRes_def (A y r w w' w'' : ℝ) :
    ssODEMomRes A y r w w' w'' =
      w'' * w * y ^ 2 -
        ((1 / 2) * (w * y) ^ 2 * (w' * y + w + 1 - r) +
          (w' * y + 1) ^ 2 + 4 * w + 3 * w ^ 2 - (A / 2) * (w' * y + 3 * w + 1)) :=
  rfl

theorem ssODEMomRes_eq_zero_iff (A y r w w' w'' : ℝ) :
    ssODEMomRes A y r w w' w'' = 0 ↔
      w'' * w * y ^ 2 =
        (1 / 2) * (w * y) ^ 2 * (w' * y + w + 1 - r) +
          (w' * y + 1) ^ 2 + 4 * w + 3 * w ^ 2 - (A / 2) * (w' * y + 3 * w + 1) := by
  rw [ssODEMomRes_def, sub_eq_zero]

/-- Solution predicate on `I ⊆ ℝ` for the coupled self-similar ODEs with derivatives
`(R', W', W'')` and pressure coefficient `A`. -/
def IsSelfSimilarODEOn (A : ℝ) (R R' W W' W'' : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ y ∈ I,
    HasDerivAt R (R' y) y ∧
      HasDerivAt W (W' y) y ∧
      HasDerivAt W' (W'' y) y ∧
      ssODEMassRes y (R y) (R' y) (W y) (W' y) = 0 ∧
      ssODEMomRes A y (R y) (W y) (W' y) (W'' y) = 0

theorem isSelfSimilarODEOn_def (A : ℝ) (R R' W W' W'' : ℝ → ℝ) (I : Set ℝ) :
    IsSelfSimilarODEOn A R R' W W' W'' I =
      (∀ y ∈ I,
        HasDerivAt R (R' y) y ∧
          HasDerivAt W (W' y) y ∧
          HasDerivAt W' (W'' y) y ∧
          ssODEMassRes y (R y) (R' y) (W y) (W' y) = 0 ∧
          ssODEMomRes A y (R y) (W y) (W' y) (W'' y) = 0) :=
  rfl

@[simp, grind =]
theorem isSelfSimilarODEOn_iff {A : ℝ} {R R' W W' W'' : ℝ → ℝ} {I : Set ℝ} :
    IsSelfSimilarODEOn A R R' W W' W'' I ↔
      ∀ y ∈ I,
        HasDerivAt R (R' y) y ∧
          HasDerivAt W (W' y) y ∧
          HasDerivAt W' (W'' y) y ∧
          ssODEMassRes y (R y) (R' y) (W y) (W' y) = 0 ∧
          ssODEMomRes A y (R y) (W y) (W' y) (W'' y) = 0 :=
  Iff.rfl

/-- Collapse initial conditions at `y = ε` matching shadow-wave outer-layer asymptotics. -/
def HasCollapseInitCond (R W W' : ℝ → ℝ) (eps vTilde vTilde1 d1 : ℝ) : Prop :=
  W eps = vTilde - 1 ∧
    W' eps = (vTilde1 - vTilde) / eps ∧
    R eps = d1 / eps ∧
    vTilde < 0 ∧
    vTilde1 < 0 ∧
    0 < d1

theorem hasCollapseInitCond_def (R W W' : ℝ → ℝ) (eps vTilde vTilde1 d1 : ℝ) :
    HasCollapseInitCond R W W' eps vTilde vTilde1 d1 =
      (W eps = vTilde - 1 ∧
        W' eps = (vTilde1 - vTilde) / eps ∧
        R eps = d1 / eps ∧
        vTilde < 0 ∧
        vTilde1 < 0 ∧
        0 < d1) :=
  rfl

@[simp, grind =]
theorem hasCollapseInitCond_iff {R W W' : ℝ → ℝ} {eps vTilde vTilde1 d1 : ℝ} :
    HasCollapseInitCond R W W' eps vTilde vTilde1 d1 ↔
      W eps = vTilde - 1 ∧
        W' eps = (vTilde1 - vTilde) / eps ∧
        R eps = d1 / eps ∧
        vTilde < 0 ∧
        vTilde1 < 0 ∧
        0 < d1 :=
  Iff.rfl

/-- The constant similarity profile `(R(y) = 2/3, W(y) = -1/3)` solves the self-similar ODE
system on `(0, ∞)` for every `A ∈ ℝ`. -/
theorem isSelfSimilarSol_homologous (A : ℝ) :
    IsSelfSimilarODEOn A (fun _ ↦ 2 / 3) (fun _ ↦ 0) (fun _ ↦ -1 / 3)
      (fun _ ↦ 0) (fun _ ↦ 0) (Set.Ioi 0) := by
  intro y _
  refine ⟨hasDerivAt_const y (2 / 3), hasDerivAt_const y (-1 / 3), hasDerivAt_const y 0, ?_, ?_⟩
  · rw [ssODEMassRes_def]; ring
  · rw [ssODEMomRes_def]; ring

private lemma hasDerivAt_const_div {r t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ r / τ) (-r / t ^ 2) t :=
  (((hasDerivAt_inv ht).const_mul r).congr_deriv (by ring)).congr_of_eventuallyEq
    (by filter_upwards with τ; simp [div_eq_mul_inv])

private lemma hasDerivAt_div_const (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / t) (1 / t) r := by
  simpa [div_eq_mul_inv] using (hasDerivAt_id r).div_const t

private lemma hasDerivAt_ssRho_time {R : ℝ → ℝ} {r t r' : ℝ} (ht : t ≠ 0)
    (hR : HasDerivAt R r' (r / t)) :
    HasDerivAt (fun τ ↦ ssRho R r τ) (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * r')) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 / τ ^ 2) (-2 / t ^ 3) t := by
    refine (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).congr_deriv ?_).congr_of_eventuallyEq
      (by filter_upwards with τ; simp [one_div])
    field_simp [ht]; ring
  refine ((h1.mul (hR.comp t (hasDerivAt_const_div ht))).congr_deriv ?_).congr_of_eventuallyEq
    (by filter_upwards with τ; simp [ssRho_def])
  field_simp [ht]; dsimp; ring

private lemma hasDerivAt_ssRho_radius {R : ℝ → ℝ} {r t r' : ℝ}
    (hR : HasDerivAt R r' (r / t)) :
    HasDerivAt (fun s ↦ ssRho R s t) ((1 / t ^ 3) * r') r := by
  refine (((hR.comp r (hasDerivAt_div_const r t)).const_mul (1 / t ^ 2)).congr_deriv
    ?_).congr_of_eventuallyEq (by filter_upwards with s; simp [ssRho_def])
  ring

private lemma hasDerivAt_ssVelOfW {W : ℝ → ℝ} {y w' : ℝ} (hW : HasDerivAt W w' y) :
    HasDerivAt (ssVelOfW W) (w' * y + W y + 1) y := by
  refine (((hasDerivAt_id y).mul (hW.add_const 1)).congr_deriv ?_).congr_of_eventuallyEq
    (by filter_upwards with a; simp [ssVelOfW_def])
  dsimp; ring

private lemma hasDerivAt_ssVel_time {W : ℝ → ℝ} {r t w' : ℝ} (ht : t ≠ 0)
    (hW : HasDerivAt W w' (r / t)) :
    HasDerivAt (fun τ ↦ ssVelOfW W (r / τ))
      (-((r / t) / t) * (w' * (r / t) + W (r / t) + 1)) t := by
  refine ((hasDerivAt_ssVelOfW hW).comp t (hasDerivAt_const_div ht)).congr_deriv ?_
  field_simp [ht]

private lemma hasDerivAt_ssVel_radius {W : ℝ → ℝ} {r t w' : ℝ}
    (hW : HasDerivAt W w' (r / t)) :
    HasDerivAt (fun s ↦ ssVelOfW W (s / t))
      ((1 / t) * (w' * (r / t) + W (r / t) + 1)) r := by
  refine ((hasDerivAt_ssVelOfW hW).comp r (hasDerivAt_div_const r t)).congr_deriv ?_
  ring

private lemma hasDerivAt_ssVel_deriv_radius {W W' W'' : ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t)
    (hW : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt W (W' y) y)
    (hW' : HasDerivAt W' (W'' (r / t)) (r / t)) :
    HasDerivAt (fun s ↦ deriv (fun ξ ↦ ssVelOfW W (ξ / t)) s)
      ((1 / t ^ 2) * (W'' (r / t) * (r / t) + 2 * W' (r / t))) r := by
  have hev : (fun s ↦ deriv (fun ξ ↦ ssVelOfW W (ξ / t)) s) =ᶠ[𝓝 r]
      fun s ↦ (1 / t) * (W' (s / t) * (s / t) + W (s / t) + 1) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    exact (hasDerivAt_ssVel_radius (hW (s / t) (div_pos hs ht))).deriv
  have hdiv := hasDerivAt_div_const r t
  have hprod := (hW'.comp r hdiv).mul hdiv
  have hW_r := (hW (r / t) (div_pos hr ht)).comp r hdiv
  refine ((((hprod.add hW_r).add_const 1).const_mul (1 / t)).congr_of_eventuallyEq hev).congr_deriv
    ?_
  dsimp; ring

/-- Along solutions of the first self-similar ODE, `(R(y) W(y) y³)' = -R(y) y²`. -/
theorem hasDerivAt_R_mul_W_mul_cube {R W : ℝ → ℝ} {y r' w' : ℝ}
    (hR : HasDerivAt R r' y) (hW : HasDerivAt W w' y)
    (hODE1 : ssODEMassRes y (R y) r' (W y) w' = 0) :
    HasDerivAt (fun a ↦ R a * W a * a ^ 3) (-(R y * y ^ 2)) y := by
  have hRW : HasDerivAt (fun a ↦ R a * W a) (r' * W y + R y * w') y := hR.mul hW
  have hcube : HasDerivAt (fun a : ℝ ↦ a ^ 3) (3 * y ^ 2) y := by
    simpa using hasDerivAt_pow 3 y
  refine (hRW.mul hcube).congr_deriv ?_
  rw [ssODEMassRes_def] at hODE1
  linear_combination y ^ 2 * hODE1

/-- General-endpoint gravitational mass formula along solutions of the first self-similar ODE:
`∫ a in c..y, R(a) a² = R(c) W(c) c³ - R(y) W(y) y³`. -/
theorem g_ss_formula {R R' W W' : ℝ → ℝ} {c y : ℝ}
    (hODE1 : ∀ a ∈ Set.uIcc c y,
      HasDerivAt R (R' a) a ∧ HasDerivAt W (W' a) a ∧
        ssODEMassRes a (R a) (R' a) (W a) (W' a) = 0)
    (hint : IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume c y) :
    ∫ a in c..y, R a * a ^ 2 = R c * W c * c ^ 3 - R y * W y * y ^ 3 := by
  have hF : ∀ a ∈ Set.uIcc c y,
      HasDerivAt (fun x ↦ R x * W x * x ^ 3) (-(R a * a ^ 2)) a := by
    intro a ha
    obtain ⟨hR, hW, hmass⟩ := hODE1 a ha
    exact hasDerivAt_R_mul_W_mul_cube hR hW hmass
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint.neg
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Self-similar gravitational mass integral with right-hand boundary limit `L` at `0⁺`. -/
theorem ss_gravityMass_eq_of_tendsto {R R' W W' : ℝ → ℝ} {y L : ℝ} (hy : 0 < y)
    (hODE1 : ∀ a ∈ Set.Ioc 0 y,
      HasDerivAt R (R' a) a ∧ HasDerivAt W (W' a) a ∧
        ssODEMassRes a (R a) (R' a) (W a) (W' a) = 0)
    (hint : IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 y)
    (hlim : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[>] 0) (𝓝 L)) :
    ∫ a in (0 : ℝ)..y, R a * a ^ 2 = L - R y * W y * y ^ 3 := by
  have hF : ∀ a ∈ Set.Ioo 0 y,
      HasDerivAt (fun x ↦ R x * W x * x ^ 3) (-(R a * a ^ 2)) a := by
    intro a ha
    obtain ⟨hR, hW, hmass⟩ := hODE1 a ⟨ha.1, ha.2.le⟩
    exact hasDerivAt_R_mul_W_mul_cube hR hW hmass
  have htop : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[<] y) (𝓝 (R y * W y * y ^ 3)) := by
    obtain ⟨hRy, hWy, hmassy⟩ := hODE1 y ⟨hy, le_rfl⟩
    exact (hasDerivAt_R_mul_W_mul_cube hRy hWy hmassy).continuousAt.continuousWithinAt
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy hF hint.neg hlim htop
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Self-similar gravitational mass integral with vanishing boundary limit at `0⁺`:
`∫ a in 0..y, R(a) a² = -R(y) W(y) y³`. -/
theorem ss_gravityMass_eq {R R' W W' : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hODE1 : ∀ a ∈ Set.Ioc 0 y,
      HasDerivAt R (R' a) a ∧ HasDerivAt W (W' a) a ∧
        ssODEMassRes a (R a) (R' a) (W a) (W' a) = 0)
    (hint : IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 y)
    (hlim : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[>] 0) (𝓝 0)) :
    ∫ a in (0 : ℝ)..y, R a * a ^ 2 = -R y * W y * y ^ 3 := by
  have h := ss_gravityMass_eq_of_tendsto hy hODE1 hint hlim
  linarith

/-- Spacetime cumulative gravitational mass for the self-similar density `ssRho R` at `r > 0`,
`t > 0`: `gravityMass (ssRho R) r t = -t * R(r / t) * W(r / t) * (r / t)³`. -/
theorem ss_spacetime_gravityMass_eq {R R' W W' : ℝ → ℝ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hODE1 : ∀ a ∈ Set.Ioc 0 (r / t),
      HasDerivAt R (R' a) a ∧ HasDerivAt W (W' a) a ∧
        ssODEMassRes a (R a) (R' a) (W a) (W' a) = 0)
    (hint : IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 (r / t))
    (hlim : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[>] 0) (𝓝 0)) :
    gravityMass (ssRho R) r t = -t * R (r / t) * W (r / t) * (r / t) ^ 3 := by
  rw [gravityMass_def]
  have heq : (fun s : ℝ ↦ s ^ 2 * ssRho R s t) = fun s ↦ R (s / t) * (s / t) ^ 2 := by
    ext s
    rw [ssRho_def]
    field_simp [ht.ne']
  rw [heq, intervalIntegral.integral_comp_div (f := fun a ↦ R a * a ^ 2) ht.ne', zero_div,
    smul_eq_mul, ss_gravityMass_eq (div_pos hr ht) hODE1 hint hlim]
  ring

private lemma intervalIntegrable_ssRho_mul_sq {R : ℝ → ℝ} {r t : ℝ} (ht : t ≠ 0)
    (hint : IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 (r / t)) :
    IntervalIntegrable (fun s ↦ s ^ 2 * ssRho R s t) MeasureTheory.volume 0 r := by
  have hcomp := hint.comp_mul_right (c := t⁻¹)
  simp only [div_inv_eq_mul, zero_mul, div_mul_cancel₀ _ ht] at hcomp
  have heq : (fun s : ℝ ↦ R (s * t⁻¹) * (s * t⁻¹) ^ 2) = fun s ↦ s ^ 2 * ssRho R s t := by
    ext s
    rw [ssRho_def, ← div_eq_mul_inv]
    field_simp [ht]
  rwa [heq] at hcomp

private lemma intervalIntegrable_ss_of_spacetime {R : ℝ → ℝ} {r t : ℝ} (ht : t ≠ 0)
    (hint : IntervalIntegrable (fun s ↦ s ^ 2 * ssRho R s t) MeasureTheory.volume 0 r) :
    IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 (r / t) := by
  have hcomp := hint.comp_mul_right (c := t)
  simp only [zero_div] at hcomp
  have heq : (fun a : ℝ ↦ (a * t) ^ 2 * ssRho R (a * t) t) = fun a ↦ R a * a ^ 2 := by
    ext a
    rw [ssRho_def, mul_div_cancel_right₀ a ht]
    field_simp [ht]
  rwa [heq] at hcomp

/-- Exact self-similar reduction of the radial mass conservation residual at `r ≠ 0`, `t ≠ 0`
for `ρ(r, t) = ssRho R r t` and `u(r, t) = ssVelOfW W (r / t)`. -/
theorem radialMassResidual_ss {R W : ℝ → ℝ} {r t r' w' : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) :
    radialNSPMassRes r (ssRho R r t) (ssVelOfW W (r / t))
        (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * r')) ((1 / t ^ 3) * r')
        ((1 / t) * (w' * (r / t) + W (r / t) + 1)) =
      (1 / t ^ 3) * ssODEMassRes (r / t) (R (r / t)) r' (W (r / t)) w' := by
  rw [radialNSPMassRes_def, ssRho_def, ssVelOfW_def, ssODEMassRes_def]
  field_simp [hr, ht]
  ring

/-- Exact self-similar reduction of the viscous radial Navier–Stokes–Poisson momentum residual
(`cVisc = 2`, `g = -t * R(y) * W(y) * y³`, `y = r / t`) at `r ≠ 0`, `t ≠ 0`. -/
theorem radialMomentumResidual_ss {A : ℝ} {R W : ℝ → ℝ} {r t r' w' w'' : ℝ}
    (hr : r ≠ 0) (ht : t ≠ 0) :
    W (r / t) * (r / t) * t ^ 3 *
        radialNSPMomRes A 2 t r (ssRho R r t) (ssVelOfW W (r / t))
          (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * r')) ((1 / t ^ 3) * r')
          (-((r / t) / t) * (w' * (r / t) + W (r / t) + 1))
          ((1 / t) * (w' * (r / t) + W (r / t) + 1))
          ((1 / t ^ 2) * (w'' * (r / t) + 2 * w'))
          (-t * R (r / t) * W (r / t) * (r / t) ^ 3) =
      W (r / t) * (r / t) * t ^ 3 * ssVelOfW W (r / t) *
          radialNSPMassRes r (ssRho R r t) (ssVelOfW W (r / t))
            (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * r')) ((1 / t ^ 3) * r')
            ((1 / t) * (w' * (r / t) + W (r / t) + 1)) +
        (A - 2 * (w' * (r / t) + W (r / t) + 1)) *
          ssODEMassRes (r / t) (R (r / t)) r' (W (r / t)) w' -
        2 * R (r / t) * ssODEMomRes A (r / t) (R (r / t)) (W (r / t)) w' w'' := by
  rw [radialNSPMomRes_def, radialNSPMassRes_def, ssRho_def, ssVelOfW_def, ssODEMassRes_def,
    ssODEMomRes_def]
  field_simp [hr, ht]
  ring

/-- Exact self-similar reduction of the inviscid radial Euler–Poisson momentum residual
(`cVisc = 0`, `g = -t * R(y) * W(y) * y³`, `y = r / t`) at `r ≠ 0`, `t ≠ 0`. -/
theorem radialMomentumResidual_inviscid_ss {A : ℝ} {R W : ℝ → ℝ} {r t r' w' urr : ℝ}
    (hr : r ≠ 0) (ht : t ≠ 0) :
    t ^ 3 *
        radialNSPMomRes A 0 t r (ssRho R r t) (ssVelOfW W (r / t))
          (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * r')) ((1 / t ^ 3) * r')
          (-((r / t) / t) * (w' * (r / t) + W (r / t) + 1))
          ((1 / t) * (w' * (r / t) + W (r / t) + 1))
          urr (-t * R (r / t) * W (r / t) * (r / t) ^ 3) =
      t ^ 3 * ssVelOfW W (r / t) *
          radialNSPMassRes r (ssRho R r t) (ssVelOfW W (r / t))
            (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * r')) ((1 / t ^ 3) * r')
            ((1 / t) * (w' * (r / t) + W (r / t) + 1)) +
        A * r' +
        R (r / t) * W (r / t) * (r / t) * (w' * (r / t) + W (r / t) + 1 - R (r / t)) := by
  rw [radialNSPMomRes_def, radialNSPMassRes_def, ssRho_def, ssVelOfW_def]
  field_simp [hr, ht]
  ring

/-- Self-similar reduction theorem: any solution `(R, W)` to the self-similar ODEs on `(0, ∞)`
with `W(y) ≠ 0`, `R(a) a²` interval integrable on `0..y`, `R(a) W(a) a³ → 0` as `a → 0⁺`, and
`A ∈ {0, 1}` defines a classical solution `(ssRho R, fun r t ↦ ssVelOfW W (r / t))` of `radSys_A`
on `{ (r, t) | 0 < r ∧ 0 < t }`. -/
theorem selfSimilar_solves_radSys {A : ℝ} {R R' W W' W'' : ℝ → ℝ}
    (hA : A = 0 ∨ A = 1) (hODE : IsSelfSimilarODEOn A R R' W W' W'' (Set.Ioi 0))
    (hWne : ∀ y ∈ Set.Ioi (0 : ℝ), W y ≠ 0)
    (hint : ∀ y ∈ Set.Ioi (0 : ℝ),
      IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 y)
    (hlim : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[>] 0) (𝓝 0)) :
    radSys_A A (ssRho R) (fun r t ↦ ssVelOfW W (r / t)) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  refine ⟨hA, ?_⟩
  rintro ⟨r, t⟩ ⟨hr, ht⟩
  have hy : 0 < r / t := div_pos hr ht
  obtain ⟨hR, hW, hW', hmassODE, hmomODE⟩ := hODE (r / t) hy
  have hW_on : ∀ a ∈ Set.Ioi (0 : ℝ), HasDerivAt W (W' a) a := fun a ha ↦ (hODE a ha).2.1
  have hODE1 : ∀ a ∈ Set.Ioc 0 (r / t),
      HasDerivAt R (R' a) a ∧ HasDerivAt W (W' a) a ∧
        ssODEMassRes a (R a) (R' a) (W a) (W' a) = 0 := fun a ha ↦
    ⟨(hODE a ha.1).1, (hODE a ha.1).2.1, (hODE a ha.1).2.2.2.1⟩
  have hg : gravityMass (ssRho R) r t = -t * R (r / t) * W (r / t) * (r / t) ^ 3 :=
    ss_spacetime_gravityMass_eq hr ht hODE1 (hint (r / t) hy) hlim
  have hmass_eq : radialNSPMassRes r (ssRho R r t) (ssVelOfW W (r / t))
      (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t))) ((1 / t ^ 3) * R' (r / t))
      ((1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1)) = 0 := by
    rw [radialMassResidual_ss hr.ne' ht.ne', hmassODE, mul_zero]
  have hmom_eq : radialNSPMomRes A 2 t r (ssRho R r t) (ssVelOfW W (r / t))
      (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t))) ((1 / t ^ 3) * R' (r / t))
      (-((r / t) / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
      ((1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
      ((1 / t ^ 2) * (W'' (r / t) * (r / t) + 2 * W' (r / t)))
      (gravityMass (ssRho R) r t) = 0 := by
    have hid := radialMomentumResidual_ss (A := A) (R := R) (W := W)
      (r' := R' (r / t)) (w' := W' (r / t)) (w'' := W'' (r / t)) hr.ne' ht.ne'
    rw [hmass_eq, hmassODE, hmomODE, ← hg] at hid
    simp only [mul_zero, add_zero, sub_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left
      (mul_ne_zero (mul_ne_zero (hWne (r / t) hy) hy.ne') (pow_ne_zero 3 ht.ne'))
  exact ⟨-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t)), (1 / t ^ 3) * R' (r / t),
    -((r / t) / t) * (W' (r / t) * (r / t) + W (r / t) + 1),
    (1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1),
    (1 / t ^ 2) * (W'' (r / t) * (r / t) + 2 * W' (r / t)),
    hasDerivAt_ssRho_time ht.ne' hR, hasDerivAt_ssRho_radius hR,
    hasDerivAt_ssVel_time ht.ne' hW, hasDerivAt_ssVel_radius hW,
    hasDerivAt_ssVel_deriv_radius hr ht hW_on hW',
    intervalIntegrable_ssRho_mul_sq ht.ne' (hint (r / t) hy), hmass_eq, hmom_eq⟩

/-- Spacetime values at `r = ε t` corresponding to `HasCollapseInitCond`:
`u(ε t, t) = vTilde * ε`, `∂_r u(ε t, t) = vTilde1 / t`, and `ρ(ε t, t) = d1 / (t² * ε)`. -/
theorem collapseInit_spacetime_values {R W W' : ℝ → ℝ} {eps t vTilde vTilde1 d1 : ℝ}
    (hinit : HasCollapseInitCond R W W' eps vTilde vTilde1 d1) (heps : 0 < eps) (ht : 0 < t)
    (hW : HasDerivAt W (W' eps) eps) :
    ssVelOfW W ((eps * t) / t) = vTilde * eps ∧
      HasDerivAt (fun s ↦ ssVelOfW W (s / t)) (vTilde1 / t) (eps * t) ∧
      ssRho R (eps * t) t = d1 / (t ^ 2 * eps) := by
  rcases hinit with ⟨hWval, hW'val, hRval, _, _, _⟩
  have hdiv : (eps * t) / t = eps := mul_div_cancel_right₀ eps ht.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiv, ssVelOfW_def, hWval]; ring
  · have hW' : HasDerivAt W (W' ((eps * t) / t)) ((eps * t) / t) := by rwa [hdiv]
    refine (hasDerivAt_ssVel_radius hW').congr_deriv ?_
    rw [hdiv, hWval, hW'val]
    field_simp [heps.ne', ht.ne']; ring
  · rw [ssRho_def, hdiv, hRval]
    field_simp [heps.ne', ht.ne']

/-- Under collapse initial data at `ε > 0`, the self-similar mass conservation ODE yields
an explicit negative initial density slope `R'(ε) < 0`. -/
theorem collapseInit_implies_R_deriv_neg {R W W' : ℝ → ℝ} {eps vTilde vTilde1 d1 r' : ℝ}
    (hinit : HasCollapseInitCond R W W' eps vTilde vTilde1 d1) (heps : 0 < eps)
    (hmass : ssODEMassRes eps (R eps) r' (W eps) (W' eps) = 0) :
    r' = -(d1 / eps) * (vTilde1 + 2 * (vTilde - 1)) / ((vTilde - 1) * eps) ∧ r' < 0 := by
  rcases hinit with ⟨hWval, hW'val, hRval, hv, hv1, hd1⟩
  have hdenom_neg : (vTilde - 1) * eps < 0 := mul_neg_of_neg_of_pos (by linarith) heps
  rw [ssODEMassRes_def, hWval, hW'val, hRval] at hmass
  have hr' : r' = -(d1 / eps) * (vTilde1 + 2 * (vTilde - 1)) / ((vTilde - 1) * eps) := by
    apply eq_div_of_mul_eq hdenom_neg.ne
    have hmul : r' * ((vTilde - 1) * eps) + (d1 / eps) * (vTilde1 + 2 * (vTilde - 1)) = 0 := by
      calc
        r' * ((vTilde - 1) * eps) + (d1 / eps) * (vTilde1 + 2 * (vTilde - 1))
            = r' * (vTilde - 1) * eps +
                (d1 / eps) * (((vTilde1 - vTilde) / eps) * eps + 3 * (vTilde - 1) + 1) := by
              field_simp [heps.ne']; ring
        _ = 0 := hmass
    linarith
  refine ⟨hr', hr' ▸ div_neg_of_pos_of_neg ?_ hdenom_neg⟩
  have hd1_eps : 0 < d1 / eps := div_pos hd1 heps
  have hsum_neg : vTilde1 + 2 * (vTilde - 1) < 0 := by linarith
  nlinarith

/-- Verification of the Runge–Kutta initial data example (`ε = 0.01`, `W(ε) = -5`,
`W'(ε) = -100`, `R(ε) = 500`, `A = 0`): it satisfies `HasCollapseInitCond` with `vTilde = -4`,
`vTilde1 = -5`, `d1 = 5`, yields `R'(0.01) = -150000 < 0` and `W''(0.01) = -108737.5 < 0`, and has
`-2 W(0.01) - R(0.01) = -490 < 0`. -/
theorem example_rungeKutta_init {R W W' : ℝ → ℝ} {r' w'' : ℝ}
    (hW : W 0.01 = -5) (hW' : W' 0.01 = -100) (hR : R 0.01 = 500)
    (hmass : ssODEMassRes 0.01 (R 0.01) r' (W 0.01) (W' 0.01) = 0)
    (hmom : ssODEMomRes 0 0.01 (R 0.01) (W 0.01) (W' 0.01) w'' = 0) :
    HasCollapseInitCond R W W' 0.01 (-4) (-5) 5 ∧
      r' = -150000 ∧ w'' = -108737.5 ∧ -2 * W 0.01 - R 0.01 = -490 := by
  rw [ssODEMassRes_def, hW, hW', hR] at hmass
  rw [ssODEMomRes_def, hW, hW', hR] at hmom
  ring_nf at hmass hmom
  rw [hasCollapseInitCond_iff, hW, hW', hR]
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by linarith, by linarith, by norm_num⟩

private lemma inviscid_ss_ode_core {A : ℝ} {R R' W W' : ℝ → ℝ} {r t urr : ℝ}
    (hr : 0 < r) (ht : 0 < t)
    (hR : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt R (R' a) a)
    (hW : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt W (W' a) a)
    (hint : IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 (r / t))
    (hlim : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[>] 0) (𝓝 0))
    (hmass : ∀ s ∈ Set.Ioc 0 r,
      radialNSPMassRes s (ssRho R s t) (ssVelOfW W (s / t))
        (-(1 / t ^ 3) * (2 * R (s / t) + (s / t) * R' (s / t))) ((1 / t ^ 3) * R' (s / t))
        ((1 / t) * (W' (s / t) * (s / t) + W (s / t) + 1)) = 0)
    (hmom : radialNSPMomRes A 0 t r (ssRho R r t) (ssVelOfW W (r / t))
      (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t))) ((1 / t ^ 3) * R' (r / t))
      (-((r / t) / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
      ((1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
      urr (gravityMass (ssRho R) r t) = 0) :
    R (r / t) * W' (r / t) * (r / t) =
        -R' (r / t) * W (r / t) * (r / t) - R (r / t) * (3 * W (r / t) + 1) ∧
      A * R' (r / t) +
        R (r / t) * W (r / t) * (r / t) *
          (W' (r / t) * (r / t) + W (r / t) + 1 - R (r / t)) = 0 := by
  have hODE1 : ∀ a ∈ Set.Ioc 0 (r / t),
      HasDerivAt R (R' a) a ∧ HasDerivAt W (W' a) a ∧
        ssODEMassRes a (R a) (R' a) (W a) (W' a) = 0 := by
    intro a ha
    refine ⟨hR a ha, hW a ha, ?_⟩
    have hs_pos : 0 < a * t := mul_pos ha.1 ht
    have hs_le : a * t ≤ r := (mul_le_mul_of_nonneg_right ha.2 ht.le).trans_eq
      (div_mul_cancel₀ r ht.ne')
    have hm := hmass (a * t) ⟨hs_pos, hs_le⟩
    rw [radialMassResidual_ss hs_pos.ne' ht.ne', mul_div_cancel_right₀ a ht.ne'] at hm
    exact (mul_eq_zero.mp hm).resolve_left (one_div_ne_zero (pow_ne_zero 3 ht.ne'))
  have hg : gravityMass (ssRho R) r t = -t * R (r / t) * W (r / t) * (r / t) ^ 3 :=
    ss_spacetime_gravityMass_eq hr ht hODE1 hint hlim
  have hmass_y : ssODEMassRes (r / t) (R (r / t)) (R' (r / t)) (W (r / t)) (W' (r / t)) = 0 :=
    (hODE1 (r / t) ⟨div_pos hr ht, le_rfl⟩).2.2
  have heq1 : R (r / t) * W' (r / t) * (r / t) =
      -R' (r / t) * W (r / t) * (r / t) - R (r / t) * (3 * W (r / t) + 1) := by
    rw [ssODEMassRes_def] at hmass_y; linarith
  have hmom_red := radialMomentumResidual_inviscid_ss (A := A) (R := R) (W := W)
    (r' := R' (r / t)) (w' := W' (r / t)) (urr := urr) hr.ne' ht.ne'
  rw [← hg, hmom, hmass r ⟨hr, le_rfl⟩] at hmom_red
  exact ⟨heq1, by linear_combination -hmom_red⟩

private lemma inviscid_ss_ode_extract_eulerPoisson {A : ℝ} {R R' W W' : ℝ → ℝ}
    {S : Set (ℝ × ℝ)} {r t : ℝ}
    (hsol : IsRadialNSPSolOn A 0 (ssRho R) (fun r t ↦ ssVelOfW W (r / t)) S)
    (hr : 0 < r) (ht : 0 < t) (hS : ∀ s ∈ Set.Ioc 0 r, (s, t) ∈ S)
    (hR : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt R (R' a) a)
    (hW : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt W (W' a) a) :
    ∃ urr : ℝ,
      IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 (r / t) ∧
      (∀ s ∈ Set.Ioc 0 r,
        radialNSPMassRes s (ssRho R s t) (ssVelOfW W (s / t))
          (-(1 / t ^ 3) * (2 * R (s / t) + (s / t) * R' (s / t))) ((1 / t ^ 3) * R' (s / t))
          ((1 / t) * (W' (s / t) * (s / t) + W (s / t) + 1)) = 0) ∧
      radialNSPMomRes A 0 t r (ssRho R r t) (ssVelOfW W (r / t))
        (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t))) ((1 / t ^ 3) * R' (r / t))
        (-((r / t) / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
        ((1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
        urr (gravityMass (ssRho R) r t) = 0 := by
  have hr_mem : r / t ∈ Set.Ioc 0 (r / t) := ⟨div_pos hr ht, le_rfl⟩
  obtain ⟨ρt, ρr, ut, ur, urr, hρt, hρr, hut, hur, _, hint_r, _, hmom⟩ :=
    hsol (r, t) (hS r ⟨hr, le_rfl⟩)
  rw [hρt.unique (hasDerivAt_ssRho_time ht.ne' (hR _ hr_mem)),
    hρr.unique (hasDerivAt_ssRho_radius (hR _ hr_mem)),
    hut.unique (hasDerivAt_ssVel_time ht.ne' (hW _ hr_mem)),
    hur.unique (hasDerivAt_ssVel_radius (hW _ hr_mem))] at hmom
  refine ⟨urr, intervalIntegrable_ss_of_spacetime ht.ne' hint_r, ?_, hmom⟩
  intro s hs
  have ha_mem : s / t ∈ Set.Ioc 0 (r / t) :=
    ⟨div_pos hs.1 ht, div_le_div_of_nonneg_right hs.2 ht.le⟩
  obtain ⟨ρt', ρr', _, ur', _, hρt', hρr', _, hur', _, _, hm, _⟩ := hsol (s, t) (hS s hs)
  rw [hρt'.unique (hasDerivAt_ssRho_time ht.ne' (hR _ ha_mem)),
    hρr'.unique (hasDerivAt_ssRho_radius (hR _ ha_mem)),
    hur'.unique (hasDerivAt_ssVel_radius (hW _ ha_mem))] at hm
  exact hm

/-- Inviscid isothermal (`cVisc = 0`, `A = 1`) self-similar reduction: vanishing radial mass
and momentum residuals for `(ssRho R, fun r t ↦ ssVelOfW W (r / t))` yield the inviscid ODE
system and, away from the sonic point `1 - (W(y) y)² = 0`, the explicit slope formula
`R'(y) = R(y) W(y) y (R(y) + 2 W(y)) / (1 - (W(y) y)²)`. -/
theorem inviscid_isothermal_ss_ode {R R' W W' : ℝ → ℝ} {r t urr : ℝ}
    (hr : 0 < r) (ht : 0 < t)
    (hR : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt R (R' a) a)
    (hW : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt W (W' a) a)
    (hint : IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 (r / t))
    (hlim : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[>] 0) (𝓝 0))
    (hmass : ∀ s ∈ Set.Ioc 0 r,
      radialNSPMassRes s (ssRho R s t) (ssVelOfW W (s / t))
        (-(1 / t ^ 3) * (2 * R (s / t) + (s / t) * R' (s / t))) ((1 / t ^ 3) * R' (s / t))
        ((1 / t) * (W' (s / t) * (s / t) + W (s / t) + 1)) = 0)
    (hmom : radialNSPMomRes 1 0 t r (ssRho R r t) (ssVelOfW W (r / t))
      (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t))) ((1 / t ^ 3) * R' (r / t))
      (-((r / t) / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
      ((1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
      urr (gravityMass (ssRho R) r t) = 0) :
    let y := r / t
    R y * W' y * y = -R' y * W y * y - R y * (3 * W y + 1) ∧
      R' y = -R y * W y * y * (W' y * y + W y + 1) + R y ^ 2 * W y * y ∧
      (1 - (W y * y) ^ 2 ≠ 0 →
        R' y = R y * W y * y * (R y + 2 * W y) / (1 - (W y * y) ^ 2)) := by
  obtain ⟨heq1, hcore⟩ := inviscid_ss_ode_core hr ht hR hW hint hlim hmass hmom
  have heq2 : R' (r / t) =
      -R (r / t) * W (r / t) * (r / t) * (W' (r / t) * (r / t) + W (r / t) + 1) +
        R (r / t) ^ 2 * W (r / t) * (r / t) := by
    linear_combination hcore
  refine ⟨heq1, heq2, fun hsonic ↦ ?_⟩
  apply eq_div_of_mul_eq hsonic
  linear_combination (1 : ℝ) * heq2 - (W (r / t) * (r / t)) * heq1

/-- Specialization of `inviscid_isothermal_ss_ode` from an `eulerPoisson_A 1` solution on `S`
containing `Set.Ioc 0 r × {t}`. -/
theorem inviscid_isothermal_ss_ode_of_eulerPoisson {R R' W W' : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {r t : ℝ} (hsol : eulerPoisson_A 1 (ssRho R) (fun r t ↦ ssVelOfW W (r / t)) S)
    (hr : 0 < r) (ht : 0 < t) (hS : ∀ s ∈ Set.Ioc 0 r, (s, t) ∈ S)
    (hR : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt R (R' a) a)
    (hW : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt W (W' a) a)
    (hlim : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[>] 0) (𝓝 0)) :
    let y := r / t
    R y * W' y * y = -R' y * W y * y - R y * (3 * W y + 1) ∧
      R' y = -R y * W y * y * (W' y * y + W y + 1) + R y ^ 2 * W y * y ∧
      (1 - (W y * y) ^ 2 ≠ 0 →
        R' y = R y * W y * y * (R y + 2 * W y) / (1 - (W y * y) ^ 2)) := by
  obtain ⟨_, hint_ss, hmass, hmom⟩ :=
    inviscid_ss_ode_extract_eulerPoisson hsol.2 hr ht hS hR hW
  exact inviscid_isothermal_ss_ode hr ht hR hW hint_ss hlim hmass hmom

/-- Inviscid pressureless (`cVisc = 0`, `A = 0`) self-similar reduction: vanishing radial mass
and momentum residuals for `(ssRho R, fun r t ↦ ssVelOfW W (r / t))` yield the pressureless
equation `R(y) W(y) y (W'(y) y + W(y) + 1 - R(y)) = 0` and, where `W(y) ≠ 0`,
`R'(y) = -R(y) (R(y) + 2 W(y)) / (W(y) y)`. -/
theorem inviscid_pressureless_ss_ode {R R' W W' : ℝ → ℝ} {r t urr : ℝ}
    (hr : 0 < r) (ht : 0 < t)
    (hR : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt R (R' a) a)
    (hW : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt W (W' a) a)
    (hint : IntervalIntegrable (fun a ↦ R a * a ^ 2) MeasureTheory.volume 0 (r / t))
    (hlim : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[>] 0) (𝓝 0))
    (hmass : ∀ s ∈ Set.Ioc 0 r,
      radialNSPMassRes s (ssRho R s t) (ssVelOfW W (s / t))
        (-(1 / t ^ 3) * (2 * R (s / t) + (s / t) * R' (s / t))) ((1 / t ^ 3) * R' (s / t))
        ((1 / t) * (W' (s / t) * (s / t) + W (s / t) + 1)) = 0)
    (hmom : radialNSPMomRes 0 0 t r (ssRho R r t) (ssVelOfW W (r / t))
      (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t))) ((1 / t ^ 3) * R' (r / t))
      (-((r / t) / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
      ((1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
      urr (gravityMass (ssRho R) r t) = 0) :
    let y := r / t
    R y * W' y * y = -R' y * W y * y - R y * (3 * W y + 1) ∧
      R y * W y * y * (W' y * y + W y + 1 - R y) = 0 ∧
      (W y ≠ 0 → R' y = -R y * (R y + 2 * W y) / (W y * y)) := by
  obtain ⟨heq1, hcore⟩ := inviscid_ss_ode_core hr ht hR hW hint hlim hmass hmom
  rw [zero_mul, zero_add] at hcore
  refine ⟨heq1, hcore, fun hWy ↦ ?_⟩
  have hy_pos : 0 < r / t := div_pos hr ht
  apply eq_div_of_mul_eq (mul_ne_zero hWy hy_pos.ne')
  by_cases hRy : R (r / t) = 0
  · rw [hRy] at heq1 ⊢
    simp only [zero_mul] at heq1
    have hmul0 : R' (r / t) * (W (r / t) * (r / t)) = 0 := by linarith
    simp [hmul0]
  · have heq2' : W' (r / t) * (r / t) + W (r / t) + 1 - R (r / t) = 0 :=
      (mul_eq_zero.mp hcore).resolve_left (mul_ne_zero (mul_ne_zero hRy hWy) hy_pos.ne')
    linear_combination heq1 - R (r / t) * heq2'

/-- Specialization of `inviscid_pressureless_ss_ode` from an `eulerPoisson_A 0` solution on `S`
containing `Set.Ioc 0 r × {t}`. -/
theorem inviscid_pressureless_ss_ode_of_eulerPoisson {R R' W W' : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {r t : ℝ} (hsol : eulerPoisson_A 0 (ssRho R) (fun r t ↦ ssVelOfW W (r / t)) S)
    (hr : 0 < r) (ht : 0 < t) (hS : ∀ s ∈ Set.Ioc 0 r, (s, t) ∈ S)
    (hR : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt R (R' a) a)
    (hW : ∀ a ∈ Set.Ioc 0 (r / t), HasDerivAt W (W' a) a)
    (hlim : Tendsto (fun a ↦ R a * W a * a ^ 3) (𝓝[>] 0) (𝓝 0)) :
    let y := r / t
    R y * W' y * y = -R' y * W y * y - R y * (3 * W y + 1) ∧
      R y * W y * y * (W' y * y + W y + 1 - R y) = 0 ∧
      (W y ≠ 0 → R' y = -R y * (R y + 2 * W y) / (W y * y)) := by
  obtain ⟨_, hint_ss, hmass, hmom⟩ :=
    inviscid_ss_ode_extract_eulerPoisson hsol.2 hr ht hS hR hW
  exact inviscid_pressureless_ss_ode hr ht hR hW hint_ss hlim hmass hmom

/-- The singular isothermal sphere `(R(y) = 2 / y², W(y) = -1)` solves `IsSelfSimilarODEOn 1`
on `(0, ∞)` and fails `IsSelfSimilarODEOn 0` on `(0, ∞)`. -/
theorem exact_isothermal_sol_2_div_y_sq :
    IsSelfSimilarODEOn 1 (fun y ↦ 2 / y ^ 2) (fun y ↦ -4 / y ^ 3) (fun _ ↦ -1)
        (fun _ ↦ 0) (fun _ ↦ 0) (Set.Ioi 0) ∧
      ¬ IsSelfSimilarODEOn 0 (fun y ↦ 2 / y ^ 2) (fun y ↦ -4 / y ^ 3) (fun _ ↦ -1)
        (fun _ ↦ 0) (fun _ ↦ 0) (Set.Ioi 0) := by
  constructor
  · intro y (hy : 0 < y)
    have hy_ne : y ≠ 0 := hy.ne'
    have hR : HasDerivAt (fun a : ℝ ↦ 2 / a ^ 2) (-4 / y ^ 3) y := by
      have hfun : (fun a : ℝ ↦ 2 / a ^ 2) = fun a ↦ (2 : ℝ) * (a ^ 2)⁻¹ := by
        ext a; rw [div_eq_mul_inv]
      rw [hfun]
      refine (((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy_ne)).const_mul (2 : ℝ)).congr_deriv ?_
      field_simp [hy_ne]
      ring
    refine ⟨hR, hasDerivAt_const y (-1), hasDerivAt_const y 0, ?_, ?_⟩
    · rw [ssODEMassRes_def]; field_simp [hy_ne]; ring
    · rw [ssODEMomRes_def]; field_simp [hy_ne]; ring
  · intro h0
    obtain ⟨_, _, _, _, hmom⟩ := h0 1 zero_lt_one
    rw [ssODEMomRes_def] at hmom
    norm_num at hmom

/-- Compatibility between `t → 0⁺` at fixed `r > 0` and `y = r / t → ∞`: if `y² R(y) → c` and
`y (W(y) + 1) → 0` as `y → ∞`, then `ssRho R r t → c / r²` and `ssVelOfW W (r / t) → 0` as
`t → 0⁺`, while `R(y) → 0` and `W(y) → -1` as `y → ∞`. -/
theorem tendsto_ss_at_zero_time {R W : ℝ → ℝ} {c r : ℝ} (hr : 0 < r)
    (hR_inf : Tendsto (fun y ↦ y ^ 2 * R y) atTop (𝓝 c))
    (hV_inf : Tendsto (fun y ↦ y * (W y + 1)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ssRho R r t) (𝓝[>] 0) (𝓝 (c / r ^ 2)) ∧
      Tendsto (fun t ↦ ssVelOfW W (r / t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto R atTop (𝓝 0) ∧
      Tendsto W atTop (𝓝 (-1)) := by
  have hy_top : Tendsto (fun t : ℝ ↦ r / t) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hr tendsto_inv_nhdsGT_zero
  have hρ_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ssRho R r t = ((r / t) ^ 2 * R (r / t)) / r ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [ssRho_def]
    field_simp [hr.ne', ht.ne']
  have hR0 : Tendsto R atTop (𝓝 0) := by
    have hinv : Tendsto (fun y : ℝ ↦ (y ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hmul : Tendsto (fun y : ℝ ↦ (y ^ 2)⁻¹ * (y ^ 2 * R y)) atTop (𝓝 0) := by
      simpa using hinv.mul hR_inf
    exact hmul.congr' (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
      field_simp [hy.ne'])
  have hW1 : Tendsto W atTop (𝓝 (-1)) := by
    have hmul : Tendsto (fun y : ℝ ↦ y⁻¹ * (y * (W y + 1))) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul hV_inf
    have hsub : Tendsto (fun y : ℝ ↦ W y + 1) atTop (𝓝 0) :=
      hmul.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
        field_simp [hy.ne'])
    simpa using hsub.sub_const (1 : ℝ)
  exact ⟨((hR_inf.comp hy_top).div_const (r ^ 2)).congr' (hρ_eq.mono fun _ h ↦ h.symm),
    hV_inf.comp hy_top, hR0, hW1⟩

/-- Along solutions of the second self-similar ODE, the asymptotic conditions `R(y) → 0`,
`W(y) → -1`, and `W'(y) y → 0` as `y → ∞` imply `W''(y) → 0` as `y → ∞`. -/
theorem tendsto_W''_zero_atTop_of_assym_inf {A : ℝ} {R W W' W'' : ℝ → ℝ}
    (hmom : ∀ᶠ y in atTop, ssODEMomRes A y (R y) (W y) (W' y) (W'' y) = 0)
    (hR : Tendsto R atTop (𝓝 0))
    (hW : Tendsto W atTop (𝓝 (-1)))
    (hW'y : Tendsto (fun y ↦ W' y * y) atTop (𝓝 0)) :
    Tendsto W'' atTop (𝓝 0) := by
  have hW_lt : ∀ᶠ y in atTop, W y < -1 / 2 := hW.eventually (gt_mem_nhds (by norm_num))
  have heq : ∀ᶠ y in atTop, W'' y =
      (1 / 2) * W y * (W' y * y + W y + 1 - R y) +
        ((W' y * y + 1) ^ 2 + 4 * W y + 3 * W y ^ 2 -
          (A / 2) * (W' y * y + 3 * W y + 1)) * (W y)⁻¹ * (y ^ 2)⁻¹ := by
    filter_upwards [hmom, hW_lt, Filter.eventually_gt_atTop (0 : ℝ)] with y hm hWy hy
    have hW_ne : W y ≠ 0 := by linarith
    rw [ssODEMomRes_def] at hm
    apply eq_of_sub_eq_zero
    field_simp [hW_ne, hy.ne']
    linear_combination 2 * hm
  have ht1 : Tendsto (fun y ↦ (1 / 2) * W y * (W' y * y + W y + 1 - R y)) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hW).mul
      (((hW'y.add hW).add_const 1).sub hR)
    simpa using h1
  have hnum : Tendsto (fun y ↦ (W' y * y + 1) ^ 2 + 4 * W y + 3 * W y ^ 2 -
      (A / 2) * (W' y * y + 3 * W y + 1)) atTop (𝓝 A) := by
    have h1 := (((((hW'y.add_const 1).pow 2).add (hW.const_mul 4)).add
      ((hW.pow 2).const_mul 3)).sub
      (((hW'y.add (hW.const_mul 3)).add_const 1).const_mul (A / 2)))
    convert h1 using 2
    ring
  have ht2 : Tendsto (fun y ↦ ((W' y * y + 1) ^ 2 + 4 * W y + 3 * W y ^ 2 -
      (A / 2) * (W' y * y + 3 * W y + 1)) * (W y)⁻¹ * (y ^ 2)⁻¹) atTop (𝓝 0) := by
    have hinvW : Tendsto (fun y ↦ (W y)⁻¹) atTop (𝓝 ((-1 : ℝ)⁻¹)) :=
      hW.inv₀ (by norm_num)
    have hinvy : Tendsto (fun y : ℝ ↦ (y ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (hnum.mul hinvW).mul hinvy
  have hsum : Tendsto (fun y ↦
      (1 / 2) * W y * (W' y * y + W y + 1 - R y) +
        ((W' y * y + 1) ^ 2 + 4 * W y + 3 * W y ^ 2 -
          (A / 2) * (W' y * y + 3 * W y + 1)) * (W y)⁻¹ * (y ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  exact hsum.congr' (heq.mono fun _ h ↦ h.symm)

/-- Equivalent form of the second self-similar ODE in terms of `H(y) = W'(y) y + 3 W(y) + 1`
whenever `W(y) ≠ 0` and `y ≠ 0`. -/
theorem hasDerivAt_ssH_of_ode {A : ℝ} {R W W' W'' : ℝ → ℝ} {y : ℝ}
    (hW : HasDerivAt W (W' y) y) (hW' : HasDerivAt W' (W'' y) y)
    (hmom : ssODEMomRes A y (R y) (W y) (W' y) (W'' y) = 0)
    (hWy : W y ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (ssH W W')
      ((1 / 2) * W y * y * (W' y * y + W y + 1 - R y) +
        ssH W W' y * (W' y * y + W y + 1) / (W y * y) -
        A / (2 * W y * y) * ssH W W' y) y := by
  have hprod : HasDerivAt (fun a ↦ W' a * a) (W'' y * y + W' y * 1) y :=
    hW'.mul (hasDerivAt_id y)
  have hsum : HasDerivAt (ssH W W') (W'' y * y + 4 * W' y) y := by
    refine (((hprod.add (hW.const_mul 3)).add_const 1).congr_deriv ?_).congr_of_eventuallyEq
      (by filter_upwards with a; simp [ssH_def])
    ring
  refine hsum.congr_deriv ?_
  rw [ssH_def]
  rw [ssODEMomRes_def] at hmom
  have hmul_ne : W y * y ≠ 0 := mul_ne_zero hWy hy
  field_simp [hmul_ne]
  linear_combination (2 : ℝ) * hmom

/-- At any point `y` where `H(y) = 0`, `W(y) ≠ 0`, `y ≠ 0`, and the second self-similar ODE holds,
`H'(y) = (1/2) W(y) y (-2 W(y) - R(y))`. -/
theorem ssH_deriv_at_zero {A : ℝ} {R W W' W'' : ℝ → ℝ} {y : ℝ}
    (hW : HasDerivAt W (W' y) y) (hW' : HasDerivAt W' (W'' y) y)
    (hmom : ssODEMomRes A y (R y) (W y) (W' y) (W'' y) = 0)
    (hWy : W y ≠ 0) (hy : y ≠ 0) (hH0 : ssH W W' y = 0) :
    HasDerivAt (ssH W W') ((1 / 2) * W y * y * (-2 * W y - R y)) y := by
  refine (hasDerivAt_ssH_of_ode hW hW' hmom hWy hy).congr_deriv ?_
  have hW'y : W' y * y + W y + 1 = -2 * W y := by
    rw [ssH_def] at hH0
    linarith
  rw [hH0, hW'y]
  ring

end SelfSimilarAnsatzAndODE

end Papers.arxiv_2508_12492

end

end
