module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Bobrovnikov, Madison Jones,
   Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky, "Reconstruction of the
   non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem
   for piece-wise sloping bathymetry", arXiv:2510.14177, https://arxiv.org/abs/2510.14177.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Piecewise-Sloping Bathymetry, Hirota Two-Soliton Boussinesq Model, and Linear SWE Comparison

This module formalizes the flat-bottom offshore wave propagation models and buoy-to-event
reconstruction formulas under standard Lean axioms for a piecewise-sloping coastal bay
joining a finite sloping nearshore region (`0 ≤ x ≤ L`) to a flat-bottom offshore region (`L ≤ x`).

## Main declarations

* `Papers.arxiv_2510_14177.piecewiseSlopingDepth`:
  the continuous two-region bathymetry profile (hyperbolic secant profiles below use the canonical
  `Real.sech` from `PaperLib.Analysis.SpecialFunctions.HyperbolicSecant`).
* `Papers.arxiv_2510_14177.SolvesClassicalBoussinesq`,
  `Papers.arxiv_2510_14177.SolvesLiteralPrintedBoussinesq`,
  `Papers.arxiv_2510_14177.SolvesDimensionalBoussinesq`,
  `Papers.arxiv_2510_14177.boussinesqDimCoord`, `Papers.arxiv_2510_14177.boussinesqDimEta`,
  and `Papers.arxiv_2510_14177.solvesDimensionalBoussinesq_iff`:
  dimensionless and dimensional classical Boussinesq PDEs and their two-way scaling equivalence.
* `Papers.arxiv_2510_14177.boussinesqTwoSoliton`,
  `Papers.arxiv_2510_14177.boussinesqBuoyData`,
  `Papers.arxiv_2510_14177.exp_two_mul_twoSolitonPhaseShift`,
  `Papers.arxiv_2510_14177.twoSolitonDenom_pos`,
  `Papers.arxiv_2510_14177.contDiff_boussinesqTwoSoliton`, and
  `Papers.arxiv_2510_14177.solvesClassicalBoussinesq_boussinesqTwoSoliton`:
  Hirota's two-soliton solution, global smoothness, and exact PDE verification via the bilinear
  tau function.
* `Papers.arxiv_2510_14177.not_solvesLiteralPrintedBoussinesq_boussinesqTwoSoliton`,
  `Papers.arxiv_2510_14177.not_solvesLiteralPrintedBoussinesq_paperBenchmark`,
  `Papers.arxiv_2510_14177.solitonPhase_eq_zero_iff`, and
  `Papers.arxiv_2510_14177.solitonCrestPosition_neg_one`:
  standing-assumption disproof of the literal printed first-derivative variant (including on the
  numerical benchmark parameters) and exact soliton crest trajectories.
* `Papers.arxiv_2510_14177.linearWaveSpeed`,
  `Papers.arxiv_2510_14177.SolvesLinearSWEWaveEq`,
  `Papers.arxiv_2510_14177.leftTravelingWave`,
  `Papers.arxiv_2510_14177.solvesLinearSWEWaveEq_leftTravelingWave`,
  `Papers.arxiv_2510_14177.leftTravelingWave_event_eq_buoy`,
  `Papers.arxiv_2510_14177.synolakisSoliton`, and `Papers.arxiv_2510_14177.synolakisNWave`:
  flat-bottom linear shallow water wave equation, traveling-wave event-time inversion from buoy
  data, and Synolakis soliton / N-wave boundary profiles.

## Source correspondence

* `arXiv:2510.14177`, Section 3, Figure 8 (`\label{fig:bath_complex}`,
  `new_figs/bath_xOz_two_reg.tex`): `piecewiseSlopingDepth`.
* `arXiv:2510.14177`, Section 3.1 (`\label{eq:boussinesq}`, `main.tex:555-561`):
  `SolvesClassicalBoussinesq`, `SolvesLiteralPrintedBoussinesq`, `SolvesDimensionalBoussinesq`,
  `boussinesqDimCoord`, `boussinesqDimEta`, `solvesDimensionalBoussinesq_iff`.
* `arXiv:2510.14177`, Section 3.2 (`\label{2soliton}`, `main.tex:578-673`):
  `solitonSpeed` through `boussinesqBuoyData`, `solvesClassicalBoussinesq_boussinesqTwoSoliton`,
  `solitonPhase_eq_zero_iff`, `solitonCrestPosition_neg_one`.
* `arXiv:2510.14177`, Section 4 (`\label{sec:compare}`, `main.tex:681-724`):
  `linearWaveSpeed` through `synolakisNWave_event_eq_buoy`.

## Formalization notes

* In `arXiv:2510.14177v2`, Section 3.1, Eq. (29) (`\label{eq:boussinesq}`, `main.tex:556`), the
  nonlinear term of the dimensionless classical Boussinesq equation is displayed as `6 ∂_x(η²)`
  rather than `6 ∂_x²(η²)`. Both Hirota's classical Boussinesq equation (`hirota73`) and the
  dimensional rescaling (`main.tex:560`) require `6 ∂_x²(η²)`; we prove the two-soliton PDE and
  physical rescaling for `6 ∂_x²(η²)` and prove that no admissible two-soliton profile satisfies
  the literal `6 ∂_x(η²)` equation.
-/

public section

open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2510_14177

/-! ### Piecewise-sloping bathymetry -/

private theorem cosh_eq_one_iff_eq_zero (x : ℝ) : Real.cosh x = 1 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Real.cosh_zero⟩
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hsq : (Real.exp x - 1) ^ 2 = 0 := by
    have hc : Real.exp x + (Real.exp x)⁻¹ = 2 := by
      rw [Real.cosh_eq, Real.exp_neg] at h; linarith
    have hmul : Real.exp x * (Real.exp x + (Real.exp x)⁻¹) = 2 * Real.exp x := by rw [hc]; ring
    have hcancel : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ hexp_pos.ne'
    nlinarith
  exact Real.exp_injective (by rw [Real.exp_zero]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private theorem sech_eq_one_iff (x : ℝ) : Real.sech x = 1 ↔ x = 0 := by
  rw [Real.sech_def, inv_eq_one, cosh_eq_one_iff_eq_zero]

/-- Unperturbed water depth `h(x)` of a piecewise-sloping bay with nearshore beach slope `α` on
`x ≤ L` and constant offshore flat-bottom depth `α * L` on `L ≤ x`. -/
def piecewiseSlopingDepth (α L x : ℝ) : ℝ := if x ≤ L then α * x else α * L

/-- Unfolding lemma for `piecewiseSlopingDepth`. -/
theorem piecewiseSlopingDepth_def (α L x : ℝ) :
    piecewiseSlopingDepth α L x = if x ≤ L then α * x else α * L := by rfl

/-- On the nearshore sloping domain `x ≤ L`, the depth is linear with slope `α`. -/
theorem piecewiseSlopingDepth_of_le {α L x : ℝ} (hx : x ≤ L) :
    piecewiseSlopingDepth α L x = α * x := by simp [piecewiseSlopingDepth, hx]

/-- On the offshore flat-bottom domain `L ≤ x`, the depth equals the constant value `α * L`. -/
theorem piecewiseSlopingDepth_of_ge {α L x : ℝ} (hx : L ≤ x) :
    piecewiseSlopingDepth α L x = α * L := by
  rw [piecewiseSlopingDepth]; split_ifs with h
  · rw [le_antisymm h hx]
  · rfl

/-- At the virtual buoy `x = L`, the nearshore and offshore depths agree at `α * L`. -/
@[simp, grind =]
theorem piecewiseSlopingDepth_buoy (α L : ℝ) : piecewiseSlopingDepth α L L = α * L := by
  simp [piecewiseSlopingDepth]

/-- The piecewise-sloping bathymetry profile is continuous across `ℝ`. -/
theorem continuous_piecewiseSlopingDepth (α L : ℝ) : Continuous (piecewiseSlopingDepth α L) := by
  unfold piecewiseSlopingDepth
  exact continuous_if_le continuous_id continuous_const (by fun_prop) continuousOn_const
    fun x hx ↦ by rw [hx]

/-! ### Classical Boussinesq equation and dimensional scaling -/

/-- Classical ("bad") dimensionless Boussinesq equation
`∂_t² η = ∂_x² η + 6 ∂_x²(η²) + ∂_x⁴ η` with `C⁴` spatial and `C²` temporal regularity. -/
def SolvesClassicalBoussinesq (η : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ η x t)) ∧
    (∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ η x t)) ∧
    ∀ x t : ℝ,
      iteratedDeriv 2 (fun t' ↦ η x t') t =
        iteratedDeriv 2 (fun x' ↦ η x' t) x +
          6 * iteratedDeriv 2 (fun x' ↦ (η x' t) ^ 2) x +
          iteratedDeriv 4 (fun x' ↦ η x' t) x

/-- Unfolding lemma for `SolvesClassicalBoussinesq`. -/
theorem solvesClassicalBoussinesq_def (η : ℝ → ℝ → ℝ) :
    SolvesClassicalBoussinesq η ↔
      (∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ η x t)) ∧
        (∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ η x t)) ∧
        ∀ x t : ℝ,
          iteratedDeriv 2 (fun t' ↦ η x t') t =
            iteratedDeriv 2 (fun x' ↦ η x' t) x +
              6 * iteratedDeriv 2 (fun x' ↦ (η x' t) ^ 2) x +
              iteratedDeriv 4 (fun x' ↦ η x' t) x := Iff.rfl

/-- Literal first-derivative variant `∂_t² η = ∂_x² η + 6 ∂_x(η²) + ∂_x⁴ η` with `C⁴` spatial and
`C²` temporal regularity. -/
def SolvesLiteralPrintedBoussinesq (η : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ η x t)) ∧
    (∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ η x t)) ∧
    ∀ x t : ℝ,
      iteratedDeriv 2 (fun t' ↦ η x t') t =
        iteratedDeriv 2 (fun x' ↦ η x' t) x +
          6 * deriv (fun x' ↦ (η x' t) ^ 2) x +
          iteratedDeriv 4 (fun x' ↦ η x' t) x

/-- Unfolding lemma for `SolvesLiteralPrintedBoussinesq`. -/
theorem solvesLiteralPrintedBoussinesq_def (η : ℝ → ℝ → ℝ) :
    SolvesLiteralPrintedBoussinesq η ↔
      (∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ η x t)) ∧
        (∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ η x t)) ∧
        ∀ x t : ℝ,
          iteratedDeriv 2 (fun t' ↦ η x t') t =
            iteratedDeriv 2 (fun x' ↦ η x' t) x +
              6 * deriv (fun x' ↦ (η x' t) ^ 2) x +
              iteratedDeriv 4 (fun x' ↦ η x' t) x := Iff.rfl

/-- Dimensional classical Boussinesq equation over constant water depth `H₀` and gravitational
acceleration `g`:
`∂_t̃² η̃ = g H₀ ∂_x̃² η̃ + (3 / 2) g ∂_x̃²(η̃²) + (1 / 3) g H₀³ ∂_x̃⁴ η̃`. -/
def SolvesDimensionalBoussinesq (H₀ g : ℝ) (ηDim : ℝ → ℝ → ℝ) : Prop :=
  (∀ tT : ℝ, ContDiff ℝ 4 (fun xT ↦ ηDim xT tT)) ∧
    (∀ xT : ℝ, ContDiff ℝ 2 (fun tT ↦ ηDim xT tT)) ∧
    ∀ xT tT : ℝ,
      iteratedDeriv 2 (fun t' ↦ ηDim xT t') tT =
        g * H₀ * iteratedDeriv 2 (fun x' ↦ ηDim x' tT) xT +
          (3 / 2 : ℝ) * g * iteratedDeriv 2 (fun x' ↦ (ηDim x' tT) ^ 2) xT +
          (1 / 3 : ℝ) * g * H₀ ^ 3 * iteratedDeriv 4 (fun x' ↦ ηDim x' tT) xT

/-- Unfolding lemma for `SolvesDimensionalBoussinesq`. -/
theorem solvesDimensionalBoussinesq_def (H₀ g : ℝ) (ηDim : ℝ → ℝ → ℝ) :
    SolvesDimensionalBoussinesq H₀ g ηDim ↔
      (∀ tT : ℝ, ContDiff ℝ 4 (fun xT ↦ ηDim xT tT)) ∧
        (∀ xT : ℝ, ContDiff ℝ 2 (fun tT ↦ ηDim xT tT)) ∧
        ∀ xT tT : ℝ,
          iteratedDeriv 2 (fun t' ↦ ηDim xT t') tT =
            g * H₀ * iteratedDeriv 2 (fun x' ↦ ηDim x' tT) xT +
              (3 / 2 : ℝ) * g * iteratedDeriv 2 (fun x' ↦ (ηDim x' tT) ^ 2) xT +
              (1 / 3 : ℝ) * g * H₀ ^ 3 * iteratedDeriv 4 (fun x' ↦ ηDim x' tT) xT := Iff.rfl

/-- Dimensional space-time coordinate map `(x, t) ↦ ((H₀ / √3) x, √(H₀ / (3 g)) t)` for the
Boussinesq equation. -/
def boussinesqDimCoord (H₀ g : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((H₀ / Real.sqrt 3) * p.1, Real.sqrt (H₀ / (3 * g)) * p.2)

/-- Unfolding lemma for `boussinesqDimCoord`. -/
theorem boussinesqDimCoord_def (H₀ g : ℝ) (p : ℝ × ℝ) :
    boussinesqDimCoord H₀ g p = ((H₀ / Real.sqrt 3) * p.1, Real.sqrt (H₀ / (3 * g)) * p.2) := by
  rfl

/-- Spatial component of `boussinesqDimCoord`. -/
@[simp, grind =]
theorem boussinesqDimCoord_fst (H₀ g : ℝ) (p : ℝ × ℝ) :
    (boussinesqDimCoord H₀ g p).1 = (H₀ / Real.sqrt 3) * p.1 := by rfl

/-- Temporal component of `boussinesqDimCoord`. -/
@[simp, grind =]
theorem boussinesqDimCoord_snd (H₀ g : ℝ) (p : ℝ × ℝ) :
    (boussinesqDimCoord H₀ g p).2 = Real.sqrt (H₀ / (3 * g)) * p.2 := by rfl

/-- Dimensional free-surface elevation `η̃(x̃, t̃) = 4 H₀ η((√3 / H₀) x̃, t̃ / √(H₀ / (3 g)))`
associated with a dimensionless Boussinesq wave field `η`. -/
def boussinesqDimEta (H₀ g : ℝ) (η : ℝ → ℝ → ℝ) (xTilde tTilde : ℝ) : ℝ :=
  4 * H₀ * η ((Real.sqrt 3 / H₀) * xTilde) (tTilde / Real.sqrt (H₀ / (3 * g)))

/-- Unfolding lemma for `boussinesqDimEta`. -/
theorem boussinesqDimEta_def (H₀ g : ℝ) (η : ℝ → ℝ → ℝ) (xTilde tTilde : ℝ) :
    boussinesqDimEta H₀ g η xTilde tTilde =
      4 * H₀ * η ((Real.sqrt 3 / H₀) * xTilde) (tTilde / Real.sqrt (H₀ / (3 * g))) := by rfl

/-- Evaluating `boussinesqDimEta H₀ g η` at the dimensional coordinates of `(x, t)` recovers
`4 * H₀ * η x t` whenever `0 < H₀` and `0 < g`. -/
theorem boussinesqDimEta_boussinesqDimCoord {H₀ g : ℝ} (hH₀ : 0 < H₀) (hg : 0 < g)
    (η : ℝ → ℝ → ℝ) (x t : ℝ) :
    boussinesqDimEta H₀ g η (boussinesqDimCoord H₀ g (x, t)).1
        (boussinesqDimCoord H₀ g (x, t)).2 = 4 * H₀ * η x t := by
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have htau : Real.sqrt (H₀ / (3 * g)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hH₀ (by positivity))).ne'
  have hx : (Real.sqrt 3 / H₀) * ((H₀ / Real.sqrt 3) * x) = x := by field_simp [hH₀.ne', hsqrt3]
  have ht : (Real.sqrt (H₀ / (3 * g)) * t) / Real.sqrt (H₀ / (3 * g)) = t := by field_simp [htau]
  simp only [boussinesqDimEta, boussinesqDimCoord_fst, boussinesqDimCoord_snd, hx, ht]

private theorem iteratedDeriv_scale {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (c α z : ℝ) :
    iteratedDeriv n (fun y ↦ c * f (α * y)) z = c * α ^ n * iteratedDeriv n f (α * z) := by
  rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_mul hf α) z]; ring

private theorem boussinesqDim_pde_iff {H₀ g : ℝ} (hH₀ : 0 < H₀) (hg : 0 < g)
    {η : ℝ → ℝ → ℝ} (hx_reg : ∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ η x t))
    (ht_reg : ∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ η x t)) (xT tT : ℝ) :
    let x := (Real.sqrt 3 / H₀) * xT
    let t := (Real.sqrt (H₀ / (3 * g)))⁻¹ * tT
    (iteratedDeriv 2 (fun t' ↦ boussinesqDimEta H₀ g η xT t') tT =
        g * H₀ * iteratedDeriv 2 (fun x' ↦ boussinesqDimEta H₀ g η x' tT) xT +
          (3 / 2 : ℝ) * g * iteratedDeriv 2 (fun x' ↦ (boussinesqDimEta H₀ g η x' tT) ^ 2) xT +
          (1 / 3 : ℝ) * g * H₀ ^ 3 *
            iteratedDeriv 4 (fun x' ↦ boussinesqDimEta H₀ g η x' tT) xT) ↔
      (iteratedDeriv 2 (fun t' ↦ η x t') t =
        iteratedDeriv 2 (fun x' ↦ η x' t) x +
          6 * iteratedDeriv 2 (fun x' ↦ (η x' t) ^ 2) x +
          iteratedDeriv 4 (fun x' ↦ η x' t) x) := by
  set αx : ℝ := Real.sqrt 3 / H₀
  set αt : ℝ := (Real.sqrt (H₀ / (3 * g)))⁻¹
  set x := αx * xT
  set t := αt * tT
  have hαx_sq : αx ^ 2 = 3 / H₀ ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hαx_four : αx ^ 4 = 9 / H₀ ^ 4 := by
    rw [show αx ^ 4 = (αx ^ 2) ^ 2 by ring, hαx_sq]; ring
  have hαt_sq : αt ^ 2 = 3 * g / H₀ := by
    rw [inv_pow, Real.sq_sqrt (div_pos hH₀ (by positivity)).le, inv_div]
  have hdim_eq : ∀ x' t', boussinesqDimEta H₀ g η x' t' = 4 * H₀ * η (αx * x') (αt * t') :=
    fun _ _ ↦ by simp only [boussinesqDimEta, αx, αt, div_eq_inv_mul]
  have hfx2 : ContDiff ℝ (2 : ℕ) (fun x' ↦ η x' t) := (hx_reg t).of_le (by norm_num)
  have ht_term : iteratedDeriv 2 (fun t' ↦ boussinesqDimEta H₀ g η xT t') tT =
      12 * g * iteratedDeriv 2 (fun t' ↦ η x t') t := by
    rw [show (fun t' ↦ boussinesqDimEta H₀ g η xT t') = fun t' ↦ 4 * H₀ * η x (αt * t') from
      funext (hdim_eq xT), iteratedDeriv_scale (ht_reg x), hαt_sq]
    field_simp [hH₀.ne']; ring
  have hx2_term : iteratedDeriv 2 (fun x' ↦ boussinesqDimEta H₀ g η x' tT) xT =
      (12 / H₀) * iteratedDeriv 2 (fun x' ↦ η x' t) x := by
    rw [show (fun x' ↦ boussinesqDimEta H₀ g η x' tT) = fun x' ↦ 4 * H₀ * η (αx * x') t from
      funext fun x' ↦ hdim_eq x' tT, iteratedDeriv_scale hfx2, hαx_sq]
    field_simp [hH₀.ne']; ring
  have hx4_term : iteratedDeriv 4 (fun x' ↦ boussinesqDimEta H₀ g η x' tT) xT =
      (36 / H₀ ^ 3) * iteratedDeriv 4 (fun x' ↦ η x' t) x := by
    rw [show (fun x' ↦ boussinesqDimEta H₀ g η x' tT) = fun x' ↦ 4 * H₀ * η (αx * x') t from
      funext fun x' ↦ hdim_eq x' tT, iteratedDeriv_scale (hx_reg t), hαx_four]
    field_simp [hH₀.ne']; ring
  have hxsq_term : iteratedDeriv 2 (fun x' ↦ (boussinesqDimEta H₀ g η x' tT) ^ 2) xT =
      48 * iteratedDeriv 2 (fun x' ↦ (η x' t) ^ 2) x := by
    rw [show (fun x' ↦ (boussinesqDimEta H₀ g η x' tT) ^ 2) =
        fun x' ↦ 16 * H₀ ^ 2 * (fun s ↦ (η s t) ^ 2) (αx * x') from
      funext fun x' ↦ by rw [hdim_eq]; ring, iteratedDeriv_scale (hfx2.pow 2), hαx_sq]
    field_simp [hH₀.ne']; ring
  dsimp only
  rw [ht_term, hx2_term, hxsq_term, hx4_term,
    show g * H₀ * (12 / H₀ * iteratedDeriv 2 (fun x' ↦ η x' t) x) +
        3 / 2 * g * (48 * iteratedDeriv 2 (fun x' ↦ (η x' t) ^ 2) x) +
        1 / 3 * g * H₀ ^ 3 * (36 / H₀ ^ 3 * iteratedDeriv 4 (fun x' ↦ η x' t) x) =
      12 * g * (iteratedDeriv 2 (fun x' ↦ η x' t) x +
        6 * iteratedDeriv 2 (fun x' ↦ (η x' t) ^ 2) x +
        iteratedDeriv 4 (fun x' ↦ η x' t) x) by field_simp [hH₀.ne']; ring]
  exact mul_right_inj' (by positivity : 12 * g ≠ 0)

/-- Under `0 < H₀` and `0 < g`, a dimensionless field `η` solves the classical Boussinesq equation
if and only if its rescaled counterpart `boussinesqDimEta H₀ g η` solves the dimensional Boussinesq
equation. -/
theorem solvesDimensionalBoussinesq_iff {H₀ g : ℝ} (hH₀ : 0 < H₀) (hg : 0 < g)
    (η : ℝ → ℝ → ℝ) :
    SolvesClassicalBoussinesq η ↔
      SolvesDimensionalBoussinesq H₀ g (boussinesqDimEta H₀ g η) := by
  set αx : ℝ := Real.sqrt 3 / H₀
  set αt : ℝ := (Real.sqrt (H₀ / (3 * g)))⁻¹
  have hαx_ne : αx ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hH₀.ne'
  have hαt_ne : αt ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (div_pos hH₀ (by positivity))).ne'
  have hdim_eq : ∀ xT tT, boussinesqDimEta H₀ g η xT tT = 4 * H₀ * η (αx * xT) (αt * tT) :=
    fun _ _ ↦ by simp only [boussinesqDimEta, αx, αt, div_eq_inv_mul]
  constructor
  · rintro ⟨hx_reg, ht_reg, hpde⟩
    refine ⟨fun tT ↦ ?_, fun xT ↦ ?_, fun xT tT ↦
      (boussinesqDim_pde_iff hH₀ hg hx_reg ht_reg xT tT).mpr (hpde _ _)⟩
    · rw [show (fun xT ↦ boussinesqDimEta H₀ g η xT tT) =
        fun xT ↦ 4 * H₀ * η (αx * xT) (αt * tT) from funext fun xT ↦ hdim_eq xT tT]
      exact contDiff_const.mul ((hx_reg (αt * tT)).comp (by fun_prop))
    · rw [show (fun tT ↦ boussinesqDimEta H₀ g η xT tT) =
        fun tT ↦ 4 * H₀ * η (αx * xT) (αt * tT) from funext fun tT ↦ hdim_eq xT tT]
      exact contDiff_const.mul ((ht_reg (αx * xT)).comp (by fun_prop))
  · rintro ⟨hx_dim, ht_dim, hpde_dim⟩
    have h_inv : ∀ x t,
        η x t = (4 * H₀)⁻¹ * boussinesqDimEta H₀ g η (αx⁻¹ * x) (αt⁻¹ * t) := fun x t ↦ by
      rw [hdim_eq, mul_inv_cancel_left₀ hαx_ne, mul_inv_cancel_left₀ hαt_ne]
      field_simp [hH₀.ne']
    have hx_reg : ∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ η x t) := fun t ↦ by
      rw [show (fun x ↦ η x t) =
        fun x ↦ (4 * H₀)⁻¹ * boussinesqDimEta H₀ g η (αx⁻¹ * x) (αt⁻¹ * t) from
        funext fun x ↦ h_inv x t]
      exact contDiff_const.mul ((hx_dim (αt⁻¹ * t)).comp (by fun_prop))
    have ht_reg : ∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ η x t) := fun x ↦ by
      rw [show (fun t ↦ η x t) =
        fun t ↦ (4 * H₀)⁻¹ * boussinesqDimEta H₀ g η (αx⁻¹ * x) (αt⁻¹ * t) from
        funext fun t ↦ h_inv x t]
      exact contDiff_const.mul ((ht_dim (αx⁻¹ * x)).comp (by fun_prop))
    refine ⟨hx_reg, ht_reg, fun x t ↦ ?_⟩
    have hiff := boussinesqDim_pde_iff hH₀ hg hx_reg ht_reg (αx⁻¹ * x) (αt⁻¹ * t)
    dsimp only at hiff
    rw [show αx * (αx⁻¹ * x) = x from mul_inv_cancel_left₀ hαx_ne x,
      show αt * (αt⁻¹ * t) = t from mul_inv_cancel_left₀ hαt_ne t] at hiff
    exact hiff.mp (hpde_dim _ _)

/-! ### Hirota two-soliton solution and classical Boussinesq PDE verification -/

/-- Dimensionless Boussinesq soliton speed `v(q) = √(1 + 4 q²)`. -/
def solitonSpeed (q : ℝ) : ℝ := Real.sqrt (1 + 4 * q ^ 2)

/-- Unfolding lemma for `solitonSpeed`. -/
theorem solitonSpeed_def (q : ℝ) : solitonSpeed q = Real.sqrt (1 + 4 * q ^ 2) := by rfl

/-- The soliton speed `√(1 + 4 q²)` is strictly positive for all `q : ℝ`. -/
theorem solitonSpeed_pos (q : ℝ) : 0 < solitonSpeed q := Real.sqrt_pos.mpr (by positivity)

/-- Square of the dimensionless soliton speed: `(solitonSpeed q)² = 1 + 4 q²`. -/
theorem solitonSpeed_sq (q : ℝ) : solitonSpeed q ^ 2 = 1 + 4 * q ^ 2 := Real.sq_sqrt (by positivity)

/-- Signed angular frequency `w(ε, q) = ε q √(1 + 4 q²)` of a Boussinesq soliton. -/
def solitonFreq (ε q : ℝ) : ℝ := ε * q * solitonSpeed q

/-- Unfolding lemma for `solitonFreq`. -/
theorem solitonFreq_def (ε q : ℝ) : solitonFreq ε q = ε * q * solitonSpeed q := by rfl

/-- Dispersion relation `w² = q² (1 + 4 q²)` whenever `ε² = 1`. -/
theorem solitonFreq_sq {ε : ℝ} (hε : ε ^ 2 = 1) (q : ℝ) :
    solitonFreq ε q ^ 2 = q ^ 2 + 4 * q ^ 4 := by
  rw [solitonFreq, show (ε * q * solitonSpeed q) ^ 2 = ε ^ 2 * q ^ 2 * solitonSpeed q ^ 2 by ring,
    hε, solitonSpeed_sq]; ring

/-- Traveling-wave phase variable `ξ = q x - w(ε, q) (t - t₀)` of a single soliton component. -/
def solitonPhase (q ε t₀ x t : ℝ) : ℝ := q * x - solitonFreq ε q * (t - t₀)

/-- Unfolding lemma for `solitonPhase`. -/
theorem solitonPhase_def (q ε t₀ x t : ℝ) :
    solitonPhase q ε t₀ x t = q * x - solitonFreq ε q * (t - t₀) := by rfl

/-- Evaluation of the soliton phase at the virtual buoy `x = L`. -/
theorem solitonPhase_buoy (q ε t₀ L t : ℝ) :
    solitonPhase q ε t₀ L t = q * L - solitonFreq ε q * (t - t₀) := by rfl

/-- Numerator `(ε₁ v₁ - ε₂ v₂)² + 12 (q₁ - q₂)²` of the Hirota interaction factor `exp(2 φ)`. -/
def twoSolitonShiftNum (q₁ q₂ ε₁ ε₂ : ℝ) : ℝ :=
  (ε₁ * solitonSpeed q₁ - ε₂ * solitonSpeed q₂) ^ 2 + 12 * (q₁ - q₂) ^ 2

/-- Unfolding lemma for `twoSolitonShiftNum`. -/
theorem twoSolitonShiftNum_def (q₁ q₂ ε₁ ε₂ : ℝ) :
    twoSolitonShiftNum q₁ q₂ ε₁ ε₂ =
      (ε₁ * solitonSpeed q₁ - ε₂ * solitonSpeed q₂) ^ 2 + 12 * (q₁ - q₂) ^ 2 := by rfl

/-- Denominator `(ε₁ v₁ - ε₂ v₂)² + 12 (q₁ + q₂)²` of the Hirota interaction factor `exp(2 φ)`. -/
def twoSolitonShiftDen (q₁ q₂ ε₁ ε₂ : ℝ) : ℝ :=
  (ε₁ * solitonSpeed q₁ - ε₂ * solitonSpeed q₂) ^ 2 + 12 * (q₁ + q₂) ^ 2

/-- Unfolding lemma for `twoSolitonShiftDen`. -/
theorem twoSolitonShiftDen_def (q₁ q₂ ε₁ ε₂ : ℝ) :
    twoSolitonShiftDen q₁ q₂ ε₁ ε₂ =
      (ε₁ * solitonSpeed q₁ - ε₂ * solitonSpeed q₂) ^ 2 + 12 * (q₁ + q₂) ^ 2 := by rfl

/-- Hirota two-soliton phase-shift parameter
`φ = (1 / 2) log (twoSolitonShiftNum / twoSolitonShiftDen)`. -/
def twoSolitonPhaseShift (q₁ q₂ ε₁ ε₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (twoSolitonShiftNum q₁ q₂ ε₁ ε₂ / twoSolitonShiftDen q₁ q₂ ε₁ ε₂)

/-- Unfolding lemma for `twoSolitonPhaseShift`. -/
theorem twoSolitonPhaseShift_def (q₁ q₂ ε₁ ε₂ : ℝ) :
    twoSolitonPhaseShift q₁ q₂ ε₁ ε₂ =
      (1 / 2 : ℝ) *
        Real.log (twoSolitonShiftNum q₁ q₂ ε₁ ε₂ / twoSolitonShiftDen q₁ q₂ ε₁ ε₂) := by rfl

/-- Hirota two-soliton amplitude coupling coefficient
`A = sinh(φ / 2) ((q₁² + q₂²) sinh(φ / 2) + 2 q₁ q₂ cosh(φ / 2))`. -/
def twoSolitonCoupling (q₁ q₂ ε₁ ε₂ : ℝ) : ℝ :=
  let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  Real.sinh (φ / 2) * ((q₁ ^ 2 + q₂ ^ 2) * Real.sinh (φ / 2) + 2 * q₁ * q₂ * Real.cosh (φ / 2))

/-- Unfolding lemma for `twoSolitonCoupling`. -/
theorem twoSolitonCoupling_def (q₁ q₂ ε₁ ε₂ : ℝ) :
    twoSolitonCoupling q₁ q₂ ε₁ ε₂ =
      let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
      Real.sinh (φ / 2) *
        ((q₁ ^ 2 + q₂ ^ 2) * Real.sinh (φ / 2) + 2 * q₁ * q₂ * Real.cosh (φ / 2)) := by rfl

/-- Hirota's exact two-soliton solution `η(x, t)` of the dimensionless classical Boussinesq
equation on the real line. -/
def boussinesqTwoSoliton (q₁ q₂ ε₁ ε₂ t₁ t₂ x t : ℝ) : ℝ :=
  let ξ₁ := solitonPhase q₁ ε₁ t₁ x t
  let ξ₂ := solitonPhase q₂ ε₂ t₂ x t
  let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  (q₁ ^ 2 * (Real.sech ξ₁) ^ 2 + q₂ ^ 2 * (Real.sech ξ₂) ^ 2 +
      twoSolitonCoupling q₁ q₂ ε₁ ε₂ * (Real.sech ξ₁) ^ 2 * (Real.sech ξ₂) ^ 2) /
    (Real.cosh (φ / 2) + Real.sinh (φ / 2) * Real.tanh ξ₁ * Real.tanh ξ₂) ^ 2

/-- Unfolding lemma for `boussinesqTwoSoliton`. -/
theorem boussinesqTwoSoliton_def (q₁ q₂ ε₁ ε₂ t₁ t₂ x t : ℝ) :
    boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂ x t =
      let ξ₁ := solitonPhase q₁ ε₁ t₁ x t
      let ξ₂ := solitonPhase q₂ ε₂ t₂ x t
      let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
      (q₁ ^ 2 * (Real.sech ξ₁) ^ 2 + q₂ ^ 2 * (Real.sech ξ₂) ^ 2 +
          twoSolitonCoupling q₁ q₂ ε₁ ε₂ * (Real.sech ξ₁) ^ 2 * (Real.sech ξ₂) ^ 2) /
        (Real.cosh (φ / 2) + Real.sinh (φ / 2) * Real.tanh ξ₁ * Real.tanh ξ₂) ^ 2 := by rfl

/-- Boundary trace `η_b(t) = η(L, t)` of the Boussinesq two-soliton wave field at `x = L`. -/
def boussinesqBuoyData (L q₁ q₂ ε₁ ε₂ t₁ t₂ t : ℝ) : ℝ :=
  boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂ L t

/-- Function-level unfolding of `boussinesqBuoyData`. -/
theorem boussinesqBuoyData_def (L q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ) :
    boussinesqBuoyData L q₁ q₂ ε₁ ε₂ t₁ t₂ =
      fun t ↦ boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂ L t := by rfl

/-- Pointwise evaluation of `boussinesqBuoyData` at `t`. -/
@[simp, grind =]
theorem boussinesqBuoyData_apply (L q₁ q₂ ε₁ ε₂ t₁ t₂ t : ℝ) :
    boussinesqBuoyData L q₁ q₂ ε₁ ε₂ t₁ t₂ t =
      boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂ L t := by rfl

/-- Whenever `(q₁, ε₁) ≠ (q₂, ε₂)`, the numerator of the two-soliton interaction factor is
strictly positive. -/
theorem twoSolitonShiftNum_pos {q₁ q₂ ε₁ ε₂ : ℝ} (hne : (q₁, ε₁) ≠ (q₂, ε₂)) :
    0 < twoSolitonShiftNum q₁ q₂ ε₁ ε₂ := by
  rw [twoSolitonShiftNum]; by_contra hle; push Not at hle
  have hsq1 : 0 ≤ (ε₁ * solitonSpeed q₁ - ε₂ * solitonSpeed q₂) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (q₁ - q₂) ^ 2 := sq_nonneg _
  have hq : q₁ = q₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hv : ε₁ * solitonSpeed q₁ - ε₂ * solitonSpeed q₂ = 0 := sq_eq_zero_iff.mp (by linarith)
  rw [hq] at hv
  have hε : ε₁ = ε₂ := sub_eq_zero.mp
    ((mul_eq_zero.mp (show (ε₁ - ε₂) * solitonSpeed q₂ = 0 by linarith)).resolve_right
      (solitonSpeed_pos q₂).ne')
  exact hne (Prod.ext hq hε)

/-- For positive wavenumbers `0 < q₁` and `0 < q₂`, the denominator of the two-soliton interaction
factor is strictly positive. -/
theorem twoSolitonShiftDen_pos {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (ε₁ ε₂ : ℝ) :
    0 < twoSolitonShiftDen q₁ q₂ ε₁ ε₂ := by
  rw [twoSolitonShiftDen]
  have hsum : 0 < q₁ + q₂ := add_pos hq₁ hq₂
  linarith [sq_nonneg (ε₁ * solitonSpeed q₁ - ε₂ * solitonSpeed q₂),
    show 0 < 12 * (q₁ + q₂) ^ 2 by positivity]

/-- Exponential form `exp(2 φ) = twoSolitonShiftNum / twoSolitonShiftDen` of the Hirota phase
shift for distinct soliton parameters with positive wavenumbers. -/
theorem exp_two_mul_twoSolitonPhaseShift {q₁ q₂ ε₁ ε₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hne : (q₁, ε₁) ≠ (q₂, ε₂)) :
    Real.exp (2 * twoSolitonPhaseShift q₁ q₂ ε₁ ε₂) =
      twoSolitonShiftNum q₁ q₂ ε₁ ε₂ / twoSolitonShiftDen q₁ q₂ ε₁ ε₂ := by
  have hpos := div_pos (twoSolitonShiftNum_pos hne) (twoSolitonShiftDen_pos hq₁ hq₂ ε₁ ε₂)
  rw [twoSolitonPhaseShift, show 2 * ((1 / 2 : ℝ) *
      Real.log (twoSolitonShiftNum q₁ q₂ ε₁ ε₂ / twoSolitonShiftDen q₁ q₂ ε₁ ε₂)) =
      Real.log (twoSolitonShiftNum q₁ q₂ ε₁ ε₂ / twoSolitonShiftDen q₁ q₂ ε₁ ε₂) by ring,
    Real.exp_log hpos]

private theorem twoSolitonDenomRoot_pos (ξ₁ ξ₂ φ : ℝ) :
    0 < Real.cosh (φ / 2) + Real.sinh (φ / 2) * Real.tanh ξ₁ * Real.tanh ξ₂ := by
  set θ : ℝ := Real.tanh ξ₁ * Real.tanh ξ₂
  have h1_abs : |Real.tanh ξ₁| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh ξ₁, Real.tanh_lt_one ξ₁⟩
  have h2_abs : |Real.tanh ξ₂| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh ξ₂, Real.tanh_lt_one ξ₂⟩
  have hθ_abs : |θ| < 1 := by
    rw [show θ = Real.tanh ξ₁ * Real.tanh ξ₂ from rfl, abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2_abs.le (abs_nonneg _)) (by linarith)
  obtain ⟨hθ_gt, hθ_lt⟩ := abs_lt.mp hθ_abs
  rw [show Real.cosh (φ / 2) + Real.sinh (φ / 2) * Real.tanh ξ₁ * Real.tanh ξ₂ =
      ((1 + θ) / 2) * (Real.cosh (φ / 2) + Real.sinh (φ / 2)) +
        ((1 - θ) / 2) * (Real.cosh (φ / 2) - Real.sinh (φ / 2)) by ring,
    Real.cosh_add_sinh, Real.cosh_sub_sinh]
  exact add_pos (mul_pos (by linarith) (Real.exp_pos _)) (mul_pos (by linarith) (Real.exp_pos _))

/-- The denominator `(cosh(φ / 2) + sinh(φ / 2) tanh ξ₁ tanh ξ₂)²` of Hirota's two-soliton formula
is strictly positive for all real arguments `ξ₁, ξ₂, φ`. -/
theorem twoSolitonDenom_pos (ξ₁ ξ₂ φ : ℝ) :
    0 < (Real.cosh (φ / 2) + Real.sinh (φ / 2) * Real.tanh ξ₁ * Real.tanh ξ₂) ^ 2 :=
  sq_pos_of_pos (twoSolitonDenomRoot_pos ξ₁ ξ₂ φ)

private theorem contDiff_boussinesqTwoSoliton_of_order (q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂)) := by
  let ξ₁ : ℝ × ℝ → ℝ := fun p ↦ solitonPhase q₁ ε₁ t₁ p.1 p.2
  let ξ₂ : ℝ × ℝ → ℝ := fun p ↦ solitonPhase q₂ ε₂ t₂ p.1 p.2
  let φ : ℝ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  let A : ℝ := twoSolitonCoupling q₁ q₂ ε₁ ε₂
  have hξ₁ : ContDiff ℝ n ξ₁ := by dsimp [ξ₁, solitonPhase]; fun_prop
  have hξ₂ : ContDiff ℝ n ξ₂ := by dsimp [ξ₂, solitonPhase]; fun_prop
  have hs₁ := Real.contDiff_sech.comp hξ₁
  have hs₂ := Real.contDiff_sech.comp hξ₂
  have ht₁ := Real.contDiff_tanh.comp hξ₁
  have ht₂ := Real.contDiff_tanh.comp hξ₂
  have heq : Function.uncurry (boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂) = fun p ↦
      (q₁ ^ 2 * (Real.sech (ξ₁ p)) ^ 2 + q₂ ^ 2 * (Real.sech (ξ₂ p)) ^ 2 +
        A * (Real.sech (ξ₁ p)) ^ 2 * (Real.sech (ξ₂ p)) ^ 2) /
      (Real.cosh (φ / 2) + Real.sinh (φ / 2) * Real.tanh (ξ₁ p) * Real.tanh (ξ₂ p)) ^ 2 := by
    ext ⟨x, t⟩; rfl
  rw [heq]
  exact (by fun_prop : ContDiff ℝ n _).div (by fun_prop)
    fun p ↦ (twoSolitonDenom_pos (ξ₁ p) (ξ₂ p) φ).ne'

/-- Joint `C^∞` smoothness of Hirota's two-soliton wave field `(x, t) ↦ η(x, t)` on `ℝ × ℝ`. -/
theorem contDiff_boussinesqTwoSoliton (q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂)) :=
  contDiff_boussinesqTwoSoliton_of_order q₁ q₂ ε₁ ε₂ t₁ t₂

/-! #### Private Hirota bilinear tau-function calculus -/

private theorem hasDerivAt_congr {f g : ℝ → ℝ} {f' g' z : ℝ}
    (hg : HasDerivAt g g' z) (hf : ∀ y, f y = g y) (hd : f' = g') : HasDerivAt f f' z := by
  rwa [funext hf, hd]

private def expSum3 (c₀ c₁ c₂ c₁₂ a₁ a₂ a₁₂ b₁ b₂ b₁₂ z : ℝ) : ℝ :=
  c₀ + c₁ * Real.exp (a₁ * z + b₁) + c₂ * Real.exp (a₂ * z + b₂) + c₁₂ * Real.exp (a₁₂ * z + b₁₂)

private theorem hasDerivAt_expSum3 (c₀ c₁ c₂ c₁₂ a₁ a₂ a₁₂ b₁ b₂ b₁₂ z : ℝ) :
    HasDerivAt (expSum3 c₀ c₁ c₂ c₁₂ a₁ a₂ a₁₂ b₁ b₂ b₁₂)
      (expSum3 0 (c₁ * a₁) (c₂ * a₂) (c₁₂ * a₁₂) a₁ a₂ a₁₂ b₁ b₂ b₁₂ z) z := by
  have haff : ∀ a b c, HasDerivAt (fun y ↦ c * Real.exp (a * y + b))
      (c * a * Real.exp (a * z + b)) z := fun a b c ↦ by
    have hlin : HasDerivAt (fun y ↦ a * y + b) a z := by
      simpa using ((hasDerivAt_id z).const_mul a).add_const b
    exact hasDerivAt_congr (((Real.hasDerivAt_exp _).comp z hlin).const_mul c)
      (fun _ ↦ rfl) (by ring)
  refine hasDerivAt_congr
    ((((hasDerivAt_const z c₀).add (haff a₁ b₁ c₁)).add (haff a₂ b₂ c₂)).add
      (haff a₁₂ b₁₂ c₁₂))
    (fun y ↦ by simp only [expSum3, Pi.add_apply]) (by simp only [expSum3])

private def tauF (q₁ q₂ ε₁ ε₂ t₁ t₂ x t : ℝ) : ℝ :=
  let ξ₁ := solitonPhase q₁ ε₁ t₁ x t
  let ξ₂ := solitonPhase q₂ ε₂ t₂ x t
  let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  1 + Real.exp (2 * ξ₁ - φ) + Real.exp (2 * ξ₂ - φ) + Real.exp (2 * ξ₁ + 2 * ξ₂)

private def tauJet (q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ) (m n : ℕ) (x t : ℝ) : ℝ :=
  let ξ₁ := solitonPhase q₁ ε₁ t₁ x t
  let ξ₂ := solitonPhase q₂ ε₂ t₂ x t
  let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  let k₁ := 2 * q₁
  let k₂ := 2 * q₂
  let μ₁ := -2 * solitonFreq ε₁ q₁
  let μ₂ := -2 * solitonFreq ε₂ q₂
  (if m = 0 ∧ n = 0 then 1 else 0) +
    k₁ ^ m * μ₁ ^ n * Real.exp (2 * ξ₁ - φ) +
    k₂ ^ m * μ₂ ^ n * Real.exp (2 * ξ₂ - φ) +
    (k₁ + k₂) ^ m * (μ₁ + μ₂) ^ n * Real.exp (2 * ξ₁ + 2 * ξ₂)

private theorem tauJet_zero_zero (q₁ q₂ ε₁ ε₂ t₁ t₂ x t : ℝ) :
    tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t = tauF q₁ q₂ ε₁ ε₂ t₁ t₂ x t := by simp [tauJet, tauF]

private theorem tauJet_zero_zero_pos (q₁ q₂ ε₁ ε₂ t₁ t₂ x t : ℝ) :
    0 < tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t := by rw [tauJet_zero_zero]; dsimp [tauF]; positivity

private theorem hasDerivAt_tauJet_x (q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ) (m n : ℕ) (x t : ℝ) :
    HasDerivAt (fun x' ↦ tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ m n x' t)
      (tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ (m + 1) n x t) x := by
  let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  let w₁ := solitonFreq ε₁ q₁; let w₂ := solitonFreq ε₂ q₂
  let k₁ := 2 * q₁; let k₂ := 2 * q₂; let μ₁ := -2 * w₁; let μ₂ := -2 * w₂
  refine hasDerivAt_congr
    (hasDerivAt_expSum3 (if m = 0 ∧ n = 0 then 1 else 0) (k₁ ^ m * μ₁ ^ n) (k₂ ^ m * μ₂ ^ n)
      ((k₁ + k₂) ^ m * (μ₁ + μ₂) ^ n) k₁ k₂ (k₁ + k₂) (-2 * w₁ * (t - t₁) - φ)
      (-2 * w₂ * (t - t₂) - φ) (-2 * w₁ * (t - t₁) - 2 * w₂ * (t - t₂)) x) (fun y ↦ ?_) ?_
  · simp only [tauJet, expSum3, solitonPhase]; dsimp only [w₁, w₂, k₁, k₂, μ₁, μ₂]
    rw [show 2 * (q₁ * y - solitonFreq ε₁ q₁ * (t - t₁)) - φ =
        2 * q₁ * y + (-2 * solitonFreq ε₁ q₁ * (t - t₁) - φ) by ring,
      show 2 * (q₂ * y - solitonFreq ε₂ q₂ * (t - t₂)) - φ =
        2 * q₂ * y + (-2 * solitonFreq ε₂ q₂ * (t - t₂) - φ) by ring,
      show 2 * (q₁ * y - solitonFreq ε₁ q₁ * (t - t₁)) +
          2 * (q₂ * y - solitonFreq ε₂ q₂ * (t - t₂)) =
        (2 * q₁ + 2 * q₂) * y +
          (-2 * solitonFreq ε₁ q₁ * (t - t₁) - 2 * solitonFreq ε₂ q₂ * (t - t₂)) by ring]
  · simp only [tauJet, expSum3, solitonPhase, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      false_and, ↓reduceIte, pow_succ, zero_add]
    dsimp only [w₁, w₂, k₁, k₂, μ₁, μ₂]
    rw [show 2 * (q₁ * x - solitonFreq ε₁ q₁ * (t - t₁)) - φ =
        2 * q₁ * x + (-2 * solitonFreq ε₁ q₁ * (t - t₁) - φ) by ring,
      show 2 * (q₂ * x - solitonFreq ε₂ q₂ * (t - t₂)) - φ =
        2 * q₂ * x + (-2 * solitonFreq ε₂ q₂ * (t - t₂) - φ) by ring,
      show 2 * (q₁ * x - solitonFreq ε₁ q₁ * (t - t₁)) +
          2 * (q₂ * x - solitonFreq ε₂ q₂ * (t - t₂)) =
        (2 * q₁ + 2 * q₂) * x +
          (-2 * solitonFreq ε₁ q₁ * (t - t₁) - 2 * solitonFreq ε₂ q₂ * (t - t₂)) by ring]; ring

private theorem hasDerivAt_tauJet_t (q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ) (m n : ℕ) (x t : ℝ) :
    HasDerivAt (fun t' ↦ tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ m n x t')
      (tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ m (n + 1) x t) t := by
  let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  let w₁ := solitonFreq ε₁ q₁; let w₂ := solitonFreq ε₂ q₂
  let k₁ := 2 * q₁; let k₂ := 2 * q₂; let μ₁ := -2 * w₁; let μ₂ := -2 * w₂
  refine hasDerivAt_congr
    (hasDerivAt_expSum3 (if m = 0 ∧ n = 0 then 1 else 0) (k₁ ^ m * μ₁ ^ n) (k₂ ^ m * μ₂ ^ n)
      ((k₁ + k₂) ^ m * (μ₁ + μ₂) ^ n) μ₁ μ₂ (μ₁ + μ₂) (2 * q₁ * x + 2 * w₁ * t₁ - φ)
      (2 * q₂ * x + 2 * w₂ * t₂ - φ) (2 * q₁ * x + 2 * w₁ * t₁ + 2 * q₂ * x + 2 * w₂ * t₂) t)
    (fun y ↦ ?_) ?_
  · simp only [tauJet, expSum3, solitonPhase]; dsimp only [w₁, w₂, k₁, k₂, μ₁, μ₂]
    rw [show 2 * (q₁ * x - solitonFreq ε₁ q₁ * (y - t₁)) - φ =
        -2 * solitonFreq ε₁ q₁ * y + (2 * q₁ * x + 2 * solitonFreq ε₁ q₁ * t₁ - φ) by ring,
      show 2 * (q₂ * x - solitonFreq ε₂ q₂ * (y - t₂)) - φ =
        -2 * solitonFreq ε₂ q₂ * y + (2 * q₂ * x + 2 * solitonFreq ε₂ q₂ * t₂ - φ) by ring,
      show 2 * (q₁ * x - solitonFreq ε₁ q₁ * (y - t₁)) +
          2 * (q₂ * x - solitonFreq ε₂ q₂ * (y - t₂)) =
        (-2 * solitonFreq ε₁ q₁ + -2 * solitonFreq ε₂ q₂) * y +
          (2 * q₁ * x + 2 * solitonFreq ε₁ q₁ * t₁ +
            2 * q₂ * x + 2 * solitonFreq ε₂ q₂ * t₂) by ring]
  · simp only [tauJet, expSum3, solitonPhase, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, pow_succ, zero_add]
    dsimp only [w₁, w₂, k₁, k₂, μ₁, μ₂]
    rw [show 2 * (q₁ * x - solitonFreq ε₁ q₁ * (t - t₁)) - φ =
        -2 * solitonFreq ε₁ q₁ * t + (2 * q₁ * x + 2 * solitonFreq ε₁ q₁ * t₁ - φ) by ring,
      show 2 * (q₂ * x - solitonFreq ε₂ q₂ * (t - t₂)) - φ =
        -2 * solitonFreq ε₂ q₂ * t + (2 * q₂ * x + 2 * solitonFreq ε₂ q₂ * t₂ - φ) by ring,
      show 2 * (q₁ * x - solitonFreq ε₁ q₁ * (t - t₁)) +
          2 * (q₂ * x - solitonFreq ε₂ q₂ * (t - t₂)) =
        (-2 * solitonFreq ε₁ q₁ + -2 * solitonFreq ε₂ q₂) * t +
          (2 * q₁ * x + 2 * solitonFreq ε₁ q₁ * t₁ +
            2 * q₂ * x + 2 * solitonFreq ε₂ q₂ * t₂) by ring]; ring

private def tauRatio (q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ) (m n : ℕ) (x t : ℝ) : ℝ :=
  tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ m n x t / tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t

private theorem contDiff_tauRatio_x (q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ) (m n : ℕ) (t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ m n x t) := by
  have hjet : ∀ a b, ContDiff ℝ 2 (fun x ↦ tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ a b x t) := fun a b ↦ by
    unfold tauJet solitonPhase; fun_prop
  exact (hjet m n).div (hjet 0 0) fun x ↦ (tauJet_zero_zero_pos q₁ q₂ ε₁ ε₂ t₁ t₂ x t).ne'

private theorem hasDerivAt_tauRatio_x (q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ) (m n : ℕ) (x t : ℝ) :
    HasDerivAt (fun x' ↦ tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ m n x' t)
      (tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ (m + 1) n x t -
        tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ m n x t * tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x t) x := by
  have hf := (tauJet_zero_zero_pos q₁ q₂ ε₁ ε₂ t₁ t₂ x t).ne'
  refine hasDerivAt_congr
    ((hasDerivAt_tauJet_x q₁ q₂ ε₁ ε₂ t₁ t₂ m n x t).div
      (hasDerivAt_tauJet_x q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t) hf)
    (fun _ ↦ rfl) (by dsimp [tauRatio]; field_simp [hf])

private theorem hasDerivAt_tauRatio_t (q₁ q₂ ε₁ ε₂ t₁ t₂ : ℝ) (m n : ℕ) (x t : ℝ) :
    HasDerivAt (fun t' ↦ tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ m n x t')
      (tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ m (n + 1) x t -
        tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ m n x t * tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 0 1 x t) t := by
  have hf := (tauJet_zero_zero_pos q₁ q₂ ε₁ ε₂ t₁ t₂ x t).ne'
  refine hasDerivAt_congr
    ((hasDerivAt_tauJet_t q₁ q₂ ε₁ ε₂ t₁ t₂ m n x t).div
      (hasDerivAt_tauJet_t q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t) hf)
    (fun _ ↦ rfl) (by dsimp [tauRatio]; field_simp [hf])

private theorem tauF_eq_four_exp_mul_cosh_sinh (q₁ q₂ ε₁ ε₂ t₁ t₂ x t : ℝ) :
    let ξ₁ := solitonPhase q₁ ε₁ t₁ x t
    let ξ₂ := solitonPhase q₂ ε₂ t₂ x t
    let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
    tauF q₁ q₂ ε₁ ε₂ t₁ t₂ x t =
      4 * Real.exp (ξ₁ + ξ₂ - φ / 2) *
        (Real.cosh (φ / 2) * Real.cosh ξ₁ * Real.cosh ξ₂ +
          Real.sinh (φ / 2) * Real.sinh ξ₁ * Real.sinh ξ₂) := by
  dsimp only [tauF]
  set ξ₁ := solitonPhase q₁ ε₁ t₁ x t; set ξ₂ := solitonPhase q₂ ε₂ t₂ x t
  set φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  set e₁ := Real.exp ξ₁; set e₂ := Real.exp ξ₂; set p := Real.exp (φ / 2)
  have he₁ : e₁ ≠ 0 := (Real.exp_pos ξ₁).ne'
  have he₂ : e₂ ≠ 0 := (Real.exp_pos ξ₂).ne'
  have hp : p ≠ 0 := (Real.exp_pos (φ / 2)).ne'
  have hexp1 : Real.exp (2 * ξ₁ - φ) = e₁ ^ 2 / p ^ 2 := by
    rw [show 2 * ξ₁ - φ = (ξ₁ + ξ₁) - (φ / 2 + φ / 2) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_add]; ring
  have hexp2 : Real.exp (2 * ξ₂ - φ) = e₂ ^ 2 / p ^ 2 := by
    rw [show 2 * ξ₂ - φ = (ξ₂ + ξ₂) - (φ / 2 + φ / 2) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_add]; ring
  have hexp12 : Real.exp (2 * ξ₁ + 2 * ξ₂) = e₁ ^ 2 * e₂ ^ 2 := by
    rw [show 2 * ξ₁ + 2 * ξ₂ = (ξ₁ + ξ₁) + (ξ₂ + ξ₂) by ring,
      Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [hexp1, hexp2, hexp12, show Real.exp (ξ₁ + ξ₂ - φ / 2) = e₁ * e₂ / p by
      rw [Real.exp_sub, Real.exp_add],
    Real.cosh_eq, Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq,
    Real.exp_neg, Real.exp_neg, Real.exp_neg, inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
  change 1 + e₁ ^ 2 / p ^ 2 + e₂ ^ 2 / p ^ 2 + e₁ ^ 2 * e₂ ^ 2 =
    4 * (e₁ * e₂ / p) *
      (((p + (1 / p)) / 2) * ((e₁ + (1 / e₁)) / 2) * ((e₂ + (1 / e₂)) / 2) +
        ((p - (1 / p)) / 2) * ((e₁ - (1 / e₁)) / 2) * ((e₂ - (1 / e₂)) / 2))
  field_simp [he₁, he₂, hp]; ring

private theorem boussinesqTwoSoliton_eq_tauRatio (q₁ q₂ ε₁ ε₂ t₁ t₂ x t : ℝ) :
    boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂ x t =
      tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x t - (tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x t) ^ 2 := by
  let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  let C₀ := Real.cosh (φ / 2); let S₀ := Real.sinh (φ / 2)
  let ξ₁ : ℝ → ℝ := fun x' ↦ solitonPhase q₁ ε₁ t₁ x' t
  let ξ₂ : ℝ → ℝ := fun x' ↦ solitonPhase q₂ ε₂ t₂ x' t
  let E : ℝ → ℝ := fun x' ↦ 4 * Real.exp (ξ₁ x' + ξ₂ x' - φ / 2)
  let D : ℝ → ℝ := fun x' ↦
    C₀ * Real.cosh (ξ₁ x') * Real.cosh (ξ₂ x') + S₀ * Real.sinh (ξ₁ x') * Real.sinh (ξ₂ x')
  let D₁ : ℝ → ℝ := fun x' ↦
    q₁ * (C₀ * Real.sinh (ξ₁ x') * Real.cosh (ξ₂ x') +
        S₀ * Real.cosh (ξ₁ x') * Real.sinh (ξ₂ x')) +
      q₂ * (C₀ * Real.cosh (ξ₁ x') * Real.sinh (ξ₂ x') +
        S₀ * Real.sinh (ξ₁ x') * Real.cosh (ξ₂ x'))
  let D₂ : ℝ → ℝ := fun x' ↦
    (q₁ ^ 2 + q₂ ^ 2) * (C₀ * Real.cosh (ξ₁ x') * Real.cosh (ξ₂ x') +
        S₀ * Real.sinh (ξ₁ x') * Real.sinh (ξ₂ x')) +
      2 * q₁ * q₂ * (C₀ * Real.sinh (ξ₁ x') * Real.sinh (ξ₂ x') +
        S₀ * Real.cosh (ξ₁ x') * Real.cosh (ξ₂ x'))
  have hξ₁_d : ∀ x', HasDerivAt ξ₁ q₁ x' := fun x' ↦ by
    dsimp [ξ₁, solitonPhase]
    simpa using ((hasDerivAt_id x').const_mul q₁).sub_const (solitonFreq ε₁ q₁ * (t - t₁))
  have hξ₂_d : ∀ x', HasDerivAt ξ₂ q₂ x' := fun x' ↦ by
    dsimp [ξ₂, solitonPhase]
    simpa using ((hasDerivAt_id x').const_mul q₂).sub_const (solitonFreq ε₂ q₂ * (t - t₂))
  have hE_d : ∀ x', HasDerivAt E ((q₁ + q₂) * E x') x' := fun x' ↦ by
    have hlin := ((hξ₁_d x').add (hξ₂_d x')).sub_const (φ / 2)
    refine hasDerivAt_congr (((Real.hasDerivAt_exp _).comp x' hlin).const_mul 4)
      (fun _ ↦ by simp only [E, Pi.add_apply, Function.comp_apply])
      (by simp only [E, Pi.add_apply]; ring)
  have hD_d : ∀ x', HasDerivAt D (D₁ x') x' := fun x' ↦ by
    have hc₁ := (Real.hasDerivAt_cosh _).comp x' (hξ₁_d x')
    have hs₁ := (Real.hasDerivAt_sinh _).comp x' (hξ₁_d x')
    have hc₂ := (Real.hasDerivAt_cosh _).comp x' (hξ₂_d x')
    have hs₂ := (Real.hasDerivAt_sinh _).comp x' (hξ₂_d x')
    refine hasDerivAt_congr (((hc₁.const_mul C₀).mul hc₂).add ((hs₁.const_mul S₀).mul hs₂))
      (fun _ ↦ by simp only [D, Pi.add_apply, Pi.mul_apply, Function.comp_apply])
      (by simp only [D₁, Function.comp_apply]; ring)
  have hD₁_d : ∀ x', HasDerivAt D₁ (D₂ x') x' := fun x' ↦ by
    have hc₁ := (Real.hasDerivAt_cosh _).comp x' (hξ₁_d x')
    have hs₁ := (Real.hasDerivAt_sinh _).comp x' (hξ₁_d x')
    have hc₂ := (Real.hasDerivAt_cosh _).comp x' (hξ₂_d x')
    have hs₂ := (Real.hasDerivAt_sinh _).comp x' (hξ₂_d x')
    have ha := ((hs₁.const_mul C₀).mul hc₂).add ((hc₁.const_mul S₀).mul hs₂)
    have hb := ((hc₁.const_mul C₀).mul hs₂).add ((hs₁.const_mul S₀).mul hc₂)
    refine hasDerivAt_congr ((ha.const_mul q₁).add (hb.const_mul q₂))
      (fun _ ↦ by simp only [D₁, Pi.add_apply, Pi.mul_apply, Function.comp_apply])
      (by simp only [D₂, Function.comp_apply]; ring)
  have hf0_eq : ∀ x', tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x' t = E x' * D x' := fun x' ↦ by
    rw [tauJet_zero_zero]; exact tauF_eq_four_exp_mul_cosh_sinh q₁ q₂ ε₁ ε₂ t₁ t₂ x' t
  have hf1_eq : ∀ x',
      tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x' t = E x' * ((q₁ + q₂) * D x' + D₁ x') := fun x' ↦ by
    have hL := hasDerivAt_tauJet_x q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x' t
    rw [funext hf0_eq] at hL; rw [hL.unique ((hE_d x').mul (hD_d x'))]; ring
  have hf2_eq : tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x t =
      E x * ((q₁ + q₂) ^ 2 * D x + 2 * (q₁ + q₂) * D₁ x + D₂ x) := by
    have hL := hasDerivAt_tauJet_x q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x t
    rw [funext hf1_eq] at hL
    rw [hL.unique ((hE_d x).mul (((hD_d x).const_mul (q₁ + q₂)).add (hD₁_d x)))]; ring
  have hE_ne : E x ≠ 0 := by dsimp [E]; positivity
  have hD_ne : D x ≠ 0 := right_ne_zero_of_mul
    (hf0_eq x ▸ (tauJet_zero_zero_pos q₁ q₂ ε₁ ε₂ t₁ t₂ x t).ne')
  have hratio_red :
      tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x t - (tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x t) ^ 2 =
        (D x * D₂ x - D₁ x ^ 2) / D x ^ 2 := by
    dsimp [tauRatio]; rw [hf0_eq x, hf1_eq x, hf2_eq]; field_simp [hE_ne, hD_ne]; ring
  rw [hratio_red]
  set C₁ := Real.cosh (ξ₁ x); set S₁ := Real.sinh (ξ₁ x)
  set C₂ := Real.cosh (ξ₂ x); set S₂ := Real.sinh (ξ₂ x)
  have h0 := Real.cosh_sq_sub_sinh_sq (φ / 2)
  have h1 := Real.cosh_sq_sub_sinh_sq (ξ₁ x); have h2 := Real.cosh_sq_sub_sinh_sq (ξ₂ x)
  have hnum_id : D x * D₂ x - D₁ x ^ 2 =
      q₁ ^ 2 * C₂ ^ 2 + q₂ ^ 2 * C₁ ^ 2 + twoSolitonCoupling q₁ q₂ ε₁ ε₂ := by
    change (C₀ * C₁ * C₂ + S₀ * S₁ * S₂) *
        ((q₁ ^ 2 + q₂ ^ 2) * (C₀ * C₁ * C₂ + S₀ * S₁ * S₂) +
          2 * q₁ * q₂ * (C₀ * S₁ * S₂ + S₀ * C₁ * C₂)) -
        (q₁ * (C₀ * S₁ * C₂ + S₀ * C₁ * S₂) +
          q₂ * (C₀ * C₁ * S₂ + S₀ * S₁ * C₂)) ^ 2 =
      q₁ ^ 2 * C₂ ^ 2 + q₂ ^ 2 * C₁ ^ 2 +
        S₀ * ((q₁ ^ 2 + q₂ ^ 2) * S₀ + 2 * q₁ * q₂ * C₀)
    linear_combination
      (q₁ ^ 2 * C₂ ^ 2 + q₂ ^ 2 * C₁ ^ 2) * h0 +
      (q₁ ^ 2 * (C₀ ^ 2 * C₂ ^ 2 - S₀ ^ 2 * S₂ ^ 2) + q₂ ^ 2 * S₀ ^ 2 +
        2 * q₁ * q₂ * C₀ * S₀ * (C₂ ^ 2 - S₂ ^ 2)) * h1 +
      (q₂ ^ 2 * (C₀ ^ 2 * C₁ ^ 2 - S₀ ^ 2 * S₁ ^ 2) + q₁ ^ 2 * S₀ ^ 2 +
        2 * q₁ * q₂ * C₀ * S₀) * h2
  rw [hnum_id, boussinesqTwoSoliton_def]
  have hC₁ : C₁ ≠ 0 := (Real.cosh_pos (ξ₁ x)).ne'
  have hC₂ : C₂ ≠ 0 := (Real.cosh_pos (ξ₂ x)).ne'
  have hden_ne : C₀ + S₀ * Real.tanh (ξ₁ x) * Real.tanh (ξ₂ x) ≠ 0 :=
    (twoSolitonDenomRoot_pos (ξ₁ x) (ξ₂ x) φ).ne'
  have hD_tanh : D x = C₁ * C₂ * (C₀ + S₀ * Real.tanh (ξ₁ x) * Real.tanh (ξ₂ x)) := by
    change C₀ * C₁ * C₂ + S₀ * S₁ * S₂ =
      C₁ * C₂ * (C₀ + S₀ * Real.tanh (ξ₁ x) * Real.tanh (ξ₂ x))
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    change C₀ * C₁ * C₂ + S₀ * S₁ * S₂ = C₁ * C₂ * (C₀ + S₀ * (S₁ / C₁) * (S₂ / C₂))
    field_simp [hC₁, hC₂]
  change (q₁ ^ 2 * (Real.sech (ξ₁ x)) ^ 2 + q₂ ^ 2 * (Real.sech (ξ₂ x)) ^ 2 +
      twoSolitonCoupling q₁ q₂ ε₁ ε₂ * (Real.sech (ξ₁ x)) ^ 2 * (Real.sech (ξ₂ x)) ^ 2) /
    (C₀ + S₀ * Real.tanh (ξ₁ x) * Real.tanh (ξ₂ x)) ^ 2 =
    (q₁ ^ 2 * C₂ ^ 2 + q₂ ^ 2 * C₁ ^ 2 + twoSolitonCoupling q₁ q₂ ε₁ ε₂) / D x ^ 2
  rw [hD_tanh, Real.sech_def, Real.sech_def, inv_eq_one_div, inv_eq_one_div]
  change (q₁ ^ 2 * (1 / C₁) ^ 2 + q₂ ^ 2 * (1 / C₂) ^ 2 +
      twoSolitonCoupling q₁ q₂ ε₁ ε₂ * (1 / C₁) ^ 2 * (1 / C₂) ^ 2) /
    (C₀ + S₀ * Real.tanh (ξ₁ x) * Real.tanh (ξ₂ x)) ^ 2 = _
  field_simp [hC₁, hC₂, hden_ne]

/-- Strict positivity of Hirota's two-soliton wave field `boussinesqTwoSoliton` for positive
wavenumbers `0 < q₁` and `0 < q₂` at every point `(x, t) : ℝ × ℝ`. -/
theorem boussinesqTwoSoliton_pos {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (ε₁ ε₂ t₁ t₂ x t : ℝ) :
    0 < boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂ x t := by
  rw [boussinesqTwoSoliton_eq_tauRatio]
  dsimp only [tauRatio]
  have hf₀ : 0 < tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t :=
    tauJet_zero_zero_pos q₁ q₂ ε₁ ε₂ t₁ t₂ x t
  have hdiv :
      tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x t / tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t -
        (tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x t / tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t) ^ 2 =
      (tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t * tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x t -
        tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x t ^ 2) / tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t ^ 2 := by
    field_simp [hf₀.ne']
  rw [hdiv]
  refine div_pos ?_ (sq_pos_of_pos hf₀)
  dsimp only [tauJet]
  simp only [and_self, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, false_and, pow_zero,
    pow_one, one_mul, mul_one, zero_add]
  set A := Real.exp (2 * solitonPhase q₁ ε₁ t₁ x t - twoSolitonPhaseShift q₁ q₂ ε₁ ε₂)
  set B := Real.exp (2 * solitonPhase q₂ ε₂ t₂ x t - twoSolitonPhaseShift q₁ q₂ ε₁ ε₂)
  set C := Real.exp (2 * solitonPhase q₁ ε₁ t₁ x t + 2 * solitonPhase q₂ ε₂ t₂ x t)
  have hnum :
      (1 + A + B + C) * ((2 * q₁) ^ 2 * A + (2 * q₂) ^ 2 * B + (2 * q₁ + 2 * q₂) ^ 2 * C) -
        (2 * q₁ * A + 2 * q₂ * B + (2 * q₁ + 2 * q₂) * C) ^ 2 =
      4 * (q₁ ^ 2 * A + q₂ ^ 2 * B + (q₁ + q₂) ^ 2 * C + (q₁ - q₂) ^ 2 * A * B +
        q₂ ^ 2 * A * C + q₁ ^ 2 * B * C) := by ring
  rw [hnum]
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hC : 0 < C := Real.exp_pos _
  have h1 : 0 < q₁ ^ 2 * A + q₂ ^ 2 * B :=
    add_pos (mul_pos (sq_pos_of_pos hq₁) hA) (mul_pos (sq_pos_of_pos hq₂) hB)
  have h2 : 0 ≤ (q₁ + q₂) ^ 2 * C + (q₁ - q₂) ^ 2 * A * B + q₂ ^ 2 * A * C +
      q₁ ^ 2 * B * C := by positivity
  linarith

private theorem hirota_bilinear_tauJet {q₁ q₂ ε₁ ε₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hne : (q₁, ε₁) ≠ (q₂, ε₂)) (t₁ t₂ x t : ℝ) :
    let f := tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x t
    let ft := tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 1 x t
    let ftt := tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 2 x t
    let fx := tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x t
    let fxx := tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x t
    let fxxx := tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 3 0 x t
    let fxxxx := tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 4 0 x t
    (f * ftt - ft ^ 2) - (f * fxx - fx ^ 2) -
      (f * fxxxx - 4 * fx * fxxx + 3 * fxx ^ 2) = 0 := by
  dsimp only [tauJet]
  set ξ₁ := solitonPhase q₁ ε₁ t₁ x t; set ξ₂ := solitonPhase q₂ ε₂ t₂ x t
  set φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  set k₁ := 2 * q₁; set k₂ := 2 * q₂
  set μ₁ := -2 * solitonFreq ε₁ q₁; set μ₂ := -2 * solitonFreq ε₂ q₂
  set U₁ := Real.exp (2 * ξ₁ - φ); set U₂ := Real.exp (2 * ξ₂ - φ); set M := Real.exp (2 * φ)
  have hU12 : Real.exp (2 * ξ₁ + 2 * ξ₂) = M * U₁ * U₂ := by
    dsimp [M, U₁, U₂]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hdisp1 : μ₁ ^ 2 = k₁ ^ 2 + k₁ ^ 4 := by
    have hw1 := solitonFreq_sq hε₁ q₁; dsimp [μ₁, k₁]; linear_combination 4 * hw1
  have hdisp2 : μ₂ ^ 2 = k₂ ^ 2 + k₂ ^ 4 := by
    have hw2 := solitonFreq_sq hε₂ q₂; dsimp [μ₂, k₂]; linear_combination 4 * hw2
  have hM_eq : M * twoSolitonShiftDen q₁ q₂ ε₁ ε₂ = twoSolitonShiftNum q₁ q₂ ε₁ ε₂ := by
    have hden_ne := (twoSolitonShiftDen_pos hq₁ hq₂ ε₁ ε₂).ne'
    dsimp [M, φ]; rw [exp_two_mul_twoSolitonPhaseShift hq₁ hq₂ hne]
    exact div_mul_cancel₀ _ hden_ne
  have h12 :
      M * ((μ₁ + μ₂) ^ 2 - (k₁ + k₂) ^ 2 - (k₁ + k₂) ^ 4) +
        ((μ₁ - μ₂) ^ 2 - (k₁ - k₂) ^ 2 - (k₁ - k₂) ^ 4) = 0 := by
    have hv1 := solitonSpeed_sq q₁; have hv2 := solitonSpeed_sq q₂
    have hP_plus : (μ₁ + μ₂) ^ 2 - (k₁ + k₂) ^ 2 - (k₁ + k₂) ^ 4 =
        -4 * q₁ * q₂ * twoSolitonShiftDen q₁ q₂ ε₁ ε₂ := by
      dsimp [μ₁, μ₂, k₁, k₂, solitonFreq, twoSolitonShiftDen]
      linear_combination
        4 * q₁ * (q₁ + q₂) * solitonSpeed q₁ ^ 2 * hε₁ +
        4 * q₂ * (q₁ + q₂) * solitonSpeed q₂ ^ 2 * hε₂ +
        4 * q₁ * (q₁ + q₂) * hv1 + 4 * q₂ * (q₁ + q₂) * hv2
    have hP_minus : (μ₁ - μ₂) ^ 2 - (k₁ - k₂) ^ 2 - (k₁ - k₂) ^ 4 =
        4 * q₁ * q₂ * twoSolitonShiftNum q₁ q₂ ε₁ ε₂ := by
      dsimp [μ₁, μ₂, k₁, k₂, solitonFreq, twoSolitonShiftNum]
      linear_combination
        4 * q₁ * (q₁ - q₂) * solitonSpeed q₁ ^ 2 * hε₁ +
        4 * q₂ * (q₂ - q₁) * solitonSpeed q₂ ^ 2 * hε₂ +
        4 * q₁ * (q₁ - q₂) * hv1 + 4 * q₂ * (q₂ - q₁) * hv2
    rw [hP_plus, hP_minus]; linear_combination -4 * q₁ * q₂ * hM_eq
  rw [hU12]
  simp only [and_self, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, and_false, false_and,
    pow_zero, pow_one, one_mul, mul_one, zero_add]
  linear_combination
    (U₁ + M * U₁ * U₂ ^ 2) * hdisp1 +
    (U₂ + M * U₁ ^ 2 * U₂) * hdisp2 +
    (U₁ * U₂) * h12

private theorem iteratedDeriv_two_of_hasDerivAt {f f₁ f₂ : ℝ → ℝ}
    (h1 : ∀ z, HasDerivAt f (f₁ z) z) (h2 : ∀ z, HasDerivAt f₁ (f₂ z) z) (z : ℝ) :
    iteratedDeriv 2 f z = f₂ z := by
  have hd1 : deriv f = f₁ := funext fun y ↦ (h1 y).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact (h2 z).deriv

private theorem iteratedDeriv_two_iteratedDeriv_two (g : ℝ → ℝ) :
    iteratedDeriv 2 (iteratedDeriv 2 g) = iteratedDeriv 4 g := by
  have h2 (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2 (iteratedDeriv 2 g), h2 g, show (4 : ℕ) = (2 + 1) + 1 from rfl,
    iteratedDeriv_succ, iteratedDeriv_succ, h2 g]

/-- Hirota's two-soliton profile `boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂` solves the dimensionless
classical Boussinesq equation `∂_t² η = ∂_x² η + 6 ∂_x²(η²) + ∂_x⁴ η` for all positive
wavenumbers `0 < q₁`, `0 < q₂`, propagation signs `ε₁² = 1`, `ε₂² = 1`, distinct pairs
`(q₁, ε₁) ≠ (q₂, ε₂)`, and phase reference times `t₁, t₂ : ℝ`. -/
theorem solvesClassicalBoussinesq_boussinesqTwoSoliton {q₁ q₂ ε₁ ε₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hne : (q₁, ε₁) ≠ (q₂, ε₂)) (t₁ t₂ : ℝ) :
    SolvesClassicalBoussinesq (boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂) := by
  let R := tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂
  let u := boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂
  have hsmooth := contDiff_boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂
  have hx_reg : ∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ u x t) := fun t ↦
    (hsmooth.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  have ht_reg : ∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ u x t) := fun x ↦
    (hsmooth.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hx_reg, ht_reg, fun x t ↦ ?_⟩
  let ux₁ : ℝ → ℝ → ℝ := fun x' t' ↦
    R 3 0 x' t' - 3 * R 2 0 x' t' * R 1 0 x' t' + 2 * (R 1 0 x' t') ^ 3
  let ux₂ : ℝ → ℝ → ℝ := fun x' t' ↦
    R 4 0 x' t' - 4 * R 3 0 x' t' * R 1 0 x' t' - 3 * (R 2 0 x' t') ^ 2 +
      12 * R 2 0 x' t' * (R 1 0 x' t') ^ 2 - 6 * (R 1 0 x' t') ^ 4
  let v : ℝ → ℝ → ℝ := fun x' t' ↦ R 0 2 x' t' - (R 0 1 x' t') ^ 2
  let vx₁ : ℝ → ℝ → ℝ := fun x' t' ↦
    R 1 2 x' t' - R 0 2 x' t' * R 1 0 x' t' - 2 * R 0 1 x' t' * R 1 1 x' t' +
      2 * (R 0 1 x' t') ^ 2 * R 1 0 x' t'
  let vx₂ : ℝ → ℝ → ℝ := fun x' t' ↦
    R 2 2 x' t' - 2 * R 1 2 x' t' * R 1 0 x' t' - R 0 2 x' t' * R 2 0 x' t' +
      2 * R 0 2 x' t' * (R 1 0 x' t') ^ 2 - 2 * (R 1 1 x' t') ^ 2 -
      2 * R 0 1 x' t' * R 2 1 x' t' + 8 * R 0 1 x' t' * R 1 1 x' t' * R 1 0 x' t' +
      2 * (R 0 1 x' t') ^ 2 * R 2 0 x' t' - 6 * (R 0 1 x' t') ^ 2 * (R 1 0 x' t') ^ 2
  let ut₁ : ℝ → ℝ → ℝ := fun x' t' ↦
    R 2 1 x' t' - R 2 0 x' t' * R 0 1 x' t' - 2 * R 1 0 x' t' * R 1 1 x' t' +
      2 * (R 1 0 x' t') ^ 2 * R 0 1 x' t'
  have hu_eq : ∀ x' t', u x' t' = R 2 0 x' t' - (R 1 0 x' t') ^ 2 :=
    fun x' t' ↦ boussinesqTwoSoliton_eq_tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ x' t'
  have h_ut1 : ∀ t', HasDerivAt (fun s ↦ u x s) (ut₁ x t') t' := fun t' ↦ by
    have h20 := hasDerivAt_tauRatio_t q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x t'
    have h10 := hasDerivAt_tauRatio_t q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x t'
    refine hasDerivAt_congr (h20.sub (h10.mul h10))
      (fun y ↦ by rw [hu_eq x y]; simp only [R, Pi.sub_apply, Pi.mul_apply]; ring)
      (by dsimp [ut₁, R]; ring)
  have h_ut2 : ∀ t', HasDerivAt (fun s ↦ ut₁ x s) (vx₂ x t') t' := fun t' ↦ by
    have h21 := hasDerivAt_tauRatio_t q₁ q₂ ε₁ ε₂ t₁ t₂ 2 1 x t'
    have h20 := hasDerivAt_tauRatio_t q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x t'
    have h01 := hasDerivAt_tauRatio_t q₁ q₂ ε₁ ε₂ t₁ t₂ 0 1 x t'
    have h10 := hasDerivAt_tauRatio_t q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x t'
    have h11 := hasDerivAt_tauRatio_t q₁ q₂ ε₁ ε₂ t₁ t₂ 1 1 x t'
    refine hasDerivAt_congr
      (((h21.sub (h20.mul h01)).sub ((h10.mul h11).const_mul 2)).add
        (((h10.mul h10).mul h01).const_mul 2))
      (fun y ↦ by simp only [ut₁, R, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
      (by dsimp [vx₂, R]; ring)
  have h_vx1 : ∀ x', HasDerivAt (fun y ↦ v y t) (vx₁ x' t) x' := fun x' ↦ by
    have h02 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 0 2 x' t
    have h01 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 0 1 x' t
    refine hasDerivAt_congr (h02.sub (h01.mul h01))
      (fun y ↦ by simp only [v, R, Pi.sub_apply, Pi.mul_apply]; ring)
      (by dsimp [vx₁, R]; ring)
  have h_vx2 : ∀ x', HasDerivAt (fun y ↦ vx₁ y t) (vx₂ x' t) x' := fun x' ↦ by
    have h12 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 1 2 x' t
    have h02 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 0 2 x' t
    have h10 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x' t
    have h01 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 0 1 x' t
    have h11 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 1 1 x' t
    refine hasDerivAt_congr
      (((h12.sub (h02.mul h10)).sub ((h01.mul h11).const_mul 2)).add
        (((h01.mul h01).mul h10).const_mul 2))
      (fun y ↦ by simp only [vx₁, R, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
      (by dsimp [vx₂, R]; ring)
  have h_ux1 : ∀ x', HasDerivAt (fun y ↦ u y t) (ux₁ x' t) x' := fun x' ↦ by
    have h20 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x' t
    have h10 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x' t
    refine hasDerivAt_congr (h20.sub (h10.mul h10))
      (fun y ↦ by rw [hu_eq y t]; simp only [R, Pi.sub_apply, Pi.mul_apply]; ring)
      (by dsimp [ux₁, R]; ring)
  have h_ux2 : ∀ x', HasDerivAt (fun y ↦ ux₁ y t) (ux₂ x' t) x' := fun x' ↦ by
    have h30 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 3 0 x' t
    have h20 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x' t
    have h10 := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x' t
    refine hasDerivAt_congr
      ((h30.sub ((h20.mul h10).const_mul 3)).add (((h10.mul h10).mul h10).const_mul 2))
      (fun y ↦ by simp only [ux₁, R, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
      (by dsimp [ux₂, R]; ring)
  have hv_id : ∀ x', v x' t = u x' t + ux₂ x' t + 6 * (u x' t) ^ 2 := fun x' ↦ by
    have hbil := hirota_bilinear_tauJet hq₁ hq₂ hε₁ hε₂ hne t₁ t₂ x' t
    have hf_ne := (tauJet_zero_zero_pos q₁ q₂ ε₁ ε₂ t₁ t₂ x' t).ne'
    have hdiv :
        ((tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x' t * tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 2 x' t -
            tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 1 x' t ^ 2) -
          (tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x' t * tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x' t -
            tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x' t ^ 2) -
          (tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x' t * tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 4 0 x' t -
            4 * tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x' t * tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 3 0 x' t +
            3 * tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x' t ^ 2)) /
          tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x' t ^ 2 = 0 := by rw [hbil, zero_div]
    have hrat :
        (R 0 2 x' t - (R 0 1 x' t) ^ 2) - (R 2 0 x' t - (R 1 0 x' t) ^ 2) -
          (R 4 0 x' t - 4 * R 1 0 x' t * R 3 0 x' t + 3 * (R 2 0 x' t) ^ 2) = 0 := by
      rw [← hdiv]; dsimp [R, tauRatio]; field_simp [hf_ne]
    rw [hu_eq x' t]; dsimp [v, ux₂]; linear_combination hrat
  have hutt : iteratedDeriv 2 (fun t' ↦ u x t') t = vx₂ x t :=
    iteratedDeriv_two_of_hasDerivAt h_ut1 h_ut2 t
  have hvxx : iteratedDeriv 2 (fun x' ↦ v x' t) x = vx₂ x t :=
    iteratedDeriv_two_of_hasDerivAt h_vx1 h_vx2 x
  have hux2_eq : ∀ x', iteratedDeriv 2 (fun y ↦ u y t) x' = ux₂ x' t :=
    fun x' ↦ iteratedDeriv_two_of_hasDerivAt h_ux1 h_ux2 x'
  have h_c2_u : ContDiff ℝ (2 : ℕ) (fun y ↦ u y t) := (hx_reg t).of_le (by norm_num)
  have h_c2_sq : ContDiff ℝ (2 : ℕ) (fun y ↦ (u y t) ^ 2) := h_c2_u.pow 2
  have h_c2_ux2 : ContDiff ℝ (2 : ℕ) (fun y ↦ ux₂ y t) := by
    have hr : ∀ m, ContDiff ℝ (2 : ℕ) (fun y ↦ R m 0 y t) :=
      fun m ↦ contDiff_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ m 0 t
    have h40 := hr 4; have h30 := hr 3; have h20 := hr 2; have h10 := hr 1
    dsimp [ux₂]; fun_prop
  have hv_fun : (fun x' ↦ v x' t) = fun x' ↦ (u x' t + 6 * (u x' t) ^ 2) + ux₂ x' t := by
    ext x'; rw [hv_id x']; ring
  have h_u4 : iteratedDeriv 2 (fun x' ↦ ux₂ x' t) x = iteratedDeriv 4 (fun x' ↦ u x' t) x := by
    rw [← funext hux2_eq, congrFun (iteratedDeriv_two_iteratedDeriv_two _) x]
  rw [hutt, ← hvxx, hv_fun,
    iteratedDeriv_fun_add (h_c2_u.add (contDiff_const.mul h_c2_sq)).contDiffAt
      h_c2_ux2.contDiffAt,
    iteratedDeriv_fun_add h_c2_u.contDiffAt (contDiff_const.mul h_c2_sq).contDiffAt,
    iteratedDeriv_const_mul_field, h_u4]

/-- Dimensional two-soliton corollary: for `0 < H₀`, `0 < g`, and admissible two-soliton
parameters, the rescaled two-soliton wave field solves `SolvesDimensionalBoussinesq H₀ g`. -/
theorem solvesDimensionalBoussinesq_boussinesqTwoSoliton {H₀ g q₁ q₂ ε₁ ε₂ : ℝ}
    (hH₀ : 0 < H₀) (hg : 0 < g) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) (hne : (q₁, ε₁) ≠ (q₂, ε₂)) (t₁ t₂ : ℝ) :
    SolvesDimensionalBoussinesq H₀ g
      (boussinesqDimEta H₀ g (boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂)) :=
  (solvesDimensionalBoussinesq_iff hH₀ hg _).mp
    (solvesClassicalBoussinesq_boussinesqTwoSoliton hq₁ hq₂ hε₁ hε₂ hne t₁ t₂)

/-! ### Standing-assumption disproof of the literal printed first-derivative equation -/

private theorem tendsto_solitonPhase_atTop {q : ℝ} (hq : 0 < q) (ε t₀ t : ℝ) :
    Filter.Tendsto (fun x ↦ solitonPhase q ε t₀ x t) Filter.atTop Filter.atTop := by
  simpa only [solitonPhase, sub_eq_add_neg, id_eq] using
    Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hq Filter.tendsto_id)
      tendsto_const_nhds

private theorem tendsto_solitonPhase_atBot {q : ℝ} (hq : 0 < q) (ε t₀ t : ℝ) :
    Filter.Tendsto (fun x ↦ solitonPhase q ε t₀ x t) Filter.atBot Filter.atBot := by
  simpa only [solitonPhase, sub_eq_add_neg, id_eq] using
    Filter.Tendsto.atBot_add (Filter.Tendsto.const_mul_atBot hq Filter.tendsto_id)
      tendsto_const_nhds

private theorem tendsto_boussinesqTwoSoliton_of_limits {l : Filter ℝ} {s : ℝ} (hs : s ^ 2 = 1)
    (q₁ q₂ ε₁ ε₂ t₁ t₂ t : ℝ)
    (hs₁ : Filter.Tendsto (fun x ↦ Real.sech (solitonPhase q₁ ε₁ t₁ x t)) l (nhds 0))
    (hs₂ : Filter.Tendsto (fun x ↦ Real.sech (solitonPhase q₂ ε₂ t₂ x t)) l (nhds 0))
    (ht₁ : Filter.Tendsto (fun x ↦ Real.tanh (solitonPhase q₁ ε₁ t₁ x t)) l (nhds s))
    (ht₂ : Filter.Tendsto (fun x ↦ Real.tanh (solitonPhase q₂ ε₂ t₂ x t)) l (nhds s)) :
    Filter.Tendsto (fun x ↦ boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂ x t) l (nhds 0) := by
  let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂; let A := twoSolitonCoupling q₁ q₂ ε₁ ε₂
  have hnum : Filter.Tendsto
      (fun x ↦ q₁ ^ 2 * (Real.sech (solitonPhase q₁ ε₁ t₁ x t)) ^ 2 +
        q₂ ^ 2 * (Real.sech (solitonPhase q₂ ε₂ t₂ x t)) ^ 2 +
        A * (Real.sech (solitonPhase q₁ ε₁ t₁ x t)) ^ 2 *
          (Real.sech (solitonPhase q₂ ε₂ t₂ x t)) ^ 2) l (nhds 0) := by
    simpa using (((hs₁.pow 2).const_mul (q₁ ^ 2)).add ((hs₂.pow 2).const_mul (q₂ ^ 2))).add
      (((hs₁.pow 2).const_mul A).mul (hs₂.pow 2))
  have hden : Filter.Tendsto
      (fun x ↦ (Real.cosh (φ / 2) +
        Real.sinh (φ / 2) * Real.tanh (solitonPhase q₁ ε₁ t₁ x t) *
          Real.tanh (solitonPhase q₂ ε₂ t₂ x t)) ^ 2)
      l (nhds ((Real.exp (φ / 2)) ^ 2)) := by
    have hinner := (tendsto_const_nhds (x := Real.cosh (φ / 2))).add
      ((ht₁.const_mul (Real.sinh (φ / 2))).mul ht₂)
    convert hinner.pow 2 using 2
    rw [show Real.cosh (φ / 2) + Real.sinh (φ / 2) * s * s =
        Real.cosh (φ / 2) + Real.sinh (φ / 2) * s ^ 2 by ring,
      hs, mul_one, Real.cosh_add_sinh]
  have hlim := hnum.div hden (pow_ne_zero 2 (Real.exp_pos (φ / 2)).ne')
  rw [zero_div] at hlim; exact hlim.congr fun _ ↦ rfl

private theorem eq_zero_of_iteratedDeriv_two_eq_deriv {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hode : ∀ x, iteratedDeriv 2 g x = deriv g x)
    (htop : Filter.Tendsto g Filter.atTop (nhds 0))
    (hbot : Filter.Tendsto g Filter.atBot (nhds 0)) : ∀ x, g x = 0 := by
  have hg_step := (contDiff_succ_iff_deriv (n := 1)).mp hg
  have hg_diff : Differentiable ℝ g := hg_step.1
  have hdg_diff : Differentiable ℝ (deriv g) := (contDiff_one_iff_deriv.mp hg_step.2.2).1
  let h₁ : ℝ → ℝ := fun x ↦ deriv g x - g x
  have hh₁_deriv : ∀ x, deriv h₁ x = 0 := fun x ↦ by
    have hd : HasDerivAt h₁ (deriv (deriv g) x - deriv g x) x :=
      (hdg_diff x).hasDerivAt.sub (hg_diff x).hasDerivAt
    have hd2 : iteratedDeriv 2 g x = deriv (deriv g) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd.deriv, ← hd2, hode x, sub_self]
  let C₁ := h₁ 0
  have hC₁_eq : ∀ x, deriv g x = g x + C₁ := fun x ↦ by
    have hc := is_const_of_deriv_eq_zero (hdg_diff.sub hg_diff) hh₁_deriv x 0
    dsimp [h₁, C₁] at hc ⊢; linarith
  let h₂ : ℝ → ℝ := fun x ↦ Real.exp (-x) * (g x + C₁)
  have hh₂_hd : ∀ x, HasDerivAt h₂ 0 x := fun x ↦ by
    have hexp : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
      hasDerivAt_congr ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)
        (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_congr (hexp.mul ((hg_diff x).hasDerivAt.add_const C₁))
      (fun _ ↦ rfl) (by rw [hC₁_eq x]; ring)
  let C₂ := h₂ 0
  have hg_formula : ∀ x, g x = C₂ * Real.exp x - C₁ := fun x ↦ by
    have hc := is_const_of_deriv_eq_zero (fun y ↦ (hh₂_hd y).differentiableAt)
      (fun y ↦ (hh₂_hd y).deriv) x 0
    have hmul : Real.exp x * h₂ x = Real.exp x * C₂ := congrArg (Real.exp x * ·) hc
    have hcancel : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp [h₂] at hmul
    have hlin : g x + C₁ = C₂ * Real.exp x := by
      calc
        g x + C₁ = (Real.exp x * Real.exp (-x)) * (g x + C₁) := by rw [hcancel, one_mul]
        _ = Real.exp x * (Real.exp (-x) * (g x + C₁)) := by ring
        _ = C₂ * Real.exp x := by rw [hmul]; ring
    linarith
  have hC₁_zero : C₁ = 0 := by
    have hlim2 : Filter.Tendsto (fun x ↦ C₂ * Real.exp x - C₁) Filter.atBot (nhds (-C₁)) := by
      simpa using (Real.tendsto_exp_atBot.const_mul C₂).sub (tendsto_const_nhds (x := C₁))
    rw [← funext hg_formula] at hlim2; linarith [tendsto_nhds_unique hbot hlim2]
  have hC₂_zero : C₂ = 0 := by
    have hconst_eq : ∀ x, g x * Real.exp (-x) = C₂ := fun x ↦ by
      rw [hg_formula x, hC₁_zero, sub_zero, mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    have hlim_prod : Filter.Tendsto (fun x ↦ g x * Real.exp (-x)) Filter.atTop (nhds 0) := by
      simpa using htop.mul Real.tendsto_exp_neg_atTop_nhds_zero
    rw [funext hconst_eq] at hlim_prod
    exact tendsto_nhds_unique tendsto_const_nhds hlim_prod
  intro x; rw [hg_formula x, hC₁_zero, hC₂_zero]; ring

private theorem tendsto_tauRatio_one_zero_atBot {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (ε₁ ε₂ t₁ t₂ : ℝ) :
    Filter.Tendsto (fun x ↦ tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x 0) Filter.atBot (nhds 0) := by
  let φ := twoSolitonPhaseShift q₁ q₂ ε₁ ε₂
  have hξ₁ := tendsto_solitonPhase_atBot hq₁ ε₁ t₁ 0
  have hξ₂ := tendsto_solitonPhase_atBot hq₂ ε₂ t₂ 0
  have he1 : Filter.Tendsto (fun x ↦ Real.exp (2 * solitonPhase q₁ ε₁ t₁ x 0 - φ))
      Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp (by
      simpa only [sub_eq_add_neg] using
        Filter.Tendsto.atBot_add (Filter.Tendsto.const_mul_atBot two_pos hξ₁) tendsto_const_nhds)
  have he2 : Filter.Tendsto (fun x ↦ Real.exp (2 * solitonPhase q₂ ε₂ t₂ x 0 - φ))
      Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp (by
      simpa only [sub_eq_add_neg] using
        Filter.Tendsto.atBot_add (Filter.Tendsto.const_mul_atBot two_pos hξ₂) tendsto_const_nhds)
  have he12 : Filter.Tendsto
      (fun x ↦ Real.exp (2 * solitonPhase q₁ ε₁ t₁ x 0 + 2 * solitonPhase q₂ ε₂ t₂ x 0))
      Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.atBot_add_atBot
        (Filter.Tendsto.const_mul_atBot two_pos hξ₁) (Filter.Tendsto.const_mul_atBot two_pos hξ₂))
  have hnum : Filter.Tendsto (fun x ↦ tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x 0)
      Filter.atBot (nhds 0) := by
    have hsum := ((he1.const_mul (2 * q₁)).add (he2.const_mul (2 * q₂))).add
      (he12.const_mul (2 * q₁ + 2 * q₂))
    rw [show (2 * q₁ * 0 + 2 * q₂ * 0) + (2 * q₁ + 2 * q₂) * 0 = (0 : ℝ) by ring] at hsum
    exact hsum.congr fun x ↦ by simp [tauJet, φ]
  have hden : Filter.Tendsto (fun x ↦ tauJet q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0 x 0)
      Filter.atBot (nhds 1) := by
    have hsum := (((tendsto_const_nhds (x := (1 : ℝ))).add he1).add he2).add he12
    rw [show ((1 + 0) + 0) + 0 = (1 : ℝ) by ring] at hsum
    exact hsum.congr fun x ↦ by simp [tauJet, φ]
  have hlim := hnum.div hden one_ne_zero
  rw [zero_div] at hlim; exact hlim.congr fun _ ↦ rfl

/-- For every choice of positive wavenumbers `0 < q₁`, `0 < q₂`, propagation signs `ε₁² = 1`,
`ε₂² = 1`, distinct pairs `(q₁, ε₁) ≠ (q₂, ε₂)`, and phase reference times `t₁, t₂ : ℝ`, Hirota's
two-soliton profile never satisfies the literal printed first-derivative equation
`SolvesLiteralPrintedBoussinesq`. -/
theorem not_solvesLiteralPrintedBoussinesq_boussinesqTwoSoliton {q₁ q₂ ε₁ ε₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hne : (q₁, ε₁) ≠ (q₂, ε₂)) (t₁ t₂ : ℝ) :
    ¬ SolvesLiteralPrintedBoussinesq (boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂) := by
  intro hlit
  have hclass := solvesClassicalBoussinesq_boussinesqTwoSoliton hq₁ hq₂ hε₁ hε₂ hne t₁ t₂
  let η := boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂
  let g : ℝ → ℝ := fun x ↦ (η x 0) ^ 2
  have hg_reg : ContDiff ℝ 2 g := ((hclass.1 0).of_le (by norm_num)).pow 2
  have hg_ode : ∀ x, iteratedDeriv 2 g x = deriv g x := fun x ↦ by
    have hc := hclass.2.2 x 0; have hl := hlit.2.2 x 0; linarith
  have hξ₁_top := tendsto_solitonPhase_atTop hq₁ ε₁ t₁ 0
  have hξ₂_top := tendsto_solitonPhase_atTop hq₂ ε₂ t₂ 0
  have hξ₁_bot := tendsto_solitonPhase_atBot hq₁ ε₁ t₁ 0
  have hξ₂_bot := tendsto_solitonPhase_atBot hq₂ ε₂ t₂ 0
  have hη_top := tendsto_boussinesqTwoSoliton_of_limits (s := 1) (by norm_num)
    q₁ q₂ ε₁ ε₂ t₁ t₂ 0
    (Real.tendsto_sech_atTop.comp hξ₁_top)
    (Real.tendsto_sech_atTop.comp hξ₂_top)
    (Real.tendsto_tanh_atTop.comp hξ₁_top) (Real.tendsto_tanh_atTop.comp hξ₂_top)
  have hη_bot := tendsto_boussinesqTwoSoliton_of_limits (s := -1) (by norm_num)
    q₁ q₂ ε₁ ε₂ t₁ t₂ 0
    (Real.tendsto_sech_atBot.comp hξ₁_bot)
    (Real.tendsto_sech_atBot.comp hξ₂_bot)
    (Real.tendsto_tanh_atBot.comp hξ₁_bot) (Real.tendsto_tanh_atBot.comp hξ₂_bot)
  have hg_zero : ∀ x, g x = 0 := eq_zero_of_iteratedDeriv_two_eq_deriv hg_reg hg_ode
    (by simpa [g] using hη_top.pow 2) (by simpa [g] using hη_bot.pow 2)
  have hη_zero : ∀ x, η x 0 = 0 := fun x ↦ sq_eq_zero_iff.mp (hg_zero x)
  let p : ℝ → ℝ := fun x ↦ tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x 0
  have hp_hd : ∀ x, HasDerivAt p 0 x := fun x ↦ by
    have hd := hasDerivAt_tauRatio_x q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x 0
    have heq := boussinesqTwoSoliton_eq_tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ x 0
    change η x 0 = _ at heq; rw [hη_zero x] at heq
    rwa [show tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 2 0 x 0 -
      tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x 0 * tauRatio q₁ q₂ ε₁ ε₂ t₁ t₂ 1 0 x 0 = 0 by linarith]
      at hd
  have hp_const : ∀ x, p x = p 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hp_hd y).differentiableAt)
      (fun y ↦ (hp_hd y).deriv) x 0
  have hp_bot : Filter.Tendsto p Filter.atBot (nhds 0) :=
    tendsto_tauRatio_one_zero_atBot hq₁ hq₂ ε₁ ε₂ t₁ t₂
  rw [funext hp_const] at hp_bot
  have hp0_zero : p 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hp_bot
  have hp0_pos : 0 < p 0 := by
    dsimp [p, tauRatio]
    refine div_pos ?_ (tauJet_zero_zero_pos q₁ q₂ ε₁ ε₂ t₁ t₂ 0 0)
    dsimp [tauJet]; positivity
  linarith

/-- Concrete benchmark disproof: for the simulation parameters `q₁ = 1 / 10`,
`q₂ = √(1 / 10)`, `ε₁ = -1`, `ε₂ = -1`, `t₁ = 60`, `t₂ = 65`, Hirota's two-soliton wave field
does not satisfy `SolvesLiteralPrintedBoussinesq`. -/
theorem not_solvesLiteralPrintedBoussinesq_paperBenchmark :
    ¬ SolvesLiteralPrintedBoussinesq
        (boussinesqTwoSoliton (1 / 10) (Real.sqrt (1 / 10)) (-1) (-1) 60 65) := by
  refine not_solvesLiteralPrintedBoussinesq_boussinesqTwoSoliton
    (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) (by norm_num) ?_ 60 65
  intro heq
  have hsq : ((1 / 10 : ℝ)) ^ 2 = (Real.sqrt (1 / 10)) ^ 2 :=
    congrArg (· ^ 2) (congrArg Prod.fst heq)
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-! ### Soliton crest / phase-zero trajectory -/

/-- For any nonzero wavenumber `q ≠ 0`, the soliton phase vanishes if and only if
`x = ε √(1 + 4 q²) (t - t₀)`. -/
theorem solitonPhase_eq_zero_iff {q : ℝ} (hq : q ≠ 0) (ε t₀ x t : ℝ) :
    solitonPhase q ε t₀ x t = 0 ↔ x = ε * Real.sqrt (1 + 4 * q ^ 2) * (t - t₀) := by
  have hfac : solitonPhase q ε t₀ x t = q * (x - ε * Real.sqrt (1 + 4 * q ^ 2) * (t - t₀)) := by
    dsimp [solitonPhase, solitonFreq, solitonSpeed]; ring
  rw [hfac, mul_eq_zero, or_iff_right hq, sub_eq_zero]

/-- Specialization to a leftward-propagating offshore soliton (`ε = -1`): for `q ≠ 0`,
`solitonPhase q (-1) t₀ x t = 0` if and only if `x = -√(1 + 4 q²) (t - t₀)`. -/
theorem solitonCrestPosition_neg_one {q : ℝ} (hq : q ≠ 0) (t₀ x t : ℝ) :
    solitonPhase q (-1) t₀ x t = 0 ↔ x = -Real.sqrt (1 + 4 * q ^ 2) * (t - t₀) := by
  simpa using solitonPhase_eq_zero_iff hq (-1) t₀ x t

/-! ### Linear shallow water wave equation and Synolakis boundary profiles -/

/-- Characteristic wave speed `c = √(g H₀)` of linear shallow water waves over constant water
depth `H₀` under gravitational acceleration `g`. -/
def linearWaveSpeed (g H₀ : ℝ) : ℝ := Real.sqrt (g * H₀)

/-- Unfolding lemma for `linearWaveSpeed`. -/
theorem linearWaveSpeed_def (g H₀ : ℝ) : linearWaveSpeed g H₀ = Real.sqrt (g * H₀) := by rfl

/-- Positivity of `linearWaveSpeed g H₀` when `0 < g` and `0 < H₀`. -/
theorem linearWaveSpeed_pos {g H₀ : ℝ} (hg : 0 < g) (hH₀ : 0 < H₀) :
    0 < linearWaveSpeed g H₀ := Real.sqrt_pos.mpr (mul_pos hg hH₀)

/-- Square of `linearWaveSpeed g H₀` when `0 ≤ g` and `0 ≤ H₀`. -/
theorem linearWaveSpeed_sq {g H₀ : ℝ} (hg : 0 ≤ g) (hH₀ : 0 ≤ H₀) :
    linearWaveSpeed g H₀ ^ 2 = g * H₀ := Real.sq_sqrt (mul_nonneg hg hH₀)

/-- One-dimensional linear shallow water wave equation `∂_t² η = c² ∂_x² η` with `C²` spatial and
temporal regularity. -/
def SolvesLinearSWEWaveEq (c : ℝ) (η : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ η x t)) ∧
    (∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ η x t)) ∧
    ∀ x t : ℝ,
      iteratedDeriv 2 (fun t' ↦ η x t') t = c ^ 2 * iteratedDeriv 2 (fun x' ↦ η x' t) x

/-- Unfolding lemma for `SolvesLinearSWEWaveEq`. -/
theorem solvesLinearSWEWaveEq_def (c : ℝ) (η : ℝ → ℝ → ℝ) :
    SolvesLinearSWEWaveEq c η ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ η x t)) ∧
        (∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ η x t)) ∧
        ∀ x t : ℝ,
          iteratedDeriv 2 (fun t' ↦ η x t') t = c ^ 2 * iteratedDeriv 2 (fun x' ↦ η x' t) x :=
  Iff.rfl

/-- Leftward-propagating d'Alembert traveling wave `η(x, t) = F(x + c t)` with wave speed `c` and
profile `F`. -/
def leftTravelingWave (c : ℝ) (F : ℝ → ℝ) (x t : ℝ) : ℝ := F (x + c * t)

/-- Unfolding lemma for `leftTravelingWave`. -/
theorem leftTravelingWave_def (c : ℝ) (F : ℝ → ℝ) :
    leftTravelingWave c F = fun x t ↦ F (x + c * t) := by rfl

/-- Pointwise evaluation of `leftTravelingWave`. -/
@[simp, grind =]
theorem leftTravelingWave_apply (c : ℝ) (F : ℝ → ℝ) (x t : ℝ) :
    leftTravelingWave c F x t = F (x + c * t) := by rfl

/-- Every `C²` profile `F : ℝ → ℝ` generates a solution `leftTravelingWave c F` of the linear
shallow water wave equation `SolvesLinearSWEWaveEq c`. -/
theorem solvesLinearSWEWaveEq_leftTravelingWave (c : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    SolvesLinearSWEWaveEq c (leftTravelingWave c F) := by
  have hF_nat : ContDiff ℝ (2 : ℕ) F := hF
  refine ⟨fun t ↦ ?_, fun x ↦ ?_, fun x t ↦ ?_⟩
  · unfold leftTravelingWave; exact hF.comp (by fun_prop)
  · unfold leftTravelingWave; exact hF.comp (by fun_prop)
  · have hshift : ContDiff ℝ (2 : ℕ) (fun z ↦ F (x + z)) := hF_nat.comp (by fun_prop)
    have ht : iteratedDeriv 2 (fun t' ↦ leftTravelingWave c F x t') t =
        c ^ 2 * iteratedDeriv 2 F (x + c * t) := by
      change iteratedDeriv 2 (fun t' ↦ (fun z ↦ F (x + z)) (c * t')) t = _
      rw [congrFun (iteratedDeriv_comp_const_mul hshift c) t,
        congrFun (iteratedDeriv_comp_const_add (n := 2) (f := F) (s := x)) (c * t)]
    have hx : iteratedDeriv 2 (fun x' ↦ leftTravelingWave c F x' t) x =
        iteratedDeriv 2 F (x + c * t) := by
      change iteratedDeriv 2 (fun x' ↦ F (x' + c * t)) x = _
      exact congrFun (iteratedDeriv_comp_add_const (n := 2) (f := F) (s := c * t)) x
    rw [ht, hx]

/-- Exact event-time spatial wave-field recovery from the buoy trace `η_b(t) = η(L, t)` of a
leftward traveling wave: for `c ≠ 0`, `η(x, t_event) = η_b((x - L) / c + t_event)`. -/
theorem leftTravelingWave_event_eq_buoy {c : ℝ} (hc : c ≠ 0) (F : ℝ → ℝ) (L x tEvent : ℝ) :
    leftTravelingWave c F x tEvent = leftTravelingWave c F L ((x - L) / c + tEvent) := by
  simp only [leftTravelingWave_apply]; congr 1; field_simp [hc]; ring

/-- Synolakis leftward single-soliton free-surface profile
`η(x, t) = (Real.sech ((x + c (t - 100)) / g))²`. -/
def synolakisSoliton (c g x t : ℝ) : ℝ := (Real.sech ((x + c * (t - 100)) / g)) ^ 2

/-- Unfolding lemma for `synolakisSoliton`. -/
theorem synolakisSoliton_def (c g x t : ℝ) :
    synolakisSoliton c g x t = (Real.sech ((x + c * (t - 100)) / g)) ^ 2 := by rfl

/-- Boundary trace of `synolakisSoliton` at the virtual buoy `x = L`. -/
theorem synolakisSoliton_buoy (c g L t : ℝ) :
    synolakisSoliton c g L t = (Real.sech ((L + c * (t - 100)) / g)) ^ 2 := by rfl

/-- Synolakis leftward N-wave free-surface profile
`η(x, t) = (Real.sech ((x + c (t - 100)) / g))² - (1 / 2) (Real.sech ((x + c (t - 90)) / g))²`. -/
def synolakisNWave (c g x t : ℝ) : ℝ :=
  (Real.sech ((x + c * (t - 100)) / g)) ^ 2 -
    (1 / 2 : ℝ) * (Real.sech ((x + c * (t - 90)) / g)) ^ 2

/-- Unfolding lemma for `synolakisNWave`. -/
theorem synolakisNWave_def (c g x t : ℝ) :
    synolakisNWave c g x t =
      (Real.sech ((x + c * (t - 100)) / g)) ^ 2 -
        (1 / 2 : ℝ) * (Real.sech ((x + c * (t - 90)) / g)) ^ 2 := by rfl

/-- Boundary trace of `synolakisNWave` at the virtual buoy `x = L`. -/
theorem synolakisNWave_buoy (c g L t : ℝ) :
    synolakisNWave c g L t =
      (Real.sech ((L + c * (t - 100)) / g)) ^ 2 -
        (1 / 2 : ℝ) * (Real.sech ((L + c * (t - 90)) / g)) ^ 2 := by rfl

private theorem synolakisSoliton_eq_leftTravelingWave (c g : ℝ) :
    synolakisSoliton c g =
      leftTravelingWave c (fun z ↦ (Real.sech ((z - 100 * c) / g)) ^ 2) := by
  ext x t; simp only [synolakisSoliton, leftTravelingWave_apply]; congr 3; ring

private theorem synolakisNWave_eq_leftTravelingWave (c g : ℝ) :
    synolakisNWave c g =
      leftTravelingWave c (fun z ↦
        (Real.sech ((z - 100 * c) / g)) ^ 2 -
          (1 / 2 : ℝ) * (Real.sech ((z - 90 * c) / g)) ^ 2) := by
  ext x t; simp only [synolakisNWave, leftTravelingWave_apply]
  rw [show x + c * (t - 100) = x + c * t - 100 * c by ring,
    show x + c * (t - 90) = x + c * t - 90 * c by ring]

/-- The Synolakis single-soliton profile satisfies `SolvesLinearSWEWaveEq c` for all `c, g : ℝ`. -/
theorem solvesLinearSWEWaveEq_synolakisSoliton (c g : ℝ) :
    SolvesLinearSWEWaveEq c (synolakisSoliton c g) := by
  rw [synolakisSoliton_eq_leftTravelingWave]
  have hsech2 : ContDiff ℝ 2 Real.sech := Real.contDiff_sech
  exact solvesLinearSWEWaveEq_leftTravelingWave c ((hsech2.comp (by fun_prop)).pow 2)

/-- The Synolakis N-wave profile satisfies `SolvesLinearSWEWaveEq c` for all `c, g : ℝ`. -/
theorem solvesLinearSWEWaveEq_synolakisNWave (c g : ℝ) :
    SolvesLinearSWEWaveEq c (synolakisNWave c g) := by
  rw [synolakisNWave_eq_leftTravelingWave]
  have hsech2 : ContDiff ℝ 2 Real.sech := Real.contDiff_sech
  exact solvesLinearSWEWaveEq_leftTravelingWave c
    (((hsech2.comp (by fun_prop)).pow 2).sub
      (contDiff_const.mul ((hsech2.comp (by fun_prop)).pow 2)))

/-- Strict positivity of the Synolakis single-soliton profile. -/
theorem synolakisSoliton_pos (c g x t : ℝ) : 0 < synolakisSoliton c g x t :=
  sq_pos_of_pos (Real.sech_pos _)

/-- The Synolakis single-soliton profile is bounded above by `1` everywhere on `ℝ × ℝ`. -/
theorem synolakisSoliton_le_one (c g x t : ℝ) : synolakisSoliton c g x t ≤ 1 := by
  rw [synolakisSoliton]
  nlinarith [(Real.sech_pos ((x + c * (t - 100)) / g)).le,
    Real.sech_le_one ((x + c * (t - 100)) / g)]

/-- For `g ≠ 0`, the Synolakis single-soliton profile attains its unit peak `1` if and only if
`x = -c (t - 100)`. -/
theorem synolakisSoliton_eq_one_iff {g : ℝ} (hg : g ≠ 0) (c x t : ℝ) :
    synolakisSoliton c g x t = 1 ↔ x = -c * (t - 100) := by
  rw [synolakisSoliton]
  have hpos := Real.sech_pos ((x + c * (t - 100)) / g)
  have hsq : (Real.sech ((x + c * (t - 100)) / g)) ^ 2 = 1 ↔
      Real.sech ((x + c * (t - 100)) / g) = 1 :=
    ⟨fun h ↦ (sq_eq_one_iff.mp h).resolve_right (by linarith), fun h ↦ by rw [h, one_pow]⟩
  rw [hsq, sech_eq_one_iff, div_eq_zero_iff, or_iff_left hg]
  constructor <;> intro h <;> linarith

/-- Event-time spatial recovery of `synolakisSoliton` from its virtual buoy trace at `x = L` when
`c ≠ 0`. -/
theorem synolakisSoliton_event_eq_buoy {c : ℝ} (hc : c ≠ 0) (g L x tEvent : ℝ) :
    synolakisSoliton c g x tEvent = synolakisSoliton c g L ((x - L) / c + tEvent) := by
  dsimp [synolakisSoliton]; congr 3; field_simp [hc]; ring

/-- Event-time spatial recovery of `synolakisNWave` from its virtual buoy trace at `x = L` when
`c ≠ 0`. -/
theorem synolakisNWave_event_eq_buoy {c : ℝ} (hc : c ≠ 0) (g L x tEvent : ℝ) :
    synolakisNWave c g x tEvent = synolakisNWave c g L ((x - L) / c + tEvent) := by
  dsimp [synolakisNWave]
  have h (s : ℝ) : L + c * ((x - L) / c + tEvent - s) = x + c * (tEvent - s) := by
    field_simp [hc]; ring
  rw [h 100, h 90]

end Papers.arxiv_2510_14177
