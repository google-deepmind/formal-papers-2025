module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Das, Mahatsab Mandal, "A Study on
   the Specialist Predator with the Allee Effect on the Prey", arXiv:2503.01250 (v1),
   https://arxiv.org/abs/2503.01250. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for the Specialist Predator Model with Exponential Allee Effect

This module defines the Allee effect function $\alpha(x) = 1 - e^{-ax}$, the general
Gause-type predator-prey system, and both the dimensional and non-dimensionalized ODE vector fields
with Holling type-I and type-II functional responses.

## Main declarations

* `Papers.arxiv_2503_01250.alleeFunc`: the exponential Allee effect function
  $\alpha(a, x) = 1 - e^{-ax}$ together with its positivity, monotonicity, asymptotic limit, and
  zero boundary value (`alleeFunc_nonneg`, `deriv_alleeFunc_nonneg`, `tendsto_alleeFunc_atTop`,
  `alleeFunc_zero`).
* `Papers.arxiv_2503_01250.DimTypeIParams`, `Papers.arxiv_2503_01250.TypeIParams`: positive
  parameter structures for the dimensional and non-dimensional Holling type-I models, with
  non-dimensionalization rescaling `TypeIParams.ofDim` and trajectory equivalence
  `dimTypeI_trajectory_iff`.
* `Papers.arxiv_2503_01250.DimTypeIIParams`, `Papers.arxiv_2503_01250.TypeIIParams`: positive
  parameter structures for the dimensional and non-dimensional Holling type-II models, with
  non-dimensionalization rescaling `TypeIIParams.ofDim` and trajectory equivalence
  `dimTypeII_trajectory_iff`.
* `Papers.arxiv_2503_01250.eqZero`, `Papers.arxiv_2503_01250.eqOne`,
  `Papers.arxiv_2503_01250.TypeIParams.interiorEq`,
  `Papers.arxiv_2503_01250.TypeIIParams.interiorEq`: boundary and interior equilibria, plus
  critical thresholds `TypeIIParams.epsZero` and `TypeIIParams.epsCritical`.

## Source correspondence

* Section 2 (`Allee_effect_in_prey_arxiv.tex`, lines 100–129): general model (eqs. 1a–1b),
  ecological properties (i)–(iv), and $\bar{\alpha}(N) = 1 - \exp(-\bar{a} N)$.
* Section 3 (`Allee_effect_in_prey_arxiv.tex`, lines 131–169): dimensional Holling type-I system,
  rescaling $x = \mu N, y = \nu P, t = \beta T$, and non-dimensional system.
* Section 4 (`Allee_effect_in_prey_arxiv.tex`, lines 250–283): dimensional Holling type-II system,
  rescaling, non-dimensional system, and thresholds $\epsilon_0$, $\epsilon_{\mathrm{critical}}$.
-/

public section

namespace Papers.arxiv_2503_01250

open Filter Topology

/-! ### Section 2: Exponential Allee Effect Function -/

/-- The exponential Allee effect function $\alpha(a, x) = 1 - e^{-a x}$ with tunable Allee
parameter $a$ and population density $x$. -/
noncomputable def alleeFunc (a x : ℝ) : ℝ :=
  1 - Real.exp (-a * x)

theorem alleeFunc_def (a : ℝ) : alleeFunc a = fun x ↦ 1 - Real.exp (-a * x) := by
  ext x; simp [alleeFunc]

@[simp]
theorem alleeFunc_apply (a x : ℝ) : alleeFunc a x = 1 - Real.exp (-a * x) := by
  simp [alleeFunc]

/-- Property (iv): $\alpha(a, 0) = 0$. -/
theorem alleeFunc_zero (a : ℝ) : alleeFunc a 0 = 0 := by
  simp [alleeFunc]

/-- Property (i): $\alpha(a, x) \ge 0$ whenever $a \ge 0$ and $x \ge 0$. -/
theorem alleeFunc_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ alleeFunc a x := by
  have hax : -a * x ≤ 0 := by nlinarith
  have hexp : Real.exp (-a * x) ≤ 1 := Real.exp_le_one_iff.mpr hax
  linarith [alleeFunc_apply a x]

/-- Strict positivity $\alpha(a, x) > 0$ whenever $a > 0$ and $x > 0$. -/
theorem alleeFunc_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 < alleeFunc a x := by
  have hax : -a * x < 0 := by nlinarith
  have hexp : Real.exp (-a * x) < 1 := Real.exp_lt_one_iff.mpr hax
  linarith [alleeFunc_apply a x]

/-- Strict upper bound $\alpha(a, x) < 1$ for all $a, x \in \mathbb{R}$. -/
theorem alleeFunc_lt_one (a x : ℝ) : alleeFunc a x < 1 := by
  have hexp : 0 < Real.exp (-a * x) := Real.exp_pos _
  linarith [alleeFunc_apply a x]

/-- Derivative of the Allee function: $\frac{d}{dx}\alpha(a, x) = a e^{-a x}$. -/
theorem hasDerivAt_alleeFunc (a x : ℝ) :
    HasDerivAt (alleeFunc a) (a * Real.exp (-a * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) x := by
    simpa using (hasDerivAt_id x).const_mul (-a)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * x) * (-a)) x :=
    h1.exp
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-a * t))
      (0 - Real.exp (-a * x) * (-a)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub h2
  rw [alleeFunc_def]
  convert h3 using 1
  ring

/-- Property (ii): $\alpha'(a, x) \ge 0$ for all $a \ge 0$ and $x \in \mathbb{R}$. -/
theorem deriv_alleeFunc_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ a * Real.exp (-a * x) :=
  mul_nonneg ha (Real.exp_nonneg _)

/-- Strict monotonicity of $x \mapsto \alpha(a, x)$ for $a > 0$. -/
theorem strictMono_alleeFunc {a : ℝ} (ha : 0 < a) : StrictMono (alleeFunc a) := by
  intro x y hxy
  have hax : -a * y < -a * x := by nlinarith
  have hexp : Real.exp (-a * y) < Real.exp (-a * x) := Real.exp_lt_exp.mpr hax
  linarith [alleeFunc_apply a x, alleeFunc_apply a y]

/-- Property (iii): $\lim_{x \to \infty} \alpha(a, x) = 1$ for every $a > 0$. -/
theorem tendsto_alleeFunc_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (alleeFunc a) atTop (𝓝 1) := by
  have hlin : Tendsto (fun x : ℝ ↦ -a * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa [alleeFunc_def] using tendsto_const_nhds.sub hexp

/-- General Gause-type predator-prey vector field (Section 2, eqs. 1a–1b):
$\dot{N} = \bar{\alpha}(N)\bar{f}_1(N) N - g(N, P)$,
$\dot{P} = \bar{\epsilon}\, g(N, P) - f_2(P) P$. -/
def gauseVectorField (alpha fBar1 f2 : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (epsBar : ℝ)
    (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![alpha (z 0) * fBar1 (z 0) * z 0 - g (z 0) (z 1),
    epsBar * g (z 0) (z 1) - f2 (z 1) * z 1]

@[simp]
theorem gauseVectorField_apply_zero (alpha fBar1 f2 : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (epsBar : ℝ) (z : Fin 2 → ℝ) :
    gauseVectorField alpha fBar1 f2 g epsBar z 0 =
      alpha (z 0) * fBar1 (z 0) * z 0 - g (z 0) (z 1) := by
  simp [gauseVectorField]

@[simp]
theorem gauseVectorField_apply_one (alpha fBar1 f2 : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (epsBar : ℝ) (z : Fin 2 → ℝ) :
    gauseVectorField alpha fBar1 f2 g epsBar z 1 =
      epsBar * g (z 0) (z 1) - f2 (z 1) * z 1 := by
  simp [gauseVectorField]

/-- Holling type-I functional response $g(N, P) = A N P$. -/
def hollingTypeIResponse (A N P : ℝ) : ℝ :=
  A * N * P

@[simp]
theorem hollingTypeIResponse_apply (A N P : ℝ) :
    hollingTypeIResponse A N P = A * N * P := by
  simp [hollingTypeIResponse]

/-- Holling type-II functional response $g(N, P) = \frac{A N P}{1 + \bar{h} N}$. -/
noncomputable def hollingTypeIIResponse (A hBar N P : ℝ) : ℝ :=
  A * N * P / (1 + hBar * N)

@[simp]
theorem hollingTypeIIResponse_apply (A hBar N P : ℝ) :
    hollingTypeIIResponse A hBar N P = A * N * P / (1 + hBar * N) := by
  simp [hollingTypeIIResponse]

/-! ### Section 3: Holling Type-I Parameter Structures & Non-Dimensionalization -/

/-- Dimensional parameters $(\bar{r}, \bar{a}, K, A, \bar{\epsilon}, D)$ for the Holling type-I
specialist predator-prey model with Allee effect on the prey. -/
@[ext]
structure DimTypeIParams where
  /-- Intrinsic growth rate $\bar{r} > 0$ of the prey. -/
  rBar : ℝ
  /-- Dimensional Allee parameter $\bar{a} > 0$. -/
  aBar : ℝ
  /-- Prey carrying capacity $K > 0$. -/
  K : ℝ
  /-- Predator attack rate $A > 0$. -/
  A : ℝ
  /-- Food conversion efficiency $\bar{\epsilon} > 0$. -/
  epsBar : ℝ
  /-- Predator intrinsic mortality rate $D > 0$. -/
  D : ℝ
  rBar_pos : 0 < rBar
  aBar_pos : 0 < aBar
  K_pos : 0 < K
  A_pos : 0 < A
  epsBar_pos : 0 < epsBar
  D_pos : 0 < D

/-- Non-dimensional parameters $(a, \epsilon, d)$ for the Holling type-I model. -/
@[ext]
structure TypeIParams where
  /-- Dimensionless Allee parameter $a > 0$. -/
  a : ℝ
  /-- Dimensionless predator conversion parameter $\epsilon > 0$. -/
  eps : ℝ
  /-- Dimensionless predator mortality rate $d > 0$. -/
  d : ℝ
  a_pos : 0 < a
  eps_pos : 0 < eps
  d_pos : 0 < d

/-- Non-dimensionalization map $a = \bar{a} K$, $\epsilon = \bar{\epsilon} A K / \bar{r}$,
$d = D / \bar{r}$ via $\mu = 1 / K$, $\beta = \bar{r}$, $\nu = A / \bar{r}$. -/
noncomputable def TypeIParams.ofDim (p : DimTypeIParams) : TypeIParams where
  a := p.aBar * p.K
  eps := p.epsBar * p.A * p.K / p.rBar
  d := p.D / p.rBar
  a_pos := mul_pos p.aBar_pos p.K_pos
  eps_pos := div_pos (mul_pos (mul_pos p.epsBar_pos p.A_pos) p.K_pos) p.rBar_pos
  d_pos := div_pos p.D_pos p.rBar_pos

theorem TypeIParams.ofDim_def (p : DimTypeIParams) :
    (TypeIParams.ofDim p).a = p.aBar * p.K ∧
      (TypeIParams.ofDim p).eps = p.epsBar * p.A * p.K / p.rBar ∧
      (TypeIParams.ofDim p).d = p.D / p.rBar := by
  exact ⟨rfl, rfl, rfl⟩

/-- Dimensional Holling type-I ODE vector field (Section 3, eqs. 5a–5b):
$\dot{N} = \bar{r} N (1 - e^{-\bar{a} N})(1 - N/K) - A N P$,
$\dot{P} = \bar{\epsilon} A N P - D P$. -/
noncomputable def dimTypeIVectorField (p : DimTypeIParams) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p.rBar * z 0 * alleeFunc p.aBar (z 0) * (1 - z 0 / p.K) - p.A * z 0 * z 1,
    p.epsBar * p.A * z 0 * z 1 - p.D * z 1]

@[simp]
theorem dimTypeIVectorField_apply_zero (p : DimTypeIParams) (z : Fin 2 → ℝ) :
    dimTypeIVectorField p z 0 =
      p.rBar * z 0 * alleeFunc p.aBar (z 0) * (1 - z 0 / p.K) - p.A * z 0 * z 1 := by rfl

@[simp]
theorem dimTypeIVectorField_apply_one (p : DimTypeIParams) (z : Fin 2 → ℝ) :
    dimTypeIVectorField p z 1 = p.epsBar * p.A * z 0 * z 1 - p.D * z 1 := by rfl

/-- Non-dimensional Holling type-I ODE vector field (Section 3, eqs. 8a–8b):
$\dot{x} = x(1 - e^{-ax})(1 - x) - x y$, $\dot{y} = \epsilon x y - d y$. -/
noncomputable def typeIVectorField (p : TypeIParams) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 0 * alleeFunc p.a (z 0) * (1 - z 0) - z 0 * z 1,
    p.eps * z 0 * z 1 - p.d * z 1]

@[simp]
theorem typeIVectorField_apply_zero (p : TypeIParams) (z : Fin 2 → ℝ) :
    typeIVectorField p z 0 = z 0 * alleeFunc p.a (z 0) * (1 - z 0) - z 0 * z 1 := by
  simp [typeIVectorField]

@[simp]
theorem typeIVectorField_apply_one (p : TypeIParams) (z : Fin 2 → ℝ) :
    typeIVectorField p z 1 = p.eps * z 0 * z 1 - p.d * z 1 := by
  simp [typeIVectorField]

/-- Exact algebraic rescaling identity between the dimensional and non-dimensional Holling
type-I vector fields under $x = N / K$ and $y = (A / \bar{r}) P$. -/
theorem dimTypeIVectorField_rescale (p : DimTypeIParams) (N P : ℝ) :
    ![(1 / p.K) * (dimTypeIVectorField p ![N, P] 0 / p.rBar),
      (p.A / p.rBar) * (dimTypeIVectorField p ![N, P] 1 / p.rBar)] =
      typeIVectorField (TypeIParams.ofDim p) ![(1 / p.K) * N, (p.A / p.rBar) * P] := by
  have hr : p.rBar ≠ 0 := p.rBar_pos.ne'
  have hK : p.K ≠ 0 := p.K_pos.ne'
  ext i
  fin_cases i
  · simp only [dimTypeIVectorField, typeIVectorField, TypeIParams.ofDim, alleeFunc,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hexp : -(p.aBar * p.K) * (1 / p.K * N) = -p.aBar * N := by
      field_simp [hK]
    rw [hexp]
    field_simp [hr, hK]
  · simp only [dimTypeIVectorField, typeIVectorField, TypeIParams.ofDim,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp
    field_simp [hr, hK]

/-- Trajectory equivalence between the dimensional and non-dimensional Holling type-I models
under $x(t) = (1/K) N(t/\bar{r})$ and $y(t) = (A/\bar{r}) P(t/\bar{r})$. -/
theorem dimTypeI_trajectory_iff (p : DimTypeIParams) (N P : ℝ → ℝ) :
    (∀ T : ℝ, HasDerivAt (fun s ↦ ![N s, P s]) (dimTypeIVectorField p ![N T, P T]) T) ↔
      (∀ t : ℝ, HasDerivAt
        (fun s ↦ ![(1 / p.K) * N (s / p.rBar), (p.A / p.rBar) * P (s / p.rBar)])
        (typeIVectorField (TypeIParams.ofDim p)
          ![(1 / p.K) * N (t / p.rBar), (p.A / p.rBar) * P (t / p.rBar)]) t) := by
  have hr : p.rBar ≠ 0 := p.rBar_pos.ne'
  have hK : p.K ≠ 0 := p.K_pos.ne'
  have hA : p.A ≠ 0 := p.A_pos.ne'
  constructor
  · intro hdim t
    have hT := hdim (t / p.rBar)
    have hN : HasDerivAt N (dimTypeIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 0)
        (t / p.rBar) := by
      simpa using (hasDerivAt_pi.mp hT 0)
    have hP : HasDerivAt P (dimTypeIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 1)
        (t / p.rBar) := by
      simpa using (hasDerivAt_pi.mp hT 1)
    have hs : HasDerivAt (fun s : ℝ ↦ s / p.rBar) (1 / p.rBar) t :=
      (hasDerivAt_id t).div_const p.rBar
    have h0 : HasDerivAt (fun s ↦ (1 / p.K) * N (s / p.rBar))
        ((1 / p.K) * (dimTypeIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 0 / p.rBar)) t := by
      have hc : HasDerivAt (fun s ↦ (1 / p.K) * N (s / p.rBar))
          ((1 / p.K) * (dimTypeIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 0 *
            (1 / p.rBar))) t :=
        (hN.comp t hs).const_mul (1 / p.K)
      convert hc using 1
      ring
    have h1 : HasDerivAt (fun s ↦ (p.A / p.rBar) * P (s / p.rBar))
        ((p.A / p.rBar) * (dimTypeIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 1 / p.rBar))
        t := by
      have hc : HasDerivAt (fun s ↦ (p.A / p.rBar) * P (s / p.rBar))
          ((p.A / p.rBar) * (dimTypeIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 1 *
            (1 / p.rBar))) t :=
        (hP.comp t hs).const_mul (p.A / p.rBar)
      convert hc using 1
      ring
    rw [← dimTypeIVectorField_rescale]
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa using h0
    · simpa using h1
  · intro hnd T
    have ht := hnd (p.rBar * T)
    have h0 : HasDerivAt (fun s ↦ (1 / p.K) * N (s / p.rBar))
        (typeIVectorField (TypeIParams.ofDim p)
          ![(1 / p.K) * N (p.rBar * T / p.rBar),
            (p.A / p.rBar) * P (p.rBar * T / p.rBar)] 0) (p.rBar * T) := by
      simpa using (hasDerivAt_pi.mp ht 0)
    have h1 : HasDerivAt (fun s ↦ (p.A / p.rBar) * P (s / p.rBar))
        (typeIVectorField (TypeIParams.ofDim p)
          ![(1 / p.K) * N (p.rBar * T / p.rBar),
            (p.A / p.rBar) * P (p.rBar * T / p.rBar)] 1) (p.rBar * T) := by
      simpa using (hasDerivAt_pi.mp ht 1)
    have hs : HasDerivAt (fun s : ℝ ↦ p.rBar * s) p.rBar T := by
      simpa using (hasDerivAt_id T).const_mul p.rBar
    have hN : HasDerivAt N
        (p.K * (typeIVectorField (TypeIParams.ofDim p)
          ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 0 * p.rBar)) T := by
      have hcomp := (h0.comp T hs).const_mul p.K
      have hfun : (fun s ↦ p.K * ((1 / p.K) * N (p.rBar * s / p.rBar))) = N := by
        ext s
        field_simp [hK, hr]
      have hev : p.K * (typeIVectorField (TypeIParams.ofDim p)
          ![(1 / p.K) * N (p.rBar * T / p.rBar),
            (p.A / p.rBar) * P (p.rBar * T / p.rBar)] 0 * p.rBar) =
          p.K * (typeIVectorField (TypeIParams.ofDim p)
            ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 0 * p.rBar) := by
        rw [mul_div_cancel_left₀ _ hr]
      rw [← hev]
      convert hcomp using 1
      exact hfun.symm
    have hP : HasDerivAt P
        ((p.rBar / p.A) * (typeIVectorField (TypeIParams.ofDim p)
          ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 1 * p.rBar)) T := by
      have hcomp := (h1.comp T hs).const_mul (p.rBar / p.A)
      have hfun : (fun s ↦ (p.rBar / p.A) * ((p.A / p.rBar) * P (p.rBar * s / p.rBar))) = P := by
        ext s
        field_simp [hA, hr]
      have hev : (p.rBar / p.A) * (typeIVectorField (TypeIParams.ofDim p)
          ![(1 / p.K) * N (p.rBar * T / p.rBar),
            (p.A / p.rBar) * P (p.rBar * T / p.rBar)] 1 * p.rBar) =
          (p.rBar / p.A) * (typeIVectorField (TypeIParams.ofDim p)
            ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 1 * p.rBar) := by
        rw [mul_div_cancel_left₀ _ hr]
      rw [← hev]
      convert hcomp using 1
      exact hfun.symm
    have hvec := congr_arg
      (fun v : Fin 2 → ℝ ↦ ![p.K * (v 0 * p.rBar), (p.rBar / p.A) * (v 1 * p.rBar)])
      (dimTypeIVectorField_rescale p (N T) (P T))
    have heq0 : p.K * (typeIVectorField (TypeIParams.ofDim p)
        ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 0 * p.rBar) =
        dimTypeIVectorField p ![N T, P T] 0 := by
      have h0' := congr_fun hvec 0
      simp only [Matrix.cons_val_zero] at h0'
      rw [← h0']
      field_simp [hK, hr]
    have heq1 : (p.rBar / p.A) * (typeIVectorField (TypeIParams.ofDim p)
        ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 1 * p.rBar) =
        dimTypeIVectorField p ![N T, P T] 1 := by
      have h1' := congr_fun hvec 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
      rw [← h1']
      field_simp [hA, hr]
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · rw [heq0] at hN; simpa using hN
    · rw [heq1] at hP; simpa using hP

/-! ### Section 4: Holling Type-II Parameter Structures & Non-Dimensionalization -/

/-- Dimensional parameters $(\bar{r}, \bar{a}, K, A, \bar{h}, \bar{\epsilon}, D)$ for the Holling
type-II specialist predator-prey model with Allee effect on the prey. -/
@[ext]
structure DimTypeIIParams where
  /-- Intrinsic growth rate $\bar{r} > 0$ of the prey. -/
  rBar : ℝ
  /-- Dimensional Allee parameter $\bar{a} > 0$. -/
  aBar : ℝ
  /-- Prey carrying capacity $K > 0$. -/
  K : ℝ
  /-- Predator attack rate $A > 0$. -/
  A : ℝ
  /-- Handling-time saturation constant $\bar{h} > 0$. -/
  hBar : ℝ
  /-- Food conversion efficiency $\bar{\epsilon} > 0$. -/
  epsBar : ℝ
  /-- Predator intrinsic mortality rate $D > 0$. -/
  D : ℝ
  rBar_pos : 0 < rBar
  aBar_pos : 0 < aBar
  K_pos : 0 < K
  A_pos : 0 < A
  hBar_pos : 0 < hBar
  epsBar_pos : 0 < epsBar
  D_pos : 0 < D

/-- Non-dimensional parameters $(a, \epsilon, d, h)$ for the Holling type-II model. -/
@[ext]
structure TypeIIParams where
  /-- Dimensionless Allee parameter $a > 0$. -/
  a : ℝ
  /-- Dimensionless predator conversion parameter $\epsilon > 0$. -/
  eps : ℝ
  /-- Dimensionless predator mortality rate $d > 0$. -/
  d : ℝ
  /-- Dimensionless handling-time parameter $h > 0$. -/
  h : ℝ
  a_pos : 0 < a
  eps_pos : 0 < eps
  d_pos : 0 < d
  h_pos : 0 < h

/-- Non-dimensionalization map $a = \bar{a} K$, $\epsilon = \bar{\epsilon} A K / \bar{r}$,
$d = D / \bar{r}$, $h = \bar{h} K$ (matching $h = A \bar{h} K$ when $A = 1$, or when the
dimensional Holling-II response is written $A N P / (1 + A \bar{h} N)$). -/
noncomputable def TypeIIParams.ofDim (p : DimTypeIIParams) : TypeIIParams where
  a := p.aBar * p.K
  eps := p.epsBar * p.A * p.K / p.rBar
  d := p.D / p.rBar
  h := p.hBar * p.K
  a_pos := mul_pos p.aBar_pos p.K_pos
  eps_pos := div_pos (mul_pos (mul_pos p.epsBar_pos p.A_pos) p.K_pos) p.rBar_pos
  d_pos := div_pos p.D_pos p.rBar_pos
  h_pos := mul_pos p.hBar_pos p.K_pos

theorem TypeIIParams.ofDim_def (p : DimTypeIIParams) :
    (TypeIIParams.ofDim p).a = p.aBar * p.K ∧
      (TypeIIParams.ofDim p).eps = p.epsBar * p.A * p.K / p.rBar ∧
      (TypeIIParams.ofDim p).d = p.D / p.rBar ∧
      (TypeIIParams.ofDim p).h = p.hBar * p.K := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Dimensional Holling type-II ODE vector field (Section 4, eqs. 18a–18b):
$\dot{N} = \bar{r} N (1 - e^{-\bar{a} N})(1 - N/K) - \frac{A N P}{1 + \bar{h} N}$,
$\dot{P} = \bar{\epsilon} \frac{A N P}{1 + \bar{h} N} - D P$. -/
noncomputable def dimTypeIIVectorField (p : DimTypeIIParams) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p.rBar * z 0 * alleeFunc p.aBar (z 0) * (1 - z 0 / p.K) -
      p.A * z 0 * z 1 / (1 + p.hBar * z 0),
    p.epsBar * (p.A * z 0 * z 1 / (1 + p.hBar * z 0)) - p.D * z 1]

@[simp]
theorem dimTypeIIVectorField_apply_zero (p : DimTypeIIParams) (z : Fin 2 → ℝ) :
    dimTypeIIVectorField p z 0 =
      p.rBar * z 0 * alleeFunc p.aBar (z 0) * (1 - z 0 / p.K) -
        p.A * z 0 * z 1 / (1 + p.hBar * z 0) := by rfl

@[simp]
theorem dimTypeIIVectorField_apply_one (p : DimTypeIIParams) (z : Fin 2 → ℝ) :
    dimTypeIIVectorField p z 1 =
      p.epsBar * (p.A * z 0 * z 1 / (1 + p.hBar * z 0)) - p.D * z 1 := by rfl

/-- Non-dimensional Holling type-II ODE vector field (Section 4, eqs. 21a–21b):
$\dot{x} = x(1 - e^{-ax})(1 - x) - \frac{x y}{1 + h x}$,
$\dot{y} = \epsilon \frac{x y}{1 + h x} - d y$. -/
noncomputable def typeIIVectorField (p : TypeIIParams) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 0 * alleeFunc p.a (z 0) * (1 - z 0) - z 0 * z 1 / (1 + p.h * z 0),
    p.eps * (z 0 * z 1 / (1 + p.h * z 0)) - p.d * z 1]

@[simp]
theorem typeIIVectorField_apply_zero (p : TypeIIParams) (z : Fin 2 → ℝ) :
    typeIIVectorField p z 0 =
      z 0 * alleeFunc p.a (z 0) * (1 - z 0) - z 0 * z 1 / (1 + p.h * z 0) := by
  simp [typeIIVectorField]

@[simp]
theorem typeIIVectorField_apply_one (p : TypeIIParams) (z : Fin 2 → ℝ) :
    typeIIVectorField p z 1 = p.eps * (z 0 * z 1 / (1 + p.h * z 0)) - p.d * z 1 := by
  simp [typeIIVectorField]

/-- Exact algebraic rescaling identity between the dimensional and non-dimensional Holling
type-II vector fields under $x = N / K$ and $y = (A / \bar{r}) P$. -/
theorem dimTypeIIVectorField_rescale (p : DimTypeIIParams) (N P : ℝ) :
    ![(1 / p.K) * (dimTypeIIVectorField p ![N, P] 0 / p.rBar),
      (p.A / p.rBar) * (dimTypeIIVectorField p ![N, P] 1 / p.rBar)] =
      typeIIVectorField (TypeIIParams.ofDim p) ![(1 / p.K) * N, (p.A / p.rBar) * P] := by
  have hr : p.rBar ≠ 0 := p.rBar_pos.ne'
  have hK : p.K ≠ 0 := p.K_pos.ne'
  have hden : 1 + p.hBar * p.K * (1 / p.K * N) = 1 + p.hBar * N := by
    field_simp [hK]
  ext i
  fin_cases i
  · simp only [dimTypeIIVectorField, typeIIVectorField, TypeIIParams.ofDim, alleeFunc,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hexp : -(p.aBar * p.K) * (1 / p.K * N) = -p.aBar * N := by
      field_simp [hK]
    rw [hexp, hden]
    field_simp [hr, hK]
  · simp only [dimTypeIIVectorField, typeIIVectorField, TypeIIParams.ofDim,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp
    rw [hden]
    field_simp [hr, hK]

/-- Trajectory equivalence between the dimensional and non-dimensional Holling type-II models
under $x(t) = (1/K) N(t/\bar{r})$ and $y(t) = (A/\bar{r}) P(t/\bar{r})$. -/
theorem dimTypeII_trajectory_iff (p : DimTypeIIParams) (N P : ℝ → ℝ) :
    (∀ T : ℝ, HasDerivAt (fun s ↦ ![N s, P s]) (dimTypeIIVectorField p ![N T, P T]) T) ↔
      (∀ t : ℝ, HasDerivAt
        (fun s ↦ ![(1 / p.K) * N (s / p.rBar), (p.A / p.rBar) * P (s / p.rBar)])
        (typeIIVectorField (TypeIIParams.ofDim p)
          ![(1 / p.K) * N (t / p.rBar), (p.A / p.rBar) * P (t / p.rBar)]) t) := by
  have hr : p.rBar ≠ 0 := p.rBar_pos.ne'
  have hK : p.K ≠ 0 := p.K_pos.ne'
  have hA : p.A ≠ 0 := p.A_pos.ne'
  constructor
  · intro hdim t
    have hT := hdim (t / p.rBar)
    have hN : HasDerivAt N (dimTypeIIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 0)
        (t / p.rBar) := by
      simpa using (hasDerivAt_pi.mp hT 0)
    have hP : HasDerivAt P (dimTypeIIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 1)
        (t / p.rBar) := by
      simpa using (hasDerivAt_pi.mp hT 1)
    have hs : HasDerivAt (fun s : ℝ ↦ s / p.rBar) (1 / p.rBar) t :=
      (hasDerivAt_id t).div_const p.rBar
    have h0 : HasDerivAt (fun s ↦ (1 / p.K) * N (s / p.rBar))
        ((1 / p.K) * (dimTypeIIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 0 / p.rBar)) t := by
      have hc : HasDerivAt (fun s ↦ (1 / p.K) * N (s / p.rBar))
          ((1 / p.K) * (dimTypeIIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 0 *
            (1 / p.rBar))) t :=
        (hN.comp t hs).const_mul (1 / p.K)
      convert hc using 1
      ring
    have h1 : HasDerivAt (fun s ↦ (p.A / p.rBar) * P (s / p.rBar))
        ((p.A / p.rBar) * (dimTypeIIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 1 / p.rBar))
        t := by
      have hc : HasDerivAt (fun s ↦ (p.A / p.rBar) * P (s / p.rBar))
          ((p.A / p.rBar) * (dimTypeIIVectorField p ![N (t / p.rBar), P (t / p.rBar)] 1 *
            (1 / p.rBar))) t :=
        (hP.comp t hs).const_mul (p.A / p.rBar)
      convert hc using 1
      ring
    rw [← dimTypeIIVectorField_rescale]
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa using h0
    · simpa using h1
  · intro hnd T
    have ht := hnd (p.rBar * T)
    have h0 : HasDerivAt (fun s ↦ (1 / p.K) * N (s / p.rBar))
        (typeIIVectorField (TypeIIParams.ofDim p)
          ![(1 / p.K) * N (p.rBar * T / p.rBar),
            (p.A / p.rBar) * P (p.rBar * T / p.rBar)] 0) (p.rBar * T) := by
      simpa using (hasDerivAt_pi.mp ht 0)
    have h1 : HasDerivAt (fun s ↦ (p.A / p.rBar) * P (s / p.rBar))
        (typeIIVectorField (TypeIIParams.ofDim p)
          ![(1 / p.K) * N (p.rBar * T / p.rBar),
            (p.A / p.rBar) * P (p.rBar * T / p.rBar)] 1) (p.rBar * T) := by
      simpa using (hasDerivAt_pi.mp ht 1)
    have hs : HasDerivAt (fun s : ℝ ↦ p.rBar * s) p.rBar T := by
      simpa using (hasDerivAt_id T).const_mul p.rBar
    have hN : HasDerivAt N
        (p.K * (typeIIVectorField (TypeIIParams.ofDim p)
          ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 0 * p.rBar)) T := by
      have hcomp := (h0.comp T hs).const_mul p.K
      have hfun : (fun s ↦ p.K * ((1 / p.K) * N (p.rBar * s / p.rBar))) = N := by
        ext s
        field_simp [hK, hr]
      have hev : p.K * (typeIIVectorField (TypeIIParams.ofDim p)
          ![(1 / p.K) * N (p.rBar * T / p.rBar),
            (p.A / p.rBar) * P (p.rBar * T / p.rBar)] 0 * p.rBar) =
          p.K * (typeIIVectorField (TypeIIParams.ofDim p)
            ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 0 * p.rBar) := by
        rw [mul_div_cancel_left₀ _ hr]
      rw [← hev]
      convert hcomp using 1
      exact hfun.symm
    have hP : HasDerivAt P
        ((p.rBar / p.A) * (typeIIVectorField (TypeIIParams.ofDim p)
          ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 1 * p.rBar)) T := by
      have hcomp := (h1.comp T hs).const_mul (p.rBar / p.A)
      have hfun : (fun s ↦ (p.rBar / p.A) * ((p.A / p.rBar) * P (p.rBar * s / p.rBar))) = P := by
        ext s
        field_simp [hA, hr]
      have hev : (p.rBar / p.A) * (typeIIVectorField (TypeIIParams.ofDim p)
          ![(1 / p.K) * N (p.rBar * T / p.rBar),
            (p.A / p.rBar) * P (p.rBar * T / p.rBar)] 1 * p.rBar) =
          (p.rBar / p.A) * (typeIIVectorField (TypeIIParams.ofDim p)
            ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 1 * p.rBar) := by
        rw [mul_div_cancel_left₀ _ hr]
      rw [← hev]
      convert hcomp using 1
      exact hfun.symm
    have hvec := congr_arg
      (fun v : Fin 2 → ℝ ↦ ![p.K * (v 0 * p.rBar), (p.rBar / p.A) * (v 1 * p.rBar)])
      (dimTypeIIVectorField_rescale p (N T) (P T))
    have heq0 : p.K * (typeIIVectorField (TypeIIParams.ofDim p)
        ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 0 * p.rBar) =
        dimTypeIIVectorField p ![N T, P T] 0 := by
      have h0' := congr_fun hvec 0
      simp only [Matrix.cons_val_zero] at h0'
      rw [← h0']
      field_simp [hK, hr]
    have heq1 : (p.rBar / p.A) * (typeIIVectorField (TypeIIParams.ofDim p)
        ![(1 / p.K) * N T, (p.A / p.rBar) * P T] 1 * p.rBar) =
        dimTypeIIVectorField p ![N T, P T] 1 := by
      have h1' := congr_fun hvec 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
      rw [← h1']
      field_simp [hA, hr]
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · rw [heq0] at hN; simpa using hN
    · rw [heq1] at hP; simpa using hP

/-! ### Equilibrium Points and Critical Thresholds -/

/-- The trivial extinction boundary equilibrium $E_0 = (0, 0)$. -/
def eqZero : Fin 2 → ℝ :=
  ![0, 0]

theorem eqZero_def : eqZero = ![0, 0] := by rfl

@[simp]
theorem eqZero_zero : eqZero 0 = 0 := by
  simp [eqZero]

@[simp]
theorem eqZero_one : eqZero 1 = 0 := by
  simp [eqZero]

/-- The predator-free boundary equilibrium $E_1 = (1, 0)$. -/
def eqOne : Fin 2 → ℝ :=
  ![1, 0]

theorem eqOne_def : eqOne = ![1, 0] := by rfl

@[simp]
theorem eqOne_zero : eqOne 0 = 1 := by
  simp [eqOne]

@[simp]
theorem eqOne_one : eqOne 1 = 0 := by
  simp [eqOne]

/-- Prey coordinate $x^* = d / \epsilon$ of the interior fixed point for Holling type-I. -/
noncomputable def TypeIParams.xStar (p : TypeIParams) : ℝ :=
  p.d / p.eps

theorem TypeIParams.xStar_def (p : TypeIParams) : p.xStar = p.d / p.eps := by
  simp [TypeIParams.xStar]

@[simp]
theorem TypeIParams.xStar_apply (p : TypeIParams) : p.xStar = p.d / p.eps := by
  simp [TypeIParams.xStar]

/-- Predator coordinate $y^* = (1 - d/\epsilon)(1 - e^{-ad/\epsilon})$ of the interior fixed
point for Holling type-I. -/
noncomputable def TypeIParams.yStar (p : TypeIParams) : ℝ :=
  (1 - p.xStar) * alleeFunc p.a p.xStar

theorem TypeIParams.yStar_def (p : TypeIParams) :
    p.yStar = (1 - p.xStar) * alleeFunc p.a p.xStar := by
  simp [TypeIParams.yStar]

@[simp]
theorem TypeIParams.yStar_apply (p : TypeIParams) :
    p.yStar = (1 - p.xStar) * alleeFunc p.a p.xStar := by
  simp [TypeIParams.yStar]

/-- Interior fixed point $E^*(x^*, y^*)$ for Holling type-I. -/
noncomputable def TypeIParams.interiorEq (p : TypeIParams) : Fin 2 → ℝ :=
  ![p.xStar, p.yStar]

theorem TypeIParams.interiorEq_def (p : TypeIParams) :
    p.interiorEq = ![p.xStar, p.yStar] := by rfl

@[simp]
theorem TypeIParams.interiorEq_zero (p : TypeIParams) : p.interiorEq 0 = p.xStar := by
  simp [TypeIParams.interiorEq]

@[simp]
theorem TypeIParams.interiorEq_one (p : TypeIParams) : p.interiorEq 1 = p.yStar := by
  simp [TypeIParams.interiorEq]

/-- Transcritical coexistence threshold $\epsilon_0 = d(1 + h)$ for Holling type-II. -/
noncomputable def TypeIIParams.epsZero (p : TypeIIParams) : ℝ :=
  p.d * (1 + p.h)

theorem TypeIIParams.epsZero_def (p : TypeIIParams) : p.epsZero = p.d * (1 + p.h) := by
  simp [TypeIIParams.epsZero]

@[simp]
theorem TypeIIParams.epsZero_apply (p : TypeIIParams) : p.epsZero = p.d * (1 + p.h) := by
  simp [TypeIIParams.epsZero]

/-- Critical Hopf-existence threshold
$\epsilon_{\mathrm{critical}} = d h \left(1 + \frac{3}{h - 1 + \sqrt{h^2 + h + 1}}\right)$
for Holling type-II (Section 4, eq. 31). -/
noncomputable def TypeIIParams.epsCritical (p : TypeIIParams) : ℝ :=
  p.d * p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)))

theorem TypeIIParams.epsCritical_def (p : TypeIIParams) :
    p.epsCritical = p.d * p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))) := by
  simp [TypeIIParams.epsCritical]

@[simp]
theorem TypeIIParams.epsCritical_apply (p : TypeIIParams) :
    p.epsCritical = p.d * p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))) := by
  simp [TypeIIParams.epsCritical]

/-- Prey coordinate $x^* = d / (\epsilon - d h)$ of the interior fixed point for Holling type-II. -/
noncomputable def TypeIIParams.xStar (p : TypeIIParams) : ℝ :=
  p.d / (p.eps - p.d * p.h)

theorem TypeIIParams.xStar_def (p : TypeIIParams) : p.xStar = p.d / (p.eps - p.d * p.h) := by
  simp [TypeIIParams.xStar]

@[simp]
theorem TypeIIParams.xStar_apply (p : TypeIIParams) : p.xStar = p.d / (p.eps - p.d * p.h) := by
  simp [TypeIIParams.xStar]

/-- Predator coordinate $y^* = (1 - e^{-a x^*})(1 - x^*)(1 + h x^*)$ of the interior fixed point
for Holling type-II. -/
noncomputable def TypeIIParams.yStar (p : TypeIIParams) : ℝ :=
  alleeFunc p.a p.xStar * (1 - p.xStar) * (1 + p.h * p.xStar)

theorem TypeIIParams.yStar_def (p : TypeIIParams) :
    p.yStar = alleeFunc p.a p.xStar * (1 - p.xStar) * (1 + p.h * p.xStar) := by
  simp [TypeIIParams.yStar]

@[simp]
theorem TypeIIParams.yStar_apply (p : TypeIIParams) :
    p.yStar = alleeFunc p.a p.xStar * (1 - p.xStar) * (1 + p.h * p.xStar) := by
  simp [TypeIIParams.yStar]

/-- Interior fixed point $E^*(x^*, y^*)$ for Holling type-II. -/
noncomputable def TypeIIParams.interiorEq (p : TypeIIParams) : Fin 2 → ℝ :=
  ![p.xStar, p.yStar]

theorem TypeIIParams.interiorEq_def (p : TypeIIParams) :
    p.interiorEq = ![p.xStar, p.yStar] := by rfl

@[simp]
theorem TypeIIParams.interiorEq_zero (p : TypeIIParams) : p.interiorEq 0 = p.xStar := by
  simp [TypeIIParams.interiorEq]

@[simp]
theorem TypeIIParams.interiorEq_one (p : TypeIIParams) : p.interiorEq 1 = p.yStar := by
  simp [TypeIIParams.interiorEq]

end Papers.arxiv_2503_01250
