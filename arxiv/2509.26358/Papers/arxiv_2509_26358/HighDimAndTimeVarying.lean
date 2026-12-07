module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling-Zhe Zai, Lei-Lei Guo, Zhi-Yong Zhang,
   "HANN: Homotopy auxiliary neural network for solving nonlinear algebraic equations",
   arXiv:2509.26358 (v2), https://arxiv.org/abs/2509.26358. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# High-Dimensional Benchmarks and Multivariate Time-Varying Systems

This module formalizes under standard Lean axioms the high-dimensional algebraic benchmark
systems (ten coupled equations in $\mathbb{R}^{10}$) and the four-dimensional time-varying
nonlinear algebraic system studied in Subsections 3.3.1, 3.3.2, and 3.4 of Ling-Zhe Zai,
Lei-Lei Guo, and Zhi-Yong Zhang, *"HANN: Homotopy auxiliary neural network for solving nonlinear
algebraic equations"* (`arXiv:2509.26358v2`).

## Main declarations

* **Interval arithmetic ten-variable cubic system**:
  - `intervalArithSys`: the ten-equation cubic polynomial system on `EuclideanSpace ℝ (Fin 10)`.
  - `intervalArithDomain`: the hypercube search domain $[-30, 30]^{10}$.
  - `intervalArithFixedMap` and `intervalArithHalfBox`: the associated fixed-point operator on
    `Fin 10 → ℝ` and the forward-invariant box $[0, 1/2]^{10}$.
  - `contDiff_intervalArithSys`: smoothness ($C^\infty$) of `intervalArithSys`.
  - `mapsTo_intervalArithFixedMap_halfBox`, `lipschitzOnWith_intervalArithFixedMap_halfBox`, and
    `contractingWith_intervalArithFixedMap_halfBox`: self-mapping and Banach contraction with
    constant $K = 1/5$ in the supremum metric on $[0, 1/2]^{10}$.
  - `exists_unique_intervalArithSys_in_halfBox` and `exists_intervalArithSys_in_domain`: unique
    solvability in $[0, 1/2]^{10}$ (lying strictly in $(0, 1/2)^{10}$) and existence inside the
    benchmark search box $[-30, 30]^{10}$.
* **Combustion chemistry ten-variable sparse polynomial system**:
  - `combustionSys`: the ten-equation sparse quadratic/cubic chemical equilibrium system at
    $3000\,^\circ\mathrm{C}$ on `EuclideanSpace ℝ (Fin 10)`.
  - `contDiff_combustionSys`: smoothness ($C^\infty$) of `combustionSys`.
  - `combustionScale`, `combustionUnscale`, and `combustionScaledSys`: the $10^{-5}$ coordinate
    scaling bijection $x = 10^{-5} z$ and exact solution correspondence.
  - `exists_pos_combustionSys_solution`: existence of a strictly positive physical equilibrium
    $x^* \in (0, \infty)^{10}$ solving `combustionSys x* = 0`.
* **Multivariate time-varying nonlinear system and loss functional**:
  - `timeVaryingSysPaper` and `timeVaryingClaimedSol`: the verbatim four-component time-varying
    system and closed-form trajectory on $t \in [0, 10]$.
  - `timeVaryingSysPaper_claimedSol_eq`, `timeVaryingSysPaper_claimedSol_ne_zero`, and
    `not_exists_timeVaryingSysPaper_sol_of_lt_two`: exact residual evaluation showing the fourth
    residual equals $(t - 2)(t - 3)$ and proving that no real solution with $x_1 > 0$ exists for
    any $t < 2$ with $t \neq -1$ (in particular on $[0, 2)$ and at $t = 0$).
  - `timeVaryingSysLinear` and `timeVaryingSysLinear_eq_zero_iff`: linear-$x_4$ repair (matching
    the cited Zhang-dynamics benchmark) for which `timeVaryingClaimedSol t` is the unique positive
    solution for every $t > -1$ (hence on $[0, 10]$).
  - `timeVaryingSysPaper_eq_zero_iff_of_two_le`: exact two-branch real solution characterization
    for the verbatim system on $t \in [2, 10]$ with $x_4(t) = \pm\sqrt{t - 2}$.
  - `timeVaryingComponentInitLoss`, `timeVaryingComponentCollocLoss`, `timeVaryingTotalLoss`, and
    `timeVaryingTotalLoss_eq_zero_iff`: nonnegativity and exact zero-loss characterization of the
    initial-anchor plus collocation mean-squared residual objective.

## Source correspondence

* Subsection 3.3.1, `\label{example-6}` (eq. 7, lines 453–519): `intervalArithSys`,
  `intervalArithDomain`, `intervalArithFixedMap`, `exists_unique_intervalArithSys_in_halfBox`,
  `exists_intervalArithSys_in_domain`.
* Subsection 3.3.2, `\label{example-7}` (eq. 8, lines 522–573): `combustionSys`,
  `combustionScale`, `combustionScaledSys`, `exists_pos_combustionSys_solution`.
* Subsection 3.4, `\label{example-8}` (eq. 9), `\label{true-so}` (eq. 10), and
  `\label{eq:MSE-time}` (eq. 11, lines 592–629): `timeVaryingSysPaper`, `timeVaryingClaimedSol`,
  `timeVaryingSysLinear`, `timeVaryingTotalLoss`, `timeVaryingTotalLoss_eq_zero_iff`.

## Formalization Notes

In Subsection 3.4 of `arXiv:2509.26358v2`, the fourth equation of `\label{example-8}` (line 599)
is printed with a quadratic term $x_4^2(t) - t = 0$, whereas the stated closed-form solution
`\label{true-so}` (line 604) gives $x_4^*(t) = t - 2$ and line 611 states that $x^*(0)$ is
obtained by solving `\label{example-8}` at $t = 0$. Substituting `\label{true-so}` into
`\label{example-8}` yields $f_1 = f_2 = f_3 = 0$ identically, while $f_4 = (t - 2)(t - 3)$, which
is nonzero for all $t \in [0, 10] \setminus \{2, 3\}$ (`timeVaryingSysPaper_claimedSol_ne_zero`);
moreover, any real root of `\label{example-8}` with $x_1(t) > 0$ forces $x_4^2(t) = t - 2$, so no
real solution exists for $t \in [0, 2)$, including $t = 0$
(`not_exists_timeVaryingSysPaper_sol_of_lt_two`). Both natural repairs are proved here: replacing
$x_4^2(t)$ with linear $x_4(t)$ makes `timeVaryingClaimedSol t` the unique solution on
$(-1, \infty)$ (`timeVaryingSysLinear_eq_zero_iff`), while retaining $x_4^2(t)$ on $t \in [2, 10]$
yields the two branches $x_4(t) = \pm\sqrt{t - 2}$ (`timeVaryingSysPaper_eq_zero_iff_of_two_le`).
-/

public section

namespace Papers.arxiv_2509_26358

/-! ### 1. Ten-Dimensional Interval Arithmetic Cubic Benchmark -/

/-- The ten-dimensional cubic polynomial benchmark system from interval arithmetic on
`EuclideanSpace ℝ (Fin 10)`, written in 0-indexed coordinates for $(x_1, \dots, x_{10})$.
Each component has the form $x_i - c_i - a_i x_{j_i} x_{k_i} x_{l_i}$. -/
noncomputable def intervalArithSys
    (x : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 10) :=
  WithLp.toLp 2 ![
    x.ofLp 0 - 0.25428722 - 0.18324757 * (x.ofLp 3 * x.ofLp 2 * x.ofLp 8),
    x.ofLp 1 - 0.37842197 - 0.16275449 * (x.ofLp 0 * x.ofLp 9 * x.ofLp 5),
    x.ofLp 2 - 0.27162577 - 0.16955071 * (x.ofLp 0 * x.ofLp 1 * x.ofLp 9),
    x.ofLp 3 - 0.19807914 - 0.15585316 * (x.ofLp 6 * x.ofLp 0 * x.ofLp 5),
    x.ofLp 4 - 0.44166728 - 0.19950920 * (x.ofLp 6 * x.ofLp 5 * x.ofLp 2),
    x.ofLp 5 - 0.14654113 - 0.18922793 * (x.ofLp 7 * x.ofLp 4 * x.ofLp 9),
    x.ofLp 6 - 0.42937161 - 0.21180486 * (x.ofLp 1 * x.ofLp 4 * x.ofLp 7),
    x.ofLp 7 - 0.07056438 - 0.17081208 * (x.ofLp 0 * x.ofLp 6 * x.ofLp 5),
    x.ofLp 8 - 0.34504906 - 0.19612740 * (x.ofLp 9 * x.ofLp 5 * x.ofLp 7),
    x.ofLp 9 - 0.42651102 - 0.21466544 * (x.ofLp 3 * x.ofLp 7 * x.ofLp 0)
  ]

/-- Explicit unfolding of `intervalArithSys`. -/
theorem intervalArithSys_def (x : EuclideanSpace ℝ (Fin 10)) :
    intervalArithSys x = WithLp.toLp 2 ![
      x.ofLp 0 - 0.25428722 - 0.18324757 * (x.ofLp 3 * x.ofLp 2 * x.ofLp 8),
      x.ofLp 1 - 0.37842197 - 0.16275449 * (x.ofLp 0 * x.ofLp 9 * x.ofLp 5),
      x.ofLp 2 - 0.27162577 - 0.16955071 * (x.ofLp 0 * x.ofLp 1 * x.ofLp 9),
      x.ofLp 3 - 0.19807914 - 0.15585316 * (x.ofLp 6 * x.ofLp 0 * x.ofLp 5),
      x.ofLp 4 - 0.44166728 - 0.19950920 * (x.ofLp 6 * x.ofLp 5 * x.ofLp 2),
      x.ofLp 5 - 0.14654113 - 0.18922793 * (x.ofLp 7 * x.ofLp 4 * x.ofLp 9),
      x.ofLp 6 - 0.42937161 - 0.21180486 * (x.ofLp 1 * x.ofLp 4 * x.ofLp 7),
      x.ofLp 7 - 0.07056438 - 0.17081208 * (x.ofLp 0 * x.ofLp 6 * x.ofLp 5),
      x.ofLp 8 - 0.34504906 - 0.19612740 * (x.ofLp 9 * x.ofLp 5 * x.ofLp 7),
      x.ofLp 9 - 0.42651102 - 0.21466544 * (x.ofLp 3 * x.ofLp 7 * x.ofLp 0)
    ] := by rfl

/-- The hypercube search domain $\Omega = [-30, 30]^{10}$ in `EuclideanSpace ℝ (Fin 10)`. -/
def intervalArithDomain : Set (EuclideanSpace ℝ (Fin 10)) :=
  {x | ∀ i : Fin 10, x.ofLp i ∈ Set.Icc (-30 : ℝ) 30}

/-- Explicit set-builder characterization of `intervalArithDomain`. -/
theorem intervalArithDomain_def :
    intervalArithDomain = {x | ∀ i : Fin 10, x.ofLp i ∈ Set.Icc (-30 : ℝ) 30} := by rfl

/-- Coordinatewise membership characterization for `intervalArithDomain`. -/
@[simp, grind =]
theorem mem_intervalArithDomain_iff (x : EuclideanSpace ℝ (Fin 10)) :
    x ∈ intervalArithDomain ↔ ∀ i : Fin 10, x.ofLp i ∈ Set.Icc (-30 : ℝ) 30 := by rfl

/-- Fixed-point operator $G : \mathbb{R}^{10} \to \mathbb{R}^{10}$ associated with
`intervalArithSys`, given componentwise by $G_i(v) = c_i + a_i v_{j_i} v_{k_i} v_{l_i}$. -/
def intervalArithFixedMap (v : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ![
    0.25428722 + 0.18324757 * (v 3 * v 2 * v 8),
    0.37842197 + 0.16275449 * (v 0 * v 9 * v 5),
    0.27162577 + 0.16955071 * (v 0 * v 1 * v 9),
    0.19807914 + 0.15585316 * (v 6 * v 0 * v 5),
    0.44166728 + 0.19950920 * (v 6 * v 5 * v 2),
    0.14654113 + 0.18922793 * (v 7 * v 4 * v 9),
    0.42937161 + 0.21180486 * (v 1 * v 4 * v 7),
    0.07056438 + 0.17081208 * (v 0 * v 6 * v 5),
    0.34504906 + 0.19612740 * (v 9 * v 5 * v 7),
    0.42651102 + 0.21466544 * (v 3 * v 7 * v 0)
  ]

/-- Explicit unfolding of `intervalArithFixedMap`. -/
theorem intervalArithFixedMap_def (v : Fin 10 → ℝ) :
    intervalArithFixedMap v = ![
      0.25428722 + 0.18324757 * (v 3 * v 2 * v 8),
      0.37842197 + 0.16275449 * (v 0 * v 9 * v 5),
      0.27162577 + 0.16955071 * (v 0 * v 1 * v 9),
      0.19807914 + 0.15585316 * (v 6 * v 0 * v 5),
      0.44166728 + 0.19950920 * (v 6 * v 5 * v 2),
      0.14654113 + 0.18922793 * (v 7 * v 4 * v 9),
      0.42937161 + 0.21180486 * (v 1 * v 4 * v 7),
      0.07056438 + 0.17081208 * (v 0 * v 6 * v 5),
      0.34504906 + 0.19612740 * (v 9 * v 5 * v 7),
      0.42651102 + 0.21466544 * (v 3 * v 7 * v 0)
    ] := by rfl

/-- Closed positive half-unit box $B = [0, 1/2]^{10}$ on which `intervalArithFixedMap` is a Banach
contraction in the supremum norm. -/
def intervalArithHalfBox : Set (Fin 10 → ℝ) :=
  {v | ∀ i : Fin 10, v i ∈ Set.Icc (0 : ℝ) (1 / 2)}

/-- Explicit set-builder characterization of `intervalArithHalfBox`. -/
theorem intervalArithHalfBox_def :
    intervalArithHalfBox = {v | ∀ i : Fin 10, v i ∈ Set.Icc (0 : ℝ) (1 / 2)} := by rfl

/-- Coordinatewise membership characterization for `intervalArithHalfBox`. -/
@[simp, grind =]
theorem mem_intervalArithHalfBox_iff (v : Fin 10 → ℝ) :
    v ∈ intervalArithHalfBox ↔ ∀ i : Fin 10, v i ∈ Set.Icc (0 : ℝ) (1 / 2) := by rfl

private def iaConst : Fin 10 → ℝ :=
  ![0.25428722, 0.37842197, 0.27162577, 0.19807914, 0.44166728,
    0.14654113, 0.42937161, 0.07056438, 0.34504906, 0.42651102]

private def iaCoeff : Fin 10 → ℝ :=
  ![0.18324757, 0.16275449, 0.16955071, 0.15585316, 0.19950920,
    0.18922793, 0.21180486, 0.17081208, 0.19612740, 0.21466544]

private def iaIdx1 : Fin 10 → Fin 10 := ![3, 0, 0, 6, 6, 7, 1, 0, 9, 3]
private def iaIdx2 : Fin 10 → Fin 10 := ![2, 9, 1, 0, 5, 4, 4, 6, 5, 7]
private def iaIdx3 : Fin 10 → Fin 10 := ![8, 5, 9, 5, 2, 9, 7, 5, 7, 0]

private theorem intervalArithFixedMap_eq_formula (v : Fin 10 → ℝ) (i : Fin 10) :
    intervalArithFixedMap v i =
      iaConst i + iaCoeff i * (v (iaIdx1 i) * v (iaIdx2 i) * v (iaIdx3 i)) := by
  fin_cases i <;> rfl

private theorem intervalArithSys_apply_eq_sub_fixedMap
    (x : EuclideanSpace ℝ (Fin 10)) (i : Fin 10) :
    (intervalArithSys x).ofLp i = x.ofLp i - intervalArithFixedMap x.ofLp i := by
  fin_cases i <;> simp [intervalArithSys, intervalArithFixedMap] <;> ring

/-- A vector `x` solves `intervalArithSys x = 0` if and only if its underlying coordinate tuple is
a fixed point of `intervalArithFixedMap`. -/
@[simp, grind =]
theorem intervalArithSys_eq_zero_iff (x : EuclideanSpace ℝ (Fin 10)) :
    intervalArithSys x = 0 ↔ intervalArithFixedMap x.ofLp = x.ofLp := by
  constructor
  · intro hx
    ext i
    have hi : (intervalArithSys x).ofLp i = 0 := by rw [hx]; rfl
    rw [intervalArithSys_apply_eq_sub_fixedMap, sub_eq_zero] at hi
    exact hi.symm
  · intro hx
    ext i
    change (intervalArithSys x).ofLp i = 0
    rw [intervalArithSys_apply_eq_sub_fixedMap, hx, sub_self]

/-- The ten-dimensional cubic system `intervalArithSys` is smooth ($C^\infty$) on
`EuclideanSpace ℝ (Fin 10)`. -/
theorem contDiff_intervalArithSys : ContDiff ℝ ⊤ intervalArithSys := by
  rw [contDiff_euclidean]
  intro i
  have hproj : ∀ j : Fin 10, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) => x.ofLp j) :=
    fun j => ((PiLp.proj (p := 2) (β := fun _ : Fin 10 => ℝ) j :
      EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)).contDiff
  have hsub :
      (fun x : EuclideanSpace ℝ (Fin 10) => intervalArithSys x i) =
        fun x => x.ofLp i -
          (iaConst i + iaCoeff i *
            (x.ofLp (iaIdx1 i) * x.ofLp (iaIdx2 i) * x.ofLp (iaIdx3 i))) := by
    ext x
    rw [intervalArithSys_apply_eq_sub_fixedMap, intervalArithFixedMap_eq_formula]
  rw [hsub]
  exact (hproj i).sub (contDiff_const.add (contDiff_const.mul
    (((hproj (iaIdx1 i)).mul (hproj (iaIdx2 i))).mul (hproj (iaIdx3 i)))))

private theorem iaConst_pos (i : Fin 10) : 0 < iaConst i := by
  fin_cases i <;> norm_num [iaConst]

private theorem iaCoeff_nonneg (i : Fin 10) : 0 ≤ iaCoeff i := by
  fin_cases i <;> norm_num [iaCoeff]

private theorem iaConst_add_div_eight_lt_half (i : Fin 10) :
    iaConst i + iaCoeff i * (1 / 8 : ℝ) < 1 / 2 := by
  fin_cases i <;> norm_num [iaConst, iaCoeff]

private theorem iaCoeff_mul_three_fourths_le_fifth (i : Fin 10) :
    iaCoeff i * (3 / 4 : ℝ) ≤ 1 / 5 := by
  fin_cases i <;> norm_num [iaCoeff]

/-- The box `intervalArithHalfBox` is closed in `Fin 10 → ℝ`. -/
theorem isClosed_intervalArithHalfBox : IsClosed intervalArithHalfBox := by
  have heq : intervalArithHalfBox = ⋂ i : Fin 10, {v | v i ∈ Set.Icc (0 : ℝ) (1 / 2)} := by
    ext v
    simp [intervalArithHalfBox]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)

/-- Every vector in `intervalArithHalfBox` is mapped strictly into the open box $(0, 1/2)^{10}$ by
`intervalArithFixedMap`. -/
theorem intervalArithFixedMap_mem_Ioo_of_mem_halfBox
    {v : Fin 10 → ℝ} (hv : v ∈ intervalArithHalfBox) (i : Fin 10) :
    intervalArithFixedMap v i ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rw [intervalArithFixedMap_eq_formula]
  have h1 := hv (iaIdx1 i)
  have h2 := hv (iaIdx2 i)
  have h3 := hv (iaIdx3 i)
  have hprod_nonneg : 0 ≤ v (iaIdx1 i) * v (iaIdx2 i) * v (iaIdx3 i) :=
    mul_nonneg (mul_nonneg h1.1 h2.1) h3.1
  have hprod_le : v (iaIdx1 i) * v (iaIdx2 i) * v (iaIdx3 i) ≤ 1 / 8 := by
    have h12 : v (iaIdx1 i) * v (iaIdx2 i) ≤ (1 / 2) * (1 / 2) :=
      mul_le_mul h1.2 h2.2 h2.1 (by norm_num)
    have h123 : v (iaIdx1 i) * v (iaIdx2 i) * v (iaIdx3 i) ≤ ((1 / 2) * (1 / 2)) * (1 / 2) :=
      mul_le_mul h12 h3.2 h3.1 (by norm_num)
    linarith
  have ha := iaCoeff_nonneg i
  have hc := iaConst_pos i
  have hbound := iaConst_add_div_eight_lt_half i
  refine ⟨?_, ?_⟩
  · have hmul : 0 ≤ iaCoeff i * (v (iaIdx1 i) * v (iaIdx2 i) * v (iaIdx3 i)) :=
      mul_nonneg ha hprod_nonneg
    linarith
  · have hmul : iaCoeff i * (v (iaIdx1 i) * v (iaIdx2 i) * v (iaIdx3 i)) ≤
        iaCoeff i * (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hprod_le ha
    linarith

/-- The fixed-point operator `intervalArithFixedMap` maps `intervalArithHalfBox` into itself. -/
theorem mapsTo_intervalArithFixedMap_halfBox :
    Set.MapsTo intervalArithFixedMap intervalArithHalfBox intervalArithHalfBox :=
  fun _ hv i => Set.Ioo_subset_Icc_self (intervalArithFixedMap_mem_Ioo_of_mem_halfBox hv i)

private theorem trilinear_abs_sub_le_three_fourths
    {x₁ y₁ z₁ x₂ y₂ z₂ d : ℝ}
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hz₁ : z₁ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hdx : |x₁ - x₂| ≤ d) (hdy : |y₁ - y₂| ≤ d) (hdz : |z₁ - z₂| ≤ d) :
    |x₁ * y₁ * z₁ - x₂ * y₂ * z₂| ≤ (3 / 4 : ℝ) * d := by
  have hd : 0 ≤ d := le_trans (abs_nonneg _) hdx
  have hdecomp : x₁ * y₁ * z₁ - x₂ * y₂ * z₂ =
      (x₁ - x₂) * (y₁ * z₁) + x₂ * (y₁ - y₂) * z₁ + (x₂ * y₂) * (z₁ - z₂) := by ring
  rw [hdecomp]
  have hyz₁ : |y₁ * z₁| ≤ 1 / 4 := by
    rw [abs_of_nonneg (mul_nonneg hy₁.1 hz₁.1)]
    have := mul_le_mul hy₁.2 hz₁.2 hz₁.1 (by norm_num)
    linarith
  have hxz : |x₂| * |z₁| ≤ 1 / 4 := by
    rw [abs_of_nonneg hx₂.1, abs_of_nonneg hz₁.1]
    have := mul_le_mul hx₂.2 hz₁.2 hz₁.1 (by norm_num)
    linarith
  have hxy₂ : |x₂ * y₂| ≤ 1 / 4 := by
    rw [abs_of_nonneg (mul_nonneg hx₂.1 hy₂.1)]
    have := mul_le_mul hx₂.2 hy₂.2 hy₂.1 (by norm_num)
    linarith
  have ht₁ : |(x₁ - x₂) * (y₁ * z₁)| ≤ d * (1 / 4) := by
    rw [abs_mul]
    exact mul_le_mul hdx hyz₁ (abs_nonneg _) hd
  have ht₂ : |x₂ * (y₁ - y₂) * z₁| ≤ d * (1 / 4) := by
    have heq : |x₂ * (y₁ - y₂) * z₁| = |y₁ - y₂| * (|x₂| * |z₁|) := by
      rw [abs_mul, abs_mul]; ring
    rw [heq]
    exact mul_le_mul hdy hxz (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hd
  have ht₃ : |(x₂ * y₂) * (z₁ - z₂)| ≤ d * (1 / 4) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hdz hxy₂ (abs_nonneg _) hd
  have htri₁ := abs_add_le
    ((x₁ - x₂) * (y₁ * z₁) + x₂ * (y₁ - y₂) * z₁) ((x₂ * y₂) * (z₁ - z₂))
  have htri₂ := abs_add_le ((x₁ - x₂) * (y₁ * z₁)) (x₂ * (y₁ - y₂) * z₁)
  linarith

/-- On the box `intervalArithHalfBox`, `intervalArithFixedMap` is Lipschitz with constant $1/5$
with respect to the supremum metric on `Fin 10 → ℝ`. -/
theorem lipschitzOnWith_intervalArithFixedMap_halfBox :
    LipschitzOnWith (1 / 5) intervalArithFixedMap intervalArithHalfBox := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
  have hK : (((1 / 5 : NNReal) : ℝ)) = 1 / 5 := by norm_num
  rw [hK]
  refine (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, intervalArithFixedMap_eq_formula, intervalArithFixedMap_eq_formula]
  have hsub :
      iaConst i + iaCoeff i * (u (iaIdx1 i) * u (iaIdx2 i) * u (iaIdx3 i)) -
        (iaConst i + iaCoeff i * (v (iaIdx1 i) * v (iaIdx2 i) * v (iaIdx3 i))) =
      iaCoeff i *
        (u (iaIdx1 i) * u (iaIdx2 i) * u (iaIdx3 i) -
          v (iaIdx1 i) * v (iaIdx2 i) * v (iaIdx3 i)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (iaCoeff_nonneg i)]
  have hcoord : ∀ j : Fin 10, |u j - v j| ≤ dist u v := by
    intro j
    rw [← Real.dist_eq]
    exact dist_le_pi_dist u v j
  have htri := trilinear_abs_sub_le_three_fourths
    (hu (iaIdx2 i)) (hu (iaIdx3 i))
    (hv (iaIdx1 i)) (hv (iaIdx2 i))
    (hcoord (iaIdx1 i)) (hcoord (iaIdx2 i)) (hcoord (iaIdx3 i))
  calc iaCoeff i * |u (iaIdx1 i) * u (iaIdx2 i) * u (iaIdx3 i) -
        v (iaIdx1 i) * v (iaIdx2 i) * v (iaIdx3 i)|
      ≤ iaCoeff i * ((3 / 4 : ℝ) * dist u v) :=
        mul_le_mul_of_nonneg_left htri (iaCoeff_nonneg i)
    _ = (iaCoeff i * (3 / 4 : ℝ)) * dist u v := by ring
    _ ≤ (1 / 5 : ℝ) * dist u v :=
        mul_le_mul_of_nonneg_right (iaCoeff_mul_three_fourths_le_fifth i) dist_nonneg

/-- The restriction of `intervalArithFixedMap` to `intervalArithHalfBox` is a Banach contraction
with contraction factor $1/5 < 1$. -/
theorem contractingWith_intervalArithFixedMap_halfBox :
    ContractingWith (1 / 5)
      (mapsTo_intervalArithFixedMap_halfBox.restrict
        intervalArithFixedMap intervalArithHalfBox intervalArithHalfBox) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  exact lipschitzOnWith_intervalArithFixedMap_halfBox.dist_le_mul u.1 u.2 v.1 v.2

/-- There exists a unique vector $x^* \in \mathbb{R}^{10}$ with coordinates in $[0, 1/2]$ solving
`intervalArithSys x* = 0`. -/
theorem exists_unique_intervalArithSys_in_halfBox :
    ∃! x : EuclideanSpace ℝ (Fin 10),
      (∀ i : Fin 10, x.ofLp i ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧ intervalArithSys x = 0 := by
  have hclosed : IsClosed intervalArithHalfBox := isClosed_intervalArithHalfBox
  have hcomp : CompleteSpace intervalArithHalfBox := IsClosed.completeSpace_coe (hs := hclosed)
  have hzero_mem : (0 : Fin 10 → ℝ) ∈ intervalArithHalfBox := fun _ => ⟨le_rfl, by norm_num⟩
  have hne : Nonempty intervalArithHalfBox := ⟨⟨0, hzero_mem⟩⟩
  let g := mapsTo_intervalArithFixedMap_halfBox.restrict
    intervalArithFixedMap intervalArithHalfBox intervalArithHalfBox
  have hcontr : ContractingWith (1 / 5) g := contractingWith_intervalArithFixedMap_halfBox
  let vStar : intervalArithHalfBox := ContractingWith.fixedPoint g hcontr
  have hvFix : Function.IsFixedPt g vStar := hcontr.fixedPoint_isFixedPt
  have hvVal : intervalArithFixedMap vStar.1 = vStar.1 := congrArg Subtype.val hvFix
  refine ⟨WithLp.toLp 2 vStar.1, ⟨vStar.2, ?_⟩, ?_⟩
  · rw [intervalArithSys_eq_zero_iff]
    exact hvVal
  · rintro y ⟨hyMem, hyZero⟩
    rw [intervalArithSys_eq_zero_iff] at hyZero
    have hyFix : Function.IsFixedPt g ⟨y.ofLp, hyMem⟩ := Subtype.ext hyZero
    have hEqSub : (⟨y.ofLp, hyMem⟩ : intervalArithHalfBox) = vStar :=
      hcontr.fixedPoint_unique hyFix
    ext i
    exact congrFun (congrArg Subtype.val hEqSub) i

/-- Every solution of `intervalArithSys x = 0` inside $[0, 1/2]^{10}$ lies strictly inside the open
box $(0, 1/2)^{10}$. -/
theorem intervalArithSys_sol_mem_Ioo_of_mem_halfBox
    {x : EuclideanSpace ℝ (Fin 10)}
    (hxBox : ∀ i : Fin 10, x.ofLp i ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hxSol : intervalArithSys x = 0) (i : Fin 10) :
    x.ofLp i ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rw [intervalArithSys_eq_zero_iff] at hxSol
  rw [← hxSol]
  exact intervalArithFixedMap_mem_Ioo_of_mem_halfBox hxBox i

/-- There exists a solution $x^*$ of `intervalArithSys x* = 0` inside the benchmark search domain
`intervalArithDomain` ($[-30, 30]^{10}$), with every coordinate strictly in $(0, 1/2)$. -/
theorem exists_intervalArithSys_in_domain :
    ∃ x : EuclideanSpace ℝ (Fin 10),
      x ∈ intervalArithDomain ∧
      (∀ i : Fin 10, x.ofLp i ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
      intervalArithSys x = 0 := by
  obtain ⟨x, ⟨hxBox, hxSol⟩, _⟩ := exists_unique_intervalArithSys_in_halfBox
  have hxIoo : ∀ i : Fin 10, x.ofLp i ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    intervalArithSys_sol_mem_Ioo_of_mem_halfBox hxBox hxSol
  refine ⟨x, fun i => ?_, hxIoo, hxSol⟩
  have hi := hxIoo i
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-! ### 2. Ten-Dimensional Combustion Chemistry Equilibrium System -/

/-- The ten-dimensional sparse polynomial system modeling hydrocarbon combustion chemistry at
$3000\,^\circ\mathrm{C}$ on `EuclideanSpace ℝ (Fin 10)`, written in 0-indexed coordinates
`0, ..., 9` corresponding to $(x_1, \dots, x_{10})$. -/
noncomputable def combustionSys
    (x : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 10) :=
  WithLp.toLp 2 ![
    x.ofLp 1 + 2 * x.ofLp 5 + x.ofLp 8 + 2 * x.ofLp 9 - 1e-5,
    x.ofLp 2 + x.ofLp 7 - 3e-5,
    x.ofLp 0 + x.ofLp 2 + 2 * x.ofLp 4 + 2 * x.ofLp 7 + x.ofLp 8 + x.ofLp 9 - 5e-5,
    x.ofLp 3 + 2 * x.ofLp 6 - 1e-5,
    0.5140437e-7 * x.ofLp 4 - (x.ofLp 0) ^ 2,
    0.1006932e-6 * x.ofLp 5 - 2 * (x.ofLp 1) ^ 2,
    0.7816278e-15 * x.ofLp 6 - (x.ofLp 3) ^ 2,
    0.1496236e-6 * x.ofLp 7 - x.ofLp 0 * x.ofLp 2,
    0.6194411e-7 * x.ofLp 8 - x.ofLp 0 * x.ofLp 1,
    0.2089296e-14 * x.ofLp 9 - x.ofLp 0 * (x.ofLp 1) ^ 2
  ]

/-- Explicit unfolding of `combustionSys`. -/
theorem combustionSys_def (x : EuclideanSpace ℝ (Fin 10)) :
    combustionSys x = WithLp.toLp 2 ![
      x.ofLp 1 + 2 * x.ofLp 5 + x.ofLp 8 + 2 * x.ofLp 9 - 1e-5,
      x.ofLp 2 + x.ofLp 7 - 3e-5,
      x.ofLp 0 + x.ofLp 2 + 2 * x.ofLp 4 + 2 * x.ofLp 7 + x.ofLp 8 + x.ofLp 9 - 5e-5,
      x.ofLp 3 + 2 * x.ofLp 6 - 1e-5,
      0.5140437e-7 * x.ofLp 4 - (x.ofLp 0) ^ 2,
      0.1006932e-6 * x.ofLp 5 - 2 * (x.ofLp 1) ^ 2,
      0.7816278e-15 * x.ofLp 6 - (x.ofLp 3) ^ 2,
      0.1496236e-6 * x.ofLp 7 - x.ofLp 0 * x.ofLp 2,
      0.6194411e-7 * x.ofLp 8 - x.ofLp 0 * x.ofLp 1,
      0.2089296e-14 * x.ofLp 9 - x.ofLp 0 * (x.ofLp 1) ^ 2
    ] := by rfl

/-- Smoothness ($C^\infty$) of the ten-equation combustion system `combustionSys`. -/
theorem contDiff_combustionSys : ContDiff ℝ ⊤ combustionSys := by
  rw [contDiff_euclidean]
  have hproj : ∀ j : Fin 10, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) => x.ofLp j) :=
    fun j => ((PiLp.proj (p := 2) (β := fun _ : Fin 10 => ℝ) j :
      EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)).contDiff
  intro i
  fin_cases i
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) =>
      x.ofLp 1 + 2 * x.ofLp 5 + x.ofLp 8 + 2 * x.ofLp 9 - 1e-5)
    exact ((((hproj 1).add (contDiff_const.mul (hproj 5))).add (hproj 8)).add
      (contDiff_const.mul (hproj 9))).sub contDiff_const
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) => x.ofLp 2 + x.ofLp 7 - 3e-5)
    exact ((hproj 2).add (hproj 7)).sub contDiff_const
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) =>
      x.ofLp 0 + x.ofLp 2 + 2 * x.ofLp 4 + 2 * x.ofLp 7 + x.ofLp 8 + x.ofLp 9 - 5e-5)
    exact ((((((hproj 0).add (hproj 2)).add (contDiff_const.mul (hproj 4))).add
      (contDiff_const.mul (hproj 7))).add (hproj 8)).add (hproj 9)).sub contDiff_const
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) => x.ofLp 3 + 2 * x.ofLp 6 - 1e-5)
    exact ((hproj 3).add (contDiff_const.mul (hproj 6))).sub contDiff_const
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) =>
      0.5140437e-7 * x.ofLp 4 - (x.ofLp 0) ^ 2)
    exact (contDiff_const.mul (hproj 4)).sub ((hproj 0).pow 2)
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) =>
      0.1006932e-6 * x.ofLp 5 - 2 * (x.ofLp 1) ^ 2)
    exact (contDiff_const.mul (hproj 5)).sub (contDiff_const.mul ((hproj 1).pow 2))
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) =>
      0.7816278e-15 * x.ofLp 6 - (x.ofLp 3) ^ 2)
    exact (contDiff_const.mul (hproj 6)).sub ((hproj 3).pow 2)
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) =>
      0.1496236e-6 * x.ofLp 7 - x.ofLp 0 * x.ofLp 2)
    exact (contDiff_const.mul (hproj 7)).sub ((hproj 0).mul (hproj 2))
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) =>
      0.6194411e-7 * x.ofLp 8 - x.ofLp 0 * x.ofLp 1)
    exact (contDiff_const.mul (hproj 8)).sub ((hproj 0).mul (hproj 1))
  · change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) =>
      0.2089296e-14 * x.ofLp 9 - x.ofLp 0 * (x.ofLp 1) ^ 2)
    exact (contDiff_const.mul (hproj 9)).sub ((hproj 0).mul ((hproj 1).pow 2))

/-- Coordinate scaling transformation $x = 10^{-5} z$ on `EuclideanSpace ℝ (Fin 10)` used for
rescaling the combustion equilibrium variables to unit order of magnitude. -/
noncomputable def combustionScale
    (z : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 10) :=
  (1e-5 : ℝ) • z

/-- Explicit unfolding of `combustionScale`. -/
theorem combustionScale_def (z : EuclideanSpace ℝ (Fin 10)) :
    combustionScale z = (1e-5 : ℝ) • z := by rfl

/-- Coordinatewise evaluation of `combustionScale`. -/
@[simp, grind =]
theorem combustionScale_apply (z : EuclideanSpace ℝ (Fin 10)) (i : Fin 10) :
    (combustionScale z).ofLp i = (1e-5 : ℝ) * z.ofLp i := by rfl

/-- Inverse coordinate rescaling $z = 10^5 x$ on `EuclideanSpace ℝ (Fin 10)`. -/
noncomputable def combustionUnscale
    (x : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 10) :=
  (1e5 : ℝ) • x

/-- Explicit unfolding of `combustionUnscale`. -/
theorem combustionUnscale_def (x : EuclideanSpace ℝ (Fin 10)) :
    combustionUnscale x = (1e5 : ℝ) • x := by rfl

/-- Coordinatewise evaluation of `combustionUnscale`. -/
@[simp, grind =]
theorem combustionUnscale_apply (x : EuclideanSpace ℝ (Fin 10)) (i : Fin 10) :
    (combustionUnscale x).ofLp i = (1e5 : ℝ) * x.ofLp i := by rfl

/-- `combustionUnscale` is a left inverse to `combustionScale`. -/
@[simp, grind =]
theorem combustionUnscale_scale (z : EuclideanSpace ℝ (Fin 10)) :
    combustionUnscale (combustionScale z) = z := by
  rw [combustionUnscale_def, combustionScale_def, smul_smul]
  norm_num

/-- `combustionScale` is a right inverse to `combustionUnscale`. -/
@[simp, grind =]
theorem combustionScale_unscale (x : EuclideanSpace ℝ (Fin 10)) :
    combustionScale (combustionUnscale x) = x := by
  rw [combustionScale_def, combustionUnscale_def, smul_smul]
  norm_num

/-- The scaling map $z \mapsto 10^{-5} z$ is a bijection on `EuclideanSpace ℝ (Fin 10)`. -/
theorem combustionScale_bijective : Function.Bijective combustionScale :=
  Function.bijective_iff_has_inverse.2
    ⟨combustionUnscale, combustionUnscale_scale, combustionScale_unscale⟩

/-- Rescaled combustion residual map $z \mapsto F(10^{-5} z)$ on `EuclideanSpace ℝ (Fin 10)`. -/
noncomputable def combustionScaledSys
    (z : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 10) :=
  combustionSys (combustionScale z)

/-- Explicit unfolding of `combustionScaledSys`. -/
theorem combustionScaledSys_def (z : EuclideanSpace ℝ (Fin 10)) :
    combustionScaledSys z = combustionSys (combustionScale z) := by rfl

/-- A rescaled vector `z` solves `combustionScaledSys z = 0` if and only if `combustionScale z`
solves `combustionSys (combustionScale z) = 0`. -/
@[simp, grind =]
theorem combustionScaledSys_eq_zero_iff (z : EuclideanSpace ℝ (Fin 10)) :
    combustionScaledSys z = 0 ↔ combustionSys (combustionScale z) = 0 := by rfl

/-- Strict coordinatewise positivity is preserved and reflected by `combustionScale`. -/
@[grind =]
theorem combustionScale_pos_iff (z : EuclideanSpace ℝ (Fin 10)) (i : Fin 10) :
    0 < (combustionScale z).ofLp i ↔ 0 < z.ofLp i := by
  rw [combustionScale_apply]
  exact mul_pos_iff_of_pos_left (by norm_num)

/-- Exact bijection between solutions of `combustionSys` and solutions of `combustionScaledSys`:
a vector `x` solves `combustionSys x = 0` if and only if `combustionUnscale x` solves
`combustionScaledSys (combustionUnscale x) = 0`. -/
theorem combustionSys_eq_zero_iff_unscale (x : EuclideanSpace ℝ (Fin 10)) :
    combustionSys x = 0 ↔ combustionScaledSys (combustionUnscale x) = 0 := by
  rw [combustionScaledSys_def, combustionScale_unscale]

/-! #### Positive physical equilibrium via decoupled quadratic reduction and IVT -/

private noncomputable def quadPosRoot (a b c : ℝ) : ℝ :=
  (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)

private theorem quadPosRoot_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < quadPosRoot a b c := by
  unfold quadPosRoot
  have hlt : b ^ 2 < b ^ 2 + 4 * a * c := by
    have : 0 < 4 * a * c := by positivity
    linarith
  have hsqrt : b < Real.sqrt (b ^ 2 + 4 * a * c) := by
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ < Real.sqrt (b ^ 2 + 4 * a * c) := Real.sqrt_lt_sqrt (sq_nonneg b) hlt
  exact div_pos (by linarith) (by positivity)

private theorem quadPosRoot_eq_zero {a c : ℝ} (b : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    a * (quadPosRoot a b c) ^ 2 + b * quadPosRoot a b c - c = 0 := by
  unfold quadPosRoot
  set s := Real.sqrt (b ^ 2 + 4 * a * c)
  have hs : s ^ 2 = b ^ 2 + 4 * a * c := Real.sq_sqrt (by positivity)
  have ha2 : (2 * a : ℝ) ≠ 0 := by positivity
  field_simp [ha2]
  linear_combination hs

private def combK5 : ℝ := 0.5140437e-7
private def combK6 : ℝ := 0.1006932e-6
private def combK7 : ℝ := 0.7816278e-15
private def combK8 : ℝ := 0.1496236e-6
private def combK9 : ℝ := 0.6194411e-7
private def combK10 : ℝ := 0.2089296e-14

private theorem combK_pos :
    0 < combK5 ∧ 0 < combK6 ∧ 0 < combK7 ∧ 0 < combK8 ∧ 0 < combK9 ∧ 0 < combK10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [combK5, combK6, combK7, combK8, combK9, combK10]

private noncomputable def combX3Val : ℝ :=
  quadPosRoot (2 / combK7) 1 1e-5

private noncomputable def combX6Val : ℝ :=
  combX3Val ^ 2 / combK7

private noncomputable def combQuadA (u : ℝ) : ℝ :=
  4 / combK6 + 2 * u / combK10

private noncomputable def combQuadB (u : ℝ) : ℝ :=
  1 + u / combK9

private noncomputable def combX1OfU (u : ℝ) : ℝ :=
  quadPosRoot (combQuadA u) (combQuadB u) 1e-5

private noncomputable def combX2OfU (u : ℝ) : ℝ :=
  3e-5 / (1 + u / combK8)

private noncomputable def combX4OfU (u : ℝ) : ℝ :=
  u ^ 2 / combK5

private noncomputable def combX5OfU (u : ℝ) : ℝ :=
  2 * (combX1OfU u) ^ 2 / combK6

private noncomputable def combX7OfU (u : ℝ) : ℝ :=
  u * combX2OfU u / combK8

private noncomputable def combX8OfU (u : ℝ) : ℝ :=
  u * combX1OfU u / combK9

private noncomputable def combX9OfU (u : ℝ) : ℝ :=
  u * (combX1OfU u) ^ 2 / combK10

private noncomputable def combScalarResidual (u : ℝ) : ℝ :=
  u + combX2OfU u + 2 * combX4OfU u + 2 * combX7OfU u + combX8OfU u + combX9OfU u - 5e-5

private theorem combQuadA_pos {u : ℝ} (hu : 0 ≤ u) : 0 < combQuadA u := by
  rcases combK_pos with ⟨_, hk6, _, _, _, hk10⟩
  unfold combQuadA
  have h1 : 0 < 4 / combK6 := div_pos (by norm_num) hk6
  have h2 : 0 ≤ 2 * u / combK10 := div_nonneg (by positivity) hk10.le
  linarith

private theorem combQuadB_pos {u : ℝ} (hu : 0 ≤ u) : 0 < combQuadB u := by
  rcases combK_pos with ⟨_, _, _, _, hk9, _⟩
  unfold combQuadB
  have h1 : 0 ≤ u / combK9 := div_nonneg hu hk9.le
  linarith

private theorem combX1OfU_pos {u : ℝ} (hu : 0 ≤ u) : 0 < combX1OfU u :=
  quadPosRoot_pos (combQuadA_pos hu) (combQuadB_pos hu) (by norm_num)

private theorem combX2_add_X7_eq {u : ℝ} (hu : 0 ≤ u) :
    combX2OfU u + combX7OfU u = 3e-5 := by
  rcases combK_pos with ⟨_, _, _, hk8, _, _⟩
  unfold combX7OfU combX2OfU
  have hden : 1 + u / combK8 ≠ 0 := by
    have : 0 ≤ u / combK8 := div_nonneg hu hk8.le
    linarith
  have hk8ne : combK8 ≠ 0 := ne_of_gt hk8
  field_simp [hden, hk8ne]

private theorem continuousOn_combScalarResidual :
    ContinuousOn combScalarResidual (Set.Icc (0 : ℝ) 1e-5) := by
  rcases combK_pos with ⟨_, _, _, hk8, _, _⟩
  have hA : ContinuousOn combQuadA (Set.Icc (0 : ℝ) 1e-5) := by
    unfold combQuadA
    exact continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const _)
  have hB : ContinuousOn combQuadB (Set.Icc (0 : ℝ) 1e-5) := by
    unfold combQuadB
    exact continuousOn_const.add (continuousOn_id.div_const _)
  have hX1 : ContinuousOn combX1OfU (Set.Icc (0 : ℝ) 1e-5) := by
    unfold combX1OfU quadPosRoot
    have hrad : ContinuousOn
        (fun u => (combQuadB u) ^ 2 + 4 * combQuadA u * 1e-5) (Set.Icc (0 : ℝ) 1e-5) :=
      (hB.pow 2).add ((continuousOn_const.mul hA).mul continuousOn_const)
    have hnum : ContinuousOn
        (fun u => -combQuadB u + Real.sqrt ((combQuadB u) ^ 2 + 4 * combQuadA u * 1e-5))
        (Set.Icc (0 : ℝ) 1e-5) :=
      hB.neg.add hrad.sqrt
    have hden : ContinuousOn (fun u => 2 * combQuadA u) (Set.Icc (0 : ℝ) 1e-5) :=
      continuousOn_const.mul hA
    exact hnum.div hden fun u hu => mul_ne_zero two_ne_zero (ne_of_gt (combQuadA_pos hu.1))
  have hX2 : ContinuousOn combX2OfU (Set.Icc (0 : ℝ) 1e-5) := by
    unfold combX2OfU
    refine continuousOn_const.div (continuousOn_const.add (continuousOn_id.div_const _)) ?_
    intro u hu
    have : 0 ≤ u / combK8 := div_nonneg hu.1 hk8.le
    linarith
  have hX4 : ContinuousOn combX4OfU (Set.Icc (0 : ℝ) 1e-5) :=
    (continuousOn_id.pow 2).div_const _
  have hX7 : ContinuousOn combX7OfU (Set.Icc (0 : ℝ) 1e-5) :=
    (continuousOn_id.mul hX2).div_const _
  have hX8 : ContinuousOn combX8OfU (Set.Icc (0 : ℝ) 1e-5) :=
    (continuousOn_id.mul hX1).div_const _
  have hX9 : ContinuousOn combX9OfU (Set.Icc (0 : ℝ) 1e-5) :=
    (continuousOn_id.mul (hX1.pow 2)).div_const _
  unfold combScalarResidual
  exact ((((((continuousOn_id.add hX2).add (continuousOn_const.mul hX4)).add
    (continuousOn_const.mul hX7)).add hX8).add hX9)).sub continuousOn_const

private theorem combScalarResidual_zero_lt : combScalarResidual 0 < 0 := by
  unfold combScalarResidual combX2OfU combX4OfU combX7OfU combX8OfU combX9OfU
  norm_num

private theorem combScalarResidual_end_gt : 0 < combScalarResidual 1e-5 := by
  rcases combK_pos with ⟨_, _, _, hk8, hk9, hk10⟩
  have hu : (0 : ℝ) ≤ 1e-5 := by norm_num
  have hx1 : 0 < combX1OfU 1e-5 := combX1OfU_pos hu
  have hx2 : 0 < combX2OfU 1e-5 := by
    unfold combX2OfU
    have : 0 ≤ (1e-5 : ℝ) / combK8 := div_nonneg hu hk8.le
    exact div_pos (by norm_num) (by linarith)
  have hx7 : 0 ≤ combX7OfU 1e-5 := by
    unfold combX7OfU
    exact div_nonneg (mul_nonneg hu hx2.le) hk8.le
  have hx8 : 0 ≤ combX8OfU 1e-5 := by
    unfold combX8OfU
    exact div_nonneg (mul_nonneg hu hx1.le) hk9.le
  have hx9 : 0 ≤ combX9OfU 1e-5 := by
    unfold combX9OfU
    exact div_nonneg (mul_nonneg hu (sq_nonneg _)) hk10.le
  have hsum27 : combX2OfU 1e-5 + combX7OfU 1e-5 = 3e-5 := combX2_add_X7_eq hu
  have hx4 : 2 * combX4OfU 1e-5 > 2e-5 := by
    unfold combX4OfU combK5
    norm_num
  unfold combScalarResidual
  linarith

/-- Existence of a strictly positive physical chemical equilibrium: there exists a vector
$x^* \in \mathbb{R}^{10}$ with $x^*_i > 0$ for every $i \in \{0, \dots, 9\}$ such that
`combustionSys x* = 0`. -/
theorem exists_pos_combustionSys_solution :
    ∃ x : EuclideanSpace ℝ (Fin 10),
      (∀ i : Fin 10, 0 < x.ofLp i) ∧ combustionSys x = 0 := by
  rcases combK_pos with ⟨hk5, hk6, hk7, hk8, hk9, hk10⟩
  have hab : (0 : ℝ) ≤ 1e-5 := by norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (combScalarResidual 0) (combScalarResidual 1e-5) :=
    ⟨combScalarResidual_zero_lt.le, combScalarResidual_end_gt.le⟩
  obtain ⟨u, huIcc, huZero⟩ :=
    intermediate_value_Icc hab continuousOn_combScalarResidual h0_mem
  have huPos : 0 < u := by
    rcases eq_or_lt_of_le huIcc.1 with rfl | hpos
    · exfalso
      linarith [combScalarResidual_zero_lt]
    · exact hpos
  let xVec : Fin 10 → ℝ :=
    ![u, combX1OfU u, combX2OfU u, combX3Val, combX4OfU u,
      combX5OfU u, combX6Val, combX7OfU u, combX8OfU u, combX9OfU u]
  refine ⟨WithLp.toLp 2 xVec, ?_, ?_⟩
  · have hx1 : 0 < combX1OfU u := combX1OfU_pos huPos.le
    have hx2 : 0 < combX2OfU u := by
      unfold combX2OfU
      have : 0 ≤ u / combK8 := div_nonneg huPos.le hk8.le
      exact div_pos (by norm_num) (by linarith)
    have hx3 : 0 < combX3Val :=
      quadPosRoot_pos (div_pos (by norm_num : (0 : ℝ) < 2) hk7) (by norm_num) (by norm_num)
    have hx4 : 0 < combX4OfU u := div_pos (sq_pos_of_pos huPos) hk5
    have hx5 : 0 < combX5OfU u := div_pos (by positivity) hk6
    have hx6 : 0 < combX6Val := div_pos (sq_pos_of_pos hx3) hk7
    have hx7 : 0 < combX7OfU u := div_pos (mul_pos huPos hx2) hk8
    have hx8 : 0 < combX8OfU u := div_pos (mul_pos huPos hx1) hk9
    have hx9 : 0 < combX9OfU u := div_pos (mul_pos huPos (sq_pos_of_pos hx1)) hk10
    intro i
    fin_cases i
    · exact huPos
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
    · exact hx6
    · exact hx7
    · exact hx8
    · exact hx9
  · ext i
    change (combustionSys (WithLp.toLp 2 xVec)).ofLp i = 0
    fin_cases i
    · change combX1OfU u + 2 * combX5OfU u + combX8OfU u + 2 * combX9OfU u - 1e-5 = 0
      have hquad := quadPosRoot_eq_zero (combQuadB u)
        (combQuadA_pos huPos.le) (by norm_num : (0 : ℝ) ≤ 1e-5)
      change combQuadA u * (combX1OfU u) ^ 2 + combQuadB u * combX1OfU u - 1e-5 = 0 at hquad
      unfold combQuadA combQuadB at hquad
      unfold combX5OfU combX8OfU combX9OfU
      linear_combination hquad
    · change combX2OfU u + combX7OfU u - 3e-5 = 0
      linarith [combX2_add_X7_eq huPos.le]
    · change u + combX2OfU u + 2 * combX4OfU u + 2 * combX7OfU u +
          combX8OfU u + combX9OfU u - 5e-5 = 0
      exact huZero
    · change combX3Val + 2 * combX6Val - 1e-5 = 0
      have hquad := quadPosRoot_eq_zero 1
        (div_pos (by norm_num : (0 : ℝ) < 2) hk7) (by norm_num : (0 : ℝ) ≤ 1e-5)
      change (2 / combK7) * combX3Val ^ 2 + 1 * combX3Val - 1e-5 = 0 at hquad
      unfold combX6Val
      linear_combination hquad
    · change combK5 * combX4OfU u - u ^ 2 = 0
      unfold combX4OfU
      have hk5ne : combK5 ≠ 0 := ne_of_gt hk5
      field_simp [hk5ne]
      ring
    · change combK6 * combX5OfU u - 2 * (combX1OfU u) ^ 2 = 0
      unfold combX5OfU
      have hk6ne : combK6 ≠ 0 := ne_of_gt hk6
      field_simp [hk6ne]
      ring
    · change combK7 * combX6Val - combX3Val ^ 2 = 0
      unfold combX6Val
      have hk7ne : combK7 ≠ 0 := ne_of_gt hk7
      field_simp [hk7ne]
      ring
    · change combK8 * combX7OfU u - u * combX2OfU u = 0
      unfold combX7OfU
      have hk8ne : combK8 ≠ 0 := ne_of_gt hk8
      field_simp [hk8ne]
      ring
    · change combK9 * combX8OfU u - u * combX1OfU u = 0
      unfold combX8OfU
      have hk9ne : combK9 ≠ 0 := ne_of_gt hk9
      field_simp [hk9ne]
      ring
    · change combK10 * combX9OfU u - u * (combX1OfU u) ^ 2 = 0
      unfold combX9OfU
      have hk10ne : combK10 ≠ 0 := ne_of_gt hk10
      field_simp [hk10ne]
      ring

/-- Rescaled positive equilibrium corollary: there exists a strictly positive vector
$z^* \in (0, \infty)^{10}$ solving `combustionScaledSys z* = 0`. -/
theorem exists_pos_combustionScaledSys_solution :
    ∃ z : EuclideanSpace ℝ (Fin 10),
      (∀ i : Fin 10, 0 < z.ofLp i) ∧ combustionScaledSys z = 0 := by
  obtain ⟨x, hxPos, hxZero⟩ := exists_pos_combustionSys_solution
  refine ⟨combustionUnscale x, fun i => ?_, ?_⟩
  · rw [← combustionScale_pos_iff, combustionScale_unscale]
    exact hxPos i
  · exact (combustionSys_eq_zero_iff_unscale x).1 hxZero

/-! ### 3. Multivariate Time-Varying System, Discrepancy Analysis, Repairs, and Loss -/

/-- The verbatim four-component multivariate time-varying algebraic system on
`EuclideanSpace ℝ (Fin 4)` parameterized by time $t \in \mathbb{R}$, featuring $(x_4)^2 - t$ in
its fourth equation. -/
noncomputable def timeVaryingSysPaper
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    Real.log (x.ofLp 0) - 1 / (t + 1),
    x.ofLp 0 * x.ofLp 1 - Real.exp (1 / (t + 1)) * Real.sin t,
    (x.ofLp 0) ^ 2 - Real.sin t * x.ofLp 1 + x.ofLp 2 - 2,
    (x.ofLp 0) ^ 2 - (x.ofLp 1) ^ 2 + x.ofLp 2 + (x.ofLp 3) ^ 2 - t
  ]

/-- Explicit unfolding of `timeVaryingSysPaper`. -/
theorem timeVaryingSysPaper_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    timeVaryingSysPaper t x = WithLp.toLp 2 ![
      Real.log (x.ofLp 0) - 1 / (t + 1),
      x.ofLp 0 * x.ofLp 1 - Real.exp (1 / (t + 1)) * Real.sin t,
      (x.ofLp 0) ^ 2 - Real.sin t * x.ofLp 1 + x.ofLp 2 - 2,
      (x.ofLp 0) ^ 2 - (x.ofLp 1) ^ 2 + x.ofLp 2 + (x.ofLp 3) ^ 2 - t
    ] := by rfl

/-- First component of `timeVaryingSysPaper`. -/
@[simp, grind =]
theorem timeVaryingSysPaper_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (timeVaryingSysPaper t x).ofLp 0 = Real.log (x.ofLp 0) - 1 / (t + 1) := by rfl

/-- Second component of `timeVaryingSysPaper`. -/
@[simp, grind =]
theorem timeVaryingSysPaper_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (timeVaryingSysPaper t x).ofLp 1 =
      x.ofLp 0 * x.ofLp 1 - Real.exp (1 / (t + 1)) * Real.sin t := by rfl

/-- Third component of `timeVaryingSysPaper`. -/
@[simp, grind =]
theorem timeVaryingSysPaper_apply_two (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (timeVaryingSysPaper t x).ofLp 2 =
      (x.ofLp 0) ^ 2 - Real.sin t * x.ofLp 1 + x.ofLp 2 - 2 := by rfl

/-- Fourth component of `timeVaryingSysPaper`. -/
@[simp, grind =]
theorem timeVaryingSysPaper_apply_three (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (timeVaryingSysPaper t x).ofLp 3 =
      (x.ofLp 0) ^ 2 - (x.ofLp 1) ^ 2 + x.ofLp 2 + (x.ofLp 3) ^ 2 - t := by rfl

/-- The closed-form four-component reference trajectory
$x^*(t) = (\exp(1/(t+1)), \sin t, 2 - \exp(2/(t+1)) + \sin^2 t, t - 2)$. -/
noncomputable def timeVaryingClaimedSol (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    Real.exp (1 / (t + 1)),
    Real.sin t,
    2 - Real.exp (2 / (t + 1)) + (Real.sin t) ^ 2,
    t - 2
  ]

/-- Explicit unfolding of `timeVaryingClaimedSol`. -/
theorem timeVaryingClaimedSol_def (t : ℝ) :
    timeVaryingClaimedSol t = WithLp.toLp 2 ![
      Real.exp (1 / (t + 1)),
      Real.sin t,
      2 - Real.exp (2 / (t + 1)) + (Real.sin t) ^ 2,
      t - 2
    ] := by rfl

/-- First coordinate of `timeVaryingClaimedSol`. -/
@[simp, grind =]
theorem timeVaryingClaimedSol_apply_zero (t : ℝ) :
    (timeVaryingClaimedSol t).ofLp 0 = Real.exp (1 / (t + 1)) := by rfl

/-- Second coordinate of `timeVaryingClaimedSol`. -/
@[simp, grind =]
theorem timeVaryingClaimedSol_apply_one (t : ℝ) :
    (timeVaryingClaimedSol t).ofLp 1 = Real.sin t := by rfl

/-- Third coordinate of `timeVaryingClaimedSol`. -/
@[simp, grind =]
theorem timeVaryingClaimedSol_apply_two (t : ℝ) :
    (timeVaryingClaimedSol t).ofLp 2 = 2 - Real.exp (2 / (t + 1)) + (Real.sin t) ^ 2 := by rfl

/-- Fourth coordinate of `timeVaryingClaimedSol`. -/
@[simp, grind =]
theorem timeVaryingClaimedSol_apply_three (t : ℝ) :
    (timeVaryingClaimedSol t).ofLp 3 = t - 2 := by rfl

/-- The first coordinate of `timeVaryingClaimedSol t` is strictly positive for all
$t \in \mathbb{R}$, lying inside the positive domain of the real logarithm. -/
theorem timeVaryingClaimedSol_zero_pos (t : ℝ) : 0 < (timeVaryingClaimedSol t).ofLp 0 :=
  Real.exp_pos _

/-- The reference trajectory `timeVaryingClaimedSol` is smooth ($C^\infty$) on $[0, 10]$. -/
theorem contDiffOn_timeVaryingClaimedSol :
    ContDiffOn ℝ ⊤ timeVaryingClaimedSol (Set.Icc (0 : ℝ) 10) := by
  rw [contDiffOn_euclidean]
  have hden : ∀ t ∈ Set.Icc (0 : ℝ) 10, t + 1 ≠ 0 := fun t ht => by linarith [ht.1]
  have hdiv1 : ContDiffOn ℝ ⊤ (fun t : ℝ => 1 / (t + 1)) (Set.Icc (0 : ℝ) 10) :=
    contDiffOn_const.div (contDiffOn_id.add contDiffOn_const) hden
  have hdiv2 : ContDiffOn ℝ ⊤ (fun t : ℝ => 2 / (t + 1)) (Set.Icc (0 : ℝ) 10) :=
    contDiffOn_const.div (contDiffOn_id.add contDiffOn_const) hden
  intro i
  fin_cases i
  · change ContDiffOn ℝ ⊤ (fun t : ℝ => Real.exp (1 / (t + 1))) (Set.Icc (0 : ℝ) 10)
    exact Real.contDiff_exp.comp_contDiffOn hdiv1
  · change ContDiffOn ℝ ⊤ Real.sin (Set.Icc (0 : ℝ) 10)
    exact Real.contDiff_sin.contDiffOn
  · change ContDiffOn ℝ ⊤
      (fun t : ℝ => 2 - Real.exp (2 / (t + 1)) + (Real.sin t) ^ 2) (Set.Icc (0 : ℝ) 10)
    exact (contDiffOn_const.sub (Real.contDiff_exp.comp_contDiffOn hdiv2)).add
      (Real.contDiff_sin.contDiffOn.pow 2)
  · change ContDiffOn ℝ ⊤ (fun t : ℝ => t - 2) (Set.Icc (0 : ℝ) 10)
    exact contDiffOn_id.sub contDiffOn_const

private theorem exp_one_div_sq_eq (t : ℝ) :
    (Real.exp (1 / (t + 1))) ^ 2 = Real.exp (2 / (t + 1)) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- Evaluating `timeVaryingSysPaper t` along `timeVaryingClaimedSol t` annihilates the first three
components identically while leaving $(t - 2)(t - 3)$ in the fourth component. -/
theorem timeVaryingSysPaper_claimedSol_eq (t : ℝ) :
    (timeVaryingSysPaper t (timeVaryingClaimedSol t)).ofLp 0 = 0 ∧
    (timeVaryingSysPaper t (timeVaryingClaimedSol t)).ofLp 1 = 0 ∧
    (timeVaryingSysPaper t (timeVaryingClaimedSol t)).ofLp 2 = 0 ∧
    (timeVaryingSysPaper t (timeVaryingClaimedSol t)).ofLp 3 = (t - 2) * (t - 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Real.log_exp]
  · simp
  · simp only [timeVaryingSysPaper_apply_two, timeVaryingClaimedSol_apply_zero,
      timeVaryingClaimedSol_apply_one, timeVaryingClaimedSol_apply_two, exp_one_div_sq_eq]
    ring
  · simp only [timeVaryingSysPaper_apply_three, timeVaryingClaimedSol_apply_zero,
      timeVaryingClaimedSol_apply_one, timeVaryingClaimedSol_apply_two,
      timeVaryingClaimedSol_apply_three, exp_one_div_sq_eq]
    ring

/-- Vector form of the residual of `timeVaryingClaimedSol` in `timeVaryingSysPaper`. -/
theorem timeVaryingSysPaper_claimedSol_vec (t : ℝ) :
    timeVaryingSysPaper t (timeVaryingClaimedSol t) =
      WithLp.toLp 2 ![0, 0, 0, (t - 2) * (t - 3)] := by
  obtain ⟨h0, h1, h2, h3⟩ := timeVaryingSysPaper_claimedSol_eq t
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Source-discrepancy counterexample on $[0, 10]$: for every $t \in [0, 10]$ with $t \neq 2$ and
$t \neq 3$, `timeVaryingClaimedSol t` satisfies $t + 1 > 0$ and $x_1^*(t) > 0$ yet does not solve
`timeVaryingSysPaper t (timeVaryingClaimedSol t) = 0`. -/
theorem timeVaryingSysPaper_claimedSol_ne_zero
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 10) (ht2 : t ≠ 2) (ht3 : t ≠ 3) :
    timeVaryingSysPaper t (timeVaryingClaimedSol t) ≠ 0 := by
  intro hzero
  have h3 : (timeVaryingSysPaper t (timeVaryingClaimedSol t)).ofLp 3 = 0 := by
    rw [hzero]; rfl
  rw [(timeVaryingSysPaper_claimedSol_eq t).2.2.2] at h3
  have ht0 : 0 ≤ t := ht.1
  rcases lt_or_gt_of_ne ht2 with hlt2 | hgt2
  · nlinarith
  · rcases lt_or_gt_of_ne ht3 with hlt3 | hgt3
    · nlinarith
    · nlinarith [ht.2]

/-- Concrete discrepancy witness at $t = 0$: `timeVaryingClaimedSol 0` has strictly positive first
coordinate (`exp 1 > 0`) on $0 \in [0, 10]$, yet
`timeVaryingSysPaper 0 (timeVaryingClaimedSol 0) ≠ 0`. -/
theorem timeVaryingSysPaper_claimedSol_zero_ne_zero :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 10 ∧
    0 < (timeVaryingClaimedSol 0).ofLp 0 ∧
    timeVaryingSysPaper 0 (timeVaryingClaimedSol 0) ≠ 0 :=
  ⟨⟨le_rfl, by norm_num⟩, timeVaryingClaimedSol_zero_pos 0,
    timeVaryingSysPaper_claimedSol_ne_zero ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num)⟩

private theorem timeVarying_first_three_coords_of_zero
    {t : ℝ} (htne : t + 1 ≠ 0) {x : EuclideanSpace ℝ (Fin 4)} (hx0 : 0 < x.ofLp 0)
    (heq0 : Real.log (x.ofLp 0) - 1 / (t + 1) = 0)
    (heq1 : x.ofLp 0 * x.ofLp 1 - Real.exp (1 / (t + 1)) * Real.sin t = 0)
    (heq2 : (x.ofLp 0) ^ 2 - Real.sin t * x.ofLp 1 + x.ofLp 2 - 2 = 0) :
    x.ofLp 0 = Real.exp (1 / (t + 1)) ∧
    x.ofLp 1 = Real.sin t ∧
    x.ofLp 2 = 2 - Real.exp (2 / (t + 1)) + (Real.sin t) ^ 2 := by
  have hx0_eq : x.ofLp 0 = Real.exp (1 / (t + 1)) := by
    have hmul : (t + 1) * Real.log (x.ofLp 0) = 1 := by
      rw [sub_eq_zero.1 heq0]
      exact mul_one_div_cancel htne
    have hlog : Real.log (x.ofLp 0) = 1 / (t + 1) := by
      field_simp [htne]
      linarith
    rw [← hlog, Real.exp_log hx0]
  have hx1_eq : x.ofLp 1 = Real.sin t := by
    rw [hx0_eq, sub_eq_zero] at heq1
    exact mul_left_cancel₀ (Real.exp_ne_zero _) heq1
  have hx2_eq : x.ofLp 2 = 2 - Real.exp (2 / (t + 1)) + (Real.sin t) ^ 2 := by
    rw [hx0_eq, hx1_eq, exp_one_div_sq_eq] at heq2
    linarith
  exact ⟨hx0_eq, hx1_eq, hx2_eq⟩

/-- Nonexistence of positive-domain real solutions for $t < 2$: for every $t < 2$ with $t \neq -1$,
no vector $x \in \mathbb{R}^4$ with $x_1 > 0$ satisfies `timeVaryingSysPaper t x = 0`. -/
theorem not_exists_timeVaryingSysPaper_sol_of_lt_two
    {t : ℝ} (ht : t < 2) (ht1 : t ≠ -1) :
    ¬ ∃ x : EuclideanSpace ℝ (Fin 4), 0 < x.ofLp 0 ∧ timeVaryingSysPaper t x = 0 := by
  have htden : t + 1 ≠ 0 := fun h => ht1 (by linarith)
  rintro ⟨x, hx0, hxZero⟩
  have heq0 : (timeVaryingSysPaper t x).ofLp 0 = 0 := by rw [hxZero]; rfl
  have heq1 : (timeVaryingSysPaper t x).ofLp 1 = 0 := by rw [hxZero]; rfl
  have heq2 : (timeVaryingSysPaper t x).ofLp 2 = 0 := by rw [hxZero]; rfl
  have heq3 : (timeVaryingSysPaper t x).ofLp 3 = 0 := by rw [hxZero]; rfl
  obtain ⟨hx0_eq, hx1_eq, hx2_eq⟩ :=
    timeVarying_first_three_coords_of_zero htden hx0 heq0 heq1 heq2
  simp only [timeVaryingSysPaper_apply_three, hx0_eq, hx1_eq, hx2_eq, exp_one_div_sq_eq] at heq3
  have hsq : (x.ofLp 3) ^ 2 = t - 2 := by linarith
  have hnonneg : 0 ≤ (x.ofLp 3) ^ 2 := sq_nonneg _
  linarith

/-- In particular, at $t = 0$ (where $t + 1 = 1 > 0$), `timeVaryingSysPaper 0 x = 0` has no real
solution with $x_1 > 0$. -/
theorem not_exists_timeVaryingSysPaper_sol_at_zero :
    ¬ ∃ x : EuclideanSpace ℝ (Fin 4), 0 < x.ofLp 0 ∧ timeVaryingSysPaper 0 x = 0 :=
  not_exists_timeVaryingSysPaper_sol_of_lt_two (by norm_num) (by norm_num)

/-! #### Repaired time-varying formulations -/

/-- Repaired four-component time-varying system with linear fourth term $x_4(t) - t$ in place of
$x_4^2(t) - t$, matching the reference trajectory `timeVaryingClaimedSol`. -/
noncomputable def timeVaryingSysLinear
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    Real.log (x.ofLp 0) - 1 / (t + 1),
    x.ofLp 0 * x.ofLp 1 - Real.exp (1 / (t + 1)) * Real.sin t,
    (x.ofLp 0) ^ 2 - Real.sin t * x.ofLp 1 + x.ofLp 2 - 2,
    (x.ofLp 0) ^ 2 - (x.ofLp 1) ^ 2 + x.ofLp 2 + x.ofLp 3 - t
  ]

/-- Explicit unfolding of `timeVaryingSysLinear`. -/
theorem timeVaryingSysLinear_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    timeVaryingSysLinear t x = WithLp.toLp 2 ![
      Real.log (x.ofLp 0) - 1 / (t + 1),
      x.ofLp 0 * x.ofLp 1 - Real.exp (1 / (t + 1)) * Real.sin t,
      (x.ofLp 0) ^ 2 - Real.sin t * x.ofLp 1 + x.ofLp 2 - 2,
      (x.ofLp 0) ^ 2 - (x.ofLp 1) ^ 2 + x.ofLp 2 + x.ofLp 3 - t
    ] := by rfl

/-- First component of `timeVaryingSysLinear`. -/
@[simp, grind =]
theorem timeVaryingSysLinear_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (timeVaryingSysLinear t x).ofLp 0 = Real.log (x.ofLp 0) - 1 / (t + 1) := by rfl

/-- Second component of `timeVaryingSysLinear`. -/
@[simp, grind =]
theorem timeVaryingSysLinear_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (timeVaryingSysLinear t x).ofLp 1 =
      x.ofLp 0 * x.ofLp 1 - Real.exp (1 / (t + 1)) * Real.sin t := by rfl

/-- Third component of `timeVaryingSysLinear`. -/
@[simp, grind =]
theorem timeVaryingSysLinear_apply_two (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (timeVaryingSysLinear t x).ofLp 2 =
      (x.ofLp 0) ^ 2 - Real.sin t * x.ofLp 1 + x.ofLp 2 - 2 := by rfl

/-- Fourth component of `timeVaryingSysLinear`. -/
@[simp, grind =]
theorem timeVaryingSysLinear_apply_three (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (timeVaryingSysLinear t x).ofLp 3 =
      (x.ofLp 0) ^ 2 - (x.ofLp 1) ^ 2 + x.ofLp 2 + x.ofLp 3 - t := by rfl

/-- Exact solution characterization for the linear-$x_4$ repair: for every $t > -1$ (so $t + 1 > 0$)
and every $x \in \mathbb{R}^4$ with $x_1 > 0$, `timeVaryingSysLinear t x = 0` holds if and only if
`x = timeVaryingClaimedSol t`. -/
theorem timeVaryingSysLinear_eq_zero_iff
    {t : ℝ} (ht : -1 < t) {x : EuclideanSpace ℝ (Fin 4)} (hx0 : 0 < x.ofLp 0) :
    timeVaryingSysLinear t x = 0 ↔ x = timeVaryingClaimedSol t := by
  have htne : t + 1 ≠ 0 := by linarith
  constructor
  · intro hzero
    have heq0 : (timeVaryingSysLinear t x).ofLp 0 = 0 := by rw [hzero]; rfl
    have heq1 : (timeVaryingSysLinear t x).ofLp 1 = 0 := by rw [hzero]; rfl
    have heq2 : (timeVaryingSysLinear t x).ofLp 2 = 0 := by rw [hzero]; rfl
    have heq3 : (timeVaryingSysLinear t x).ofLp 3 = 0 := by rw [hzero]; rfl
    obtain ⟨hx0_eq, hx1_eq, hx2_eq⟩ :=
      timeVarying_first_three_coords_of_zero htne hx0 heq0 heq1 heq2
    simp only [timeVaryingSysLinear_apply_three, hx0_eq, hx1_eq, hx2_eq, exp_one_div_sq_eq] at heq3
    have hx3_eq : x.ofLp 3 = t - 2 := by linarith
    ext i
    fin_cases i
    · exact hx0_eq
    · exact hx1_eq
    · exact hx2_eq
    · exact hx3_eq
  · rintro rfl
    ext i
    fin_cases i
    · change (timeVaryingSysLinear t (timeVaryingClaimedSol t)).ofLp 0 = 0
      simp [Real.log_exp]
    · change (timeVaryingSysLinear t (timeVaryingClaimedSol t)).ofLp 1 = 0
      simp
    · change (timeVaryingSysLinear t (timeVaryingClaimedSol t)).ofLp 2 = 0
      simp only [timeVaryingSysLinear_apply_two, timeVaryingClaimedSol_apply_zero,
        timeVaryingClaimedSol_apply_one, timeVaryingClaimedSol_apply_two, exp_one_div_sq_eq]
      ring
    · change (timeVaryingSysLinear t (timeVaryingClaimedSol t)).ofLp 3 = 0
      simp only [timeVaryingSysLinear_apply_three, timeVaryingClaimedSol_apply_zero,
        timeVaryingClaimedSol_apply_one, timeVaryingClaimedSol_apply_two,
        timeVaryingClaimedSol_apply_three, exp_one_div_sq_eq]
      ring

/-- Exact two-branch real solution characterization for `timeVaryingSysPaper` on $t \in [2, 10]$:
for any $t \in [2, 10]$ and $x \in \mathbb{R}^4$ with $x_1 > 0$, `timeVaryingSysPaper t x = 0` holds
if and only if the first three coordinates agree with `timeVaryingClaimedSol t` and
$x_4 = \pm\sqrt{t - 2}$. -/
theorem timeVaryingSysPaper_eq_zero_iff_of_two_le
    {t : ℝ} (ht : t ∈ Set.Icc (2 : ℝ) 10)
    {x : EuclideanSpace ℝ (Fin 4)} (hx0 : 0 < x.ofLp 0) :
    timeVaryingSysPaper t x = 0 ↔
      x.ofLp 0 = Real.exp (1 / (t + 1)) ∧
      x.ofLp 1 = Real.sin t ∧
      x.ofLp 2 = 2 - Real.exp (2 / (t + 1)) + Real.sin t ^ 2 ∧
      (x.ofLp 3 = Real.sqrt (t - 2) ∨ x.ofLp 3 = -Real.sqrt (t - 2)) := by
  have ht2 : 0 ≤ t - 2 := sub_nonneg.2 ht.1
  have htne : t + 1 ≠ 0 := by linarith [ht.1]
  constructor
  · intro hzero
    have heq0 : (timeVaryingSysPaper t x).ofLp 0 = 0 := by rw [hzero]; rfl
    have heq1 : (timeVaryingSysPaper t x).ofLp 1 = 0 := by rw [hzero]; rfl
    have heq2 : (timeVaryingSysPaper t x).ofLp 2 = 0 := by rw [hzero]; rfl
    have heq3 : (timeVaryingSysPaper t x).ofLp 3 = 0 := by rw [hzero]; rfl
    obtain ⟨hx0_eq, hx1_eq, hx2_eq⟩ :=
      timeVarying_first_three_coords_of_zero htne hx0 heq0 heq1 heq2
    simp only [timeVaryingSysPaper_apply_three, hx0_eq, hx1_eq, hx2_eq, exp_one_div_sq_eq] at heq3
    have hsq : (x.ofLp 3) ^ 2 = (Real.sqrt (t - 2)) ^ 2 := by
      rw [Real.sq_sqrt ht2]
      linarith
    exact ⟨hx0_eq, hx1_eq, hx2_eq, sq_eq_sq_iff_eq_or_eq_neg.1 hsq⟩
  · rintro ⟨hx0_eq, hx1_eq, hx2_eq, hx3_or⟩
    have hsq : (x.ofLp 3) ^ 2 = t - 2 := by
      rcases hx3_or with hx3 | hx3 <;> rw [hx3]
      · exact Real.sq_sqrt ht2
      · rw [neg_sq, Real.sq_sqrt ht2]
    ext i
    fin_cases i
    · change (timeVaryingSysPaper t x).ofLp 0 = 0
      simp [hx0_eq, Real.log_exp]
    · change (timeVaryingSysPaper t x).ofLp 1 = 0
      simp [hx0_eq, hx1_eq]
    · change (timeVaryingSysPaper t x).ofLp 2 = 0
      simp only [timeVaryingSysPaper_apply_two, hx0_eq, hx1_eq, hx2_eq, exp_one_div_sq_eq]
      ring
    · change (timeVaryingSysPaper t x).ofLp 3 = 0
      simp only [timeVaryingSysPaper_apply_three, hx0_eq, hx1_eq, hx2_eq, hsq, exp_one_div_sq_eq]
      ring

/-! #### Time-varying initial-anchor and collocation mean-squared loss -/

/-- Initial-anchor squared error $\mathcal{L}_j = |\hat{x}_j(0) - x_j^*(0)|^2$ for component
$j \in \{0, 1, 2, 3\}$ of a predicted trajectory $\hat{x} : \mathbb{R} \to \mathbb{R}^4$. -/
def timeVaryingComponentInitLoss
    (xInit : EuclideanSpace ℝ (Fin 4))
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) (j : Fin 4) : ℝ :=
  |(xHat 0).ofLp j - xInit.ofLp j| ^ 2

/-- Explicit unfolding of `timeVaryingComponentInitLoss`. -/
@[simp, grind =]
theorem timeVaryingComponentInitLoss_def
    (xInit : EuclideanSpace ℝ (Fin 4))
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    timeVaryingComponentInitLoss xInit xHat j = |(xHat 0).ofLp j - xInit.ofLp j| ^ 2 := by rfl

/-- Collocation mean-squared equation residual
$\mathcal{L}_{f_j} = \frac{1}{N_f} \sum_{k=1}^{N_f} |f_j(\hat{x}(t_k), t_k)|^2$ for component $j$
over a collocation grid `pts : Fin N_f → ℝ`. -/
noncomputable def timeVaryingComponentCollocLoss {N_f : ℕ}
    (sys : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) (j : Fin 4) : ℝ :=
  (1 / (N_f : ℝ)) * ∑ k : Fin N_f, |(sys (pts k) (xHat (pts k))).ofLp j| ^ 2

/-- Explicit unfolding of `timeVaryingComponentCollocLoss`. -/
@[simp, grind =]
theorem timeVaryingComponentCollocLoss_def {N_f : ℕ}
    (sys : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    timeVaryingComponentCollocLoss sys pts xHat j =
      (1 / (N_f : ℝ)) * ∑ k : Fin N_f, |(sys (pts k) (xHat (pts k))).ofLp j| ^ 2 := by rfl

/-- Total four-component time-varying loss functional
$\mathcal{L} = \sum_{j=1}^4 (\mathcal{L}_j + \mathcal{L}_{f_j})$ combining initial-value anchoring
at $t = 0$ and mean-squared collocation residuals across `pts`. -/
noncomputable def timeVaryingTotalLoss {N_f : ℕ}
    (sys : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (xInit : EuclideanSpace ℝ (Fin 4))
    (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ j : Fin 4, (timeVaryingComponentInitLoss xInit xHat j +
    timeVaryingComponentCollocLoss sys pts xHat j)

/-- Explicit unfolding of `timeVaryingTotalLoss`. -/
theorem timeVaryingTotalLoss_def {N_f : ℕ}
    (sys : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (xInit : EuclideanSpace ℝ (Fin 4))
    (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) :
    timeVaryingTotalLoss sys xInit pts xHat =
      ∑ j : Fin 4, (timeVaryingComponentInitLoss xInit xHat j +
        timeVaryingComponentCollocLoss sys pts xHat j) := by rfl

/-- Each component initial-anchor loss is nonnegative. -/
theorem timeVaryingComponentInitLoss_nonneg
    (xInit : EuclideanSpace ℝ (Fin 4))
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    0 ≤ timeVaryingComponentInitLoss xInit xHat j :=
  sq_nonneg _

/-- Each component collocation residual loss is nonnegative. -/
theorem timeVaryingComponentCollocLoss_nonneg {N_f : ℕ}
    (sys : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    0 ≤ timeVaryingComponentCollocLoss sys pts xHat j :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The total time-varying loss functional `timeVaryingTotalLoss` is nonnegative. -/
theorem timeVaryingTotalLoss_nonneg {N_f : ℕ}
    (sys : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (xInit : EuclideanSpace ℝ (Fin 4))
    (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) :
    0 ≤ timeVaryingTotalLoss sys xInit pts xHat :=
  Finset.sum_nonneg fun j _ => add_nonneg
    (timeVaryingComponentInitLoss_nonneg xInit xHat j)
    (timeVaryingComponentCollocLoss_nonneg sys pts xHat j)

/-- Representation of `timeVaryingTotalLoss` via intrinsic squared Euclidean norms on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem timeVaryingTotalLoss_eq_norm_sq {N_f : ℕ}
    (sys : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (xInit : EuclideanSpace ℝ (Fin 4))
    (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) :
    timeVaryingTotalLoss sys xInit pts xHat =
      ‖xHat 0 - xInit‖ ^ 2 +
        (1 / (N_f : ℝ)) * ∑ k : Fin N_f, ‖sys (pts k) (xHat (pts k))‖ ^ 2 := by
  rw [timeVaryingTotalLoss_def, Finset.sum_add_distrib]
  congr 1
  · rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [timeVaryingComponentInitLoss_def, sq_abs]
    rfl
  · simp_rw [timeVaryingComponentCollocLoss_def, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact sq_abs _

/-- Exact zero-loss characterization on a nonempty collocation grid (`0 < N_f`):
`timeVaryingTotalLoss sys xInit pts xHat = 0` holds if and only if $\hat{x}(0) = x_{\mathrm{init}}$
and the system residual vanishes at every collocation point $t_k$. -/
@[simp, grind =]
theorem timeVaryingTotalLoss_eq_zero_iff {N_f : ℕ} (hN : 0 < N_f)
    (sys : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (xInit : EuclideanSpace ℝ (Fin 4))
    (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin 4)) :
    timeVaryingTotalLoss sys xInit pts xHat = 0 ↔
      xHat 0 = xInit ∧ ∀ k : Fin N_f, sys (pts k) (xHat (pts k)) = 0 := by
  rw [timeVaryingTotalLoss_eq_norm_sq]
  have hNpos : (0 : ℝ) < 1 / (N_f : ℝ) := by positivity
  have h1 : 0 ≤ ‖xHat 0 - xInit‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 / (N_f : ℝ)) * ∑ k : Fin N_f, ‖sys (pts k) (xHat (pts k))‖ ^ 2 :=
    mul_nonneg hNpos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · intro hzero
    have hinit_sq : ‖xHat 0 - xInit‖ ^ 2 = 0 := by linarith
    have hcolloc_mul : (1 / (N_f : ℝ)) * ∑ k : Fin N_f, ‖sys (pts k) (xHat (pts k))‖ ^ 2 = 0 := by
      linarith
    have hinit : xHat 0 = xInit := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hinit_sq))
    have hsum : (∑ k : Fin N_f, ‖sys (pts k) (xHat (pts k))‖ ^ 2) = 0 :=
      (mul_eq_zero.1 hcolloc_mul).resolve_left (ne_of_gt hNpos)
    have hall : ∀ k ∈ (Finset.univ : Finset (Fin N_f)), ‖sys (pts k) (xHat (pts k))‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum
    exact ⟨hinit, fun k => norm_eq_zero.1 (sq_eq_zero_iff.1 (hall k (Finset.mem_univ k)))⟩
  · rintro ⟨hinit, hall⟩
    simp [hinit, hall]

/-- On any nonempty collocation grid in $(-1, \infty)$ (in particular $[0, 10]$ with $N_f = 1000$),
`timeVaryingClaimedSol` achieves exact zero loss for `timeVaryingSysLinear` anchored at
`timeVaryingClaimedSol 0`. -/
theorem timeVaryingTotalLoss_linear_claimedSol_eq_zero {N_f : ℕ} (hN : 0 < N_f)
    (pts : Fin N_f → ℝ) (hpts : ∀ k : Fin N_f, -1 < pts k) :
    timeVaryingTotalLoss timeVaryingSysLinear (timeVaryingClaimedSol 0)
      pts timeVaryingClaimedSol = 0 := by
  rw [timeVaryingTotalLoss_eq_zero_iff hN]
  refine ⟨rfl, fun k => ?_⟩
  exact (timeVaryingSysLinear_eq_zero_iff (hpts k) (timeVaryingClaimedSol_zero_pos (pts k))).2 rfl

/-- Conversely, for the unedited system `timeVaryingSysPaper`, `timeVaryingClaimedSol` has strictly
positive collocation loss on any nonempty grid in $[0, 10]$ containing at least one sample point
$t_k \notin \{2, 3\}$. -/
theorem timeVaryingTotalLoss_paper_claimedSol_pos {N_f : ℕ} (hN : 0 < N_f)
    (pts : Fin N_f → ℝ)
    (hk : ∃ k : Fin N_f, pts k ∈ Set.Icc (0 : ℝ) 10 ∧ pts k ≠ 2 ∧ pts k ≠ 3) :
    0 < timeVaryingTotalLoss timeVaryingSysPaper (timeVaryingClaimedSol 0)
      pts timeVaryingClaimedSol := by
  refine lt_of_le_of_ne (timeVaryingTotalLoss_nonneg _ _ _ _) fun hzero => ?_
  obtain ⟨k, hkIcc, hk2, hk3⟩ := hk
  have hall := ((timeVaryingTotalLoss_eq_zero_iff hN _ _ _ _).1 hzero.symm).2
  exact timeVaryingSysPaper_claimedSol_ne_zero hkIcc hk2 hk3 (hall k)

end Papers.arxiv_2509_26358
