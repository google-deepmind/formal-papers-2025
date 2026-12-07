module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhang, Xiao Tao, Weizong Wang, Bijiao
   He, "Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in
   Particle-in-Cell Simulations", arXiv:2510.17580 (v2), https://arxiv.org/abs/2510.17580.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Embedded Finite-Difference Operators and PIC Right-Hand-Side Sampling Definitions

Core carriers, discretization stencils, ghost-node extrapolations, particle-in-cell (PIC)
cloud-in-cell right-hand-side (RHS) sampling operators, and error decompositions for
`arXiv:2510.17580v2` (*Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in
Particle-in-Cell Simulations*, Kai Zhang, Xiao Tao, Weizong Wang, and Bijiao He).

## Main declarations

- `Papers.arxiv_2510_17580.linearGhost` and `Papers.arxiv_2510_17580.quadraticGhost`:
  Collatz linear and Shortley–Weller quadratic ghost-node extrapolations across an irregular
  Dirichlet boundary at normalized distance `θ`.
- `Papers.arxiv_2510_17580.standardPoisson2D`, `Papers.arxiv_2510_17580.embeddedLaplacian1D`,
  and `Papers.arxiv_2510_17580.embeddedLaplacian2D`: standard five-point and embedded 1D/2D
  discrete Laplacian operators.
- `Papers.arxiv_2510_17580.picSampledRhs`, `Papers.arxiv_2510_17580.picUniformRatio`,
  `Papers.arxiv_2510_17580.rhsRatio1DIntegral`, `Papers.arxiv_2510_17580.uniformRhsRatio1D`,
  and `Papers.arxiv_2510_17580.planarLineRhsRatio2D`: discrete subcell-center PIC cloud-in-cell
  RHS sampling in arbitrary dimension `D`, 1D integral and closed-form uniform RHS ratios, and 2D
  straight-line interface level-set RHS ratio.
- `Papers.arxiv_2510_17580.calibratedRhs`: the `δ̄`-calibrated near-boundary RHS value
  `b̃ = b̄ / δ̄`.
- `Papers.arxiv_2510_17580.linearErrorGreen1D`, `Papers.arxiv_2510_17580.quadraticFluxRight1D`,
  `Papers.arxiv_2510_17580.quadraticErrorGreen1D`, and boundary/interior error components
  `linearBoundaryErrorLeft1D`, `linearBoundaryErrorRight1D`, `quadraticBoundaryErrorLeft1D`,
  `quadraticBoundaryErrorRight1D`, and `interiorErrorIntegral1D`.

## Source correspondence

- `KaiZhang_MainTEXT.tex`, Section 2.1: standard 2D five-point stencil and linear/quadratic
  ghost extrapolations.
- `KaiZhang_MainTEXT.tex`, Section 2.2: PIC subcell particle weighting and RHS ratios.
- `KaiZhang_MainTEXT.tex`, Section 3.1 (`\label{eqn:xiandtau}`, Eqs. (9)–(29)): 1D discrete
  flux, Green's-function solution
  formulas, and boundary/interior error decompositions.
- `KaiZhang_MainTEXT.tex`, Section 3.2 (`\label{eqn:tau_linear}`–`\label{eqn:tau_quad_RHS}`) and
  Section 4: 2D near-boundary
  truncation error expressions, analytical test functions, and RHS error compensation.
-/

public section

namespace Papers.arxiv_2510_17580

open MeasureTheory Set

/-! ### Boundary scheme tag and ghost-node extrapolations (Section 2.1) -/

/-- Choice of embedded Dirichlet boundary extrapolation scheme: Collatz linear extrapolation or
Shortley–Weller quadratic extrapolation. -/
inductive BoundaryScheme : Type
  /-- First-order ghost extrapolation, giving symmetric systems. -/
  | linear
  /-- Second-order ghost extrapolation, giving higher boundary accuracy. -/
  | quadratic
  deriving DecidableEq, Repr

/-- Standard two-dimensional five-point finite-difference Laplacian on a uniform/rectilinear
Cartesian mesh with spacings `Δx` and `Δy`. -/
noncomputable def standardPoisson2D (Δx Δy : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (φ (i - 1) j - 2 * φ i j + φ (i + 1) j) / Δx ^ 2 +
    (φ i (j - 1) - 2 * φ i j + φ i (j + 1)) / Δy ^ 2

theorem standardPoisson2D_def (Δx Δy : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) :
    standardPoisson2D Δx Δy φ i j =
      (φ (i - 1) j - 2 * φ i j + φ (i + 1) j) / Δx ^ 2 +
        (φ i (j - 1) - 2 * φ i j + φ i (j + 1)) / Δy ^ 2 := by
  rfl

@[simp]
theorem standardPoisson2D_apply (Δx Δy : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) :
    standardPoisson2D Δx Δy φ i j =
      (φ (i - 1) j - 2 * φ i j + φ (i + 1) j) / Δx ^ 2 +
        (φ i (j - 1) - 2 * φ i j + φ i (j + 1)) / Δy ^ 2 := by
  rfl

/-- Linear ghost-node value `φ^G = (φ_D + (θ - 1) φ_near) / θ` across a Dirichlet boundary at
normalized distance `θ` from the near-boundary node. -/
noncomputable def linearGhost (θ φD φNear : ℝ) : ℝ :=
  (φD + (θ - 1) * φNear) / θ

theorem linearGhost_def (θ φD φNear : ℝ) :
    linearGhost θ φD φNear = (φD + (θ - 1) * φNear) / θ := by
  rfl

@[simp]
theorem linearGhost_apply (θ φD φNear : ℝ) :
    linearGhost θ φD φNear = (φD + (θ - 1) * φNear) / θ := by
  rfl

/-- Quadratic ghost-node value
`φ^G = (2 / (θ² + θ)) φ_D + ((2θ - 2) / θ) φ_near + ((1 - θ) / (1 + θ)) φ_inner` across a
Dirichlet boundary at normalized distance `θ`. -/
noncomputable def quadraticGhost (θ φD φNear φInner : ℝ) : ℝ :=
  2 / (θ ^ 2 + θ) * φD + (2 * θ - 2) / θ * φNear + (1 - θ) / (1 + θ) * φInner

theorem quadraticGhost_def (θ φD φNear φInner : ℝ) :
    quadraticGhost θ φD φNear φInner =
      2 / (θ ^ 2 + θ) * φD + (2 * θ - 2) / θ * φNear + (1 - θ) / (1 + θ) * φInner := by
  rfl

@[simp]
theorem quadraticGhost_apply (θ φD φNear φInner : ℝ) :
    quadraticGhost θ φD φNear φInner =
      2 / (θ ^ 2 + θ) * φD + (2 * θ - 2) / θ * φNear + (1 - θ) / (1 + θ) * φInner := by
  rfl

/-- Ghost-node extrapolation dispatched by `BoundaryScheme`. -/
noncomputable def schemeGhost (s : BoundaryScheme) (θ φD φNear φInner : ℝ) : ℝ :=
  match s with
  | .linear => linearGhost θ φD φNear
  | .quadratic => quadraticGhost θ φD φNear φInner

theorem schemeGhost_def (s : BoundaryScheme) (θ φD φNear φInner : ℝ) :
    schemeGhost s θ φD φNear φInner =
      match s with
      | .linear => linearGhost θ φD φNear
      | .quadratic => quadraticGhost θ φD φNear φInner := by
  rfl

@[simp]
theorem schemeGhost_linear (θ φD φNear φInner : ℝ) :
    schemeGhost .linear θ φD φNear φInner = linearGhost θ φD φNear := by
  rfl

@[simp]
theorem schemeGhost_quadratic (θ φD φNear φInner : ℝ) :
    schemeGhost .quadratic θ φD φNear φInner = quadraticGhost θ φD φNear φInner := by
  rfl

/-! ### PIC cloud-in-cell RHS sampling and inaccuracy ratios (Section 2.2) -/

/-- One-dimensional cloud-in-cell tent weight `1 - |x - X| / Δ` for a particle at `x` depositing
charge to a grid node at `X` with spacing `Δ`. -/
noncomputable def tentWeight1D (Δ X x : ℝ) : ℝ :=
  1 - |x - X| / Δ

theorem tentWeight1D_def (Δ X x : ℝ) :
    tentWeight1D Δ X x = 1 - |x - X| / Δ := by
  rfl

@[simp]
theorem tentWeight1D_apply (Δ X x : ℝ) :
    tentWeight1D Δ X x = 1 - |x - X| / Δ := by
  rfl

/-- Coordinate of the `m`-th subcell center (`m : Fin (2 ^ (l + 1))`) across the two cells
`[X - Δ, X + Δ]` surrounding node coordinate `X`, where each cell of width `Δ` is partitioned into
`2 ^ l` uniform subcells (Figure 3). -/
noncomputable def subcellCenter1D (Δ X : ℝ) (l : ℕ) (m : Fin (2 ^ (l + 1))) : ℝ :=
  X - Δ + ((m : ℝ) + 1 / 2) * (Δ / (2 : ℝ) ^ l)

theorem subcellCenter1D_def (Δ X : ℝ) (l : ℕ) (m : Fin (2 ^ (l + 1))) :
    subcellCenter1D Δ X l m = X - Δ + ((m : ℝ) + 1 / 2) * (Δ / (2 : ℝ) ^ l) := by
  rfl

@[simp]
theorem subcellCenter1D_apply (Δ X : ℝ) (l : ℕ) (m : Fin (2 ^ (l + 1))) :
    subcellCenter1D Δ X l m = X - Δ + ((m : ℝ) + 1 / 2) * (Δ / (2 : ℝ) ^ l) := by
  rfl

/-- Multi-dimensional subcell center in `Fin D → ℝ` around node `X` at partition level `l`. -/
noncomputable def subcellCenter (D l : ℕ) (Δ : ℝ) (X : Fin D → ℝ)
    (idx : Fin D → Fin (2 ^ (l + 1))) : Fin D → ℝ :=
  fun d ↦ subcellCenter1D Δ (X d) l (idx d)

theorem subcellCenter_def (D l : ℕ) (Δ : ℝ) (X : Fin D → ℝ)
    (idx : Fin D → Fin (2 ^ (l + 1))) :
    subcellCenter D l Δ X idx = fun d ↦ subcellCenter1D Δ (X d) l (idx d) := by
  rfl

@[simp]
theorem subcellCenter_apply (D l : ℕ) (Δ : ℝ) (X : Fin D → ℝ)
    (idx : Fin D → Fin (2 ^ (l + 1))) (d : Fin D) :
    subcellCenter D l Δ X idx d = subcellCenter1D Δ (X d) l (idx d) := by
  rfl

/-- Tensor-product cloud-in-cell tent weight `∏ d, (1 - |x d - X d| / Δ)` in `D` dimensions. -/
noncomputable def tentWeight (D : ℕ) (Δ : ℝ) (X x : Fin D → ℝ) : ℝ :=
  ∏ d : Fin D, tentWeight1D Δ (X d) (x d)

theorem tentWeight_def (D : ℕ) (Δ : ℝ) (X x : Fin D → ℝ) :
    tentWeight D Δ X x = ∏ d : Fin D, tentWeight1D Δ (X d) (x d) := by
  rfl

@[simp]
theorem tentWeight_apply (D : ℕ) (Δ : ℝ) (X x : Fin D → ℝ) :
    tentWeight D Δ X x = ∏ d : Fin D, tentWeight1D Δ (X d) (x d) := by
  rfl

/-- Virtual-particle PIC sampled RHS value `b̄` at node `X` in spatial dimension `D` at subcell
partition level `l`, summing contributions only from subcell centers inside the physical domain
`{x | 0 ≤ Ω x}`. Each of the `2 ^ D` adjacent cells is split into
`2 ^ (D * l)` subcells of volume `(Δ / 2 ^ l) ^ D`, giving normalization `(1 / 2 ^ (D * l))`. -/
noncomputable def picSampledRhs (D l : ℕ) (Δ : ℝ) (X : Fin D → ℝ)
    (Ω b : (Fin D → ℝ) → ℝ) : ℝ :=
  ∑ idx : Fin D → Fin (2 ^ (l + 1)),
    if 0 ≤ Ω (subcellCenter D l Δ X idx) then
      (1 / ((2 : ℝ) ^ l) ^ D) * b (subcellCenter D l Δ X idx) *
        tentWeight D Δ X (subcellCenter D l Δ X idx)
    else 0

theorem picSampledRhs_def (D l : ℕ) (Δ : ℝ) (X : Fin D → ℝ)
    (Ω b : (Fin D → ℝ) → ℝ) :
    picSampledRhs D l Δ X Ω b =
      ∑ idx : Fin D → Fin (2 ^ (l + 1)),
        if 0 ≤ Ω (subcellCenter D l Δ X idx) then
          (1 / ((2 : ℝ) ^ l) ^ D) * b (subcellCenter D l Δ X idx) *
            tentWeight D Δ X (subcellCenter D l Δ X idx)
        else 0 := by
  rfl

/-- Approximated RHS inaccuracy ratio `δ̄` computed by virtual-particle PIC sampling under a
locally uniform RHS distribution (`b ≡ 1`). -/
noncomputable def picUniformRatio (D l : ℕ) (Δ : ℝ) (X : Fin D → ℝ)
    (Ω : (Fin D → ℝ) → ℝ) : ℝ :=
  ∑ idx : Fin D → Fin (2 ^ (l + 1)),
    if 0 ≤ Ω (subcellCenter D l Δ X idx) then
      (1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx)
    else 0

theorem picUniformRatio_def (D l : ℕ) (Δ : ℝ) (X : Fin D → ℝ)
    (Ω : (Fin D → ℝ) → ℝ) :
    picUniformRatio D l Δ X Ω =
      ∑ idx : Fin D → Fin (2 ^ (l + 1)),
        if 0 ≤ Ω (subcellCenter D l Δ X idx) then
          (1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx)
        else 0 := by
  rfl

/-- Ratio `δ = b̄ / b` between the inaccurate (sampled) and exact RHS values at a node. -/
noncomputable def rhsRatio (bBar bExact : ℝ) : ℝ :=
  bBar / bExact

theorem rhsRatio_def (bBar bExact : ℝ) :
    rhsRatio bBar bExact = bBar / bExact := by
  rfl

@[simp]
theorem rhsRatio_apply (bBar bExact : ℝ) :
    rhsRatio bBar bExact = bBar / bExact := by
  rfl

/-- Exact 1D continuum charge-deposition integral for the sampled RHS `b̄_i` at a near-boundary
node `X_i` with left neighbor `X_i - Δ` and Dirichlet boundary at `X_i + θ Δ`
(numerator of `\label{eqn:1D_delta_int}`). -/
noncomputable def sampledRhs1DIntegral (Δ Xi θ : ℝ) (b : ℝ → ℝ) : ℝ :=
  ((∫ x in (Xi - Δ)..Xi, b x * ((x - (Xi - Δ)) / Δ)) +
      ∫ x in Xi..(Xi + θ * Δ), b x * ((Xi + Δ - x) / Δ)) / Δ

theorem sampledRhs1DIntegral_def (Δ Xi θ : ℝ) (b : ℝ → ℝ) :
    sampledRhs1DIntegral Δ Xi θ b =
      ((∫ x in (Xi - Δ)..Xi, b x * ((x - (Xi - Δ)) / Δ)) +
          ∫ x in Xi..(Xi + θ * Δ), b x * ((Xi + Δ - x) / Δ)) / Δ := by
  rfl

/-- Exact 1D continuum RHS inaccuracy ratio `δ_i = b̄_i / b(X_i)`. -/
noncomputable def rhsRatio1DIntegral (Δ Xi θ : ℝ) (b : ℝ → ℝ) : ℝ :=
  sampledRhs1DIntegral Δ Xi θ b / b Xi

theorem rhsRatio1DIntegral_def (Δ Xi θ : ℝ) (b : ℝ → ℝ) :
    rhsRatio1DIntegral Δ Xi θ b = sampledRhs1DIntegral Δ Xi θ b / b Xi := by
  rfl

/-- Closed-form 1D approximated RHS ratio `δ̄(θ) = -θ² / 2 + θ + 1 / 2` under a locally uniform
RHS distribution. -/
noncomputable def uniformRhsRatio1D (θ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * θ ^ 2 + θ + 1 / 2

theorem uniformRhsRatio1D_def (θ : ℝ) :
    uniformRhsRatio1D θ = -(1 / 2 : ℝ) * θ ^ 2 + θ + 1 / 2 := by
  rfl

@[simp]
theorem uniformRhsRatio1D_apply (θ : ℝ) :
    uniformRhsRatio1D θ = -(1 / 2 : ℝ) * θ ^ 2 + θ + 1 / 2 := by
  rfl

/-- Continuum 2D uniform RHS ratio `δ̄(θx, θy)` on the normalized four-cell stencil `[-1, 1]²`
cut by the straight-line Dirichlet interface `x / θx + y / θy = 1` (Section 3.2, Figure 6,
Figures 7–8). -/
noncomputable def planarLineRhsRatio2D (θx θy : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ in {p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 | p.1 / θx + p.2 / θy ≤ 1},
    (1 - |p.1|) * (1 - |p.2|)

theorem planarLineRhsRatio2D_def (θx θy : ℝ) :
    planarLineRhsRatio2D θx θy =
      ∫ p : ℝ × ℝ in {p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 | p.1 / θx + p.2 / θy ≤ 1},
        (1 - |p.1|) * (1 - |p.2|) := by
  rfl

/-- Calibrated near-boundary RHS value `b̃ = b̄ / δ̄` proposed in Section 4.2.2 to compensate PIC
RHS underestimation. -/
noncomputable def calibratedRhs (bBar δBar : ℝ) : ℝ :=
  bBar / δBar

theorem calibratedRhs_def (bBar δBar : ℝ) :
    calibratedRhs bBar δBar = bBar / δBar := by
  rfl

@[simp]
theorem calibratedRhs_apply (bBar δBar : ℝ) :
    calibratedRhs bBar δBar = bBar / δBar := by
  rfl

/-! ### 1D embedded Poisson discretization, flux, and Green's formulas (Section 3.1) -/

/-- Embedded 1D discrete Laplacian `(L φ)_i` on interior nodes `1 ≤ i ≤ N - 1` of a grid with
`N + 1` points `x_0 < x_L < x_1 < ⋯ < x_{N-1} < x_R < x_N`, boundary fractional distances
`θL, θR`, and Dirichlet boundary values `φL, φR` (Section 3.1). Requires `3 ≤ N` in theorems so
that nodes `1` and `N - 1` are distinct. -/
noncomputable def embeddedLaplacian1D (s : BoundaryScheme) (N : ℕ) (Δx θL θR φL φR : ℝ)
    (φ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 1 then
    (schemeGhost s θL φL (φ 1) (φ 2) - 2 * φ 1 + φ 2) / Δx ^ 2
  else if i = N - 1 then
    (φ (N - 2) - 2 * φ (N - 1) + schemeGhost s θR φR (φ (N - 1)) (φ (N - 2))) / Δx ^ 2
  else
    (φ (i - 1) - 2 * φ i + φ (i + 1)) / Δx ^ 2

theorem embeddedLaplacian1D_def (s : BoundaryScheme) (N : ℕ) (Δx θL θR φL φR : ℝ)
    (φ : ℕ → ℝ) (i : ℕ) :
    embeddedLaplacian1D s N Δx θL θR φL φR φ i =
      if i = 1 then
        (schemeGhost s θL φL (φ 1) (φ 2) - 2 * φ 1 + φ 2) / Δx ^ 2
      else if i = N - 1 then
        (φ (N - 2) - 2 * φ (N - 1) + schemeGhost s θR φR (φ (N - 1)) (φ (N - 2))) / Δx ^ 2
      else
        (φ (i - 1) - 2 * φ i + φ (i + 1)) / Δx ^ 2 := by
  rfl

/-- Local truncation error `τ_i = bUsed_i - (L φ^e)_i` of the 1D embedded Poisson scheme
(Eq. (9) and Section 3.1). -/
noncomputable def truncationError1D (s : BoundaryScheme) (N : ℕ) (Δx θL θR φL φR : ℝ)
    (φExact bUsed : ℕ → ℝ) (i : ℕ) : ℝ :=
  bUsed i - embeddedLaplacian1D s N Δx θL θR φL φR φExact i

theorem truncationError1D_def (s : BoundaryScheme) (N : ℕ) (Δx θL θR φL φR : ℝ)
    (φExact bUsed : ℕ → ℝ) (i : ℕ) :
    truncationError1D s N Δx θL θR φL φR φExact bUsed i =
      bUsed i - embeddedLaplacian1D s N Δx θL θR φL φR φExact i := by
  rfl

/-- First-order half-grid difference flux `H_{j - 1/2}` acting on the numerical error vector `ξ`
with homogeneous Dirichlet boundary errors `ξ_L = ξ_R = 0` (`j = 1` corresponds to `H_{1/2}`,
`2 ≤ j ≤ N - 1` to interior `H_{j - 1/2}`, and `j = N` to `H_{N - 1/2}`; Eqs. (10)–(11),
(16)–(17), and (24)–(25)). -/
noncomputable def errorFlux1D (s : BoundaryScheme) (N : ℕ) (Δx θL θR : ℝ)
    (ξ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 1 then
    match s with
    | .linear => ξ 1 / (θL * Δx)
    | .quadratic => ((2 - θL) / θL * ξ 1 - (1 - θL) / (1 + θL) * ξ 2) / Δx
  else if j = N then
    match s with
    | .linear => -ξ (N - 1) / (θR * Δx)
    | .quadratic =>
        ((2 - θR) / (-θR) * ξ (N - 1) + (1 - θR) / (1 + θR) * ξ (N - 2)) / Δx
  else
    (ξ j - ξ (j - 1)) / Δx

theorem errorFlux1D_def (s : BoundaryScheme) (N : ℕ) (Δx θL θR : ℝ)
    (ξ : ℕ → ℝ) (j : ℕ) :
    errorFlux1D s N Δx θL θR ξ j =
      if j = 1 then
        match s with
        | .linear => ξ 1 / (θL * Δx)
        | .quadratic => ((2 - θL) / θL * ξ 1 - (1 - θL) / (1 + θL) * ξ 2) / Δx
      else if j = N then
        match s with
        | .linear => -ξ (N - 1) / (θR * Δx)
        | .quadratic =>
            ((2 - θR) / (-θR) * ξ (N - 1) + (1 - θR) / (1 + θR) * ξ (N - 2)) / Δx
      else
        (ξ j - ξ (j - 1)) / Δx := by
  rfl

/-- Explicit closed-form solution `ξ_i` of the 1D linear embedded error equations in terms of all
truncation errors `τ_k` (`\label{eqn:xi_as_tau}`, Eq. (18)). -/
noncomputable def linearErrorGreen1D (N : ℕ) (Δx θL θR : ℝ) (τ : ℕ → ℝ) (i : ℕ) : ℝ :=
  Δx ^ 2 *
    ((((i : ℝ) + θL - 1) / ((N : ℝ) + θL + θR - 2) - 1) *
        (∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k) -
      ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k)

theorem linearErrorGreen1D_def (N : ℕ) (Δx θL θR : ℝ) (τ : ℕ → ℝ) (i : ℕ) :
    linearErrorGreen1D N Δx θL θR τ i =
      Δx ^ 2 *
        ((((i : ℝ) + θL - 1) / ((N : ℝ) + θL + θR - 2) - 1) *
            (∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k) -
          ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k) := by
  rfl

/-- Right-boundary error flux `H_{N - 1/2}` for the 1D quadratic embedded scheme (Eq. (26)). -/
noncomputable def quadraticFluxRight1D (N : ℕ) (Δx θL θR : ℝ) (τ : ℕ → ℝ) : ℝ :=
  Δx *
    (θL * (1 + θL) / 2 * τ 1 +
      (((N : ℝ) + θL - 2) + θR * (1 - θR) / 2) * τ (N - 1) -
      ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k) /
    ((N : ℝ) + θL + θR - 2)

theorem quadraticFluxRight1D_def (N : ℕ) (Δx θL θR : ℝ) (τ : ℕ → ℝ) :
    quadraticFluxRight1D N Δx θL θR τ =
      Δx *
        (θL * (1 + θL) / 2 * τ 1 +
          (((N : ℝ) + θL - 2) + θR * (1 - θR) / 2) * τ (N - 1) -
          ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k) /
        ((N : ℝ) + θL + θR - 2) := by
  rfl

/-- Explicit closed-form solution `ξ_i` of the 1D quadratic embedded error equations in terms of
all truncation errors `τ_k` (Eq. (27)). -/
noncomputable def quadraticErrorGreen1D (N : ℕ) (Δx θL θR : ℝ) (τ : ℕ → ℝ) (i : ℕ) : ℝ :=
  Δx ^ 2 *
    (((i : ℝ) + θL - 1) * (quadraticFluxRight1D N Δx θL θR τ / Δx) -
      (1 / 2 : ℝ) * θL * (1 + θL) * τ 1 +
      (∑ k ∈ Finset.Icc 2 (N - 1), (1 - θL - (k : ℝ)) * τ k) -
      ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k)

theorem quadraticErrorGreen1D_def (N : ℕ) (Δx θL θR : ℝ) (τ : ℕ → ℝ) (i : ℕ) :
    quadraticErrorGreen1D N Δx θL θR τ i =
      Δx ^ 2 *
        (((i : ℝ) + θL - 1) * (quadraticFluxRight1D N Δx θL θR τ / Δx) -
          (1 / 2 : ℝ) * θL * (1 + θL) * τ 1 +
          (∑ k ∈ Finset.Icc 2 (N - 1), (1 - θL - (k : ℝ)) * τ k) -
          ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k) := by
  rfl

/-- Isolated left-boundary error component `ξ_i^L = (i / N - 1) θ_L τ_1 Δx²` for the 1D linear
scheme (`θ_R = 1`, Eq. (19)). -/
noncomputable def linearBoundaryErrorLeft1D (N i : ℕ) (Δx θL τ1 : ℝ) : ℝ :=
  ((i : ℝ) / (N : ℝ) - 1) * θL * τ1 * Δx ^ 2

theorem linearBoundaryErrorLeft1D_def (N i : ℕ) (Δx θL τ1 : ℝ) :
    linearBoundaryErrorLeft1D N i Δx θL τ1 =
      ((i : ℝ) / (N : ℝ) - 1) * θL * τ1 * Δx ^ 2 := by
  rfl

/-- Isolated right-boundary error component `ξ_i^R = -(i / N) θ_R τ_{N-1} Δx²` for the 1D linear
scheme (`θ_L = 1`, Eq. (20)). -/
noncomputable def linearBoundaryErrorRight1D (N i : ℕ) (Δx θR τNm1 : ℝ) : ℝ :=
  -((i : ℝ) / (N : ℝ)) * θR * τNm1 * Δx ^ 2

theorem linearBoundaryErrorRight1D_def (N i : ℕ) (Δx θR τNm1 : ℝ) :
    linearBoundaryErrorRight1D N i Δx θR τNm1 =
      -((i : ℝ) / (N : ℝ)) * θR * τNm1 * Δx ^ 2 := by
  rfl

/-- Isolated left-boundary error component `ξ_i^L = (1/2)(i / N - 1) θ_L (1 + θ_L) τ_1 Δx²` for
the 1D quadratic scheme (`θ_R = 1`, Eq. (28)). -/
noncomputable def quadraticBoundaryErrorLeft1D (N i : ℕ) (Δx θL τ1 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((i : ℝ) / (N : ℝ) - 1) * θL * (1 + θL) * τ1 * Δx ^ 2

theorem quadraticBoundaryErrorLeft1D_def (N i : ℕ) (Δx θL τ1 : ℝ) :
    quadraticBoundaryErrorLeft1D N i Δx θL τ1 =
      (1 / 2 : ℝ) * ((i : ℝ) / (N : ℝ) - 1) * θL * (1 + θL) * τ1 * Δx ^ 2 := by
  rfl

/-- Isolated right-boundary error component `ξ_i^R = -(i / (2N)) θ_R (1 + θ_R) τ_{N-1} Δx²` for
the 1D quadratic scheme (`θ_L = 1`, Eq. (29)). -/
noncomputable def quadraticBoundaryErrorRight1D (N i : ℕ) (Δx θR τNm1 : ℝ) : ℝ :=
  -((i : ℝ) / (2 * (N : ℝ))) * θR * (1 + θR) * τNm1 * Δx ^ 2

theorem quadraticBoundaryErrorRight1D_def (N i : ℕ) (Δx θR τNm1 : ℝ) :
    quadraticBoundaryErrorRight1D N i Δx θR τNm1 =
      -((i : ℝ) / (2 * (N : ℝ))) * θR * (1 + θR) * τNm1 * Δx ^ 2 := by
  rfl

/-- Continuum integral approximation `ξ_i^{in}` of the interior-node truncation error contribution
on `[x_L, x_R]` (`\label{eqn:inner_contrib}`, Eq. (21)). -/
noncomputable def interiorErrorIntegral1D (Δx xL xR xi : ℝ) (φ : ℝ → ℝ) : ℝ :=
  Δx ^ 2 / 12 *
    ((∫ x in xL..xi, x * iteratedDeriv 4 φ x) -
      (xi - xL) / (xR - xL) * (∫ x in xL..xR, x * iteratedDeriv 4 φ x) +
      xL * ((xi - xL) / (xR - xL)) * (∫ x in xL..xR, iteratedDeriv 4 φ x) -
      xL * (∫ x in xL..xi, iteratedDeriv 4 φ x) +
      (xi - xL) * ∫ x in xi..xR, iteratedDeriv 4 φ x)

theorem interiorErrorIntegral1D_def (Δx xL xR xi : ℝ) (φ : ℝ → ℝ) :
    interiorErrorIntegral1D Δx xL xR xi φ =
      Δx ^ 2 / 12 *
        ((∫ x in xL..xi, x * iteratedDeriv 4 φ x) -
          (xi - xL) / (xR - xL) * (∫ x in xL..xR, x * iteratedDeriv 4 φ x) +
          xL * ((xi - xL) / (xR - xL)) * (∫ x in xL..xR, iteratedDeriv 4 φ x) -
          xL * (∫ x in xL..xi, iteratedDeriv 4 φ x) +
          (xi - xL) * ∫ x in xi..xR, iteratedDeriv 4 φ x) := by
  rfl

/-! ### 2D near-boundary stencil and Section 4 analytical test cases -/

/-- Embedded 2D discrete Laplacian at a near-boundary node `(x0, y0)` whose `+x` and `+y`
neighbors are cut by Dirichlet boundaries at normalized distances `θx` and `θy` with grid spacing
`Δ` (Figure 6, Section 3.2). Setting `θx = 1` and `θy = 1` recovers the
standard interior five-point stencil. -/
noncomputable def embeddedLaplacian2D (s : BoundaryScheme) (Δ θx θy x0 y0 : ℝ)
    (φ : ℝ × ℝ → ℝ) : ℝ :=
  let φxG := schemeGhost s θx (φ (x0 + θx * Δ, y0)) (φ (x0, y0)) (φ (x0 - Δ, y0))
  let φyG := schemeGhost s θy (φ (x0, y0 + θy * Δ)) (φ (x0, y0)) (φ (x0, y0 - Δ))
  (φ (x0 - Δ, y0) - 2 * φ (x0, y0) + φxG) / Δ ^ 2 +
    (φ (x0, y0 - Δ) - 2 * φ (x0, y0) + φyG) / Δ ^ 2

theorem embeddedLaplacian2D_def (s : BoundaryScheme) (Δ θx θy x0 y0 : ℝ)
    (φ : ℝ × ℝ → ℝ) :
    embeddedLaplacian2D s Δ θx θy x0 y0 φ =
      (φ (x0 - Δ, y0) - 2 * φ (x0, y0) +
          schemeGhost s θx (φ (x0 + θx * Δ, y0)) (φ (x0, y0)) (φ (x0 - Δ, y0))) / Δ ^ 2 +
        (φ (x0, y0 - Δ) - 2 * φ (x0, y0) +
          schemeGhost s θy (φ (x0, y0 + θy * Δ)) (φ (x0, y0)) (φ (x0, y0 - Δ))) / Δ ^ 2 := by
  rfl

/-- Leading-order `∂²φ/∂x²` (or `∂²φ/∂y²`) coefficient `(1 - θ) / 2` in the 2D linear boundary
truncation error without RHS inaccuracies. -/
noncomputable def linear2DLeadingCoeff (θ : ℝ) : ℝ :=
  (1 - θ) / 2

theorem linear2DLeadingCoeff_def (θ : ℝ) :
    linear2DLeadingCoeff θ = (1 - θ) / 2 := by
  rfl

@[simp]
theorem linear2DLeadingCoeff_apply (θ : ℝ) :
    linear2DLeadingCoeff θ = (1 - θ) / 2 := by
  rfl

/-- Leading-order `∂²φ/∂x²` (or `∂²φ/∂y²`) coefficient `(1 - θ) / 2 + δ - 1` in the 2D linear
boundary truncation error under RHS inaccuracy ratio `δ`. -/
noncomputable def linear2DRhsLeadingCoeff (θ δ : ℝ) : ℝ :=
  (1 - θ) / 2 + δ - 1

theorem linear2DRhsLeadingCoeff_def (θ δ : ℝ) :
    linear2DRhsLeadingCoeff θ δ = (1 - θ) / 2 + δ - 1 := by
  rfl

@[simp]
theorem linear2DRhsLeadingCoeff_apply (θ δ : ℝ) :
    linear2DRhsLeadingCoeff θ δ = (1 - θ) / 2 + δ - 1 := by
  rfl

/-- Leading-order `∂²φ/∂x²` (and `∂²φ/∂y²`) coefficient `δ - 1` in the 2D quadratic boundary
truncation error under RHS inaccuracy ratio `δ`. -/
noncomputable def quadratic2DRhsLeadingCoeff (δ : ℝ) : ℝ :=
  δ - 1

theorem quadratic2DRhsLeadingCoeff_def (δ : ℝ) :
    quadratic2DRhsLeadingCoeff δ = δ - 1 := by
  rfl

@[simp]
theorem quadratic2DRhsLeadingCoeff_apply (δ : ℝ) :
    quadratic2DRhsLeadingCoeff δ = δ - 1 := by
  rfl

/-- Exact solution `φ(x) = 4 x² sin(2π x)` of the 1D numerical test case in Section 4 (item 1). -/
noncomputable def testSolution1D (x : ℝ) : ℝ :=
  4 * x ^ 2 * Real.sin (2 * Real.pi * x)

theorem testSolution1D_def (x : ℝ) :
    testSolution1D x = 4 * x ^ 2 * Real.sin (2 * Real.pi * x) := by
  rfl

/-- Prescribed RHS `b(x) = 8(1 - 2π² x²) sin(2π x) + 32π x cos(2π x)` for the 1D test case in
Section 4 (item 1). -/
noncomputable def testRhs1D (x : ℝ) : ℝ :=
  8 * (1 - 2 * Real.pi ^ 2 * x ^ 2) * Real.sin (2 * Real.pi * x) +
    32 * Real.pi * x * Real.cos (2 * Real.pi * x)

theorem testRhs1D_def (x : ℝ) :
    testRhs1D x =
      8 * (1 - 2 * Real.pi ^ 2 * x ^ 2) * Real.sin (2 * Real.pi * x) +
        32 * Real.pi * x * Real.cos (2 * Real.pi * x) := by
  rfl

/-- Exact solution `φ(x, y) = ((x + 2)² + (y - 2)²)⁻¹` of the 2D starfish-domain test case in
Section 4 (item 2). -/
noncomputable def testSolution2D (p : ℝ × ℝ) : ℝ :=
  ((p.1 + 2) ^ 2 + (p.2 - 2) ^ 2)⁻¹

theorem testSolution2D_def (p : ℝ × ℝ) :
    testSolution2D p = ((p.1 + 2) ^ 2 + (p.2 - 2) ^ 2)⁻¹ := by
  rfl

/-- Prescribed RHS `b(x, y) = 4 / (8 + 4x + x² - 4y + y²)²` for the 2D test case in Section 4
(item 2). -/
noncomputable def testRhs2D (p : ℝ × ℝ) : ℝ :=
  4 / (8 + 4 * p.1 + p.1 ^ 2 - 4 * p.2 + p.2 ^ 2) ^ 2

theorem testRhs2D_def (p : ℝ × ℝ) :
    testRhs2D p = 4 / (8 + 4 * p.1 + p.1 ^ 2 - 4 * p.2 + p.2 ^ 2) ^ 2 := by
  rfl

/-- Exact solution `φ(x, y, z) = exp(-x² - y² - z²)` of the 3D spherical-domain test case in
Section 4 (item 3). -/
noncomputable def testSolution3D (x : Fin 3 → ℝ) : ℝ :=
  Real.exp (-(x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2)

theorem testSolution3D_def (x : Fin 3 → ℝ) :
    testSolution3D x = Real.exp (-(x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2) := by
  rfl

/-- Prescribed RHS `b(x, y, z) = exp(-x² - y² - z²)(4x² + 4y² + 4z² - 6)` for the 3D test case in
Section 4 (item 3). -/
noncomputable def testRhs3D (x : Fin 3 → ℝ) : ℝ :=
  Real.exp (-(x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2) *
    (4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 + 4 * (x 2) ^ 2 - 6)

theorem testRhs3D_def (x : Fin 3 → ℝ) :
    testRhs3D x =
      Real.exp (-(x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2) *
        (4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 + 4 * (x 2) ^ 2 - 6) := by
  rfl

@[simp]
theorem testSolution1D_apply (x : ℝ) :
    testSolution1D x = 4 * x ^ 2 * Real.sin (2 * Real.pi * x) := by
  rfl

@[simp]
theorem testRhs1D_apply (x : ℝ) :
    testRhs1D x =
      8 * (1 - 2 * Real.pi ^ 2 * x ^ 2) * Real.sin (2 * Real.pi * x) +
        32 * Real.pi * x * Real.cos (2 * Real.pi * x) := by
  rfl

@[simp]
theorem testSolution2D_apply (p : ℝ × ℝ) :
    testSolution2D p = ((p.1 + 2) ^ 2 + (p.2 - 2) ^ 2)⁻¹ := by
  rfl

@[simp]
theorem testRhs2D_apply (p : ℝ × ℝ) :
    testRhs2D p = 4 / (8 + 4 * p.1 + p.1 ^ 2 - 4 * p.2 + p.2 ^ 2) ^ 2 := by
  rfl

@[simp]
theorem testSolution3D_apply (x : Fin 3 → ℝ) :
    testSolution3D x = Real.exp (-(x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2) := by
  rfl

@[simp]
theorem testRhs3D_apply (x : Fin 3 → ℝ) :
    testRhs3D x =
      Real.exp (-(x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2) *
        (4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 + 4 * (x 2) ^ 2 - 6) := by
  rfl

end Papers.arxiv_2510_17580
