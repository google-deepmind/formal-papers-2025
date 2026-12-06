module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quincy Huhn, Jean C. Ragusa, Youngsoo Choi, "Offline Maximizing Minimally Invasive Proper
Orthogonal Decomposition for Reduced Order Modeling of $S_n$ Radiation Transport", arXiv:2512.13963
(2025-12-15), https://arxiv.org/abs/2512.13963v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2512_13963.OmmiInterpolation

import Mathlib.Tactic.Linter.Style

/-!
# Two-Group 2-D Checkerboard Model & End-to-End OMMI-POD Instantiation (Sections 3–4)

Formalizes the two-group checkerboard neutron transport parameterization, discretization degrees
of freedom, and end-to-end OMMI-POD pipeline instantiation from Sections 3–4 of
`main.tex` (`arXiv:2512.13963v1`, `main.tex:120-185`):

1. **Checkerboard physical parameterization**: parameter box
   $\Theta = [7.5, 12.5] \times [0.5, 1.0] \subset \mathbb{R}^2$, pure-scattering background region
   ($\sigma_a = 0$, $\sigma_t = 1$) and pure-absorbing occlusion region ($\sigma_s = 0$,
   $\sigma_t^{\mathrm{abs}} = \theta_1 \in [7.5, 12.5]$ identical in both energy groups), and the
   $2 \times 2$ background scatterer group-to-group scattering matrix
   $$S(\theta_2) = \begin{pmatrix} 1 - \theta_2 & 0 \\ \theta_2 & 1 \end{pmatrix}$$
   with zero upscattering ($\sigma_{s,1\to 0} = 0$), down-scattering $\sigma_{s,0\to 1} = \theta_2$,
   column-sum conservation $\sigma_{s,0\to 0} + \sigma_{s,0\to 1} = 1$, and cross-section
   nonnegativity on $\Theta$.
2. **Discretization scale & POD rank**:
   - Full-order angular unknowns: $1024 \times 19600 \times 2 = 40{,}140{,}800 > 4 \times 10^7$.
   - POD basis truncation rank $r = 5$, requiring $r + 1 = 6$ sweeps per MI-POD solve versus zero
     online full-order sweeps in OMMI-POD. (Empirical OpenSn/libROM wall-clock timings and test
     errors reported in Table 1 and Figure 1 are computational experiments documented in
     `README.md`.)
3. **Physically faithful multi-cell, multi-angle, two-group discrete-ordinates model & rank-reduced
   end-to-end OMMI-POD witness**:
   - Constructs `checkerboardTwoCellEqs` on $\alpha = \mathrm{Fin}\ 8$ ($2$ discrete angles $\times$
     $2$ spatial cells $\times$ $2$ energy groups) and moment space $\mu = \mathrm{Fin}\ 4$
     ($2$ spatial cells $\times$ $2$ energy groups, with $\mathrm{card}\ \alpha = 8 > 4 =
     \mathrm{card}\ \mu$), distinct quadrature `discreteToMoment` ($w_a = 1/2$) and isotropic
     broadcast `momentToDiscrete`, cell-0 background scatterer ($\sigma_a = 0, \sigma_t = 1,
     S(\theta_2)$) and cell-1 downstream absorber ($\sigma_s = 0, \sigma_t = \theta_1$), and
     downstream lower-triangular loss operator $L(\theta_1)$ coupling cell $0 \to 1$ strictly
     within each `(angle, group)` pair (zero cross-group streaming entries).
   - Proves subcritical scattering contraction $\lVert K(\theta) \rVert_2 < 1$, non-symmetry
     $A(\theta) \ne A(\theta)^T$, invertibility `IsUnit A(\theta)`, and exact `miPodSweepFamily`
     matrix-free $(r + 1)$-sweep assembly for all $\theta \in \Theta$.
   - Generates full-order scalar-flux snapshots at two distinct training configurations
     $\theta^{(0)}, \theta^{(1)} \in \Theta$, extracts the **strictly rank-reduced** ($r = 1 < 4$)
     orthonormal POD basis $U_1 = \mathrm{podBasisMatrix}\ X\ 1\ hr$ via thin SVD, builds the
     offline library `buildTransportPgLibrary`, and verifies nodal reproduction at training points
     together with SPD preservation and unique online solvability at out-of-sample $\theta^\star
     \in \Theta$.

## Main declarations

- `Papers.arxiv_2512_13963.checkerboardParamSet`, `Papers.arxiv_2512_13963.CheckerboardConfig`,
  `Papers.arxiv_2512_13963.checkerboardScatterMatrix`,
  `Papers.arxiv_2512_13963.checkerboardScatterMatrix_upscatter`,
  `Papers.arxiv_2512_13963.checkerboardScatterMatrix_entries`,
  `Papers.arxiv_2512_13963.checkerboardScatterMatrix_nonneg`,
  `Papers.arxiv_2512_13963.checkerboardScatterMatrix_colSum`,
  `Papers.arxiv_2512_13963.absorberTotalXS`, `Papers.arxiv_2512_13963.absorberTotalXS_pos`.
- `Papers.arxiv_2512_13963.checkerboardNumAngles`,
  `Papers.arxiv_2512_13963.checkerboardSpatialDofs`,
  `Papers.arxiv_2512_13963.checkerboardNumGroups`,
  `Papers.arxiv_2512_13963.checkerboardAngularUnknowns`,
  `Papers.arxiv_2512_13963.checkerboardAngularUnknowns_eq`,
  `Papers.arxiv_2512_13963.checkerboardPodRank`.
- `Papers.arxiv_2512_13963.checkerboardLossMatrix`,
  `Papers.arxiv_2512_13963.checkerboardLossMatrix_isLowerTriangular`,
  `Papers.arxiv_2512_13963.checkerboardLossMatrix_no_cross_group`,
  `Papers.arxiv_2512_13963.checkerboardDiscreteToMoment`,
  `Papers.arxiv_2512_13963.checkerboardMomentToDiscrete`,
  `Papers.arxiv_2512_13963.checkerboardCellScatterOp`,
- `Papers.arxiv_2512_13963.checkerboardTwoCellEqs`,
  `Papers.arxiv_2512_13963.checkerboardTwoCellEqs_contractive`,
  `Papers.arxiv_2512_13963.checkerboardTwoCellEqs_miPodSweepFamily`,
  `Papers.arxiv_2512_13963.checkerboardSnDgEquiv`,
  `Papers.arxiv_2512_13963.checkerboardSnDgEqs`,
  `Papers.arxiv_2512_13963.checkerboardSnDgEqs_dgSweep_miPodSweepFamily`,
  `Papers.arxiv_2512_13963.checkerboardEndToEndWitness_withScheme`,
  `Papers.arxiv_2512_13963.checkerboardEndToEndWitness`,
  `Papers.arxiv_2512_13963.checkerboardEndToEndWitness_riemannian`.

## Source correspondence

- `main.tex`, Sections 3–4 (`arXiv:2512.13963v1`,
  `main.tex:120-185`):
  - Two-group checkerboard cross sections & $\Theta = [7.5, 12.5] \times [0.5, 1.0]$
    (`main.tex:122`): `Papers.arxiv_2512_13963.checkerboardParamSet`,
    `Papers.arxiv_2512_13963.CheckerboardConfig`,
    `Papers.arxiv_2512_13963.checkerboardScatterMatrix`,
    `Papers.arxiv_2512_13963.checkerboardScatterMatrix_colSum`,
    `Papers.arxiv_2512_13963.absorberTotalXS`.
  - Discretization DOF count ($1024 \times 19600 \times 2 > 4 \times 10^7$, `main.tex:122`) & POD
    rank $r = 5$ (`main.tex:139`): `Papers.arxiv_2512_13963.checkerboardAngularUnknowns`,
    `Papers.arxiv_2512_13963.checkerboardAngularUnknowns_eq`,
    `Papers.arxiv_2512_13963.checkerboardPodRank`.
  - Multi-cell, multi-angle, two-group discrete-ordinates model, $S_N$ / DG block sweep
    (`dgSweep`), & scheme-parametric end-to-end OMMI-POD verification:
    `Papers.arxiv_2512_13963.checkerboardTwoCellEqs`,
    `Papers.arxiv_2512_13963.checkerboardTwoCellEqs_contractive`,
    `Papers.arxiv_2512_13963.checkerboardTwoCellEqs_miPodSweepFamily`,
    `Papers.arxiv_2512_13963.checkerboardSnDgEqs_dgSweep_miPodSweepFamily`,
    `Papers.arxiv_2512_13963.checkerboardEndToEndWitness_withScheme`,
    `Papers.arxiv_2512_13963.checkerboardEndToEndWitness`,
    `Papers.arxiv_2512_13963.checkerboardEndToEndWitness_riemannian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13963

open PaperLib
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator BigOperators

/-! ### 1. Two-Group Checkerboard Physical Cross Sections & Parameter Box -/

section CheckerboardModel

/-- Two-dimensional parameter box $\Theta = [7.5, 12.5] \times [0.5, 1.0] \subset \mathbb{R}^2$
parameterized by $\theta_1$ (absorber total cross section) and $\theta_2$ (scatterer
down-scattering ratio). -/
@[nolint defsWithUnderscore]
def checkerboardParamSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ : EuclideanSpace ℝ (Fin 2) |
    θ.ofLp 0 ∈ Set.Icc (7.5 : ℝ) 12.5 ∧ θ.ofLp 1 ∈ Set.Icc (0.5 : ℝ) 1.0}

@[simp, grind =]
theorem mem_checkerboardParamSet_iff {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ checkerboardParamSet ↔
      (7.5 : ℝ) ≤ θ.ofLp 0 ∧ θ.ofLp 0 ≤ 12.5 ∧ (0.5 : ℝ) ≤ θ.ofLp 1 ∧ θ.ofLp 1 ≤ 1.0 := by
  simp [checkerboardParamSet, Set.mem_Icc, and_assoc]

/-- Physical cross-section configuration for the two-group checkerboard transport problem at
parameter $\theta = (\theta_1, \theta_2) \in \Theta$:
- Background scatterer has zero absorption ($\sigma_a = 0$), unit total cross section
  ($\sigma_t = 1$), and down-scattering ratio $\theta_2 \in [0.5, 1.0]$.
- Absorbing occlusions have zero scattering ($\sigma_s = 0$) and group-independent total cross
  section $\sigma_t^{\mathrm{abs}} = \theta_1 \in [7.5, 12.5]$. -/
@[ext]
structure CheckerboardConfig where
  /-- Absorber total cross section $\theta_1 \in [7.5, 12.5]$ (identical in both energy groups). -/
  theta1 : ℝ
  /-- Scatterer down-scattering ratio $\theta_2 \in [0.5, 1.0]$. -/
  theta2 : ℝ
  /-- Domain bound $7.5 \le \theta_1 \le 12.5$. -/
  theta1_mem : theta1 ∈ Set.Icc (7.5 : ℝ) 12.5
  /-- Domain bound $0.5 \le \theta_2 \le 1.0$. -/
  theta2_mem : theta2 ∈ Set.Icc (0.5 : ℝ) 1.0

attribute [nolint defsWithUnderscore]
  CheckerboardConfig.theta1 CheckerboardConfig.theta2

/-- Parameter vector $\theta = (\theta_1, \theta_2) \in \mathbb{R}^2$ of a `CheckerboardConfig`. -/
@[nolint defsWithUnderscore]
noncomputable def CheckerboardConfig.toParam (cfg : CheckerboardConfig) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![cfg.theta1, cfg.theta2]

/-- Every `CheckerboardConfig` maps into `checkerboardParamSet`. -/
theorem CheckerboardConfig.toParam_mem (cfg : CheckerboardConfig) :
    cfg.toParam ∈ checkerboardParamSet := by
  rw [mem_checkerboardParamSet_iff]
  have h1 := cfg.theta1_mem
  have h2 := cfg.theta2_mem
  simp only [CheckerboardConfig.toParam, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.mem_Icc] at h1 h2 ⊢
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Strict positivity of the absorber total cross section $\theta_1 \ge 7.5 > 0$. -/
theorem CheckerboardConfig.theta1_pos (cfg : CheckerboardConfig) : 0 < cfg.theta1 :=
  lt_of_lt_of_le (by norm_num) cfg.theta1_mem.1

/-- Strict positivity of the down-scattering ratio $\theta_2 \ge 0.5 > 0$. -/
theorem CheckerboardConfig.theta2_pos (cfg : CheckerboardConfig) : 0 < cfg.theta2 :=
  lt_of_lt_of_le (by norm_num) cfg.theta2_mem.1

/-- Clamp an arbitrary parameter vector $\theta \in \mathbb{R}^2$ onto `CheckerboardConfig`, acting
as the identity on `checkerboardParamSet`. -/
@[nolint defsWithUnderscore]
def CheckerboardConfig.ofVec (θ : EuclideanSpace ℝ (Fin 2)) : CheckerboardConfig where
  theta1 := max 7.5 (min 12.5 (θ.ofLp 0))
  theta2 := max 0.5 (min 1.0 (θ.ofLp 1))
  theta1_mem := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  theta2_mem := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

@[simp, grind =]
theorem CheckerboardConfig.ofVec_toParam (cfg : CheckerboardConfig) :
    CheckerboardConfig.ofVec cfg.toParam = cfg := by
  ext
  · simp only [ofVec, toParam, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    rw [min_eq_right cfg.theta1_mem.2, max_eq_right cfg.theta1_mem.1]
  · simp only [ofVec, toParam, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [min_eq_right cfg.theta2_mem.2, max_eq_right cfg.theta2_mem.1]

/-- Background scatterer group-to-group scattering matrix
$$S(\theta_2) = \begin{pmatrix} 1 - \theta_2 & 0 \\ \theta_2 & 1 \end{pmatrix}$$
acting on two energy groups `(Fin 2)`, where entry `(g', g)` is $\sigma_{s, g \to g'}$. -/
@[nolint defsWithUnderscore]
def checkerboardScatterMatrix (θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun g' g ↦
    if g' = 0 ∧ g = 0 then 1 - θ₂
    else if g' = 1 ∧ g = 0 then θ₂
    else if g' = 1 ∧ g = 1 then 1
    else 0

theorem checkerboardScatterMatrix_def (θ₂ : ℝ) :
    checkerboardScatterMatrix θ₂ = Matrix.of fun g' g ↦
      if g' = 0 ∧ g = 0 then 1 - θ₂
      else if g' = 1 ∧ g = 0 then θ₂
      else if g' = 1 ∧ g = 1 then 1
      else 0 := by rfl

/-- Zero upscattering ($\sigma_{s, 1 \to 0} = 0$) in `checkerboardScatterMatrix`. -/
@[simp, grind =]
theorem checkerboardScatterMatrix_upscatter (θ₂ : ℝ) :
    checkerboardScatterMatrix θ₂ 0 1 = 0 := by
  simp [checkerboardScatterMatrix_def]

/-- Explicit entries of the two-group background scattering matrix. -/
theorem checkerboardScatterMatrix_entries (θ₂ : ℝ) :
    checkerboardScatterMatrix θ₂ 0 0 = 1 - θ₂ ∧
      checkerboardScatterMatrix θ₂ 1 0 = θ₂ ∧
      checkerboardScatterMatrix θ₂ 0 1 = 0 ∧
      checkerboardScatterMatrix θ₂ 1 1 = 1 := by
  simp [checkerboardScatterMatrix_def]

/-- Every entry of `checkerboardScatterMatrix cfg.theta2` is nonnegative on $\Theta$. -/
theorem checkerboardScatterMatrix_nonneg (cfg : CheckerboardConfig) (g' g : Fin 2) :
    0 ≤ checkerboardScatterMatrix cfg.theta2 g' g := by
  have h1 := cfg.theta2_mem.1
  have h2 := cfg.theta2_mem.2
  fin_cases g' <;> fin_cases g <;> simp [checkerboardScatterMatrix_def] <;> linarith

/-- Pure-scatterer column-sum conservation ($\sigma_a = 0$, $\sigma_t = 1$): both group columns of
`checkerboardScatterMatrix θ₂` sum to $1$. -/
theorem checkerboardScatterMatrix_colSum (θ₂ : ℝ) (g : Fin 2) :
    ∑ g' : Fin 2, checkerboardScatterMatrix θ₂ g' g = 1 := by
  fin_cases g <;> simp [Fin.sum_univ_two, checkerboardScatterMatrix_def]

/-- Absorber occlusion total cross section in group $g \in \mathrm{Fin}\ 2$: $\sigma_t = \theta_1$
(independent of energy group) with zero scattering cross section. -/
@[nolint defsWithUnderscore]
def absorberTotalXS (cfg : CheckerboardConfig) (_g : Fin 2) : ℝ := cfg.theta1

/-- Positivity of the absorber total cross section in each energy group. -/
theorem absorberTotalXS_pos (cfg : CheckerboardConfig) (g : Fin 2) :
    0 < absorberTotalXS cfg g := cfg.theta1_pos

end CheckerboardModel

/-! ### 2. Full-Order Discretization Scale & POD Truncation Rank -/

section DiscretizationScale

/-- Number of discrete angular directions $N_\Omega = 1{,}024$. -/
@[nolint defsWithUnderscore]
def checkerboardNumAngles : ℕ := 1024

/-- Number of spatial Discontinuous Galerkin degrees of freedom $N_x = 19{,}600$. -/
@[nolint defsWithUnderscore]
def checkerboardSpatialDofs : ℕ := 19600

/-- Number of energy groups $G = 2$. -/
@[nolint defsWithUnderscore]
def checkerboardNumGroups : ℕ := 2

/-- Total full-order angular flux unknowns $N_\Omega \times N_x \times G$. -/
@[nolint defsWithUnderscore]
def checkerboardAngularUnknowns : ℕ :=
  checkerboardNumAngles * checkerboardSpatialDofs * checkerboardNumGroups

/-- Verification that the full-order checkerboard discretization has
$40{,}140{,}800 > 4 \times 10^7$ angular unknowns. -/
theorem checkerboardAngularUnknowns_eq :
    checkerboardAngularUnknowns = 40140800 ∧ 40000000 < checkerboardAngularUnknowns := by
  norm_num [checkerboardAngularUnknowns, checkerboardNumAngles, checkerboardSpatialDofs,
    checkerboardNumGroups]

/-- POD truncation rank $r = 5$ used for the checkerboard reduced model. -/
@[nolint defsWithUnderscore]
def checkerboardPodRank : ℕ := 5

end DiscretizationScale

/-! ### 3. Multi-Cell, Multi-Angle, Two-Group Model & Rank-Reduced End-to-End Witness -/

section MultiCellEndToEnd

/-
Indexing of the 2-angle, 2-cell, 2-group upwind discrete-ordinates transport model:
- Angular space `Fin 8`: index `p = 4 * c + 2 * g + a` where
  - `c = p / 4 ∈ {0, 1}` is the spatial cell (`0` = upstream pure scatterer with `σ_a = 0, σ_t = 1`;
    `1` = downstream pure absorber occlusion with `σ_s = 0, σ_t = θ₁`),
  - `g = (p % 4) / 2 ∈ {0, 1}` is the energy group (`0` = fast, `1` = thermal),
  - `a = p % 2 ∈ {0, 1}` is the discrete ordinate direction (with streaming rate `τ_0 = 2`,
    `τ_1 = 3` and equal quadrature weights `1 / 2`).
- Scalar-flux moment space `Fin 4`: index `q = 2 * c + g` (`c = q / 2`, `g = q % 2`).
Notice `p < p'` whenever `c = 0` and `c' = 1`, so downstream cell-by-cell transport from cell `0`
to cell `1` within the same `(a, g)` is strictly lower triangular (`p' = p + 4 > p`) and has zero
cross-energy-group entries!
-/

/-- Streaming rate $\tau_a > 0$ of discrete angle $a \in \{0, 1\}$ (`τ_0 = 2`, `τ_1 = 3`). -/
@[nolint defsWithUnderscore]
def checkerboardAngleRate (p : Fin 8) : ℝ :=
  if p.1 % 2 = 0 then 2 else 3

/-- Upstream-to-downstream two-cell, two-angle, two-group loss matrix
$L(\theta_1) \in \mathbb{R}^{8 \times 8}$:
- On cell `0` (`p < 4`, pure scatterer with $\sigma_t = 1$), diagonal entry is $\tau_a + 1$.
- On cell `1` (`4 ≤ p`, pure absorber with $\sigma_t = \theta_1$), diagonal entry is
  $\tau_a + \theta_1$.
- Off-diagonal downwind streaming entry `(p, j)` equals $-\tau_a$ strictly when `p = j + 4`
  (transporting from cell `0` to cell `1` within the **same** discrete angle and energy group),
  and `0` otherwise. -/
@[nolint defsWithUnderscore]
def checkerboardLossMatrix (θ₁ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun p j ↦
    if p = j then
      checkerboardAngleRate p + (if p.1 < 4 then 1 else θ₁)
    else if p.1 = j.1 + 4 then
      -checkerboardAngleRate p
    else 0

/-- `checkerboardLossMatrix θ₁` is lower triangular (`L p j = 0` for `p < j`), enabling cell-by-cell
downstream `forwardSweep` inversion. -/
theorem checkerboardLossMatrix_isLowerTriangular (θ₁ : ℝ) :
    (checkerboardLossMatrix θ₁).IsLowerTriangular := by
  intro p j hpj
  have hpj_val : p.1 < j.1 := hpj
  have hne : p ≠ j := ne_of_lt hpj
  have hnot : p.1 ≠ j.1 + 4 := by omega
  simp [checkerboardLossMatrix, hne, hnot]

/-- Streaming and total-collision loss `checkerboardLossMatrix θ₁` never couples distinct energy
groups (`(p.1 % 4) / 2 ≠ (j.1 % 4) / 2 → L p j = 0`). -/
theorem checkerboardLossMatrix_no_cross_group (θ₁ : ℝ) (p j : Fin 8)
    (hgrp : (p.1 % 4) / 2 ≠ (j.1 % 4) / 2) :
    checkerboardLossMatrix θ₁ p j = 0 := by
  have hne : p ≠ j := fun h ↦ hgrp (by rw [h])
  have hnot : p.1 ≠ j.1 + 4 := by
    intro h4
    apply hgrp
    omega
  simp [checkerboardLossMatrix, hne, hnot]

/-- Diagonal entries of `checkerboardLossMatrix cfg.theta1` are strictly positive (`≥ 3 > 0`). -/
theorem checkerboardLossMatrix_diag_ne_zero (cfg : CheckerboardConfig) (p : Fin 8) :
    checkerboardLossMatrix cfg.theta1 p p ≠ 0 := by
  have ht1 : (7.5 : ℝ) ≤ cfg.theta1 := cfg.theta1_mem.1
  have hrate : (2 : ℝ) ≤ checkerboardAngleRate p := by
    simp only [checkerboardAngleRate]
    split_ifs <;> norm_num
  have hpos : 0 < checkerboardLossMatrix cfg.theta1 p p := by
    simp only [checkerboardLossMatrix, Matrix.of_apply, ↓reduceIte]
    split_ifs <;> linarith
  exact hpos.ne'

/-- Discrete-to-moment angular quadrature operator $D \in \mathbb{R}^{4 \times 8}$ averaging the
two discrete angles (`weight = 1 / 2`) in each `(cell, group)` slot `q = 2 * c + g`. -/
@[nolint defsWithUnderscore]
noncomputable def checkerboardDiscreteToMoment : Matrix (Fin 4) (Fin 8) ℝ :=
  Matrix.of fun q p ↦
    if q.1 = 2 * (p.1 / 4) + (p.1 % 4) / 2 then (1 / 2 : ℝ) else 0

/-- Moment-to-discrete isotropic broadcast operator $M \in \mathbb{R}^{8 \times 4}$ evaluating
each `(cell, group)` scalar moment identically along both discrete angles. -/
@[nolint defsWithUnderscore]
def checkerboardMomentToDiscrete : Matrix (Fin 8) (Fin 4) ℝ :=
  Matrix.of fun p q ↦
    if q.1 = 2 * (p.1 / 4) + (p.1 % 4) / 2 then 1 else 0

/-- Spatial-block-diagonal two-group scattering operator $S(\theta_2) \in \mathbb{R}^{4 \times 4}$:
- Cell `0` (`q < 2`, pure scatterer) carries `checkerboardScatterMatrix θ₂`.
- Cell `1` (`2 ≤ q`, pure absorber occlusion) has identically zero scattering (`σ_s = 0`). -/
@[nolint defsWithUnderscore]
def checkerboardCellScatterOp (θ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun q q' ↦
    if h : q.1 < 2 ∧ q'.1 < 2 then
      checkerboardScatterMatrix θ₂ ⟨q.1, h.1⟩ ⟨q'.1, h.2⟩
    else 0

/-- External fast-group source in upstream scatterer cell `0` (`g = 0, c = 0`, i.e., `p < 2`). -/
@[nolint defsWithUnderscore]
noncomputable def checkerboardExternalSource : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun p ↦ if p.1 < 2 then (1 : ℝ) else 0

/-- Physically faithful two-cell, two-angle, two-group discrete-ordinates checkerboard transport
system (`α = Fin 8`, `μ = Fin 4`, `card α ≠ card μ`) parameterized by `cfg : CheckerboardConfig`. -/
@[nolint defsWithUnderscore]
noncomputable def checkerboardTwoCellEqs (cfg : CheckerboardConfig) :
    DiscreteTransportEqs (Fin 8) (Fin 4) where
  lossOp := checkerboardLossMatrix cfg.theta1
  momentToDiscrete := checkerboardMomentToDiscrete
  scatterOp := checkerboardCellScatterOp cfg.theta2
  discreteToMoment := checkerboardDiscreteToMoment
  externalSource := checkerboardExternalSource
  lossOp_isUnit :=
    isUnit_of_isLowerTriangular_pos_diag _
      (checkerboardLossMatrix_isLowerTriangular cfg.theta1)
      (checkerboardLossMatrix_diag_ne_zero cfg)

private lemma checkerboardLossMatrix_inv_eq (cfg : CheckerboardConfig) :
    (checkerboardLossMatrix cfg.theta1)⁻¹ =
      Matrix.of fun p j : Fin 8 ↦
        let r := checkerboardAngleRate j
        if p = j then
          (r + (if j.1 < 4 then 1 else cfg.theta1))⁻¹
        else if p.1 = j.1 + 4 then
          r * ((r + 1) * (r + cfg.theta1))⁻¹
        else 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext p j
  have ht1 : (7.5 : ℝ) ≤ cfg.theta1 := cfg.theta1_mem.1
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eight]
  fin_cases p <;> fin_cases j <;>
    simp only [checkerboardLossMatrix, checkerboardAngleRate, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
      show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
      show (7 : Fin 8).1 = 7 from rfl] <;>
    norm_num <;>
    (try exact mul_inv_cancel₀ (by linarith)) <;>
    (field_simp [show (2 : ℝ) + cfg.theta1 ≠ 0 by linarith,
      show (3 : ℝ) + cfg.theta1 ≠ 0 by linarith]; ring)

private noncomputable def kCoeff0 : ℝ :=
  (1 / 2 : ℝ) * ((3 : ℝ)⁻¹ + (4 : ℝ)⁻¹)

private noncomputable def kCoeff1 (cfg : CheckerboardConfig) : ℝ :=
  (1 / 2 : ℝ) * (2 * (3 * (2 + cfg.theta1))⁻¹ + 3 * (4 * (3 + cfg.theta1))⁻¹)

private lemma checkerboardScatteringIterationOp_eq (cfg : CheckerboardConfig) :
    (checkerboardTwoCellEqs cfg).scatteringIterationOp =
      Matrix.of fun q q' : Fin 4 ↦
        if q = 0 ∧ q' = 0 then kCoeff0 * (1 - cfg.theta2)
        else if q = 1 ∧ q' = 0 then kCoeff0 * cfg.theta2
        else if q = 1 ∧ q' = 1 then kCoeff0
        else if q = 2 ∧ q' = 0 then kCoeff1 cfg * (1 - cfg.theta2)
        else if q = 3 ∧ q' = 0 then kCoeff1 cfg * cfg.theta2
        else if q = 3 ∧ q' = 1 then kCoeff1 cfg
        else 0 := by
  have hdlm : checkerboardDiscreteToMoment * (checkerboardLossMatrix cfg.theta1)⁻¹ *
      checkerboardMomentToDiscrete =
      Matrix.of fun q m : Fin 4 ↦
        if q = 0 ∧ m = 0 then kCoeff0
        else if q = 1 ∧ m = 1 then kCoeff0
        else if q = 2 ∧ m = 0 then kCoeff1 cfg
        else if q = 3 ∧ m = 1 then kCoeff1 cfg
        else if q = 2 ∧ m = 2 then
          (1 / 2 : ℝ) * ((2 + cfg.theta1)⁻¹ + (3 + cfg.theta1)⁻¹)
        else if q = 3 ∧ m = 3 then
          (1 / 2 : ℝ) * ((2 + cfg.theta1)⁻¹ + (3 + cfg.theta1)⁻¹)
        else 0 := by
    ext q m
    rw [checkerboardLossMatrix_inv_eq cfg]
    fin_cases q <;> fin_cases m <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_eight, Fin.isValue,
        checkerboardDiscreteToMoment, checkerboardMomentToDiscrete, checkerboardAngleRate,
        kCoeff0, kCoeff1, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
        show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
        show (7 : Fin 8).1 = 7 from rfl] <;>
      norm_num <;>
      ring
  ext q q'
  rw [DiscreteTransportEqs.scatteringIterationOp_def]
  change ((checkerboardDiscreteToMoment * (checkerboardLossMatrix cfg.theta1)⁻¹ *
      checkerboardMomentToDiscrete) * checkerboardCellScatterOp cfg.theta2) q q' = _
  rw [hdlm]
  fin_cases q <;> fin_cases q' <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue, checkerboardCellScatterOp,
      checkerboardScatterMatrix_def, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl] <;>
    norm_num

/-- For every configuration `cfg : CheckerboardConfig` in $\Theta = [7.5, 12.5] \times [0.5, 1.0]$,
the two-cell, two-angle, two-group checkerboard system satisfies subcritical scattering contraction
$\lVert K(\theta) \rVert_2 < 1$ and has a non-symmetric invertible eliminated operator
$A(\theta) \ne A(\theta)^T$. -/
theorem checkerboardTwoCellEqs_contractive (cfg : CheckerboardConfig) :
    ‖(checkerboardTwoCellEqs cfg).scatteringIterationOp‖ < 1 ∧
      IsUnit (checkerboardTwoCellEqs cfg).eliminatedMatrix ∧
      (checkerboardTwoCellEqs cfg).eliminatedMatrix ≠
        ((checkerboardTwoCellEqs cfg).eliminatedMatrix)ᵀ := by
  have ht1 : (7.5 : ℝ) ≤ cfg.theta1 := cfg.theta1_mem.1
  have ht2_lo : (0.5 : ℝ) ≤ cfg.theta2 := cfg.theta2_mem.1
  have ht2_hi : cfg.theta2 ≤ 1 := by linarith [cfg.theta2_mem.2]
  have hk0_val : kCoeff0 = 7 / 24 := by norm_num [kCoeff0]
  have hk1_nn : 0 ≤ kCoeff1 cfg := by
    simp only [kCoeff1]
    have h1 : 0 ≤ (3 * (2 + cfg.theta1))⁻¹ := inv_nonneg.mpr (by linarith)
    have h2 : 0 ≤ (4 * (3 + cfg.theta1))⁻¹ := inv_nonneg.mpr (by linarith)
    linarith
  have hk1_pos : 0 < kCoeff1 cfg := by
    simp only [kCoeff1]
    have h1 : 0 < (3 * (2 + cfg.theta1))⁻¹ := inv_pos.mpr (by linarith)
    have h2 : 0 < (4 * (3 + cfg.theta1))⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hk1_le : kCoeff1 cfg ≤ 1 / 10 := by
    simp only [kCoeff1]
    have h1 : (3 * (2 + cfg.theta1))⁻¹ ≤ (3 * (2 + 7.5 : ℝ))⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    have h2 : (4 * (3 + cfg.theta1))⁻¹ ≤ (4 * (3 + 7.5 : ℝ))⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    linarith
  have h_om_nn : 0 ≤ 1 - cfg.theta2 := by linarith
  have h_om_le : 1 - cfg.theta2 ≤ 1 := by linarith
  have hs1 : (kCoeff0 * (1 - cfg.theta2)) ^ 2 ≤ (7 / 24 : ℝ) ^ 2 := by
    rw [hk0_val]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hs2 : (kCoeff0 * cfg.theta2) ^ 2 ≤ (7 / 24 : ℝ) ^ 2 := by
    rw [hk0_val]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hs3 : (kCoeff1 cfg * (1 - cfg.theta2)) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    have hle : kCoeff1 cfg * (1 - cfg.theta2) ≤ 1 / 10 * 1 :=
      mul_le_mul hk1_le h_om_le h_om_nn (by norm_num)
    exact pow_le_pow_left₀ (mul_nonneg hk1_nn h_om_nn) (by linarith) 2
  have hs4 : (kCoeff1 cfg * cfg.theta2) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    have hle : kCoeff1 cfg * cfg.theta2 ≤ 1 / 10 * 1 :=
      mul_le_mul hk1_le ht2_hi cfg.theta2_pos.le (by norm_num)
    exact pow_le_pow_left₀ (mul_nonneg hk1_nn cfg.theta2_pos.le) (by linarith) 2
  have hs5 : kCoeff1 cfg ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hk1_nn hk1_le 2
  have hsum : ∑ i : Fin 4, ∑ j : Fin 4,
      (checkerboardTwoCellEqs cfg).scatteringIterationOp i j ^ 2 < 1 ^ 2 := by
    rw [checkerboardScatteringIterationOp_eq cfg]
    simp only [Fin.sum_univ_four, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte,
      show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, and_false, false_and]
    rw [hk0_val] at hs1 hs2 ⊢
    linarith [hs1, hs2, hs3, hs4, hs5]
  have hnorm : ‖(checkerboardTwoCellEqs cfg).scatteringIterationOp‖ < 1 :=
    (Matrix.l2_opNorm_le_sqrt_sum_sq_entries _).trans_lt ((Real.sqrt_lt' (by norm_num)).mpr hsum)
  have hunit : IsUnit (checkerboardTwoCellEqs cfg).eliminatedMatrix :=
    ((checkerboardTwoCellEqs cfg).isUnit_and_norm_inv_le_of_opNorm_lt_one hnorm).1
  have hnsym : (checkerboardTwoCellEqs cfg).eliminatedMatrix ≠
      ((checkerboardTwoCellEqs cfg).eliminatedMatrix)ᵀ := by
    intro heq
    have h31 := congrFun (congrFun heq 3) 1
    rw [DiscreteTransportEqs.eliminatedMatrix_eq_one_sub] at h31
    have hK31' : (checkerboardTwoCellEqs cfg).scatteringIterationOp 3 1 = kCoeff1 cfg := by
      rw [checkerboardScatteringIterationOp_eq cfg]
      simp
    have hK13' : (checkerboardTwoCellEqs cfg).scatteringIterationOp 1 3 = 0 := by
      rw [checkerboardScatteringIterationOp_eq cfg]
      simp
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Fin.isValue,
      show (3 : Fin 4) ≠ 1 by decide, show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte, zero_sub,
      hK31', hK13', neg_zero] at h31
    linarith
  exact ⟨hnorm, hunit, hnsym⟩

/-- Matrix-free Minimally Invasive POD $(r + 1)$-sweep assembly on the two-cell, two-angle,
two-group checkerboard system `checkerboardTwoCellEqs cfg`: both $A_r$ and $b_r$ are computed from
the $(r + 1)$ downstream `forwardSweep` evaluations in `miPodSweepFamily` without assembling
$L(\theta_1)^{-1}$. -/
theorem checkerboardTwoCellEqs_miPodSweepFamily {r : ℕ} (cfg : CheckerboardConfig)
    (U : Matrix (Fin 4) (Fin r) ℝ) :
    let sys := checkerboardTwoCellEqs cfg
    let wCol : Fin r → EuclideanSpace ℝ (Fin 4) := fun j ↦
      (WithLp.toLp 2 fun k ↦ U k j) -
        sys.discreteToMoment.toEuclideanLin (miPodSweepFamily sys U j.succ)
    let bVec : EuclideanSpace ℝ (Fin 4) :=
      sys.discreteToMoment.toEuclideanLin (miPodSweepFamily sys U 0)
    (∀ i j : Fin r, pgReducedMatrix sys.eliminatedMatrix U i j = ⟪wCol i, wCol j⟫_ℝ) ∧
      (∀ i : Fin r, (pgReducedRhs sys.eliminatedMatrix U sys.eliminatedRhs).ofLp i =
        ⟪wCol i, bVec⟫_ℝ) :=
  pgReducedMatrix_and_rhs_of_miPodSweepFamily (checkerboardTwoCellEqs cfg)
    (checkerboardLossMatrix_isLowerTriangular cfg.theta1)
    (checkerboardLossMatrix_diag_ne_zero cfg) U

/-- Explicit bijection `(a, g, c, _) ↔ 4 * c + 2 * g + a` between the structured $S_2$ /
2-group / 2-cell / 1-DOF DG index space `SnDgIdx 2 2 2 1` and `Fin 8`. -/
@[nolint defsWithUnderscore]
def checkerboardSnDgEquiv : SnDgIdx 2 2 2 1 ≃ Fin 8 where
  toFun p := ⟨4 * p.2.2.1.1 + 2 * p.2.1.1 + p.1.1, by omega⟩
  invFun p :=
    (⟨p.1 % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨(p.1 % 4) / 2, by omega⟩,
     ⟨p.1 / 4, by omega⟩,
     0)
  left_inv p := by
    rcases p with ⟨a, g, c, l⟩
    fin_cases a <;> fin_cases g <;> fin_cases c <;> fin_cases l <;> rfl
  right_inv p := by fin_cases p <;> rfl

/-- The structured `SnDgIdx 2 2 2 1` view of `checkerboardLossMatrix θ₁` is an
`IsDgBlockSweepOp (fun _ ↦ Equiv.refl _)` operator for any `cfg : CheckerboardConfig`. -/
theorem checkerboardSnDgLossMatrix_isDgBlockSweepOp (cfg : CheckerboardConfig) :
    IsDgBlockSweepOp (fun _ : Fin 2 ↦ Equiv.refl (Fin 2))
      ((checkerboardLossMatrix cfg.theta1).submatrix
        checkerboardSnDgEquiv checkerboardSnDgEquiv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' g g' c c' p p' hne
    have hfin : (checkerboardSnDgEquiv (a, g, c, p)).1 ≠
        (checkerboardSnDgEquiv (a', g', c', p')).1 := by
      simp only [checkerboardSnDgEquiv, Equiv.coe_fn_mk]
      rcases hne with h | h <;> intro heq <;> apply h <;> ext <;> omega
    have h4 : (checkerboardSnDgEquiv (a, g, c, p)).1 ≠
        (checkerboardSnDgEquiv (a', g', c', p')).1 + 4 := by
      simp only [checkerboardSnDgEquiv, Equiv.coe_fn_mk]
      rcases hne with h | h <;> intro heq <;> apply h <;> ext <;> omega
    simp [Matrix.submatrix_apply, checkerboardLossMatrix, Fin.ext_iff, hfin, h4]
  · intro a g s s' p p' hs
    have hlt : checkerboardSnDgEquiv (a, g, s, p) < checkerboardSnDgEquiv (a, g, s', p') := by
      simp only [checkerboardSnDgEquiv, Equiv.coe_fn_mk, Fin.lt_def]
      omega
    have hne : checkerboardSnDgEquiv (a, g, s, p) ≠ checkerboardSnDgEquiv (a, g, s', p') :=
      ne_of_lt hlt
    have h4 : (checkerboardSnDgEquiv (a, g, s, p)).1 ≠
        (checkerboardSnDgEquiv (a, g, s', p')).1 + 4 := by
      simp only [checkerboardSnDgEquiv, Equiv.coe_fn_mk]
      omega
    simp [Matrix.submatrix_apply, checkerboardLossMatrix, hne, h4]
  · intro a g c
    let blk : Matrix (Fin 1) (Fin 1) ℝ := dgCellBlock
      ((checkerboardLossMatrix cfg.theta1).submatrix
        checkerboardSnDgEquiv checkerboardSnDgEquiv) a g c
    have hdiag : blk 0 0 ≠ 0 := by
      change (checkerboardLossMatrix cfg.theta1) (checkerboardSnDgEquiv (a, g, c, 0))
        (checkerboardSnDgEquiv (a, g, c, 0)) ≠ 0
      exact checkerboardLossMatrix_diag_ne_zero cfg _
    exact isUnit_of_isLowerTriangular_pos_diag blk
      (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij)
      (fun i ↦ by fin_cases i; exact hdiag)

/-- Structured `SnDgIdx 2 2 2 1` presentation of `checkerboardTwoCellEqs cfg` reindexing the
8 angular-group-cell DOFs via `checkerboardSnDgEquiv`. -/
@[nolint defsWithUnderscore]
noncomputable def checkerboardSnDgEqs (cfg : CheckerboardConfig) :
    DiscreteTransportEqs (SnDgIdx 2 2 2 1) (Fin 4) where
  lossOp := (checkerboardLossMatrix cfg.theta1).submatrix
    checkerboardSnDgEquiv checkerboardSnDgEquiv
  momentToDiscrete := (checkerboardTwoCellEqs cfg).momentToDiscrete.submatrix
    checkerboardSnDgEquiv id
  scatterOp := (checkerboardTwoCellEqs cfg).scatterOp
  discreteToMoment := (checkerboardTwoCellEqs cfg).discreteToMoment.submatrix
    id checkerboardSnDgEquiv
  externalSource := WithLp.toLp 2 fun idx ↦
    (checkerboardTwoCellEqs cfg).externalSource.ofLp (checkerboardSnDgEquiv idx)
  lossOp_isUnit :=
    isUnit_of_isDgBlockSweepOp (checkerboardSnDgLossMatrix_isDgBlockSweepOp cfg)

private lemma checkerboardSnDgEqs_inv_submatrix (cfg : CheckerboardConfig) :
    (checkerboardSnDgEqs cfg).lossOp⁻¹ =
      (checkerboardTwoCellEqs cfg).lossOp⁻¹.submatrix
        checkerboardSnDgEquiv checkerboardSnDgEquiv := by
  refine Matrix.inv_eq_right_inv ?_
  ext p q
  change ∑ k : SnDgIdx 2 2 2 1,
      (checkerboardTwoCellEqs cfg).lossOp (checkerboardSnDgEquiv p) (checkerboardSnDgEquiv k) *
        (checkerboardTwoCellEqs cfg).lossOp⁻¹ (checkerboardSnDgEquiv k) (checkerboardSnDgEquiv q) =
    (1 : Matrix (SnDgIdx 2 2 2 1) (SnDgIdx 2 2 2 1) ℝ) p q
  rw [Equiv.sum_comp checkerboardSnDgEquiv fun k ↦
    (checkerboardTwoCellEqs cfg).lossOp (checkerboardSnDgEquiv p) k *
      (checkerboardTwoCellEqs cfg).lossOp⁻¹ k (checkerboardSnDgEquiv q)]
  have hdet : IsUnit (checkerboardTwoCellEqs cfg).lossOp.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (checkerboardTwoCellEqs cfg).lossOp_isUnit
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv _ hdet)
    (checkerboardSnDgEquiv p)) (checkerboardSnDgEquiv q)
  simpa [Matrix.mul_apply, Matrix.one_apply, checkerboardSnDgEquiv.apply_eq_iff_eq] using hmul

/-- Reindexing via `checkerboardSnDgEquiv` preserves the eliminated matrix $A(\theta)$ and
eliminated RHS $b(\theta)$ identically. -/
theorem checkerboardSnDgEqs_eliminatedMatrix_and_rhs (cfg : CheckerboardConfig) :
    (checkerboardSnDgEqs cfg).eliminatedMatrix = (checkerboardTwoCellEqs cfg).eliminatedMatrix ∧
      (checkerboardSnDgEqs cfg).eliminatedRhs = (checkerboardTwoCellEqs cfg).eliminatedRhs := by
  have hdm : (checkerboardSnDgEqs cfg).discreteToMoment * (checkerboardSnDgEqs cfg).lossOp⁻¹ =
      ((checkerboardTwoCellEqs cfg).discreteToMoment *
        (checkerboardTwoCellEqs cfg).lossOp⁻¹).submatrix id checkerboardSnDgEquiv := by
    ext q idx
    rw [checkerboardSnDgEqs_inv_submatrix]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, checkerboardSnDgEqs, id_eq]
    exact Equiv.sum_comp checkerboardSnDgEquiv fun k ↦
      (checkerboardTwoCellEqs cfg).discreteToMoment q k *
        (checkerboardTwoCellEqs cfg).lossOp⁻¹ k (checkerboardSnDgEquiv idx)
  constructor
  · ext i j
    rw [DiscreteTransportEqs.eliminatedMatrix_eq_one_sub,
      DiscreteTransportEqs.eliminatedMatrix_eq_one_sub,
      DiscreteTransportEqs.scatteringIterationOp_def,
      DiscreteTransportEqs.scatteringIterationOp_def]
    simp only [Matrix.sub_apply, Matrix.one_apply]
    congr 1
    have hms : (((checkerboardTwoCellEqs cfg).discreteToMoment *
        (checkerboardTwoCellEqs cfg).lossOp⁻¹).submatrix id checkerboardSnDgEquiv *
          (checkerboardSnDgEqs cfg).momentToDiscrete) =
        (checkerboardTwoCellEqs cfg).discreteToMoment *
          (checkerboardTwoCellEqs cfg).lossOp⁻¹ *
          (checkerboardTwoCellEqs cfg).momentToDiscrete := by
      ext q m
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, checkerboardSnDgEqs, id_eq]
      exact Equiv.sum_comp checkerboardSnDgEquiv fun k ↦
        ((checkerboardTwoCellEqs cfg).discreteToMoment *
            (checkerboardTwoCellEqs cfg).lossOp⁻¹) q k *
          (checkerboardTwoCellEqs cfg).momentToDiscrete k m
    rw [hdm, hms]; rfl
  · apply WithLp.ofLp_injective 2
    rw [DiscreteTransportEqs.eliminatedRhs_def, DiscreteTransportEqs.eliminatedRhs_def]
    ext i
    change (((checkerboardSnDgEqs cfg).discreteToMoment * (checkerboardSnDgEqs cfg).lossOp⁻¹) *ᵥ
        (checkerboardSnDgEqs cfg).externalSource.ofLp) i =
      (((checkerboardTwoCellEqs cfg).discreteToMoment *
        (checkerboardTwoCellEqs cfg).lossOp⁻¹) *ᵥ
        (checkerboardTwoCellEqs cfg).externalSource.ofLp) i
    rw [hdm]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, checkerboardSnDgEqs, id_eq]
    exact Equiv.sum_comp checkerboardSnDgEquiv fun k ↦
      ((checkerboardTwoCellEqs cfg).discreteToMoment *
          (checkerboardTwoCellEqs cfg).lossOp⁻¹) i k *
        (checkerboardTwoCellEqs cfg).externalSource.ofLp k

/-- $S_N$ / multigroup / DG block-sweep assembly (`dgSweep`) of $A_r$ and $b_r$ on
`checkerboardSnDgEqs cfg` (matching `checkerboardTwoCellEqs cfg` identically). -/
theorem checkerboardSnDgEqs_dgSweep_miPodSweepFamily {r : ℕ} (cfg : CheckerboardConfig)
    (U : Matrix (Fin 4) (Fin r) ℝ) :
    let sys := checkerboardSnDgEqs cfg
    let sweep := dgSweep (fun _ : Fin 2 ↦ Equiv.refl (Fin 2)) sys.lossOp
    let wCol : Fin r → EuclideanSpace ℝ (Fin 4) := fun j ↦
      (WithLp.toLp 2 fun k ↦ U k j) -
        sys.discreteToMoment.toEuclideanLin (miPodSweepFamilyWith sys sweep U j.succ)
    let bVec : EuclideanSpace ℝ (Fin 4) :=
      sys.discreteToMoment.toEuclideanLin (miPodSweepFamilyWith sys sweep U 0)
    (∀ i j : Fin r, pgReducedMatrix (checkerboardTwoCellEqs cfg).eliminatedMatrix U i j =
        ⟪wCol i, wCol j⟫_ℝ) ∧
      (∀ i : Fin r, (pgReducedRhs (checkerboardTwoCellEqs cfg).eliminatedMatrix U
          (checkerboardTwoCellEqs cfg).eliminatedRhs).ofLp i = ⟪wCol i, bVec⟫_ℝ) := by
  have heq := checkerboardSnDgEqs_eliminatedMatrix_and_rhs cfg
  simpa [heq.1, heq.2] using pgReducedMatrix_and_rhs_of_dgSweep
    (fun _ : Fin 2 ↦ Equiv.refl (Fin 2)) (checkerboardSnDgEqs cfg)
    (checkerboardSnDgLossMatrix_isDgBlockSweepOp cfg) U

/-- **Scheme-parametric joint intended-domain end-to-end witness for the OMMI-POD pipeline**:
Holds for **any** SPD-preserving, nodally-exact matrix-manifold interpolation operator
`scheme : SpdManifoldScheme 1` (`logEuclideanScheme`, `riemannianSpdScheme Aref`, etc.) on the
two-cell, two-angle, two-group checkerboard model (`α = Fin 8`, `μ = Fin 4`) over
$\Theta = [7.5, 12.5] \times [0.5, 1.0]$. -/
theorem checkerboardEndToEndWitness_withScheme (scheme : SpdManifoldScheme 1) :
    let cfg₀ : CheckerboardConfig := ⟨8, 0.5, by norm_num, by norm_num⟩
    let cfg₁ : CheckerboardConfig := ⟨12, 1.0, by norm_num, by norm_num⟩
    let cfgStar : CheckerboardConfig := ⟨10, 0.75, by norm_num, by norm_num⟩
    let params : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then cfg₀.toParam else cfg₁.toParam
    let sys : EuclideanSpace ℝ (Fin 2) → DiscreteTransportEqs (Fin 8) (Fin 4) :=
      fun θ ↦ checkerboardTwoCellEqs (CheckerboardConfig.ofVec θ)
    let snaps : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
      fun k ↦ (sys (params k)).eliminatedMatrix⁻¹.toEuclideanLin (sys (params k)).eliminatedRhs
    let X := ReducedOrder.snapshotMatrix snaps
    let hr : 1 ≤ min 4 (1 + 1) := by decide
    let U₁ : Matrix (Fin 4) (Fin 1) ℝ := podBasisMatrix X 1 hr
    let lib := buildTransportPgLibrary params sys U₁
    let K := RadialBasis.gaussianKernel 1 (E := EuclideanSpace ℝ (Fin 2))
    let wCol : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 4) := fun k j ↦
      (WithLp.toLp 2 fun m ↦ U₁ m j) -
        (sys (params k)).discreteToMoment.toEuclideanLin
          (miPodSweepFamily (sys (params k)) U₁ j.succ)
    let bVec : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun k ↦
      (sys (params k)).discreteToMoment.toEuclideanLin
        (miPodSweepFamily (sys (params k)) U₁ 0)
    cfg₀.toParam ∈ checkerboardParamSet ∧
      cfg₁.toParam ∈ checkerboardParamSet ∧
      cfgStar.toParam ∈ checkerboardParamSet ∧
      Function.Injective params ∧
      (∀ k : Fin 2, ∃ ψ : EuclideanSpace ℝ (Fin 8),
        (sys (params k)).SolvesDiscreteSystem ψ (snaps k)) ∧
      snaps 0 ≠ 0 ∧
      U₁.IsOrthonormalCols ∧
      ∑ k : Fin 2, ‖U₁.toEuclideanLin (U₁ᵀ.toEuclideanLin (snaps k)) - snaps k‖ ^ 2 =
        (1 - svdInfoRetained X 1) * ∑ k : Fin 2, ‖snaps k‖ ^ 2 ∧
      (∀ k : Fin 2,
        (∀ i j : Fin 1, lib.matrices k i j = ⟪wCol k i, wCol k j⟫_ℝ) ∧
        (∀ i : Fin 1, (lib.rhss k).ofLp i = ⟪wCol k i, bVec k⟫_ℝ)) ∧
      (∀ k : Fin 2, (lib.matrices k).PosDef) ∧
      (rbfGramMatrix K params).PosDef ∧
      (∀ k : Fin 2, ommiMatrixInterpWith scheme K lib (params k) = lib.matrices k ∧
        ommiRhsInterp K lib (params k) = lib.rhss k) ∧
      (ommiMatrixInterpWith scheme K lib cfgStar.toParam).PosDef ∧
      (ommiMatrixInterpWith scheme K lib cfgStar.toParam).toEuclideanLin
        (ommiOnlineSolveWith scheme K lib cfgStar.toParam) =
        ommiRhsInterp K lib cfgStar.toParam := by
  intro cfg₀ cfg₁ cfgStar params sys snaps X hr U₁ lib K wCol bVec
  have hinj : Function.Injective params := by
    intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hab
    fin_cases a <;> fin_cases b
    · rfl
    · simp [params, cfg₀, cfg₁, CheckerboardConfig.toParam] at h0
    · simp [params, cfg₀, cfg₁, CheckerboardConfig.toParam] at h0
    · rfl
  have hK_all : ∀ θ : EuclideanSpace ℝ (Fin 2), ‖(sys θ).scatteringIterationOp‖ < 1 :=
    fun θ ↦ (checkerboardTwoCellEqs_contractive (CheckerboardConfig.ofVec θ)).1
  have hA_all : ∀ θ : EuclideanSpace ℝ (Fin 2), IsUnit (sys θ).eliminatedMatrix :=
    fun θ ↦ (checkerboardTwoCellEqs_contractive (CheckerboardConfig.ofVec θ)).2.1
  have hsol : ∀ k : Fin 2,
      ∃ ψ : EuclideanSpace ℝ (Fin 8), (sys (params k)).SolvesDiscreteSystem ψ (snaps k) := by
    intro k
    rw [← (sys (params k)).gmres_equiv_system]
    have hdet : IsUnit (sys (params k)).eliminatedMatrix.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hA_all (params k))
    apply WithLp.ofLp_injective 2
    change (sys (params k)).eliminatedMatrix *ᵥ
        ((sys (params k)).eliminatedMatrix⁻¹ *ᵥ (sys (params k)).eliminatedRhs.ofLp) =
      (sys (params k)).eliminatedRhs.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsnap0_ne : snaps 0 ≠ 0 := by
    intro h0
    have hsys0 : sys (params 0) = checkerboardTwoCellEqs cfg₀ := by
      simp [sys, params, CheckerboardConfig.ofVec_toParam]
    obtain ⟨ψ, hsol0⟩ := hsol 0
    rw [h0] at hsol0
    have hb0 : ((sys (params 0)).eliminatedRhs).ofLp 0 ≠ 0 := by
      rw [hsys0, DiscreteTransportEqs.eliminatedRhs_def]
      change ((checkerboardDiscreteToMoment * (checkerboardLossMatrix cfg₀.theta1)⁻¹) *ᵥ
        checkerboardExternalSource.ofLp) 0 ≠ 0
      rw [checkerboardLossMatrix_inv_eq cfg₀]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_eight, Fin.isValue,
        checkerboardDiscreteToMoment, checkerboardExternalSource, checkerboardAngleRate,
        WithLp.ofLp_toLp, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
        show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
        show (7 : Fin 8).1 = 7 from rfl, cfg₀]
      norm_num
    have hgmres := ((sys (params 0)).gmres_equiv_system 0).mpr ⟨ψ, hsol0⟩
    rw [map_zero] at hgmres
    exact hb0 (by simp [← hgmres])
  have hsnaps_ex : ∃ k : Fin 2, snaps k ≠ 0 := ⟨0, hsnap0_ne⟩
  have hU₁ : U₁.IsOrthonormalCols := podBasisMatrix_isOrthonormalCols X 1 hr
  have hpod_res := sum_norm_podBasis_proj_sub_sq hsnaps_ex 1 hr
  have hsweep : ∀ k : Fin 2,
      (∀ i j : Fin 1, lib.matrices k i j = ⟪wCol k i, wCol k j⟫_ℝ) ∧
      (∀ i : Fin 1, (lib.rhss k).ofLp i = ⟪wCol k i, bVec k⟫_ℝ) := fun k ↦ by
    simpa [lib, buildTransportPgLibrary_def, buildPgReducedLibrary_matrices,
      buildPgReducedLibrary_rhss, sys, wCol, bVec] using
      checkerboardTwoCellEqs_miPodSweepFamily (CheckerboardConfig.ofVec (params k)) U₁
  have hlib_pd : ∀ k : Fin 2, (lib.matrices k).PosDef :=
    buildTransportPgLibrary_posDef params sys (fun k ↦ hK_all (params k)) hU₁
  have hG : (rbfGramMatrix K params).PosDef :=
    rbfGramMatrix_posDef (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (t := 1) one_pos)
      hinj
  have hGlib : (rbfGramMatrix K lib.params).PosDef := by
    simpa [lib, buildTransportPgLibrary_def] using hG
  have hnodes : ∀ k : Fin 2, ommiMatrixInterpWith scheme K lib (params k) = lib.matrices k ∧
      ommiRhsInterp K lib (params k) = lib.rhss k := fun k ↦ by
    have hk : lib.params k = params k := by simp [lib, buildTransportPgLibrary_def]
    refine ⟨?_, ?_⟩
    · simpa [hk] using ommiMatrixInterpWith_apply_node scheme K lib hGlib k (hlib_pd k)
    · simpa [hk] using ommiRhsInterp_apply_node K lib hGlib k
  exact ⟨cfg₀.toParam_mem, cfg₁.toParam_mem, cfgStar.toParam_mem, hinj, hsol, hsnap0_ne, hU₁,
    hpod_res, hsweep, hlib_pd, hG, hnodes,
    ommiMatrixInterpWith_posDef scheme hlib_pd cfgStar.toParam,
    (ommiOnlineSolveWith_spec scheme hlib_pd cfgStar.toParam).1⟩

/-- **Joint intended-domain end-to-end witness for the complete OMMI-POD pipeline**
(`logEuclideanScheme 1` specialization). -/
theorem checkerboardEndToEndWitness :
    let cfg₀ : CheckerboardConfig := ⟨8, 0.5, by norm_num, by norm_num⟩
    let cfg₁ : CheckerboardConfig := ⟨12, 1.0, by norm_num, by norm_num⟩
    let cfgStar : CheckerboardConfig := ⟨10, 0.75, by norm_num, by norm_num⟩
    let params : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then cfg₀.toParam else cfg₁.toParam
    let sys : EuclideanSpace ℝ (Fin 2) → DiscreteTransportEqs (Fin 8) (Fin 4) :=
      fun θ ↦ checkerboardTwoCellEqs (CheckerboardConfig.ofVec θ)
    let snaps : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
      fun k ↦ (sys (params k)).eliminatedMatrix⁻¹.toEuclideanLin (sys (params k)).eliminatedRhs
    let X := ReducedOrder.snapshotMatrix snaps
    let hr : 1 ≤ min 4 (1 + 1) := by decide
    let U₁ : Matrix (Fin 4) (Fin 1) ℝ := podBasisMatrix X 1 hr
    let lib := buildTransportPgLibrary params sys U₁
    let K := RadialBasis.gaussianKernel 1 (E := EuclideanSpace ℝ (Fin 2))
    let wCol : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 4) := fun k j ↦
      (WithLp.toLp 2 fun m ↦ U₁ m j) -
        (sys (params k)).discreteToMoment.toEuclideanLin
          (miPodSweepFamily (sys (params k)) U₁ j.succ)
    let bVec : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun k ↦
      (sys (params k)).discreteToMoment.toEuclideanLin
        (miPodSweepFamily (sys (params k)) U₁ 0)
    cfg₀.toParam ∈ checkerboardParamSet ∧
      cfg₁.toParam ∈ checkerboardParamSet ∧
      cfgStar.toParam ∈ checkerboardParamSet ∧
      Function.Injective params ∧
      (∀ k : Fin 2, ∃ ψ : EuclideanSpace ℝ (Fin 8),
        (sys (params k)).SolvesDiscreteSystem ψ (snaps k)) ∧
      snaps 0 ≠ 0 ∧
      U₁.IsOrthonormalCols ∧
      ∑ k : Fin 2, ‖U₁.toEuclideanLin (U₁ᵀ.toEuclideanLin (snaps k)) - snaps k‖ ^ 2 =
        (1 - svdInfoRetained X 1) * ∑ k : Fin 2, ‖snaps k‖ ^ 2 ∧
      (∀ k : Fin 2,
        (∀ i j : Fin 1, lib.matrices k i j = ⟪wCol k i, wCol k j⟫_ℝ) ∧
        (∀ i : Fin 1, (lib.rhss k).ofLp i = ⟪wCol k i, bVec k⟫_ℝ)) ∧
      (∀ k : Fin 2, (lib.matrices k).PosDef) ∧
      (rbfGramMatrix K params).PosDef ∧
      (∀ k : Fin 2, ommiMatrixInterp K lib (params k) = lib.matrices k ∧
        ommiRhsInterp K lib (params k) = lib.rhss k) ∧
      (ommiMatrixInterp K lib cfgStar.toParam).PosDef ∧
      (ommiMatrixInterp K lib cfgStar.toParam).toEuclideanLin
        (ommiOnlineSolve K lib cfgStar.toParam) = ommiRhsInterp K lib cfgStar.toParam := by
  intro cfg₀ cfg₁ cfgStar params sys snaps X hr U₁ lib K wCol bVec
  have hw := checkerboardEndToEndWitness_withScheme (logEuclideanScheme 1)
  have hmat_eq : ∀ θ, ommiMatrixInterpWith (logEuclideanScheme 1) K lib θ =
      ommiMatrixInterp K lib θ := fun θ ↦ by
    rw [ommiMatrixInterpWith_def, ommiMatrixInterp_def]
    rfl
  have hsolve_eq : ommiOnlineSolveWith (logEuclideanScheme 1) K lib cfgStar.toParam =
      ommiOnlineSolve K lib cfgStar.toParam := by
    rw [ommiOnlineSolveWith_def, ommiOnlineSolve_def, hmat_eq]
  rcases hw with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun k ↦ ⟨(hmat_eq (params k)).symm.trans (h12 k).1, (h12 k).2⟩, ?_, ?_⟩
  · rwa [← hmat_eq]
  · rwa [← hmat_eq, ← hsolve_eq]

/-- **Affine-invariant Riemannian tangent-space witness** on the checkerboard benchmark using
sample basepoint $A_{\mathrm{ref}} = A_{r,0}$ (`riemannianSpdScheme (lib.matrices 0) h0`). -/
theorem checkerboardEndToEndWitness_riemannian :
    let K := RadialBasis.gaussianKernel 1 (E := EuclideanSpace ℝ (Fin 2))
    let sys : EuclideanSpace ℝ (Fin 2) → DiscreteTransportEqs (Fin 8) (Fin 4) :=
      fun θ ↦ checkerboardTwoCellEqs (CheckerboardConfig.ofVec θ)
    let params : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then (⟨8, 0.5, by norm_num, by norm_num⟩ : CheckerboardConfig).toParam
        else (⟨12, 1.0, by norm_num, by norm_num⟩ : CheckerboardConfig).toParam
    let θStar := (⟨10, 0.75, by norm_num, by norm_num⟩ : CheckerboardConfig).toParam
    let snaps : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
      fun k ↦ (sys (params k)).eliminatedMatrix⁻¹.toEuclideanLin (sys (params k)).eliminatedRhs
    let lib := buildTransportPgLibrary params sys
      (podBasisMatrix (ReducedOrder.snapshotMatrix snaps) 1 (by decide))
    ∃ (h0 : (lib.matrices 0).PosDef),
      let scheme := riemannianSpdScheme (lib.matrices 0) h0
      (∀ k : Fin 2, ommiMatrixInterpWith scheme K lib (params k) = lib.matrices k ∧
        ommiRhsInterp K lib (params k) = lib.rhss k) ∧
      (ommiMatrixInterpWith scheme K lib θStar).PosDef ∧
      (ommiMatrixInterpWith scheme K lib θStar).toEuclideanLin
        (ommiOnlineSolveWith scheme K lib θStar) = ommiRhsInterp K lib θStar := by
  intro K sys params θStar snaps lib
  have hK_all : ∀ θ : EuclideanSpace ℝ (Fin 2), ‖(sys θ).scatteringIterationOp‖ < 1 :=
    fun θ ↦ (checkerboardTwoCellEqs_contractive (CheckerboardConfig.ofVec θ)).1
  have h0 : (lib.matrices 0).PosDef :=
    buildTransportPgLibrary_posDef params sys (fun k ↦ hK_all (params k))
      (podBasisMatrix_isOrthonormalCols (ReducedOrder.snapshotMatrix snaps) 1 (by decide)) 0
  have hw := checkerboardEndToEndWitness_withScheme (riemannianSpdScheme (lib.matrices 0) h0)
  exact ⟨h0, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end MultiCellEndToEnd

end Papers.arxiv_2512_13963
