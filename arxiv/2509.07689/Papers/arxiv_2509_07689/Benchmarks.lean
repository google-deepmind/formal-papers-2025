module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Moujaes, Dmitri Kuzmin, and Christian Bäumer, "Realizability-preserving monolithic convex
limiting in continuous Galerkin discretizations of the M1 model of radiative transfer",
arXiv:2509.07689v1, https://arxiv.org/abs/2509.07689. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2509_07689.MonolithicConvexLimiting

/-!
# CFL Time-Step Selection and Benchmark Realizability Properties

This module formalizes Section 5 (lines 841–1107) of `arXiv:2509.07689v1`,
proving that the global CFL time-step formula (Eq. (41)) satisfies the local CFL
restriction (Eq. (25)) at every mesh node, and verifying that all initial states, material
coefficients, and isotropic/anisotropic particle sources of the four numerical benchmarks
(line source, flash test, homogeneous disk, and lattice problem) satisfy the paper's
realizability assumptions (`realizableSet 2`, `closedRealizableSet 2`, and
`frontier (realizableSet 2)`).

## Main declarations

- **Global CFL time-step formula (Eq. (41))**:
  `Papers.arxiv_2509_07689.cflTimeStep`,
  `Papers.arxiv_2509_07689.cflTimeStep_nonneg`,
  `Papers.arxiv_2509_07689.cflTimeStep_pos`,
  `Papers.arxiv_2509_07689.cflTimeStep_satisfies_localCFL`.
- **Section 5.1 Line source**:
  `Papers.arxiv_2509_07689.lineSourceInitCond`,
  `Papers.arxiv_2509_07689.lineSourceInitCond_mem_realizableSet`.
- **Section 5.2 Flash test**:
  `Papers.arxiv_2509_07689.flashTestDisk`,
  `Papers.arxiv_2509_07689.flashTestInitCond`,
  `Papers.arxiv_2509_07689.flashTestInitCond_mem_realizableSet`.
- **Section 5.3 Homogeneous disk**:
  `Papers.arxiv_2509_07689.unitDisk2D`,
  `Papers.arxiv_2509_07689.homogDiskSigmaA`,
  `Papers.arxiv_2509_07689.homogDiskSource`,
  `Papers.arxiv_2509_07689.homogDiskInitCond`,
  `Papers.arxiv_2509_07689.homogDiskInitCond_mem_realizableSet`,
  `Papers.arxiv_2509_07689.homogDiskSource_mem_closedRealizableSet`.
- **Section 5.4 Lattice problem (Eqs. (44)–(47))**:
  `Papers.arxiv_2509_07689.latticeAbsorbingRegion`,
  `Papers.arxiv_2509_07689.latticeSigmaA`,
  `Papers.arxiv_2509_07689.latticeSigmaS`,
  `Papers.arxiv_2509_07689.latticeIsoSource`,
  `Papers.arxiv_2509_07689.latticeAnisoSource`,
  `Papers.arxiv_2509_07689.latticeInitCond`,
  `Papers.arxiv_2509_07689.mclSteadyResidualNode`,
  `Papers.arxiv_2509_07689.latticeInitCond_mem_realizableSet`,
  `Papers.arxiv_2509_07689.latticeIsoSource_mem_closedRealizableSet`,
  `Papers.arxiv_2509_07689.latticeAnisoSource_mem_closedRealizableSet`,
  `Papers.arxiv_2509_07689.latticeAnisoSource_mem_frontier_of_mem_square`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.07689v1`), Section 5:
- Global CFL time-step formula Eq. (41) (lines 845–850): `cflTimeStep`,
  `cflTimeStep_satisfies_localCFL`.
- Section 5.1 Line source initial condition (lines 866–869): `lineSourceInitCond`,
  `lineSourceInitCond_mem_realizableSet`.
- Section 5.2 Flash test disk & initial condition (lines 894–902): `flashTestDisk`,
  `flashTestInitCond`, `flashTestInitCond_mem_realizableSet`.
- Section 5.3 Homogeneous disk parameters & initial condition (lines 943–954): `unitDisk2D`,
  `homogDiskSigmaA`, `homogDiskSource`, `homogDiskInitCond`,
  `homogDiskInitCond_mem_realizableSet`, `homogDiskSource_mem_closedRealizableSet`.
- Section 5.4 Lattice problem absorbing region Eq. (44), isotropic/anisotropic sources
  Eqs. (45)–(46), initial condition Eq. (47), and steady-state residual `r_i` (lines 986–1046):
  `latticeAbsorbingRegion`, `latticeIsoSource`, `latticeAnisoSource`, `latticeInitCond`,
  `mclSteadyResidualNode`, `latticeAnisoSource_mem_frontier_of_mem_square`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_07689

/-! ### 1. Global CFL Time-Step Selection (Eq. (41)) -/

section CFLTimeStep

variable {I : Type*} {d : ℕ}

/-- Global CFL time step `\Delta t = \frac{\mathrm{CFL}}{\max_i \frac{2}{m_i} \sum_{j \in
\mathcal{N}_i^*} d_{ij}}`
(Eq. (41), lines 845–848). -/
@[nolint defsWithUnderscore]
def cflTimeStep [Fintype I] [Nonempty I] (cfl : ℝ) (φ : I → Vec d → ℝ)
    (m_op : I → ℝ) (d_op : I → I → ℝ) : ℝ :=
  cfl / (Finset.univ.sup' ⟨Classical.arbitrary I, Finset.mem_univ _⟩ fun i : I ↦
    (2 / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j)

/-- Definitional unfolding of `cflTimeStep`. -/
theorem cflTimeStep_def [Fintype I] [Nonempty I] (cfl : ℝ) (φ : I → Vec d → ℝ)
    (m_op : I → ℝ) (d_op : I → I → ℝ) :
    cflTimeStep cfl φ m_op d_op =
      cfl / (Finset.univ.sup' ⟨Classical.arbitrary I, Finset.mem_univ _⟩ fun i : I ↦
        (2 / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j) := by
  rfl

/-- Nonnegativity of `cflTimeStep` for `0 ≤ cfl` and nonnegative nodal CFL rates. -/
theorem cflTimeStep_nonneg [Fintype I] [Nonempty I] {cfl : ℝ} (hcfl : 0 ≤ cfl)
    (φ : I → Vec d → ℝ) {m_op : I → ℝ} (hm : ∀ i, 0 < m_op i)
    {d_op : I → I → ℝ} (hd : ∀ i j, j ∈ strictStencil φ i → 0 ≤ d_op i j) :
    0 ≤ cflTimeStep cfl φ m_op d_op := by
  classical
  rw [cflTimeStep]
  refine div_nonneg hcfl ?_
  let i₀ : I := Classical.arbitrary I
  have h0 : 0 ≤ (2 / m_op i₀) * ∑ j ∈ strictStencil φ i₀, d_op i₀ j :=
    mul_nonneg (div_nonneg (by norm_num) (hm i₀).le) (Finset.sum_nonneg fun j hj ↦ hd i₀ j hj)
  exact h0.trans (Finset.le_sup' (fun i : I ↦ (2 / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j)
    (Finset.mem_univ i₀))

/-- Strict positivity of `cflTimeStep` when `0 < cfl` and at least one node has positive
off-diagonal viscosity sum. -/
theorem cflTimeStep_pos [Fintype I] [Nonempty I] {cfl : ℝ} (hcfl : 0 < cfl)
    (φ : I → Vec d → ℝ) {m_op : I → ℝ} (hm : ∀ i, 0 < m_op i)
    {d_op : I → I → ℝ}
    (hex : ∃ i₀ : I, 0 < ∑ j ∈ strictStencil φ i₀, d_op i₀ j) :
    0 < cflTimeStep cfl φ m_op d_op := by
  classical
  obtain ⟨i₀, hi₀⟩ := hex
  rw [cflTimeStep]
  refine div_pos hcfl ?_
  have h0 : 0 < (2 / m_op i₀) * ∑ j ∈ strictStencil φ i₀, d_op i₀ j :=
    mul_pos (div_pos (by norm_num) (hm i₀)) hi₀
  exact lt_of_lt_of_le h0
    (Finset.le_sup' (fun i : I ↦ (2 / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j)
      (Finset.mem_univ i₀))

/-- **Global-to-local CFL guarantee (lines 849–850)**:
setting `\Delta t` via Eq. (41) with `0 ≤ \mathrm{CFL} ≤ 1` ensures the local
CFL condition (Eq. (25)), `\frac{2 \Delta t}{m_i} \sum_{j \in \mathcal{N}_i^*} d_{ij} \le 1`,
at every node `i : I`. -/
theorem cflTimeStep_satisfies_localCFL [Fintype I] [Nonempty I] {cfl : ℝ} (hcfl0 : 0 ≤ cfl)
    (hcfl1 : cfl ≤ 1)
    (φ : I → Vec d → ℝ) {m_op : I → ℝ} (hm : ∀ i, 0 < m_op i)
    {d_op : I → I → ℝ}
    (hex : ∃ i₀ : I, 0 < ∑ j ∈ strictStencil φ i₀, d_op i₀ j) (i : I) :
    (2 * cflTimeStep cfl φ m_op d_op / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j ≤ 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hex
  set M : ℝ := Finset.univ.sup' ⟨Classical.arbitrary I, Finset.mem_univ _⟩ fun k : I ↦
    (2 / m_op k) * ∑ j ∈ strictStencil φ k, d_op k j
  have hM_pos : 0 < M := by
    have h0 : 0 < (2 / m_op i₀) * ∑ j ∈ strictStencil φ i₀, d_op i₀ j :=
      mul_pos (div_pos (by norm_num) (hm i₀)) hi₀
    exact lt_of_lt_of_le h0
      (Finset.le_sup' (fun k : I ↦ (2 / m_op k) * ∑ j ∈ strictStencil φ k, d_op k j)
        (Finset.mem_univ i₀))
  have hi_le : (2 / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j ≤ M :=
    Finset.le_sup' (fun k : I ↦ (2 / m_op k) * ∑ j ∈ strictStencil φ k, d_op k j)
      (Finset.mem_univ i)
  have heq : (2 * (cfl / M) / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j =
      (cfl / M) * ((2 / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j) := by
    ring
  rw [cflTimeStep, heq]
  calc (cfl / M) * ((2 / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j)
      ≤ (cfl / M) * M := mul_le_mul_of_nonneg_left hi_le (div_nonneg hcfl0 hM_pos.le)
    _ = cfl := div_mul_cancel₀ cfl hM_pos.ne'
    _ ≤ 1 := hcfl1

end CFLTimeStep

/-! ### 2. Numerical Benchmark Initial Conditions and Material Parameters (Section 5) -/

section BenchmarkSetups

/-- Section 5.1 Line source initial condition (lines 866–869):
`\psi^{(0)}(0, x, y) = \max(\exp(-10 (x^2 + y^2)/\theta^2), 10^{-4})`, `\boldsymbol{\psi}^{(1)}(0,
x, y) = 0`. -/
@[nolint defsWithUnderscore]
def lineSourceInitCond (θ x y : ℝ) : State 2 :=
  (max (Real.exp (-10 * (x ^ 2 + y ^ 2) / θ ^ 2)) ((10 : ℝ) ^ (-4 : ℤ)), 0)

/-- Definitional unfolding of `lineSourceInitCond`. -/
theorem lineSourceInitCond_def (θ x y : ℝ) :
    lineSourceInitCond θ x y =
      (max (Real.exp (-10 * (x ^ 2 + y ^ 2) / θ ^ 2)) ((10 : ℝ) ^ (-4 : ℤ)), 0) := by
  rfl

/-- The line source initial state belongs to `realizableSet 2` everywhere. -/
theorem lineSourceInitCond_mem_realizableSet (θ x y : ℝ) :
    lineSourceInitCond θ x y ∈ realizableSet 2 := by
  rw [mem_realizableSet, lineSourceInitCond]
  have hfloor : (0 : ℝ) < (10 : ℝ) ^ (-4 : ℤ) := by positivity
  refine ⟨lt_of_lt_of_le hfloor (le_max_right _ _), ?_⟩
  simp only [norm_zero]
  exact lt_of_lt_of_le hfloor (le_max_right _ _)

/-- Section 5.2 Flash test initial mass disk `\mathcal{D}_{1/2} = \{(x, y) : \sqrt{x^2 + y^2} \le
1/2\}`
(line 894). -/
@[nolint defsWithUnderscore]
def flashTestDisk : Set (ℝ × ℝ) :=
  {p | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ 1 / 2}

/-- Definitional unfolding of `flashTestDisk`. -/
theorem flashTestDisk_def :
    flashTestDisk = {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ 1 / 2} := by
  rfl

/-- Section 5.2 Flash test initial condition (lines 897–900). -/
@[nolint defsWithUnderscore]
def flashTestInitCond (x y : ℝ) : State 2 :=
  if Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 / 2 then
    (1, WithLp.toLp 2 ![0.9, 0])
  else
    ((10 : ℝ) ^ (-10 : ℤ), 0)

/-- Definitional unfolding of `flashTestInitCond`. -/
theorem flashTestInitCond_def (x y : ℝ) :
    flashTestInitCond x y =
      if Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 / 2 then
        (1, WithLp.toLp 2 ![0.9, 0])
      else
        ((10 : ℝ) ^ (-10 : ℤ), 0) := by
  rfl

/-- The flash test initial state belongs to `realizableSet 2` everywhere (`f = 0.9 < 1` on
`\mathcal{D}_{1/2}` and `f = 0 < 1` outside). -/
theorem flashTestInitCond_mem_realizableSet (x y : ℝ) :
    flashTestInitCond x y ∈ realizableSet 2 := by
  rw [mem_realizableSet, flashTestInitCond]
  split_ifs with hmem
  · refine ⟨zero_lt_one, ?_⟩
    have hsq : ‖(WithLp.toLp 2 ![0.9, 0] : Vec 2)‖ ^ 2 < 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0.9, 0] : Vec 2)]
  · have hfloor : (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) := by positivity
    refine ⟨hfloor, ?_⟩
    simp

/-- Section 5.3 Unit disk `\mathcal{D}_1 = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 \le 1\}` (line
943). -/
@[nolint defsWithUnderscore]
def unitDisk2D : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- Definitional unfolding of `unitDisk2D`. -/
theorem unitDisk2D_def : unitDisk2D = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  rfl

/-- Section 5.3 Homogeneous disk absorption cross section `\sigma_a` (line 946). -/
@[nolint defsWithUnderscore]
def homogDiskSigmaA (x y : ℝ) : ℝ :=
  if x ^ 2 + y ^ 2 ≤ 1 then 10 else 0

/-- Definitional unfolding of `homogDiskSigmaA`. -/
theorem homogDiskSigmaA_def (x y : ℝ) :
    homogDiskSigmaA x y = if x ^ 2 + y ^ 2 ≤ 1 then 10 else 0 := by
  rfl

/-- Section 5.3 Homogeneous disk isotropic source `q = (q^{(0)}, \mathbf{q}^{(1)})` (line 947). -/
@[nolint defsWithUnderscore]
def homogDiskSource (x y : ℝ) : State 2 :=
  if x ^ 2 + y ^ 2 ≤ 1 then (1, 0) else (0, 0)

/-- Definitional unfolding of `homogDiskSource`. -/
theorem homogDiskSource_def (x y : ℝ) :
    homogDiskSource x y = if x ^ 2 + y ^ 2 ≤ 1 then (1, 0) else (0, 0) := by
  rfl

/-- Section 5.3 Homogeneous disk initial condition (line 953). -/
@[nolint defsWithUnderscore]
def homogDiskInitCond (_x _y : ℝ) : State 2 :=
  ((10 : ℝ) ^ (-10 : ℤ), 0)

/-- Definitional unfolding of `homogDiskInitCond`. -/
theorem homogDiskInitCond_def (x y : ℝ) :
    homogDiskInitCond x y = ((10 : ℝ) ^ (-10 : ℤ), 0) := by
  rfl

theorem homogDiskInitCond_mem_realizableSet (x y : ℝ) :
    homogDiskInitCond x y ∈ realizableSet 2 := by
  rw [mem_realizableSet, homogDiskInitCond]
  have hfloor : (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) := by positivity
  exact ⟨hfloor, by simp⟩

theorem homogDiskSource_mem_closedRealizableSet (x y : ℝ) :
    homogDiskSource x y ∈ closedRealizableSet 2 := by
  rw [mem_closedRealizableSet, homogDiskSource]
  split_ifs <;> simp

/-- Decidable membership predicate for the checkerboard absorbing region `\mathcal{D}_a`
(Eq. (44), lines 987–991). -/
@[nolint defsWithUnderscore]
abbrev inLatticeAbsorbing (x y : ℝ) : Prop :=
  (((1 ≤ x ∧ x ≤ 2) ∨ (5 ≤ x ∧ x ≤ 6)) ∧
      ((1 ≤ y ∧ y ≤ 2) ∨ (3 ≤ y ∧ y ≤ 4) ∨ (5 ≤ y ∧ y ≤ 6))) ∨
    (((2 ≤ x ∧ x ≤ 3) ∨ (4 ≤ x ∧ x ≤ 5)) ∧ ((2 ≤ y ∧ y ≤ 3) ∨ (4 ≤ y ∧ y ≤ 5))) ∨
    ((3 ≤ x ∧ x ≤ 4) ∧ (1 ≤ y ∧ y ≤ 2))

/-- Section 5.4 Lattice problem checkerboard absorbing region `\mathcal{D}_a` (Eq. (44),
lines 987–991). -/
@[nolint defsWithUnderscore]
def latticeAbsorbingRegion : Set (ℝ × ℝ) :=
  {p | inLatticeAbsorbing p.1 p.2}

/-- Definitional unfolding of `latticeAbsorbingRegion`. -/
theorem latticeAbsorbingRegion_def :
    latticeAbsorbingRegion = {p : ℝ × ℝ | inLatticeAbsorbing p.1 p.2} := by
  rfl

/-- Section 5.4 Lattice problem absorption coefficient `\sigma_a` (lines 996–999). -/
@[nolint defsWithUnderscore]
def latticeSigmaA (x y : ℝ) : ℝ :=
  if inLatticeAbsorbing x y then 10 else 0

/-- Definitional unfolding of `latticeSigmaA`. -/
theorem latticeSigmaA_def (x y : ℝ) :
    latticeSigmaA x y = if inLatticeAbsorbing x y then 10 else 0 := by
  rfl

/-- Section 5.4 Lattice problem scattering coefficient `\sigma_s` on `\mathcal{D} = (0, 7)^2`
(lines 1000–1003). -/
@[nolint defsWithUnderscore]
def latticeSigmaS (x y : ℝ) : ℝ :=
  if (0 < x ∧ x < 7) ∧ (0 < y ∧ y < 7) ∧ ¬inLatticeAbsorbing x y then 1 else 0

/-- Definitional unfolding of `latticeSigmaS`. -/
theorem latticeSigmaS_def (x y : ℝ) :
    latticeSigmaS x y =
      if (0 < x ∧ x < 7) ∧ (0 < y ∧ y < 7) ∧ ¬inLatticeAbsorbing x y then 1 else 0 := by
  rfl

/-- Section 5.4 Isotropic lattice particle source (Eq. (45), lines 1007–1012).
-/
@[nolint defsWithUnderscore]
def latticeIsoSource (x y : ℝ) : State 2 :=
  if (x, y) ∈ Set.Icc 3 4 ×ˢ Set.Icc 3 4 then (1, 0) else (0, 0)

/-- Definitional unfolding of `latticeIsoSource`. -/
theorem latticeIsoSource_def (x y : ℝ) :
    latticeIsoSource x y =
      if (x, y) ∈ Set.Icc 3 4 ×ˢ Set.Icc 3 4 then (1, 0) else (0, 0) := by
  rfl

/-- Section 5.4 Anisotropic downward-collimated lattice particle source
(Eq. (46), lines 1016–1024). -/
@[nolint defsWithUnderscore]
def latticeAnisoSource (x y : ℝ) : State 2 :=
  if (x, y) ∈ Set.Icc 3 4 ×ˢ Set.Icc 3 4 then (1, WithLp.toLp 2 ![0, -1]) else (0, 0)

/-- Definitional unfolding of `latticeAnisoSource`. -/
theorem latticeAnisoSource_def (x y : ℝ) :
    latticeAnisoSource x y =
      if (x, y) ∈ Set.Icc 3 4 ×ˢ Set.Icc 3 4 then (1, WithLp.toLp 2 ![0, -1]) else (0, 0) := by
  rfl

/-- Section 5.4 Lattice problem initial condition (Eq. (47), line 1033). -/
@[nolint defsWithUnderscore]
def latticeInitCond (_x _y : ℝ) : State 2 :=
  ((10 : ℝ) ^ (-10 : ℤ), 0)

/-- Definitional unfolding of `latticeInitCond`. -/
theorem latticeInitCond_def (x y : ℝ) :
    latticeInitCond x y = ((10 : ℝ) ^ (-10 : ℤ), 0) := by
  rfl

/-- Nodal steady-state MCL residual `r_i` (line 1044). -/
@[nolint defsWithUnderscore]
def mclSteadyResidualNode {I : Type*} {d : ℕ} [Fintype I] (φ : I → Vec d → ℝ)
    (m_i m_σa m_σt : ℝ) (d_op : I → I → ℝ) (ubarIDP : I → I → State d)
    (u : I → State d) (bTilde_i s_i : State d) (i : I) : State d :=
  (1 / m_i) •
    (bTilde_i +
      (∑ j ∈ strictStencil φ i, (2 * d_op i j) • (ubarIDP i j - u i)) -
      (m_σa * (u i).1, m_σt • (u i).2) + s_i)

/-- Definitional unfolding of `mclSteadyResidualNode`. -/
theorem mclSteadyResidualNode_def {I : Type*} {d : ℕ} [Fintype I] (φ : I → Vec d → ℝ)
    (m_i m_σa m_σt : ℝ) (d_op : I → I → ℝ) (ubarIDP : I → I → State d)
    (u : I → State d) (bTilde_i s_i : State d) (i : I) :
    mclSteadyResidualNode φ m_i m_σa m_σt d_op ubarIDP u bTilde_i s_i i =
      (1 / m_i) •
        (bTilde_i +
          (∑ j ∈ strictStencil φ i, (2 * d_op i j) • (ubarIDP i j - u i)) -
          (m_σa * (u i).1, m_σt • (u i).2) + s_i) := by
  rfl

theorem latticeInitCond_mem_realizableSet (x y : ℝ) :
    latticeInitCond x y ∈ realizableSet 2 := by
  rw [mem_realizableSet, latticeInitCond]
  have hfloor : (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) := by positivity
  exact ⟨hfloor, by simp⟩

theorem latticeIsoSource_mem_closedRealizableSet (x y : ℝ) :
    latticeIsoSource x y ∈ closedRealizableSet 2 := by
  rw [mem_closedRealizableSet, latticeIsoSource]
  split_ifs <;> simp

theorem latticeAnisoSource_mem_closedRealizableSet (x y : ℝ) :
    latticeAnisoSource x y ∈ closedRealizableSet 2 := by
  rw [mem_closedRealizableSet, latticeAnisoSource]
  split_ifs with hmem
  · refine ⟨zero_le_one, ?_⟩
    have hsq : ‖(WithLp.toLp 2 ![0, -1] : Vec 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, -1] : Vec 2)]
  · simp

/-- Collimated beam boundary realizability (lines 1025–1027): on `[3, 4] × [3, 4]`, the
anisotropic lattice source Eq. (46) lies on the topological frontier
`\partial \mathcal{R}_1` (`frontier (realizableSet 2)`). -/
theorem latticeAnisoSource_mem_frontier_of_mem_square {x y : ℝ}
    (hxy : (x, y) ∈ Set.Icc 3 4 ×ˢ Set.Icc 3 4) :
    latticeAnisoSource x y ∈ frontier (realizableSet 2) := by
  simp only [frontier_realizableSet, Set.mem_ofPred_eq, latticeAnisoSource, hxy, ↓reduceIte]
  refine ⟨zero_le_one, ?_⟩
  have hsq : ‖(WithLp.toLp 2 ![0, -1] : Vec 2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, -1] : Vec 2)]

end BenchmarkSetups

end Papers.arxiv_2509_07689

end
