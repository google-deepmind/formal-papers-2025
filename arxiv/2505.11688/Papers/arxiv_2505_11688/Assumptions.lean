module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2505_11688.Separation
public import Papers.arxiv_2505_11688.SubGaussianVector

/-!
# Persistently Exciting Bases, Sub-Gaussian Inputs, and Natural Input-Output Filtrations

This module formalizes the stochastic basis-excitation hypotheses, dimensionless condition ratio,
Euclidean-norm versus directional sub-Gaussian input models, natural causal input-output
filtrations, and conditionally sub-Gaussian disturbance models for Jihun Kim, Yuchen Fang, and
Javad Lavaei, *On the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks*
(`arXiv:2505.11688v3`):

- **Persistently exciting Lipschitz basis functions** (`IsExcitingBasis`): coordinatewise
  `Lφ`-Lipschitz continuity on admissible `(τ + 1)`-step input windows, equilibrium condition
  `φ i 0 = 0`, Borel measurability, and uniform Loewner lower bound `lam ^ 2 • 1` on the feature
  second-moment matrix over `t ∈ Finset.Ico τ T`.
- **Condition ratio** (`conditionRatio`): `ν = √(M * τ) * Lφ * σu / lam` and its strict positivity.
- **Sub-Gaussian control inputs** (`HasNormSubgaussianInputs`, `HasDirSubgaussianInputs`): mutual
  independence across `0 ≤ t < T`, admissible range `U`, and Euclidean-norm versus directional
  `ψ₂` bounds with sharp `√m` comparison and exact equivalence in dimension `m = 1`.
- **Natural input-output filtration and conditionally sub-Gaussian disturbances** (`ioSigmaAlgebra`,
  `ioTrimmedFiltration`, `HasNormSubgaussianDisturbances`, `HasDirSubgaussianDisturbances`): the
  causal history `σ{x₀, u₀, ..., u_t, w₀, ..., w_{t-1}}`, its horizon-clamped
  `MeasureTheory.Filtration`, and Euclidean-norm versus directional conditional `ψ₂` bounds on
  `w_t` given `ioSigmaAlgebra x₀ u w t`, with `max (√n) (√d)` comparison and exact equivalence in
  scalar dimensions `n = 1`, `d = 1`.

## Main declarations

- `IsExcitingBasis`, `isExcitingBasis_iff`, `measurable_inputWindow_of_le`,
  `IsExcitingBasis.basisMap_zero`, `IsExcitingBasis.abs_φ_le`,
  `IsExcitingBasis.norm_basisMap_sub_le`, `IsExcitingBasis.norm_basisMap_le`,
  `IsExcitingBasis.measurable_basisMap_inputWindow`.
- `conditionRatio`, `conditionRatio_def`, `conditionRatio_pos`.
- `HasNormSubgaussianInputs`, `hasNormSubgaussianInputs_iff`,
  `HasNormSubgaussianInputs.isProbabilityMeasure`, `HasDirSubgaussianInputs`,
  `hasDirSubgaussianInputs_iff`, `HasDirSubgaussianInputs.isProbabilityMeasure`,
  `HasDirSubgaussianInputs.to_hasNormSubgaussianInputs`,
  `HasNormSubgaussianInputs.to_hasDirSubgaussianInputs`,
  `hasDirSubgaussianInputs_iff_hasNormSubgaussianInputs_fin_one`.
- `ioSigmaAlgebra`, `ioSigmaAlgebra_def`, `ioSigmaAlgebra_congr`, `measurable_x₀_ioSigmaAlgebra`,
  `measurable_u_ioSigmaAlgebra`, `measurable_w_ioSigmaAlgebra`,
  `measurable_disturbedRollout_ioSigmaAlgebra`, `ioSigmaAlgebra_mono`, `ioSigmaAlgebra_le`,
  `ioTrimmedFiltration`, `ioTrimmedFiltration_apply`, `ioTrimmedFiltration_eq_of_lt`,
  `measurable_w_ioTrimmedFiltration_succ`, `measurable_norm_w_ioTrimmedFiltration_succ`.
- `HasNormSubgaussianDisturbances`, `hasNormSubgaussianDisturbances_iff`,
  `HasDirSubgaussianDisturbances`, `hasDirSubgaussianDisturbances_iff`,
  `HasDirSubgaussianDisturbances.to_hasNormSubgaussianDisturbances`,
  `HasNormSubgaussianDisturbances.to_hasDirSubgaussianDisturbances`,
  `hasDirSubgaussianDisturbances_iff_hasNormSubgaussianDisturbances_fin_one`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- `Assumption 2.4`, `Eq. (9)`, `Eq. (10)`, `Eq. (37)`:
  `IsExcitingBasis`, `isExcitingBasis_iff`, `IsExcitingBasis.basisMap_zero`,
  `IsExcitingBasis.abs_φ_le`, `IsExcitingBasis.norm_basisMap_sub_le`,
  `IsExcitingBasis.norm_basisMap_le`, `IsExcitingBasis.measurable_basisMap_inputWindow`.
- `Theorem 3.1` (definition of `ν`): `conditionRatio`, `conditionRatio_def`,
  `conditionRatio_pos`.
- `Assumption 2.5`, `Definition B.4`: `HasNormSubgaussianInputs`,
  `HasDirSubgaussianInputs`, `HasDirSubgaussianInputs.to_hasNormSubgaussianInputs`,
  `HasNormSubgaussianInputs.to_hasDirSubgaussianInputs`,
  `hasDirSubgaussianInputs_iff_hasNormSubgaussianInputs_fin_one`.
- `Assumption 2.6`: `ioSigmaAlgebra`, `ioTrimmedFiltration`,
  `HasNormSubgaussianDisturbances`, `HasDirSubgaussianDisturbances`,
  `HasDirSubgaussianDisturbances.to_hasNormSubgaussianDisturbances`,
  `HasNormSubgaussianDisturbances.to_hasDirSubgaussianDisturbances`,
  `hasDirSubgaussianDisturbances_iff_hasNormSubgaussianDisturbances_fin_one`.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology

/-! ### 1. Persistently Exciting Lipschitz Basis Functions -/

section ExcitingBasis

/-- Persistently exciting Lipschitz basis hypothesis over horizon `T`: each scalar basis function
`φ i` (`i : Fin M`) on `(τ + 1)`-step Euclidean input windows is Borel measurable, vanishes at `0`,
is `Lφ`-Lipschitz on windows with coordinates in `U`, and generates a feature vector whose raw
second-moment matrix dominates `lam ^ 2 • 1` in the Loewner order at every step `τ ≤ t < T`. -/
structure IsExcitingBasis {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m M τ : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ)
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ) (Lφ lam : ℝ) : Prop where
  /-- Strict positivity of the coordinatewise basis Lipschitz constant `Lφ`. -/
  Lφ_pos : 0 < Lφ
  /-- Strict positivity of the persistent-excitation parameter `lam`. -/
  lam_pos : 0 < lam
  /-- Borel measurability of each basis function `φ i`. -/
  measurable_φ : ∀ i : Fin M, Measurable (φ i)
  /-- Equilibrium condition `φ i 0 = 0` for every basis coordinate `i`. -/
  map_zero : ∀ i : Fin M, φ i 0 = 0
  /-- `Lφ`-Lipschitz continuity of each `φ i` on input windows with entries in `U`. -/
  lipschitz_φ : ∀ (i : Fin M)
    (v v' : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))),
    (∀ j, v.ofLp j ∈ U) → (∀ j, v'.ofLp j ∈ U) → |φ i v - φ i v'| ≤ Lφ * ‖v - v'‖
  /-- Uniform Loewner excitation `E[Φ(U_t^{(τ)}) Φ(U_t^{(τ)})ᵀ] - lam² I_M ≥ 0` on `[τ, T)`. -/
  posSemidef_gram : ∀ t ∈ Finset.Ico τ T,
    (secondMomentMatrix μ
      (fun ω ↦ basisMap φ (inputWindow (fun s ↦ u s ω) τ t)) -
      (lam ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef

@[simp, grind =]
theorem isExcitingBasis_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m M τ : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {T : ℕ} {Lφ lam : ℝ} :
    IsExcitingBasis μ U φ u T Lφ lam ↔
      0 < Lφ ∧ 0 < lam ∧ (∀ i : Fin M, Measurable (φ i)) ∧ (∀ i : Fin M, φ i 0 = 0) ∧
      (∀ (i : Fin M) (v v' : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))),
        (∀ j, v.ofLp j ∈ U) → (∀ j, v'.ofLp j ∈ U) → |φ i v - φ i v'| ≤ Lφ * ‖v - v'‖) ∧
      (∀ t ∈ Finset.Ico τ T,
        (secondMomentMatrix μ
          (fun ω ↦ basisMap φ (inputWindow (fun s ↦ u s ω) τ t)) -
          (lam ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef) := by
  exact ⟨fun h ↦ ⟨h.Lφ_pos, h.lam_pos, h.measurable_φ, h.map_zero, h.lipschitz_φ,
    h.posSemidef_gram⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Measurability of `inputWindow` at step `t` from measurability of controls at times `s ≤ t`. -/
theorem measurable_inputWindow_of_le {Ω : Type*} [MeasurableSpace Ω] {m τ t : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hu : ∀ s ≤ t, Measurable (u s)) :
    Measurable (fun ω ↦ inputWindow (fun s ↦ u s ω) τ t) := by
  let uClamped : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun s ω ↦ if s ≤ t then u s ω else 0
  have huC : ∀ s, Measurable (uClamped s) := fun s ↦ by
    by_cases hs : s ≤ t
    · simpa [uClamped, hs] using hu s hs
    · simp [uClamped, hs]
  have heq : (fun ω ↦ inputWindow (fun s ↦ u s ω) τ t) =
      fun ω ↦ inputWindow (fun s ↦ uClamped s ω) τ t := by
    ext ω : 1
    refine WithLp.ofLp_injective 2 ?_
    ext j
    simp [inputWindow_ofLp, uClamped]
  rw [heq]
  exact measurable_inputWindow huC τ t

namespace IsExcitingBasis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m M τ : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
  {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {T : ℕ} {Lφ lam : ℝ}

/-- Under `IsExcitingBasis`, the stacked feature map `basisMap φ` vanishes at `0`. -/
theorem basisMap_zero (h : IsExcitingBasis μ U φ u T Lφ lam) :
    basisMap φ 0 = 0 := by
  ext i
  simp [h.map_zero i]

/-- Pointwise linear growth bound `|φ i v| ≤ Lφ * ‖v‖` when `0 ∈ U` and all window entries of `v`
belong to `U`. -/
theorem abs_φ_le (h : IsExcitingBasis μ U φ u T Lφ lam) (h0 : 0 ∈ U) (i : Fin M)
    {v : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))}
    (hv : ∀ j, v.ofLp j ∈ U) :
    |φ i v| ≤ Lφ * ‖v‖ := by
  have hv0 : ∀ j : Fin (τ + 1),
      (0 : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))).ofLp j ∈ U := fun _ ↦ h0
  simpa [h.map_zero i] using h.lipschitz_φ i v 0 hv hv0

/-- Stacked Lipschitz continuity `‖basisMap φ v - basisMap φ v'‖ ≤ √M * Lφ * ‖v - v'‖` on
admissible input windows. -/
theorem norm_basisMap_sub_le (h : IsExcitingBasis μ U φ u T Lφ lam)
    {v v' : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))}
    (hv : ∀ j, v.ofLp j ∈ U) (hv' : ∀ j, v'.ofLp j ∈ U) :
    ‖basisMap φ v - basisMap φ v'‖ ≤ Real.sqrt M * Lφ * ‖v - v'‖ := by
  exact Papers.arxiv_2505_11688.norm_basisMap_sub_le (S := {w | ∀ j, w.ofLp j ∈ U}) h.Lφ_pos.le
    (fun i w hw w' hw' ↦ h.lipschitz_φ i w w' hw hw') hv hv'

/-- Euclidean norm growth bound `‖basisMap φ v‖ ≤ √M * Lφ * ‖v‖` when `0 ∈ U` and all window
entries of `v` belong to `U`. -/
theorem norm_basisMap_le (h : IsExcitingBasis μ U φ u T Lφ lam) (h0 : 0 ∈ U)
    {v : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))}
    (hv : ∀ j, v.ofLp j ∈ U) :
    ‖basisMap φ v‖ ≤ Real.sqrt M * Lφ * ‖v‖ := by
  have hv0 : ∀ j : Fin (τ + 1),
      (0 : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))).ofLp j ∈ U := fun _ ↦ h0
  simpa [h.basisMap_zero] using h.norm_basisMap_sub_le hv hv0

/-- Borel measurability of the composed feature vector `ω ↦ basisMap φ (inputWindow u τ t)`
whenever controls `u s` are measurable for all `s ≤ t`. -/
theorem measurable_basisMap_inputWindow (h : IsExcitingBasis μ U φ u T Lφ lam) {t : ℕ}
    (hu : ∀ s ≤ t, Measurable (u s)) :
    Measurable (fun ω ↦ basisMap φ (inputWindow (fun s ↦ u s ω) τ t)) := by
  exact measurable_basisMap h.measurable_φ (measurable_inputWindow_of_le hu)

end IsExcitingBasis

end ExcitingBasis

/-! ### 2. Basis-Input Condition Ratio -/

section ConditionRatio

/-- Dimensionless basis-input condition ratio `ν = √(M * τ) * Lφ * σu / lam`. -/
noncomputable def conditionRatio (M τ : ℕ) (Lφ σu lam : ℝ) : ℝ :=
  Real.sqrt (M * τ) * Lφ * σu / lam

/-- Definitional unfolding of `conditionRatio`. -/
theorem conditionRatio_def (M τ : ℕ) (Lφ σu lam : ℝ) :
    conditionRatio M τ Lφ σu lam = Real.sqrt (M * τ) * Lφ * σu / lam := by
  rfl

/-- Strict positivity of `conditionRatio` when `1 ≤ M`, `1 ≤ τ`, and `Lφ`, `σu`, `lam` are
strictly positive. -/
theorem conditionRatio_pos {M τ : ℕ} {Lφ σu lam : ℝ} (hM : 1 ≤ M) (hτ : 1 ≤ τ)
    (hLφ : 0 < Lφ) (hσu : 0 < σu) (hlam : 0 < lam) :
    0 < conditionRatio M τ Lφ σu lam := by
  rw [conditionRatio_def]
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hτ_pos : 0 < (τ : ℝ) := Nat.cast_pos.mpr hτ
  exact div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos hM_pos hτ_pos)) hLφ) hσu) hlam

end ConditionRatio

/-! ### 3. Norm and Directional Sub-Gaussian Control Inputs -/

section SubgaussianInputs

/-- Euclidean-norm sub-Gaussian control input hypothesis over horizon `T`: controls `u 0, ...,
u (T - 1)` are Borel measurable, take values in `U`, are mutually independent, and satisfy
`‖‖u_t‖₂‖_{ψ₂} ≤ σu` with `σu > 0`. -/
structure HasNormSubgaussianInputs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ) (σu : ℝ) : Prop where
  /-- Strict positivity of the input sub-Gaussian parameter `σu`. -/
  σu_pos : 0 < σu
  /-- Borel measurability of `u t` for `0 ≤ t < T`. -/
  measurable_u : ∀ t < T, Measurable (u t)
  /-- Pointwise admissibility `u t ω ∈ U` for `0 ≤ t < T`. -/
  u_mem : ∀ t < T, ∀ ω, u t ω ∈ U
  /-- Mutual independence of `(u 0, ..., u (T - 1))` under `μ`. -/
  indep_u : iIndepFun (fun i : Fin T ↦ u i.val) μ
  /-- Uniform scalar `ψ₂` bound on `ω ↦ ‖u t ω‖` for `0 ≤ t < T`. -/
  norm_psi2_le : ∀ t < T,
    MemOrliczPsi 2 (fun ω ↦ ‖u t ω‖) μ ∧ psiOrliczNorm 2 (fun ω ↦ ‖u t ω‖) μ ≤ σu

@[simp, grind =]
theorem hasNormSubgaussianInputs_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {T : ℕ} {σu : ℝ} :
    HasNormSubgaussianInputs μ U u T σu ↔
      0 < σu ∧ (∀ t < T, Measurable (u t)) ∧ (∀ t < T, ∀ ω, u t ω ∈ U) ∧
      iIndepFun (fun i : Fin T ↦ u i.val) μ ∧
      (∀ t < T, MemOrliczPsi 2 (fun ω ↦ ‖u t ω‖) μ ∧ psiOrliczNorm 2 (fun ω ↦ ‖u t ω‖) μ ≤ σu) := by
  exact ⟨fun h ↦ ⟨h.σu_pos, h.measurable_u, h.u_mem, h.indep_u, h.norm_psi2_le⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Any measure supporting `HasNormSubgaussianInputs` is a probability measure. -/
theorem HasNormSubgaussianInputs.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {T : ℕ} {σu : ℝ}
    (h : HasNormSubgaussianInputs μ U u T σu) : IsProbabilityMeasure μ := by
  exact h.indep_u.isProbabilityMeasure

/-- Directional sub-Gaussian control input hypothesis over horizon `T`: controls `u 0, ...,
u (T - 1)` are Borel measurable, take values in `U`, are mutually independent, and satisfy
`vecPsi2Norm (u t) μ ≤ σu` with `σu > 0`. -/
structure HasDirSubgaussianInputs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ) (σu : ℝ) : Prop where
  /-- Strict positivity of the directional sub-Gaussian parameter `σu`. -/
  σu_pos : 0 < σu
  /-- Borel measurability of `u t` for `0 ≤ t < T`. -/
  measurable_u : ∀ t < T, Measurable (u t)
  /-- Pointwise admissibility `u t ω ∈ U` for `0 ≤ t < T`. -/
  u_mem : ∀ t < T, ∀ ω, u t ω ∈ U
  /-- Mutual independence of `(u 0, ..., u (T - 1))` under `μ`. -/
  indep_u : iIndepFun (fun i : Fin T ↦ u i.val) μ
  /-- Uniform directional `ψ₂` bound `vecPsi2Norm (u t) μ ≤ σu` for `0 ≤ t < T`. -/
  vec_psi2_le : ∀ t < T, MemVecPsi2 (u t) μ ∧ vecPsi2Norm (u t) μ ≤ σu

@[simp, grind =]
theorem hasDirSubgaussianInputs_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {T : ℕ} {σu : ℝ} :
    HasDirSubgaussianInputs μ U u T σu ↔
      0 < σu ∧ (∀ t < T, Measurable (u t)) ∧ (∀ t < T, ∀ ω, u t ω ∈ U) ∧
      iIndepFun (fun i : Fin T ↦ u i.val) μ ∧
      (∀ t < T, MemVecPsi2 (u t) μ ∧ vecPsi2Norm (u t) μ ≤ σu) := by
  exact ⟨fun h ↦ ⟨h.σu_pos, h.measurable_u, h.u_mem, h.indep_u, h.vec_psi2_le⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Any measure supporting `HasDirSubgaussianInputs` is a probability measure. -/
theorem HasDirSubgaussianInputs.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {T : ℕ} {σu : ℝ}
    (h : HasDirSubgaussianInputs μ U u T σu) : IsProbabilityMeasure μ := by
  exact h.indep_u.isProbabilityMeasure

/-- Directional sub-Gaussian inputs in dimension `m ≥ 1` with scale `σu` satisfy Euclidean-norm
sub-Gaussianity with scale `√m * σu`. -/
theorem HasDirSubgaussianInputs.to_hasNormSubgaussianInputs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {T : ℕ} {σu : ℝ}
    (h : HasDirSubgaussianInputs μ U u T σu) (hm : 1 ≤ m) :
    HasNormSubgaussianInputs μ U u T (Real.sqrt m * σu) := by
  refine ⟨mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)) h.σu_pos, h.measurable_u, h.u_mem,
    h.indep_u, fun t ht ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := psiOrliczNorm_norm_le_sqrt_mul_vecPsi2Norm
    (h.measurable_u t ht).aestronglyMeasurable (h.vec_psi2_le t ht).1
  exact ⟨hmem, hle.trans (mul_le_mul_of_nonneg_left (h.vec_psi2_le t ht).2 (Real.sqrt_nonneg _))⟩

/-- Euclidean-norm sub-Gaussian inputs with scale `σu` satisfy directional sub-Gaussianity with
the same scale `σu`. -/
theorem HasNormSubgaussianInputs.to_hasDirSubgaussianInputs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {T : ℕ} {σu : ℝ}
    (h : HasNormSubgaussianInputs μ U u T σu) :
    HasDirSubgaussianInputs μ U u T σu := by
  refine ⟨h.σu_pos, h.measurable_u, h.u_mem, h.indep_u, fun t ht ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := vecPsi2Norm_le_psiOrliczNorm_norm (h.norm_psi2_le t ht).1
  exact ⟨hmem, hle.trans (h.norm_psi2_le t ht).2⟩

/-- In scalar input dimension `m = 1`, directional and Euclidean-norm sub-Gaussian input
hypotheses coincide with the exact same scale `σu`. -/
theorem hasDirSubgaussianInputs_iff_hasNormSubgaussianInputs_fin_one {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {U : Set (EuclideanSpace ℝ (Fin 1))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} {T : ℕ} {σu : ℝ} :
    HasDirSubgaussianInputs μ U u T σu ↔ HasNormSubgaussianInputs μ U u T σu := by
  exact ⟨fun h ↦ by simpa using h.to_hasNormSubgaussianInputs le_rfl,
    fun h ↦ h.to_hasDirSubgaussianInputs⟩

end SubgaussianInputs

/-! ### 4. Natural System Filtration and Conditionally Sub-Gaussian Disturbances -/

section FiltrationAndDisturbances

/-- Natural causal σ-algebra `σ{x₀, u₀, ..., u_t, w₀, ..., w_{t-1}}` available at step `t` prior
to generating disturbance `w_t`. -/
@[instance_reducible]
def ioSigmaAlgebra {Ω : Type*} {n m d : ℕ}
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap x₀ inferInstance ⊔
    (⨆ s : Fin (t + 1), MeasurableSpace.comap (u s.val) inferInstance) ⊔
    (⨆ s : Fin t, MeasurableSpace.comap (w s.val) inferInstance)

/-- Definitional unfolding of `ioSigmaAlgebra`. -/
theorem ioSigmaAlgebra_def {Ω : Type*} {n m d : ℕ}
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ioSigmaAlgebra x₀ u w t =
      MeasurableSpace.comap x₀ inferInstance ⊔
        (⨆ s : Fin (t + 1), MeasurableSpace.comap (u s.val) inferInstance) ⊔
        (⨆ s : Fin t, MeasurableSpace.comap (w s.val) inferInstance) := by
  rfl

/-- Causal congruence of `ioSigmaAlgebra`: `ioSigmaAlgebra x₀ u w t` depends only on `u s` for
`s ≤ t` and `w s` for `s < t`. -/
theorem ioSigmaAlgebra_congr {Ω : Type*} {n m d : ℕ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w₁ w₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hu : ∀ s ≤ t, u₁ s = u₂ s) (hw : ∀ s < t, w₁ s = w₂ s) :
    ioSigmaAlgebra x₀ u₁ w₁ t = ioSigmaAlgebra x₀ u₂ w₂ t := by
  rw [ioSigmaAlgebra_def, ioSigmaAlgebra_def]
  have h1 : (⨆ s : Fin (t + 1), MeasurableSpace.comap (u₁ s.val) inferInstance) =
      ⨆ s : Fin (t + 1), MeasurableSpace.comap (u₂ s.val) inferInstance :=
    iSup_congr fun s ↦ by rw [hu s.val (Nat.lt_succ_iff.mp s.isLt)]
  have h2 : (⨆ s : Fin t, MeasurableSpace.comap (w₁ s.val) inferInstance) =
      ⨆ s : Fin t, MeasurableSpace.comap (w₂ s.val) inferInstance :=
    iSup_congr fun s ↦ by rw [hw s.val s.isLt]
  rw [h1, h2]

/-- The initial state `x₀` is measurable with respect to `ioSigmaAlgebra x₀ u w t` for all `t`. -/
theorem measurable_x₀_ioSigmaAlgebra {Ω : Type*} {n m d : ℕ}
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[ioSigmaAlgebra x₀ u w t] x₀ := by
  rw [ioSigmaAlgebra_def]
  exact Measurable.of_comap_le (le_sup_left.trans le_sup_left)

/-- For `s ≤ t`, the control `u s` is measurable with respect to `ioSigmaAlgebra x₀ u w t`. -/
theorem measurable_u_ioSigmaAlgebra {Ω : Type*} {n m d : ℕ}
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {s t : ℕ} (hs : s ≤ t) :
    Measurable[ioSigmaAlgebra x₀ u w t] (u s) := by
  rw [ioSigmaAlgebra_def]
  exact Measurable.of_comap_le <|
    (le_iSup (fun i : Fin (t + 1) ↦ MeasurableSpace.comap (u i.val) inferInstance)
      ⟨s, Nat.lt_succ_of_le hs⟩).trans (le_sup_right.trans le_sup_left)

/-- For `s < t`, the disturbance `w s` is measurable with respect to `ioSigmaAlgebra x₀ u w t`. -/
theorem measurable_w_ioSigmaAlgebra {Ω : Type*} {n m d : ℕ}
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {s t : ℕ} (hs : s < t) :
    Measurable[ioSigmaAlgebra x₀ u w t] (w s) := by
  rw [ioSigmaAlgebra_def]
  exact Measurable.of_comap_le <|
    (le_iSup (fun i : Fin t ↦ MeasurableSpace.comap (w i.val) inferInstance) ⟨s, hs⟩).trans
      le_sup_right

/-- For `s ≤ t` and any jointly Borel-measurable transition map `f`, the state trajectory
`ω ↦ disturbedRollout f (x₀ ω) (u · ω) (w · ω) s` is measurable with respect to
`ioSigmaAlgebra x₀ u w t`. -/
theorem measurable_disturbedRollout_ioSigmaAlgebra {Ω : Type*} {n m d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2.1 p.2.2))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {s t : ℕ} (hst : s ≤ t) :
    Measurable[ioSigmaAlgebra x₀ u w t]
      (fun ω ↦ disturbedRollout f (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s) := by
  let ms : MeasurableSpace Ω := ioSigmaAlgebra x₀ u w t
  induction s with
  | zero =>
    simpa using measurable_x₀_ioSigmaAlgebra x₀ u w t
  | succ s ih =>
    simp only [disturbedRollout_succ]
    change Measurable[ms]
      ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2.1 p.2.2) ∘
        fun ω ↦ (disturbedRollout f (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s,
          (u s ω, w s ω)))
    refine @Measurable.comp _ _ _ ms _ _ _ _ hf ?_
    exact Measurable.prodMk (ih (Nat.le_of_succ_le hst))
      (Measurable.prodMk (measurable_u_ioSigmaAlgebra x₀ u w (Nat.le_of_succ_le hst))
        (measurable_w_ioSigmaAlgebra x₀ u w hst))

/-- Monotonicity of `ioSigmaAlgebra x₀ u w` in the time index `t`. -/
theorem ioSigmaAlgebra_mono {Ω : Type*} {n m d : ℕ}
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    Monotone (ioSigmaAlgebra x₀ u w) := by
  intro s t hst
  rw [ioSigmaAlgebra_def, ioSigmaAlgebra_def]
  refine sup_le_sup (sup_le_sup le_rfl ?_) ?_
  · exact iSup_le fun i ↦ le_iSup_of_le (Fin.castLE (Nat.add_le_add_right hst 1) i) le_rfl
  · exact iSup_le fun i ↦ le_iSup_of_le (Fin.castLE hst i) le_rfl

/-- `ioSigmaAlgebra x₀ u w t` is a sub-σ-algebra of the ambient `mΩ` whenever `x₀`, `u s` (`s ≤ t`),
and `w s` (`s < t`) are measurable. -/
theorem ioSigmaAlgebra_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {n m d : ℕ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hx₀ : Measurable x₀) (hu : ∀ s ≤ t, Measurable (u s)) (hw : ∀ s < t, Measurable (w s)) :
    ioSigmaAlgebra x₀ u w t ≤ mΩ := by
  rw [ioSigmaAlgebra_def]
  exact sup_le
    (sup_le hx₀.comap_le (iSup_le fun s ↦ (hu s.val (Nat.lt_succ_iff.mp s.isLt)).comap_le))
    (iSup_le fun s ↦ (hw s.val s.isLt).comap_le)

/-- Horizon-clamped `Filtration ℕ mΩ` agreeing with `ioSigmaAlgebra x₀ u w t` for all `t < T` while
requiring measurability of `u` and `w` only on `0 ≤ t < T`. -/
noncomputable def ioTrimmedFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {n m d : ℕ}
    (T : ℕ) (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hx₀ : Measurable x₀) (hu : ∀ t < T, Measurable (u t))
    (hw : ∀ t < T, Measurable (w t)) : Filtration ℕ mΩ where
  seq t := ioSigmaAlgebra x₀ (fun s ω ↦ if s < T then u s ω else 0)
    (fun s ω ↦ if s < T then w s ω else 0) t
  mono' := ioSigmaAlgebra_mono _ _ _
  le' t := ioSigmaAlgebra_le hx₀
    (fun s _ ↦ by
      by_cases hs : s < T
      · simpa [hs] using hu s hs
      · simp [hs])
    (fun s _ ↦ by
      by_cases hs : s < T
      · simpa [hs] using hw s hs
      · simp [hs])

/-- Evaluation of `ioTrimmedFiltration` at step `t`. -/
theorem ioTrimmedFiltration_apply {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ}
    (T : ℕ) (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hx₀ : Measurable x₀) (hu : ∀ t < T, Measurable (u t))
    (hw : ∀ t < T, Measurable (w t)) (t : ℕ) :
    ioTrimmedFiltration T x₀ u w hx₀ hu hw t =
      ioSigmaAlgebra x₀ (fun s ω ↦ if s < T then u s ω else 0)
        (fun s ω ↦ if s < T then w s ω else 0) t := by
  rfl

/-- For every `t < T`, `ioTrimmedFiltration T x₀ u w hx₀ hu hw t` equals the exact natural causal
σ-algebra `ioSigmaAlgebra x₀ u w t`. -/
theorem ioTrimmedFiltration_eq_of_lt {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ}
    {T : ℕ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable x₀) (hu : ∀ t < T, Measurable (u t))
    (hw : ∀ t < T, Measurable (w t)) {t : ℕ} (ht : t < T) :
    ioTrimmedFiltration T x₀ u w hx₀ hu hw t = ioSigmaAlgebra x₀ u w t := by
  rw [ioTrimmedFiltration_apply]
  exact ioSigmaAlgebra_congr
    (fun s hs ↦ funext fun _ ↦ ite_eq_left (lt_of_le_of_lt hs ht))
    (fun s hs ↦ funext fun _ ↦ ite_eq_left (lt_trans hs ht))

/-- For every `t < T`, the disturbance `w t` is measurable with respect to step `t + 1` of
`ioTrimmedFiltration`. -/
theorem measurable_w_ioTrimmedFiltration_succ {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ}
    {T : ℕ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable x₀) (hu : ∀ t < T, Measurable (u t))
    (hw : ∀ t < T, Measurable (w t)) {t : ℕ} (ht : t < T) :
    Measurable[ioTrimmedFiltration T x₀ u w hx₀ hu hw (t + 1)] (w t) := by
  rw [ioTrimmedFiltration_apply]
  have hm := measurable_w_ioSigmaAlgebra x₀ (fun s ω ↦ if s < T then u s ω else 0)
    (fun s ω ↦ if s < T then w s ω else 0) (Nat.lt_succ_self t)
  have heq : (fun ω ↦ if t < T then w t ω else 0) = w t :=
    funext fun _ ↦ ite_eq_left ht
  rwa [heq] at hm

/-- For every `t < T`, the disturbance norm `ω ↦ ‖w t ω‖` is measurable with respect to step
`t + 1` of `ioTrimmedFiltration`. -/
theorem measurable_norm_w_ioTrimmedFiltration_succ {Ω : Type*} [MeasurableSpace Ω]
    {n m d : ℕ} {T : ℕ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable x₀) (hu : ∀ t < T, Measurable (u t))
    (hw : ∀ t < T, Measurable (w t)) {t : ℕ} (ht : t < T) :
    Measurable[ioTrimmedFiltration T x₀ u w hx₀ hu hw (t + 1)] (fun ω ↦ ‖w t ω‖) := by
  exact @Measurable.comp _ _ _ (ioTrimmedFiltration T x₀ u w hx₀ hu hw (t + 1)) _ _ _ _
    continuous_norm.measurable (measurable_w_ioTrimmedFiltration_succ hx₀ hu hw ht)

/-- Euclidean-norm sub-Gaussian initial state and conditional disturbance hypothesis over horizon
`T`: `‖‖x₀‖₂‖_{ψ₂} ≤ σw` and `HasCondPsi2 (‖w_t‖₂) σw (ioSigmaAlgebra x₀ u w t) μ` for all
`0 ≤ t < T`. -/
structure HasNormSubgaussianDisturbances {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n m d : ℕ} (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (σw : ℝ) : Prop where
  /-- Strict positivity of the disturbance sub-Gaussian scale `σw`. -/
  σw_pos : 0 < σw
  /-- Borel measurability of the initial state `x₀`. -/
  measurable_x₀ : Measurable x₀
  /-- Borel measurability of `w t` for `0 ≤ t < T`. -/
  measurable_w : ∀ t < T, Measurable (w t)
  /-- Scalar `ψ₂` bound `‖‖x₀‖₂‖_{ψ₂} ≤ σw` on the initial state norm. -/
  x₀_psi2_le : MemOrliczPsi 2 (fun ω ↦ ‖x₀ ω‖) μ ∧ psiOrliczNorm 2 (fun ω ↦ ‖x₀ ω‖) μ ≤ σw
  /-- Conditional `ψ₂` bound on `ω ↦ ‖w t ω‖` given `ioSigmaAlgebra x₀ u w t` for `0 ≤ t < T`. -/
  w_condPsi2 : ∀ t < T, HasCondPsi2 (fun ω ↦ ‖w t ω‖) σw (ioSigmaAlgebra x₀ u w t) μ

@[simp, grind =]
theorem hasNormSubgaussianDisturbances_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d : ℕ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ} {σw : ℝ} :
    HasNormSubgaussianDisturbances μ x₀ u w T σw ↔
      0 < σw ∧ Measurable x₀ ∧ (∀ t < T, Measurable (w t)) ∧
      (MemOrliczPsi 2 (fun ω ↦ ‖x₀ ω‖) μ ∧ psiOrliczNorm 2 (fun ω ↦ ‖x₀ ω‖) μ ≤ σw) ∧
      (∀ t < T, HasCondPsi2 (fun ω ↦ ‖w t ω‖) σw (ioSigmaAlgebra x₀ u w t) μ) := by
  exact ⟨fun h ↦ ⟨h.σw_pos, h.measurable_x₀, h.measurable_w, h.x₀_psi2_le, h.w_condPsi2⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Directional sub-Gaussian initial state and conditional disturbance hypothesis over horizon `T`:
`vecPsi2Norm x₀ μ ≤ σw` and for all `0 ≤ t < T` and `‖v‖₂ ≤ 1`, `⟨w_t, v⟩` satisfies
`HasCondPsi2` with scale `σw` given `ioSigmaAlgebra x₀ u w t`. -/
structure HasDirSubgaussianDisturbances {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n m d : ℕ} (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (σw : ℝ) : Prop where
  /-- Strict positivity of the directional disturbance sub-Gaussian scale `σw`. -/
  σw_pos : 0 < σw
  /-- Borel measurability of the initial state `x₀`. -/
  measurable_x₀ : Measurable x₀
  /-- Borel measurability of `w t` for `0 ≤ t < T`. -/
  measurable_w : ∀ t < T, Measurable (w t)
  /-- Directional `ψ₂` bound `vecPsi2Norm x₀ μ ≤ σw` on the initial state. -/
  x₀_vec_psi2_le : MemVecPsi2 x₀ μ ∧ vecPsi2Norm x₀ μ ≤ σw
  /-- Conditional `ψ₂` bound on every unit-ball projection `⟨w t ·, v⟩` given
  `ioSigmaAlgebra x₀ u w t` for `0 ≤ t < T`. -/
  w_dir_condPsi2 : ∀ t < T, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 →
    HasCondPsi2 (fun ω ↦ @inner ℝ _ _ (w t ω) v) σw (ioSigmaAlgebra x₀ u w t) μ

@[simp, grind =]
theorem hasDirSubgaussianDisturbances_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d : ℕ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ} {σw : ℝ} :
    HasDirSubgaussianDisturbances μ x₀ u w T σw ↔
      0 < σw ∧ Measurable x₀ ∧ (∀ t < T, Measurable (w t)) ∧
      (MemVecPsi2 x₀ μ ∧ vecPsi2Norm x₀ μ ≤ σw) ∧
      (∀ t < T, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 →
        HasCondPsi2 (fun ω ↦ @inner ℝ _ _ (w t ω) v) σw (ioSigmaAlgebra x₀ u w t) μ) := by
  exact ⟨fun h ↦ ⟨h.σw_pos, h.measurable_x₀, h.measurable_w, h.x₀_vec_psi2_le, h.w_dir_condPsi2⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Directional sub-Gaussian disturbances in dimensions `n ≥ 1`, `d ≥ 1` with scale `σw` satisfy
Euclidean-norm sub-Gaussianity with scale `max (√n) (√d) * σw`. -/
theorem HasDirSubgaussianDisturbances.to_hasNormSubgaussianDisturbances {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {n m d : ℕ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ} {σw : ℝ}
    (h : HasDirSubgaussianDisturbances μ x₀ u w T σw) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    HasNormSubgaussianDisturbances μ x₀ u w T (max (Real.sqrt n) (Real.sqrt d) * σw) := by
  refine ⟨mul_pos ((Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).trans_le (le_max_left _ _)) h.σw_pos,
    h.measurable_x₀, h.measurable_w, ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hmem, hle⟩ := psiOrliczNorm_norm_le_sqrt_mul_vecPsi2Norm
      h.measurable_x₀.aestronglyMeasurable h.x₀_vec_psi2_le.1
    refine ⟨hmem, hle.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left h.x₀_vec_psi2_le.2 (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h.σw_pos.le)
  · have hnorm := hasCondPsi2_norm_of_forall_inner hd (h.measurable_w t ht).aestronglyMeasurable
      (h.w_dir_condPsi2 t ht)
    exact hnorm.mono_scale (mul_le_mul_of_nonneg_right (le_max_right _ _) h.σw_pos.le)

/-- Euclidean-norm sub-Gaussian disturbances with scale `σw` satisfy directional sub-Gaussianity
with the same scale `σw`. -/
theorem HasNormSubgaussianDisturbances.to_hasDirSubgaussianDisturbances {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {n m d : ℕ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ} {σw : ℝ}
    (h : HasNormSubgaussianDisturbances μ x₀ u w T σw) :
    HasDirSubgaussianDisturbances μ x₀ u w T σw := by
  refine ⟨h.σw_pos, h.measurable_x₀, h.measurable_w, ?_, fun t ht v hv ↦ ?_⟩
  · obtain ⟨hmem, hle⟩ := vecPsi2Norm_le_psiOrliczNorm_norm h.x₀_psi2_le.1
    exact ⟨hmem, hle.trans h.x₀_psi2_le.2⟩
  · have hw_cond := h.w_condPsi2 t ht
    have hmeas' : AEStronglyMeasurable (fun ω ↦ @inner ℝ _ _ (w t ω) v) μ :=
      (h.measurable_w t ht).aestronglyMeasurable.inner aestronglyMeasurable_const
    have hpt : ∀ ω, Real.exp ((@inner ℝ _ _ (w t ω) v) ^ 2 / σw ^ 2) ≤
        Real.exp (‖w t ω‖ ^ 2 / σw ^ 2) := fun ω ↦ by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg σw))
      have hcs : |@inner ℝ _ _ (w t ω) v| ≤ ‖w t ω‖ :=
        (abs_real_inner_le_norm (w t ω) v).trans
          ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_one _))
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hint : Integrable (fun ω ↦ Real.exp ((@inner ℝ _ _ (w t ω) v) ^ 2 / σw ^ 2)) μ :=
      hw_cond.integrable_exp_sq.mono'
        ((Real.continuous_exp.comp
          ((continuous_pow 2).div_const (σw ^ 2))).comp_aestronglyMeasurable hmeas')
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
    exact ⟨hw_cond.hm, hw_cond.σ_pos, hmeas', hint,
      (condExp_mono hint hw_cond.integrable_exp_sq (ae_of_all _ hpt)).trans
        hw_cond.condExp_exp_sq_le⟩

/-- In scalar state and disturbance dimensions `n = 1` and `d = 1`, directional and Euclidean-norm
conditional sub-Gaussian disturbance hypotheses coincide with the exact same scale `σw`. -/
theorem hasDirSubgaussianDisturbances_iff_hasNormSubgaussianDisturbances_fin_one {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} {T : ℕ} {σw : ℝ} :
    HasDirSubgaussianDisturbances μ x₀ u w T σw ↔
      HasNormSubgaussianDisturbances μ x₀ u w T σw := by
  exact ⟨fun h ↦ by simpa using h.to_hasNormSubgaussianDisturbances le_rfl le_rfl,
    fun h ↦ h.to_hasDirSubgaussianDisturbances⟩

end FiltrationAndDisturbances

end Papers.arxiv_2505_11688

end
