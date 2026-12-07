
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Kotarsky, Philipp Birken, "A time
   adaptive multirate Quasi-Newton waveform iteration for coupled problems", arXiv:2502.03265,
   https://arxiv.org/abs/2502.03265. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Time Grids, Continuous Piecewise Linear Interpolation, and Grid-Sampling Matrices

Formalizes the discrete time grid and continuous interpolation operators of Section 2
(`waveformIterations.tex`) and the linear interpolation
matrices `\Phi` and `\Theta` of Section 3.3 (`QuasiNewton.tex`)
for `arXiv:2502.03265`.

## Main declarations

- `Papers.arxiv_2502_03265.TimeGrid`: strict time partition
  `0 = t_0 < t_1 < \dots < t_{N-1} = T_f` of `[0, T_f]` (`N \ge 2`), packaged together with its
  canonical `IntervalSubdivision 0 Tf`.
- `Papers.arxiv_2502_03265.TimeGrid.equidistant`: equidistant time grid on `[0, T_f]` for
  `0 < T_f` and `2 \le N`.
- `Papers.arxiv_2502_03265.ContinuousGridInterpolator`,
  `Papers.arxiv_2502_03265.ContinuousGridInterpolator.sample`,
  `Papers.arxiv_2502_03265.ContinuousGridInterpolator.piecewiseLinear`:
  general continuous grid interpolation operator `\mathbf{I}_{\mathcal{T}}(x)` and sampling
  `\mathbf{I}_{\mathcal{T}}(x)(\chi)` (Definition 2), together with its continuous piecewise
  linear realization.
- `Papers.arxiv_2502_03265.gridInterp`: continuous piecewise linear interpolation
  `\mathbf{I}_{\mathcal{T}}(x) : \mathbb{R} \to (\mathrm{Fin}\, d \to \mathbb{R})` of nodal data
  `x : \mathrm{Fin}\, N \times \mathrm{Fin}\, d \to \mathbb{R}` on a time grid `\mathcal{T}`.
- `Papers.arxiv_2502_03265.gridSample`: piecewise linear grid sampling operator
  `\mathbf{I}_{\mathcal{T}}(x)(\chi)` evaluating `gridInterp` on a target time grid `\chi`.
- `Papers.arxiv_2502_03265.interpMatrix`: linear interpolation matrix
  `\Phi_{\mathcal{T}_{\mathrm{src}}, \mathcal{T}_{\mathrm{dst}}}` representing `gridSample`.
- `Papers.arxiv_2502_03265.lastStepExtract`: final-time-step block projection matrix
  `G = [0 \ \dots \ 0 \ I_d] \in \mathbb{R}^{d \times (N d)}`.
- `Papers.arxiv_2502_03265.interpMatrix_self` and
  `Papers.arxiv_2502_03265.lastStepExtract_mul_interpMatrix`: identity property for matching
  grids and right-endpoint invariance `G_{\mathrm{dst}} \Phi_{\mathrm{src}, \mathrm{dst}} =
  G_{\mathrm{src}}` for arbitrary time grids on `[0, T_f]`.

## Source correspondence

- Definition 1 (`waveformIterations.tex`, lines 22–26): `TimeGrid`.
- Definition 2 (`waveformIterations.tex`, lines 30–32): `ContinuousGridInterpolator`,
  `ContinuousGridInterpolator.sample`, `ContinuousGridInterpolator.sample_self`,
  `ContinuousGridInterpolator.piecewiseLinear`, `gridInterp`, `gridSample`,
  `continuous_gridInterp`, `gridInterp_node`.
- Linear interpolation matrices (`QuasiNewton.tex`, lines 110, 179–199): `interpMatrix`,
  `interpMatrix_mulVec`, `interpMatrix_self`, `lastStepExtract`,
  `lastStepExtract_mul_interpMatrix`.

## Formalization Notes

- Definition 2 (`waveformIterations.tex`, lines 30–32) is formalized in full generality via
  `ContinuousGridInterpolator` (any interpolant continuous on `[0, T_f]` satisfying the nodal
  interpolation property `\mathbf{I}_{\mathcal{T}}(x)(t_i) = x_i`). Matching Section 3.3
  (`QuasiNewton.tex`, line 110, linear interpolation assumption), `gridInterp` and
  `ContinuousGridInterpolator.piecewiseLinear` specialize Definition 2 to continuous piecewise
  linear interpolation, from which the matrices `\Phi` and `\Theta` (`interpMatrix`) are built.
-/

public section

namespace Papers.arxiv_2502_03265

open Filter Set
open scoped Matrix

/-! ### 1. Strict time grids on `[0, T_f]` -/

/-- A strict time grid `\mathcal{T} \in \mathbb{R}^N` on `[0, T_f]` (`N \ge 2`) with
`0 = t_0 < t_1 < \dots < t_{N-1} = T_f`. -/
@[ext]
structure TimeGrid (N : ℕ) (Tf : ℝ) where
  /-- Proof that the grid contains at least two nodes (`N \ge 2`). -/
  two_le : 2 ≤ N
  /-- Monotonically increasing grid nodes `t_0, \dots, t_{N-1}`. -/
  nodes : Fin N → ℝ
  /-- Left endpoint condition `t_0 = 0`. -/
  zero_eq : nodes ⟨0, by omega⟩ = 0
  /-- Right endpoint condition `t_{N-1} = T_f`. -/
  last_eq : nodes ⟨N - 1, by omega⟩ = Tf
  /-- Strict monotonicity `t_0 < t_1 < \dots < t_{N-1}`. -/
  strictMono : StrictMono nodes

namespace TimeGrid

/-- Every `TimeGrid N Tf` has positive node count `0 < N`. -/
lemma pos_N {N : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) : 0 < N := by
  have := 𝒯.two_le; omega

/-- Every `TimeGrid N Tf` has positive number of subintervals `0 < N - 1`. -/
lemma pos_subintervals {N : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) : 0 < N - 1 := by
  have := 𝒯.two_le; omega

/-- Final index `⟨N - 1, _⟩ : Fin N` of a `TimeGrid N Tf`. -/
@[expose] def lastIdx {N : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) : Fin N :=
  ⟨N - 1, by have := 𝒯.two_le; omega⟩

/-- At `𝒯.lastIdx`, `𝒯.nodes` equals `Tf`. -/
@[simp]
lemma nodes_lastIdx {N : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) : 𝒯.nodes 𝒯.lastIdx = Tf :=
  𝒯.last_eq

/-- Every strict time grid on `[0, T_f]` implies `0 < T_f`. -/
lemma pos_Tf {N : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) : 0 < Tf := by
  calc (0 : ℝ) = 𝒯.nodes ⟨0, 𝒯.pos_N⟩ := 𝒯.zero_eq.symm
    _ < 𝒯.nodes 𝒯.lastIdx := 𝒯.strictMono (by
        change (0 : ℕ) < N - 1
        have := 𝒯.two_le; omega)
    _ = Tf := 𝒯.nodes_lastIdx

/-- Every node of `𝒯 : TimeGrid N Tf` lies in `[0, T_f]`. -/
lemma mem_Icc {N : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) (i : Fin N) : 𝒯.nodes i ∈ Icc 0 Tf := by
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = 𝒯.nodes ⟨0, 𝒯.pos_N⟩ := 𝒯.zero_eq.symm
      _ ≤ 𝒯.nodes i := 𝒯.strictMono.monotone (Nat.zero_le i.1)
  · calc 𝒯.nodes i ≤ 𝒯.nodes 𝒯.lastIdx := 𝒯.strictMono.monotone (by
          change i.1 ≤ N - 1; omega)
      _ = Tf := 𝒯.nodes_lastIdx

/-- The canonical `IntervalSubdivision 0 Tf` induced by `𝒯 : TimeGrid N Tf`. -/
@[expose] def toSubdivision {N : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) : IntervalSubdivision 0 Tf where
  n := N - 1
  hn := 𝒯.pos_subintervals
  pts := fun j ↦ 𝒯.nodes ⟨j.1, by have := 𝒯.two_le; omega⟩
  monotone := fun _ _ hij ↦ 𝒯.strictMono.monotone hij
  pts_zero := 𝒯.zero_eq
  pts_last := 𝒯.last_eq

/-- Strict monotonicity of the nodes of `𝒯.toSubdivision`. -/
lemma strictMono_toSubdivision {N : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) :
    StrictMono 𝒯.toSubdivision.pts :=
  fun _ _ hij ↦ 𝒯.strictMono hij

/-- Equidistant time grid on `[0, T_f]` with `N \ge 2` nodes `t_i = i \cdot T_f / (N - 1)`. -/
@[expose] noncomputable def equidistant (N : ℕ) (Tf : ℝ) (hN : 2 ≤ N) (hTf : 0 < Tf) :
    TimeGrid N Tf where
  two_le := hN
  nodes := fun i ↦ (i.1 : ℝ) * Tf / ((N - 1 : ℕ) : ℝ)
  zero_eq := by simp
  last_eq := by
    have hsub : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [mul_div_cancel_left₀ Tf hsub]
  strictMono := by
    intro i j hij
    have hsub : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hTf) hsub

/-- Nodal coordinate formula for `TimeGrid.equidistant`. -/
@[simp]
theorem equidistant_nodes (N : ℕ) (Tf : ℝ) (hN : 2 ≤ N) (hTf : 0 < Tf) (i : Fin N) :
    (equidistant N Tf hN hTf).nodes i = (i.1 : ℝ) * Tf / ((N - 1 : ℕ) : ℝ) := rfl

end TimeGrid

/-! ### 2. Continuous piecewise linear interpolation and grid sampling -/

section Interpolation

/-- Auxiliary step function taking nodal values `x (i, j)` at grid nodes `t_i` and `0` elsewhere. -/
@[expose] noncomputable def nodalCurve {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) (t : ℝ) (j : Fin d) : ℝ := by
  classical
  exact if h : ∃ i : Fin N, 𝒯.nodes i = t then x (h.choose, j) else 0

private lemma nodalCurve_node {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) (i : Fin N) (j : Fin d) :
    nodalCurve 𝒯 x (𝒯.nodes i) j = x (i, j) := by
  classical
  have hex : ∃ i' : Fin N, 𝒯.nodes i' = 𝒯.nodes i := ⟨i, rfl⟩
  simp only [nodalCurve, hex, ↓reduceDIte]
  exact congrArg (fun k ↦ x (k, j)) (𝒯.strictMono.injective hex.choose_spec)

/-- Continuous piecewise linear interpolation `\mathbf{I}_{\mathcal{T}}(x)` of a discrete
interface data vector `x \in \mathbb{R}^{d N}` on a time grid `\mathcal{T} \in \mathbb{R}^N`. -/
@[expose] noncomputable def gridInterp {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) : ℝ → (Fin d → ℝ) :=
  𝒯.toSubdivision.piecewiseLinear (nodalCurve 𝒯 x)

/-- Unfolding formula for `gridInterp` at time `t`. -/
theorem gridInterp_apply {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) (t : ℝ) :
    gridInterp 𝒯 x t = 𝒯.toSubdivision.piecewiseLinear (nodalCurve 𝒯 x) t := rfl

/-- For every data vector `x`, the interpolant `gridInterp 𝒯 x` is continuous on `ℝ`. -/
theorem continuous_gridInterp {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) : Continuous (gridInterp 𝒯 x) :=
  𝒯.toSubdivision.continuous_piecewiseLinear (nodalCurve 𝒯 x)

/-- At every grid node `t_i = 𝒯.nodes i`, `gridInterp 𝒯 x` recovers the nodal value `x_i`. -/
@[simp, grind =]
theorem gridInterp_node {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) (i : Fin N) (j : Fin d) :
    gridInterp 𝒯 x (𝒯.nodes i) j = x (i, j) := by
  let idx : Fin (𝒯.toSubdivision.n + 1) :=
    ⟨i.1, by have := 𝒯.two_le; dsimp [TimeGrid.toSubdivision]; omega⟩
  have hpts : 𝒯.toSubdivision.pts idx = 𝒯.nodes i := rfl
  rw [gridInterp_apply, ← hpts, 𝒯.toSubdivision.piecewiseLinear_pts]
  exact nodalCurve_node 𝒯 x i j

/-- At `t = 0`, `gridInterp 𝒯 x` equals the initial nodal vector `x_0`. -/
@[simp]
theorem gridInterp_zero {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) (j : Fin d) :
    gridInterp 𝒯 x 0 j = x (⟨0, 𝒯.pos_N⟩, j) := by
  calc gridInterp 𝒯 x 0 j = gridInterp 𝒯 x (𝒯.nodes ⟨0, 𝒯.pos_N⟩) j := by rw [𝒯.zero_eq]
    _ = x (⟨0, 𝒯.pos_N⟩, j) := gridInterp_node 𝒯 x ⟨0, 𝒯.pos_N⟩ j

/-- At `t = T_f`, `gridInterp 𝒯 x` equals the final nodal vector `x_{N-1}`. -/
@[simp]
theorem gridInterp_last {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) (j : Fin d) :
    gridInterp 𝒯 x Tf j = x (𝒯.lastIdx, j) := by
  calc gridInterp 𝒯 x Tf j = gridInterp 𝒯 x (𝒯.nodes 𝒯.lastIdx) j := by rw [𝒯.nodes_lastIdx]
    _ = x (𝒯.lastIdx, j) := gridInterp_node 𝒯 x 𝒯.lastIdx j

/-- `gridInterp 𝒯` vanishes on the zero data vector. -/
@[simp]
theorem gridInterp_zero_data {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) :
    gridInterp 𝒯 (0 : Fin N × Fin d → ℝ) = 0 := by
  funext t j
  have hcurve : nodalCurve 𝒯 (0 : Fin N × Fin d → ℝ) = fun _ ↦ 0 := by
    classical
    funext s k
    simp [nodalCurve]
  rw [gridInterp_apply, hcurve, 𝒯.toSubdivision.piecewiseLinear_const]
  rfl

/-- `gridInterp 𝒯` is additive in the nodal data vector `x`. -/
theorem gridInterp_add {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x y : Fin N × Fin d → ℝ) :
    gridInterp 𝒯 (x + y) = gridInterp 𝒯 x + gridInterp 𝒯 y := by
  have hcurve : nodalCurve 𝒯 (x + y) = nodalCurve 𝒯 x + nodalCurve 𝒯 y := by
    classical
    funext s k
    simp only [nodalCurve, Pi.add_apply]
    split_ifs <;> simp
  funext t
  rw [gridInterp_apply, hcurve, 𝒯.toSubdivision.piecewiseLinear_add]
  rfl

/-- `gridInterp 𝒯` is `ℝ`-homogeneous in the nodal data vector `x`. -/
theorem gridInterp_smul {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (c : ℝ) (x : Fin N × Fin d → ℝ) :
    gridInterp 𝒯 (c • x) = c • gridInterp 𝒯 x := by
  have hcurve : nodalCurve 𝒯 (c • x) = c • nodalCurve 𝒯 x := by
    classical
    funext s k
    simp only [nodalCurve, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  funext t
  rw [gridInterp_apply, hcurve, 𝒯.toSubdivision.piecewiseLinear_smul]
  rfl

/-- Sampling `\mathbf{I}_{\mathcal{T}}(x)(\chi)` of the continuous interpolant on a target
time grid `\chi \in \mathbb{R}^{N_{\mathrm{dst}}}`. -/
@[expose] noncomputable def gridSample {N_src N_dst d : ℕ} {Tf : ℝ}
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf)
    (x : Fin N_src × Fin d → ℝ) : Fin N_dst × Fin d → ℝ :=
  fun p ↦ gridInterp 𝒯_src x (𝒯_dst.nodes p.1) p.2

/-- Unfolding formula for `gridSample`. -/
theorem gridSample_def {N_src N_dst d : ℕ} {Tf : ℝ}
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf)
    (x : Fin N_src × Fin d → ℝ) (p : Fin N_dst × Fin d) :
    gridSample 𝒯_src 𝒯_dst x p = gridInterp 𝒯_src x (𝒯_dst.nodes p.1) p.2 := rfl

/-- Sampling `gridInterp 𝒯 x` back onto the same grid `𝒯` is the identity map. -/
@[simp]
theorem gridSample_self {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) :
    gridSample 𝒯 𝒯 x = x := by
  funext ⟨i, j⟩
  exact gridInterp_node 𝒯 x i j

/-- At the final node of `𝒯_dst`, `gridSample 𝒯_src 𝒯_dst x` agrees with the final node of `x`
on `𝒯_src`. -/
theorem gridSample_last {N_src N_dst d : ℕ} {Tf : ℝ}
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf)
    (x : Fin N_src × Fin d → ℝ) (j : Fin d) :
    gridSample 𝒯_src 𝒯_dst x (𝒯_dst.lastIdx, j) = x (𝒯_src.lastIdx, j) := by
  rw [gridSample_def, 𝒯_dst.nodes_lastIdx, gridInterp_last]

/-- General continuous grid interpolation operator `\mathbf{I}_{\mathcal{T}}(x)`
(Definition 2 of `waveformIterations.tex`, lines 30–32), mapping a time grid
`\mathcal{T} \in \mathbb{R}^N` on `[0, T_f]` and nodal data `x \in \mathbb{R}^{d N}` to a
continuous function on `[0, T_f]` that interpolates `x` at every grid node `t_i`. -/
structure ContinuousGridInterpolator (d : ℕ) (Tf : ℝ) where
  /-- Continuous interpolant `\mathbf{I}_{\mathcal{T}}(x) : \mathbb{R} \to \mathbb{R}^d`. -/
  interp : ∀ {N : ℕ}, TimeGrid N Tf → (Fin N × Fin d → ℝ) → ℝ → (Fin d → ℝ)
  /-- Continuity of `\mathbf{I}_{\mathcal{T}}(x)` on `[0, T_f]`. -/
  continuousOn : ∀ {N : ℕ} (𝒯 : TimeGrid N Tf) (x : Fin N × Fin d → ℝ),
    ContinuousOn (interp 𝒯 x) (Icc 0 Tf)
  /-- Nodal interpolation condition `\mathbf{I}_{\mathcal{T}}(x)(t_i) = x_i`. -/
  node_eq : ∀ {N : ℕ} (𝒯 : TimeGrid N Tf) (x : Fin N × Fin d → ℝ) (i : Fin N) (j : Fin d),
    interp 𝒯 x (𝒯.nodes i) j = x (i, j)

namespace ContinuousGridInterpolator

/-- Grid sampling `\mathbf{I}_{\mathcal{T}}(x)(\chi)` of a general continuous interpolant on a
target time grid `\chi \in \mathbb{R}^{N_{\mathrm{dst}}}`. -/
@[expose] def sample {N_src N_dst d : ℕ} {Tf : ℝ}
    (I : ContinuousGridInterpolator d Tf)
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf)
    (x : Fin N_src × Fin d → ℝ) : Fin N_dst × Fin d → ℝ :=
  fun p ↦ I.interp 𝒯_src x (𝒯_dst.nodes p.1) p.2

/-- Sampling a general continuous interpolant back onto the same grid `𝒯` is the identity map. -/
@[simp]
theorem sample_self {N d : ℕ} {Tf : ℝ}
    (I : ContinuousGridInterpolator d Tf) (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) :
    I.sample 𝒯 𝒯 x = x := by
  funext ⟨i, j⟩
  exact I.node_eq 𝒯 x i j

/-- Sampling a general continuous interpolant at the final node `t_{N_{\mathrm{dst}}-1} = T_f`
recovers the final nodal vector on `𝒯_src`. -/
theorem sample_last {N_src N_dst d : ℕ} {Tf : ℝ}
    (I : ContinuousGridInterpolator d Tf)
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf)
    (x : Fin N_src × Fin d → ℝ) (j : Fin d) :
    I.sample 𝒯_src 𝒯_dst x (𝒯_dst.lastIdx, j) = x (𝒯_src.lastIdx, j) := by
  calc I.sample 𝒯_src 𝒯_dst x (𝒯_dst.lastIdx, j)
      = I.interp 𝒯_src x Tf j := by rw [sample, 𝒯_dst.nodes_lastIdx]
    _ = I.interp 𝒯_src x (𝒯_src.nodes 𝒯_src.lastIdx) j :=
        congrArg (fun t ↦ I.interp 𝒯_src x t j) 𝒯_src.nodes_lastIdx.symm
    _ = x (𝒯_src.lastIdx, j) := I.node_eq 𝒯_src x 𝒯_src.lastIdx j

/-- Continuous piecewise linear interpolation `gridInterp` as a `ContinuousGridInterpolator`
(matching the linear interpolation specialization of Section 3.3, `QuasiNewton.tex`, line 110). -/
@[expose] noncomputable def piecewiseLinear (d : ℕ) (Tf : ℝ) :
    ContinuousGridInterpolator d Tf where
  interp := @fun _ 𝒯 x ↦ gridInterp 𝒯 x
  continuousOn := fun 𝒯 x ↦ (continuous_gridInterp 𝒯 x).continuousOn
  node_eq := fun 𝒯 x i j ↦ gridInterp_node 𝒯 x i j

@[simp]
theorem piecewiseLinear_interp {N d : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf)
    (x : Fin N × Fin d → ℝ) :
    (piecewiseLinear d Tf).interp 𝒯 x = gridInterp 𝒯 x := rfl

@[simp]
theorem piecewiseLinear_sample {N_src N_dst d : ℕ} {Tf : ℝ}
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf)
    (x : Fin N_src × Fin d → ℝ) :
    (piecewiseLinear d Tf).sample 𝒯_src 𝒯_dst x = gridSample 𝒯_src 𝒯_dst x := rfl

end ContinuousGridInterpolator

/-! ### 3. Linear interpolation matrices `\Phi` and `\Theta` -/

/-- The interpolation matrix `\Phi_{\mathcal{T}_{\mathrm{src}}, \mathcal{T}_{\mathrm{dst}}} \in
\mathbb{R}^{(N_{\mathrm{dst}} d) \times (N_{\mathrm{src}} d)}` representing the piecewise linear
grid sampling operator
`\mathbf{I}_{\mathcal{T}_{\mathrm{src}}}(\cdot)(\mathcal{T}_{\mathrm{dst}})`. -/
@[expose] noncomputable def interpMatrix {N_src N_dst : ℕ} {Tf : ℝ}
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf) (d : ℕ) :
    Matrix (Fin N_dst × Fin d) (Fin N_src × Fin d) ℝ :=
  Matrix.of fun p q ↦ gridSample 𝒯_src 𝒯_dst (Pi.single q 1) p

/-- Entrywise evaluation formula for `interpMatrix`. -/
@[simp]
theorem interpMatrix_apply {N_src N_dst : ℕ} {Tf : ℝ}
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf) (d : ℕ)
    (p : Fin N_dst × Fin d) (q : Fin N_src × Fin d) :
    interpMatrix 𝒯_src 𝒯_dst d p q = gridSample 𝒯_src 𝒯_dst (Pi.single q 1) p := rfl

/-- Matrix-vector multiplication by `interpMatrix 𝒯_src 𝒯_dst d` evaluates `gridSample`. -/
theorem interpMatrix_mulVec {N_src N_dst d : ℕ} {Tf : ℝ}
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf)
    (x : Fin N_src × Fin d → ℝ) :
    interpMatrix 𝒯_src 𝒯_dst d *ᵥ x = gridSample 𝒯_src 𝒯_dst x := by
  have hlin : gridSample 𝒯_src 𝒯_dst x =
      ∑ q : Fin N_src × Fin d, x q • gridSample 𝒯_src 𝒯_dst (Pi.single q 1) := by
    have hx : x = ∑ q : Fin N_src × Fin d, x q • (Pi.single q (1 : ℝ)) := by
      funext r
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    funext p
    have hsum : ∀ (S : Finset (Fin N_src × Fin d)),
        gridInterp 𝒯_src (∑ q ∈ S, x q • Pi.single q (1 : ℝ)) (𝒯_dst.nodes p.1) p.2 =
          ∑ q ∈ S, x q * gridInterp 𝒯_src (Pi.single q (1 : ℝ)) (𝒯_dst.nodes p.1) p.2 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, gridInterp_add, gridInterp_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, Finset.sum_insert ha]
    simpa [gridSample_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum Finset.univ
  funext p
  rw [hlin, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [interpMatrix, Matrix.of_apply, mul_comm]

/-- When source and destination grids coincide, `interpMatrix 𝒯 𝒯 d` is the identity matrix. -/
@[simp]
theorem interpMatrix_self {N : ℕ} {Tf : ℝ} (𝒯 : TimeGrid N Tf) (d : ℕ) :
    interpMatrix 𝒯 𝒯 d = 1 := by
  ext p q
  simp [interpMatrix, Matrix.of_apply, gridSample_self, Pi.single_apply, Matrix.one_apply]

/-- Final-time-step projection matrix `G = [0 \ \dots \ 0 \ I_d] \in \mathbb{R}^{d \times (N d)}`
extracting the `d`-dimensional interface vector at the final grid node `t_{N-1} = T_f`. -/
@[expose] def lastStepExtract (N d : ℕ) (hN : 0 < N) : Matrix (Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun j q ↦ if q = (⟨N - 1, by omega⟩, j) then 1 else 0

/-- Multiplying `lastStepExtract N d hN` by a vector `v` extracts its final `d`-block. -/
theorem lastStepExtract_mulVec (N d : ℕ) (hN : 0 < N) (v : Fin N × Fin d → ℝ) (j : Fin d) :
    (lastStepExtract N d hN *ᵥ v) j = v (⟨N - 1, by omega⟩, j) := by
  simp [lastStepExtract, Matrix.mulVec, dotProduct]

/-- For any two time grids `\mathcal{T}_{\mathrm{src}}` and `\mathcal{T}_{\mathrm{dst}}` on
`[0, T_f]`, the interpolation matrix `\Phi` preserves the final time step:
`G_{\mathrm{dst}} \Phi_{\mathrm{src}, \mathrm{dst}} = G_{\mathrm{src}}`. -/
theorem lastStepExtract_mul_interpMatrix {N_src N_dst : ℕ} {Tf : ℝ}
    (𝒯_src : TimeGrid N_src Tf) (𝒯_dst : TimeGrid N_dst Tf) (d : ℕ) :
    lastStepExtract N_dst d 𝒯_dst.pos_N * interpMatrix 𝒯_src 𝒯_dst d =
      lastStepExtract N_src d 𝒯_src.pos_N := by
  ext j q
  rw [Matrix.mul_apply, Finset.sum_eq_single (𝒯_dst.lastIdx, j)]
  · simp only [lastStepExtract, interpMatrix, Matrix.of_apply]
    rw [gridSample_last 𝒯_src 𝒯_dst (Pi.single q 1) j]
    simp only [Pi.single_apply, eq_comm]
    split_ifs <;> simp_all [TimeGrid.lastIdx]
  · intro b _ hb
    simp only [lastStepExtract, Matrix.of_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro h
    exact False.elim (hb h)
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

end Interpolation

end Papers.arxiv_2502_03265
