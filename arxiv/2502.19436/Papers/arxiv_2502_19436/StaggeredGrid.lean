module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Yang, Fabrice Deluzet, "Multiscale
   numerical methods for isothermal fluid models of confined plasmas", arXiv:2502.19436 (v1),
   https://arxiv.org/abs/2502.19436v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.Order.Field

/-!
# Staggered Space Discretization, Elliptic Realization, and Collocated Comparison

Discrete spatial operators on an `Nx × Ny` staggered mesh along the magnetic-field aligned
direction, acoustic-free Rusanov upwinding, symmetric positive-definite parallel elliptic matrices,
and collocated truncation-error comparison under standard Lean axioms (`arXiv:2502.19436v1`).

## Main declarations
- **Mesh & telescoping**: `staggeredInteriorGradY`, `staggeredDivY`, `extendZeroBottomFlux`,
  `eq_dy_mul_sum_staggeredDivY_of_zero_bottom`, `norm_le_ny_mul_dy_mul_norm_staggeredDivY`.
- **Upwinding**: `rusanovViscosityEdgeFlux`, `predictorDensityPar`, `predictorMomentumPar`,
  `sum_predictorDensityPar_eq_sum`, `rusanovViscosity_energy_dissipation_nonneg`.
- **Elliptic SPD**: `staggeredActiveGradY`, `staggeredGradMatrix`, `negStaggeredEllipticMatrix`,
  `posDef_negStaggeredEllipticMatrix`, `isStrictlyPositive_toEuclideanLin_of_posDef`.
- **Collocated**: `collocatedGrad1D`, `abs_collocated_electric_force_commutator_le`,
  `collocated_boltzmann_defect_exp_pos`, `tendsto_collocated_boltzmann_drift_error_atTop`.

## Source correspondence
`paper-arxiv.tex` (`arXiv:2502.19436v1`): Section 3.1–3.2 (Definition 3.1 / Eq. (3.6),
lines 339–346; Hypothesis 3.1, lines 348–350; Eqs. (3.9d)–(3.9e), lines 454–456; Definitions
3.4–3.5 / Eqs. (3.10a)–(3.11), lines 460–488; Remark 3.2 / Eqs. (3.20)–(3.21), lines 609–618;
and Remark 3.3 / Eqs. (3.23a)–(3.24), lines 631–656).

## Formalization Notes
Definition 3.1 (`paper-arxiv.tex:343`, Eq. (3.6)) prints
`-Δ_∥ f := -∇_∥ · (n_e^k ∇_∥ f)` instead of the unweighted Laplacian `-∇_∥ · (∇_∥ f)` used
throughout Eqs. (2.3e), (3.1a), (3.9a), and (3.26a); `negParallelLaplacianMatrix` formalizes the
unweighted staggered Laplacian.
-/

public section

namespace Papers.arxiv_2502_19436
open scoped BigOperators Topology Matrix

/-! ### 1. Staggered Space Discretization -/

/-- Discrete parallel gradient on interior staggered edges `Fin Nx × Fin (Ny - 1)`. -/
noncomputable def staggeredInteriorGradY {Nx Ny : ℕ} (dy : ℝ) (ψ : Fin Nx × Fin Ny → ℝ)
    (p : Fin Nx × Fin (Ny - 1)) : ℝ :=
  (ψ (p.1, ⟨p.2.1 + 1, by omega⟩) - ψ (p.1, ⟨p.2.1, by omega⟩)) / dy
@[simp] theorem staggeredInteriorGradY_apply {Nx Ny : ℕ} (dy : ℝ) (ψ : Fin Nx × Fin Ny → ℝ)
    (p : Fin Nx × Fin (Ny - 1)) : staggeredInteriorGradY dy ψ p =
      (ψ (p.1, ⟨p.2.1 + 1, by omega⟩) - ψ (p.1, ⟨p.2.1, by omega⟩)) / dy := by rfl
/-- Centered staggered parallel divergence `(q_{i, j+1/2} - q_{i, j-1/2}) / dy` on cell centers. -/
noncomputable def staggeredDivY {Nx Ny : ℕ} (dy : ℝ) (q : Fin Nx × Fin (Ny + 1) → ℝ)
    (p : Fin Nx × Fin Ny) : ℝ := (q (p.1, p.2.succ) - q (p.1, p.2.castSucc)) / dy
@[simp] theorem staggeredDivY_apply {Nx Ny : ℕ} (dy : ℝ) (q : Fin Nx × Fin (Ny + 1) → ℝ)
    (p : Fin Nx × Fin Ny) : staggeredDivY dy q p =
      (q (p.1, p.2.succ) - q (p.1, p.2.castSucc)) / dy := by rfl
/-- Restriction of a full parallel edge field to interior edges `Fin Nx × Fin (Ny - 1)`. -/
def restrictInteriorEdges {Nx Ny : ℕ} (q : Fin Nx × Fin (Ny + 1) → ℝ)
    (p : Fin Nx × Fin (Ny - 1)) : ℝ := q (p.1, ⟨p.2.1 + 1, by omega⟩)
@[simp] theorem restrictInteriorEdges_apply {Nx Ny : ℕ} (q : Fin Nx × Fin (Ny + 1) → ℝ)
    (p : Fin Nx × Fin (Ny - 1)) : restrictInteriorEdges q p =
      q (p.1, ⟨p.2.1 + 1, by omega⟩) := by rfl
/-- Full edge fields matching interior centered differences restrict to `staggeredInteriorGradY`. -/
theorem restrictInteriorEdges_eq_staggeredInteriorGradY {Nx Ny : ℕ} {dy : ℝ}
    {q : Fin Nx × Fin (Ny + 1) → ℝ} {ψ : Fin Nx × Fin Ny → ℝ}
    (hq : ∀ (i : Fin Nx) (k : Fin (Ny - 1)), q (i, ⟨k.1 + 1, by omega⟩) =
      (ψ (i, ⟨k.1 + 1, by omega⟩) - ψ (i, ⟨k.1, by omega⟩)) / dy) :
    restrictInteriorEdges q = staggeredInteriorGradY dy ψ := by ext ⟨i, k⟩; exact hq i k
/-- Zero-bottom-flux extension embedding active parallel edge fluxes into full edge fields. -/
def extendZeroBottomFlux {Nx Ny : ℕ} (Q : Fin Nx × Fin Ny → ℝ) (e : Fin Nx × Fin (Ny + 1)) : ℝ :=
  if _h : e.2.1 = 0 then 0 else Q (e.1, ⟨e.2.1 - 1, by omega⟩)
@[simp] theorem extendZeroBottomFlux_zero {Nx Ny : ℕ} (Q : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) :
    extendZeroBottomFlux Q (i, 0) = 0 := by simp [extendZeroBottomFlux]
@[simp] theorem extendZeroBottomFlux_succ {Nx Ny : ℕ} (Q : Fin Nx × Fin Ny → ℝ) (i : Fin Nx)
    (j : Fin Ny) : extendZeroBottomFlux Q (i, j.succ) = Q (i, j) := by simp [extendZeroBottomFlux]
/-- Cell-wise formula for the staggered divergence of a zero-bottom-flux extended edge field. -/
theorem staggeredDivY_extendZeroBottomFlux {Nx Ny : ℕ} (dy : ℝ) (Q : Fin Nx × Fin Ny → ℝ)
    (p : Fin Nx × Fin Ny) : staggeredDivY dy (extendZeroBottomFlux Q) p =
      if _h : p.2.1 = 0 then Q p / dy else (Q p - Q (p.1, ⟨p.2.1 - 1, by omega⟩)) / dy := by
  rcases p with ⟨i, j⟩; rw [staggeredDivY_apply, extendZeroBottomFlux_succ]
  by_cases hj : j.1 = 0 <;> simp [extendZeroBottomFlux, hj]

/-! ### 2. Discrete Telescoping and Sharp `ℓ^∞` Estimates under Zero Bottom Flux -/

private lemma sum_filter_le_sub_of_zero_bottom {Nx Ny : ℕ}
    {q : Fin Nx × Fin (Ny + 1) → ℝ} (hq0 : ∀ i, q (i, 0) = 0) (i : Fin Nx) :
    ∀ (m : ℕ) (hm : m < Ny), ∑ j ∈ Finset.univ.filter (fun j : Fin Ny ↦ j ≤ ⟨m, hm⟩),
      (q (i, j.succ) - q (i, j.castSucc)) = q (i, (⟨m, hm⟩ : Fin Ny).succ)
  | 0, hm => by
      rw [show Finset.univ.filter (fun j : Fin Ny ↦ j ≤ ⟨0, hm⟩) = {⟨0, hm⟩} by
            ext j; simp [Fin.le_def, Fin.ext_iff],
        Finset.sum_singleton, show (⟨0, hm⟩ : Fin Ny).castSucc = 0 by ext; simp, hq0 i, sub_zero]
  | m + 1, hm1 => by
      let hm : m < Ny := by omega
      rw [show Finset.univ.filter (fun j : Fin Ny ↦ j ≤ ⟨m + 1, hm1⟩) =
            insert ⟨m + 1, hm1⟩ (Finset.univ.filter (fun j : Fin Ny ↦ j ≤ ⟨m, hm⟩)) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff]; omega,
        Finset.sum_insert (by simp [Fin.le_def]), sum_filter_le_sub_of_zero_bottom hq0 i m hm,
        show (⟨m + 1, hm1⟩ : Fin Ny).castSucc = (⟨m, hm⟩ : Fin Ny).succ by ext; simp,
        sub_add_cancel]

/-- Exact partial-sum telescoping identity under zero bottom flux `q (i, 0) = 0`. -/
theorem eq_dy_mul_sum_staggeredDivY_of_zero_bottom {Nx Ny : ℕ} {dy : ℝ} (hdy : dy ≠ 0)
    {q : Fin Nx × Fin (Ny + 1) → ℝ} (hq0 : ∀ i, q (i, 0) = 0) (i : Fin Nx) (J : Fin Ny) :
    q (i, J.succ) =
      dy * ∑ j ∈ Finset.univ.filter (fun j : Fin Ny ↦ j ≤ J), staggeredDivY dy q (i, j) := by
  rw [Finset.mul_sum, Finset.sum_congr rfl fun _ _ ↦ by
    rw [staggeredDivY_apply, mul_div_cancel₀ _ hdy], sum_filter_le_sub_of_zero_bottom hq0 i J.1 J.2]
/-- Partial-sum telescoping specialized to active edge fields extended by zero bottom flux. -/
theorem apply_eq_dy_mul_sum_staggeredDivY_extendZeroBottomFlux {Nx Ny : ℕ} {dy : ℝ}
    (hdy : dy ≠ 0) (Q : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) (J : Fin Ny) :
    Q (i, J) = dy * ∑ j ∈ Finset.univ.filter (fun j : Fin Ny ↦ j ≤ J),
      staggeredDivY dy (extendZeroBottomFlux Q) (i, j) := by
  simpa using eq_dy_mul_sum_staggeredDivY_of_zero_bottom hdy (extendZeroBottomFlux_zero Q) i J

/-- Sharp `ℓ^∞` bound controlling `Q` by `Ny * dy` times the `ℓ^∞` norm of its divergence. -/
theorem norm_le_ny_mul_dy_mul_norm_staggeredDivY {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dy : ℝ} (hdy : 0 < dy) (Q : Fin Nx × Fin Ny → ℝ) :
    ‖Q‖ ≤ (Ny : ℝ) * dy * ‖staggeredDivY dy (extendZeroBottomFlux Q)‖ := by
  let R := staggeredDivY dy (extendZeroBottomFlux Q)
  rw [pi_norm_le_iff_of_nonempty]; rintro ⟨i, J⟩
  rw [Real.norm_eq_abs, apply_eq_dy_mul_sum_staggeredDivY_extendZeroBottomFlux hdy.ne' Q i J,
    abs_mul, abs_of_pos hdy]
  let S := Finset.univ.filter (fun j : Fin Ny ↦ j ≤ J)
  have hsum : |∑ j ∈ S, R (i, j)| ≤ ∑ _j ∈ S, ‖R‖ :=
    (Finset.abs_sum_le_sum_abs (fun j ↦ R (i, j)) S).trans <|
      Finset.sum_le_sum fun j _ ↦ (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm R (i, j))
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (S.card : ℝ) ≤ Ny := by exact_mod_cast S.card_le_univ.trans_eq (Fintype.card_fin Ny)
  nlinarith [norm_nonneg R, mul_le_mul_of_nonneg_left hsum hdy.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hdy.le) (norm_nonneg R)]

/-- Linear cumulative edge-flux profile realizing uniform cell divergence `r`. -/
theorem staggeredDivY_extendZeroBottomFlux_linearProfile {Nx Ny : ℕ} {dy : ℝ} (hdy : dy ≠ 0)
    (r : ℝ) : staggeredDivY dy
      (extendZeroBottomFlux (fun p : Fin Nx × Fin Ny ↦ ((p.2.1 + 1 : ℝ) * dy) * r)) =
      fun _ ↦ r := by
  ext ⟨i, j⟩; rw [staggeredDivY_extendZeroBottomFlux]; split_ifs with hj <;> dsimp at hj ⊢
  · rw [hj]; field_simp; ring
  · rw [show (↑(j.1 - 1) : ℝ) = (j.1 : ℝ) - 1 by exact_mod_cast Nat.cast_pred (by omega)]
    field_simp; ring
/-- Sharpness of `norm_le_ny_mul_dy_mul_norm_staggeredDivY` on constant-residual profiles. -/
theorem norm_eq_ny_mul_dy_mul_norm_of_const_residual {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dy : ℝ} (hdy : 0 < dy) {Q : Fin Nx × Fin Ny → ℝ} (r : ℝ)
    (hR : staggeredDivY dy (extendZeroBottomFlux Q) = fun _ ↦ r) :
    ‖Q‖ = (Ny : ℝ) * dy * |r| ∧
      ‖Q‖ = (Ny : ℝ) * dy * ‖staggeredDivY dy (extendZeroBottomFlux Q)‖ := by
  let pTop : Fin Nx × Fin Ny := (⟨0, NeZero.pos _⟩, ⟨Ny - 1, Nat.sub_lt (NeZero.pos _) zero_lt_one⟩)
  have hup : ‖Q‖ ≤ (Ny : ℝ) * dy * |r| := by
    simpa [hR] using norm_le_ny_mul_dy_mul_norm_staggeredDivY hdy Q
  have htel := apply_eq_dy_mul_sum_staggeredDivY_extendZeroBottomFlux hdy.ne' Q pTop.1 pTop.2
  rw [Finset.filter_true_of_mem fun j _ ↦ by simp [Fin.le_def, pTop]; omega,
    hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htel
  have hp := norm_le_pi_norm Q pTop
  rw [Real.norm_eq_abs, show Q pTop = (Ny : ℝ) * dy * r by linarith, abs_mul,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg Ny) hdy.le)] at hp
  exact ⟨le_antisymm hup hp, by simp [le_antisymm hup hp, hR]⟩

/-- Pointwise `O(dy)` flux estimate under bounded cumulative residual partial sums. -/
theorem abs_le_mul_dy_abs_of_partialSum_le {Nx Ny : ℕ} {dy C : ℝ} (hdy : 0 < dy)
    {Q : Fin Nx × Fin Ny → ℝ} (hsum : ∀ (i : Fin Nx) (J : Fin Ny),
      |∑ j ∈ Finset.univ.filter (fun j : Fin Ny ↦ j ≤ J),
        staggeredDivY dy (extendZeroBottomFlux Q) (i, j)| ≤
        C * |staggeredDivY dy (extendZeroBottomFlux Q) (i, J)|) (i : Fin Nx) (J : Fin Ny) :
    |Q (i, J)| ≤ C * dy * |staggeredDivY dy (extendZeroBottomFlux Q) (i, J)| := by
  rw [apply_eq_dy_mul_sum_staggeredDivY_extendZeroBottomFlux hdy.ne' Q i J, abs_mul, abs_of_pos hdy]
  linarith [mul_le_mul_of_nonneg_left (hsum i J) hdy.le]
/-- Global `ℓ^∞` `O(dy)` flux estimate under bounded cumulative residual partial sums. -/
theorem norm_le_mul_dy_norm_of_partialSum_le {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {dy C : ℝ}
    (hdy : 0 < dy) (hC : 0 ≤ C) {Q : Fin Nx × Fin Ny → ℝ} (hsum : ∀ (i : Fin Nx) (J : Fin Ny),
      |∑ j ∈ Finset.univ.filter (fun j : Fin Ny ↦ j ≤ J),
        staggeredDivY dy (extendZeroBottomFlux Q) (i, j)| ≤
        C * |staggeredDivY dy (extendZeroBottomFlux Q) (i, J)|) :
    ‖Q‖ ≤ C * dy * ‖staggeredDivY dy (extendZeroBottomFlux Q)‖ := by
  let R := staggeredDivY dy (extendZeroBottomFlux Q)
  rw [pi_norm_le_iff_of_nonempty]; rintro ⟨i, J⟩; rw [Real.norm_eq_abs]
  exact (abs_le_mul_dy_abs_of_partialSum_le hdy hsum i J).trans <|
    mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm R (i, J)))
      (mul_nonneg hC hdy.le)

/-! ### 3. Local Lax–Friedrichs (Rusanov) Flux Upwinding -/

/-- Local Lax–Friedrichs (Rusanov) artificial viscosity edge flux `(β_h^k ∇_∥ ψ)_{i, j+1/2}`. -/
noncomputable def rusanovViscosityEdgeFlux {Nx Ny : ℕ} (uPar : Fin Nx × Fin (Ny + 1) → ℝ)
    (ψ : Fin Nx × Fin Ny → ℝ) (e : Fin Nx × Fin (Ny + 1)) : ℝ :=
  if h : 0 < e.2.1 ∧ e.2.1 < Ny then
    (1 / 2) * |uPar e| * (ψ (e.1, ⟨e.2.1, h.2⟩) - ψ (e.1, ⟨e.2.1 - 1, by omega⟩)) else 0
@[simp] theorem rusanovViscosityEdgeFlux_zero {Nx Ny : ℕ} (uPar : Fin Nx × Fin (Ny + 1) → ℝ)
    (ψ : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) :
    rusanovViscosityEdgeFlux uPar ψ (i, 0) = 0 := by simp [rusanovViscosityEdgeFlux]
@[simp] theorem rusanovViscosityEdgeFlux_last {Nx Ny : ℕ} (uPar : Fin Nx × Fin (Ny + 1) → ℝ)
    (ψ : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) :
    rusanovViscosityEdgeFlux uPar ψ (i, Fin.last Ny) = 0 := by simp [rusanovViscosityEdgeFlux]
@[simp] theorem rusanovViscosityEdgeFlux_interior_apply {Nx Ny : ℕ}
    (uPar : Fin Nx × Fin (Ny + 1) → ℝ) (ψ : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) (k : Fin (Ny - 1)) :
    rusanovViscosityEdgeFlux uPar ψ (i, ⟨k.1 + 1, by omega⟩) = (1 / 2) *
      |uPar (i, ⟨k.1 + 1, by omega⟩)| * (ψ (i, ⟨k.1 + 1, by omega⟩) - ψ (i, ⟨k.1, by omega⟩)) := by
  simp [rusanovViscosityEdgeFlux, show 0 < k.1 + 1 ∧ k.1 + 1 < Ny from ⟨Nat.succ_pos _, by omega⟩]
/-- Interior-edge factorization relating `rusanovViscosityEdgeFlux` to `staggeredInteriorGradY`. -/
theorem rusanovViscosityEdgeFlux_interior {Nx Ny : ℕ} {dy : ℝ} (hdy : dy ≠ 0)
    (uPar : Fin Nx × Fin (Ny + 1) → ℝ) (ψ : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) (k : Fin (Ny - 1)) :
    rusanovViscosityEdgeFlux uPar ψ (i, ⟨k.1 + 1, by omega⟩) =
      (dy / 2) * |uPar (i, ⟨k.1 + 1, by omega⟩)| * staggeredInteriorGradY dy ψ (i, k) := by
  rw [rusanovViscosityEdgeFlux_interior_apply, staggeredInteriorGradY_apply]; field_simp

/-- Explicit parallel predictor density update `ñ_{e,h}^k` with Rusanov artificial viscosity. -/
noncomputable def predictorDensityPar {Nx Ny : ℕ} (dt dy : ℝ) (ne : Fin Nx × Fin Ny → ℝ)
    (qPar uPar : Fin Nx × Fin (Ny + 1) → ℝ) (v : Fin Nx × Fin Ny → ℝ) (p : Fin Nx × Fin Ny) : ℝ :=
  ne p - dt * staggeredDivY dy qPar p - dt * staggeredDivY dy (rusanovViscosityEdgeFlux uPar v) p
@[simp] theorem predictorDensityPar_apply {Nx Ny : ℕ} (dt dy : ℝ) (ne : Fin Nx × Fin Ny → ℝ)
    (qPar uPar : Fin Nx × Fin (Ny + 1) → ℝ) (v : Fin Nx × Fin Ny → ℝ) (p : Fin Nx × Fin Ny) :
    predictorDensityPar dt dy ne qPar uPar v p = ne p - dt * staggeredDivY dy qPar p -
      dt * staggeredDivY dy (rusanovViscosityEdgeFlux uPar v) p := by rfl
/-- Explicit parallel predictor momentum update with Rusanov density-gradient viscosity. -/
noncomputable def predictorMomentumPar {Nx Ny : ℕ} (dt dy : ℝ) (mom : Fin Nx × Fin Ny → ℝ)
    (cFlux uPar : Fin Nx × Fin (Ny + 1) → ℝ) (ne : Fin Nx × Fin Ny → ℝ) (p : Fin Nx × Fin Ny) : ℝ :=
  mom p - dt * staggeredDivY dy cFlux p - dt * staggeredDivY dy (rusanovViscosityEdgeFlux uPar ne) p
@[simp] theorem predictorMomentumPar_apply {Nx Ny : ℕ} (dt dy : ℝ) (mom : Fin Nx × Fin Ny → ℝ)
    (cFlux uPar : Fin Nx × Fin (Ny + 1) → ℝ) (ne : Fin Nx × Fin Ny → ℝ) (p : Fin Nx × Fin Ny) :
    predictorMomentumPar dt dy mom cFlux uPar ne p = mom p - dt * staggeredDivY dy cFlux p -
      dt * staggeredDivY dy (rusanovViscosityEdgeFlux uPar ne) p := by rfl

private lemma sum_mul_sub_of_boundary_zero : ∀ {n : ℕ} (a : Fin n → ℝ) (V : Fin (n + 1) → ℝ),
    V 0 = 0 → V (Fin.last n) = 0 → ∑ j : Fin n, a j * (V j.succ - V j.castSucc) =
      -∑ k : Fin (n - 1), (a ⟨k.1 + 1, by omega⟩ - a ⟨k.1, by omega⟩) * V ⟨k.1 + 1, by omega⟩
  | 0, _, _, _, _ => by simp
  | m + 1, a, V, h0, hN => by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun j : Fin (m + 1) ↦ a j * V j.castSucc),
        Fin.succ_last, Fin.castSucc_zero, hN, h0, mul_zero, mul_zero, add_zero, zero_add,
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Fin.castSucc_succ],
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        dsimp [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]; ring

/-- Column-wise discrete mass conservation under zero physical boundary fluxes at `y = 0, 1`. -/
theorem sum_predictorDensityPar_eq_sum {Nx Ny : ℕ} (dt dy : ℝ) (ne : Fin Nx × Fin Ny → ℝ)
    (qPar uPar : Fin Nx × Fin (Ny + 1) → ℝ) (viscField : Fin Nx × Fin Ny → ℝ) (i : Fin Nx)
    (hq0 : qPar (i, 0) = 0) (hqN : qPar (i, Fin.last Ny) = 0) :
    ∑ j : Fin Ny, predictorDensityPar dt dy ne qPar uPar viscField (i, j) =
      ∑ j : Fin Ny, ne (i, j) := by
  have hdiv : ∀ (q : Fin Nx × Fin (Ny + 1) → ℝ), q (i, 0) = 0 → q (i, Fin.last Ny) = 0 →
      ∑ j : Fin Ny, staggeredDivY dy q (i, j) = 0 := fun q h0 hN ↦ by
    have h := sum_mul_sub_of_boundary_zero (fun _ : Fin Ny ↦ (1 : ℝ)) (fun e ↦ q (i, e)) h0 hN
    simp only [one_mul, sub_self, zero_mul, Finset.sum_const_zero, neg_zero] at h
    simp only [staggeredDivY_apply, ← Finset.sum_div, h, zero_div]
  simp only [predictorDensityPar_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiv qPar hq0 hqN,
    hdiv _ (rusanovViscosityEdgeFlux_zero _ _ i) (rusanovViscosityEdgeFlux_last _ _ i), mul_zero,
    sub_zero]
/-- Discrete energy dissipation inequality for the Rusanov artificial viscosity operator. -/
theorem rusanovViscosity_energy_dissipation_nonneg {Nx Ny : ℕ} {dy : ℝ} (hdy : 0 < dy)
    (uPar : Fin Nx × Fin (Ny + 1) → ℝ) (ψ : Fin Nx × Fin Ny → ℝ) :
    0 ≤ ∑ i : Fin Nx, ∑ j : Fin Ny,
      ψ (i, j) * (-staggeredDivY dy (rusanovViscosityEdgeFlux uPar ψ) (i, j)) := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let V : Fin (Ny + 1) → ℝ := fun e ↦ rusanovViscosityEdgeFlux uPar ψ (i, e)
  rw [show (∑ j : Fin Ny, ψ (i, j) * (-staggeredDivY dy (rusanovViscosityEdgeFlux uPar ψ) (i, j))) =
      (∑ j : Fin Ny, -(ψ (i, j) * (V j.succ - V j.castSucc))) / dy by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [staggeredDivY_apply, V]; ring,
    Finset.sum_neg_distrib, sum_mul_sub_of_boundary_zero (fun j ↦ ψ (i, j)) V
      (rusanovViscosityEdgeFlux_zero uPar ψ i) (rusanovViscosityEdgeFlux_last uPar ψ i),
    neg_neg, Finset.sum_div]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [show (ψ (i, ⟨k.1 + 1, by omega⟩) - ψ (i, ⟨k.1, by omega⟩)) * V ⟨k.1 + 1, by omega⟩ / dy =
      staggeredInteriorGradY dy ψ (i, k) * ((dy / 2) * |uPar (i, ⟨k.1 + 1, by omega⟩)| *
        staggeredInteriorGradY dy ψ (i, k)) by
    rw [show V ⟨k.1 + 1, by omega⟩ = _ from rusanovViscosityEdgeFlux_interior hdy.ne' uPar ψ i k,
      staggeredInteriorGradY_apply]; ring]
  nlinarith [sq_nonneg (staggeredInteriorGradY dy ψ (i, k)),
    show 0 ≤ (dy / 2) * |uPar (i, ⟨k.1 + 1, by omega⟩)| by positivity]

/-! ### 4. Discrete Elliptic Operators and Concrete SPD Realization -/

/-- Active staggered parallel gradient with homogeneous Dirichlet `ψ = 0` at `y = 1`. -/
noncomputable def staggeredActiveGradY {Nx Ny : ℕ} (dy : ℝ) (ψ : Fin Nx × Fin Ny → ℝ)
    (p : Fin Nx × Fin Ny) : ℝ :=
  if h : p.2.1 + 1 < Ny then (ψ (p.1, ⟨p.2.1 + 1, h⟩) - ψ p) / dy else -ψ p / dy
theorem staggeredActiveGradY_apply {Nx Ny : ℕ} (dy : ℝ) (ψ : Fin Nx × Fin Ny → ℝ)
    (p : Fin Nx × Fin Ny) : staggeredActiveGradY dy ψ p =
      if h : p.2.1 + 1 < Ny then (ψ (p.1, ⟨p.2.1 + 1, h⟩) - ψ p) / dy else -ψ p / dy := by rfl
/-- Interior restriction of extended `staggeredActiveGradY` recovers `staggeredInteriorGradY`. -/
@[simp] theorem restrictInteriorEdges_extendZeroBottomFlux_staggeredActiveGradY {Nx Ny : ℕ}
    (dy : ℝ) (ψ : Fin Nx × Fin Ny → ℝ) :
    restrictInteriorEdges (extendZeroBottomFlux (staggeredActiveGradY dy ψ)) =
      staggeredInteriorGradY dy ψ :=
  restrictInteriorEdges_eq_staggeredInteriorGradY fun i k ↦ by
    simp [extendZeroBottomFlux, staggeredActiveGradY, show k.1 + 1 < Ny by omega]
/-- Matrix representation of `staggeredActiveGradY dy` on `Fin Nx × Fin Ny → ℝ`. -/
noncomputable def staggeredGradMatrix (Nx Ny : ℕ) (dy : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ := Matrix.of fun p q ↦
  (if q = p then -1 / dy else 0) + if p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 then 1 / dy else 0
/-- Matrix-vector action of `staggeredGradMatrix` equals `staggeredActiveGradY`. -/
@[simp] theorem staggeredGradMatrix_mulVec {Nx Ny : ℕ} (dy : ℝ) (ψ : Fin Nx × Fin Ny → ℝ) :
    staggeredGradMatrix Nx Ny dy *ᵥ ψ = staggeredActiveGradY dy ψ := by
  ext p; simp only [Matrix.mulVec, dotProduct, staggeredGradMatrix, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    staggeredActiveGradY]
  split_ifs with h
  · rw [Finset.sum_eq_single (p.1, ⟨p.2.1 + 1, h⟩) (fun q _ hne ↦ ite_eq_right_iff.mpr
      fun ⟨h1, h2⟩ ↦ (hne (Prod.ext h1.symm (Fin.ext h2.symm))).elim) (by simp)]
    simp only [and_self, ite_true]; ring
  · rw [Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ (h (h2 ▸ q.2.2)).elim]; ring
/-- Discrete Gauss–Green adjointness under zero bottom boundary flux. -/
@[simp] theorem staggeredGradMatrix_transpose_mulVec {Nx Ny : ℕ} (dy : ℝ)
    (Q : Fin Nx × Fin Ny → ℝ) :
    (staggeredGradMatrix Nx Ny dy)ᵀ *ᵥ Q = -staggeredDivY dy (extendZeroBottomFlux Q) := by
  ext q; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, staggeredGradMatrix,
    Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.neg_apply, staggeredDivY_extendZeroBottomFlux]
  by_cases hq : q.2.1 = 0
  · rw [Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ by omega]
    simp only [hq, dite_true]; ring
  · let pPrev : Fin Nx × Fin Ny := (q.1, ⟨q.2.1 - 1, by omega⟩)
    rw [Finset.sum_eq_single pPrev (fun p _ hne ↦ ite_eq_right_iff.mpr
      fun ⟨h1, h2⟩ ↦ (hne (Prod.ext h1 (Fin.ext (by dsimp [pPrev]; omega)))).elim) (by simp)]
    have hcond : pPrev.1 = q.1 ∧ pPrev.2.1 + 1 = q.2.1 := ⟨rfl, by dsimp [pPrev]; omega⟩
    simp only [hq, dite_false, hcond, and_self, ite_true, pPrev]; ring
private lemma eq_zero_of_staggeredActiveGradY_eq_zero {Nx Ny : ℕ} {dy : ℝ} (hdy : dy ≠ 0)
    {ψ : Fin Nx × Fin Ny → ℝ} (hψ : staggeredActiveGradY dy ψ = 0) (i : Fin Nx) :
    ∀ (k : ℕ) (j : Fin Ny), Ny - 1 - j.1 = k → ψ (i, j) = 0
  | 0, j, _ => by
      simpa [staggeredActiveGradY_apply, show ¬ (j.1 + 1 < Ny) by omega, hdy] using
        congrFun hψ (i, j)
  | k + 1, j, _ => by
      have hj : j.1 + 1 < Ny := by omega
      have hn := eq_zero_of_staggeredActiveGradY_eq_zero hdy hψ i k ⟨j.1 + 1, hj⟩ (by simp; omega)
      have h0 := congrFun hψ (i, j)
      simp only [staggeredActiveGradY_apply, hj, dite_true, Pi.zero_apply, div_eq_zero_iff,
        hdy, or_false] at h0; linarith
/-- Injectivity of `staggeredGradMatrix.mulVec` for `dy ≠ 0`. -/
theorem staggeredGradMatrix_mulVec_injective {Nx Ny : ℕ} {dy : ℝ} (hdy : dy ≠ 0) :
    Function.Injective (staggeredGradMatrix Nx Ny dy).mulVec := fun ψ₁ ψ₂ h ↦ by
  ext ⟨i, j⟩; simpa [sub_eq_zero] using eq_zero_of_staggeredActiveGradY_eq_zero hdy (ψ := ψ₁ - ψ₂)
    (by rw [← staggeredGradMatrix_mulVec, Matrix.mulVec_sub, h, sub_self]) i (Ny - 1 - j.1) j rfl
/-- Negative weighted parallel staggered elliptic operator matrix `Gᵀ * diag(w) * G`. -/
noncomputable def negStaggeredEllipticMatrix (Nx Ny : ℕ) (dy : ℝ)
    (w : Fin Nx × Fin Ny → ℝ) : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  (staggeredGradMatrix Nx Ny dy)ᵀ * Matrix.diagonal w * staggeredGradMatrix Nx Ny dy
theorem negStaggeredEllipticMatrix_def (Nx Ny : ℕ) (dy : ℝ) (w : Fin Nx × Fin Ny → ℝ) :
    negStaggeredEllipticMatrix Nx Ny dy w =
      (staggeredGradMatrix Nx Ny dy)ᵀ * Matrix.diagonal w * staggeredGradMatrix Nx Ny dy := by rfl
/-- Discrete negative unweighted parallel Laplacian matrix `-Δ_∥^h`. -/
noncomputable def negParallelLaplacianMatrix (Nx Ny : ℕ) (dy : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ := negStaggeredEllipticMatrix Nx Ny dy (fun _ ↦ 1)
/-- Discrete negative density-weighted parallel elliptic operator matrix `-Δ_{∥, n_e^k}^h`. -/
noncomputable def negWeightedParallelLaplacianMatrix (Nx Ny : ℕ) (dy : ℝ) (w : Fin Nx × Fin Ny → ℝ)
    : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ := negStaggeredEllipticMatrix Nx Ny dy w
/-- Discrete negative temperature-weighted parallel elliptic operator matrix `-Δ_{∥, T_e}^h`. -/
noncomputable def negTempParallelLaplacianMatrix (Nx Ny : ℕ) (dy Te : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ := negStaggeredEllipticMatrix Nx Ny dy (fun _ ↦ Te)
/-- For constant electron temperature `Te`, `-Δ_{∥, T_e}^h = Te • (-Δ_∥^h)`. -/
@[simp] theorem negTempParallelLaplacianMatrix_eq_smul (Nx Ny : ℕ) (dy Te : ℝ) :
    negTempParallelLaplacianMatrix Nx Ny dy Te = Te • negParallelLaplacianMatrix Nx Ny dy := by
  simp only [negTempParallelLaplacianMatrix, negParallelLaplacianMatrix,
    negStaggeredEllipticMatrix_def, show Matrix.diagonal (fun _ : Fin Nx × Fin Ny ↦ Te) =
      Te • Matrix.diagonal (fun _ : Fin Nx × Fin Ny ↦ (1 : ℝ)) by ext; simp [Matrix.diagonal],
    Matrix.mul_smul, Matrix.smul_mul]
/-- Pointwise divergence-gradient action of `negStaggeredEllipticMatrix` on cell fields. -/
@[simp] theorem negStaggeredEllipticMatrix_mulVec {Nx Ny : ℕ} (dy : ℝ)
    (w ψ : Fin Nx × Fin Ny → ℝ) : negStaggeredEllipticMatrix Nx Ny dy w *ᵥ ψ =
      -staggeredDivY dy (extendZeroBottomFlux (fun p ↦ w p * staggeredActiveGradY dy ψ p)) := by
  rw [negStaggeredEllipticMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, staggeredGradMatrix_mulVec, funext (Matrix.mulVec_diagonal w _),
    staggeredGradMatrix_transpose_mulVec]
@[simp] theorem negParallelLaplacianMatrix_mulVec {Nx Ny : ℕ} (dy : ℝ)
    (ψ : Fin Nx × Fin Ny → ℝ) : negParallelLaplacianMatrix Nx Ny dy *ᵥ ψ =
      -staggeredDivY dy (extendZeroBottomFlux (staggeredActiveGradY dy ψ)) := by
  simp [negParallelLaplacianMatrix]
@[simp] theorem negWeightedParallelLaplacianMatrix_mulVec {Nx Ny : ℕ} (dy : ℝ)
    (neFace ψ : Fin Nx × Fin Ny → ℝ) : negWeightedParallelLaplacianMatrix Nx Ny dy neFace *ᵥ ψ =
      -staggeredDivY dy (extendZeroBottomFlux fun p ↦ neFace p * staggeredActiveGradY dy ψ p) := by
  rw [negWeightedParallelLaplacianMatrix, negStaggeredEllipticMatrix_mulVec]
/-- Symmetry of the weighted parallel staggered elliptic operator matrix. -/
theorem isSymm_negStaggeredEllipticMatrix (Nx Ny : ℕ) (dy : ℝ) (w : Fin Nx × Fin Ny → ℝ) :
    (negStaggeredEllipticMatrix Nx Ny dy w).IsSymm := by
  rw [Matrix.IsSymm, negStaggeredEllipticMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
/-- Concrete SPD realization of parallel discrete ellipticity for `dy ≠ 0` and `0 < w p`. -/
theorem posDef_negStaggeredEllipticMatrix {Nx Ny : ℕ} {dy : ℝ} (hdy : dy ≠ 0)
    {w : Fin Nx × Fin Ny → ℝ} (hw : ∀ p, 0 < w p) :
    (negStaggeredEllipticMatrix Nx Ny dy w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact isSymm_negStaggeredEllipticMatrix Nx Ny dy w, fun x hx ↦ ?_⟩
  let y := staggeredGradMatrix Nx Ny dy *ᵥ x
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp fun h0 : y = 0 ↦
    hx <| staggeredGradMatrix_mulVec_injective hdy (by simpa [y] using h0)
  have hquad : star x ⬝ᵥ (negStaggeredEllipticMatrix Nx Ny dy w *ᵥ x) =
      ∑ p : Fin Nx × Fin Ny, w p * (y p) ^ 2 := by
    rw [show star x ⬝ᵥ (negStaggeredEllipticMatrix Nx Ny dy w *ᵥ x) =
        x ⬝ᵥ ((staggeredGradMatrix Nx Ny dy)ᵀ *ᵥ (Matrix.diagonal w *ᵥ y)) by
      simp [negStaggeredEllipticMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, y],
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  exact Finset.sum_pos' (fun p _ ↦ mul_nonneg (hw p).le (sq_nonneg (y p)))
    ⟨p₀, Finset.mem_univ p₀, mul_pos (hw p₀) (sq_pos_of_ne_zero hp₀)⟩
/-- Positive-definiteness of `-Δ_∥^h` for `dy ≠ 0`. -/
theorem posDef_negParallelLaplacianMatrix {Nx Ny : ℕ} {dy : ℝ} (hdy : dy ≠ 0) :
    (negParallelLaplacianMatrix Nx Ny dy).PosDef :=
  posDef_negStaggeredEllipticMatrix hdy fun _ ↦ zero_lt_one
/-- Positive-definiteness of `-Δ_{∥, n_e^k}^h` for `dy ≠ 0` and positive edge densities. -/
theorem posDef_negWeightedParallelLaplacianMatrix {Nx Ny : ℕ} {dy : ℝ} (hdy : dy ≠ 0)
    {neFace : Fin Nx × Fin Ny → ℝ} (hne : ∀ p, 0 < neFace p) :
    (negWeightedParallelLaplacianMatrix Nx Ny dy neFace).PosDef :=
  posDef_negStaggeredEllipticMatrix hdy hne
/-- Positive-definiteness of `-Δ_{∥, T_e}^h` for `dy ≠ 0` and `0 < Te`. -/
theorem posDef_negTempParallelLaplacianMatrix {Nx Ny : ℕ} {dy Te : ℝ} (hdy : dy ≠ 0)
    (hTe : 0 < Te) : (negTempParallelLaplacianMatrix Nx Ny dy Te).PosDef :=
  posDef_negStaggeredEllipticMatrix hdy fun _ ↦ hTe

/-- Bridge from `Matrix.PosDef` to `IsStrictlyPositive` on `EuclideanSpace ℝ ι`. -/
theorem isStrictlyPositive_toEuclideanCLM_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    IsStrictlyPositive (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  refine (hA.isUnit.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ))).isStrictlyPositive ?_
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨by rw [IsSelfAdjoint, ← map_star]
             exact congrArg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) hA.isHermitian, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
    Matrix.inner_toEuclideanCLM]
  simpa using hA.posSemidef.dotProduct_mulVec_nonneg x.ofLp
/-- Bridge from `Matrix.PosDef` to `IsStrictlyPositive` for `(Matrix.toEuclideanLin A)` as a CLM. -/
theorem isStrictlyPositive_toEuclideanLin_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    IsStrictlyPositive (Matrix.toEuclideanLin A).toContinuousLinearMap := by
  convert isStrictlyPositive_toEuclideanCLM_of_posDef hA; ext; rfl

/-! ### 5. Collocated versus Staggered Discretization Analysis -/

/-- Centered three-point collocated parallel gradient `(ψ(y + dy) - ψ(y - dy)) / (2 * dy)`. -/
noncomputable def collocatedGrad1D (dy : ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (ψ (y + dy) - ψ (y - dy)) / (2 * dy)
@[simp] theorem collocatedGrad1D_apply (dy : ℝ) (ψ : ℝ → ℝ) (y : ℝ) :
    collocatedGrad1D dy ψ y = (ψ (y + dy) - ψ (y - dy)) / (2 * dy) := by rfl
/-- Right staggered edge gradient `(ψ(y + dy) - ψ(y)) / dy` at `y + dy / 2`. -/
noncomputable def staggeredRightGrad1D (dy : ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ := (ψ (y + dy) - ψ y) / dy
@[simp] theorem staggeredRightGrad1D_apply (dy : ℝ) (ψ : ℝ → ℝ) (y : ℝ) :
    staggeredRightGrad1D dy ψ y = (ψ (y + dy) - ψ y) / dy := by rfl
/-- Left staggered edge gradient `(ψ(y) - ψ(y - dy)) / dy` at `y - dy / 2`. -/
noncomputable def staggeredLeftGrad1D (dy : ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ := (ψ y - ψ (y - dy)) / dy
@[simp] theorem staggeredLeftGrad1D_apply (dy : ℝ) (ψ : ℝ → ℝ) (y : ℝ) :
    staggeredLeftGrad1D dy ψ y = (ψ y - ψ (y - dy)) / dy := by rfl
/-- Right staggered edge midpoint average `(n(y + dy) + n(y)) / 2` at `y + dy / 2`. -/
noncomputable def edgeRightAvg1D (dy : ℝ) (n : ℝ → ℝ) (y : ℝ) : ℝ := (n (y + dy) + n y) / 2
@[simp] theorem edgeRightAvg1D_apply (dy : ℝ) (n : ℝ → ℝ) (y : ℝ) :
    edgeRightAvg1D dy n y = (n (y + dy) + n y) / 2 := by rfl
/-- Left staggered edge midpoint average `(n(y) + n(y - dy)) / 2` at `y - dy / 2`. -/
noncomputable def edgeLeftAvg1D (dy : ℝ) (n : ℝ → ℝ) (y : ℝ) : ℝ := (n y + n (y - dy)) / 2
@[simp] theorem edgeLeftAvg1D_apply (dy : ℝ) (n : ℝ → ℝ) (y : ℝ) :
    edgeLeftAvg1D dy n y = (n y + n (y - dy)) / 2 := by rfl
/-- Collocated thermal pressure gradient equals the mean of adjacent staggered gradients. -/
theorem collocated_pressure_grad_eq_avg_staggered (Te dy : ℝ) (n : ℝ → ℝ) (y : ℝ) :
    Te * collocatedGrad1D dy n y =
      (Te / 2) * (staggeredRightGrad1D dy n y + staggeredLeftGrad1D dy n y) := by
  simp only [collocatedGrad1D_apply, staggeredRightGrad1D_apply, staggeredLeftGrad1D_apply,
    div_eq_mul_inv, mul_inv]; ring
/-- Exact discrete product-rule commutator for the collocated electric-force term. -/
theorem collocated_electric_force_commutator (dy : ℝ) (n φ : ℝ → ℝ) (y : ℝ) :
    n y * collocatedGrad1D dy φ y -
      (1 / 2) * (edgeRightAvg1D dy n y * staggeredRightGrad1D dy φ y +
        edgeLeftAvg1D dy n y * staggeredLeftGrad1D dy φ y) =
      -(1 / (4 * dy)) * ((n (y + dy) - n y) * (φ (y + dy) - φ y) -
        (n y - n (y - dy)) * (φ y - φ (y - dy))) := by
  simp only [collocatedGrad1D_apply, edgeRightAvg1D_apply, edgeLeftAvg1D_apply,
    staggeredRightGrad1D_apply, staggeredLeftGrad1D_apply, div_eq_mul_inv, mul_inv]; ring
private lemma abs_sub_le_of_deriv_le {f : ℝ → ℝ} {a b M : ℝ} (u v : ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hM : ∀ x ∈ Set.Icc a b, ‖deriv f x‖ ≤ M) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    |f v - f u| ≤ M * |v - u| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hf x hx).hasDerivAt.hasDerivWithinAt) hM (convex_Icc a b) hu hv
private lemma abs_second_diff_le_of_deriv2_le {f : ℝ → ℝ} {y dy M2 : ℝ} (hdy : 0 < dy)
    (hf1 : ∀ x ∈ Set.Icc (y - dy) (y + dy), DifferentiableAt ℝ f x)
    (hf2 : ∀ x ∈ Set.Icc (y - dy) (y + dy), DifferentiableAt ℝ (deriv f) x)
    (hM2 : ∀ x ∈ Set.Icc (y - dy) (y + dy), ‖deriv (deriv f) x‖ ≤ M2) :
    |f (y + dy) - 2 * f y + f (y - dy)| ≤ M2 * dy ^ 2 := by
  let J := Set.Icc (0 : ℝ) dy; let g : ℝ → ℝ := fun t ↦ f (y + t) - f (y + t - dy)
  have hdd : ∀ t ∈ J, ‖deriv f (y + t) - deriv f (y + t - dy)‖ ≤ M2 * dy := fun t ht ↦ by
    simpa [Real.norm_eq_abs, show (y + t) - (y + t - dy) = dy by ring, abs_of_pos hdy] using
      abs_sub_le_of_deriv_le (y + t - dy) (y + t) hf2 hM2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgd : ∀ t ∈ J, HasDerivWithinAt g (deriv f (y + t) - deriv f (y + t - dy)) J t :=
    fun t ht ↦ (((hf1 (y + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt.comp t
      ((hasDerivAt_id t).const_add y)).sub ((hf1 (y + t - dy)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt.comp t
          (((hasDerivAt_id t).const_add y).sub_const dy)) |>.congr_deriv (by ring)).hasDerivWithinAt
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hgd hdd (convex_Icc _ _)
    (show (0 : ℝ) ∈ J from ⟨le_rfl, hdy.le⟩) (show dy ∈ J from ⟨hdy.le, le_rfl⟩)
  rw [show g dy - g 0 = f (y + dy) - 2 * f y + f (y - dy) by
    dsimp [g]; rw [add_sub_cancel_right, add_zero]; ring,
    Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg hdy.le] at hm; linarith

/-- Quantitative `O(dy²)` truncation bound on the collocated electric-force commutator. -/
theorem abs_collocated_electric_force_commutator_le {n φ : ℝ → ℝ}
    {y dy Mn1 Mn2 Mφ1 Mφ2 : ℝ} (hdy : 0 < dy)
    (hn1 : ∀ x ∈ Set.Icc (y - dy) (y + dy), DifferentiableAt ℝ n x)
    (hn2 : ∀ x ∈ Set.Icc (y - dy) (y + dy), DifferentiableAt ℝ (deriv n) x)
    (hφ1 : ∀ x ∈ Set.Icc (y - dy) (y + dy), DifferentiableAt ℝ φ x)
    (hφ2 : ∀ x ∈ Set.Icc (y - dy) (y + dy), DifferentiableAt ℝ (deriv φ) x)
    (hMn1 : ∀ x ∈ Set.Icc (y - dy) (y + dy), ‖deriv n x‖ ≤ Mn1)
    (hMn2 : ∀ x ∈ Set.Icc (y - dy) (y + dy), ‖deriv (deriv n) x‖ ≤ Mn2)
    (hMφ1 : ∀ x ∈ Set.Icc (y - dy) (y + dy), ‖deriv φ x‖ ≤ Mφ1)
    (hMφ2 : ∀ x ∈ Set.Icc (y - dy) (y + dy), ‖deriv (deriv φ) x‖ ≤ Mφ2) :
    |n y * collocatedGrad1D dy φ y -
        (1 / 2) * (edgeRightAvg1D dy n y * staggeredRightGrad1D dy φ y +
          edgeLeftAvg1D dy n y * staggeredLeftGrad1D dy φ y)| ≤
      ((Mn1 * Mφ2 + Mn2 * Mφ1) / 4) * dy ^ 2 := by
  have hyI : y ∈ Set.Icc (y - dy) (y + dy) := ⟨by linarith, by linarith⟩
  have hdn : |n (y + dy) - n y| ≤ Mn1 * dy := by
    simpa [abs_of_pos hdy] using
      abs_sub_le_of_deriv_le y (y + dy) hn1 hMn1 hyI ⟨by linarith, by linarith⟩
  have hdφ : |φ y - φ (y - dy)| ≤ Mφ1 * dy := by
    simpa [abs_of_pos hdy] using
      abs_sub_le_of_deriv_le (y - dy) y hφ1 hMφ1 ⟨by linarith, by linarith⟩ hyI
  have hp1 := mul_le_mul hdn (abs_second_diff_le_of_deriv2_le hdy hφ1 hφ2 hMφ2)
    (abs_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hMn1 y hyI)) hdy.le)
  have hp2 := mul_le_mul (abs_second_diff_le_of_deriv2_le hdy hn1 hn2 hMn2) hdφ
    (abs_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hMn2 y hyI)) (sq_nonneg dy))
  have hnum : |(n (y + dy) - n y) * (φ (y + dy) - φ y) -
      (n y - n (y - dy)) * (φ y - φ (y - dy))| ≤ (Mn1 * Mφ2 + Mn2 * Mφ1) * dy ^ 3 := by
    rw [show (n (y + dy) - n y) * (φ (y + dy) - φ y) - (n y - n (y - dy)) * (φ y - φ (y - dy)) =
      (n (y + dy) - n y) * (φ (y + dy) - 2 * φ y + φ (y - dy)) +
        (n (y + dy) - 2 * n y + n (y - dy)) * (φ y - φ (y - dy)) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; nlinarith
  rw [collocated_electric_force_commutator, abs_mul, abs_neg,
    abs_of_pos (show 0 < 1 / (4 * dy) by positivity)]
  exact (mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq (by field_simp)
/-- Smooth Boltzmann witness `(φ(y) = y, n(y) = exp(y), Te = 1)` with positive collocated defect. -/
theorem collocated_boltzmann_defect_exp_pos {dy : ℝ} (hdy : 0 < dy) :
    (∀ y : ℝ, 1 * deriv Real.exp y - Real.exp y * deriv id y = 0) ∧
      1 * collocatedGrad1D dy Real.exp 0 - Real.exp 0 * collocatedGrad1D dy id 0 =
        (Real.exp dy - Real.exp (-dy)) / (2 * dy) - 1 ∧
      0 < 1 * collocatedGrad1D dy Real.exp 0 - Real.exp 0 * collocatedGrad1D dy id 0 := by
  have hform : 1 * collocatedGrad1D dy Real.exp 0 - Real.exp 0 * collocatedGrad1D dy id 0 =
      (Real.exp dy - Real.exp (-dy)) / (2 * dy) - 1 := by
    simp only [collocatedGrad1D_apply, id_eq, zero_add, zero_sub, Real.exp_zero, one_mul]
    field_simp; ring
  refine ⟨fun y ↦ by simp, hform, ?_⟩; rw [hform]
  let f : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hderiv : HasDerivAt f (Real.exp x + Real.exp (-x) - 2) x :=
      (((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).sub
        ((hasDerivAt_id x).const_mul (2 : ℝ))).congr_deriv (by ring)
    rw [hderiv.deriv, Real.exp_neg,
      show Real.exp x + (Real.exp x)⁻¹ - 2 = (Real.exp x - 1) ^ 2 / Real.exp x by field_simp; ring]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))) (Real.exp_pos x)
  have hpos : 0 < f dy := by simpa [f] using hf_mono (by simp) (by simp [hdy.le]) hdy
  rw [sub_pos, lt_div_iff₀ (by positivity)]; dsimp [f] at hpos; linarith
/-- Dividing the collocated Boltzmann defect by `εMe` diverges to `+∞` as `εMe → 0⁺`. -/
theorem tendsto_collocated_boltzmann_drift_error_atTop {dy : ℝ} (hdy : 0 < dy) :
    Filter.Tendsto (fun εMe : ℝ ↦
      |1 * collocatedGrad1D dy Real.exp 0 - Real.exp 0 * collocatedGrad1D dy id 0| / εMe)
      (𝓝[>] 0) Filter.atTop := by
  simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop
    (abs_pos.mpr (collocated_boltzmann_defect_exp_pos hdy).2.2.ne') tendsto_inv_nhdsGT_zero

attribute [nolint defsWithUnderscore]
  staggeredInteriorGradY staggeredDivY restrictInteriorEdges extendZeroBottomFlux
  rusanovViscosityEdgeFlux predictorDensityPar predictorMomentumPar staggeredActiveGradY
  staggeredGradMatrix negStaggeredEllipticMatrix negParallelLaplacianMatrix
  negWeightedParallelLaplacianMatrix negTempParallelLaplacianMatrix collocatedGrad1D
  staggeredRightGrad1D staggeredLeftGrad1D edgeRightAvg1D edgeLeftAvg1D

end Papers.arxiv_2502_19436
