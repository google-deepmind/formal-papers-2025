module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vikash K. Sahu, Waseem Z. Lone, and Amit K. Verma, "Special-Affine Wavelets: Multi-Resolution
Analysis and Function Approximation in L^2(R)", arXiv:2510.09612,
https://arxiv.org/abs/2510.09612. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2510_09612.SAFT
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Special Affine Wavelet Function Approximation on `[0, 1]`

This module formalizes Section 4 ("Function Approximation", lines 884–946) and Example 3.6
(`\label{S3EX6}`, lines 838–883) of Sahu, Lone, and Verma (`arXiv:2510.09612`,
`Vikash_Affine.tex`), developing the Lepik dyadic resolution grid on `[0, 1]`, the exact index
bijection onto `{1, ..., 2 M}` (`M = 2 ^ J`), the special affine Haar mother wavelet, the midpoint
collocation systems, orthonormal Hilbert bases in `L²([0, 1), ℂ)`, and quantitative uniform error
bounds including the `x ↦ x ^ 2` benchmark from Table `\ref{tab:sample}`.

## Main declarations

* `Papers.arxiv_2510_09612.lepikSubintervalCount`, `Papers.arxiv_2510_09612.lepikDelta`,
  `Papers.arxiv_2510_09612.lepikMu`, `Papers.arxiv_2510_09612.lepikBeta1`,
  `Papers.arxiv_2510_09612.lepikBeta2`, `Papers.arxiv_2510_09612.lepikBeta3`,
  `Papers.arxiv_2510_09612.collocationGridPoint`,
  `Papers.arxiv_2510_09612.collocationMidpoint`, `Papers.arxiv_2510_09612.lepikIndexEquiv`,
  `Papers.arxiv_2510_09612.dyadicIndexDecomposition`:
  grid parameters `M = 2 ^ J`, `Δς = 1 / (2 M)`,
  `μ = M / 2 ^ j`, endpoints `β₁, β₂, β₃`, midpoints `η_{cl}`, and the exact bijection between
  `Option (Σ j : Fin (J + 1), Fin (2 ^ j.val))` and `Fin (2 * 2 ^ J)` (`σ = 2 ^ j + k + 1`).
* `Papers.arxiv_2510_09612.saftHaarMotherWavelet`,
  `Papers.arxiv_2510_09612.saftHaarPrintedWavelet`,
  `Papers.arxiv_2510_09612.saftImagWaveletFun`,
  `Papers.arxiv_2510_09612.saftImagWaveletFun_fourier_eq_zero`,
  `Papers.arxiv_2510_09612.not_dense_span_saftImagWaveletFun_fourier`: special affine Haar mother
  wavelet, literal real `h_σ` functions (`\eqref{P1_eq1}`–`\eqref{P1_eq4}`), and `A = 0, p = 0`
  degeneracy counterexample.
* `Papers.arxiv_2510_09612.haarLepikBasis`, `Papers.arxiv_2510_09612.haarCollocationMatrix`,
  `Papers.arxiv_2510_09612.isUnit_haarCollocationMatrix`,
  `Papers.arxiv_2510_09612.haarCollocationApprox`,
  `Papers.arxiv_2510_09612.haarCollocationApprox_eq_midpointStep`,
  `Papers.arxiv_2510_09612.haarCollocationApprox_sq_error_bound`,
  `Papers.arxiv_2510_09612.haarCollocationApprox_sq_error_J1`: Lepik–Haar basis, nonsingularity of
  the midpoint collocation matrix, midpoint step identity, `O(2⁻J)` error bound on `x ↦ x ^ 2`, and
  exact `J = 1` Table 1 benchmark `9 / 64 = 0.140625`.
* `Papers.arxiv_2510_09612.saftHaarIntervalBasisFun`,
  `Papers.arxiv_2510_09612.saftHaarCollocationMatrix`,
  `Papers.arxiv_2510_09612.isUnit_saftHaarCollocationMatrix`,
  `Papers.arxiv_2510_09612.saftHaarHilbertBasis`,
  `Papers.arxiv_2510_09612.hasSum_saftHaarHilbertBasis`: unimodular-chirped complex SAFT–Haar
  system on `[0, 1)`, nonsingularity of its collocation matrix for all `S` and `J`, and its
  orthonormal `HilbertBasis` expansion in `Lp ℂ 2 (volume.restrict (Set.Ico 0 1))`.

## Source correspondence

Corresponds to `Vikash_Affine.tex`:
* Example `\label{S3EX6}`, `\eqref{V11}` (lines 838–883): `saftHaarMotherWavelet`,
  `saftHaarPrintedWavelet`.
* Section 4, `\eqref{P1_eq1}`–`\eqref{P1_eq4}` (lines 884–912): `lepikSubintervalCount`,
  `lepikDelta`, `lepikMu`, `lepikBeta1`, `lepikBeta2`, `lepikBeta3`, `lepikIndexEquiv`,
  `dyadicIndexDecomposition`, `saftImagWaveletFun`, `haarLepikBasis`, `saftHaarIntervalBasisFun`.
* Section 4, `\eqref{P1_eq6}` (lines 913–920): `saftHaarHilbertBasis`,
  `hasSum_saftHaarHilbertBasis`, `haarCollocationApprox`, `saftHaarCollocationApprox`.
* Section 4, `\eqref{collocation}` and Table `\label{tab:sample}` (lines 921–945):
  `collocationGridPoint`, `collocationMidpoint`, `haarCollocationMatrix`,
  `isUnit_haarCollocationMatrix`, `saftHaarCollocationMatrix`,
  `isUnit_saftHaarCollocationMatrix`, `haarCollocationApprox_sq_error_bound`,
  `haarCollocationApprox_sq_error_J1`.

## Formalization Notes

* In Example `\label{S3EX6}`, Eq. `\eqref{V11}` (lines 861–868) omits `x` in `2 p x`, writing
  `\exp\{-\frac{i}{2B}(A x^2 + p)\}` instead of `\exp\{-\frac{i}{2B}(A x^2 + 2px)\}`.
* In Section 4, Eqs. `\eqref{P1_eq1}` and `\eqref{P1_eq4}` define `h_σ(ς)` for `σ ≥ 2` via
  `\mp \mathrm{Im}(\psi_{S,0,0})`, and Eq. `\eqref{P1_eq6}` claims every `f \in L^2([0, 1])`
  expands as `\sum_{\sigma=1}^\infty a_\sigma h_\sigma(\varsigma)`. At `S = SAFTParam.fourier`
  (`A = 0, B = 1 > 0, p = 0`), `\psi_{S,0,0}` is purely real, so `h_\sigma \equiv 0` for all
  `\sigma \ge 2` (`saftImagWaveletFun_fourier_eq_zero`) and the closed span is one-dimensional
  (`not_dense_span_saftImagWaveletFun_fourier`). Retaining the complex unimodular chirp restores
  an orthonormal `HilbertBasis` (`saftHaarHilbertBasis`) and nonsingular collocation matrices
  (`isUnit_saftHaarCollocationMatrix`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2510_09612

/-! ### 1. Resolution grid and Lepik dyadic index bijection -/

/-- Dyadic half-grid parameter `M = 2 ^ J` at maximum resolution level `J : ℕ`. -/
def lepikSubintervalCount (J : ℕ) : ℕ := 2 ^ J

/-- Definitional unfolding of `lepikSubintervalCount`. -/
theorem lepikSubintervalCount_def (J : ℕ) : lepikSubintervalCount J = 2 ^ J := by rfl

/-- Evaluation of `lepikSubintervalCount`. -/
@[simp, grind =]
theorem lepikSubintervalCount_apply (J : ℕ) : lepikSubintervalCount J = 2 ^ J := by rfl

/-- Subinterval width `Δς = 1 / (2 * 2 ^ J)` dividing `[0, 1]` into `2 M` equal parts. -/
def lepikDelta (J : ℕ) : ℝ := 1 / (2 * (2 : ℝ) ^ J)

/-- Definitional unfolding of `lepikDelta`. -/
theorem lepikDelta_def (J : ℕ) : lepikDelta J = 1 / (2 * (2 : ℝ) ^ J) := by rfl

/-- Positivity of the subinterval width `lepikDelta J`. -/
theorem lepikDelta_pos (J : ℕ) : 0 < lepikDelta J := by rw [lepikDelta_def]; positivity

/-- Scale ratio `μ = M / m = 2 ^ J / 2 ^ j` at dilation level `j` within maximum level `J`. -/
def lepikMu (J j : ℕ) : ℝ := (2 : ℝ) ^ J / (2 : ℝ) ^ j

/-- Definitional unfolding of `lepikMu`. -/
theorem lepikMu_def (J j : ℕ) : lepikMu J j = (2 : ℝ) ^ J / (2 : ℝ) ^ j := by rfl

/-- Left endpoint `β₁ = k / 2 ^ j` of the `(j, k)` Haar wavelet support. -/
def lepikBeta1 (j k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ) ^ j

/-- Definitional unfolding of `lepikBeta1`. -/
theorem lepikBeta1_def (j k : ℕ) : lepikBeta1 j k = (k : ℝ) / (2 : ℝ) ^ j := by rfl

/-- Midpoint `β₂ = (2 k + 1) / (2 * 2 ^ j)` of the `(j, k)` Haar wavelet support. -/
def lepikBeta2 (j k : ℕ) : ℝ := ((2 * k + 1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ j)

/-- Definitional unfolding of `lepikBeta2`. -/
theorem lepikBeta2_def (j k : ℕ) :
    lepikBeta2 j k = ((2 * k + 1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ j) := by rfl

/-- Right endpoint `β₃ = (k + 1) / 2 ^ j` of the `(j, k)` Haar wavelet support. -/
def lepikBeta3 (j k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j

/-- Definitional unfolding of `lepikBeta3`. -/
theorem lepikBeta3_def (j k : ℕ) : lepikBeta3 j k = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by rfl

/-- Exact agreement of `lepikBeta1`, `lepikBeta2`, `lepikBeta3` with the grid formulas
`2 k μ Δς`, `(2 k + 1) μ Δς`, and `2 (k + 1) μ Δς`. -/
theorem lepikBeta_eq_mu_mul_delta (J j k : ℕ) :
    lepikBeta1 j k = 2 * (k : ℝ) * lepikMu J j * lepikDelta J ∧
      lepikBeta2 j k = ((2 * k + 1 : ℕ) : ℝ) * lepikMu J j * lepikDelta J ∧
      lepikBeta3 j k = 2 * ((k + 1 : ℕ) : ℝ) * lepikMu J j * lepikDelta J := by
  have h2J : (2 : ℝ) ^ J ≠ 0 := by positivity
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  rw [lepikBeta1_def, lepikBeta2_def, lepikBeta3_def, lepikMu_def, lepikDelta_def]
  refine ⟨?_, ?_, ?_⟩ <;> · push_cast; field_simp [h2J, h2j]

/-- Strict ordering `β₁ < β₂ < β₃` of the wavelet subinterval endpoints. -/
theorem lepikBeta_strict_mono (j k : ℕ) :
    lepikBeta1 j k < lepikBeta2 j k ∧ lepikBeta2 j k < lepikBeta3 j k := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [lepikBeta1_def, lepikBeta2_def, lepikBeta3_def]
  exact ⟨by rw [div_lt_div_iff₀ hpos (by positivity)]; push_cast; linarith,
    by rw [div_lt_div_iff₀ (by positivity) hpos]; push_cast; linarith⟩

/-- Grid boundary point `η̃_{cl} = cl * Δς` for `cl : ℕ`. -/
def collocationGridPoint (J cl : ℕ) : ℝ := (cl : ℝ) * lepikDelta J

/-- Definitional unfolding of `collocationGridPoint`. -/
theorem collocationGridPoint_def (J cl : ℕ) :
    collocationGridPoint J cl = (cl : ℝ) * lepikDelta J := by rfl

/-- Zero-indexed collocation midpoint `η_r = (r + 1 / 2) / (2 * 2 ^ J)` on the `r`-th subinterval.
-/
def collocationMidpoint (J : ℕ) (r : Fin (2 * 2 ^ J)) : ℝ :=
  (collocationGridPoint J r.val + collocationGridPoint J (r.val + 1)) / 2

/-- Definitional unfolding of `collocationMidpoint`. -/
theorem collocationMidpoint_def (J : ℕ) (r : Fin (2 * 2 ^ J)) :
    collocationMidpoint J r =
      (collocationGridPoint J r.val + collocationGridPoint J (r.val + 1)) / 2 := by rfl

/-- Explicit rational formula `(2 r + 1) / (4 * 2 ^ J)` for the `r`-th collocation midpoint. -/
theorem collocationMidpoint_eq (J : ℕ) (r : Fin (2 * 2 ^ J)) :
    collocationMidpoint J r = ((2 * r.val + 1 : ℕ) : ℝ) / (4 * (2 : ℝ) ^ J) := by
  rw [collocationMidpoint_def, collocationGridPoint_def, collocationGridPoint_def, lepikDelta_def]
  have h2J : (2 : ℝ) ^ J ≠ 0 := by positivity
  push_cast; field_simp [h2J]; ring

/-- Every collocation midpoint belongs to `[r * Δς, (r + 1) * Δς)`. -/
theorem collocationMidpoint_mem_cell (J : ℕ) (r : Fin (2 * 2 ^ J)) :
    collocationMidpoint J r ∈
      Set.Ico (collocationGridPoint J r.val) (collocationGridPoint J (r.val + 1)) := by
  rw [collocationMidpoint_def, collocationGridPoint_def, collocationGridPoint_def]
  push_cast; constructor <;> nlinarith [lepikDelta_pos J]

/-- Finite Lepik wavelet index type at maximum level `J`: `none` represents `σ = 1` (scaling
function `h₁`), and `some ⟨j, k⟩` with `j ≤ J` and `k < 2 ^ j` represents `σ = 2 ^ j + k + 1`. -/
abbrev LepikWaveletIndex (J : ℕ) : Type :=
  Option (Σ j : Fin (J + 1), Fin (2 ^ j.val))

private lemma sigma_fin_pow_eq {α : Type*} {f : α → ℕ} {p q : Σ a : α, Fin (f a)}
    (h1 : p.1 = q.1) (h2 : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨a₁, k₁⟩; rcases q with ⟨a₂, k₂⟩; subst h1
  exact congr_arg (Sigma.mk a₁) (Fin.ext h2)

/-- Exact bijection between `LepikWaveletIndex J` and the `2 * 2 ^ J` collocation indices
`Fin (2 * 2 ^ J)` sending `none ↦ 0` (`σ = 1`) and `some ⟨j, k⟩ ↦ 2 ^ j + k`
(`σ = 2 ^ j + k + 1`). -/
def lepikIndexEquiv (J : ℕ) : LepikWaveletIndex J ≃ Fin (2 * 2 ^ J) where
  toFun
    | none => ⟨0, by positivity⟩
    | some ⟨j, k⟩ =>
      ⟨2 ^ j.val + k.val, by
        have hpow : 2 ^ j.val ≤ 2 ^ J :=
          Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp j.isLt)
        omega⟩
  invFun idx :=
    if h0 : idx.val = 0 then none
    else
      let j := Nat.log 2 idx.val
      have hj_le : j ≤ J := by
        have hlt : idx.val < 2 ^ (J + 1) := by
          have hi : idx.val < 2 * 2 ^ J := idx.isLt
          have hp : 2 ^ (J + 1) = 2 * 2 ^ J := Nat.pow_succ'
          omega
        exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow h0 hlt)
      have hlt_succ : idx.val < 2 * 2 ^ j := by
        have hs : idx.val < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) idx.val
        have hp : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'
        omega
      some ⟨⟨j, Nat.lt_succ_of_le hj_le⟩,
        ⟨idx.val - 2 ^ j, by change idx.val - 2 ^ j < 2 ^ j; omega⟩⟩
  left_inv x := by
    cases x with
    | none => simp
    | some jk =>
      rcases jk with ⟨j, k⟩
      have hpos : 0 < 2 ^ j.val := by positivity
      have hne : 2 ^ j.val + k.val ≠ 0 := by omega
      have hlog : Nat.log 2 (2 ^ j.val + k.val) = j.val := by
        refine Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) ?_
        rw [Nat.pow_succ']; have hk : k.val < 2 ^ j.val := k.isLt; omega
      simp only [hne, ↓reduceDIte]
      congr 1
      refine sigma_fin_pow_eq (Fin.ext hlog) ?_
      dsimp only; rw [hlog]; omega
  right_inv idx := by
    by_cases h0 : idx.val = 0
    · simp only [h0, ↓reduceDIte]; ext; exact h0.symm
    · simp only [h0, ↓reduceDIte]; ext
      have hpow_le : 2 ^ Nat.log 2 idx.val ≤ idx.val := Nat.pow_log_le_self 2 h0
      dsimp only; omega

/-- Evaluation of `lepikIndexEquiv J` at `none` (`σ = 1`). -/
@[simp]
theorem lepikIndexEquiv_none (J : ℕ) : (lepikIndexEquiv J none).val = 0 := by rfl

/-- Evaluation of `lepikIndexEquiv J` at `some ⟨j, k⟩` (`σ = 2 ^ j + k + 1`). -/
@[simp]
theorem lepikIndexEquiv_some (J : ℕ) (j : Fin (J + 1)) (k : Fin (2 ^ j.val)) :
    (lepikIndexEquiv J (some ⟨j, k⟩)).val = 2 ^ j.val + k.val := by rfl

/-- Exact 1-based index decomposition: every `σ ∈ {1, ..., 2 * 2 ^ J}` is either `σ = 1` or
uniquely of the form `σ = 2 ^ j + k + 1` with `j ≤ J` and `k < 2 ^ j`. -/
theorem dyadicIndexDecomposition (J σ : ℕ) (h1 : 1 ≤ σ) (h2 : σ ≤ 2 * 2 ^ J) :
    σ = 1 ∨ ∃! p : Σ j : Fin (J + 1), Fin (2 ^ j.val), σ = 2 ^ p.1.val + p.2.val + 1 := by
  by_cases hσ1 : σ = 1
  · exact Or.inl hσ1
  · right
    let idx : Fin (2 * 2 ^ J) := ⟨σ - 1, by omega⟩
    cases hinv : (lepikIndexEquiv J).symm idx with
    | none =>
      have hval := congr_arg Fin.val ((lepikIndexEquiv J).apply_symm_apply idx)
      rw [hinv, lepikIndexEquiv_none] at hval; dsimp [idx] at hval; omega
    | some p =>
      refine ⟨p, ?_, fun q hq ↦ ?_⟩
      · have hval := congr_arg Fin.val ((lepikIndexEquiv J).apply_symm_apply idx)
        rw [hinv, lepikIndexEquiv_some] at hval; dsimp [idx] at hval; omega
      · have heq : lepikIndexEquiv J (some q) = idx := by
          ext; rw [lepikIndexEquiv_some]; dsimp [idx]; omega
        exact Option.some.inj ((Equiv.symm_apply_apply _ _).symm.trans
          (congr_arg (lepikIndexEquiv J).symm heq |>.trans hinv))

/-! ### 2. Special affine Haar mother wavelet and Section 4 `Im(ψ)` degeneracy -/

/-- Repaired special affine Haar mother wavelet `ψ_{S,0,0}` on `[0, 1)`:
`-exp(-i (A x² + 2 p x) / (2 B))` on `[0, 1/2)`, `+exp(-i (A x² + 2 p x) / (2 B))` on `[1/2, 1)`,
and `0` outside `[0, 1)`. -/
def saftHaarMotherWavelet (S : SAFTParam) (x : ℝ) : ℂ :=
  if 0 ≤ x ∧ x < 1 / 2 then
    -Complex.exp (-(((S.a * x ^ 2 + 2 * S.p * x) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  else if 1 / 2 ≤ x ∧ x < 1 then
    Complex.exp (-(((S.a * x ^ 2 + 2 * S.p * x) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  else 0

/-- Definitional unfolding of `saftHaarMotherWavelet`. -/
theorem saftHaarMotherWavelet_def (S : SAFTParam) (x : ℝ) :
    saftHaarMotherWavelet S x =
      if 0 ≤ x ∧ x < 1 / 2 then
        -Complex.exp (-(((S.a * x ^ 2 + 2 * S.p * x) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
      else if 1 / 2 ≤ x ∧ x < 1 then
        Complex.exp (-(((S.a * x ^ 2 + 2 * S.p * x) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
      else 0 := by rfl

/-- Printed formula `\eqref{V11}` for the special affine Haar wavelet (with `A x² + p` in place of
`A x² + 2 p x`). -/
def saftHaarPrintedWavelet (S : SAFTParam) (x : ℝ) : ℂ :=
  if 0 ≤ x ∧ x < 1 / 2 then
    -Complex.exp (-(((S.a * x ^ 2 + S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  else if 1 / 2 ≤ x ∧ x < 1 then
    Complex.exp (-(((S.a * x ^ 2 + S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  else 0

/-- Definitional unfolding of `saftHaarPrintedWavelet`. -/
theorem saftHaarPrintedWavelet_def (S : SAFTParam) (x : ℝ) :
    saftHaarPrintedWavelet S x =
      if 0 ≤ x ∧ x < 1 / 2 then
        -Complex.exp (-(((S.a * x ^ 2 + S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
      else if 1 / 2 ≤ x ∧ x < 1 then
        Complex.exp (-(((S.a * x ^ 2 + S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
      else 0 := by rfl

/-- Literal real-valued Section 4 function family `h_σ` (`\eqref{P1_eq1}`–`\eqref{P1_eq4}`),
indexed by `LepikWaveletIndex J`: `none` (`σ = 1`) is `1_{[0, 1)}`, while `some ⟨j, k⟩` (`σ ≥ 2`)
takes `-Im(ψ_{S,0,0}(ς))` on `[β₁, β₂)` and `+Im(ψ_{S,0,0}(ς))` on `[β₂, β₃)`. -/
def saftImagWaveletFun (S : SAFTParam) {J : ℕ} (idx : LepikWaveletIndex J) (x : ℝ) : ℝ :=
  match idx with
  | none => if 0 ≤ x ∧ x < 1 then 1 else 0
  | some ⟨j, k⟩ =>
    if lepikBeta1 j.val k.val ≤ x ∧ x < lepikBeta2 j.val k.val then
      -(saftHaarMotherWavelet S x).im
    else if lepikBeta2 j.val k.val ≤ x ∧ x < lepikBeta3 j.val k.val then
      (saftHaarMotherWavelet S x).im
    else 0

/-- Definitional unfolding of `saftImagWaveletFun`. -/
theorem saftImagWaveletFun_def (S : SAFTParam) {J : ℕ} (idx : LepikWaveletIndex J) (x : ℝ) :
    saftImagWaveletFun S idx x =
      match idx with
      | none => if 0 ≤ x ∧ x < 1 then 1 else 0
      | some ⟨j, k⟩ =>
        if lepikBeta1 j.val k.val ≤ x ∧ x < lepikBeta2 j.val k.val then
          -(saftHaarMotherWavelet S x).im
        else if lepikBeta2 j.val k.val ≤ x ∧ x < lepikBeta3 j.val k.val then
          (saftHaarMotherWavelet S x).im
        else 0 := by rfl

/-- At `S = SAFTParam.fourier` (`A = 0, B = 1, p = 0`, satisfying `det M = 1` and `B > 0`),
`saftHaarMotherWavelet` has identically zero imaginary part. -/
@[simp]
theorem im_saftHaarMotherWavelet_fourier (x : ℝ) :
    (saftHaarMotherWavelet SAFTParam.fourier x).im = 0 := by
  rw [saftHaarMotherWavelet_def]; split_ifs <;> simp

/-- Degeneracy witness for `\eqref{P1_eq1}`–`\eqref{P1_eq6}`: for `S = SAFTParam.fourier`
(`A = 0, B = 1 > 0, p = 0`), every wavelet function `h_σ` with `σ ≥ 2` (`idx = some ⟨j, k⟩`) is
identically zero on `ℝ`. -/
theorem saftImagWaveletFun_fourier_eq_zero {J : ℕ} (j : Fin (J + 1)) (k : Fin (2 ^ j.val)) :
    saftImagWaveletFun SAFTParam.fourier (J := J) (some ⟨j, k⟩) = 0 := by
  funext x; simp [saftImagWaveletFun_def]

/-- Non-completeness of the literal `Im(ψ_{S,0,0})` family at `S = SAFTParam.fourier`: there exists
`f ∈ L²([0, 1), ℝ)` orthogonal to `saftImagWaveletFun SAFTParam.fourier idx` for all resolution
levels `J` and indices `idx` (witnessed by `x - 1/2` on `[0, 1)`). -/
theorem not_dense_span_saftImagWaveletFun_fourier :
    ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ f x ^ 2) (Set.Ico 0 1) volume ∧
      (∫ x in Set.Ico 0 1, f x ^ 2) ≠ 0 ∧
      ∀ (J : ℕ) (idx : LepikWaveletIndex J),
        ∫ x in Set.Ico 0 1, f x * saftImagWaveletFun SAFTParam.fourier idx x = 0 := by
  let f : ℝ → ℝ := fun x ↦ x - 1 / 2
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  · have hint : ∫ x in Set.Ico (0 : ℝ) 1, (x - 1 / 2) ^ 2 =
        ∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ico_eq_integral_Ioo]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3 / 3) ((x - 1 / 2) ^ 2) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3 / 3)
          (((3 : ℕ) : ℝ) * (x - 1 / 2) ^ 2 * 1 / 3) x := (h1.pow 3).div_const 3
      exact h2.congr_deriv (by push_cast; ring)
    rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
    norm_num
  · intro J idx
    cases idx with
    | none =>
      have hcongr : EqOn (fun x ↦ f x * saftImagWaveletFun SAFTParam.fourier (J := J) none x)
          f (Set.Ico 0 1) := fun x hx ↦ by simp [saftImagWaveletFun_def, hx.1, hx.2]
      rw [setIntegral_congr_fun measurableSet_Ico hcongr, integral_Ico_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2 / 2) (x - 1 / 2) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
        have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2 / 2)
            (((2 : ℕ) : ℝ) * (x - 1 / 2) ^ 1 * 1 / 2) x := (h1.pow 2).div_const 2
        exact h2.congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
      norm_num
    | some _ => rw [saftImagWaveletFun_fourier_eq_zero]; simp

/-! ### 3. Classical Lepik–Haar collocation matrix, nonsingularity, and `x²` error bound -/

/-- Classical unnormalized Lepik–Haar basis function on `[0, 1)`: `1_{[0, 1)}` for `none`, and
`+1` on `[β₁, β₂)` and `-1` on `[β₂, β₃)` for `some ⟨j, k⟩`. -/
def haarLepikBasis {J : ℕ} (idx : LepikWaveletIndex J) (x : ℝ) : ℝ :=
  match idx with
  | none => if 0 ≤ x ∧ x < 1 then 1 else 0
  | some ⟨j, k⟩ =>
    if lepikBeta1 j.val k.val ≤ x ∧ x < lepikBeta2 j.val k.val then 1
    else if lepikBeta2 j.val k.val ≤ x ∧ x < lepikBeta3 j.val k.val then -1
    else 0

/-- Definitional unfolding of `haarLepikBasis`. -/
theorem haarLepikBasis_def {J : ℕ} (idx : LepikWaveletIndex J) (x : ℝ) :
    haarLepikBasis idx x =
      match idx with
      | none => if 0 ≤ x ∧ x < 1 then 1 else 0
      | some ⟨j, k⟩ =>
        if lepikBeta1 j.val k.val ≤ x ∧ x < lepikBeta2 j.val k.val then 1
        else if lepikBeta2 j.val k.val ≤ x ∧ x < lepikBeta3 j.val k.val then -1
        else 0 := by rfl

private lemma haarLepikBasis_none {J : ℕ} (x : ℝ) :
    haarLepikBasis (J := J) none x = if 0 ≤ x ∧ x < 1 then 1 else 0 := by rfl

private lemma haarLepikBasis_some {J : ℕ} (j : Fin (J + 1)) (k : Fin (2 ^ j.val)) (x : ℝ) :
    haarLepikBasis (J := J) (some ⟨j, k⟩) x =
      if lepikBeta1 j.val k.val ≤ x ∧ x < lepikBeta2 j.val k.val then 1
      else if lepikBeta2 j.val k.val ≤ x ∧ x < lepikBeta3 j.val k.val then -1
      else 0 := by rfl

private lemma haarLepikBasis_some_eq_zero_of_notMem {J : ℕ} (j : Fin (J + 1)) (k : Fin (2 ^ j.val))
    {x : ℝ} (hnot : x ∉ Set.Ico (lepikBeta1 j.val k.val) (lepikBeta3 j.val k.val)) :
    haarLepikBasis (J := J) (some ⟨j, k⟩) x = 0 := by
  have hb := lepikBeta_strict_mono j.val k.val
  rw [haarLepikBasis_some]
  split_ifs with h1 h2
  · exact (hnot ⟨h1.1, lt_trans h1.2 hb.2⟩).elim
  · exact (hnot ⟨le_trans hb.1.le h2.1, h2.2⟩).elim
  · rfl

/-- `(2 M) × (2 M)` midpoint collocation matrix `H_{r, σ} = haarLepikBasis σ (η_r)` at level `J`. -/
def haarCollocationMatrix (J : ℕ) : Matrix (Fin (2 * 2 ^ J)) (Fin (2 * 2 ^ J)) ℝ :=
  Matrix.of fun r σ ↦ haarLepikBasis ((lepikIndexEquiv J).symm σ) (collocationMidpoint J r)

/-- Definitional unfolding of `haarCollocationMatrix`. -/
theorem haarCollocationMatrix_def (J : ℕ) :
    haarCollocationMatrix J =
      Matrix.of fun r σ ↦
        haarLepikBasis ((lepikIndexEquiv J).symm σ) (collocationMidpoint J r) := by rfl

/-- Matrix entry evaluation for `haarCollocationMatrix`. -/
@[simp]
theorem haarCollocationMatrix_apply (J : ℕ) (r σ : Fin (2 * 2 ^ J)) :
    haarCollocationMatrix J r σ =
      haarLepikBasis ((lepikIndexEquiv J).symm σ) (collocationMidpoint J r) := by rfl

private lemma midpoint_in_beta_left_iff {J j k : ℕ} (hj : j ≤ J) (r : Fin (2 * 2 ^ J)) :
    (lepikBeta1 j k ≤ collocationMidpoint J r ∧ collocationMidpoint J r < lepikBeta2 j k) ↔
      (2 * k) * 2 ^ (J - j) ≤ r.val ∧ r.val < (2 * k) * 2 ^ (J - j) + 2 ^ (J - j) := by
  have hpow : (2 : ℝ) ^ J = (2 : ℝ) ^ j * (2 : ℝ) ^ (J - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hposj : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [lepikBeta1_def, lepikBeta2_def, collocationMidpoint_eq,
    div_le_div_iff₀ hposj (by positivity), div_lt_div_iff₀ (by positivity) (by positivity), hpow]
  have h1 : (k : ℝ) * (4 * ((2 : ℝ) ^ j * (2 : ℝ) ^ (J - j))) ≤
      ((2 * r.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j ↔
      ((2 * (2 * k * 2 ^ (J - j)) : ℕ) : ℝ) ≤ ((2 * r.val + 1 : ℕ) : ℝ) := by
    push_cast; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have h2 : ((2 * r.val + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ j) <
      ((2 * k + 1 : ℕ) : ℝ) * (4 * ((2 : ℝ) ^ j * (2 : ℝ) ^ (J - j))) ↔
      ((2 * r.val + 1 : ℕ) : ℝ) < ((2 * (2 * k * 2 ^ (J - j) + 2 ^ (J - j)) : ℕ) : ℝ) := by
    push_cast; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [h1, h2]; norm_cast; omega

private lemma midpoint_in_beta_right_iff {J j k : ℕ} (hj : j ≤ J) (r : Fin (2 * 2 ^ J)) :
    (lepikBeta2 j k ≤ collocationMidpoint J r ∧ collocationMidpoint J r < lepikBeta3 j k) ↔
      (2 * k) * 2 ^ (J - j) + 2 ^ (J - j) ≤ r.val ∧
        r.val < (2 * k) * 2 ^ (J - j) + 2 * 2 ^ (J - j) := by
  have hpow : (2 : ℝ) ^ J = (2 : ℝ) ^ j * (2 : ℝ) ^ (J - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hposj : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [lepikBeta2_def, lepikBeta3_def, collocationMidpoint_eq,
    div_le_div_iff₀ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) hposj, hpow]
  have h1 : ((2 * k + 1 : ℕ) : ℝ) * (4 * ((2 : ℝ) ^ j * (2 : ℝ) ^ (J - j))) ≤
      ((2 * r.val + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ j) ↔
      ((2 * (2 * k * 2 ^ (J - j) + 2 ^ (J - j)) : ℕ) : ℝ) ≤ ((2 * r.val + 1 : ℕ) : ℝ) := by
    push_cast; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have h2 : ((2 * r.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j <
      ((k + 1 : ℕ) : ℝ) * (4 * ((2 : ℝ) ^ j * (2 : ℝ) ^ (J - j))) ↔
      ((2 * r.val + 1 : ℕ) : ℝ) < ((2 * (2 * k * 2 ^ (J - j) + 2 * 2 ^ (J - j)) : ℕ) : ℝ) := by
    push_cast; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [h1, h2]; norm_cast; omega

private lemma midpoint_mem_unit (J : ℕ) (r : Fin (2 * 2 ^ J)) :
    0 ≤ collocationMidpoint J r ∧ collocationMidpoint J r < 1 := by
  have hpos : (0 : ℝ) < 4 * (2 : ℝ) ^ J := by positivity
  rw [collocationMidpoint_eq]
  refine ⟨by positivity, (div_lt_one hpos).mpr ?_⟩
  have hr : r.val < 2 * 2 ^ J := r.isLt
  have hcast : ((2 * r.val + 1 : ℕ) : ℝ) < ((4 * 2 ^ J : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * r.val + 1 < 4 * 2 ^ J)
  simpa using hcast

private lemma sum_fin_haar_block {J : ℕ} (a m : ℕ) (hm : a + 2 * m ≤ 2 * 2 ^ J) (c : ℝ) :
    ∑ r : Fin (2 * 2 ^ J),
        (if a ≤ r.val ∧ r.val < a + m then c
         else if a + m ≤ r.val ∧ r.val < a + 2 * m then -c
         else 0) = 0 := by
  let f : ℕ → ℝ := fun r ↦
    if a ≤ r ∧ r < a + m then c
    else if a + m ≤ r ∧ r < a + 2 * m then -c
    else 0
  change ∑ r : Fin (2 * 2 ^ J), f r.val = 0
  rw [Fin.sum_univ_eq_sum_range f]
  have hdisj : Disjoint (Finset.Ico a (a + m)) (Finset.Ico (a + m) (a + 2 * m)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
  have hsub : Finset.Ico a (a + m) ∪ Finset.Ico (a + m) (a + 2 * m) ⊆
      Finset.range (2 * 2 ^ J) := by
    intro x hx; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
  rw [← Finset.sum_subset hsub, Finset.sum_union hdisj]
  · have h1 : ∑ x ∈ Finset.Ico a (a + m), f x = ∑ _x ∈ Finset.Ico a (a + m), c :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp only [Finset.mem_Ico] at hx; dsimp [f]; simp [hx]
    have h2 : ∑ x ∈ Finset.Ico (a + m) (a + 2 * m), f x =
        ∑ _x ∈ Finset.Ico (a + m) (a + 2 * m), (-c) :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp only [Finset.mem_Ico] at hx
        have hnot : ¬(a ≤ x ∧ x < a + m) := by omega
        dsimp [f]; simp [hnot, hx]
    rw [h1, h2, Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.card_Ico,
      Nat.add_sub_cancel_left, show a + 2 * m - (a + m) = m by omega]
    simp
  · intro x _ hxnot
    have hnot1 : ¬(a ≤ x ∧ x < a + m) :=
      fun h ↦ hxnot (Finset.mem_union_left _ (Finset.mem_Ico.mpr h))
    have hnot2 : ¬(a + m ≤ x ∧ x < a + 2 * m) :=
      fun h ↦ hxnot (Finset.mem_union_right _ (Finset.mem_Ico.mpr h))
    dsimp [f]; simp [hnot1, hnot2]

private lemma haarCollocation_col_dot_self (J : ℕ) (idx : LepikWaveletIndex J) :
    0 < ∑ r : Fin (2 * 2 ^ J),
      (haarLepikBasis idx (collocationMidpoint J r)) ^ 2 := by
  cases idx with
  | none =>
    let r₀ : Fin (2 * 2 ^ J) := ⟨0, by positivity⟩
    have hm := midpoint_mem_unit J r₀
    have hr₀ : (haarLepikBasis (J := J) none (collocationMidpoint J r₀)) ^ 2 = 1 := by
      simp [haarLepikBasis_none, hm.1, hm.2]
    refine lt_of_lt_of_le zero_lt_one ?_
    rw [← hr₀]
    exact Finset.single_le_sum
      (f := fun r : Fin (2 * 2 ^ J) ↦ (haarLepikBasis none (collocationMidpoint J r)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
  | some jk =>
    rcases jk with ⟨j, k⟩
    have hj : j.val ≤ J := Nat.lt_succ_iff.mp j.isLt
    let r₀ : Fin (2 * 2 ^ J) := ⟨(2 * k.val) * 2 ^ (J - j.val), by
      have hk : k.val < 2 ^ j.val := k.isLt
      have hpow : 2 ^ j.val * 2 ^ (J - j.val) = 2 ^ J := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      nlinarith [Nat.one_le_two_pow (n := J - j.val)]⟩
    have hr₀ : (haarLepikBasis (J := J) (some ⟨j, k⟩) (collocationMidpoint J r₀)) ^ 2 = 1 := by
      have hin : lepikBeta1 j.val k.val ≤ collocationMidpoint J r₀ ∧
          collocationMidpoint J r₀ < lepikBeta2 j.val k.val := by
        rw [midpoint_in_beta_left_iff hj]
        exact ⟨le_rfl, Nat.lt_add_of_pos_right (by positivity)⟩
      simp [haarLepikBasis_some, hin.1, hin.2]
    refine lt_of_lt_of_le zero_lt_one ?_
    rw [← hr₀]
    exact Finset.single_le_sum
      (f := fun r : Fin (2 * 2 ^ J) ↦
        (haarLepikBasis (some ⟨j, k⟩) (collocationMidpoint J r)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)

private lemma dyadic_interval_trichotomy {j₁ k₁ j₂ k₂ : ℕ} (hlt : j₁ < j₂) :
    Disjoint (Set.Ico (lepikBeta1 j₁ k₁) (lepikBeta3 j₁ k₁))
      (Set.Ico (lepikBeta1 j₂ k₂) (lepikBeta3 j₂ k₂)) ∨
    Set.Ico (lepikBeta1 j₂ k₂) (lepikBeta3 j₂ k₂) ⊆
      Set.Ico (lepikBeta1 j₁ k₁) (lepikBeta2 j₁ k₁) ∨
    Set.Ico (lepikBeta1 j₂ k₂) (lepikBeta3 j₂ k₂) ⊆
      Set.Ico (lepikBeta2 j₁ k₁) (lepikBeta3 j₁ k₁) := by
  have hpow : (2 : ℝ) ^ j₂ = (2 : ℝ) ^ j₁ * (2 : ℝ) ^ (j₂ - j₁) := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ j₁ := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ j₂ := by positivity
  by_cases hdisj : k₂ + 1 ≤ k₁ * 2 ^ (j₂ - j₁) ∨ (k₁ + 1) * 2 ^ (j₂ - j₁) ≤ k₂
  · left; rw [Set.disjoint_iff]; rintro x ⟨hx1, hx2⟩
    simp only [Set.mem_Ico, lepikBeta1_def, lepikBeta3_def] at hx1 hx2
    rcases hdisj with hL | hR
    · have hle_r : ((k₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j₂ ≤ (k₁ : ℝ) / (2 : ℝ) ^ j₁ := by
        rw [div_le_div_iff₀ hpos2 hpos1, hpow]
        have hc : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) * (2 : ℝ) ^ (j₂ - j₁) := by exact_mod_cast hL
        nlinarith
      linarith
    · have hle_r : ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j₁ ≤ (k₂ : ℝ) / (2 : ℝ) ^ j₂ := by
        rw [div_le_div_iff₀ hpos1 hpos2, hpow]
        have hc : ((k₁ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j₂ - j₁) ≤ (k₂ : ℝ) := by exact_mod_cast hR
        nlinarith
      linarith
  · right
    push Not at hdisj
    have hsub_pos : 1 ≤ j₂ - j₁ := Nat.sub_pos_of_lt hlt
    have hsplit : 2 ^ (j₂ - j₁) = 2 * 2 ^ (j₂ - j₁ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsub_pos, Nat.pow_succ']
    by_cases hmid : k₂ < (2 * k₁ + 1) * 2 ^ (j₂ - j₁ - 1)
    · left; intro x hx
      simp only [Set.mem_Ico, lepikBeta1_def, lepikBeta2_def, lepikBeta3_def] at hx ⊢
      refine ⟨le_trans ?_ hx.1, lt_of_lt_of_le hx.2 ?_⟩
      · rw [div_le_div_iff₀ hpos1 hpos2, hpow]
        have hc : (k₁ : ℝ) * (2 : ℝ) ^ (j₂ - j₁) ≤ k₂ := by
          exact_mod_cast (by omega : k₁ * 2 ^ (j₂ - j₁) ≤ k₂)
        nlinarith
      · rw [div_le_div_iff₀ hpos2 (by positivity), hpow]
        have hnat : (k₂ + 1) * 2 ≤ (2 * k₁ + 1) * 2 ^ (j₂ - j₁) := by rw [hsplit]; nlinarith
        have hc : ((k₂ + 1 : ℕ) : ℝ) * 2 ≤ ((2 * k₁ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j₂ - j₁) := by
          exact_mod_cast hnat
        nlinarith
    · right; push Not at hmid; intro x hx
      simp only [Set.mem_Ico, lepikBeta1_def, lepikBeta2_def, lepikBeta3_def] at hx ⊢
      refine ⟨le_trans ?_ hx.1, lt_of_lt_of_le hx.2 ?_⟩
      · rw [div_le_div_iff₀ (by positivity) hpos2, hpow]
        have hnat : (2 * k₁ + 1) * 2 ^ (j₂ - j₁) ≤ k₂ * 2 := by rw [hsplit]; nlinarith
        have hc : ((2 * k₁ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j₂ - j₁) ≤ (k₂ : ℝ) * 2 := by
          exact_mod_cast hnat
        nlinarith
      · rw [div_le_div_iff₀ hpos2 hpos1, hpow]
        have hc : ((k₂ + 1 : ℕ) : ℝ) ≤ ((k₁ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j₂ - j₁) := by
          exact_mod_cast (by omega : k₂ + 1 ≤ (k₁ + 1) * 2 ^ (j₂ - j₁))
        nlinarith

private lemma dyadic_same_level_disjoint {j k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (Set.Ico (lepikBeta1 j k₁) (lepikBeta3 j k₁))
      (Set.Ico (lepikBeta1 j k₂) (lepikBeta3 j k₂)) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx1, hx2⟩
  simp only [Set.mem_Ico, lepikBeta1_def, lepikBeta3_def] at hx1 hx2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(div_le_div_iff_of_pos_right hpos).mpr
      (by exact_mod_cast hlt : ((k₁ + 1 : ℕ) : ℝ) ≤ k₂)]
  · linarith [(div_le_div_iff_of_pos_right hpos).mpr
      (by exact_mod_cast hgt : ((k₂ + 1 : ℕ) : ℝ) ≤ k₁)]

private lemma haarCollocation_sum_const_on_support {J : ℕ}
    (j : Fin (J + 1)) (k : Fin (2 ^ j.val)) (c : ℝ) (g : ℝ → ℝ)
    (hg : ∀ x ∈ Set.Ico (lepikBeta1 j.val k.val) (lepikBeta3 j.val k.val), g x = c) :
    ∑ r : Fin (2 * 2 ^ J),
      g (collocationMidpoint J r) *
        haarLepikBasis (J := J) (some ⟨j, k⟩) (collocationMidpoint J r) = 0 := by
  have hj : j.val ≤ J := Nat.lt_succ_iff.mp j.isLt
  let m := 2 ^ (J - j.val)
  let a := (2 * k.val) * m
  have hm_bound : a + 2 * m ≤ 2 * 2 ^ J := by
    dsimp [a, m]
    have hk : k.val + 1 ≤ 2 ^ j.val := k.isLt
    have hpow : 2 ^ j.val * 2 ^ (J - j.val) = 2 ^ J := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    calc 2 * k.val * 2 ^ (J - j.val) + 2 * 2 ^ (J - j.val)
        = 2 * ((k.val + 1) * 2 ^ (J - j.val)) := by ring
      _ ≤ 2 * (2 ^ j.val * 2 ^ (J - j.val)) := by gcongr
      _ = 2 * 2 ^ J := by rw [hpow]
  have hterm : ∀ r : Fin (2 * 2 ^ J),
      g (collocationMidpoint J r) *
        haarLepikBasis (J := J) (some ⟨j, k⟩) (collocationMidpoint J r) =
      (if a ≤ r.val ∧ r.val < a + m then c
       else if a + m ≤ r.val ∧ r.val < a + 2 * m then -c
       else 0) := by
    intro r
    have hL : (lepikBeta1 j.val k.val ≤ collocationMidpoint J r ∧
        collocationMidpoint J r < lepikBeta2 j.val k.val) ↔ a ≤ r.val ∧ r.val < a + m :=
      midpoint_in_beta_left_iff hj r
    have hR : (lepikBeta2 j.val k.val ≤ collocationMidpoint J r ∧
        collocationMidpoint J r < lepikBeta3 j.val k.val) ↔ a + m ≤ r.val ∧ r.val < a + 2 * m :=
      midpoint_in_beta_right_iff hj r
    have hbm := lepikBeta_strict_mono j.val k.val
    rw [haarLepikBasis_some]
    by_cases h1 : lepikBeta1 j.val k.val ≤ collocationMidpoint J r ∧
        collocationMidpoint J r < lepikBeta2 j.val k.val
    · have hr_in := hL.mp h1
      have hgc : g (collocationMidpoint J r) = c := hg _ ⟨h1.1, lt_trans h1.2 hbm.2⟩
      simp [h1, hr_in, hgc]
    · by_cases h2 : lepikBeta2 j.val k.val ≤ collocationMidpoint J r ∧
          collocationMidpoint J r < lepikBeta3 j.val k.val
      · have hr_not1 : ¬(a ≤ r.val ∧ r.val < a + m) := fun hc ↦ h1 (hL.mpr hc)
        have hr_in2 := hR.mp h2
        have hgc : g (collocationMidpoint J r) = c := hg _ ⟨le_trans hbm.1.le h2.1, h2.2⟩
        simp [h1, h2, hr_not1, hr_in2, hgc]
      · have hr_not1 : ¬(a ≤ r.val ∧ r.val < a + m) := fun hc ↦ h1 (hL.mpr hc)
        have hr_not2 : ¬(a + m ≤ r.val ∧ r.val < a + 2 * m) := fun hc ↦ h2 (hR.mpr hc)
        simp [h1, h2, hr_not1, hr_not2]
  simp_rw [hterm]
  exact sum_fin_haar_block a m hm_bound c

private lemma haarCollocation_col_orthog (J : ℕ) {i₁ i₂ : LepikWaveletIndex J} (hne : i₁ ≠ i₂) :
    ∑ r : Fin (2 * 2 ^ J),
      haarLepikBasis i₁ (collocationMidpoint J r) *
        haarLepikBasis i₂ (collocationMidpoint J r) = 0 := by
  cases i₁ with
  | none =>
    cases i₂ with
    | none => exact (hne rfl).elim
    | some jk =>
      refine haarCollocation_sum_const_on_support jk.1 jk.2 1 (haarLepikBasis none) fun x hx ↦ ?_
      have hpos : (0 : ℝ) < (2 : ℝ) ^ jk.1.val := by positivity
      have hx0 : 0 ≤ x := le_trans (by rw [lepikBeta1_def]; positivity) hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2
        (by rw [lepikBeta3_def, div_le_one hpos]; exact_mod_cast jk.2.isLt)
      simp [haarLepikBasis_none, hx0, hx1]
  | some jk₁ =>
    cases i₂ with
    | none =>
      rw [Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]
      refine haarCollocation_sum_const_on_support jk₁.1 jk₁.2 1 (haarLepikBasis none) fun x hx ↦ ?_
      have hpos : (0 : ℝ) < (2 : ℝ) ^ jk₁.1.val := by positivity
      have hx0 : 0 ≤ x := le_trans (by rw [lepikBeta1_def]; positivity) hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2
        (by rw [lepikBeta3_def, div_le_one hpos]; exact_mod_cast jk₁.2.isLt)
      simp [haarLepikBasis_none, hx0, hx1]
    | some jk₂ =>
      rcases jk₁ with ⟨j₁, k₁⟩; rcases jk₂ with ⟨j₂, k₂⟩
      wlog hle : j₁.val ≤ j₂.val generalizing j₁ k₁ j₂ k₂
      · rw [Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]
        exact this j₂ k₂ j₁ k₁ hne.symm (le_of_not_ge hle)
      rcases eq_or_lt_of_le hle with hjeq | hjlt
      · obtain rfl : j₁ = j₂ := Fin.ext hjeq
        have hkne : k₁.val ≠ k₂.val :=
          fun hkeq ↦ hne (congr_arg Option.some (congr_arg (Sigma.mk j₁) (Fin.ext hkeq)))
        have hdisj := dyadic_same_level_disjoint (j := j₁.val) hkne
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hm1 : collocationMidpoint J r ∈
            Set.Ico (lepikBeta1 j₁.val k₁.val) (lepikBeta3 j₁.val k₁.val)
        · rw [haarLepikBasis_some_eq_zero_of_notMem j₁ k₂ (Set.disjoint_left.mp hdisj hm1),
            mul_zero]
        · rw [haarLepikBasis_some_eq_zero_of_notMem j₁ k₁ hm1, zero_mul]
      · rcases dyadic_interval_trichotomy (k₁ := k₁.val) (k₂ := k₂.val) hjlt with
            hdisj | hsubL | hsubR
        · refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hm1 : collocationMidpoint J r ∈
              Set.Ico (lepikBeta1 j₁.val k₁.val) (lepikBeta3 j₁.val k₁.val)
          · rw [haarLepikBasis_some_eq_zero_of_notMem j₂ k₂ (Set.disjoint_left.mp hdisj hm1),
              mul_zero]
          · rw [haarLepikBasis_some_eq_zero_of_notMem j₁ k₁ hm1, zero_mul]
        · refine haarCollocation_sum_const_on_support j₂ k₂ 1
            (haarLepikBasis (some ⟨j₁, k₁⟩)) fun x hx ↦ ?_
          simp [haarLepikBasis_some, (hsubL hx).1, (hsubL hx).2]
        · refine haarCollocation_sum_const_on_support j₂ k₂ (-1)
            (haarLepikBasis (some ⟨j₁, k₁⟩)) fun x hx ↦ ?_
          have hxR := hsubR hx
          have hnotL : ¬(lepikBeta1 j₁.val k₁.val ≤ x ∧ x < lepikBeta2 j₁.val k₁.val) :=
            fun hc ↦ by linarith [hc.2, hxR.1]
          simp [haarLepikBasis_some, hnotL, hxR.1, hxR.2]

/-- Nonsingularity of the `(2 M) × (2 M)` classical Lepik–Haar midpoint collocation matrix at
every resolution level `J : ℕ`. -/
theorem isUnit_haarCollocationMatrix (J : ℕ) : IsUnit (haarCollocationMatrix J) := by
  let D : Matrix (Fin (2 * 2 ^ J)) (Fin (2 * 2 ^ J)) ℝ :=
    Matrix.diagonal fun σ ↦
      (∑ r : Fin (2 * 2 ^ J),
        (haarLepikBasis ((lepikIndexEquiv J).symm σ) (collocationMidpoint J r)) ^ 2)⁻¹
  have hleft : (D * (haarCollocationMatrix J)ᵀ) * haarCollocationMatrix J = 1 := by
    rw [Matrix.mul_assoc]
    ext σ₁ σ₂
    rw [Matrix.mul_apply, Finset.sum_eq_single σ₁
      (fun b _ hb ↦ by simp [D, Matrix.diagonal_apply_ne _ hb.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [D, Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.transpose_apply,
      haarCollocationMatrix_apply]
    by_cases heq : σ₁ = σ₂
    · subst heq
      simp only [Matrix.one_apply_eq, ← sq]
      exact inv_mul_cancel₀ (haarCollocation_col_dot_self J _).ne'
    · rw [Matrix.one_apply_ne heq]
      have horth := haarCollocation_col_orthog J
        (i₁ := (lepikIndexEquiv J).symm σ₁) (i₂ := (lepikIndexEquiv J).symm σ₂)
        (fun h ↦ heq ((lepikIndexEquiv J).symm.injective h))
      rw [horth, mul_zero]
  rw [Matrix.isUnit_iff_isUnit_det]
  exact IsUnit.mk0 _ (Matrix.det_ne_zero_of_left_inverse hleft)

/-- Unique Haar collocation coefficient vector `a = H⁻¹ (f(η_r))_r` solving `\eqref{P1_eq6}` at
the `2 * 2 ^ J` collocation midpoints. -/
def haarCollocationCoeffs (J : ℕ) (f : ℝ → ℝ) : Fin (2 * 2 ^ J) → ℝ :=
  (haarCollocationMatrix J)⁻¹.mulVec (fun r ↦ f (collocationMidpoint J r))

/-- Definitional unfolding of `haarCollocationCoeffs`. -/
theorem haarCollocationCoeffs_def (J : ℕ) (f : ℝ → ℝ) :
    haarCollocationCoeffs J f =
      (haarCollocationMatrix J)⁻¹.mulVec (fun r ↦ f (collocationMidpoint J r)) := by rfl

/-- Truncated Haar collocation approximation `∑_{σ=1}^{2M} a_σ h_σ(x)` on `[0, 1)`. -/
def haarCollocationApprox (J : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ σ : Fin (2 * 2 ^ J),
    haarCollocationCoeffs J f σ * haarLepikBasis ((lepikIndexEquiv J).symm σ) x

/-- Definitional unfolding of `haarCollocationApprox`. -/
theorem haarCollocationApprox_def (J : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    haarCollocationApprox J f x =
      ∑ σ : Fin (2 * 2 ^ J),
        haarCollocationCoeffs J f σ * haarLepikBasis ((lepikIndexEquiv J).symm σ) x := by rfl

private lemma haarLepikBasis_const_on_cell (J : ℕ) (idx : LepikWaveletIndex J)
    (r : Fin (2 * 2 ^ J)) {x : ℝ}
    (hx : x ∈ Set.Ico (collocationGridPoint J r.val) (collocationGridPoint J (r.val + 1))) :
    haarLepikBasis idx x = haarLepikBasis idx (collocationMidpoint J r) := by
  have hcell_sub_unit : collocationGridPoint J r.val ≥ 0 ∧
      collocationGridPoint J (r.val + 1) ≤ 1 := by
    rw [collocationGridPoint_def, collocationGridPoint_def, lepikDelta_def]
    have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ J := by positivity
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div, div_le_one hpos]
    exact_mod_cast (show r.val + 1 ≤ 2 * 2 ^ J from r.isLt)
  have hgrid_eq : ∀ (j : ℕ) (hj : j ≤ J) (m : ℕ),
      (m : ℝ) / (2 * (2 : ℝ) ^ j) = collocationGridPoint J (m * 2 ^ (J - j)) := by
    intro j hj m
    rw [collocationGridPoint_def, lepikDelta_def]
    have hpow : (2 : ℝ) ^ J = (2 : ℝ) ^ j * (2 : ℝ) ^ (J - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    rw [hpow]; push_cast; field_simp [h2j]
  have hm := collocationMidpoint_mem_cell J r
  cases idx with
  | none =>
    have hx_u : 0 ≤ x ∧ x < 1 :=
      ⟨le_trans hcell_sub_unit.1 hx.1, lt_of_lt_of_le hx.2 hcell_sub_unit.2⟩
    have hm_u : 0 ≤ collocationMidpoint J r ∧ collocationMidpoint J r < 1 :=
      ⟨le_trans hcell_sub_unit.1 hm.1, lt_of_lt_of_le hm.2 hcell_sub_unit.2⟩
    simp [haarLepikBasis_none, hx_u.1, hx_u.2, hm_u.1, hm_u.2]
  | some jk =>
    rcases jk with ⟨j, k⟩
    have hj : j.val ≤ J := Nat.lt_succ_iff.mp j.isLt
    have h2j : (2 : ℝ) ^ j.val ≠ 0 := by positivity
    have hb1 : lepikBeta1 j.val k.val =
        collocationGridPoint J ((2 * k.val) * 2 ^ (J - j.val)) := by
      rw [lepikBeta1_def, ← hgrid_eq j.val hj (2 * k.val)]; push_cast; field_simp [h2j]
    have hb2 : lepikBeta2 j.val k.val =
        collocationGridPoint J ((2 * k.val + 1) * 2 ^ (J - j.val)) := by
      rw [lepikBeta2_def, ← hgrid_eq j.val hj (2 * k.val + 1)]
    have hb3 : lepikBeta3 j.val k.val =
        collocationGridPoint J ((2 * k.val + 2) * 2 ^ (J - j.val)) := by
      rw [lepikBeta3_def, ← hgrid_eq j.val hj (2 * k.val + 2)]; push_cast; field_simp [h2j]
    have hmono_grid : ∀ a b : ℕ, collocationGridPoint J a ≤ collocationGridPoint J b ↔ a ≤ b := by
      intro a b
      rw [collocationGridPoint_def, collocationGridPoint_def,
        mul_le_mul_iff_left₀ (lepikDelta_pos J)]
      exact Nat.cast_le
    have hcell_iff : ∀ a b : ℕ,
        (collocationGridPoint J a ≤ x ∧ x < collocationGridPoint J b) ↔
        (collocationGridPoint J a ≤ collocationMidpoint J r ∧
          collocationMidpoint J r < collocationGridPoint J b) := by
      intro a b
      have hstep : ∀ u ∈ Set.Ico (collocationGridPoint J r.val)
          (collocationGridPoint J (r.val + 1)),
          (collocationGridPoint J a ≤ u ∧ u < collocationGridPoint J b ↔
            a ≤ r.val ∧ r.val + 1 ≤ b) := by
        intro u hu; constructor
        · intro h; refine ⟨?_, ?_⟩
          · by_contra hc; push Not at hc; linarith [hu.2, h.1, (hmono_grid _ _).mpr hc]
          · by_contra hc; push Not at hc
            linarith [hu.1, h.2, (hmono_grid _ _).mpr (by omega : b ≤ r.val)]
        · intro h
          exact ⟨le_trans ((hmono_grid _ _).mpr h.1) hu.1,
            lt_of_lt_of_le hu.2 ((hmono_grid _ _).mpr h.2)⟩
      rw [hstep x hx, hstep _ hm]
    rw [haarLepikBasis_some, haarLepikBasis_some, hb1, hb2, hb3]
    simp only [hcell_iff]

/-- Exact collocation interpolation property: at every collocation midpoint `η_r`,
`haarCollocationApprox J f (collocationMidpoint J r) = f (collocationMidpoint J r)`. -/
@[simp]
theorem haarCollocationApprox_midpoint (J : ℕ) (f : ℝ → ℝ) (r : Fin (2 * 2 ^ J)) :
    haarCollocationApprox J f (collocationMidpoint J r) = f (collocationMidpoint J r) := by
  have hunit := isUnit_haarCollocationMatrix J
  have hmul : (haarCollocationMatrix J).mulVec (haarCollocationCoeffs J f) =
      fun r' ↦ f (collocationMidpoint J r') := by
    rw [haarCollocationCoeffs_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hr := congr_fun hmul r
  rw [haarCollocationApprox_def, ← hr, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [haarCollocationMatrix_apply, mul_comm]

/-- On each subinterval `[r * Δς, (r + 1) * Δς)`, the Haar collocation approximant equals the
midpoint sample `f (collocationMidpoint J r)`. -/
theorem haarCollocationApprox_eq_midpointStep (J : ℕ) (f : ℝ → ℝ) (r : Fin (2 * 2 ^ J)) {x : ℝ}
    (hx : x ∈ Set.Ico (collocationGridPoint J r.val) (collocationGridPoint J (r.val + 1))) :
    haarCollocationApprox J f x = f (collocationMidpoint J r) := by
  rw [haarCollocationApprox_def, ← haarCollocationApprox_midpoint J f r, haarCollocationApprox_def]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [haarLepikBasis_const_on_cell J _ r hx]

/-- Quantitative uniform `L^∞` error bound for the Lepik–Haar collocation approximation of
`x ↦ x ^ 2` on `[0, 1)`: for all `J : ℕ` and `x ∈ [0, 1)`,
`|haarCollocationApprox J (· ^ 2) x - x ^ 2| ≤ (8 * 2 ^ J - 1) / (16 * 4 ^ J) ≤ 1 / (2 * 2 ^ J)`.
-/
theorem haarCollocationApprox_sq_error_bound (J : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |haarCollocationApprox J (fun t ↦ t ^ 2) x - x ^ 2| ≤
      (8 * (2 : ℝ) ^ J - 1) / (16 * (4 : ℝ) ^ J) := by
  have hd : 0 < lepikDelta J := lepikDelta_pos J
  have hN_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ J := by positivity
  have hprod_nonneg : 0 ≤ x * (2 * (2 : ℝ) ^ J) := mul_nonneg hx.1 hN_pos.le
  let k := Nat.floor (x * (2 * (2 : ℝ) ^ J))
  have hk_lt : k < 2 * 2 ^ J := by
    have hlt : x * (2 * (2 : ℝ) ^ J) < ((2 * 2 ^ J : ℕ) : ℝ) := by push_cast; nlinarith [hx.2]
    exact (Nat.floor_lt hprod_nonneg).mpr hlt
  let r : Fin (2 * 2 ^ J) := ⟨k, hk_lt⟩
  have hx_cell : x ∈ Set.Ico (collocationGridPoint J r.val)
      (collocationGridPoint J (r.val + 1)) := by
    rw [Set.mem_Ico, collocationGridPoint_def, collocationGridPoint_def, lepikDelta_def]
    exact ⟨by rw [mul_one_div, div_le_iff₀ hN_pos]; exact Nat.floor_le hprod_nonneg,
      by rw [mul_one_div, lt_div_iff₀ hN_pos]; push_cast; exact Nat.lt_floor_add_one _⟩
  rw [haarCollocationApprox_eq_midpointStep J (fun t ↦ t ^ 2) r hx_cell]
  have hdist : |collocationMidpoint J r - x| ≤ lepikDelta J / 2 := by
    rw [collocationMidpoint_def, collocationGridPoint_def, collocationGridPoint_def, abs_le]
    simp only [Set.mem_Ico, collocationGridPoint_def] at hx_cell
    push_cast at hx_cell ⊢; constructor <;> linarith [hx_cell.1, hx_cell.2]
  have hsum_le : |collocationMidpoint J r + x| ≤ 2 - lepikDelta J / 2 := by
    have hm_max : collocationMidpoint J r ≤ 1 - lepikDelta J / 2 := by
      have hrcast : (r.val : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ J := by
        exact_mod_cast (show r.val + 1 ≤ 2 * 2 ^ J from r.isLt)
      rw [collocationMidpoint_eq, lepikDelta_def]
      have h2J : (2 : ℝ) ^ J ≠ 0 := by positivity
      have hle_num : ((2 * r.val + 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ J - 1 := by push_cast; linarith
      calc ((2 * r.val + 1 : ℕ) : ℝ) / (4 * (2 : ℝ) ^ J)
          ≤ (4 * (2 : ℝ) ^ J - 1) / (4 * (2 : ℝ) ^ J) := by gcongr
        _ = 1 - 1 / (2 * (2 : ℝ) ^ J) / 2 := by field_simp [h2J]; ring
    rw [abs_of_nonneg (by linarith [(midpoint_mem_unit J r).1, hx.1])]; linarith [hx.2]
  have h4pow : (4 : ℝ) ^ J = ((2 : ℝ) ^ J) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  calc
    |(collocationMidpoint J r) ^ 2 - x ^ 2|
      = |collocationMidpoint J r - x| * |collocationMidpoint J r + x| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (lepikDelta J / 2) * (2 - lepikDelta J / 2) :=
        mul_le_mul hdist hsum_le (abs_nonneg _) (by positivity)
    _ = (8 * (2 : ℝ) ^ J - 1) / (16 * (4 : ℝ) ^ J) := by
        rw [lepikDelta_def, h4pow]
        have h2J : (2 : ℝ) ^ J ≠ 0 := by positivity
        field_simp [h2J]; ring

/-- Concrete `J = 1` benchmark for the classical Haar collocation error on `x ↦ x ^ 2`
(comparing with Table `\ref{tab:sample}`): uniform bound `15 / 64` on `[0, 1)`, and exact value
`9 / 64 = 0.140625` at `x = 1 / 2` on the third subinterval (`η₃ = 5 / 8`). -/
theorem haarCollocationApprox_sq_error_J1 :
    (∀ x ∈ Set.Ico (0 : ℝ) 1,
      |haarCollocationApprox 1 (fun t ↦ t ^ 2) x - x ^ 2| ≤ 15 / 64) ∧
    |(collocationMidpoint 1 ⟨2, by norm_num⟩) ^ 2 - (1 / 2 : ℝ) ^ 2| = 9 / 64 := by
  refine ⟨fun x hx ↦ ?_, by rw [collocationMidpoint_eq]; norm_num⟩
  have hb := haarCollocationApprox_sq_error_bound 1 hx; norm_num at hb; exact hb

/-! ### 4. Unimodular SAFT–Haar collocation system and `L²([0, 1), ℂ)` Hilbert basis -/

/-- Unimodular SAFT chirp envelope `exp(-i (A x² + 2 p x) / (2 B))` on `ℝ`. -/
def saftChirpEnvelope (S : SAFTParam) (x : ℝ) : ℂ :=
  Complex.exp (-(((S.a * x ^ 2 + 2 * S.p * x) / (2 * S.b) : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `saftChirpEnvelope`. -/
theorem saftChirpEnvelope_def (S : SAFTParam) (x : ℝ) :
    saftChirpEnvelope S x =
      Complex.exp (-(((S.a * x ^ 2 + 2 * S.p * x) / (2 * S.b) : ℝ) : ℂ) * Complex.I) := by rfl

/-- Unit-modulus property of `saftChirpEnvelope`. -/
@[simp]
theorem norm_saftChirpEnvelope (S : SAFTParam) (x : ℝ) : ‖saftChirpEnvelope S x‖ = 1 := by
  rw [saftChirpEnvelope_def, ← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

/-- The unimodular SAFT chirp envelope is nowhere zero. -/
theorem saftChirpEnvelope_ne_zero (S : SAFTParam) (x : ℝ) : saftChirpEnvelope S x ≠ 0 := by
  rw [saftChirpEnvelope_def]; exact Complex.exp_ne_zero _

/-- Unnormalized complex SAFT–Haar basis function at finite resolution `J`, obtained by modulating
`haarLepikBasis idx` with the unimodular chirp `saftChirpEnvelope S`. -/
def saftHaarIntervalBasisFun (S : SAFTParam) {J : ℕ} (idx : LepikWaveletIndex J) (x : ℝ) : ℂ :=
  saftChirpEnvelope S x * (haarLepikBasis idx x : ℂ)

/-- Definitional unfolding of `saftHaarIntervalBasisFun`. -/
theorem saftHaarIntervalBasisFun_def (S : SAFTParam) {J : ℕ} (idx : LepikWaveletIndex J) (x : ℝ) :
    saftHaarIntervalBasisFun S idx x =
      saftChirpEnvelope S x * (haarLepikBasis idx x : ℂ) := by rfl

/-- Complex `(2 M) × (2 M)` midpoint collocation matrix for `saftHaarIntervalBasisFun S`. -/
def saftHaarCollocationMatrix (S : SAFTParam) (J : ℕ) :
    Matrix (Fin (2 * 2 ^ J)) (Fin (2 * 2 ^ J)) ℂ :=
  Matrix.of fun r σ ↦
    saftHaarIntervalBasisFun S ((lepikIndexEquiv J).symm σ) (collocationMidpoint J r)

/-- Definitional unfolding of `saftHaarCollocationMatrix`. -/
theorem saftHaarCollocationMatrix_def (S : SAFTParam) (J : ℕ) :
    saftHaarCollocationMatrix S J =
      Matrix.of fun r σ ↦
        saftHaarIntervalBasisFun S ((lepikIndexEquiv J).symm σ) (collocationMidpoint J r) := by rfl

/-- Matrix entry evaluation for `saftHaarCollocationMatrix`. -/
@[simp]
theorem saftHaarCollocationMatrix_apply (S : SAFTParam) (J : ℕ) (r σ : Fin (2 * 2 ^ J)) :
    saftHaarCollocationMatrix S J r σ =
      saftHaarIntervalBasisFun S ((lepikIndexEquiv J).symm σ) (collocationMidpoint J r) := by rfl

/-- Nonsingularity of the complex SAFT–Haar midpoint collocation matrix for **every**
`S : SAFTParam` and **every** resolution level `J : ℕ`. -/
theorem isUnit_saftHaarCollocationMatrix (S : SAFTParam) (J : ℕ) :
    IsUnit (saftHaarCollocationMatrix S J) := by
  have hfact : saftHaarCollocationMatrix S J =
      Matrix.diagonal (fun r ↦ saftChirpEnvelope S (collocationMidpoint J r)) *
        (haarCollocationMatrix J).map (algebraMap ℝ ℂ) := by
    ext r σ
    rw [Matrix.mul_apply, Finset.sum_eq_single r
      (fun b _ hb ↦ by simp [Matrix.diagonal_apply_ne _ hb.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [saftHaarIntervalBasisFun_def]
  rw [hfact]
  refine IsUnit.mul ?_ ?_
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun r _ ↦ saftChirpEnvelope_ne_zero S _)
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hmap : (haarCollocationMatrix J).map (algebraMap ℝ ℂ) =
        (algebraMap ℝ ℂ).mapMatrix (haarCollocationMatrix J) := rfl
    rw [hmap, ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_haarCollocationMatrix J)).map
      (algebraMap ℝ ℂ)

/-- Truncated complex SAFT–Haar midpoint collocation approximant on `[0, 1)`. -/
def saftHaarCollocationApprox (S : SAFTParam) (J : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ σ : Fin (2 * 2 ^ J),
    ((saftHaarCollocationMatrix S J)⁻¹.mulVec (fun r ↦ f (collocationMidpoint J r)) σ) *
      saftHaarIntervalBasisFun S ((lepikIndexEquiv J).symm σ) x

/-- Definitional unfolding of `saftHaarCollocationApprox`. -/
theorem saftHaarCollocationApprox_def (S : SAFTParam) (J : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    saftHaarCollocationApprox S J f x =
      ∑ σ : Fin (2 * 2 ^ J),
        ((saftHaarCollocationMatrix S J)⁻¹.mulVec (fun r ↦ f (collocationMidpoint J r)) σ) *
          saftHaarIntervalBasisFun S ((lepikIndexEquiv J).symm σ) x := by rfl

/-- Exact collocation interpolation at all `2 * 2 ^ J` midpoints for `saftHaarCollocationApprox`. -/
@[simp]
theorem saftHaarCollocationApprox_midpoint (S : SAFTParam) (J : ℕ) (f : ℝ → ℂ)
    (r : Fin (2 * 2 ^ J)) :
    saftHaarCollocationApprox S J f (collocationMidpoint J r) = f (collocationMidpoint J r) := by
  have hunit := isUnit_saftHaarCollocationMatrix S J
  have hmul : (saftHaarCollocationMatrix S J).mulVec
      ((saftHaarCollocationMatrix S J)⁻¹.mulVec (fun r' ↦ f (collocationMidpoint J r'))) =
      fun r' ↦ f (collocationMidpoint J r') := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  rw [saftHaarCollocationApprox_def, ← congr_fun hmul r, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [saftHaarCollocationMatrix_apply, mul_comm]

/-- Countable dyadic index type `Option (Σ j : ℕ, Fin (2 ^ j))` on `[0, 1)`. -/
abbrev HaarDyadicIndex : Type := Option (Σ j : ℕ, Fin (2 ^ j))

/-- Restricted Lebesgue measure on `[0, 1)`. -/
abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

private instance : IsFiniteMeasure unitIntervalMeasure :=
  isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne

private lemma unitInterval_meas_ne_top (s : Set ℝ) : unitIntervalMeasure s ≠ ∞ :=
  (measure_lt_top unitIntervalMeasure s).ne

private abbrev unitIndLp (s : Set ℝ) (hs : MeasurableSet s) (c : ℂ) :
    Lp ℂ 2 unitIntervalMeasure :=
  indicatorConstLp (μ := unitIntervalMeasure) 2 hs (unitInterval_meas_ne_top s) c

/-- `L²([0, 1), ℂ)` element representing the `i`-th normalized classical Haar wavelet. -/
def haarOrthonormalLp : HaarDyadicIndex → Lp ℂ 2 unitIntervalMeasure
  | none => unitIndLp (Set.Ico (0 : ℝ) 1) measurableSet_Ico 1
  | some ⟨j, k⟩ =>
    unitIndLp (Set.Ico (lepikBeta1 j k.val) (lepikBeta2 j k.val)) measurableSet_Ico
        (((2 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) -
      unitIndLp (Set.Ico (lepikBeta2 j k.val) (lepikBeta3 j k.val)) measurableSet_Ico
        (((2 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ)

private lemma unitIntervalMeasure_real_subinterval {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hb : b ≤ 1) :
    unitIntervalMeasure.real (Set.Ico a b) = b - a := by
  have hsub : Set.Ico a b ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨le_trans ha hx.1, lt_of_lt_of_le hx.2 hb⟩
  rw [Measure.real, unitIntervalMeasure, Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_self_of_subset_left hsub, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]

private lemma beta_bounds_in_unit (j : ℕ) (k : Fin (2 ^ j)) :
    0 ≤ lepikBeta1 j k.val ∧ lepikBeta1 j k.val ≤ lepikBeta2 j k.val ∧
      lepikBeta2 j k.val ≤ lepikBeta3 j k.val ∧ lepikBeta3 j k.val ≤ 1 := by
  have hm := lepikBeta_strict_mono j k.val
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  exact ⟨by rw [lepikBeta1_def]; positivity, hm.1.le, hm.2.le,
    by rw [lepikBeta3_def, div_le_one hpos]; exact_mod_cast k.isLt⟩

private lemma inner_unitInd (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (a b : ℂ) :
    ⟪unitIndLp s hs a, unitIndLp t ht b⟫_ℂ = unitIntervalMeasure.real (s ∩ t) • ⟪a, b⟫_ℂ :=
  L2.inner_indicatorConstLp_indicatorConstLp hs ht (unitInterval_meas_ne_top s)
    (unitInterval_meas_ne_top t) a b

private lemma beta_half_lengths (j : ℕ) (k : Fin (2 ^ j)) :
    lepikBeta2 j k.val - lepikBeta1 j k.val = 1 / (2 * (2 : ℝ) ^ j) ∧
      lepikBeta3 j k.val - lepikBeta2 j k.val = 1 / (2 * (2 : ℝ) ^ j) := by
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  rw [lepikBeta1_def, lepikBeta2_def, lepikBeta3_def]
  constructor <;> · push_cast; field_simp [h2j]; ring

private lemma inner_none_some_haarOrthonormalLp (j : ℕ) (k : Fin (2 ^ j)) :
    ⟪haarOrthonormalLp none, haarOrthonormalLp (some ⟨j, k⟩)⟫_ℂ = 0 := by
  simp only [haarOrthonormalLp]
  rw [inner_sub_right, inner_unitInd, inner_unitInd]
  have hb := beta_bounds_in_unit j k
  rw [Set.inter_eq_self_of_subset_right (Set.Ico_subset_Ico hb.1 (le_trans hb.2.2.1 hb.2.2.2)),
    Set.inter_eq_self_of_subset_right (Set.Ico_subset_Ico (le_trans hb.1 hb.2.1) hb.2.2.2),
    unitIntervalMeasure_real_subinterval hb.2.1 hb.1 (le_trans hb.2.2.1 hb.2.2.2),
    unitIntervalMeasure_real_subinterval hb.2.2.1 (le_trans hb.1 hb.2.1) hb.2.2.2,
    (beta_half_lengths j k).1, (beta_half_lengths j k).2, sub_self]

private lemma orthonormal_haarOrthonormalLp : Orthonormal ℂ haarOrthonormalLp := by
  classical
  rw [orthonormal_iff_ite]; intro i₁ i₂
  let hhalf_len := beta_half_lengths
  cases i₁ with
  | none =>
    cases i₂ with
    | none =>
      simp only [↓reduceIte, haarOrthonormalLp]
      rw [inner_unitInd, Set.inter_self,
        unitIntervalMeasure_real_subinterval zero_le_one le_rfl le_rfl]; simp
    | some jk => simp [inner_none_some_haarOrthonormalLp jk.1 jk.2]
  | some jk₁ =>
    cases i₂ with
    | none =>
      rw [← inner_conj_symm, inner_none_some_haarOrthonormalLp jk₁.1 jk₁.2, map_zero]; simp
    | some jk₂ =>
      by_cases heq : jk₁ = jk₂
      · subst heq; rcases jk₁ with ⟨j₁, k₁⟩
        simp only [↓reduceIte, haarOrthonormalLp]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_unitInd, inner_unitInd, inner_unitInd, inner_unitInd]
        have hb := beta_bounds_in_unit j₁ k₁
        have hLR : Set.Ico (lepikBeta1 j₁ k₁.val) (lepikBeta2 j₁ k₁.val) ∩
            Set.Ico (lepikBeta2 j₁ k₁.val) (lepikBeta3 j₁ k₁.val) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
        have hRL : Set.Ico (lepikBeta2 j₁ k₁.val) (lepikBeta3 j₁ k₁.val) ∩
            Set.Ico (lepikBeta1 j₁ k₁.val) (lepikBeta2 j₁ k₁.val) = ∅ := by
          rw [Set.inter_comm, hLR]
        rw [Set.inter_self, Set.inter_self, hLR, hRL,
          show unitIntervalMeasure.real ∅ = 0 by simp [Measure.real],
          zero_smul, sub_zero, zero_sub, sub_neg_eq_add]
        rw [unitIntervalMeasure_real_subinterval hb.2.1 hb.1 (le_trans hb.2.2.1 hb.2.2.2),
          unitIntervalMeasure_real_subinterval hb.2.2.1 (le_trans hb.1 hb.2.1) hb.2.2.2,
          (hhalf_len j₁ k₁).1, (hhalf_len j₁ k₁).2, RCLike.inner_apply, Complex.conj_ofReal,
          Complex.real_smul, ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
          ← Complex.ofReal_mul, ← Real.rpow_add two_pos, add_halves, Real.rpow_natCast]
        have h2j : (2 : ℝ) ^ j₁ ≠ 0 := by positivity
        exact_mod_cast (show (1 / (2 * (2 : ℝ) ^ j₁) + 1 / (2 * (2 : ℝ) ^ j₁)) *
          (2 : ℝ) ^ j₁ = 1 by field_simp [h2j]; ring)
      · rcases jk₁ with ⟨j₁, k₁⟩; rcases jk₂ with ⟨j₂, k₂⟩
        have hne_opt : (some ⟨j₁, k₁⟩ : HaarDyadicIndex) ≠ some ⟨j₂, k₂⟩ :=
          fun h ↦ heq (Option.some.inj h)
        simp only [hne_opt, ↓reduceIte]
        suffices horth : ∀ {a₁ : ℕ} {b₁ : Fin (2 ^ a₁)} {a₂ : ℕ} {b₂ : Fin (2 ^ a₂)},
            (⟨a₁, b₁⟩ : Σ j : ℕ, Fin (2 ^ j)) ≠ ⟨a₂, b₂⟩ → a₁ ≤ a₂ →
            ⟪haarOrthonormalLp (some ⟨a₁, b₁⟩), haarOrthonormalLp (some ⟨a₂, b₂⟩)⟫_ℂ = 0 by
          rcases le_total j₁ j₂ with hle | hge
          · exact horth heq hle
          · rw [← inner_conj_symm, horth (Ne.symm heq) hge, map_zero]
        intro a₁ b₁ a₂ b₂ hne' hle
        have htri : Disjoint (Set.Ico (lepikBeta1 a₁ b₁.val) (lepikBeta3 a₁ b₁.val))
            (Set.Ico (lepikBeta1 a₂ b₂.val) (lepikBeta3 a₂ b₂.val)) ∨
          Set.Ico (lepikBeta1 a₂ b₂.val) (lepikBeta3 a₂ b₂.val) ⊆
            Set.Ico (lepikBeta1 a₁ b₁.val) (lepikBeta2 a₁ b₁.val) ∨
          Set.Ico (lepikBeta1 a₂ b₂.val) (lepikBeta3 a₂ b₂.val) ⊆
            Set.Ico (lepikBeta2 a₁ b₁.val) (lepikBeta3 a₁ b₁.val) := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl (dyadic_same_level_disjoint fun hb ↦ hne' (by congr; exact Fin.ext hb))
          · exact dyadic_interval_trichotomy hlt
        simp only [haarOrthonormalLp]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_unitInd, inner_unitInd, inner_unitInd, inner_unitInd]
        have hb₂ := beta_bounds_in_unit a₂ b₂
        have hb₁ := beta_bounds_in_unit a₁ b₁
        have hL1 := Set.Ico_subset_Ico (le_refl (lepikBeta1 a₁ b₁.val)) hb₁.2.2.1
        have hR1 := Set.Ico_subset_Ico hb₁.2.1 (le_refl (lepikBeta3 a₁ b₁.val))
        have hL2 := Set.Ico_subset_Ico (le_refl (lepikBeta1 a₂ b₂.val)) hb₂.2.2.1
        have hR2 := Set.Ico_subset_Ico hb₂.2.1 (le_refl (lepikBeta3 a₂ b₂.val))
        rcases htri with hdisj | hsubL | hsubR
        · simp [Set.disjoint_iff_inter_eq_empty.mp (hdisj.mono hL1 hL2),
            Set.disjoint_iff_inter_eq_empty.mp (hdisj.mono hL1 hR2),
            Set.disjoint_iff_inter_eq_empty.mp (hdisj.mono hR1 hL2),
            Set.disjoint_iff_inter_eq_empty.mp (hdisj.mono hR1 hR2), Measure.real]
        · have hdR : Disjoint (Set.Ico (lepikBeta2 a₁ b₁.val) (lepikBeta3 a₁ b₁.val))
              (Set.Ico (lepikBeta1 a₁ b₁.val) (lepikBeta2 a₁ b₁.val)) :=
            Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by simp only [Set.mem_Ico] at h1 h2; linarith
          rw [Set.inter_eq_self_of_subset_right (hL2.trans hsubL),
            Set.inter_eq_self_of_subset_right (hR2.trans hsubL),
            Set.disjoint_iff_inter_eq_empty.mp (hdR.mono le_rfl (hL2.trans hsubL)),
            Set.disjoint_iff_inter_eq_empty.mp (hdR.mono le_rfl (hR2.trans hsubL)),
            unitIntervalMeasure_real_subinterval hb₂.2.1 hb₂.1 (le_trans hb₂.2.2.1 hb₂.2.2.2),
            unitIntervalMeasure_real_subinterval hb₂.2.2.1 (le_trans hb₂.1 hb₂.2.1) hb₂.2.2.2,
            (hhalf_len a₂ b₂).1, (hhalf_len a₂ b₂).2]; simp [Measure.real]
        · have hdL : Disjoint (Set.Ico (lepikBeta1 a₁ b₁.val) (lepikBeta2 a₁ b₁.val))
              (Set.Ico (lepikBeta2 a₁ b₁.val) (lepikBeta3 a₁ b₁.val)) :=
            Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by simp only [Set.mem_Ico] at h1 h2; linarith
          rw [Set.disjoint_iff_inter_eq_empty.mp (hdL.mono le_rfl (hL2.trans hsubR)),
            Set.disjoint_iff_inter_eq_empty.mp (hdL.mono le_rfl (hR2.trans hsubR)),
            Set.inter_eq_self_of_subset_right (hL2.trans hsubR),
            Set.inter_eq_self_of_subset_right (hR2.trans hsubR),
            unitIntervalMeasure_real_subinterval hb₂.2.1 hb₂.1 (le_trans hb₂.2.2.1 hb₂.2.2.2),
            unitIntervalMeasure_real_subinterval hb₂.2.2.1 (le_trans hb₂.1 hb₂.2.1) hb₂.2.2.2,
            (hhalf_len a₂ b₂).1, (hhalf_len a₂ b₂).2]; simp [Measure.real]

private lemma coeFn_unitIndLp (s : Set ℝ) (hs : MeasurableSet s) (c : ℂ) :
    (⇑(unitIndLp s hs c) : ℝ → ℂ) =ᵐ[unitIntervalMeasure] s.indicator fun _ ↦ c :=
  indicatorConstLp_coeFn

private lemma unitIndLp_eq_of_eq {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s = t) (c : ℂ) : unitIndLp s hs c = unitIndLp t ht c := by subst h; rfl

private lemma dyadicCell_mem_span_haar :
    ∀ (m : ℕ) (k : ℕ) (_ : k < 2 ^ m),
      unitIndLp (Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m))
        measurableSet_Ico 1 ∈
      Submodule.span ℂ (Set.range haarOrthonormalLp) := by
  intro m; induction m with
  | zero =>
    intro k hk; obtain rfl : k = 0 := by omega
    rw [unitIndLp_eq_of_eq measurableSet_Ico measurableSet_Ico
      (show Set.Ico (((0 : ℕ) : ℝ) / (2 : ℝ) ^ 0) (((0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 0) =
        Set.Ico (0 : ℝ) 1 by norm_num) 1]
    exact Submodule.subset_span ⟨none, rfl⟩
  | succ j ih =>
    intro k hk
    let q := k / 2
    have hq_lt : q < 2 ^ j := by rw [Nat.pow_succ] at hk; omega
    have hparent := ih q hq_lt
    let w := haarOrthonormalLp (some ⟨j, ⟨q, hq_lt⟩⟩)
    have hw_mem : w ∈ Submodule.span ℂ (Set.range haarOrthonormalLp) :=
      Submodule.subset_span ⟨some ⟨j, ⟨q, hq_lt⟩⟩, rfl⟩
    let c : ℂ := (((2 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := by dsimp [c]; exact_mod_cast (Real.rpow_pos_of_pos two_pos _).ne'
    let I_P := unitIndLp (Set.Ico (lepikBeta1 j q) (lepikBeta3 j q)) measurableSet_Ico 1
    let I_L := unitIndLp (Set.Ico (lepikBeta1 j q) (lepikBeta2 j q)) measurableSet_Ico 1
    let I_R := unitIndLp (Set.Ico (lepikBeta2 j q) (lepikBeta3 j q)) measurableSet_Ico 1
    have hsum_LR : I_P = I_L + I_R := by
      apply Lp.ext_iff.mpr
      filter_upwards [coeFn_unitIndLp _ measurableSet_Ico 1, Lp.coeFn_add I_L I_R,
        coeFn_unitIndLp _ measurableSet_Ico 1,
        coeFn_unitIndLp _ measurableSet_Ico 1] with x hP hadd hL hR
      rw [hP, hadd, Pi.add_apply, hL, hR]
      have hb := lepikBeta_strict_mono j q
      by_cases hx1 : x ∈ Set.Ico (lepikBeta1 j q) (lepikBeta2 j q)
      · have hxP : x ∈ Set.Ico (lepikBeta1 j q) (lepikBeta3 j q) := ⟨hx1.1, lt_trans hx1.2 hb.2⟩
        have hxR : x ∉ Set.Ico (lepikBeta2 j q) (lepikBeta3 j q) :=
          fun hc ↦ by linarith [hc.1, hx1.2]
        rw [Set.indicator_of_mem hxP, Set.indicator_of_mem hx1, Set.indicator_of_notMem hxR,
          add_zero]
      · by_cases hx2 : x ∈ Set.Ico (lepikBeta2 j q) (lepikBeta3 j q)
        · have hxP : x ∈ Set.Ico (lepikBeta1 j q) (lepikBeta3 j q) :=
            ⟨le_trans hb.1.le hx2.1, hx2.2⟩
          rw [Set.indicator_of_mem hxP, Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2,
            zero_add]
        · have hxP : x ∉ Set.Ico (lepikBeta1 j q) (lepikBeta3 j q) := fun ⟨h1, h2⟩ ↦
            if hm : x < lepikBeta2 j q then hx1 ⟨h1, hm⟩ else hx2 ⟨le_of_not_gt hm, h2⟩
          rw [Set.indicator_of_notMem hxP, Set.indicator_of_notMem hx1,
            Set.indicator_of_notMem hx2, add_zero]
    have hsmul_ind : ∀ (s : Set ℝ) (hs : MeasurableSet s),
        c • unitIndLp s hs 1 = unitIndLp s hs c := fun s hs ↦ by
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_smul c (unitIndLp s hs 1), coeFn_unitIndLp s hs 1,
        coeFn_unitIndLp s hs c] with x h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul]
      by_cases hx : x ∈ s <;> simp [hx]
    have hdiff_LR : c⁻¹ • w = I_L - I_R := by
      have hw : w = c • I_L - c • I_R := by
        dsimp [w, haarOrthonormalLp, I_L, I_R]; rw [hsmul_ind, hsmul_ind]
      rw [hw, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, one_smul]
    have hIL_mem : I_L ∈ Submodule.span ℂ (Set.range haarOrthonormalLp) := by
      rw [show I_L = (1 / 2 : ℂ) • (I_P + c⁻¹ • w) by rw [hsum_LR, hdiff_LR]; module]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hparent (Submodule.smul_mem _ _ hw_mem))
    have hIR_mem : I_R ∈ Submodule.span ℂ (Set.range haarOrthonormalLp) := by
      rw [show I_R = (1 / 2 : ℂ) • (I_P - c⁻¹ • w) by rw [hsum_LR, hdiff_LR]; module]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hparent (Submodule.smul_mem _ _ hw_mem))
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    rcases Nat.mod_two_eq_zero_or_one k with hmod0 | hmod1
    · have hk_eq : k = 2 * q := by omega
      rw [unitIndLp_eq_of_eq measurableSet_Ico measurableSet_Ico
        (show Set.Ico ((k : ℝ) / (2 : ℝ) ^ (j + 1)) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) =
          Set.Ico (lepikBeta1 j q) (lepikBeta2 j q) by
          rw [hk_eq, lepikBeta1_def, lepikBeta2_def, pow_succ]
          congr 1 <;> · push_cast; field_simp [h2j]) 1]
      exact hIL_mem
    · have hk_eq : k = 2 * q + 1 := by omega
      rw [unitIndLp_eq_of_eq measurableSet_Ico measurableSet_Ico
        (show Set.Ico ((k : ℝ) / (2 : ℝ) ^ (j + 1)) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) =
          Set.Ico (lepikBeta2 j q) (lepikBeta3 j q) by
          rw [hk_eq, lepikBeta2_def, lepikBeta3_def, pow_succ]
          congr 1
          · push_cast; field_simp [h2j]
          · push_cast; field_simp [h2j]; ring) 1]
      exact hIR_mem

private lemma dense_span_haarOrthonormalLp :
    ⊤ ≤ (Submodule.span ℂ (Set.range haarOrthonormalLp)).topologicalClosure := by
  intro f _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hdense := BoundedContinuousFunction.toLp_denseRange (α := ℝ) ℂ unitIntervalMeasure ℂ
    (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨_, ⟨g, rfl⟩, hg_dist⟩ := Metric.mem_closure_iff.mp (hdense f) (ε / 2) (half_pos hε)
  have huc : UniformContinuousOn (g : ℝ → ℂ) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / (2 : ℝ) ^ m < δ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, by simpa [_root_.one_div_pow] using hm⟩
  let term : Fin (2 ^ m) → Lp ℂ 2 unitIntervalMeasure := fun k ↦
    g ((k.val : ℝ) / (2 : ℝ) ^ m) •
      unitIndLp (Set.Ico ((k.val : ℝ) / (2 : ℝ) ^ m) (((k.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m))
        measurableSet_Ico 1
  let S_step : Lp ℂ 2 unitIntervalMeasure := ∑ k : Fin (2 ^ m), term k
  have hS_mem : S_step ∈ Submodule.span ℂ (Set.range haarOrthonormalLp) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (dyadicCell_mem_span_haar m k.val k.isLt)
  refine ⟨S_step, hS_mem, ?_⟩
  have hdist_gS :
      dist (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ g) S_step ≤ ε / 2 := by
    rw [dist_eq_norm, Lp.norm_def]
    have hae_step : (⇑S_step : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun x ↦
        ∑ k : Fin (2 ^ m), g ((k.val : ℝ) / (2 : ℝ) ^ m) *
          (Set.Ico ((k.val : ℝ) / (2 : ℝ) ^ m)
            (((k.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)).indicator (fun _ ↦ (1 : ℂ)) x := by
      have h1 : ∀ k ∈ (Finset.univ : Finset (Fin (2 ^ m))),
          (⇑(term k) : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun x ↦
            g ((k.val : ℝ) / (2 : ℝ) ^ m) *
              (Set.Ico ((k.val : ℝ) / (2 : ℝ) ^ m)
                (((k.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)).indicator (fun _ ↦ (1 : ℂ)) x := by
        intro k _
        filter_upwards [Lp.coeFn_smul (g ((k.val : ℝ) / (2 : ℝ) ^ m))
            (unitIndLp (Set.Ico ((k.val : ℝ) / (2 : ℝ) ^ m) (((k.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m))
              measurableSet_Ico 1),
          coeFn_unitIndLp _ measurableSet_Ico 1] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term,
        eventually_all.mpr fun k ↦ h1 k (Finset.mem_univ k)] with x hsum hk
      rw [hsum]
      exact Finset.sum_congr rfl fun k _ ↦ hk k
    have hae_bound : ∀ᵐ x ∂unitIntervalMeasure,
        ‖(BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ g - S_step) x‖ ≤ ε / 2 := by
      filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ g)
          S_step,
        BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := unitIntervalMeasure) (𝕜 := ℂ) g,
        hae_step, ae_restrict_mem measurableSet_Ico] with x hsub hg hS hx_Ico
      rw [hsub, Pi.sub_apply, hg, hS]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      let k₀ := Nat.floor (x * (2 : ℝ) ^ m)
      have hk₀_lt : k₀ < 2 ^ m := by
        refine (Nat.floor_lt (mul_nonneg hx_Ico.1 h2m_pos.le)).mpr ?_
        calc x * (2 : ℝ) ^ m < 1 * (2 : ℝ) ^ m := mul_lt_mul_of_pos_right hx_Ico.2 h2m_pos
          _ = ((2 ^ m : ℕ) : ℝ) := by simp
      let kf : Fin (2 ^ m) := ⟨k₀, hk₀_lt⟩
      have hxk : x ∈ Set.Ico ((kf.val : ℝ) / (2 : ℝ) ^ m)
          (((kf.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
        dsimp [kf]; rw [Set.mem_Ico, div_le_iff₀ h2m_pos, lt_div_iff₀ h2m_pos]
        exact ⟨Nat.floor_le (mul_nonneg hx_Ico.1 h2m_pos.le),
          by simpa using Nat.lt_floor_add_one (x * (2 : ℝ) ^ m)⟩
      have hsum_eq : (∑ k : Fin (2 ^ m), g ((k.val : ℝ) / (2 : ℝ) ^ m) *
          (Set.Ico ((k.val : ℝ) / (2 : ℝ) ^ m)
            (((k.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)).indicator (fun _ ↦ (1 : ℂ)) x) =
          g ((kf.val : ℝ) / (2 : ℝ) ^ m) := by
        rw [Finset.sum_eq_single kf (fun k _ hk ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        · rw [Set.indicator_of_mem hxk, mul_one]
        · have hnot : x ∉ Set.Ico ((k.val : ℝ) / (2 : ℝ) ^ m)
              (((k.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
            rintro ⟨h1, h2⟩; apply hk; ext
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt_k | hgt_k
            · linarith [hxk.1, (div_le_div_iff_of_pos_right h2m_pos).mpr
                (by exact_mod_cast hlt_k : ((k.val + 1 : ℕ) : ℝ) ≤ kf.val)]
            · linarith [hxk.2, (div_le_div_iff_of_pos_right h2m_pos).mpr
                (by exact_mod_cast hgt_k : ((kf.val + 1 : ℕ) : ℝ) ≤ k.val)]
          rw [Set.indicator_of_notMem hnot, mul_zero]
      rw [hsum_eq, ← dist_eq_norm]
      refine le_of_lt (hδ x ⟨hx_Ico.1, hx_Ico.2.le⟩ ((kf.val : ℝ) / (2 : ℝ) ^ m)
        ⟨by positivity, (div_le_one h2m_pos).mpr (by exact_mod_cast kf.isLt.le)⟩ ?_)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxk.1)]
      have hlen : ((kf.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - (kf.val : ℝ) / (2 : ℝ) ^ m =
          1 / (2 : ℝ) ^ m := by push_cast; ring
      linarith [hxk.2]
    have heLp := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable _) hae_bound
    have hmeas1 : unitIntervalMeasure Set.univ = 1 := by
      rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Ico]; simp
    rw [hmeas1, ENNReal.one_rpow, one_mul] at heLp
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le heLp
  linarith [dist_triangle f (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ g) S_step,
    dist_comm f (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ g)]

/-- Complete orthonormal classical Haar `HilbertBasis` on `Lp ℂ 2 unitIntervalMeasure`. -/
def haarIntervalHilbertBasis : HilbertBasis HaarDyadicIndex ℂ (Lp ℂ 2 unitIntervalMeasure) :=
  HilbertBasis.mk orthonormal_haarOrthonormalLp dense_span_haarOrthonormalLp

/-- Coercion of `haarIntervalHilbertBasis` to its underlying family `haarOrthonormalLp`. -/
@[simp]
theorem coe_haarIntervalHilbertBasis : ⇑haarIntervalHilbertBasis = haarOrthonormalLp :=
  HilbertBasis.coe_mk orthonormal_haarOrthonormalLp dense_span_haarOrthonormalLp

private lemma memLp_unitChirpMul {w : ℝ → ℂ} (hw_cont : Continuous w) (hw_norm : ∀ x, ‖w x‖ = 1)
    (f : Lp ℂ 2 unitIntervalMeasure) : MemLp (fun x ↦ w x * f x) 2 unitIntervalMeasure :=
  (Lp.memLp f).mono (hw_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun x ↦ by rw [norm_mul, hw_norm, one_mul])

private def unitChirpMulLI (w : ℝ → ℂ) (hw_cont : Continuous w) (hw_norm : ∀ x, ‖w x‖ = 1) :
    Lp ℂ 2 unitIntervalMeasure →ₗᵢ[ℂ] Lp ℂ 2 unitIntervalMeasure where
  toFun f := (memLp_unitChirpMul hw_cont hw_norm f).toLp (fun x ↦ w x * f x)
  map_add' f g := by
    let m := memLp_unitChirpMul hw_cont hw_norm
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(m (f + g)).coeFn_toLp, Lp.coeFn_add ((m f).toLp _) ((m g).toLp _),
      (m f).coeFn_toLp, (m g).coeFn_toLp, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c f := by
    let m := memLp_unitChirpMul hw_cont hw_norm
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(m (c • f)).coeFn_toLp, Lp.coeFn_smul c ((m f).toLp _),
      (m f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  norm_map' f := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    let hm := memLp_unitChirpMul hw_cont hw_norm f
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (hm.toLp _))
      (Lp.aestronglyMeasurable f) ?_
    filter_upwards [hm.coeFn_toLp] with x hx; rw [hx, norm_mul, hw_norm, one_mul]

/-- Unitary chirp multiplication `f(x) ↦ saftChirpEnvelope S x * f(x)` on
`Lp ℂ 2 unitIntervalMeasure`. -/
def unitIntervalChirpLIE (S : SAFTParam) :
    Lp ℂ 2 unitIntervalMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 unitIntervalMeasure := by
  have hcont : Continuous (saftChirpEnvelope S) := by unfold saftChirpEnvelope; fun_prop
  have hcont_c : Continuous (fun x ↦ star (saftChirpEnvelope S x)) := continuous_star.comp hcont
  have hnorm_c : ∀ x, ‖star (saftChirpEnvelope S x)‖ = 1 :=
    fun x ↦ by rw [norm_star, norm_saftChirpEnvelope]
  have hmul_L : ∀ x, star (saftChirpEnvelope S x) * saftChirpEnvelope S x = 1 := fun x ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_saftChirpEnvelope,
      Complex.ofReal_one, one_pow]
  have hmul_R : ∀ x, saftChirpEnvelope S x * star (saftChirpEnvelope S x) = 1 :=
    fun x ↦ by rw [mul_comm, hmul_L]
  have hinv : ∀ (w₁ w₂ : ℝ → ℂ) (hc₁ : Continuous w₁) (hn₁ : ∀ x, ‖w₁ x‖ = 1)
      (hc₂ : Continuous w₂) (hn₂ : ∀ x, ‖w₂ x‖ = 1) (_ : ∀ x, w₁ x * w₂ x = 1)
      (f : Lp ℂ 2 unitIntervalMeasure),
      unitChirpMulLI w₁ hc₁ hn₁ (unitChirpMulLI w₂ hc₂ hn₂ f) = f :=
    fun w₁ w₂ hc₁ hn₁ hc₂ hn₂ hm f ↦ Lp.ext_iff.mpr <| by
      dsimp only [unitChirpMulLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      filter_upwards [(memLp_unitChirpMul hc₁ hn₁ _).coeFn_toLp,
        (memLp_unitChirpMul hc₂ hn₂ f).coeFn_toLp] with x h1 h2
      rw [h1, h2, ← mul_assoc, hm x, one_mul]
  let fwd := unitChirpMulLI (saftChirpEnvelope S) hcont (norm_saftChirpEnvelope S)
  exact
    { toFun := fwd
      invFun := unitChirpMulLI (fun x ↦ star (saftChirpEnvelope S x)) hcont_c hnorm_c
      left_inv := hinv _ _ hcont_c hnorm_c hcont (norm_saftChirpEnvelope S) hmul_L
      right_inv := hinv _ _ hcont (norm_saftChirpEnvelope S) hcont_c hnorm_c hmul_R
      map_add' := fwd.map_add, map_smul' := fwd.map_smul, norm_map' := fwd.norm_map }

/-- Almost-everywhere evaluation formula for `unitIntervalChirpLIE`. -/
theorem coeFn_unitIntervalChirpLIE (S : SAFTParam) (f : Lp ℂ 2 unitIntervalMeasure) :
    (⇑(unitIntervalChirpLIE S f) : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun x ↦ saftChirpEnvelope S x * f x :=
  (memLp_unitChirpMul (by unfold saftChirpEnvelope; fun_prop)
    (norm_saftChirpEnvelope S) f).coeFn_toLp

/-- Complete orthonormal SAFT–Haar `HilbertBasis` of `Lp ℂ 2 unitIntervalMeasure` for every
`S : SAFTParam`, repairing the infinite series expansion `\eqref{P1_eq6}` on `[0, 1)`. -/
def saftHaarHilbertBasis (S : SAFTParam) :
    HilbertBasis HaarDyadicIndex ℂ (Lp ℂ 2 unitIntervalMeasure) :=
  HilbertBasis.ofRepr ((unitIntervalChirpLIE S).symm.trans haarIntervalHilbertBasis.repr)

/-- Evaluation of `saftHaarHilbertBasis S` as `unitIntervalChirpLIE S (haarOrthonormalLp idx)`. -/
@[simp]
theorem saftHaarHilbertBasis_apply (S : SAFTParam) (idx : HaarDyadicIndex) :
    saftHaarHilbertBasis S idx = unitIntervalChirpLIE S (haarOrthonormalLp idx) := by
  classical
  rw [← (saftHaarHilbertBasis S).repr_symm_single idx,
    show (saftHaarHilbertBasis S).repr =
      (unitIntervalChirpLIE S).symm.trans haarIntervalHilbertBasis.repr from rfl,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, haarIntervalHilbertBasis.repr_symm_single,
    coe_haarIntervalHilbertBasis]

/-- Unconditional `L²([0, 1), ℂ)` series expansion (`\eqref{P1_eq6}`) in `saftHaarHilbertBasis S`.
-/
theorem hasSum_saftHaarHilbertBasis (S : SAFTParam) (f : Lp ℂ 2 unitIntervalMeasure) :
    HasSum (fun idx : HaarDyadicIndex ↦
      ⟪saftHaarHilbertBasis S idx, f⟫_ℂ • saftHaarHilbertBasis S idx) f := by
  simpa only [← (saftHaarHilbertBasis S).repr_apply_apply] using
    (saftHaarHilbertBasis S).hasSum_repr f

end Papers.arxiv_2510_09612
