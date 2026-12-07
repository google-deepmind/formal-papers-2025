module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Papers.arxiv_2504_12650.Correction
public import Papers.arxiv_2504_12650.Geometry

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-!
# S-TaSP Discrete Scheme, Five-Term Error Decomposition, and Brownian Maximal Increment Bound

This module formalizes Section III (`Algorithm 1`, `alg:TasP`), Section IV (`Assumptions 1–2`
and the intermediate Euler–Itô process $R_\delta(t)$), and Appendix B (`Lemma 1` and the
five-term decomposition of $\hat{R}(t) - R_\delta(t)$) of Xi Wang and Victor Solo,
*Tangent Space Parametrization for Stochastic Differential Equations on SO(n)*
(`arXiv:2504.12650v1`):

 * **S-TaSP numerical scheme (`Algorithm 1`, lines 202–222)**:
   Given step size $\delta = T / M$, initial state $R_0 \in \mathrm{SO}(n)$, and $d$ independent
   Brownian motions $W_1, \dots, W_d$, the S-TaSP scheme updates
   $\hat{R}_{m+1} = \mathrm{taspStep}(\hat{R}_m, Z_m) \in \mathrm{SO}(n)$ along the tangent
   increment $Z_m = B_e(\hat{R}_m)\delta + \sum_{j=1}^d B_j(\hat{R}_m)
   (W_j((m+1)\delta) - W_j(m\delta))$, yielding a trajectory $\hat{R}(t) \in \mathrm{SO}(n)$
   for all $t \in [0, T]$.
2. **Assumptions 1 & 2 (`lines 226–237`)**:
   Frobenius $L$-Lipschitz continuity (`IsFrobeniusLipschitzCoeff`) and uniform Frobenius
   boundedness (`IsFrobeniusBoundedCoeff`) of $B_{o,I}$ and $B_j$ on $\mathrm{SO}(n)$.
3. **Intermediate process $R_\delta(t)$ and exact five-term decomposition (`lines 239–243`,
   `467–508`)**:
   Exact algebraic decomposition of $\hat{R}_m - R_\delta^{\mathrm{grid}}(m\delta)$ into the
   quadratic-variation martingale error $E^b_k$, cross/higher-order error $E^\delta_k$, and
   fourth-order correction remainder $\hat{R}_k E_k$, plus the local interval drift and diffusion
   errors $D_{m,t}$ and $E_{m,t}$ on $[m\delta, (m+1)\delta]$.
4. **Appendix B Lemma 1 (`lines 421–431`)**:
   Unconditional expectation bound
   $\mathbb{E}[\max_{m < M} \sup_{t \in [m\delta, (m+1)\delta]}
   \sum_{j=1}^d (W_j(t) - W_j(m\delta))^2] \le C_1(\epsilon, T, d) \delta^{1 - \epsilon}$ for every
   $\epsilon \in (0, 1)$, proved from all-order polynomial moments of Brownian running maxima
   (`IncrementTail`).

## Main declarations

- `Papers.arxiv_2504_12650.taspStepSize`, `Papers.arxiv_2504_12650.taspGridTime`,
  `Papers.arxiv_2504_12650.taspGridIndex`,
  `Papers.arxiv_2504_12650.taspGridIndexAlg1`: uniform grid discretization on $[0, T]$.
- `Papers.arxiv_2504_12650.taspTangentIncrement`,
  `Papers.arxiv_2504_12650.taspIterate`,
  `Papers.arxiv_2504_12650.taspTraj`,
  `Papers.arxiv_2504_12650.taspTrajAlg1`,
  `Papers.arxiv_2504_12650.frobenius_norm_specialOrthogonalGroup`:
  S-TaSP algorithm and unconditional $\mathrm{SO}(n)$ geometry preservation.
- `Papers.arxiv_2504_12650.IsFrobeniusLipschitzCoeff`,
  `Papers.arxiv_2504_12650.IsFrobeniusBoundedCoeff`,
  `Papers.arxiv_2504_12650.IsSkewTangentCoeff`:
  Assumptions 1 & 2 and skew-symmetry conditions.
- `Papers.arxiv_2504_12650.eulerItoGridProcess`,
  `Papers.arxiv_2504_12650.errorQuadDiag`,
  `Papers.arxiv_2504_12650.errorCrossAndHigher`,
  `Papers.arxiv_2504_12650.errorCorrectionRem`,
  `Papers.arxiv_2504_12650.taspIterate_sub_eulerItoGrid_grid`,
  `Papers.arxiv_2504_12650.frobenius_norm_sq_taspTraj_sub_eulerItoGrid_le`:
  exact five-term error decomposition (`lines 467–508`).
- `Papers.arxiv_2504_12650.brownianMaxGridIncSq`,
  `Papers.arxiv_2504_12650.integral_brownianMaxGridIncSq_le`:
  Appendix B Lemma 1.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section GridAndAlgorithm

/-- Time step $\delta = T / M$ for an $M$-step discretization of $[0, T]$. -/
def taspStepSize (T : ℝ) (M : ℕ) : ℝ := T / (M : ℝ)

/-- Definitional expansion of `taspStepSize`. -/
theorem taspStepSize_def (T : ℝ) (M : ℕ) : taspStepSize T M = T / (M : ℝ) := by
  unfold taspStepSize; rfl

/-- Positivity of `taspStepSize T M` when `0 < T` and `1 ≤ M`. -/
theorem taspStepSize_pos {T : ℝ} {M : ℕ} (hT : 0 < T) (hM : 1 ≤ M) :
    0 < taspStepSize T M := by
  rw [taspStepSize_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos hT hM_pos

/-- Grid timestamp $t_m = m \delta \in \mathbb{R}_{\ge 0}$. -/
@[expose] def taspGridTime (T : ℝ) (M m : ℕ) : ℝ≥0 :=
  Real.toNNReal ((m : ℝ) * taspStepSize T M)

/-- Real coercion of `taspGridTime T M m` for `0 ≤ T`. -/
theorem coe_taspGridTime {T : ℝ} (hT : 0 ≤ T) (M m : ℕ) :
    (taspGridTime T M m : ℝ) = (m : ℝ) * taspStepSize T M := by
  rw [taspGridTime, Real.coe_toNNReal]
  have hδ : 0 ≤ taspStepSize T M := div_nonneg hT (Nat.cast_nonneg M)
  exact mul_nonneg (Nat.cast_nonneg m) hδ

/-- `taspGridTime T M 0 = 0`. -/
@[simp, grind =]
theorem taspGridTime_zero (T : ℝ) (M : ℕ) : taspGridTime T M 0 = 0 := by
  simp [taspGridTime]

/-- Monotonicity of `taspGridTime T M m` in `m` when `0 ≤ T`. -/
theorem taspGridTime_mono {T : ℝ} (hT : 0 ≤ T) (M : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    taspGridTime T M m₁ ≤ taspGridTime T M m₂ := by
  rw [← NNReal.coe_le_coe, coe_taspGridTime hT, coe_taspGridTime hT]
  have hδ : 0 ≤ taspStepSize T M := div_nonneg hT (Nat.cast_nonneg M)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hδ

/-- Step increment `(taspGridTime T M (m + 1) : ℝ) - taspGridTime T M m = taspStepSize T M`. -/
theorem coe_taspGridTime_succ_sub {T : ℝ} (hT : 0 ≤ T) (M m : ℕ) :
    (taspGridTime T M (m + 1) : ℝ) - (taspGridTime T M m : ℝ) = taspStepSize T M := by
  rw [coe_taspGridTime hT, coe_taspGridTime hT, Nat.cast_add, Nat.cast_one]
  ring

/-- `taspGridTime T M M = Real.toNNReal T` for `1 ≤ M`. -/
theorem taspGridTime_self {T : ℝ} (hT : 0 ≤ T) {M : ℕ} (hM : 1 ≤ M) :
    taspGridTime T M M = Real.toNNReal T := by
  ext
  rw [coe_taspGridTime hT, taspStepSize_def, Real.coe_toNNReal T hT]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_cancel₀ T hM0

/-- Active grid index `min ⌊t / δ⌋₊ M` for piecewise-constant interpolation on `[0, T]`. -/
def taspGridIndex (T : ℝ) (M : ℕ) (t : ℝ) : ℕ :=
  min ⌊t / taspStepSize T M⌋₊ M

/-- For `m < M` and `t ∈ [mδ, (m+1)δ)`, `taspGridIndex T M t = m`. -/
theorem taspGridIndex_eq_of_mem_Ico {T : ℝ} (hT : 0 < T) {M m : ℕ} (hm : m < M)
    {t : ℝ} (ht_lo : (m : ℝ) * taspStepSize T M ≤ t)
    (ht_hi : t < ((m + 1 : ℕ) : ℝ) * taspStepSize T M) :
    taspGridIndex T M t = m := by
  have hδ : 0 < taspStepSize T M := taspStepSize_pos hT (by omega)
  have hdiv_lo : (m : ℝ) ≤ t / taspStepSize T M := (le_div_iff₀ hδ).mpr ht_lo
  have hdiv_hi : t / taspStepSize T M < (m : ℝ) + 1 := by
    have h1 := (div_lt_iff₀ hδ).mpr ht_hi
    rwa [Nat.cast_add, Nat.cast_one] at h1
  have hfloor : ⌊t / taspStepSize T M⌋₊ = m :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hdiv_lo)).mpr ⟨hdiv_lo, hdiv_hi⟩
  rw [taspGridIndex, hfloor, min_eq_left hm.le]

/-- At `t = T` (with `0 < T`), `taspGridIndex T M T = M`. -/
theorem taspGridIndex_self {T : ℝ} (hT : 0 < T) (M : ℕ) :
    taspGridIndex T M T = M := by
  have hdiv : T / taspStepSize T M = (M : ℝ) := by
    rw [taspStepSize_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hT.ne']
  rw [taspGridIndex, hdiv, Nat.floor_natCast, min_self]

/-- For every `t ∈ [0, T]` with `0 < T` and `1 ≤ M`, `taspGridIndex T M t ≤ M` and
`t ∈ [mδ, (m+1)δ]` for `m = taspGridIndex T M t`. -/
theorem taspGridIndex_mem_Icc {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    taspGridIndex T M t ≤ M ∧
      ((taspGridIndex T M t : ℝ) * taspStepSize T M ≤ t ∧
        t ≤ ((taspGridIndex T M t + 1 : ℕ) : ℝ) * taspStepSize T M) := by
  have hδ : 0 < taspStepSize T M := taspStepSize_pos hT (by omega)
  refine ⟨min_le_right _ _, ?_⟩
  rcases eq_or_lt_of_le htT with ht_eq | ht_lt
  · rw [ht_eq, taspGridIndex_self hT M]
    have hMT : (M : ℝ) * taspStepSize T M = T := by
      rw [taspStepSize_def]
      exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (by omega))
    refine ⟨hMT.le, ?_⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hMT]
    linarith
  · have hdiv_nonneg : 0 ≤ t / taspStepSize T M := div_nonneg ht0 hδ.le
    have hdiv_lt : t / taspStepSize T M < (M : ℝ) := by
      rw [div_lt_iff₀ hδ, taspStepSize_def, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (by omega))]
      exact ht_lt
    have hfloor_lt : ⌊t / taspStepSize T M⌋₊ < M :=
      (Nat.floor_lt hdiv_nonneg).mpr hdiv_lt
    have hidx : taspGridIndex T M t = ⌊t / taspStepSize T M⌋₊ :=
      min_eq_left hfloor_lt.le
    rw [hidx]
    refine ⟨?_, ?_⟩
    · exact (le_div_iff₀ hδ).mp (Nat.floor_le hdiv_nonneg)
    · rw [Nat.cast_add, Nat.cast_one]
      exact ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / taspStepSize T M))).le

/-- Left-continuous (`Algorithm 1`, line 219) grid index `min ⌈t / δ⌉₊ M` assigning index `0` at
`t ≤ 0` and index `m` on `((m - 1)δ, mδ]` for `1 ≤ m ≤ M`. -/
def taspGridIndexAlg1 (T : ℝ) (M : ℕ) (t : ℝ) : ℕ :=
  min ⌈t / taspStepSize T M⌉₊ M

/-- At `t = 0`, `taspGridIndexAlg1 T M 0 = 0`. -/
@[simp, grind =]
theorem taspGridIndexAlg1_zero (T : ℝ) (M : ℕ) : taspGridIndexAlg1 T M 0 = 0 := by
  simp [taspGridIndexAlg1]

/-- For `m < M` and `t ∈ (mδ, (m+1)δ]`, `taspGridIndexAlg1 T M t = m + 1`. -/
theorem taspGridIndexAlg1_eq_of_mem_Ioc {T : ℝ} (hT : 0 < T) {M m : ℕ} (hm : m < M)
    {t : ℝ} (ht_lo : (m : ℝ) * taspStepSize T M < t)
    (ht_hi : t ≤ ((m + 1 : ℕ) : ℝ) * taspStepSize T M) :
    taspGridIndexAlg1 T M t = m + 1 := by
  have hδ : 0 < taspStepSize T M := taspStepSize_pos hT (by omega)
  have hdiv_lo : (m : ℝ) < t / taspStepSize T M := (lt_div_iff₀ hδ).mpr ht_lo
  have hdiv_hi : t / taspStepSize T M ≤ (m : ℝ) + 1 := by
    have h1 := (div_le_iff₀ hδ).mpr ht_hi
    rwa [Nat.cast_add, Nat.cast_one] at h1
  have hceil : ⌈t / taspStepSize T M⌉₊ = m + 1 :=
    le_antisymm
      (Nat.ceil_le.mpr (by simpa [Nat.cast_add, Nat.cast_one] using hdiv_hi))
      (Nat.lt_ceil.mpr (by simpa using hdiv_lo))
  rw [taspGridIndexAlg1, hceil, min_eq_left hm]

/-- On `[0, T]`, `taspGridIndexAlg1` either equals `taspGridIndex` or `taspGridIndex + 1` (with
`taspGridIndex < M`). -/
theorem taspGridIndexAlg1_eq_taspGridIndex_or_succ {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    taspGridIndexAlg1 T M t = taspGridIndex T M t ∨
      (taspGridIndex T M t < M ∧ taspGridIndexAlg1 T M t = taspGridIndex T M t + 1) := by
  have hδ : 0 < taspStepSize T M := taspStepSize_pos hT (by omega)
  rcases eq_or_lt_of_le htT with ht_eq | ht_lt
  · left
    have hdiv : T / taspStepSize T M = (M : ℝ) := by
      rw [taspStepSize_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hT.ne']
    rw [ht_eq, taspGridIndexAlg1, taspGridIndex_self hT M, hdiv, Nat.ceil_natCast, min_self]
  · have hdiv_nn : 0 ≤ t / taspStepSize T M := div_nonneg ht0 hδ.le
    have hdiv_lt : t / taspStepSize T M < (M : ℝ) := by
      rw [div_lt_iff₀ hδ, taspStepSize_def, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (by omega))]
      exact ht_lt
    have hfloor_lt : ⌊t / taspStepSize T M⌋₊ < M := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
    have hidx : taspGridIndex T M t = ⌊t / taspStepSize T M⌋₊ := by
      rw [taspGridIndex, min_eq_left hfloor_lt.le]
    have hfl_le : (⌊t / taspStepSize T M⌋₊ : ℝ) ≤ t / taspStepSize T M := Nat.floor_le hdiv_nn
    have hfl_lt : t / taspStepSize T M < (⌊t / taspStepSize T M⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rcases eq_or_lt_of_le hfl_le with hfl_eq | hfl_gt
    · left
      rw [taspGridIndexAlg1, ← hfl_eq, Nat.ceil_natCast, hidx, min_eq_left hfloor_lt.le]
    · right
      refine ⟨hidx ▸ hfloor_lt, ?_⟩
      have hceil : ⌈t / taspStepSize T M⌉₊ = ⌊t / taspStepSize T M⌋₊ + 1 :=
        le_antisymm
          (Nat.ceil_le.mpr (by simpa [Nat.cast_add, Nat.cast_one] using hfl_lt.le))
          (Nat.lt_ceil.mpr (by simpa using hfl_gt))
      rw [taspGridIndexAlg1, hceil, hidx, min_eq_left hfloor_lt]

/-- Tangent increment $Z_m = B_e(R) \delta + \sum_{j=1}^d B_j(R) \Delta W_j$ in Step 4 of
`Algorithm 1` (`line 210`). -/
def taspTangentIncrement {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (dW : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  δ • effectiveTangentDrift BoI B R + ∑ j : Fin d, dW j • B j R

/-- Definitional expansion of `taspTangentIncrement`. -/
theorem taspTangentIncrement_def {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (dW : Fin d → ℝ) :
    taspTangentIncrement BoI B R δ dW =
      δ • effectiveTangentDrift BoI B R + ∑ j : Fin d, dW j • B j R := by
  unfold taspTangentIncrement; rfl

/-- When $B_e(R)$ and each $B_j(R)$ lie in $\mathfrak{so}(n)$, `taspTangentIncrement` lies in
$\mathfrak{so}(n)$. -/
theorem taspTangentIncrement_mem_skewSymmSubmodule {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ}
    (hBe : effectiveTangentDrift BoI B R ∈ skewSymmSubmodule (Fin n))
    (hB : ∀ j : Fin d, B j R ∈ skewSymmSubmodule (Fin n)) (δ : ℝ) (dW : Fin d → ℝ) :
    taspTangentIncrement BoI B R δ dW ∈ skewSymmSubmodule (Fin n) := by
  rw [taspTangentIncrement_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ δ hBe)
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (dW j) (hB j))

/-- Discrete S-TaSP iterates $\hat{R}_m \in \mathrm{SO}(n)$ (`Algorithm 1`, lines 207–218). -/
def taspIterate {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) : ℕ → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  Nat.rec (fun _ ↦ R₀) fun m prev ω ↦
    taspStep (prev ω) (taspTangentIncrement BoI B (prev ω : Matrix (Fin n) (Fin n) ℝ)
      (taspStepSize T M) fun j ↦
        W j (taspGridTime T M (m + 1)) ω - W j (taspGridTime T M m) ω)

/-- Initial S-TaSP state $\hat{R}_0 = R_0$. -/
@[simp, grind =]
theorem taspIterate_zero {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    taspIterate BoI B R₀ T M W 0 ω = R₀ := by unfold taspIterate; rfl

/-- One-step recurrence for `taspIterate`. -/
@[simp, grind =]
theorem taspIterate_succ {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    taspIterate BoI B R₀ T M W (m + 1) ω =
      taspStep (taspIterate BoI B R₀ T M W m ω)
        (taspTangentIncrement BoI B (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)
          (taspStepSize T M) fun j ↦
            W j (taspGridTime T M (m + 1)) ω - W j (taspGridTime T M m) ω) := by
  unfold taspIterate; rfl

/-- Adapted càdlàg piecewise-constant continuous-time S-TaSP trajectory
$\hat{R}(t) \in \mathrm{SO}(n)$ on `[mδ, (m+1)δ)` matching `Appendix B` (`lines 487–492`) and
adaptedness in $R_\delta(t)$ (`lines 241–242`). -/
def taspTraj {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  taspIterate BoI B R₀ T M W (taspGridIndex T M t) ω

/-- Definitional expansion of `taspTraj`. -/
theorem taspTraj_def {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    taspTraj BoI B R₀ T M W t ω =
      taspIterate BoI B R₀ T M W (taspGridIndex T M t) ω := by unfold taspTraj; rfl

/-- On `[mδ, (m+1)δ)` for `m < M`, `taspTraj` equals `taspIterate ... m`. -/
theorem taspTraj_eq_of_mem_Ico {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) {T : ℝ} (hT : 0 < T) {M m : ℕ} (hm : m < M)
    (W : Fin d → ℝ≥0 → Ω → ℝ) {t : ℝ} (ht_lo : (m : ℝ) * taspStepSize T M ≤ t)
    (ht_hi : t < ((m + 1 : ℕ) : ℝ) * taspStepSize T M) (ω : Ω) :
    taspTraj BoI B R₀ T M W t ω = taspIterate BoI B R₀ T M W m ω := by
  rw [taspTraj, taspGridIndex_eq_of_mem_Ico hT hm ht_lo ht_hi]

/-- Left-continuous (`Algorithm 1`, line 219) S-TaSP trajectory
$\hat{R}_{\mathrm{alg}}(t) \in \mathrm{SO}(n)$ equal to `R₀` at `t = 0` and `R_m` on
`((m - 1)δ, mδ]` for `1 ≤ m ≤ M`. -/
def taspTrajAlg1 {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  taspIterate BoI B R₀ T M W (taspGridIndexAlg1 T M t) ω

/-- Definitional expansion of `taspTrajAlg1`. -/
theorem taspTrajAlg1_def {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    taspTrajAlg1 BoI B R₀ T M W t ω =
      taspIterate BoI B R₀ T M W (taspGridIndexAlg1 T M t) ω := by unfold taspTrajAlg1; rfl

/-- At `t = 0`, `taspTrajAlg1` equals `R₀`. -/
@[simp, grind =]
theorem taspTrajAlg1_zero {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    taspTrajAlg1 BoI B R₀ T M W 0 ω = R₀ := by
  simp [taspTrajAlg1]

/-- On `(mδ, (m+1)δ]` for `m < M`, `taspTrajAlg1` equals `taspIterate ... (m + 1)`. -/
theorem taspTrajAlg1_eq_of_mem_Ioc {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) {T : ℝ} (hT : 0 < T) {M m : ℕ} (hm : m < M)
    (W : Fin d → ℝ≥0 → Ω → ℝ) {t : ℝ} (ht_lo : (m : ℝ) * taspStepSize T M < t)
    (ht_hi : t ≤ ((m + 1 : ℕ) : ℝ) * taspStepSize T M) (ω : Ω) :
    taspTrajAlg1 BoI B R₀ T M W t ω = taspIterate BoI B R₀ T M W (m + 1) ω := by
  rw [taspTrajAlg1, taspGridIndexAlg1_eq_of_mem_Ioc hT hm ht_lo ht_hi]

/-- Every point of `taspTrajAlg1` lies in $\mathrm{SO}(n)$. -/
theorem taspTrajAlg1_coe_mem_specialOrthogonalGroup {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    (taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  (taspTrajAlg1 BoI B R₀ T M W t ω).2

/-- Every element $R \in \mathrm{SO}(n)$ has Frobenius norm $\sqrt{n}$. -/
theorem frobenius_norm_specialOrthogonalGroup {n : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (R : Matrix (Fin n) (Fin n) ℝ) = Real.sqrt n := by
  have hR : (R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (R : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp R.2.1
  have hsq : ‖(R : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = (n : ℝ) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hR, Matrix.trace_one]
    simp
  rw [← Real.sqrt_sq (norm_nonneg (R : Matrix (Fin n) (Fin n) ℝ)), hsq]

/-- Step size `taspStepSize T M ≤ T` whenever `0 ≤ T` and `1 ≤ M`. -/
theorem taspStepSize_le_self {T : ℝ} (hT : 0 ≤ T) {M : ℕ} (hM : 1 ≤ M) :
    taspStepSize T M ≤ T := by
  rw [taspStepSize_def]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  exact div_le_self hT hM1

/-- `(M : ℝ) * taspStepSize T M = T` whenever `1 ≤ M`. -/
theorem mul_taspStepSize_self (T : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) * taspStepSize T M = T := by
  rw [taspStepSize_def]
  exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (by omega))

/-- Every discrete S-TaSP iterate $\hat{R}_m$ lies in $\mathrm{SO}(n)$. -/
theorem taspIterate_coe_mem_specialOrthogonalGroup {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  (taspIterate BoI B R₀ T M W m ω).2

/-- Every continuous-time S-TaSP trajectory point $\hat{R}(t)$ lies in $\mathrm{SO}(n)$. -/
theorem taspTraj_coe_mem_specialOrthogonalGroup {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  (taspTraj BoI B R₀ T M W t ω).2

/-- When $Z_m \in \mathfrak{so}(n)$ and `‖Z_m‖_F < 1`, the S-TaSP update step equals
$\hat{R}_m (I + Z_m + \mathbf{C}_m)$. -/
theorem taspIterate_succ_coe_of_frobenius_norm_lt_one {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω)
    (hskew : taspTangentIncrement BoI B
      (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)
      (taspStepSize T M) (fun j ↦
        W j (taspGridTime T M (m + 1)) ω - W j (taspGridTime T M m) ω) ∈
      skewSymmSubmodule (Fin n))
    (hZ : ‖taspTangentIncrement BoI B
      (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)
      (taspStepSize T M) fun j ↦
        W j (taspGridTime T M (m + 1)) ω - W j (taspGridTime T M m) ω‖ < 1) :
    (taspIterate BoI B R₀ T M W (m + 1) ω : Matrix (Fin n) (Fin n) ℝ) =
      (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) *
        (1 +
          taspTangentIncrement BoI B
            (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)
            (taspStepSize T M) (fun j ↦
              W j (taspGridTime T M (m + 1)) ω - W j (taspGridTime T M m) ω) +
          taspCorrection (taspTangentIncrement BoI B
            (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)
            (taspStepSize T M) fun j ↦
              W j (taspGridTime T M (m + 1)) ω - W j (taspGridTime T M m) ω)) := by
  rw [taspIterate_succ]
  exact taspStep_coe_of_posDef _ hskew
    (posDef_one_sub_transpose_mul_of_frobenius_norm_lt_one _ hZ)

end GridAndAlgorithm

section Assumptions

/-- **Assumption 1 (`asm:Lip`, lines 226–234)**: $B_{o,I}$ and all $B_j$ are $L$-Lipschitz on
$\mathrm{SO}(n)$ in the Frobenius norm. -/
@[expose] def IsFrobeniusLipschitzCoeff {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧
    (∀ R R' : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ‖BoI R - BoI R'‖ ≤ L * ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖) ∧
    (∀ (j : Fin d) (R R' : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      ‖B j R - B j R'‖ ≤ L * ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖)

/-- **Assumption 2 (`asm:bound`, lines 235–237)**: $B_{o,I}$ and all $B_j$ are uniformly bounded
by $C$ on $\mathrm{SO}(n)$ in the Frobenius norm. -/
@[expose] def IsFrobeniusBoundedCoeff {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, ‖BoI R‖ ≤ C) ∧
    (∀ (j : Fin d) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ), ‖B j R‖ ≤ C)

/-- Skew-symmetry condition ensuring $B_j(R), B_e(R) \in \mathfrak{so}(n)$ along
$\mathrm{SO}(n)$. -/
@[expose] def IsSkewTangentCoeff {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
    effectiveTangentDrift BoI B R ∈ skewSymmSubmodule (Fin n) ∧
      ∀ j : Fin d, B j R ∈ skewSymmSubmodule (Fin n)

/-- Under Assumption 2, the effective tangent drift
$B_e(R) = B_{o,I}(R) - \frac{1}{2}\sum_j B_j(R)^2$
satisfies $\|B_e(R)\|_F \le C + \frac{1}{2} d C^2$. -/
theorem frobenius_norm_effectiveTangentDrift_le {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ‖effectiveTangentDrift BoI B R‖ ≤ C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2 := by
  have hBe : effectiveTangentDrift BoI B R =
      BoI R - (1 / 2 : ℝ) • ∑ j : Fin d, (B j R) ^ 2 := rfl
  rw [hBe]
  have hsum : ‖(1 / 2 : ℝ) • ∑ j : Fin d, (B j R) ^ 2‖ ≤
      (1 / 2 : ℝ) * (d : ℝ) * C ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have htri : ‖∑ j : Fin d, (B j R) ^ 2‖ ≤ ∑ j : Fin d, ‖(B j R) ^ 2‖ := norm_sum_le _ _
    have hterm : ∀ j ∈ Finset.univ, ‖(B j R) ^ 2‖ ≤ C ^ 2 := by
      intro j _
      rw [sq, sq]
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hC.2.2 j R) (hC.2.2 j R) (norm_nonneg _) hC.1)
    have hsum_le : ∑ j : Fin d, ‖(B j R) ^ 2‖ ≤ (d : ℝ) * C ^ 2 := by
      calc
        ∑ j : Fin d, ‖(B j R) ^ 2‖ ≤ ∑ _j : Fin d, C ^ 2 := Finset.sum_le_sum hterm
        _ = (d : ℝ) * C ^ 2 := by simp
    nlinarith
  calc
    ‖BoI R - (1 / 2 : ℝ) • ∑ j : Fin d, (B j R) ^ 2‖
      ≤ ‖BoI R‖ + ‖(1 / 2 : ℝ) • ∑ j : Fin d, (B j R) ^ 2‖ := norm_sub_le _ _
    _ ≤ C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2 := add_le_add (hC.2.1 R) hsum

/-- Under Assumption 2, the tangent increment $Z_m$ satisfies
$\|Z_m\|_F \le (C + \frac{1}{2} d C^2) |\delta| + C \sum_{j=1}^d |\Delta W_j|$. -/
theorem frobenius_norm_taspTangentIncrement_le {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (δ : ℝ) (dW : Fin d → ℝ) :
    ‖taspTangentIncrement BoI B R δ dW‖ ≤
      (C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2) * |δ| + C * ∑ j : Fin d, |dW j| := by
  rw [taspTangentIncrement_def]
  have h1 : ‖δ • effectiveTangentDrift BoI B R‖ ≤
      (C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2) * |δ| := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_left (frobenius_norm_effectiveTangentDrift_le hC R)
      (abs_nonneg δ)
    linarith
  have h2 : ‖∑ j : Fin d, dW j • B j R‖ ≤ C * ∑ j : Fin d, |dW j| := by
    calc
      ‖∑ j : Fin d, dW j • B j R‖
        ≤ ∑ j : Fin d, ‖dW j • B j R‖ := norm_sum_le _ _
      _ = ∑ j : Fin d, |dW j| * ‖B j R‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin d, C * |dW j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hC.2.2 j R) (abs_nonneg _)
      _ = C * ∑ j : Fin d, |dW j| := (Finset.mul_sum _ _ _).symm
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end Assumptions

section FiveTermDecomposition

/-- Piecewise-integrated intermediate Euler–Itô process $R_\delta(t)$ on $[0, T]$
(`lines 239–243`, `490–492`): for $m = \mathrm{taspGridIndex}\, T\, M\, t$,
$$R_\delta(t) = R_0 + \delta \sum_{k=0}^{m-1} \hat{R}_k B_{o,I}(\hat{R}_k)
  + \sum_{k=0}^{m-1} \hat{R}_k \sum_{j=1}^d B_j(\hat{R}_k) \Delta W_{j,k}
  + (t - m\delta) \hat{R}_m B_{o,I}(\hat{R}_m)
  + \hat{R}_m \sum_{j=1}^d B_j(\hat{R}_m) (W_j(t) - W_j(m\delta)).$$ -/
def eulerItoGridProcess {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  let m := taspGridIndex T M t
  let δ := taspStepSize T M
  let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
  (R₀ : Matrix (Fin n) (Fin n) ℝ) +
    (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
    (∑ k ∈ Finset.range m,
      Rhat k * ∑ j : Fin d,
        (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)) +
    (t - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m)) +
    Rhat m * ∑ j : Fin d,
      (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)

/-- Definitional expansion of `eulerItoGridProcess`. -/
theorem eulerItoGridProcess_def {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    eulerItoGridProcess BoI B R₀ T M W t ω =
      let m := taspGridIndex T M t
      let δ := taspStepSize T M
      let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
      (R₀ : Matrix (Fin n) (Fin n) ℝ) +
        (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
        (∑ k ∈ Finset.range m,
          Rhat k * ∑ j : Fin d,
            (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)) +
        (t - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m)) +
        Rhat m * ∑ j : Fin d,
          (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) • B j (Rhat m) := by
  unfold eulerItoGridProcess; rfl

/-- Value of `eulerItoGridProcess` at grid point $t = m\delta$ ($m < M$). -/
theorem eulerItoGridProcess_grid_of_lt {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) {T : ℝ} (hT : 0 < T) {M m : ℕ} (hm : m < M)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    eulerItoGridProcess BoI B R₀ T M W ((m : ℝ) * taspStepSize T M) ω =
      (R₀ : Matrix (Fin n) (Fin n) ℝ) +
        (∑ k ∈ Finset.range m,
          taspStepSize T M •
            ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
              BoI (taspIterate BoI B R₀ T M W k ω))) +
        (∑ k ∈ Finset.range m,
          (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
            ∑ j : Fin d,
              (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
                B j (taspIterate BoI B R₀ T M W k ω)) := by
  have hδ : 0 < taspStepSize T M := taspStepSize_pos hT (by omega)
  have hm_lt : (m : ℝ) * taspStepSize T M < ((m + 1 : ℕ) : ℝ) * taspStepSize T M := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith
  have hidx : taspGridIndex T M ((m : ℝ) * taspStepSize T M) = m :=
    taspGridIndex_eq_of_mem_Ico hT hm le_rfl hm_lt
  simp only [eulerItoGridProcess, hidx, sub_self, zero_smul, add_zero]
  have htime : Real.toNNReal ((m : ℝ) * taspStepSize T M) = taspGridTime T M m := rfl
  simp [htime]

/-- Diagonal quadratic-variation martingale increment $E^b_k$ (`line 483`):
$\frac{1}{2} \hat{R}_k \sum_{j=1}^d B_j(\hat{R}_k)^2 (\Delta W_{j,k}^2 - \delta)$. -/
def errorQuadDiag {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  let δ := taspStepSize T M
  let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
  (1 / 2 : ℝ) • (Rk * ∑ j : Fin d,
    ((W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) ^ 2 - δ) •
      (B j Rk ^ 2))

/-- Definitional expansion of `errorQuadDiag`. -/
theorem errorQuadDiag_def {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    errorQuadDiag BoI B R₀ T M W k ω =
      let δ := taspStepSize T M
      let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
      (1 / 2 : ℝ) • (Rk * ∑ j : Fin d,
        ((W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) ^ 2 - δ) •
          (B j Rk ^ 2)) := by unfold errorQuadDiag; rfl

/-- Off-diagonal Brownian cross-term and higher-order $\delta^{3/2}, \delta^2$ increment
$E^\delta_k$ (`lines 484–485`). -/
def errorCrossAndHigher {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  let δ := taspStepSize T M
  let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
  let Bek := effectiveTangentDrift BoI B Rk
  let dW := fun j ↦ W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
  (1 / 2 : ℝ) • (Rk *
    ((∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j, (dW j * dW j') • (B j Rk * B j' Rk)) +
      δ • (∑ j : Fin d, dW j • (Bek * B j Rk + B j Rk * Bek)) +
      (δ ^ 2) • (Bek ^ 2)))

/-- Definitional expansion of `errorCrossAndHigher`. -/
theorem errorCrossAndHigher_def {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    errorCrossAndHigher BoI B R₀ T M W k ω =
      let δ := taspStepSize T M
      let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
      let Bek := effectiveTangentDrift BoI B Rk
      let dW := fun j ↦ W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
      (1 / 2 : ℝ) • (Rk *
        ((∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j, (dW j * dW j') • (B j Rk * B j' Rk)) +
          δ • (∑ j : Fin d, dW j • (Bek * B j Rk + B j Rk * Bek)) +
          (δ ^ 2) • (Bek ^ 2))) := by unfold errorCrossAndHigher; rfl

/-- Fourth-order S-TaSP correction remainder $\hat{R}_k E_k = \hat{R}_{k+1} - \hat{R}_k(I + Z_k +
\frac{1}{2} Z_k^2)$ (`line 472`). -/
def errorCorrectionRem {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  let δ := taspStepSize T M
  let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
  let Rk1 := (taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ)
  let Zk := taspTangentIncrement BoI B Rk δ fun j ↦
    W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
  Rk1 - Rk * (1 + Zk + (1 / 2 : ℝ) • (Zk ^ 2))

/-- Definitional expansion of `errorCorrectionRem`. -/
theorem errorCorrectionRem_def {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    errorCorrectionRem BoI B R₀ T M W k ω =
      let δ := taspStepSize T M
      let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
      let Rk1 := (taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ)
      let Zk := taspTangentIncrement BoI B Rk δ fun j ↦
        W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
      Rk1 - Rk * (1 + Zk + (1 / 2 : ℝ) • (Zk ^ 2)) := by unfold errorCorrectionRem; rfl

private lemma taspTangentIncrement_sq_expand {n d : ℕ} (Be : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (dW : Fin d → ℝ) :
    (δ • Be + ∑ j : Fin d, dW j • B j) ^ 2 =
      (∑ j : Fin d, (dW j ^ 2) • (B j ^ 2)) +
      (∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j, (dW j * dW j') • (B j * B j')) +
      δ • (∑ j : Fin d, dW j • (Be * B j + B j * Be)) +
      (δ ^ 2) • (Be ^ 2) := by
  set S := ∑ j : Fin d, dW j • B j
  have hsq1 : (δ • Be + S) ^ 2 = (δ ^ 2) • (Be ^ 2) + δ • (Be * S + S * Be) + S ^ 2 := by
    rw [sq, sq, sq, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    rw [sq]
    abel
  have hcross : Be * S + S * Be = ∑ j : Fin d, dW j • (Be * B j + B j * Be) := by
    simp only [S, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, smul_add]
  have hS_sq : S ^ 2 =
      (∑ j : Fin d, (dW j ^ 2) • (B j ^ 2)) +
      (∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j, (dW j * dW j') • (B j * B j')) := by
    rw [sq, Finset.sum_mul]
    simp_rw [S, Finset.mul_sum]
    have hsplit : ∀ j : Fin d,
        (∑ j' : Fin d, (dW j • B j) * (dW j' • B j')) =
          (dW j ^ 2) • (B j ^ 2) +
          ∑ j' ∈ Finset.univ.erase j, (dW j * dW j') • (B j * B j') := by
      intro j
      have hterm : ∀ j' : Fin d, (dW j • B j) * (dW j' • B j') =
          (dW j * dW j') • (B j * B j') := fun j' ↦ by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), sq, sq]
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hsq1, hcross, hS_sq]
  abel

private lemma taspIterate_sub_grid_sum {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M m : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) -
        ((R₀ : Matrix (Fin n) (Fin n) ℝ) +
          (∑ k ∈ Finset.range m,
            taspStepSize T M •
              ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                BoI (taspIterate BoI B R₀ T M W k ω))) +
          (∑ k ∈ Finset.range m,
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
              ∑ j : Fin d,
                (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
                  B j (taspIterate BoI B R₀ T M W k ω))) =
      (∑ k ∈ Finset.range m, errorQuadDiag BoI B R₀ T M W k ω) +
        (∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω) +
        (∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω) := by
  let δ := taspStepSize T M
  let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
  have htel : Rhat m - (R₀ : Matrix (Fin n) (Fin n) ℝ) =
      ∑ k ∈ Finset.range m, (Rhat (k + 1) - Rhat k) :=
    (Finset.sum_range_sub Rhat m).symm
  have hstep_id : ∀ k : ℕ,
      (Rhat (k + 1) - Rhat k) -
        (δ • (Rhat k * BoI (Rhat k)) +
          Rhat k * ∑ j : Fin d,
            (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)) =
      errorQuadDiag BoI B R₀ T M W k ω +
        errorCrossAndHigher BoI B R₀ T M W k ω +
        errorCorrectionRem BoI B R₀ T M W k ω := by
    intro k
    let dW := fun j ↦ W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
    let Bek := effectiveTangentDrift BoI B (Rhat k)
    let Zk := taspTangentIncrement BoI B (Rhat k) δ dW
    have hRk1 : Rhat (k + 1) =
        Rhat k + Rhat k * Zk + (1 / 2 : ℝ) • (Rhat k * Zk ^ 2) +
          errorCorrectionRem BoI B R₀ T M W k ω := by
      dsimp only [errorCorrectionRem]
      simp only [Matrix.mul_add, Matrix.mul_one, mul_smul_comm]
      abel
    have hZk_lin : Rhat k * Zk -
        (δ • (Rhat k * BoI (Rhat k)) + Rhat k * ∑ j : Fin d, dW j • B j (Rhat k)) =
        -((1 / 2 : ℝ) • (Rhat k * (δ • ∑ j : Fin d, B j (Rhat k) ^ 2))) := by
      have hBe : effectiveTangentDrift BoI B (Rhat k) =
          BoI (Rhat k) - (1 / 2 : ℝ) • ∑ j : Fin d, B j (Rhat k) ^ 2 := rfl
      dsimp only [Zk, taspTangentIncrement]
      rw [hBe, Matrix.mul_add, mul_smul_comm, Matrix.mul_sub, mul_smul_comm, smul_sub,
        smul_comm δ (1 / 2 : ℝ)]
      have hcomm : δ • (Rhat k * ∑ j : Fin d, B j (Rhat k) ^ 2) =
          Rhat k * (δ • ∑ j : Fin d, B j (Rhat k) ^ 2) :=
        (mul_smul_comm δ (Rhat k) _).symm
      rw [hcomm]
      abel
    have hZk_sq := taspTangentIncrement_sq_expand Bek (fun j ↦ B j (Rhat k)) δ dW
    have hdiag_diff : (1 / 2 : ℝ) • (Rhat k * ∑ j : Fin d, (dW j ^ 2) • (B j (Rhat k) ^ 2)) -
        (1 / 2 : ℝ) • (Rhat k * (δ • ∑ j : Fin d, B j (Rhat k) ^ 2)) =
        errorQuadDiag BoI B R₀ T M W k ω := by
      dsimp only [errorQuadDiag]
      rw [← smul_sub, ← Matrix.mul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul]
    have hZ_split : (1 / 2 : ℝ) • (Rhat k * Zk ^ 2) =
        (1 / 2 : ℝ) • (Rhat k * ∑ j : Fin d, (dW j ^ 2) • (B j (Rhat k) ^ 2)) +
        errorCrossAndHigher BoI B R₀ T M W k ω := by
      have hZk_def : Zk = δ • Bek + ∑ j : Fin d, dW j • B j (Rhat k) := rfl
      rw [hZk_def, hZk_sq]
      dsimp only [errorCrossAndHigher]
      simp only [Matrix.mul_add, smul_add, add_assoc]
      rfl
    calc
      (Rhat (k + 1) - Rhat k) -
          (δ • (Rhat k * BoI (Rhat k)) + Rhat k * ∑ j : Fin d, dW j • B j (Rhat k))
        = (Rhat k * Zk -
            (δ • (Rhat k * BoI (Rhat k)) + Rhat k * ∑ j : Fin d, dW j • B j (Rhat k))) +
            (1 / 2 : ℝ) • (Rhat k * Zk ^ 2) + errorCorrectionRem BoI B R₀ T M W k ω := by
          rw [hRk1]
          abel
      _ = -((1 / 2 : ℝ) • (Rhat k * (δ • ∑ j : Fin d, B j (Rhat k) ^ 2))) +
            (1 / 2 : ℝ) • (Rhat k * Zk ^ 2) + errorCorrectionRem BoI B R₀ T M W k ω := by
          rw [hZk_lin]
      _ = ((1 / 2 : ℝ) • (Rhat k * ∑ j : Fin d, (dW j ^ 2) • (B j (Rhat k) ^ 2)) -
            (1 / 2 : ℝ) • (Rhat k * (δ • ∑ j : Fin d, B j (Rhat k) ^ 2))) +
            errorCrossAndHigher BoI B R₀ T M W k ω + errorCorrectionRem BoI B R₀ T M W k ω := by
          rw [hZ_split]
          abel
      _ = errorQuadDiag BoI B R₀ T M W k ω +
            errorCrossAndHigher BoI B R₀ T M W k ω +
            errorCorrectionRem BoI B R₀ T M W k ω := by
          rw [hdiag_diff]
  calc
    Rhat m -
        ((R₀ : Matrix (Fin n) (Fin n) ℝ) +
          (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
          (∑ k ∈ Finset.range m,
            Rhat k * ∑ j : Fin d,
              (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)))
      = (Rhat m - (R₀ : Matrix (Fin n) (Fin n) ℝ)) -
          ∑ k ∈ Finset.range m,
            (δ • (Rhat k * BoI (Rhat k)) +
              Rhat k * ∑ j : Fin d,
                (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
                  B j (Rhat k)) := by
        rw [Finset.sum_add_distrib]
        abel
    _ = ∑ k ∈ Finset.range m,
          ((Rhat (k + 1) - Rhat k) -
            (δ • (Rhat k * BoI (Rhat k)) +
              Rhat k * ∑ j : Fin d,
                (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
                  B j (Rhat k))) := by
        rw [htel, ← Finset.sum_sub_distrib]
    _ = (∑ k ∈ Finset.range m, errorQuadDiag BoI B R₀ T M W k ω) +
          (∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω) +
          (∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω) := by
        simp_rw [hstep_id, Finset.sum_add_distrib]

/-- **Exact grid error decomposition (`line 479`)**:
$\hat{R}_m - R_\delta^{\mathrm{grid}}(m\delta) = \sum_{k=0}^{m-1} E^b_k +
\sum_{k=0}^{m-1} E^\delta_k + \sum_{k=0}^{m-1} \hat{R}_k E_k$ for $m < M$. -/
theorem taspIterate_sub_eulerItoGrid_grid {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) {T : ℝ} (hT : 0 < T) {M m : ℕ} (hm : m < M)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W ((m : ℝ) * taspStepSize T M) ω =
      (∑ k ∈ Finset.range m, errorQuadDiag BoI B R₀ T M W k ω) +
        (∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω) +
        (∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω) := by
  rw [eulerItoGridProcess_grid_of_lt BoI B R₀ hT hm W ω]
  exact taspIterate_sub_grid_sum BoI B R₀ T M m W ω

/-- Elementary 5-term Cauchy–Schwarz bound
`‖u₁ + u₂ + u₃ + u₄ + u₅‖² ≤ 5 (‖u₁‖² + ... + ‖u₅‖²)`. -/
theorem norm_add_five_sq_le {E : Type*} [SeminormedAddCommGroup E]
    (u₁ u₂ u₃ u₄ u₅ : E) :
    ‖u₁ + u₂ + u₃ + u₄ + u₅‖ ^ 2 ≤
      5 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2 + ‖u₅‖ ^ 2) := by
  have htri : ‖u₁ + u₂ + u₃ + u₄ + u₅‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ := by
    calc
      ‖u₁ + u₂ + u₃ + u₄ + u₅‖
        ≤ ‖u₁ + u₂ + u₃ + u₄‖ + ‖u₅‖ := norm_add_le _ _
      _ ≤ ‖u₁ + u₂ + u₃‖ + ‖u₄‖ + ‖u₅‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖u₁ + u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ := by gcongr; exact norm_add_le _ _
  have hsq : ‖u₁ + u₂ + u₃ + u₄ + u₅‖ ^ 2 ≤ (‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h5 : (‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖) ^ 2 ≤
      5 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2 + ‖u₅‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖), sq_nonneg (‖u₁‖ - ‖u₃‖), sq_nonneg (‖u₁‖ - ‖u₄‖),
      sq_nonneg (‖u₁‖ - ‖u₅‖), sq_nonneg (‖u₂‖ - ‖u₃‖), sq_nonneg (‖u₂‖ - ‖u₄‖),
      sq_nonneg (‖u₂‖ - ‖u₅‖), sq_nonneg (‖u₃‖ - ‖u₄‖), sq_nonneg (‖u₃‖ - ‖u₅‖),
      sq_nonneg (‖u₄‖ - ‖u₅‖)]
  exact hsq.trans h5

/-- **Five-term Frobenius norm squared bound (`line 496`)** on `[0, T]`: for any `t ∈ [0, T]` with
`m = taspGridIndex T M t`,
$\|\hat{R}(t) - R_\delta^{\mathrm{grid}}(t)\|_F^2 \le 5 \|A_m\|_F^2 + 5 \|B_m\|_F^2 + 5 \|C_m\|_F^2
+ 5 \|D_{m,t}\|_F^2 + 5 \|E_{m,t}\|_F^2$. -/
theorem frobenius_norm_sq_taspTraj_sub_eulerItoGrid_le {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    let m := taspGridIndex T M t
    let δ := taspStepSize T M
    let Rm := (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)
    ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2 ≤
      5 * (‖∑ k ∈ Finset.range m, errorQuadDiag BoI B R₀ T M W k ω‖ ^ 2 +
        ‖∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω‖ ^ 2 +
        ‖∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω‖ ^ 2 +
        ‖-((t - (m : ℝ) * δ) • (Rm * BoI Rm))‖ ^ 2 +
        ‖-(Rm * ∑ j : Fin d,
          (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) • B j Rm)‖ ^ 2) := by
  intro m δ Rm
  have hgrid := taspIterate_sub_grid_sum BoI B R₀ T M m W ω
  have hdiff : (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
      eulerItoGridProcess BoI B R₀ T M W t ω =
      (∑ k ∈ Finset.range m, errorQuadDiag BoI B R₀ T M W k ω) +
        (∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω) +
        (∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω) +
        (-((t - (m : ℝ) * δ) • (Rm * BoI Rm))) +
        (-(Rm * ∑ j : Fin d,
          (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) • B j Rm)) := by
    change Rm - eulerItoGridProcess BoI B R₀ T M W t ω = _
    dsimp only [eulerItoGridProcess]
    have hsplit_sub : ∀ (X Y Z : Matrix (Fin n) (Fin n) ℝ),
        Rm - (X + Y + Z) = (Rm - X) + (-Y) + (-Z) := fun X Y Z ↦ by abel
    rw [hsplit_sub, hgrid]
  rw [hdiff]
  exact norm_add_five_sq_le _ _ _ _ _

end FiveTermDecomposition

section AppendixBLemma1

/-- Maximal squared Brownian increment across all $M$ grid intervals and $d$ coordinates
(`Appendix B Lemma 1`, line 424):
$\max_{m < M} \sup_{t \in [m\delta, (m+1)\delta]} \sum_{j=1}^d (W_j(t) - W_j(m\delta))^2$. -/
def brownianMaxGridIncSq {d : ℕ} {Ω : Type*}
    (W : Fin d → ℝ≥0 → Ω → ℝ) (T : ℝ) (M : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (max 1 M)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun m ↦
    ∑ j : Fin d,
      incrementRunningMaxAbs (W j) (taspGridTime T M m) (taspGridTime T M (m + 1)) ω ^ 2

/-- Nonnegativity of `brownianMaxGridIncSq`. -/
theorem brownianMaxGridIncSq_nonneg {d : ℕ} {Ω : Type*}
    (W : Fin d → ℝ≥0 → Ω → ℝ) (T : ℝ) (M : ℕ) (ω : Ω) :
    0 ≤ brownianMaxGridIncSq W T M ω := by
  have h0 : 0 ≤ ∑ j : Fin d,
      incrementRunningMaxAbs (W j) (taspGridTime T M 0) (taspGridTime T M 1) ω ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  exact h0.trans (Finset.le_sup' (f := fun m ↦ ∑ j : Fin d,
      incrementRunningMaxAbs (W j) (taspGridTime T M m) (taspGridTime T M (m + 1)) ω ^ 2)
    (Finset.mem_range.mpr (by omega)))

/-- Any interval increment squared sum $\sum_{j=1}^d (W_j(t) - W_j(m\delta))^2$ for $m < M$ and
$t \in [m\delta, (m+1)\delta]$ is bounded above by `brownianMaxGridIncSq W T M ω`. -/
theorem sum_sq_sub_le_brownianMaxGridIncSq {d : ℕ} {Ω : Type*}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {T : ℝ} (hT : 0 < T) {M m : ℕ} (hm : m < M)
    {t : ℝ} (ht_lo : (m : ℝ) * taspStepSize T M ≤ t)
    (ht_hi : t ≤ ((m + 1 : ℕ) : ℝ) * taspStepSize T M) (ω : Ω) :
    ∑ j : Fin d, (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) ^ 2 ≤
      brownianMaxGridIncSq W T M ω := by
  have hm_mem : m ∈ Finset.range (max 1 M) := Finset.mem_range.mpr (by omega)
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg m)
    (div_nonneg hT.le (Nat.cast_nonneg M))) ht_lo
  have hsum : ∑ j : Fin d, (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) ^ 2 ≤
      ∑ j : Fin d,
        incrementRunningMaxAbs (W j) (taspGridTime T M m) (taspGridTime T M (m + 1)) ω ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hu_mem : Real.toNNReal t ∈ Set.Icc (taspGridTime T M m) (taspGridTime T M (m + 1)) := by
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0, coe_taspGridTime hT.le]
        exact ht_lo
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0, coe_taspGridTime hT.le]
        exact ht_hi
    have habs : |W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω| ≤
        incrementRunningMaxAbs (W j) (taspGridTime T M m) (taspGridTime T M (m + 1)) ω :=
      le_incrementRunningMaxAbs_of_mem_Icc (hcont j ω) hu_mem
    have hsq : |W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω| ^ 2 ≤
        incrementRunningMaxAbs (W j) (taspGridTime T M m) (taspGridTime T M (m + 1)) ω ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs] using hsq
  exact hsum.trans (Finset.le_sup' (f := fun m ↦ ∑ j : Fin d,
      incrementRunningMaxAbs (W j) (taspGridTime T M m) (taspGridTime T M (m + 1)) ω ^ 2)
    hm_mem)

private lemma sup'_pow_le_sum_pow {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) (p : ℕ) :
    (s.sup' hs f) ^ p ≤ ∑ x ∈ s, f x ^ p := by
  obtain ⟨x₀, hx₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [heq]
  exact Finset.single_le_sum (fun x hx ↦ pow_nonneg (hf x hx) p) hx₀

private lemma sum_pow_le_card_pow_mul_sum_pow {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i : ι, a i) ^ p ≤ (Fintype.card ι : ℝ) ^ p * ∑ i : ι, a i ^ p := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · simp [zero_pow (by omega : p ≠ 0)]
  · have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let M := Finset.univ.sup' huniv a
    have hM_nn : 0 ≤ M :=
      (ha (Classical.arbitrary ι)).trans (Finset.le_sup' a (Finset.mem_univ _))
    have hsum_le : ∑ i : ι, a i ≤ (Fintype.card ι : ℝ) * M := by
      calc
        ∑ i : ι, a i ≤ ∑ _i : ι, M :=
          Finset.sum_le_sum fun i _ ↦ Finset.le_sup' a (Finset.mem_univ i)
        _ = (Fintype.card ι : ℝ) * M := by simp
    have hpow_le : (∑ i : ι, a i) ^ p ≤ ((Fintype.card ι : ℝ) * M) ^ p :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ ha i) hsum_le p
    have hMp_le : M ^ p ≤ ∑ i : ι, a i ^ p :=
      sup'_pow_le_sum_pow Finset.univ huniv (fun i _ ↦ ha i) p
    calc
      (∑ i : ι, a i) ^ p ≤ ((Fintype.card ι : ℝ) * M) ^ p := hpow_le
      _ = (Fintype.card ι : ℝ) ^ p * M ^ p := mul_pow _ _ p
      _ ≤ (Fintype.card ι : ℝ) ^ p * ∑ i : ι, a i ^ p :=
          mul_le_mul_of_nonneg_left hMp_le (pow_nonneg (Nat.cast_nonneg _) p)

private lemma integrable_finset_sum_apply {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset α) {f : α → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_apply {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset α) {f : α → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_apply s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_pow_two_pow_ge_pow_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ (k : ℕ) {f : Ω → ℝ}, (∀ ω, 0 ≤ f ω) → AEStronglyMeasurable f P →
      Integrable (fun ω ↦ f ω ^ (2 ^ k)) P →
      (∫ ω, f ω ∂P) ^ (2 ^ k) ≤ ∫ ω, f ω ^ (2 ^ k) ∂P
  | 0, f, _, _, _ => by simp
  | k + 1, f, hf_nn, hf_meas, hf_int => by
    let g : Ω → ℝ := fun ω ↦ f ω ^ (2 ^ k)
    have hg_sq_eq : (fun ω ↦ g ω ^ 2) = fun ω ↦ f ω ^ (2 ^ (k + 1)) := by
      ext ω
      dsimp only [g]
      rw [← pow_mul, ← pow_succ]
    have hg_meas : AEStronglyMeasurable g P := hf_meas.pow (2 ^ k)
    have hg_sq_int : Integrable (fun ω ↦ g ω ^ 2) P := hg_sq_eq ▸ hf_int
    have hg_memLp : MemLp g 2 P := (memLp_two_iff_integrable_sq hg_meas).mpr hg_sq_int
    have hg_int : Integrable g P := hg_memLp.integrable one_le_two
    have ih : (∫ ω, f ω ∂P) ^ (2 ^ k) ≤ ∫ ω, g ω ∂P :=
      integral_pow_two_pow_ge_pow_integral k hf_nn hf_meas hg_int
    have hcs : (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by
      let μ := ∫ ω, g ω ∂P
      have h0 : 0 ≤ ∫ ω, (g ω - μ) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      have hexp_int : ∫ ω, (g ω - μ) ^ 2 ∂P = (∫ ω, g ω ^ 2 ∂P) - μ ^ 2 := by
        have h1 : (fun ω ↦ (g ω - μ) ^ 2) =
            fun ω ↦ g ω ^ 2 - (2 * μ * g ω - μ ^ 2) := by
          ext ω; ring
        have hlin : Integrable (fun ω ↦ 2 * μ * g ω - μ ^ 2) P :=
          (hg_int.const_mul (2 * μ)).sub (integrable_const (μ ^ 2))
        rw [h1, integral_sub hg_sq_int hlin,
          integral_sub (hg_int.const_mul (2 * μ)) (integrable_const (μ ^ 2)),
          integral_const_mul, integral_const]
        simp only [μ, smul_eq_mul, probReal_univ, one_mul]
        ring
      linarith
    have hpow2 : ((∫ ω, f ω ∂P) ^ (2 ^ k)) ^ 2 ≤ (∫ ω, g ω ∂P) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (integral_nonneg hf_nn) (2 ^ k)) ih 2
    calc
      (∫ ω, f ω ∂P) ^ (2 ^ (k + 1)) = ((∫ ω, f ω ∂P) ^ (2 ^ k)) ^ 2 := by
        rw [pow_succ, pow_mul]
      _ ≤ (∫ ω, g ω ∂P) ^ 2 := hpow2
      _ ≤ ∫ ω, g ω ^ 2 ∂P := hcs
      _ = ∫ ω, f ω ^ (2 ^ (k + 1)) ∂P := by rw [hg_sq_eq]

/-- **Appendix B Lemma 1 (`lines 421–431`)**:
For every $\epsilon \in (0, 1)$, there exists a constant $C_1(\epsilon, T, d) \ge 0$ independent of
$M \ge 1$ (and step size $\delta = T / M$) such that
$$\mathbb{E}\left[\max_{m < M} \sup_{t \in [m\delta, (m+1)\delta]}
  \sum_{j=1}^d (W_j(t) - W_j(m\delta))^2\right]
  \le C_1(\epsilon, T, d)\, \delta^{1 - \epsilon}.$$ -/
theorem integral_brownianMaxGridIncSq_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j : Fin d, IsPreBrownianReal (W j) P)
    (hmeas : ∀ j : Fin d, ∀ u : ℝ≥0, StronglyMeasurable (W j u))
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {M : ℕ}, 1 ≤ M →
      Integrable (brownianMaxGridIncSq W T M) P ∧
      ∫ ω, brownianMaxGridIncSq W T M ω ∂P ≤ C₁ * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε0 (by norm_num : (1 / 2 : ℝ) < 1)
  let p : ℕ := 2 ^ k
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_p : (1 : ℝ) / (p : ℝ) ≤ ε := by
    have hpow : (1 / 2 : ℝ) ^ k = (1 : ℝ) / (p : ℝ) := by
      simp [p, one_div, inv_pow]
    linarith
  let A : ℝ := (d : ℝ) ^ (p + 1) * T * (4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ)
  have hA_nn : 0 ≤ A := by positivity
  let C₁ : ℝ := A ^ ((1 : ℝ) / (p : ℝ)) * T ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) / T ^ (1 - ε)
  refine ⟨C₁, by positivity, fun {M} hM ↦ ?_⟩
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  have hδ_le_T : δ ≤ T := taspStepSize_le_self hT.le hM
  have hmaxM : max 1 M = M := Nat.max_eq_right hM
  let U : ℕ → Fin d → Ω → ℝ := fun m j ω ↦
    incrementRunningMaxAbs (W j) (taspGridTime T M m) (taspGridTime T M (m + 1)) ω
  have hU_meas : ∀ m j, Measurable (U m j) := fun m j ↦
    measurable_incrementRunningMaxAbs (fun u ↦ (hmeas j u).measurable) (hcont j) _ _
  have hX_meas : Measurable (brownianMaxGridIncSq W T M) := by
    have hfun : brownianMaxGridIncSq W T M =
        (Finset.range (max 1 M)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
          fun m ω ↦ ∑ j : Fin d, U m j ω ^ 2 := by
      ext ω
      exact (Finset.sup'_apply (f := fun m ω ↦ ∑ j : Fin d, U m j ω ^ 2) _ ω).symm
    rw [hfun]
    refine Finset.measurable_sup' (s := Finset.range (max 1 M))
      ⟨0, Finset.mem_range.mpr (by omega)⟩ fun m _ ↦
      Finset.measurable_sum (Finset.univ : Finset (Fin d))
        (f := fun j ω ↦ U m j ω ^ 2) fun j _ ↦ ?_
    exact (hU_meas m j).pow_const 2
  let S : Ω → ℝ := fun ω ↦ (d : ℝ) ^ p * ∑ m ∈ Finset.range M, ∑ j : Fin d, U m j ω ^ (2 * p)
  have hS_int : Integrable S P := by
    refine Integrable.const_mul ?_ ((d : ℝ) ^ p)
    refine integrable_finset_sum_apply _ fun m _ ↦ integrable_finset_sum_apply _ fun j _ ↦ ?_
    exact (hW j).integrable_incrementRunningMaxAbs_pow (hmeas j) (hcont j)
      (taspGridTime_mono hT.le M (Nat.le_succ m)) (2 * p)
  have hXp_le_S : ∀ ω, brownianMaxGridIncSq W T M ω ^ p ≤ S ω := by
    intro ω
    have hsup_le : brownianMaxGridIncSq W T M ω ≤
        (Finset.range M).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun m ↦
          ∑ j : Fin d, U m j ω ^ 2 := by
      simp only [brownianMaxGridIncSq, hmaxM]
      exact le_rfl
    have hpow1 : brownianMaxGridIncSq W T M ω ^ p ≤
        ∑ m ∈ Finset.range M, (∑ j : Fin d, U m j ω ^ 2) ^ p :=
      (pow_le_pow_left₀ (brownianMaxGridIncSq_nonneg W T M ω) hsup_le p).trans
        (sup'_pow_le_sum_pow (Finset.range M) ⟨0, Finset.mem_range.mpr (by omega)⟩
          (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) p)
    have hpow2 : ∑ m ∈ Finset.range M, (∑ j : Fin d, U m j ω ^ 2) ^ p ≤ S ω := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hcard := sum_pow_le_card_pow_mul_sum_pow (fun j : Fin d ↦ sq_nonneg (U m j ω)) hp1
      simp only [Fintype.card_fin] at hcard
      refine hcard.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg d) p))
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← pow_mul]
    exact hpow1.trans hpow2
  have hXp_int : Integrable (fun ω ↦ brownianMaxGridIncSq W T M ω ^ p) P := by
    refine hS_int.mono' (hX_meas.pow_const p).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_of_nonneg (pow_nonneg (brownianMaxGridIncSq_nonneg W T M ω) p)]
    exact hXp_le_S ω
  have hX_int : Integrable (brownianMaxGridIncSq W T M) P := by
    have h1 : ∀ ω, ‖brownianMaxGridIncSq W T M ω‖ ≤ brownianMaxGridIncSq W T M ω ^ p + 1 := by
      intro ω
      have hnn := brownianMaxGridIncSq_nonneg W T M ω
      rw [Real.norm_of_nonneg hnn]
      rcases le_or_gt (brownianMaxGridIncSq W T M ω) 1 with hle1 | hgt1
      · linarith [pow_nonneg hnn p]
      · have hle_p : brownianMaxGridIncSq W T M ω ≤ brownianMaxGridIncSq W T M ω ^ p :=
          le_self_pow₀ hgt1.le (by omega)
        linarith
    exact (hXp_int.add (integrable_const 1)).mono' hX_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall h1)
  refine ⟨hX_int, ?_⟩
  have hS_int_bound : ∫ ω, S ω ∂P ≤ A * δ ^ (p - 1) := by
    dsimp only [S]
    rw [integral_const_mul, integral_finset_sum_apply _ fun m _ ↦
      integrable_finset_sum_apply _ fun j _ ↦
        (hW j).integrable_incrementRunningMaxAbs_pow (hmeas j) (hcont j)
          (taspGridTime_mono hT.le M (Nat.le_succ m)) (2 * p)]
    have hterm_le : ∀ m ∈ Finset.range M,
        ∫ ω, ∑ j : Fin d, U m j ω ^ (2 * p) ∂P ≤
          (d : ℝ) * ((4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ) * δ ^ p) := by
      intro m _
      rw [integral_finset_sum_apply _ fun j _ ↦
        (hW j).integrable_incrementRunningMaxAbs_pow (hmeas j) (hcont j)
          (taspGridTime_mono hT.le M (Nat.le_succ m)) (2 * p)]
      have hj_le : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          ∫ ω, U m j ω ^ (2 * p) ∂P ≤
            (4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ) * δ ^ p := by
        intro j _
        have hmom := (hW j).integral_incrementRunningMaxAbs_pow_le (hmeas j) (hcont j)
          (taspGridTime_mono hT.le M (Nat.le_succ m)) (2 * p)
        have hdt : (taspGridTime T M (m + 1) : ℝ) - (taspGridTime T M m : ℝ) = δ :=
          coe_taspGridTime_succ_sub hT.le M m
        have hexp : (((2 * p : ℕ) : ℝ) / 2) = (p : ℝ) := by
          push_cast
          ring
        rw [hdt, hexp, Real.rpow_natCast] at hmom
        exact hmom
      calc
        ∑ j : Fin d, ∫ ω, U m j ω ^ (2 * p) ∂P
          ≤ ∑ _j : Fin d, ((4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ) * δ ^ p) :=
            Finset.sum_le_sum hj_le
        _ = (d : ℝ) * ((4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ) * δ ^ p) := by simp
    have hsumM : ∑ m ∈ Finset.range M, ∫ ω, ∑ j : Fin d, U m j ω ^ (2 * p) ∂P ≤
        (M : ℝ) * ((d : ℝ) * ((4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ) * δ ^ p)) := by
      calc
        ∑ m ∈ Finset.range M, ∫ ω, ∑ j : Fin d, U m j ω ^ (2 * p) ∂P
          ≤ ∑ _m ∈ Finset.range M,
              ((d : ℝ) * ((4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ) * δ ^ p)) :=
            Finset.sum_le_sum hterm_le
        _ = (M : ℝ) *
              ((d : ℝ) * ((4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ) * δ ^ p)) := by
            simp
    have hMδ : (M : ℝ) * δ ^ p = T * δ ^ (p - 1) := by
      have hp_split : p = 1 + (p - 1) := (Nat.add_sub_of_le hp1).symm
      conv_lhs => rw [hp_split, pow_add, pow_one, ← mul_assoc, mul_taspStepSize_self T hM]
    calc
      (d : ℝ) ^ p * ∑ m ∈ Finset.range M, ∫ ω, ∑ j : Fin d, U m j ω ^ (2 * p) ∂P
        ≤ (d : ℝ) ^ p * ((M : ℝ) *
            ((d : ℝ) * ((4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ) * δ ^ p))) :=
          mul_le_mul_of_nonneg_left hsumM (pow_nonneg (Nat.cast_nonneg d) p)
      _ = (d : ℝ) ^ (p + 1) * ((M : ℝ) * δ ^ p) *
            ((4 : ℝ) ^ (2 * p) * Real.sqrt ((2 * p).factorial : ℝ)) := by
          rw [pow_succ]
          ring
      _ = A * δ ^ (p - 1) := by
          rw [hMδ]
          dsimp only [A]
          ring
  have hEp : (∫ ω, brownianMaxGridIncSq W T M ω ∂P) ^ p ≤ A * δ ^ (p - 1) := by
    have hcs := integral_pow_two_pow_ge_pow_integral k
      (brownianMaxGridIncSq_nonneg W T M) hX_meas.aestronglyMeasurable hXp_int
    exact hcs.trans ((integral_mono hXp_int hS_int hXp_le_S).trans hS_int_bound)
  have hE_nn : 0 ≤ ∫ ω, brownianMaxGridIncSq W T M ω ∂P :=
    integral_nonneg (brownianMaxGridIncSq_nonneg W T M)
  have hE_rpow :
      ∫ ω, brownianMaxGridIncSq W T M ω ∂P ≤ (A * δ ^ (p - 1)) ^ ((1 : ℝ) / (p : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hE_nn p) hEp
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hE_nn,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
  have hδ_rpow : (δ ^ (p - 1)) ^ ((1 : ℝ) / (p : ℝ)) ≤
      (T ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) / T ^ (1 - ε)) * δ ^ (1 - ε) := by
    have hexp_eq : (((p - 1 : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ))) = (1 : ℝ) - (1 : ℝ) / (p : ℝ) := by
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
      rw [hp_sub]
      field_simp [hp_pos.ne']
    have h1 : (δ ^ (p - 1)) ^ ((1 : ℝ) / (p : ℝ)) = δ ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le, hexp_eq]
    have hratio : (δ / T) ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ≤ (δ / T) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hδ_pos hT) (div_le_one_of_le₀ hδ_le_T hT.le)
        (by linarith)
    have hsplit_δ : δ ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) =
        T ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) * (δ / T) ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) := by
      rw [Real.div_rpow hδ_pos.le hT.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hT _).ne']
    have hsplit_ε : (δ / T) ^ (1 - ε) = δ ^ (1 - ε) / T ^ (1 - ε) :=
      Real.div_rpow hδ_pos.le hT.le (1 - ε)
    rw [h1, hsplit_δ]
    calc
      T ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) * (δ / T) ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ))
        ≤ T ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) * (δ / T) ^ (1 - ε) :=
          mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hT.le _)
      _ = (T ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) / T ^ (1 - ε)) * δ ^ (1 - ε) := by
          rw [hsplit_ε]
          ring
  calc
    ∫ ω, brownianMaxGridIncSq W T M ω ∂P
      ≤ (A * δ ^ (p - 1)) ^ ((1 : ℝ) / (p : ℝ)) := hE_rpow
    _ = A ^ ((1 : ℝ) / (p : ℝ)) * (δ ^ (p - 1)) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.mul_rpow hA_nn (pow_nonneg hδ_pos.le (p - 1))
    _ ≤ A ^ ((1 : ℝ) / (p : ℝ)) *
          ((T ^ ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) / T ^ (1 - ε)) * δ ^ (1 - ε)) :=
        mul_le_mul_of_nonneg_left hδ_rpow (Real.rpow_nonneg hA_nn _)
    _ = C₁ * δ ^ (1 - ε) := by
        dsimp only [C₁]
        ring

end AppendixBLemma1

end Papers.arxiv_2504_12650
