module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phanindra Tallapragada, "Flow primitives
   and infinitesimal generators of Perron-Frobenius and Koopman operators", arXiv:2511.07832
   (v1), https://arxiv.org/abs/2511.07832. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2511_07832.Commutators
public import Papers.arxiv_2511_07832.Operators

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Cubic Baker--Campbell--Hausdorff Expansion and Operator-Exponential Splitting

This module formalizes the operator-exponential cubic expansion and symmetric splitting estimates
of Section 3.2 (`\label{sec:approx}`, lines 371–397) of Phanindra Tallapragada, *"Flow primitives
and infinitesimal generators of Perron-Frobenius and Koopman operators"* (`arXiv:2511.07832v1`),
under standard Lean axioms:

1. **Fourth-order Taylor remainder for operator exponentials**:
   In any complete normed $\mathbb{R}$-algebra $\mathbb{A}$,
   $\|\exp(t X) - (1 + t X + \frac{t^2}{2} X^2 + \frac{t^3}{6} X^3)\| \le
   \frac{\|X\|^4}{24} |t|^4 \exp(\|X\| |t|)$.
2. **Repaired cubic Baker--Campbell--Hausdorff expansions**:
   Explicit $O(|t|^4)$ error bounds and `IsBigO` asymptotics for $\exp(t A)\exp(t B)$ and the
   symmetrized product $\frac{1}{2}(\exp(t A)\exp(t B) + \exp(t B)\exp(t A))$ with the exact
   nested-commutator term $\frac{t^3}{12}([A, [A, B]] + [B, [B, A]])$.
3. **Symmetric operator-exponential splitting**:
   Proof that $\|\exp(t(A + B)) - \frac{1}{2}(\exp(t A)\exp(t B) + \exp(t B)\exp(t A))\| \le
   C |t|^3$ on bounded time intervals and `=O[𝓝 0] (fun t ↦ t ^ 3)`, both in general complete
   normed $\mathbb{R}$-algebras and on bounded linear operators `E →L[ℝ] E`.
4. **Source erratum counterexamples**:
   Lines 379 and 395 of `PFK_tallapragada_srep.tex` write $\frac{t^3}{48}([\mathcal{A}_1,
   [\mathcal{A}_1, \mathcal{A}_2]] + [\mathcal{A}_2, [\mathcal{A}_2, \mathcal{A}_1]])$ in place
   of $\frac{t^3}{12}(\cdots)$, and Eq. `\eqref{eq:nested}` (line 387) writes
   $[\mathcal{A}_1, [\mathcal{A}_1, \mathcal{A}_2]] = [g, [g, h]] \cdot \nabla$ in place of
   $\mathcal{A}_{[g, [g, h]]}$. Both `erratum_bch_cubic_coeff_ne_stated` (on bounded linear
   operators on $\mathbb{R}^2$) and `erratum_koopman_cubic_coeff_ne_stated` (on the Koopman
   operators and generators of smooth divergence-free vector fields on $\mathbb{R}^2$) prove
   that the exact cubic coefficient is $\frac{1}{12}$ and differs from $\frac{1}{48}$, while
   `erratum_pfGenerator_nested_commutator_ne_stated` disproves Eq. `\eqref{eq:nested}` on smooth,
   globally Lipschitz, divergence-free vector fields on $\mathbb{R}^2$.

## Main declarations

- `algComm`, `expCubicTrunc`, `bchCubicCoeff`, `bchCubicCoeff_stated`
- `norm_exp_smul_sub_expCubicTrunc_le`, `isBigO_exp_smul_sub_expCubicTrunc`
- `norm_exp_smul_mul_sub_bch_le`, `isBigO_exp_smul_mul_sub_bch`
- `norm_symm_exp_smul_sub_bch_le`, `isBigO_symm_exp_smul_sub_bch`
- `norm_exp_smul_add_sub_symm_le`, `isBigO_exp_smul_add_sub_symm`
- `norm_exp_smul_add_sub_symm_clm_le`, `isBigO_exp_smul_add_sub_symm_clm`
- `erratum_bch_cubic_coeff_ne_stated`, `erratum_koopman_cubic_coeff_ne_stated`,
  `erratum_pfGenerator_nested_commutator_ne_stated`

## Source correspondence

Corresponds to `PFK_tallapragada_srep.tex` (`arXiv:2511.07832v1`), Section 3.2
(`\label{sec:approx}`), unnumbered displays on lines 372 and 377–379, Eq. `\eqref{eq:nested}` on
line 387, and the unnumbered display on lines 393–396.
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped ContDiff NNReal Nat

noncomputable section

namespace Papers.arxiv_2511_07832

section AlgComm

variable {𝔸 : Type*} [Ring 𝔸]

/-- Algebraic commutator `[A, B] = A * B - B * A` in a ring. -/
def algComm (A B : 𝔸) : 𝔸 :=
  A * B - B * A

/-- Definitional unfolding of `algComm`. -/
lemma algComm_def (A B : 𝔸) : algComm A B = A * B - B * A :=
  rfl

/-- Antisymmetry of `algComm`: `[B, A] = -[A, B]`. -/
lemma algComm_swap (A B : 𝔸) : algComm B A = -algComm A B := by
  simp only [algComm_def, neg_sub]

/-- Compatibility of `algComm` on bounded linear maps with composition. -/
lemma clm_algComm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) : algComm A B = A.comp B - B.comp A :=
  rfl

end AlgComm

section BanachAlgebraBCH

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Cubic Taylor truncation $1 + t X + \frac{t^2}{2} X^2 + \frac{t^3}{6} X^3$ of
`NormedSpace.exp (t • X)`. -/
def expCubicTrunc (t : ℝ) (X : 𝔸) : 𝔸 :=
  1 + t • X + (t ^ 2 / 2) • X ^ 2 + (t ^ 3 / 6) • X ^ 3

/-- Definitional unfolding of `expCubicTrunc`. -/
lemma expCubicTrunc_def (t : ℝ) (X : 𝔸) :
    expCubicTrunc t X = 1 + t • X + (t ^ 2 / 2) • X ^ 2 + (t ^ 3 / 6) • X ^ 3 :=
  rfl

/-- Exact Baker--Campbell--Hausdorff cubic nested-commutator term
$\frac{1}{12}([A, [A, B]] + [B, [B, A]])$. -/
def bchCubicCoeff (A B : 𝔸) : 𝔸 :=
  (1 / 12 : ℝ) • (algComm A (algComm A B) + algComm B (algComm B A))

/-- Stated cubic nested-commutator term $\frac{1}{48}([A, [A, B]] + [B, [B, A]])$ from lines 379
and 395 of `PFK_tallapragada_srep.tex`. -/
def bchCubicCoeff_stated (A B : 𝔸) : 𝔸 :=
  (1 / 48 : ℝ) • (algComm A (algComm A B) + algComm B (algComm B A))

/-- Definitional unfolding of `bchCubicCoeff`. -/
lemma bchCubicCoeff_def (A B : 𝔸) :
    bchCubicCoeff A B = (1 / 12 : ℝ) • (algComm A (algComm A B) + algComm B (algComm B A)) :=
  rfl

/-- Definitional unfolding of `bchCubicCoeff_stated`. -/
lemma bchCubicCoeff_stated_def (A B : 𝔸) :
    bchCubicCoeff_stated A B =
      (1 / 48 : ℝ) • (algComm A (algComm A B) + algComm B (algComm B A)) :=
  rfl

private lemma factorial_add_four_ge (m : ℕ) : 24 * m ! ≤ (m + 4)! := by
  have h1 : (m + 4)! = (m + 4) * (m + 3) * (m + 2) * (m + 1) * m ! := by
    simp [Nat.factorial_succ, mul_assoc, mul_left_comm, mul_comm]
  have h2 : 24 ≤ (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
    calc 24 = 4 * 3 * 2 * 1 := by norm_num
      _ ≤ (m + 4) * (m + 3) * (m + 2) * (m + 1) := by gcongr <;> omega
  rw [h1]
  exact Nat.mul_le_mul_right _ h2

private lemma hasSum_exp_smul_alg [CompleteSpace 𝔸] (X : 𝔸) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (t ^ k / (k ! : ℝ)) • X ^ k) (NormedSpace.exp (t • X)) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • X)).congr_fun fun k ↦ ?_
  rw [smul_pow, smul_smul, div_eq_inv_mul]

private lemma norm_exp_smul_alg_le (X : 𝔸) (t : ℝ) :
    ‖NormedSpace.exp (t • X)‖ ≤ max ‖(1 : 𝔸)‖ 1 * Real.exp (‖X‖ * |t|) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine TauCeti.norm_exp_le_mul_exp_of_norm_pow_le fun k ↦ ?_
  rw [smul_pow, norm_smul, Real.norm_eq_abs, abs_pow, mul_pow, mul_comm (|t| ^ k), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  cases k with
  | zero => simp
  | succ m =>
    calc ‖X ^ (m + 1)‖ ≤ ‖X‖ ^ (m + 1) := norm_pow_le' X (Nat.succ_pos m)
      _ = 1 * ‖X‖ ^ (m + 1) := (one_mul _).symm
      _ ≤ max ‖(1 : 𝔸)‖ 1 * ‖X‖ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma norm_expCubicTrunc_le (X : 𝔸) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : |t| ≤ T) :
    ‖expCubicTrunc t X‖ ≤
      ‖(1 : 𝔸)‖ + T * ‖X‖ + (T ^ 2 / 2) * ‖X ^ 2‖ + (T ^ 3 / 6) * ‖X ^ 3‖ := by
  dsimp only [expCubicTrunc]
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have h2 : |t| ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith) ht
  have h3 : |t| ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ ht0 ht 3
  have n1 : ‖t • X‖ ≤ T * ‖X‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg X)
  have n2 : ‖(t ^ 2 / 2) • X ^ 2‖ ≤ (T ^ 2 / 2) * ‖X ^ 2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (by norm_num)) (norm_nonneg _)
  have n3 : ‖(t ^ 3 / 6) • X ^ 3‖ ≤ (T ^ 3 / 6) * ‖X ^ 3‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 (by norm_num)) (norm_nonneg _)
  have htri1 : ‖1 + t • X‖ ≤ ‖(1 : 𝔸)‖ + ‖t • X‖ := norm_add_le _ _
  have htri2 : ‖1 + t • X + (t ^ 2 / 2) • X ^ 2‖ ≤ ‖1 + t • X‖ + ‖(t ^ 2 / 2) • X ^ 2‖ :=
    norm_add_le _ _
  have htri3 : ‖1 + t • X + (t ^ 2 / 2) • X ^ 2 + (t ^ 3 / 6) • X ^ 3‖ ≤
      ‖1 + t • X + (t ^ 2 / 2) • X ^ 2‖ + ‖(t ^ 3 / 6) • X ^ 3‖ := norm_add_le _ _
  linarith

/-- Explicit fourth-order Taylor remainder bound for `NormedSpace.exp (t • X)` in any complete
normed $\mathbb{R}$-algebra:
$\|\exp(t X) - (1 + t X + \frac{t^2}{2} X^2 + \frac{t^3}{6} X^3)\| \le
\frac{\|X\|^4}{24} |t|^4 \exp(\|X\| |t|)$. -/
theorem norm_exp_smul_sub_expCubicTrunc_le [CompleteSpace 𝔸] (X : 𝔸) (t : ℝ) :
    ‖NormedSpace.exp (t • X) - expCubicTrunc t X‖ ≤
      (‖X‖ ^ 4 / 24) * |t| ^ 4 * Real.exp (‖X‖ * |t|) := by
  let f : ℕ → 𝔸 := fun k ↦ (t ^ k / (k ! : ℝ)) • X ^ k
  have hf : HasSum f (NormedSpace.exp (t • X)) := hasSum_exp_smul_alg X t
  have hsplit := hf.summable.sum_add_tsum_nat_add 4
  have hsum4 : ∑ i ∈ Finset.range 4, f i = expCubicTrunc t X := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f,
      expCubicTrunc_def, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat]
    norm_num [Nat.factorial]
  have hdiff : NormedSpace.exp (t • X) - expCubicTrunc t X = ∑' i : ℕ, f (i + 4) := by
    rw [← hf.tsum_eq, ← hsplit, hsum4, add_sub_cancel_left]
  rw [hdiff]
  let C : ℝ := (‖X‖ ^ 4 / 24) * |t| ^ 4
  have hC : 0 ≤ C := by positivity
  have hmaj : HasSum (fun i : ℕ ↦ C * ((‖X‖ * |t|) ^ i / (i ! : ℝ)))
      (C * Real.exp (‖X‖ * |t|)) := by
    have hexp : HasSum (fun i : ℕ ↦ (‖X‖ * |t|) ^ i / (i ! : ℝ)) (Real.exp (‖X‖ * |t|)) := by
      rw [Real.exp_eq_exp_ℝ]
      refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖X‖ * |t|)).congr_fun fun i ↦ ?_
      rw [smul_eq_mul, div_eq_inv_mul]
    exact hexp.mul_left C
  refine tsum_of_norm_bounded hmaj fun i ↦ ?_
  dsimp only [f]
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hpowX : ‖X ^ (i + 4)‖ ≤ ‖X‖ ^ (i + 4) := norm_pow_le' X (Nat.succ_pos _)
  have hfac_ge : (24 : ℝ) * (i ! : ℝ) ≤ ((i + 4)! : ℝ) := by
    exact_mod_cast factorial_add_four_ge i
  have hdiv_le : |t| ^ (i + 4) / ((i + 4)! : ℝ) ≤ |t| ^ (i + 4) / (24 * (i ! : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
  calc (|t| ^ (i + 4) / ((i + 4)! : ℝ)) * ‖X ^ (i + 4)‖
      ≤ (|t| ^ (i + 4) / (24 * (i ! : ℝ))) * ‖X‖ ^ (i + 4) :=
        mul_le_mul hdiv_le hpowX (norm_nonneg _) (by positivity)
    _ = C * ((‖X‖ * |t|) ^ i / (i ! : ℝ)) := by
        dsimp only [C]
        rw [pow_add, pow_add, mul_pow]
        ring

/-- Asymptotic $O(t^4)$ remainder estimate for `NormedSpace.exp (t • X) - expCubicTrunc t X` as
`t → 0`. -/
theorem isBigO_exp_smul_sub_expCubicTrunc [CompleteSpace 𝔸] (X : 𝔸) :
    (fun t : ℝ ↦ NormedSpace.exp (t • X) - expCubicTrunc t X) =O[𝓝 0] fun t : ℝ ↦ t ^ 4 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(‖X‖ ^ 4 / 24) * Real.exp ‖X‖, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [norm_pow, Real.norm_eq_abs]
  calc ‖NormedSpace.exp (t • X) - expCubicTrunc t X‖
      ≤ (‖X‖ ^ 4 / 24) * |t| ^ 4 * Real.exp (‖X‖ * |t|) :=
        norm_exp_smul_sub_expCubicTrunc_le X t
    _ ≤ (‖X‖ ^ 4 / 24) * |t| ^ 4 * Real.exp ‖X‖ := by
        gcongr
        nlinarith [norm_nonneg X]
    _ = (‖X‖ ^ 4 / 24) * Real.exp ‖X‖ * |t| ^ 4 := by ring

private def bchProdQuarticRem (A B : 𝔸) (t : ℝ) : 𝔸 :=
  t ^ 4 • ((1 / 6 : ℝ) • (A ^ 3 * B + A * B ^ 3) + (1 / 4 : ℝ) • (A ^ 2 * B ^ 2)) +
    t ^ 5 • ((1 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3)) +
    t ^ 6 • ((1 / 36 : ℝ) • (A ^ 3 * B ^ 3))

private lemma norm_bchProdQuarticRem_le (A B : 𝔸) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : |t| ≤ T) :
    ‖bchProdQuarticRem A B t‖ ≤
      ((1 / 6 : ℝ) * (‖A ^ 3 * B‖ + ‖A * B ^ 3‖) + (1 / 4 : ℝ) * ‖A ^ 2 * B ^ 2‖ +
        T * ((1 / 12 : ℝ) * (‖A ^ 3 * B ^ 2‖ + ‖A ^ 2 * B ^ 3‖)) +
        T ^ 2 * ((1 / 36 : ℝ) * ‖A ^ 3 * B ^ 3‖)) * |t| ^ 4 := by
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have h4 : |t| ^ 5 ≤ T * |t| ^ 4 := by
    calc |t| ^ 5 = |t| * |t| ^ 4 := by ring
      _ ≤ T * |t| ^ 4 := mul_le_mul_of_nonneg_right ht (by positivity)
  have h6 : |t| ^ 6 ≤ T ^ 2 * |t| ^ 4 := by
    have hsq : |t| ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith) ht
    calc |t| ^ 6 = |t| ^ 2 * |t| ^ 4 := by ring
      _ ≤ T ^ 2 * |t| ^ 4 := mul_le_mul_of_nonneg_right hsq (by positivity)
  dsimp only [bchProdQuarticRem]
  have n1 : ‖t ^ 4 • ((1 / 6 : ℝ) • (A ^ 3 * B + A * B ^ 3) + (1 / 4 : ℝ) • (A ^ 2 * B ^ 2))‖ ≤
      ((1 / 6 : ℝ) * (‖A ^ 3 * B‖ + ‖A * B ^ 3‖) + (1 / 4 : ℝ) * ‖A ^ 2 * B ^ 2‖) * |t| ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have n2 : ‖t ^ 5 • ((1 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3))‖ ≤
      T * ((1 / 12 : ℝ) * (‖A ^ 3 * B ^ 2‖ + ‖A ^ 2 * B ^ 3‖)) * |t| ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have hinner : ‖(1 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3)‖ ≤
        (1 / 12 : ℝ) * (‖A ^ 3 * B ^ 2‖ + ‖A ^ 2 * B ^ 3‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    calc |t| ^ 5 * ‖(1 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3)‖
        ≤ (T * |t| ^ 4) * ((1 / 12 : ℝ) * (‖A ^ 3 * B ^ 2‖ + ‖A ^ 2 * B ^ 3‖)) :=
          mul_le_mul h4 hinner (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have n3 : ‖t ^ 6 • ((1 / 36 : ℝ) • (A ^ 3 * B ^ 3))‖ ≤
      T ^ 2 * ((1 / 36 : ℝ) * ‖A ^ 3 * B ^ 3‖) * |t| ^ 4 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 36)]
    calc |t| ^ 6 * ((1 / 36 : ℝ) * ‖A ^ 3 * B ^ 3‖)
        ≤ (T ^ 2 * |t| ^ 4) * ((1 / 36 : ℝ) * ‖A ^ 3 * B ^ 3‖) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by ring
  have htri1 := norm_add_le
    (t ^ 4 • ((1 / 6 : ℝ) • (A ^ 3 * B + A * B ^ 3) + (1 / 4 : ℝ) • (A ^ 2 * B ^ 2)))
    (t ^ 5 • ((1 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3)))
  have htri2 := norm_add_le
    (t ^ 4 • ((1 / 6 : ℝ) • (A ^ 3 * B + A * B ^ 3) + (1 / 4 : ℝ) • (A ^ 2 * B ^ 2)) +
      t ^ 5 • ((1 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3)))
    (t ^ 6 • ((1 / 36 : ℝ) • (A ^ 3 * B ^ 3)))
  linarith

private lemma expCubicTrunc_mul_eq (A B : 𝔸) (t : ℝ) :
    expCubicTrunc t A * expCubicTrunc t B =
      (1 + t • (A + B) + (t ^ 2 / 2) • (algComm A B + (A + B) ^ 2) +
        (t ^ 3 / 6) • (A + B) ^ 3 +
        (t ^ 3 / 4) • ((A + B) * algComm A B + algComm A B * (A + B)) +
        t ^ 3 • bchCubicCoeff A B) + bchProdQuarticRem A B t := by
  dsimp only [expCubicTrunc, bchCubicCoeff, algComm]
  have h1 : (1 + t • A + (t ^ 2 / 2) • A ^ 2 + (t ^ 3 / 6) • A ^ 3) *
      (1 + t • B + (t ^ 2 / 2) • B ^ 2 + (t ^ 3 / 6) • B ^ 3) =
      (1 + t • (A + B) +
        (t ^ 2 / 2) • A ^ 2 + t ^ 2 • (A * B) + (t ^ 2 / 2) • B ^ 2 +
        (t ^ 3 / 6) • A ^ 3 + (t ^ 3 / 2) • (A ^ 2 * B) +
        (t ^ 3 / 2) • (A * B ^ 2) + (t ^ 3 / 6) • B ^ 3) +
      bchProdQuarticRem A B t := by
    dsimp only [bchProdQuarticRem]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add]
    have hp2 : t * t = t ^ 2 := by ring
    have hp3_1 : t * (t ^ 2 / 2) = t ^ 3 / 2 := by ring
    have hp3_2 : t ^ 2 / 2 * t = t ^ 3 / 2 := by ring
    have hp4_1 : t * (t ^ 3 / 6) = t ^ 4 * (1 / 6) := by ring
    have hp4_2 : t ^ 2 / 2 * (t ^ 2 / 2) = t ^ 4 * (1 / 4) := by ring
    have hp4_3 : t ^ 3 / 6 * t = t ^ 4 * (1 / 6) := by ring
    have hp5_1 : t ^ 2 / 2 * (t ^ 3 / 6) = t ^ 5 * (1 / 12) := by ring
    have hp5_2 : t ^ 3 / 6 * (t ^ 2 / 2) = t ^ 5 * (1 / 12) := by ring
    have hp6 : t ^ 3 / 6 * (t ^ 3 / 6) = t ^ 6 * (1 / 36) := by ring
    rw [hp2, hp3_1, hp3_2, hp4_1, hp4_2, hp4_3, hp5_1, hp5_2, hp6]
    abel
  rw [h1]
  congr 1
  have hsq : (A + B) ^ 2 = A * A + A * B + B * A + B * B := by
    simp only [sq, add_mul, mul_add]; abel
  have hcube : (A + B) ^ 3 =
      A * (A * A) + A * (A * B) + A * (B * A) + A * (B * B) +
        B * (A * A) + B * (A * B) + B * (B * A) + B * (B * B) := by
    simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_assoc]; abel
  have ha3 : A ^ 3 = A * (A * A) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hb3 : B ^ 3 = B * (B * B) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have ha2b : A ^ 2 * B = A * (A * B) := by simp only [sq, mul_assoc]
  have hab2 : A * B ^ 2 = A * (B * B) := by simp only [sq]
  have hcomm_quad : (A * B - B * A) + (A + B) ^ 2 = A ^ 2 + (A * B + A * B) + B ^ 2 := by
    rw [hsq, sq, sq]; abel
  have hcomm_cub1 : (A + B) * (A * B - B * A) + (A * B - B * A) * (A + B) =
      A * (A * B) + A * (B * B) - B * (A * A) - B * (B * A) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc]; abel
  have hcomm_cub2 : (A * (A * B - B * A) - (A * B - B * A) * A) +
      (B * (B * A - A * B) - (B * A - A * B) * B) =
      A * (A * B) - (A * (B * A) + A * (B * A)) + B * (A * A) +
        B * (B * A) - (B * (A * B) + B * (A * B)) + A * (B * B) := by
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  rw [hcomm_quad, hcube, hcomm_cub1, hcomm_cub2, ha3, hb3, ha2b, hab2]
  simp only [smul_add, smul_smul, sub_eq_add_neg]
  module

/-- **Repaired cubic Baker--Campbell--Hausdorff expansion for `exp (t • A) * exp (t • B)`**:
for any $T \ge 0$, there exists $C \ge 0$ such that for all $|t| \le T$,
$\|\exp(t A)\exp(t B) - (1 + t(A + B) + \frac{t^2}{2}([A, B] + (A + B)^2) +
\frac{t^3}{6}(A + B)^3 + \frac{t^3}{4}((A + B)[A, B] + [A, B](A + B)) +
\frac{t^3}{12}([A, [A, B]] + [B, [B, A]]))\| \le C |t|^4$. -/
theorem norm_exp_smul_mul_sub_bch_le [CompleteSpace 𝔸] (A B : 𝔸) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
        (1 + t • (A + B) + (t ^ 2 / 2) • (algComm A B + (A + B) ^ 2) +
          (t ^ 3 / 6) • (A + B) ^ 3 +
          (t ^ 3 / 4) • ((A + B) * algComm A B + algComm A B * (A + B)) +
          t ^ 3 • bchCubicCoeff A B)‖ ≤ C * |t| ^ 4 := by
  let MA : ℝ := (‖(1 : 𝔸)‖ + T * ‖A‖ + (T ^ 2 / 2) * ‖A ^ 2‖ + (T ^ 3 / 6) * ‖A ^ 3‖) *
    ((‖B‖ ^ 4 / 24) * Real.exp (‖B‖ * T))
  let MB : ℝ := ((‖A‖ ^ 4 / 24) * Real.exp (‖A‖ * T)) *
    (max ‖(1 : 𝔸)‖ 1 * Real.exp (‖B‖ * T))
  let MQ : ℝ := (1 / 6 : ℝ) * (‖A ^ 3 * B‖ + ‖A * B ^ 3‖) + (1 / 4 : ℝ) * ‖A ^ 2 * B ^ 2‖ +
    T * ((1 / 12 : ℝ) * (‖A ^ 3 * B ^ 2‖ + ‖A ^ 2 * B ^ 3‖)) +
    T ^ 2 * ((1 / 36 : ℝ) * ‖A ^ 3 * B ^ 3‖)
  refine ⟨MA + MB + MQ, by positivity, fun t ht ↦ ?_⟩
  let PA := expCubicTrunc t A
  let PB := expCubicTrunc t B
  let RA := NormedSpace.exp (t • A) - PA
  let RB := NormedSpace.exp (t • B) - PB
  have hprod : NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - PA * PB =
      PA * RB + RA * NormedSpace.exp (t • B) := by
    dsimp only [RA, RB]
    simp only [mul_sub, sub_mul]
    abel
  have hPA : ‖PA‖ ≤ ‖(1 : 𝔸)‖ + T * ‖A‖ + (T ^ 2 / 2) * ‖A ^ 2‖ + (T ^ 3 / 6) * ‖A ^ 3‖ :=
    norm_expCubicTrunc_le A hT ht
  have hRB : ‖RB‖ ≤ ((‖B‖ ^ 4 / 24) * Real.exp (‖B‖ * T)) * |t| ^ 4 := by
    calc ‖RB‖ ≤ (‖B‖ ^ 4 / 24) * |t| ^ 4 * Real.exp (‖B‖ * |t|) :=
          norm_exp_smul_sub_expCubicTrunc_le B t
      _ ≤ (‖B‖ ^ 4 / 24) * |t| ^ 4 * Real.exp (‖B‖ * T) := by gcongr
      _ = ((‖B‖ ^ 4 / 24) * Real.exp (‖B‖ * T)) * |t| ^ 4 := by ring
  have hRA : ‖RA‖ ≤ ((‖A‖ ^ 4 / 24) * Real.exp (‖A‖ * T)) * |t| ^ 4 := by
    calc ‖RA‖ ≤ (‖A‖ ^ 4 / 24) * |t| ^ 4 * Real.exp (‖A‖ * |t|) :=
          norm_exp_smul_sub_expCubicTrunc_le A t
      _ ≤ (‖A‖ ^ 4 / 24) * |t| ^ 4 * Real.exp (‖A‖ * T) := by gcongr
      _ = ((‖A‖ ^ 4 / 24) * Real.exp (‖A‖ * T)) * |t| ^ 4 := by ring
  have hexpB : ‖NormedSpace.exp (t • B)‖ ≤ max ‖(1 : 𝔸)‖ 1 * Real.exp (‖B‖ * T) := by
    refine (norm_exp_smul_alg_le B t).trans ?_
    gcongr
  have hPARB : ‖PA * RB‖ ≤ MA * |t| ^ 4 := by
    calc ‖PA * RB‖ ≤ ‖PA‖ * ‖RB‖ := norm_mul_le _ _
      _ ≤ (‖(1 : 𝔸)‖ + T * ‖A‖ + (T ^ 2 / 2) * ‖A ^ 2‖ + (T ^ 3 / 6) * ‖A ^ 3‖) *
            (((‖B‖ ^ 4 / 24) * Real.exp (‖B‖ * T)) * |t| ^ 4) :=
          mul_le_mul hPA hRB (norm_nonneg _) (by positivity)
      _ = MA * |t| ^ 4 := by dsimp only [MA]; ring
  have hRAexpB : ‖RA * NormedSpace.exp (t • B)‖ ≤ MB * |t| ^ 4 := by
    calc ‖RA * NormedSpace.exp (t • B)‖ ≤ ‖RA‖ * ‖NormedSpace.exp (t • B)‖ := norm_mul_le _ _
      _ ≤ (((‖A‖ ^ 4 / 24) * Real.exp (‖A‖ * T)) * |t| ^ 4) *
            (max ‖(1 : 𝔸)‖ 1 * Real.exp (‖B‖ * T)) :=
          mul_le_mul hRA hexpB (norm_nonneg _) (by positivity)
      _ = MB * |t| ^ 4 := by dsimp only [MB]; ring
  have htrunc := expCubicTrunc_mul_eq A B t
  have hrewrite :
      NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
        (1 + t • (A + B) + (t ^ 2 / 2) • (algComm A B + (A + B) ^ 2) +
          (t ^ 3 / 6) • (A + B) ^ 3 +
          (t ^ 3 / 4) • ((A + B) * algComm A B + algComm A B * (A + B)) +
          t ^ 3 • bchCubicCoeff A B) =
      (PA * RB + RA * NormedSpace.exp (t • B)) + bchProdQuarticRem A B t := by
    have hdiff_trunc : PA * PB -
        (1 + t • (A + B) + (t ^ 2 / 2) • (algComm A B + (A + B) ^ 2) +
          (t ^ 3 / 6) • (A + B) ^ 3 +
          (t ^ 3 / 4) • ((A + B) * algComm A B + algComm A B * (A + B)) +
          t ^ 3 • bchCubicCoeff A B) = bchProdQuarticRem A B t := by
      dsimp only [PA, PB]
      rw [htrunc, add_sub_cancel_left]
    calc NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
          (1 + t • (A + B) + (t ^ 2 / 2) • (algComm A B + (A + B) ^ 2) +
            (t ^ 3 / 6) • (A + B) ^ 3 +
            (t ^ 3 / 4) • ((A + B) * algComm A B + algComm A B * (A + B)) +
            t ^ 3 • bchCubicCoeff A B)
        = (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - PA * PB) +
            (PA * PB - (1 + t • (A + B) + (t ^ 2 / 2) • (algComm A B + (A + B) ^ 2) +
              (t ^ 3 / 6) • (A + B) ^ 3 +
              (t ^ 3 / 4) • ((A + B) * algComm A B + algComm A B * (A + B)) +
              t ^ 3 • bchCubicCoeff A B)) := by abel
      _ = (PA * RB + RA * NormedSpace.exp (t • B)) + bchProdQuarticRem A B t := by
          rw [hprod, hdiff_trunc]
  rw [hrewrite]
  have htri1 := norm_add_le (PA * RB) (RA * NormedSpace.exp (t • B))
  have htri2 := norm_add_le (PA * RB + RA * NormedSpace.exp (t • B)) (bchProdQuarticRem A B t)
  have hq : ‖bchProdQuarticRem A B t‖ ≤ MQ * |t| ^ 4 := norm_bchProdQuarticRem_le A B hT ht
  linarith

private lemma isBigO_pow_of_norm_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {k : ℕ}
    {C : ℝ} (hC : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ C * |t| ^ k) :
    f =O[𝓝 0] fun t : ℝ ↦ t ^ k := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [norm_pow, Real.norm_eq_abs]
  exact hC t ht.le

/-- Asymptotic $O(t^4)$ form of the repaired cubic BCH expansion for
`NormedSpace.exp (t • A) * NormedSpace.exp (t • B)`. -/
theorem isBigO_exp_smul_mul_sub_bch [CompleteSpace 𝔸] (A B : 𝔸) :
    (fun t : ℝ ↦ NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
      (1 + t • (A + B) + (t ^ 2 / 2) • (algComm A B + (A + B) ^ 2) +
        (t ^ 3 / 6) • (A + B) ^ 3 +
        (t ^ 3 / 4) • ((A + B) * algComm A B + algComm A B * (A + B)) +
        t ^ 3 • bchCubicCoeff A B)) =O[𝓝 0] fun t : ℝ ↦ t ^ 4 := by
  obtain ⟨C, _, hC⟩ := norm_exp_smul_mul_sub_bch_le A B zero_le_one
  exact isBigO_pow_of_norm_le hC

/-- **Repaired symmetrized cubic Baker--Campbell--Hausdorff expansion**:
for any $T \ge 0$, there exists $C \ge 0$ such that for all $|t| \le T$,
$\|\frac{1}{2}(\exp(t A)\exp(t B) + \exp(t B)\exp(t A)) -
(1 + t(A + B) + \frac{t^2}{2}(A + B)^2 + \frac{t^3}{6}(A + B)^3 +
\frac{t^3}{12}([A, [A, B]] + [B, [B, A]]))\| \le C |t|^4$. -/
theorem norm_symm_exp_smul_sub_bch_le [CompleteSpace 𝔸] (A B : 𝔸) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      ‖(1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
          NormedSpace.exp (t • B) * NormedSpace.exp (t • A)) -
        (expCubicTrunc t (A + B) + t ^ 3 • bchCubicCoeff A B)‖ ≤ C * |t| ^ 4 := by
  obtain ⟨C₁, hC₁, h1⟩ := norm_exp_smul_mul_sub_bch_le A B hT
  obtain ⟨C₂, hC₂, h2⟩ := norm_exp_smul_mul_sub_bch_le B A hT
  refine ⟨(1 / 2 : ℝ) * (C₁ + C₂), by positivity, fun t ht ↦ ?_⟩
  have hba_add : B + A = A + B := add_comm B A
  have hba_coeff : bchCubicCoeff B A = bchCubicCoeff A B := by
    simp only [bchCubicCoeff_def, add_comm]
  have havg :
      (1 / 2 : ℝ) • ((1 + t • (A + B) + (t ^ 2 / 2) • (algComm A B + (A + B) ^ 2) +
          (t ^ 3 / 6) • (A + B) ^ 3 +
          (t ^ 3 / 4) • ((A + B) * algComm A B + algComm A B * (A + B)) +
          t ^ 3 • bchCubicCoeff A B) +
        (1 + t • (B + A) + (t ^ 2 / 2) • (algComm B A + (B + A) ^ 2) +
          (t ^ 3 / 6) • (B + A) ^ 3 +
          (t ^ 3 / 4) • ((B + A) * algComm B A + algComm B A * (B + A)) +
          t ^ 3 • bchCubicCoeff B A)) =
      expCubicTrunc t (A + B) + t ^ 3 • bchCubicCoeff A B := by
    rw [hba_add, hba_coeff, algComm_swap]
    dsimp only [expCubicTrunc]
    simp only [mul_neg, neg_mul, smul_add, smul_neg, smul_smul]
    module
  have hdiff :
      (1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
          NormedSpace.exp (t • B) * NormedSpace.exp (t • A)) -
        (expCubicTrunc t (A + B) + t ^ 3 • bchCubicCoeff A B) =
      (1 / 2 : ℝ) • ((NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
          (1 + t • (A + B) + (t ^ 2 / 2) • (algComm A B + (A + B) ^ 2) +
            (t ^ 3 / 6) • (A + B) ^ 3 +
            (t ^ 3 / 4) • ((A + B) * algComm A B + algComm A B * (A + B)) +
            t ^ 3 • bchCubicCoeff A B)) +
        (NormedSpace.exp (t • B) * NormedSpace.exp (t • A) -
          (1 + t • (B + A) + (t ^ 2 / 2) • (algComm B A + (B + A) ^ 2) +
            (t ^ 3 / 6) • (B + A) ^ 3 +
            (t ^ 3 / 4) • ((B + A) * algComm B A + algComm B A * (B + A)) +
            t ^ 3 • bchCubicCoeff B A))) := by
    rw [← havg, ← smul_sub]
    congr 1
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * ‖_ + _‖
      ≤ (1 / 2 : ℝ) * (‖_‖ + ‖_‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (C₁ * |t| ^ 4 + C₂ * |t| ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add (h1 t ht) (h2 t ht)) (by norm_num)
    _ = ((1 / 2 : ℝ) * (C₁ + C₂)) * |t| ^ 4 := by ring

/-- Asymptotic $O(t^4)$ form of the repaired symmetrized cubic BCH expansion. -/
theorem isBigO_symm_exp_smul_sub_bch [CompleteSpace 𝔸] (A B : 𝔸) :
    (fun t : ℝ ↦ (1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
        NormedSpace.exp (t • B) * NormedSpace.exp (t • A)) -
      (expCubicTrunc t (A + B) + t ^ 3 • bchCubicCoeff A B)) =O[𝓝 0] fun t : ℝ ↦ t ^ 4 := by
  obtain ⟨C, _, hC⟩ := norm_symm_exp_smul_sub_bch_le A B zero_le_one
  exact isBigO_pow_of_norm_le hC

/-- **Symmetric operator-exponential splitting error bound**:
for any $T \ge 0$, there exists $C \ge 0$ such that for all $|t| \le T$,
$\|\exp(t(A + B)) - \frac{1}{2}(\exp(t A)\exp(t B) + \exp(t B)\exp(t A))\| \le C |t|^3$. -/
theorem norm_exp_smul_add_sub_symm_le [CompleteSpace 𝔸] (A B : 𝔸) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      ‖NormedSpace.exp (t • (A + B)) -
        (1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
          NormedSpace.exp (t • B) * NormedSpace.exp (t • A))‖ ≤ C * |t| ^ 3 := by
  obtain ⟨C_sym, hC_sym, hsym⟩ := norm_symm_exp_smul_sub_bch_le A B hT
  let C_exp : ℝ := (‖A + B‖ ^ 4 / 24) * Real.exp (‖A + B‖ * T)
  refine ⟨C_exp * T + C_sym * T + ‖bchCubicCoeff A B‖, by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have h4 : |t| ^ 4 ≤ T * |t| ^ 3 := by
    calc |t| ^ 4 = |t| * |t| ^ 3 := by ring
      _ ≤ T * |t| ^ 3 := mul_le_mul_of_nonneg_right ht (by positivity)
  have hexp : ‖NormedSpace.exp (t • (A + B)) - expCubicTrunc t (A + B)‖ ≤ C_exp * |t| ^ 4 := by
    calc ‖NormedSpace.exp (t • (A + B)) - expCubicTrunc t (A + B)‖
        ≤ (‖A + B‖ ^ 4 / 24) * |t| ^ 4 * Real.exp (‖A + B‖ * |t|) :=
          norm_exp_smul_sub_expCubicTrunc_le (A + B) t
      _ ≤ (‖A + B‖ ^ 4 / 24) * |t| ^ 4 * Real.exp (‖A + B‖ * T) := by gcongr
      _ = C_exp * |t| ^ 4 := by dsimp only [C_exp]; ring
  have hdecomp :
      NormedSpace.exp (t • (A + B)) -
        (1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
          NormedSpace.exp (t • B) * NormedSpace.exp (t • A)) =
      (NormedSpace.exp (t • (A + B)) - expCubicTrunc t (A + B)) -
        ((1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
          NormedSpace.exp (t • B) * NormedSpace.exp (t • A)) -
          (expCubicTrunc t (A + B) + t ^ 3 • bchCubicCoeff A B)) -
        t ^ 3 • bchCubicCoeff A B := by abel
  rw [hdecomp]
  have hcub : ‖t ^ 3 • bchCubicCoeff A B‖ = ‖bchCubicCoeff A B‖ * |t| ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
  have htri1 := norm_sub_le (NormedSpace.exp (t • (A + B)) - expCubicTrunc t (A + B))
    ((1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
      NormedSpace.exp (t • B) * NormedSpace.exp (t • A)) -
      (expCubicTrunc t (A + B) + t ^ 3 • bchCubicCoeff A B))
  have htri2 := norm_sub_le ((NormedSpace.exp (t • (A + B)) - expCubicTrunc t (A + B)) -
    ((1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
      NormedSpace.exp (t • B) * NormedSpace.exp (t • A)) -
      (expCubicTrunc t (A + B) + t ^ 3 • bchCubicCoeff A B))) (t ^ 3 • bchCubicCoeff A B)
  have hsym_t := hsym t ht
  calc ‖_ - t ^ 3 • bchCubicCoeff A B‖
      ≤ C_exp * |t| ^ 4 + C_sym * |t| ^ 4 + ‖bchCubicCoeff A B‖ * |t| ^ 3 := by linarith
    _ ≤ C_exp * (T * |t| ^ 3) + C_sym * (T * |t| ^ 3) + ‖bchCubicCoeff A B‖ * |t| ^ 3 := by
        gcongr
    _ = (C_exp * T + C_sym * T + ‖bchCubicCoeff A B‖) * |t| ^ 3 := by ring

/-- Asymptotic $O(t^3)$ form of the symmetric operator-exponential splitting error. -/
theorem isBigO_exp_smul_add_sub_symm [CompleteSpace 𝔸] (A B : 𝔸) :
    (fun t : ℝ ↦ NormedSpace.exp (t • (A + B)) -
      (1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
        NormedSpace.exp (t • B) * NormedSpace.exp (t • A))) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
  obtain ⟨C, _, hC⟩ := norm_exp_smul_add_sub_symm_le A B zero_le_one
  exact isBigO_pow_of_norm_le hC

/-- Bounded-linear-operator specialization of `norm_exp_smul_add_sub_symm_le` using composition.
-/
theorem norm_exp_smul_add_sub_symm_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A B : E →L[ℝ] E) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      ‖NormedSpace.exp (t • (A + B)) -
        (1 / 2 : ℝ) • ((NormedSpace.exp (t • A)).comp (NormedSpace.exp (t • B)) +
          (NormedSpace.exp (t • B)).comp (NormedSpace.exp (t • A)))‖ ≤ C * |t| ^ 3 :=
  norm_exp_smul_add_sub_symm_le A B hT

/-- Bounded-linear-operator asymptotic $O(t^3)$ symmetric splitting bound. -/
theorem isBigO_exp_smul_add_sub_symm_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A B : E →L[ℝ] E) :
    (fun t : ℝ ↦ NormedSpace.exp (t • (A + B)) -
      (1 / 2 : ℝ) • ((NormedSpace.exp (t • A)).comp (NormedSpace.exp (t • B)) +
        (NormedSpace.exp (t • B)).comp (NormedSpace.exp (t • A)))) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 :=
  isBigO_exp_smul_add_sub_symm A B

/-! #### Source Erratum 3b Counterexamples (`1 / 12` vs `1 / 48` BCH Cubic Coefficient) -/

private noncomputable def shiftUpCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  { lin with cont := lin.continuous_of_finiteDimensional }

private noncomputable def shiftDownCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![0, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  { lin with cont := lin.continuous_of_finiteDimensional }

private lemma shiftUpCLM_sq : shiftUpCLM ^ 2 = 0 := by
  rw [sq]; ext x i; fin_cases i <;> simp [shiftUpCLM]

private lemma shiftDownCLM_sq : shiftDownCLM ^ 2 = 0 := by
  rw [sq]; ext x i; fin_cases i <;> simp [shiftDownCLM]

private lemma exp_smul_of_sq_zero [CompleteSpace 𝔸] {X : 𝔸} (hX : X ^ 2 = 0) (t : ℝ) :
    NormedSpace.exp (t • X) = 1 + t • X := by
  have hpow : ∀ k : ℕ, 2 ≤ k → (t ^ k / (k ! : ℝ)) • X ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add X 2 m, hX, zero_mul, smul_zero]
  have hf := hasSum_exp_smul_alg X t
  have hfin : HasSum (fun k : ℕ ↦ (t ^ k / (k ! : ℝ)) • X ^ k)
      (∑ k ∈ Finset.range 2, (t ^ k / (k ! : ℝ)) • X ^ k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦
      hpow k (by simp only [Finset.mem_range] at hk; omega)
  rw [hf.unique hfin]
  simp [Finset.sum_range_succ, Nat.factorial]

/-- **Erratum counterexample (bounded linear operators)**: on `EuclideanSpace ℝ (Fin 2)`, the
nilpotent operators $A(x_0, x_1) = (x_1, 0)$ and $B(x_0, x_1) = (0, x_0)$ satisfy
$\frac{1}{2}(e^{t A} e^{t B} + e^{t B} e^{t A}) - \left(1 + t(A + B) + \frac{t^2}{2}(A + B)^2 +
\frac{t^3}{6}(A + B)^3\right) = \frac{t^3}{12}([A, [A, B]] + [B, [B, A]])$ identically for all
$t \in \mathbb{R}$, whereas at $t = 1$ the paper's $\frac{t^3}{48}$ coefficient gives a distinct
operator. -/
theorem erratum_bch_cubic_coeff_ne_stated :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ t : ℝ,
        (1 / 2 : ℝ) • (NormedSpace.exp (t • A) * NormedSpace.exp (t • B) +
          NormedSpace.exp (t • B) * NormedSpace.exp (t • A)) -
          expCubicTrunc t (A + B) = t ^ 3 • bchCubicCoeff A B) ∧
      ((1 / 2 : ℝ) • (NormedSpace.exp ((1 : ℝ) • A) * NormedSpace.exp ((1 : ℝ) • B) +
          NormedSpace.exp ((1 : ℝ) • B) * NormedSpace.exp ((1 : ℝ) • A)) -
          expCubicTrunc 1 (A + B) ≠ (1 : ℝ) ^ 3 • bchCubicCoeff_stated A B) := by
  have hnested : algComm shiftUpCLM (algComm shiftUpCLM shiftDownCLM) +
      algComm shiftDownCLM (algComm shiftDownCLM shiftUpCLM) =
      (-2 : ℝ) • (shiftUpCLM + shiftDownCLM) := by
    ext x i; fin_cases i <;> simp [algComm, shiftUpCLM, shiftDownCLM] <;> ring
  have hexact : ∀ t : ℝ,
      (1 / 2 : ℝ) • (NormedSpace.exp (t • shiftUpCLM) * NormedSpace.exp (t • shiftDownCLM) +
        NormedSpace.exp (t • shiftDownCLM) * NormedSpace.exp (t • shiftUpCLM)) -
        expCubicTrunc t (shiftUpCLM + shiftDownCLM) =
      t ^ 3 • bchCubicCoeff shiftUpCLM shiftDownCLM := fun t ↦ by
    have hA : NormedSpace.exp (t • shiftUpCLM) = 1 + t • shiftUpCLM :=
      exp_smul_of_sq_zero shiftUpCLM_sq t
    have hB : NormedSpace.exp (t • shiftDownCLM) = 1 + t • shiftDownCLM :=
      exp_smul_of_sq_zero shiftDownCLM_sq t
    have hAB_BA : shiftUpCLM * shiftDownCLM + shiftDownCLM * shiftUpCLM = 1 := by
      ext x i; fin_cases i <;> simp [shiftUpCLM, shiftDownCLM]
    have hsum_sq : (shiftUpCLM + shiftDownCLM) ^ 2 = 1 := by
      rw [sq, add_mul, mul_add, mul_add]
      have ha2 : shiftUpCLM * shiftUpCLM = 0 := by simpa [sq] using shiftUpCLM_sq
      have hb2 : shiftDownCLM * shiftDownCLM = 0 := by simpa [sq] using shiftDownCLM_sq
      rw [ha2, hb2, zero_add, add_zero, hAB_BA]
    have hsum_cube : (shiftUpCLM + shiftDownCLM) ^ 3 = shiftUpCLM + shiftDownCLM := by
      rw [pow_succ, hsum_sq, one_mul]
    rw [hA, hB]
    have hlhs :
        (1 / 2 : ℝ) • ((1 + t • shiftUpCLM) * (1 + t • shiftDownCLM) +
          (1 + t • shiftDownCLM) * (1 + t • shiftUpCLM)) =
        1 + t • (shiftUpCLM + shiftDownCLM) + (t ^ 2 / 2) • (1 : _ →L[ℝ] _) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_add]
      have hmid :
          (1 / 2 * (t * t)) • (shiftUpCLM * shiftDownCLM) +
            (1 / 2 * (t * t)) • (shiftDownCLM * shiftUpCLM) =
          (t ^ 2 / 2) • (1 : _ →L[ℝ] _) := by
        rw [← smul_add, hAB_BA]
        congr 1
        ring
      have hsum_eq :
          (1 / 2 : ℝ) • 1 + (1 / 2 * t) • shiftUpCLM +
            ((1 / 2 * t) • shiftDownCLM + (1 / 2 * (t * t)) • (shiftUpCLM * shiftDownCLM)) +
          ((1 / 2 : ℝ) • 1 + (1 / 2 * t) • shiftDownCLM +
            ((1 / 2 * t) • shiftUpCLM + (1 / 2 * (t * t)) • (shiftDownCLM * shiftUpCLM))) =
          ((1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • 1) +
            ((1 / 2 * t) • shiftUpCLM + (1 / 2 * t) • shiftUpCLM) +
            ((1 / 2 * t) • shiftDownCLM + (1 / 2 * t) • shiftDownCLM) +
            ((1 / 2 * (t * t)) • (shiftUpCLM * shiftDownCLM) +
              (1 / 2 * (t * t)) • (shiftDownCLM * shiftUpCLM)) := by abel
      rw [hsum_eq, hmid]
      module
    rw [hlhs, expCubicTrunc_def, hsum_sq, hsum_cube, bchCubicCoeff_def, hnested, smul_smul]
    module
  refine ⟨shiftUpCLM, shiftDownCLM, hexact, fun heq ↦ ?_⟩
  rw [hexact 1] at heq
  have h1 := congrArg (fun T ↦ T (EuclideanSpace.single 1 1) 0) heq
  simp only [one_pow, bchCubicCoeff_def, bchCubicCoeff_stated_def, hnested,
    smul_smul, one_mul] at h1
  change ((1 / 12 : ℝ) * -2) * (shiftUpCLM (EuclideanSpace.single 1 1) 0 +
      shiftDownCLM (EuclideanSpace.single 1 1) 0) =
    ((1 / 48 : ℝ) * -2) * (shiftUpCLM (EuclideanSpace.single 1 1) 0 +
      shiftDownCLM (EuclideanSpace.single 1 1) 0) at h1
  simp only [shiftUpCLM, shiftDownCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
    Matrix.cons_val_zero] at h1
  norm_num at h1

private noncomputable def erratumSplitG (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, 0]

private noncomputable def erratumSplitH (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, x 0]

private lemma erratumSplitG_contDiff : ContDiff ℝ ⊤ erratumSplitG :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp <| by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    · exact contDiff_const

private lemma erratumSplitH_contDiff : ContDiff ℝ ⊤ erratumSplitH :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp <| by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff

private lemma erratumSplitG_lipschitz : LipschitzWith 1 erratumSplitG := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖erratumSplitG x - erratumSplitG y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, erratumSplitG,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 - y 0)]
  nlinarith [norm_nonneg (erratumSplitG x - erratumSplitG y), norm_nonneg (x - y)]

private lemma erratumSplitH_lipschitz : LipschitzWith 1 erratumSplitH := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖erratumSplitH x - erratumSplitH y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, erratumSplitH,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 1 - y 1)]
  nlinarith [norm_nonneg (erratumSplitH x - erratumSplitH y), norm_nonneg (x - y)]

private lemma flow_erratumSplitG (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.flowOfLipschitz erratumSplitG erratumSplitG_lipschitz t x =
      WithLp.toLp 2 ![x 0 + t * x 1, x 1] := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![x 0 + s * x 1, x 1]
  have hγ : ∀ s : ℝ, HasDerivAt γ (erratumSplitG (γ s)) s := fun s ↦ by
    have h0 : HasDerivAt (fun r : ℝ ↦ x 0 + r * x 1) (x 1) s := by
      simpa using ((hasDerivAt_id s).mul_const (x 1)).const_add (x 0)
    have h1 : HasDerivAt (fun _ : ℝ ↦ x 1) 0 s := hasDerivAt_const s (x 1)
    have hpi : HasDerivAt (fun r : ℝ ↦ ![x 0 + r * x 1, x 1]) ![x 1, 0] s := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt).comp_hasDerivAt s hpi
  have heq := TauCeti.eq_flowOfLipschitz erratumSplitG_lipschitz hγ t
  have h0 : γ 0 = x := by ext i; fin_cases i <;> simp [γ]
  rw [h0] at heq
  exact heq.symm

private lemma flow_erratumSplitH (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.flowOfLipschitz erratumSplitH erratumSplitH_lipschitz t x =
      WithLp.toLp 2 ![x 0, x 1 + t * x 0] := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![x 0, x 1 + s * x 0]
  have hγ : ∀ s : ℝ, HasDerivAt γ (erratumSplitH (γ s)) s := fun s ↦ by
    have h0 : HasDerivAt (fun _ : ℝ ↦ x 0) 0 s := hasDerivAt_const s (x 0)
    have h1 : HasDerivAt (fun r : ℝ ↦ x 1 + r * x 0) (x 0) s := by
      simpa using ((hasDerivAt_id s).mul_const (x 0)).const_add (x 1)
    have hpi : HasDerivAt (fun r : ℝ ↦ ![x 0, x 1 + r * x 0]) ![0, x 0] s := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt).comp_hasDerivAt s hpi
  have heq := TauCeti.eq_flowOfLipschitz erratumSplitH_lipschitz hγ t
  have h0 : γ 0 = x := by ext i; fin_cases i <;> simp [γ]
  rw [h0] at heq
  exact heq.symm

private lemma erratumSplitG_isDivFree : IsDivFree erratumSplitG := by
  refine ⟨erratumSplitG_contDiff.differentiable (by norm_num), fun y ↦ ?_⟩
  rw [vecDiv_def, Fin.sum_univ_two]
  have h0 : coordDeriv 0 (fun z ↦ erratumSplitG z 0) y = 0 := by
    have : (fun z ↦ erratumSplitG z 0) = fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 := rfl
    rw [this, coordDeriv_coord]; simp
  have h1 : coordDeriv 1 (fun z ↦ erratumSplitG z 1) y = 0 := by
    have : (fun z ↦ erratumSplitG z 1) = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := rfl
    rw [this, coordDeriv_const]
  rw [h0, h1, add_zero]

private lemma erratumSplitH_isDivFree : IsDivFree erratumSplitH := by
  refine ⟨erratumSplitH_contDiff.differentiable (by norm_num), fun y ↦ ?_⟩
  rw [vecDiv_def, Fin.sum_univ_two]
  have h0 : coordDeriv 0 (fun z ↦ erratumSplitH z 0) y = 0 := by
    have : (fun z ↦ erratumSplitH z 0) = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := rfl
    rw [this, coordDeriv_const]
  have h1 : coordDeriv 1 (fun z ↦ erratumSplitH z 1) y = 0 := by
    have : (fun z ↦ erratumSplitH z 1) = fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 := rfl
    rw [this, coordDeriv_coord]; simp
  rw [h0, h1, add_zero]

private lemma lieBracket_erratumSplitG_erratumSplitH :
    VectorField.lieBracket ℝ erratumSplitG erratumSplitH =
      fun y ↦ WithLp.toLp 2 ![-y 0, y 1] := by
  have hg_d := erratumSplitG_contDiff.differentiable (by norm_num)
  have hh_d := erratumSplitH_contDiff.differentiable (by norm_num)
  have hg0 : (fun z ↦ erratumSplitG z 0) = fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 := rfl
  have hg1 : (fun z ↦ erratumSplitG z 1) = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := rfl
  have hh0 : (fun z ↦ erratumSplitH z 0) = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := rfl
  have hh1 : (fun z ↦ erratumSplitH z 1) = fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 := rfl
  ext y j; fin_cases j
  · change VectorField.lieBracket ℝ erratumSplitG erratumSplitH y 0 = -y 0
    rw [lieBracket_apply_coord (hg_d y) (hh_d y) 0, Fin.sum_univ_two, hh0, hg0]
    simp only [Fin.isValue, coordDeriv_const, coordDeriv_coord, ↓reduceIte, zero_ne_one]
    simp [erratumSplitG, erratumSplitH]
  · change VectorField.lieBracket ℝ erratumSplitG erratumSplitH y 1 = y 1
    rw [lieBracket_apply_coord (hg_d y) (hh_d y) 1, Fin.sum_univ_two, hh1, hg1]
    simp only [Fin.isValue, coordDeriv_coord, ↓reduceIte, one_ne_zero, coordDeriv_const]
    simp [erratumSplitG, erratumSplitH]

/-- **Erratum counterexample (Koopman operators and generators)**: on `EuclideanSpace ℝ (Fin 2)`,
for the smooth, divergence-free, globally 1-Lipschitz vector fields $g(x) = (x_1, 0)$ and
$h(x) = (0, x_0)$ and observable $\theta(x) = x_0$ at $x = (0, 1)$ and $t = 1$, the cubic
remainder $\frac{1}{2}(\mathcal{K}_g^1 \mathcal{K}_h^1 \theta(x) +
\mathcal{K}_h^1 \mathcal{K}_g^1 \theta(x)) - (\theta(x) + (\mathcal{C}_g + \mathcal{C}_h)\theta(x)
+ \frac{1}{2}(\mathcal{C}_g + \mathcal{C}_h)^2 \theta(x) +
\frac{1}{6}(\mathcal{C}_g + \mathcal{C}_h)^3 \theta(x))$ equals $-\frac{1}{6}$, matching
$\frac{1}{12}([\mathcal{C}_g, [\mathcal{C}_g, \mathcal{C}_h]] +
[\mathcal{C}_h, [\mathcal{C}_h, \mathcal{C}_g]])\theta(x) = -\frac{1}{6}$ and disagreeing with
the paper's $\frac{1}{48}$ coefficient ($-\frac{1}{24}$). -/
theorem erratum_koopman_cubic_coeff_ne_stated :
    ∃ (g h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Kg Kh : ℝ≥0) (hg_lip : LipschitzWith Kg g) (hh_lip : LipschitzWith Kh h)
      (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ⊤ g ∧ ContDiff ℝ ⊤ h ∧ IsDivFree g ∧ IsDivFree h ∧ ContDiff ℝ ⊤ θ ∧
        let Φg := TauCeti.flowOfLipschitz g hg_lip
        let Φh := TauCeti.flowOfLipschitz h hh_lip
        let Csum : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) :=
          koopmanGenerator (g + h)
        let nestedSum :=
          (koopmanGenerator g (koopmanGeneratorCommutator g h θ) x -
            koopmanGeneratorCommutator g h (koopmanGenerator g θ) x) +
          (koopmanGenerator h (koopmanGeneratorCommutator h g θ) x -
            koopmanGeneratorCommutator h g (koopmanGenerator h θ) x)
        let rem :=
          (1 / 2 : ℝ) * (koopmanDensity Φg 1 (koopmanDensity Φh 1 θ) x +
            koopmanDensity Φh 1 (koopmanDensity Φg 1 θ) x) -
          (θ x + Csum θ x + (1 / 2 : ℝ) * Csum (Csum θ) x +
            (1 / 6 : ℝ) * Csum (Csum (Csum θ)) x)
        rem = (1 / 12 : ℝ) * nestedSum ∧
          (1 / 48 : ℝ) * nestedSum = -(1 / 24 : ℝ) ∧
          rem ≠ (1 / 48 : ℝ) * nestedSum := by
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hθ_cd : ContDiff ℝ ⊤ θ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  refine ⟨erratumSplitG, erratumSplitH, 1, 1, erratumSplitG_lipschitz, erratumSplitH_lipschitz,
    θ, x, erratumSplitG_contDiff, erratumSplitH_contDiff,
    erratumSplitG_isDivFree, erratumSplitH_isDivFree, hθ_cd, ?_⟩
  dsimp only
  have hk_gh : koopmanDensity (TauCeti.flowOfLipschitz erratumSplitG erratumSplitG_lipschitz) 1
      (koopmanDensity (TauCeti.flowOfLipschitz erratumSplitH erratumSplitH_lipschitz) 1 θ) x =
      1 := by
    simp only [koopmanDensity_apply, θ, flow_erratumSplitG, flow_erratumSplitH, x]
    norm_num
  have hk_hg : koopmanDensity (TauCeti.flowOfLipschitz erratumSplitH erratumSplitH_lipschitz) 1
      (koopmanDensity (TauCeti.flowOfLipschitz erratumSplitG erratumSplitG_lipschitz) 1 θ) x =
      1 := by
    simp only [koopmanDensity_apply, θ, flow_erratumSplitG, flow_erratumSplitH, x]
    norm_num
  have hCsum_θ : koopmanGenerator (erratumSplitG + erratumSplitH) θ =
      fun y ↦ y 1 := by
    funext y
    rw [koopmanGenerator_sum_field]
    change koopmanGenerator erratumSplitG (fun z ↦ z 0) y +
      koopmanGenerator erratumSplitH (fun z ↦ z 0) y = y 1
    rw [koopmanGenerator_coord, koopmanGenerator_coord]
    simp [erratumSplitG, erratumSplitH]
  have hCsum_y1 : koopmanGenerator (erratumSplitG + erratumSplitH) (fun z ↦ z 1) =
      fun y ↦ y 0 := by
    funext y
    rw [koopmanGenerator_sum_field, koopmanGenerator_coord, koopmanGenerator_coord]
    simp [erratumSplitG, erratumSplitH]
  have hc1 : koopmanGenerator (erratumSplitG + erratumSplitH) θ x = 1 := by
    rw [hCsum_θ]; simp [x]
  have hc2 : koopmanGenerator (erratumSplitG + erratumSplitH)
      (koopmanGenerator (erratumSplitG + erratumSplitH) θ) x = 0 := by
    rw [hCsum_θ, hCsum_y1]; simp [x]
  have hc3 : koopmanGenerator (erratumSplitG + erratumSplitH)
      (koopmanGenerator (erratumSplitG + erratumSplitH)
        (koopmanGenerator (erratumSplitG + erratumSplitH) θ)) x = 1 := by
    rw [hCsum_θ, hCsum_y1]
    change koopmanGenerator (erratumSplitG + erratumSplitH) (fun z ↦ z 0) x = 1
    rw [koopmanGenerator_sum_field, koopmanGenerator_coord, koopmanGenerator_coord]
    simp [erratumSplitG, erratumSplitH, x]
  have hx0 : θ x = 0 := by simp [θ, x]
  have hnested_br : VectorField.lieBracket ℝ (erratumSplitG - erratumSplitH)
      (VectorField.lieBracket ℝ erratumSplitG erratumSplitH) x 0 = -2 := by
    have hgh_d : Differentiable ℝ (erratumSplitG - erratumSplitH) :=
      ((erratumSplitG_contDiff.of_le (by norm_num)).sub
        (erratumSplitH_contDiff.of_le (by norm_num))).differentiable one_ne_zero
    have hw_d := ((erratumSplitG_contDiff.of_le (by norm_num)).lieBracket_vectorField
      (m := 1) (n := 2) (erratumSplitH_contDiff.of_le (by norm_num)) (by norm_num)).differentiable
      one_ne_zero
    rw [lieBracket_apply_coord (hgh_d x) (hw_d x) 0, Fin.sum_univ_two,
      lieBracket_erratumSplitG_erratumSplitH]
    have hw0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-z 0, z 1] 0) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) • z 0 := funext fun z ↦ by simp
    have hd0 : (fun z ↦ (erratumSplitG - erratumSplitH) z 0) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
      funext fun z ↦ by simp [erratumSplitG, erratumSplitH]
    rw [hw0, hd0]
    simp only [coordDeriv_const_smul, coordDeriv_coord, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, erratumSplitG, erratumSplitH, Pi.sub_apply, PiLp.sub_apply, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hnested :
      (koopmanGenerator erratumSplitG (koopmanGeneratorCommutator erratumSplitG erratumSplitH θ) x -
          koopmanGeneratorCommutator erratumSplitG erratumSplitH
            (koopmanGenerator erratumSplitG θ) x) +
        (koopmanGenerator erratumSplitH
            (koopmanGeneratorCommutator erratumSplitH erratumSplitG θ) x -
          koopmanGeneratorCommutator erratumSplitH erratumSplitG
            (koopmanGenerator erratumSplitH θ) x) = -2 := by
    rw [koopmanGenerator_nested_commutator_sum (erratumSplitG_contDiff.of_le (by norm_num))
      (erratumSplitH_contDiff.of_le (by norm_num)) (hθ_cd.of_le (by norm_num)) x]
    change koopmanGenerator
      (VectorField.lieBracket ℝ (erratumSplitG - erratumSplitH)
        (VectorField.lieBracket ℝ erratumSplitG erratumSplitH)) (fun z ↦ z 0) x = -2
    rw [koopmanGenerator_coord, hnested_br]
  rw [hk_gh, hk_hg, hx0, hc1, hc2, hc3, hnested]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Erratum counterexample (nested Perron--Frobenius commutator, Eq. `\eqref{eq:nested}`)**:
on `EuclideanSpace ℝ (Fin 2)`, for the smooth, divergence-free, globally 1-Lipschitz vector
fields $g(x) = (x_1, 0)$ and $h(x) = (0, x_0)$ and Gaussian density
$\rho(x) = \exp(-(x_0^2 + x_1^2))$ at $x = (1, 1)$, we have
$[\mathcal{A}_g, [\mathcal{A}_g, \mathcal{A}_h]]\rho(x) = -4 e^{-2}$, whereas
Eq. `\eqref{eq:nested}` ($([g, [g, h]] \cdot \nabla\rho)(x)$) gives $+4 e^{-2}$. -/
theorem erratum_pfGenerator_nested_commutator_ne_stated :
    ∃ (g h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Kg Kh : ℝ≥0) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      LipschitzWith Kg g ∧ LipschitzWith Kh h ∧
        ContDiff ℝ ⊤ g ∧ ContDiff ℝ ⊤ h ∧ IsDivFree g ∧ IsDivFree h ∧
        ContDiff ℝ ⊤ ρ ∧ MeasureTheory.Integrable ρ MeasureTheory.volume ∧
        pfGenerator g (pfGeneratorCommutator g h ρ) x -
          pfGeneratorCommutator g h (pfGenerator g ρ) x = -4 * Real.exp (-2) ∧
        koopmanGenerator (VectorField.lieBracket ℝ g (VectorField.lieBracket ℝ g h)) ρ x =
          4 * Real.exp (-2) ∧
        pfGenerator g (pfGeneratorCommutator g h ρ) x -
          pfGeneratorCommutator g h (pfGenerator g ρ) x ≠
          koopmanGenerator (VectorField.lieBracket ℝ g (VectorField.lieBracket ℝ g h)) ρ x := by
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.exp (-((y 0) ^ 2 + (y 1) ^ 2))
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hρ_cd : ContDiff ℝ ⊤ ρ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.pow 2)).neg.exp
  have hρ_int : MeasureTheory.Integrable ρ MeasureTheory.volume := by
    have h1 : MeasureTheory.Integrable (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2))
        MeasureTheory.volume :=
      integrable_exp_neg_mul_sq one_pos
    have hpi : MeasureTheory.Integrable
        (fun y : Fin 2 → ℝ ↦ ∏ i : Fin 2, Real.exp (-(1 : ℝ) * (y i) ^ 2))
        MeasureTheory.volume :=
      MeasureTheory.Integrable.fintype_prod (fun _ : Fin 2 ↦ h1)
    have hpi' : MeasureTheory.Integrable
        (fun y : Fin 2 → ℝ ↦ Real.exp (-((y 0) ^ 2 + (y 1) ^ 2))) MeasureTheory.volume := by
      refine hpi.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Fin.prod_univ_two, ← Real.exp_add, neg_mul, one_mul, neg_add]
    exact ((PiLp.volume_preserving_ofLp (Fin 2)).integrable_comp_emb
      (g := fun y : Fin 2 → ℝ ↦ Real.exp (-((y 0) ^ 2 + (y 1) ^ 2)))
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding).mpr hpi'
  refine ⟨erratumSplitG, erratumSplitH, 1, 1, ρ, x,
    erratumSplitG_lipschitz, erratumSplitH_lipschitz,
    erratumSplitG_contDiff, erratumSplitH_contDiff,
    erratumSplitG_isDivFree, erratumSplitH_isDivFree, hρ_cd, hρ_int, ?_⟩
  have hnested_br : VectorField.lieBracket ℝ erratumSplitG
      (VectorField.lieBracket ℝ erratumSplitG erratumSplitH) x =
      WithLp.toLp 2 ![-2, 0] := by
    have hg_d := erratumSplitG_contDiff.differentiable (by norm_num)
    have hw_d := ((erratumSplitG_contDiff.of_le (by norm_num)).lieBracket_vectorField
      (m := 1) (n := 2) (erratumSplitH_contDiff.of_le (by norm_num)) (by norm_num)).differentiable
      one_ne_zero
    have hw0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        VectorField.lieBracket ℝ erratumSplitG erratumSplitH z 0) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) • z 0 :=
      funext fun z ↦ by simp [lieBracket_erratumSplitG_erratumSplitH]
    have hw1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        VectorField.lieBracket ℝ erratumSplitG erratumSplitH z 1) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
      funext fun z ↦ by simp [lieBracket_erratumSplitG_erratumSplitH]
    have hg0 : (fun z ↦ erratumSplitG z 0) = fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 := rfl
    have hg1 : (fun z ↦ erratumSplitG z 1) = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := rfl
    ext j; fin_cases j
    · change VectorField.lieBracket ℝ erratumSplitG
        (VectorField.lieBracket ℝ erratumSplitG erratumSplitH) x 0 = -2
      rw [lieBracket_apply_coord (hg_d x) (hw_d x) 0, Fin.sum_univ_two, hw0, hg0]
      simp only [Fin.isValue, coordDeriv_const_smul, coordDeriv_coord, ↓reduceIte,
        zero_ne_one, lieBracket_erratumSplitG_erratumSplitH, erratumSplitG, x,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · change VectorField.lieBracket ℝ erratumSplitG
        (VectorField.lieBracket ℝ erratumSplitG erratumSplitH) x 1 = 0
      rw [lieBracket_apply_coord (hg_d x) (hw_d x) 1, Fin.sum_univ_two, hw1, hg1]
      simp only [Fin.isValue, coordDeriv_coord, ↓reduceIte, zero_ne_one,
        coordDeriv_const, erratumSplitG, x, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  have hφ_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ -((y 0) ^ 2 + (y 1) ^ 2)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.pow 2)).neg
  have hρ_cd0 : coordDeriv 0 ρ x = -2 * Real.exp (-2) := by
    have hfd := ((hφ_cd.differentiable one_ne_zero x).hasFDerivAt.exp).fderiv
    have hcd : coordDeriv 0 ρ x = Real.exp (-((x 0) ^ 2 + (x 1) ^ 2)) *
        coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ -((y 0) ^ 2 + (y 1) ^ 2)) x := by
      change fderiv ℝ (fun y ↦ Real.exp (-((y 0) ^ 2 + (y 1) ^ 2))) x
        (EuclideanSpace.single 0 1) = _
      rw [hfd]; rfl
    have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2).differentiable one_ne_zero x
    have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.pow 2).differentiable one_ne_zero x
    have hy0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.differentiable one_ne_zero x
    have hy1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.differentiable one_ne_zero x
    have hsq0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) = fun y ↦ y 0 * y 0 :=
      funext fun y ↦ sq (y 0)
    have hsq1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2) = fun y ↦ y 1 * y 1 :=
      funext fun y ↦ sq (y 1)
    rw [hcd, coordDeriv_neg, coordDeriv_add hd0 hd1, hsq0, hsq1, coordDeriv_mul hy0 hy0,
      coordDeriv_mul hy1 hy1, coordDeriv_coord, coordDeriv_coord]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  have hstated : koopmanGenerator
      (VectorField.lieBracket ℝ erratumSplitG
        (VectorField.lieBracket ℝ erratumSplitG erratumSplitH)) ρ x = 4 * Real.exp (-2) := by
    rw [koopmanGenerator_apply, Fin.sum_univ_two, hnested_br, hρ_cd0]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hactual : pfGenerator erratumSplitG
      (pfGeneratorCommutator erratumSplitG erratumSplitH ρ) x -
      pfGeneratorCommutator erratumSplitG erratumSplitH
        (pfGenerator erratumSplitG ρ) x = -4 * Real.exp (-2) := by
    rw [pfGenerator_nested_commutator_of_isDivFree
      (erratumSplitG_contDiff.of_le (by norm_num))
      (erratumSplitH_contDiff.of_le (by norm_num))
      (hρ_cd.of_le (by norm_num))
      erratumSplitG_isDivFree erratumSplitH_isDivFree x, hstated]
    ring
  refine ⟨hactual, hstated, ?_⟩
  rw [hactual, hstated]
  have hexp : (0 : ℝ) < Real.exp (-2) := Real.exp_pos (-2)
  linarith

end BanachAlgebraBCH

end Papers.arxiv_2511_07832
