module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, M. Mursaleen,
   "Neural Network Operator-Based Fractal Approximation: Smoothness Preservation and Convergence
   Analysis", arXiv:2505.06229 (v2), https://arxiv.org/abs/2505.06229. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2505_06229.SigmoidalKernel
public import Papers.arxiv_2505_06229.FractalInterpolation
public import Papers.arxiv_2505_06229.HolderSpace
public import TauCeti.Analysis.Holder.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm

import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-Scaling Read–Bajraktarević Operator on Hölderian Spaces

Formalizes the variable-scaling Read–Bajraktarević operator $T$ from Section 4
(Theorem 4.1, lines 533–581) of Bhat, Khan, and Mursaleen (`arXiv:2505.06229v2`),
lifting the Qian–Yu neural network interpolation operator $S_{n,\rho}$ (denoted $S_{n,\sigma}$
below) to `TauCeti.HolderSpace μ (Set.Icc a b) ℝ`, defining the scaling ratios $M, L, M'$,
constructing $T$ on $\mathcal{H}^{0,\mu}_{f(p_0), f(p_N)}$, and proving one-step supremum and
Hölder seminorm contraction estimates. Iterated contraction $T^{[k]}$ and existence/uniqueness
of the fixed point $f_n^\alpha$ are formalized in `HolderVarRBOpIter.lean`.

## Main declarations

- `Papers.arxiv_2505_06229.nnInterpHolder`,
  `Papers.arxiv_2505_06229.nnInterpHolder_apply`.
- `Papers.arxiv_2505_06229.holderVarScaleSupBound`,
  `Papers.arxiv_2505_06229.holderVarScaleSeminormBound`,
  `Papers.arxiv_2505_06229.holderVarScaleCombinedBound`.
- `Papers.arxiv_2505_06229.holderVarRBOp`,
  `Papers.arxiv_2505_06229.holderVarRBOp_mem`,
  `Papers.arxiv_2505_06229.holderVarRBOp_apply_of_mem`,
  `Papers.arxiv_2505_06229.norm_toBoundedContinuousFunction_varRBOp_sub_le`,
  `Papers.arxiv_2505_06229.holderPaperSeminorm_varRBOp_sub_le`,
  `Papers.arxiv_2505_06229.holderPaperNorm_varRBOp_sub_le`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`, Section 4):
  - Theorem 4.1 (lines 533–581; Eq. (26) line 543, Eq. (27) line 561,
    Eq. (28) line 569, Eq. (29) line 573):
    `Papers.arxiv_2505_06229.holderVarRBOp`,
    `Papers.arxiv_2505_06229.holderVarRBOp_mem`,
    `Papers.arxiv_2505_06229.holderPaperSeminorm_varRBOp_sub_le`,
    `Papers.arxiv_2505_06229.holderPaperNorm_varRBOp_sub_le`.

## Formalization Notes

- In `arXiv:2505.06229v2`, Theorem 4.1 (lines 533–581) treats variable scaling
  functions $\alpha_i \in \mathcal{H}^{0,\mu}([a,b])$, where the product
  $\alpha_i(t)(\phi - \psi)(t)$ has subinterval Hölder seminorm bounded by
  $\|\alpha_i\|_\infty |\phi - \psi|_\mu + |\alpha_i|_\mu \|\phi - \psi\|_\infty$ (rather
  than $\|\alpha_i\|_\infty |\phi - \psi|_\mu$ alone in Eq. (28), line 569),
  cross-subinterval increments introduce a factor of $2$ via node vanishing, and $T$ maps the
  endpoint-interpolating subspace $\mathcal{H}^{0,\mu}_{f(a),f(b)}$ into itself.
- See `Papers/arxiv_2505_06229/README.md` and `Counterexamples.lean` for an explicit
  counterexample on $[0, 1]$ showing the raw one-step seminorm estimate fails without the
  product-rule term.
-/

public section

namespace Papers.arxiv_2505_06229

section HolderVarRBOp

open NumericalAnalysis Dynamics Filter Set
open scoped NNReal Topology BoundedContinuousFunction

private lemma holderWith_real_iff {K μ : ℝ≥0} {g : ℝ → ℝ} :
    HolderWith K μ g ↔ ∀ x y : ℝ, |g x - g y| ≤ (K : ℝ) * |x - y| ^ (μ : ℝ) := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h x y
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hxy
  · rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h x y)

private lemma holderWith_sigmoidalKernel {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : HolderWith Kσ μ σ) : HolderWith (2 * Kσ) μ (sigmoidalKernel m σ) := by
  rw [holderWith_real_iff] at hσ ⊢
  intro x y
  rw [sigmoidalKernel_apply, sigmoidalKernel_apply, NNReal.coe_mul, NNReal.coe_ofNat]
  have h1 : |σ (x + m) - σ (y + m)| ≤ (Kσ : ℝ) * |x - y| ^ (μ : ℝ) := by
    simpa [add_sub_add_right_eq_sub] using hσ (x + m) (y + m)
  have h2 : |σ (x - m) - σ (y - m)| ≤ (Kσ : ℝ) * |x - y| ^ (μ : ℝ) := by
    simpa [sub_sub_sub_cancel_right] using hσ (x - m) (y - m)
  have htri : |(σ (x + m) - σ (x - m)) - (σ (y + m) - σ (y - m))| ≤
      |σ (x + m) - σ (y + m)| + |σ (x - m) - σ (y - m)| := by
    rw [show (σ (x + m) - σ (x - m)) - (σ (y + m) - σ (y - m)) =
      (σ (x + m) - σ (y + m)) - (σ (x - m) - σ (y - m)) by ring]; exact abs_sub _ _
  linarith

private lemma holderOnWith_nnInterpEval {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : HolderWith Kσ μ σ) (a b : ℝ) (n : ℕ) (g : ℝ → ℝ) :
    HolderOnWith
      (∑ k ∈ Finset.range (n + 1),
        Real.toNNReal (|g (uniformNode a b n k)| * (2 * (Kσ : ℝ)) *
          (|2 * m / ((b - a) / n)|) ^ (μ : ℝ))) μ
      (nnInterpEval m σ a b n g) (Set.Icc a b) := by
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, nnInterpEval_apply, nnInterpEval_apply, ← Finset.sum_sub_distrib,
    NNReal.coe_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  set c : ℝ := 2 * m / ((b - a) / n)
  rw [← mul_sub, abs_mul, Real.coe_toNNReal _ (by positivity)]
  have hker := holderWith_real_iff.mp (holderWith_sigmoidalKernel (m := m) hσ)
    (c * (x - uniformNode a b n k)) (c * (y - uniformNode a b n k))
  rw [NNReal.coe_mul, NNReal.coe_ofNat,
    show c * (x - uniformNode a b n k) - c * (y - uniformNode a b n k) = c * (x - y) by ring,
    abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at hker
  have hk : |sigmoidalKernel m σ (c * (x - uniformNode a b n k)) -
      sigmoidalKernel m σ (c * (y - uniformNode a b n k))| ≤
      2 * (Kσ : ℝ) * |c| ^ (μ : ℝ) * |x - y| ^ (μ : ℝ) := by linarith
  calc
    |g (uniformNode a b n k)| * |sigmoidalKernel m σ _ - sigmoidalKernel m σ _| ≤
        |g (uniformNode a b n k)| * (2 * (Kσ : ℝ) * |c| ^ (μ : ℝ) * |x - y| ^ (μ : ℝ)) :=
      mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = |g (uniformNode a b n k)| * (2 * (Kσ : ℝ)) * |c| ^ (μ : ℝ) * |x - y| ^ (μ : ℝ) := by ring

/-- The Qian–Yu neural network interpolation operator $S_{n,\sigma}$ lifted to
`TauCeti.HolderSpace μ (Set.Icc a b) ℝ` when $\sigma$ is globally $\mu$-Hölder. -/
noncomputable def nnInterpHolder {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : HolderWith Kσ μ σ) (hμ0 : 0 < μ) {a b : ℝ} (hab : a < b) (n : ℕ)
    (f : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    TauCeti.HolderSpace μ (Set.Icc a b) ℝ :=
  holderSpaceOfHolderOnWith hμ0
    (holderOnWith_nnInterpEval (m := m) hσ a b n (fun u ↦ f (clampIcc hab.le u)))

/-- Pointwise evaluation of `nnInterpHolder`. -/
@[simp] theorem nnInterpHolder_apply {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : HolderWith Kσ μ σ) (hμ0 : 0 < μ) {a b : ℝ} (hab : a < b) (n : ℕ)
    (f : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) (x : Set.Icc a b) :
    nnInterpHolder (m := m) hσ hμ0 hab n f x =
      nnInterpMap m σ (hσ.continuous hμ0) a b n
        f.toBoundedContinuousFunction.toContinuousMap x := by
  rw [nnInterpHolder, holderSpaceOfHolderOnWith_apply,
    nnInterpMap_eq_nnInterpEval (hσ.continuous hμ0) hab.le n
      f.toBoundedContinuousFunction.toContinuousMap (fun u ↦ f (clampIcc hab.le u))
      (fun u hu ↦ by
        rw [clampIcc_of_mem hab.le hu]
        exact (TauCeti.HolderSpace.toBoundedContinuousFunction_apply f ⟨u, hu⟩).symm)]

/-- Maximum scaling ratio
$M = \max_{i \in \mathrm{Fin}\,N} \frac{\|\alpha_i\|_\infty}{a_i^\mu}$
in Eq. (26) of Theorem 4.1. -/
@[expose] noncomputable def holderVarScaleSupBound (μ : ℝ≥0) {N : ℕ} [NeZero N]
    (p : Fin (N + 1) → ℝ)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
    ‖(α i).toBoundedContinuousFunction‖ / (fifScaleCoeff p i) ^ (μ : ℝ)

/-- Definitional equation for `holderVarScaleSupBound`. -/
lemma holderVarScaleSupBound_def (μ : ℝ≥0) {N : ℕ} [NeZero N] (p : Fin (N + 1) → ℝ)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    holderVarScaleSupBound μ p α =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
        ‖(α i).toBoundedContinuousFunction‖ / (fifScaleCoeff p i) ^ (μ : ℝ) := rfl

/-- Maximum seminorm scaling ratio
$L = \max_{i \in \mathrm{Fin}\,N} \frac{|\alpha_i|_\mu}{a_i^\mu}$. -/
@[expose] noncomputable def holderVarScaleSeminormBound (μ : ℝ≥0) {N : ℕ} [NeZero N]
    (p : Fin (N + 1) → ℝ)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
    holderPaperSeminorm μ (α i) / (fifScaleCoeff p i) ^ (μ : ℝ)

/-- Definitional equation for `holderVarScaleSeminormBound`. -/
lemma holderVarScaleSeminormBound_def (μ : ℝ≥0) {N : ℕ} [NeZero N] (p : Fin (N + 1) → ℝ)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    holderVarScaleSeminormBound μ p α =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
        holderPaperSeminorm μ (α i) / (fifScaleCoeff p i) ^ (μ : ℝ) := rfl

/-- Maximum combined scaling ratio
$M' = \max_{i \in \mathrm{Fin}\,N} \frac{\|\alpha_i\|_\infty + |\alpha_i|_\mu}{a_i^\mu}$. -/
@[expose] noncomputable def holderVarScaleCombinedBound (μ : ℝ≥0) {N : ℕ} [NeZero N]
    (p : Fin (N + 1) → ℝ)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
    (‖(α i).toBoundedContinuousFunction‖ + holderPaperSeminorm μ (α i)) /
      (fifScaleCoeff p i) ^ (μ : ℝ)

/-- Definitional equation for `holderVarScaleCombinedBound`. -/
lemma holderVarScaleCombinedBound_def (μ : ℝ≥0) {N : ℕ} [NeZero N] (p : Fin (N + 1) → ℝ)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    holderVarScaleCombinedBound μ p α =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
        (‖(α i).toBoundedContinuousFunction‖ + holderPaperSeminorm μ (α i)) /
          (fifScaleCoeff p i) ^ (μ : ℝ) := rfl

lemma le_holderVarScaleSupBound {μ : ℝ≥0} {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ} (i : Fin N) :
    ‖(α i).toBoundedContinuousFunction‖ / (fifScaleCoeff p i) ^ (μ : ℝ) ≤
      holderVarScaleSupBound μ p α :=
  Finset.le_sup' (fun j : Fin N ↦
    ‖(α j).toBoundedContinuousFunction‖ / (fifScaleCoeff p j) ^ (μ : ℝ)) (Finset.mem_univ i)

lemma le_holderVarScaleSeminormBound {μ : ℝ≥0} {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ} (i : Fin N) :
    holderPaperSeminorm μ (α i) / (fifScaleCoeff p i) ^ (μ : ℝ) ≤
      holderVarScaleSeminormBound μ p α :=
  Finset.le_sup' (fun j : Fin N ↦
    holderPaperSeminorm μ (α j) / (fifScaleCoeff p j) ^ (μ : ℝ)) (Finset.mem_univ i)

lemma le_holderVarScaleCombinedBound {μ : ℝ≥0} {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ} (i : Fin N) :
    (‖(α i).toBoundedContinuousFunction‖ + holderPaperSeminorm μ (α i)) /
        (fifScaleCoeff p i) ^ (μ : ℝ) ≤
      holderVarScaleCombinedBound μ p α :=
  Finset.le_sup' (fun j : Fin N ↦
    (‖(α j).toBoundedContinuousFunction‖ + holderPaperSeminorm μ (α j)) /
      (fifScaleCoeff p j) ^ (μ : ℝ)) (Finset.mem_univ i)

lemma holderVarScaleSupBound_nonneg (μ : ℝ≥0) {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    0 ≤ holderVarScaleSupBound μ p α :=
  (div_nonneg (norm_nonneg _)
    (Real.rpow_pos_of_pos (fifScaleCoeff_pos hp ⟨0, NeZero.pos N⟩) _).le).trans
    (le_holderVarScaleSupBound ⟨0, NeZero.pos N⟩)

lemma holderVarScaleSeminormBound_nonneg (μ : ℝ≥0) {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    0 ≤ holderVarScaleSeminormBound μ p α :=
  (div_nonneg (holderPaperSeminorm_nonneg μ _)
    (Real.rpow_pos_of_pos (fifScaleCoeff_pos hp ⟨0, NeZero.pos N⟩) _).le).trans
    (le_holderVarScaleSeminormBound ⟨0, NeZero.pos N⟩)

lemma norm_alpha_le_holderVarScaleSupBound (μ : ℝ≥0) {N : ℕ} [NeZero N]
    {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) (i : Fin N) :
    ‖(α i).toBoundedContinuousFunction‖ ≤ holderVarScaleSupBound μ p α := by
  have ha_pos : 0 < fifScaleCoeff p i := fifScaleCoeff_pos hp i
  have ha_le : fifScaleCoeff p i ≤ 1 := by
    rw [fifScaleCoeff_apply, div_le_one (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N))))]
    exact sub_le_sub (hp.monotone (Fin.le_last _)) (hp.monotone (Fin.zero_le _))
  have har_pos : 0 < (fifScaleCoeff p i) ^ (μ : ℝ) := Real.rpow_pos_of_pos ha_pos _
  rw [show ‖(α i).toBoundedContinuousFunction‖ =
    (‖(α i).toBoundedContinuousFunction‖ / (fifScaleCoeff p i) ^ (μ : ℝ)) *
      (fifScaleCoeff p i) ^ (μ : ℝ) by field_simp]
  exact (mul_le_mul (le_holderVarScaleSupBound i)
    (Real.rpow_le_one ha_pos.le ha_le (NNReal.coe_nonneg μ)) har_pos.le
    (holderVarScaleSupBound_nonneg μ hp α)).trans_eq (mul_one _)

private noncomputable def varRBBranchOp (m : ℝ) (σ : ℝ → ℝ) {N : ℕ} (p : Fin (N + 1) → ℝ)
    (f_ext : ℝ → ℝ) (α_ext : Fin N → ℝ → ℝ) (n : ℕ) (i : Fin N) (t y : ℝ) : ℝ :=
  f_ext (fifSubMap p i t) + α_ext i t * (y - nnInterpEval m σ (p 0) (p (Fin.last N)) n f_ext t)

private lemma varRBBranchOp_left {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {f_ext : ℝ → ℝ} (α_ext : Fin N → ℝ → ℝ) {n : ℕ} (hn : 0 < n) (i : Fin N) :
    varRBBranchOp m σ p f_ext α_ext n i (p 0) (f_ext (p 0)) = f_ext (p i.castSucc) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  have h0 : nnInterpEval m σ (p 0) (p (Fin.last N)) n f_ext (p 0) = f_ext (p 0) := by
    simpa [uniformNode_zero] using nnInterpEval_node hσ hab hn f_ext (Nat.zero_le n)
  simp [varRBBranchOp, fifSubMap_zero, h0]

private lemma varRBBranchOp_right {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {f_ext : ℝ → ℝ} (α_ext : Fin N → ℝ → ℝ) {n : ℕ} (hn : 0 < n) (i : Fin N) :
    varRBBranchOp m σ p f_ext α_ext n i (p (Fin.last N)) (f_ext (p (Fin.last N))) =
      f_ext (p i.succ) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  have hun : NumericalAnalysis.uniformNode (p 0) (p (Fin.last N)) n n = p (Fin.last N) := by
    rw [uniformNode_def]; have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp; ring
  have hN : nnInterpEval m σ (p 0) (p (Fin.last N)) n f_ext (p (Fin.last N)) =
      f_ext (p (Fin.last N)) := by
    simpa [hun] using nnInterpEval_node hσ hab hn f_ext le_rfl
  simp [varRBBranchOp, fifSubMap_last hp i, hN]

private lemma abs_mul_subinv_sub_le_on_Icc {μ : ℝ≥0} {N : ℕ}
    {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (a_i d_i : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) (i : Fin N)
    {x y : ℝ} (hx : x ∈ Set.Icc (p i.castSucc) (p i.succ))
    (hy : y ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    let u : Set.Icc (p 0) (p (Fin.last N)) := ⟨fifSubInvMap p i x, fifSubInvMap_mem_Icc hp i hx⟩
    let v : Set.Icc (p 0) (p (Fin.last N)) := ⟨fifSubInvMap p i y, fifSubInvMap_mem_Icc hp i hy⟩
    |a_i u * d_i u - a_i v * d_i v| ≤
      ((‖a_i.toBoundedContinuousFunction‖ / (fifScaleCoeff p i) ^ (μ : ℝ)) *
          holderPaperSeminorm μ d_i +
        (holderPaperSeminorm μ a_i / (fifScaleCoeff p i) ^ (μ : ℝ)) *
          ‖d_i.toBoundedContinuousFunction‖) * |x - y| ^ (μ : ℝ) := by
  intro u v
  have ha_pos : 0 < fifScaleCoeff p i := fifScaleCoeff_pos hp i
  have har_pos : 0 < (fifScaleCoeff p i) ^ (μ : ℝ) := Real.rpow_pos_of_pos ha_pos _
  have huv_rpow : |u.1 - v.1| ^ (μ : ℝ) = |x - y| ^ (μ : ℝ) / (fifScaleCoeff p i) ^ (μ : ℝ) := by
    have huv_eq : |u.1 - v.1| = |x - y| / fifScaleCoeff p i := by
      have hsub : u.1 - v.1 = (x - y) / fifScaleCoeff p i := by
        change (p 0 + (x - p i.castSucc) / fifScaleCoeff p i) -
          (p 0 + (y - p i.castSucc) / fifScaleCoeff p i) = _; ring
      rw [hsub, abs_div, abs_of_pos ha_pos]
    rw [huv_eq, Real.div_rpow (abs_nonneg _) ha_pos.le]
  have hau : |a_i u| ≤ ‖a_i.toBoundedContinuousFunction‖ := by
    rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
    exact a_i.toBoundedContinuousFunction.norm_coe_le_norm u
  have hdv : |d_i v| ≤ ‖d_i.toBoundedContinuousFunction‖ := by
    rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
    exact d_i.toBoundedContinuousFunction.norm_coe_le_norm v
  have hd_inc := abs_sub_le_holderPaperSeminorm_mul μ d_i u v
  have ha_inc := abs_sub_le_holderPaperSeminorm_mul μ a_i u v
  have ha_nn : 0 ≤ holderPaperSeminorm μ a_i * |u.1 - v.1| ^ (μ : ℝ) :=
    mul_nonneg (holderPaperSeminorm_nonneg μ a_i) (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    |a_i u * d_i u - a_i v * d_i v| = |a_i u * (d_i u - d_i v) + (a_i u - a_i v) * d_i v| := by
      ring_nf
    _ ≤ |a_i u| * |d_i u - d_i v| + |a_i u - a_i v| * |d_i v| := by
      simpa [abs_mul] using abs_add_le (a_i u * (d_i u - d_i v)) ((a_i u - a_i v) * d_i v)
    _ ≤ ‖a_i.toBoundedContinuousFunction‖ * (holderPaperSeminorm μ d_i * |u.1 - v.1| ^ (μ : ℝ)) +
          (holderPaperSeminorm μ a_i * |u.1 - v.1| ^ (μ : ℝ)) *
            ‖d_i.toBoundedContinuousFunction‖ := by gcongr
    _ = ((‖a_i.toBoundedContinuousFunction‖ / (fifScaleCoeff p i) ^ (μ : ℝ)) *
            holderPaperSeminorm μ d_i +
          (holderPaperSeminorm μ a_i / (fifScaleCoeff p i) ^ (μ : ℝ)) *
            ‖d_i.toBoundedContinuousFunction‖) * |x - y| ^ (μ : ℝ) := by rw [huv_rpow]; field_simp

private lemma abs_sub_le_two_mul_of_subinterval_of_node_zero {μ : ℝ≥0} {N : ℕ} [NeZero N]
    {p : Fin (N + 1) → ℝ} (hp : StrictMono p) {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hnode : ∀ k : Fin (N + 1), g (p k) = 0)
    (hsub : ∀ i : Fin N, ∀ x ∈ Set.Icc (p i.castSucc) (p i.succ),
      ∀ y ∈ Set.Icc (p i.castSucc) (p i.succ), |g x - g y| ≤ C * |x - y| ^ (μ : ℝ))
    {x y : ℝ} (hx : x ∈ Set.Icc (p 0) (p (Fin.last N)))
    (hy : y ∈ Set.Icc (p 0) (p (Fin.last N))) :
    |g x - g y| ≤ 2 * C * |x - y| ^ (μ : ℝ) := by
  have hmono_case : ∀ {u v : ℝ}, u ∈ Set.Icc (p 0) (p (Fin.last N)) →
      v ∈ Set.Icc (p 0) (p (Fin.last N)) → u ≤ v → |g u - g v| ≤ 2 * C * |u - v| ^ (μ : ℝ) := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp only [sub_self, abs_zero]; positivity
    · have huU : u ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) := by
        rw [iUnion_Icc_eq_Icc hp.monotone]; exact hu
      have hvU : v ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) := by
        rw [iUnion_Icc_eq_Icc hp.monotone]; exact hv
      obtain ⟨i, hi⟩ := mem_iUnion.mp huU
      obtain ⟨j, hj⟩ := mem_iUnion.mp hvU
      by_cases hij : i = j
      · subst hij
        have hr : 0 ≤ C * |u - v| ^ (μ : ℝ) := mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
        linarith [hsub i u hi v hj]
      · have hij_lt : i < j := lt_of_not_ge fun hji ↦ by
          have hle : p j.succ ≤ p i.castSucc := hp.monotone <| by
            rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
            exact Nat.succ_le_of_lt (lt_of_le_of_ne (Fin.le_iff_val_le_val.mp hji)
              (Ne.symm (Fin.val_ne_of_ne hij)))
          linarith [hj.2, hi.1]
        have hp_le : p i.succ ≤ p j.castSucc := hp.monotone <| by
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          exact Nat.succ_le_of_lt (Fin.lt_def.mp hij_lt)
        have h1 := hsub i u hi (p i.succ) ⟨(hp i.castSucc_lt_succ).le, le_rfl⟩
        have h2 := hsub j (p j.castSucc) ⟨le_rfl, (hp j.castSucc_lt_succ).le⟩ v hj
        have htri : |g u - g v| ≤ |g u - g (p i.succ)| + |g (p j.castSucc) - g v| := by
          rw [show g u - g v = (g u - g (p i.succ)) + (g (p j.castSucc) - g v) by
            rw [hnode i.succ, hnode j.castSucc]; ring]; exact abs_add_le _ _
        have hd1 : |u - p i.succ| ≤ |u - v| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hi.2),
            abs_of_nonpos (sub_nonpos.mpr huv)]; linarith [hp_le, hj.1]
        have hd2 : |p j.castSucc - v| ≤ |u - v| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hj.1),
            abs_of_nonpos (sub_nonpos.mpr huv)]; linarith [hi.2, hp_le]
        have hr1 := Real.rpow_le_rpow (abs_nonneg _) hd1 (NNReal.coe_nonneg μ)
        have hr2 := Real.rpow_le_rpow (abs_nonneg _) hd2 (NNReal.coe_nonneg μ)
        calc
          |g u - g v| ≤ C * |u - p i.succ| ^ (μ : ℝ) + C * |p j.castSucc - v| ^ (μ : ℝ) := by
            linarith
          _ ≤ C * |u - v| ^ (μ : ℝ) + C * |u - v| ^ (μ : ℝ) := by gcongr
          _ = 2 * C * |u - v| ^ (μ : ℝ) := by ring
  rcases le_total x y with hxy | hyx
  · exact hmono_case hx hy hxy
  · rw [abs_sub_comm (g x), abs_sub_comm x]; exact hmono_case hy hx hyx

private lemma holderOnWith_varRBSubintervalDiff {μ : ℝ≥0} {N : ℕ} [NeZero N]
    {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (d : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {g : ℝ → ℝ} (hnode : ∀ k : Fin (N + 1), g (p k) = 0)
    (hbranch : ∀ (i : Fin N) (x : ℝ) (hx : x ∈ Set.Icc (p i.castSucc) (p i.succ)),
      g x = α i ⟨fifSubInvMap p i x, fifSubInvMap_mem_Icc hp i hx⟩ *
        d ⟨fifSubInvMap p i x, fifSubInvMap_mem_Icc hp i hx⟩) :
    let C := 2 * (holderVarScaleSupBound μ p α * holderPaperSeminorm μ d +
      holderVarScaleSeminormBound μ p α * ‖d.toBoundedContinuousFunction‖)
    0 ≤ C ∧ HolderOnWith (Real.toNNReal C) μ g (Set.Icc (p 0) (p (Fin.last N))) := by
  intro C
  have hM := holderVarScaleSupBound_nonneg μ hp α
  have hL := holderVarScaleSeminormBound_nonneg μ hp α
  have hs := holderPaperSeminorm_nonneg μ d
  have hnrm : 0 ≤ ‖d.toBoundedContinuousFunction‖ := norm_nonneg _
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨hC0, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC0]
  refine abs_sub_le_two_mul_of_subinterval_of_node_zero hp (by positivity) hnode
    (fun i u hu v hv ↦ ?_) hx hy
  rw [hbranch i u hu, hbranch i v hv]
  refine (abs_mul_subinv_sub_le_on_Icc hp (α i) d i hu hv).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  exact add_le_add (mul_le_mul_of_nonneg_right (le_holderVarScaleSupBound i) hs)
    (mul_le_mul_of_nonneg_right (le_holderVarScaleSeminormBound i) hnrm)

private noncomputable def varRBOpRaw {m : ℝ} {σ : ℝ → ℝ} {μ : ℝ≥0}
    {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (n : ℕ) [NeZero N]
    (f φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) : ℝ → ℝ :=
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  generalRBOp p (fifSubInvMap p)
    (varRBBranchOp m σ p (fun u ↦ f (clampIcc hab.le u))
      (fun i u ↦ α i (clampIcc hab.le u)) n)
    (fun u ↦ φ (clampIcc hab.le u))

private lemma varRBOpRaw_eq_of_mem {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    {i : Fin N} {x : ℝ} (hx : x ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    varRBOpRaw (m := m) (σ := σ) hp α n f φ x -
      f (clampIcc (hp (Fin.lt_def.mpr (NeZero.pos N))).le x) =
      α i ⟨fifSubInvMap p i x, fifSubInvMap_mem_Icc hp i hx⟩ *
        (φ - nnInterpHolder (m := m) hσ_holder hμ0
          (hp (Fin.lt_def.mpr (NeZero.pos N))) n f)
          ⟨fifSubInvMap p i x, fifSubInvMap_mem_Icc hp i hx⟩ := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  let f_ext : ℝ → ℝ := fun u ↦ f (clampIcc hab.le u)
  let α_ext : Fin N → ℝ → ℝ := fun j u ↦ α j (clampIcc hab.le u)
  let φ_ext : ℝ → ℝ := fun u ↦ φ (clampIcc hab.le u)
  have h0 : φ_ext (p 0) = f_ext (p 0) := by
    dsimp [φ_ext, f_ext]; rw [clampIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)]; exact hφ.1 _
  have hN : φ_ext (p (Fin.last N)) = f_ext (p (Fin.last N)) := by
    dsimp [φ_ext, f_ext]; rw [clampIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)]; exact hφ.2 _
  have hinv := fifSubInvMap_mem_Icc hp i hx
  have hx_dom : x ∈ Set.Icc (p 0) (p (Fin.last N)) :=
    Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _)) hx
  dsimp [varRBOpRaw]
  rw [generalRBOp_eq_of_mem (y := fun j ↦ f_ext (p j)) hp (isHorizontalHomeoFamily_fifSubMap hp)
    (varRBBranchOp_left hσ hp α_ext hn) (varRBBranchOp_right hσ hp α_ext hn) h0 hN hx]
  dsimp [varRBBranchOp, α_ext, φ_ext, f_ext]
  rw [fifSubMap_fifSubInvMap hp i x, clampIcc_of_mem hab.le hinv, clampIcc_of_mem hab.le hx_dom,
    TauCeti.HolderSpace.sub_apply, nnInterpHolder_apply,
    nnInterpMap_eq_nnInterpEval (hσ_holder.continuous hμ0) hab.le n
      f.toBoundedContinuousFunction.toContinuousMap f_ext
      (fun u hu ↦ by
        dsimp [f_ext]; rw [clampIcc_of_mem hab.le hu]
        exact (TauCeti.HolderSpace.toBoundedContinuousFunction_apply f ⟨u, hu⟩).symm)]
  ring

private lemma varRBOpRaw_node {m : ℝ} {σ : ℝ → ℝ} {μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    (k : Fin (N + 1)) :
    varRBOpRaw (m := m) (σ := σ) hp α n f φ (p k) -
      f (clampIcc (hp (Fin.lt_def.mpr (NeZero.pos N))).le (p k)) = 0 := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  let f_ext : ℝ → ℝ := fun u ↦ f (clampIcc hab.le u)
  let α_ext : Fin N → ℝ → ℝ := fun j u ↦ α j (clampIcc hab.le u)
  let φ_ext : ℝ → ℝ := fun u ↦ φ (clampIcc hab.le u)
  have h0 : φ_ext (p 0) = f_ext (p 0) := by
    dsimp [φ_ext, f_ext]; rw [clampIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)]; exact hφ.1 _
  have hN : φ_ext (p (Fin.last N)) = f_ext (p (Fin.last N)) := by
    dsimp [φ_ext, f_ext]; rw [clampIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)]; exact hφ.2 _
  have hk := generalRBOp_node (y := fun j ↦ f_ext (p j)) hp (isHorizontalHomeoFamily_fifSubMap hp)
    (varRBBranchOp_left hσ hp α_ext hn) (varRBBranchOp_right hσ hp α_ext hn) h0 hN k
  change varRBOpRaw (m := m) (σ := σ) hp α n f φ (p k) = f_ext (p k) at hk
  change varRBOpRaw (m := m) (σ := σ) hp α n f φ (p k) - f_ext (p k) = 0; linarith

/-- Variable-scaling Read–Bajraktarević operator $T$ mapping endpoint-interpolating functions
$\phi \in \mathcal{H}^{0,\mu}_{f(p_0), f(p_N)}$ to
$(T\phi)(x) = f(x) + \alpha_i(\mathcal{L}_i^{-1}(x))(\phi - S_{n,\sigma} f)(\mathcal{L}_i^{-1}(x))$
on each subinterval $[p_i, p_{i+1}]$ (Theorem 4.1). -/
noncomputable def holderVarRBOp {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)) :
    TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ :=
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  f + holderSpaceOfHolderOnWith hμ0
    (holderOnWith_varRBSubintervalDiff hp α
      (φ - nnInterpHolder (m := m) hσ_holder hμ0 hab n f)
      (varRBOpRaw_node hσ hp α hn f φ hφ)
      (fun _ _ hx ↦ varRBOpRaw_eq_of_mem hσ hσ_holder hμ0 hp α hn f φ hφ hx)).2

private lemma holderVarRBOp_apply {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    (x : Set.Icc (p 0) (p (Fin.last N))) :
    holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ x =
      f x + varRBOpRaw (m := m) (σ := σ) hp α n f φ x -
        f (clampIcc (hp (Fin.lt_def.mpr (NeZero.pos N))).le x.1) := by
  dsimp only [holderVarRBOp]
  rw [TauCeti.HolderSpace.add_apply, holderSpaceOfHolderOnWith_apply]; ring

/-- Invariance of `holderEndpointInterpSpace` under `holderVarRBOp` (Theorem 4.1). -/
theorem holderVarRBOp_mem {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)) :
    holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ ∈
      holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
        (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
        (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
  · have h0 := varRBOpRaw_node hσ hp α hn f φ hφ 0
    rw [clampIcc_of_mem hab.le ha] at h0
    rw [holderVarRBOp_apply, clampIcc_of_mem hab.le ha]
    have hfa : f ⟨p 0, ha⟩ = f ⟨p 0, left_mem_Icc.mpr hab.le⟩ := rfl
    linarith
  · have hN := varRBOpRaw_node hσ hp α hn f φ hφ (Fin.last N)
    rw [clampIcc_of_mem hab.le hb] at hN
    rw [holderVarRBOp_apply, clampIcc_of_mem hab.le hb]
    have hfb : f ⟨p (Fin.last N), hb⟩ = f ⟨p (Fin.last N), right_mem_Icc.mpr hab.le⟩ := rfl
    linarith

/-- Subinterval branch formula for `holderVarRBOp` on $[p_i, p_{i+1}]$. -/
theorem holderVarRBOp_apply_of_mem {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    {i : Fin N} {x : Set.Icc (p 0) (p (Fin.last N))}
    (hx : x.1 ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ x =
      f x + α i ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ *
        (φ ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ -
          nnInterpHolder (m := m) hσ_holder hμ0 (hp (Fin.lt_def.mpr (NeZero.pos N))) n f
            ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩) := by
  have hb := varRBOpRaw_eq_of_mem hσ hσ_holder hμ0 hp α hn f φ hφ hx
  rw [TauCeti.HolderSpace.sub_apply] at hb
  rw [holderVarRBOp_apply]
  linarith

/-- Supremum norm contraction bound
$\|T\phi - T\psi\|_\infty \le (\max_i \|\alpha_i\|_\infty) \|\phi - \psi\|_\infty$
(Eq. (27)). -/
theorem norm_toBoundedContinuousFunction_varRBOp_sub_le {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ ψ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    (hψ : ψ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)) :
    ‖(holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ -
        holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ).toBoundedContinuousFunction‖ ≤
      holderVarScaleSupBound μ p α * ‖(φ - ψ).toBoundedContinuousFunction‖ := by
  rw [BoundedContinuousFunction.norm_le
    (mul_nonneg (holderVarScaleSupBound_nonneg μ hp α) (norm_nonneg _))]
  intro x
  have hxU : x.1 ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) := by
    rw [iUnion_Icc_eq_Icc hp.monotone]; exact x.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
  rw [TauCeti.HolderSpace.toBoundedContinuousFunction_sub, sub_apply,
    TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
    TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
    holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f φ hφ hi,
    holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f ψ hψ hi, Real.norm_eq_abs]
  let u : Set.Icc (p 0) (p (Fin.last N)) := ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hi⟩
  have heq : (f x + α i u * (φ u - nnInterpHolder (m := m) hσ_holder hμ0
        (hp (Fin.lt_def.mpr (NeZero.pos N))) n f u)) -
      (f x + α i u * (ψ u - nnInterpHolder (m := m) hσ_holder hμ0
        (hp (Fin.lt_def.mpr (NeZero.pos N))) n f u)) =
      α i u * (φ - ψ) u := by simp only [TauCeti.HolderSpace.sub_apply]; ring
  rw [heq, abs_mul]
  have ha : |α i u| ≤ holderVarScaleSupBound μ p α := by
    rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
    exact ((α i).toBoundedContinuousFunction.norm_coe_le_norm u).trans
      (norm_alpha_le_holderVarScaleSupBound μ hp α i)
  have hd : |(φ - ψ) u| ≤ ‖(φ - ψ).toBoundedContinuousFunction‖ := by
    rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
    exact (φ - ψ).toBoundedContinuousFunction.norm_coe_le_norm u
  exact mul_le_mul ha hd (abs_nonneg _) (holderVarScaleSupBound_nonneg μ hp α)

lemma holderPaperSeminorm_le_two_mul_of_subinterval {μ : ℝ≥0}
    {K : ℕ} [NeZero K] {q : Fin (K + 1) → ℝ} (hq : StrictMono q) {a b : ℝ}
    (hab : a ≤ b) (hq0 : q 0 = a) (hqK : q (Fin.last K) = b)
    (d : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hnode : ∀ j : Fin (K + 1), d (clampIcc hab (q j)) = 0)
    (hsub : ∀ idx : Fin K, ∀ u ∈ Set.Icc (q idx.castSucc) (q idx.succ),
      ∀ v ∈ Set.Icc (q idx.castSucc) (q idx.succ),
        |d (clampIcc hab u) - d (clampIcc hab v)| ≤ C * |u - v| ^ (μ : ℝ)) :
    holderPaperSeminorm μ d ≤ 2 * C := by
  have hwith : HolderWith (Real.toNNReal (2 * C)) μ (d : Set.Icc a b → ℝ) := fun x y ↦ by
    rw [Subtype.edist_eq, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have hx' : x.1 ∈ Set.Icc (q 0) (q (Fin.last K)) := by rw [hq0, hqK]; exact x.2
    have hy' : y.1 ∈ Set.Icc (q 0) (q (Fin.last K)) := by rw [hq0, hqK]; exact y.2
    have h1 : d (clampIcc hab x.1) = d x := by rw [clampIcc_of_mem hab x.2]
    have h2 : d (clampIcc hab y.1) = d y := by rw [clampIcc_of_mem hab y.2]
    rw [← h1, ← h2]
    exact abs_sub_le_two_mul_of_subinterval_of_node_zero hq hC hnode hsub hx' hy'
  calc
    holderPaperSeminorm μ d ≤ (Real.toNNReal (2 * C) : ℝ) := by exact_mod_cast hwith.nnholderNorm_le
    _ = 2 * C := Real.coe_toNNReal _ (by positivity)

/-- Hölder seminorm contraction bound
$|T\phi - T\psi|_\mu \le 2 M |\phi - \psi|_\mu + 2 L \|\phi - \psi\|_\infty$
(repaired Eq. (28) of Theorem 4.1). -/
theorem holderPaperSeminorm_varRBOp_sub_le {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ ψ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    (hψ : ψ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)) :
    holderPaperSeminorm μ
        (holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ -
          holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ) ≤
      2 * (holderVarScaleSupBound μ p α * holderPaperSeminorm μ (φ - ψ) +
        holderVarScaleSeminormBound μ p α * ‖(φ - ψ).toBoundedContinuousFunction‖) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  let Tφ := holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ
  let Tψ := holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ
  have hTφ := holderVarRBOp_mem hσ hσ_holder hμ0 hp α hn f φ hφ
  have hTψ := holderVarRBOp_mem hσ hσ_holder hμ0 hp α hn f ψ hψ
  have hM := holderVarScaleSupBound_nonneg μ hp α
  have hL := holderVarScaleSeminormBound_nonneg μ hp α
  have hs := holderPaperSeminorm_nonneg μ (φ - ψ)
  have hnrm : 0 ≤ ‖(φ - ψ).toBoundedContinuousFunction‖ := norm_nonneg _
  refine holderPaperSeminorm_le_two_mul_of_subinterval hp hab.le rfl rfl (Tφ - Tψ) (by positivity)
    (fun k ↦ k.lastCases
      (by
        have hpk := right_mem_Icc.mpr hab.le
        rw [clampIcc_of_mem hab.le hpk, TauCeti.HolderSpace.sub_apply, hTφ.2 hpk, hTψ.2 hpk]; ring)
      (fun i ↦ by
        have hpk : p i.castSucc ∈ Set.Icc (p 0) (p (Fin.last N)) :=
          ⟨hp.monotone (Fin.zero_le _), hp.monotone (Fin.le_last _)⟩
        have hmem : p i.castSucc ∈ Set.Icc (p i.castSucc) (p i.succ) :=
          ⟨le_rfl, (hp i.castSucc_lt_succ).le⟩
        rw [clampIcc_of_mem hab.le hpk, TauCeti.HolderSpace.sub_apply,
          holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f φ hφ hmem,
          holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f ψ hψ hmem]
        have heq : (⟨fifSubInvMap p i (p i.castSucc),
            fifSubInvMap_mem_Icc hp i hmem⟩ : Set.Icc (p 0) (p (Fin.last N))) =
            ⟨p 0, left_mem_Icc.mpr hab.le⟩ := Subtype.ext (fifSubInvMap_castSucc p i)
        rw [heq, hφ.1 _, hψ.1 _]; ring))
    (fun i u hu v hv ↦ by
      have hdom : Set.Icc (p i.castSucc) (p i.succ) ⊆ Set.Icc (p 0) (p (Fin.last N)) :=
        Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
      rw [clampIcc_of_mem hab.le (hdom hu), clampIcc_of_mem hab.le (hdom hv),
        TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.sub_apply,
        holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f φ hφ hu,
        holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f ψ hψ hu,
        holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f φ hφ hv,
        holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f ψ hψ hv]
      let tu : Set.Icc (p 0) (p (Fin.last N)) :=
        ⟨fifSubInvMap p i u, fifSubInvMap_mem_Icc hp i hu⟩
      let tv : Set.Icc (p 0) (p (Fin.last N)) :=
        ⟨fifSubInvMap p i v, fifSubInvMap_mem_Icc hp i hv⟩
      have heq_branch :
          ((f ⟨u, hdom hu⟩ + α i tu *
              (φ tu - nnInterpHolder (m := m) hσ_holder hμ0 hab n f tu) -
            (f ⟨u, hdom hu⟩ + α i tu *
              (ψ tu - nnInterpHolder (m := m) hσ_holder hμ0 hab n f tu))) -
          (f ⟨v, hdom hv⟩ + α i tv *
              (φ tv - nnInterpHolder (m := m) hσ_holder hμ0 hab n f tv) -
            (f ⟨v, hdom hv⟩ + α i tv *
              (ψ tv - nnInterpHolder (m := m) hσ_holder hμ0 hab n f tv)))) =
          α i tu * (φ - ψ) tu - α i tv * (φ - ψ) tv := by
        simp only [TauCeti.HolderSpace.sub_apply]; ring
      rw [heq_branch]
      refine (abs_mul_subinv_sub_le_on_Icc hp (α i) (φ - ψ) i hu hv).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      exact add_le_add (mul_le_mul_of_nonneg_right (le_holderVarScaleSupBound i) hs)
        (mul_le_mul_of_nonneg_right (le_holderVarScaleSeminormBound i) hnrm))

/-- Combined $\|\cdot\|_{0,\mu}$ Lipschitz bound for `holderVarRBOp` (repaired Eq. (29)
of Theorem 4.1): $\|T\phi - T\psi\|_{0,\mu} \le 4 M' \|\phi - \psi\|_{0,\mu}$. -/
theorem holderPaperNorm_varRBOp_sub_le {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ ψ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    (hψ : ψ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)) :
    holderPaperNorm μ
        (holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ -
          holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ) ≤
      4 * holderVarScaleCombinedBound μ p α * holderPaperNorm μ (φ - ψ) := by
  have h1 : holderVarScaleSupBound μ p α ≤ holderVarScaleCombinedBound μ p α :=
    Finset.sup'_le _ _ fun i _ ↦ (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (holderPaperSeminorm_nonneg μ _))
      (Real.rpow_pos_of_pos (fifScaleCoeff_pos hp i) _).le).trans (le_holderVarScaleCombinedBound i)
  have h2 : holderVarScaleSeminormBound μ p α ≤ holderVarScaleCombinedBound μ p α :=
    Finset.sup'_le _ _ fun i _ ↦ (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (norm_nonneg _))
      (Real.rpow_pos_of_pos (fifScaleCoeff_pos hp i) _).le).trans (le_holderVarScaleCombinedBound i)
  have hC0 : 0 ≤ 4 * holderVarScaleCombinedBound μ p α := by
    linarith [holderVarScaleSupBound_nonneg μ hp α, holderVarScaleSeminormBound_nonneg μ hp α]
  rw [holderPaperNorm_apply]
  refine max_le ?_ ?_
  · refine (norm_toBoundedContinuousFunction_varRBOp_sub_le
        hσ hσ_holder hμ0 hp α hn f φ ψ hφ hψ).trans ?_
    exact mul_le_mul (by linarith [holderVarScaleSeminormBound_nonneg μ hp α])
      (le_max_left _ _) (norm_nonneg _) hC0
  · calc
      holderPaperSeminorm μ _ ≤
          2 * (holderVarScaleSupBound μ p α * holderPaperSeminorm μ (φ - ψ) +
            holderVarScaleSeminormBound μ p α * ‖(φ - ψ).toBoundedContinuousFunction‖) :=
        holderPaperSeminorm_varRBOp_sub_le hσ hσ_holder hμ0 hp α hn f φ ψ hφ hψ
      _ ≤ 2 * (holderVarScaleSupBound μ p α * holderPaperNorm μ (φ - ψ) +
            holderVarScaleSeminormBound μ p α * holderPaperNorm μ (φ - ψ)) := by
        gcongr
        · exact holderVarScaleSupBound_nonneg μ hp α
        · exact le_max_right _ _
        · exact holderVarScaleSeminormBound_nonneg μ hp α
        · exact le_max_left _ _
      _ ≤ 4 * holderVarScaleCombinedBound μ p α * holderPaperNorm μ (φ - ψ) := by
        have := holderPaperNorm_nonneg μ (φ - ψ); nlinarith

end HolderVarRBOp

end Papers.arxiv_2505_06229
