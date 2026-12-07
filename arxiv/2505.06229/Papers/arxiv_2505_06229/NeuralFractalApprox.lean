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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Network $\alpha$-Fractal Interpolation and Discrete Approximation

Formalization of Sections 3 and 5 of Bhat, Khan, and Mursaleen (`arXiv:2505.06229v2`),
combining the Qian–Yu sigmoidal neural network interpolation operator $S_{n, \sigma}$ (denoted
$S_{n, \rho}$ in v2) with Barnsley–Navascués $\alpha$-fractal interpolation functions:
1. Section 3: The neural network $\alpha$-fractal function $f_n^\alpha$
   (`Papers.arxiv_2505_06229.nnAlphaFractalFun`,
   `Papers.arxiv_2505_06229.nnAlphaFractalMap`), the $\alpha$-fractal operator
   $\mathfrak{J}_\Delta^\alpha$ (`Papers.arxiv_2505_06229.nnAlphaFractalOp`,
   `Papers.arxiv_2505_06229.nnAlphaFractalCLM`), uniform error estimate Eq. (17) and
   uniform convergence $f_n^\alpha \to f$ as $|\alpha|_\infty \to 0$ (Theorem 3.1), quantitative
   modulus-of-continuity error bounds and uniform convergence
   $f_n^\alpha \to f$ as $n \to \infty$ (Theorem 3.2), and linearity, identity
   reduction at $\alpha = 0$, and operator-norm bounds for $\mathfrak{J}_n^\alpha$ (Theorem 3.3).
2. Section 5: Uniform partitions `Papers.arxiv_2505_06229.uniformPartition`
   and discrete neural network fractal interpolation functions $f_{n, N}^\alpha$
   (`Papers.arxiv_2505_06229.discreteNNAlphaFractalFun`,
   `Papers.arxiv_2505_06229.discreteNNAlphaFractalMap`) using height function
   $S_{N, \rho} f$ and base function $S_{n, \rho} f$, node interpolation, self-referential
   functional equations, the joint modulus error bound Eq. (37), and double-sequence
   uniform convergence as $(n, N) \to (\infty, \infty)$ under a uniform vertical contraction
   factor $\kappa < 1$ (Theorem 5.1).

## Main declarations

- `Papers.arxiv_2505_06229.nnAlphaFractalFun`,
  `Papers.arxiv_2505_06229.nnAlphaFractalMap`,
  `Papers.arxiv_2505_06229.nnAlphaFractalMap_node`,
  `Papers.arxiv_2505_06229.nnAlphaFractalMap_mem_endpointInterpSpace`,
  `Papers.arxiv_2505_06229.nnAlphaFractalFun_eq_on_Icc`,
  `Papers.arxiv_2505_06229.nnAlphaFractalFun_fifSubMap_eq`,
  `Papers.arxiv_2505_06229.eqOn_nnAlphaFractalFun_iff`,
  `Papers.arxiv_2505_06229.nnAlphaFractalGraph`,
  `Papers.arxiv_2505_06229.nnAlphaFractalGraph_eq_iUnion`.
- `Papers.arxiv_2505_06229.nnAlphaFractalOp`,
  `Papers.arxiv_2505_06229.nnAlphaFractalCLM`,
  `Papers.arxiv_2505_06229.nnAlphaFractalCLM_apply`.
- `Papers.arxiv_2505_06229.norm_nnAlphaFractalMap_sub_le_nnInterpMap`,
  `Papers.arxiv_2505_06229.tendsto_nnAlphaFractalMap_of_maxScale_tendsto_zero`,
  `Papers.arxiv_2505_06229.tendstoUniformlyOn_nnAlphaFractalFun_of_maxScale_tendsto_zero`.
- `Papers.arxiv_2505_06229.norm_nnAlphaFractalMap_sub_le`,
  `Papers.arxiv_2505_06229.abs_nnAlphaFractalFun_sub_le`,
  `Papers.arxiv_2505_06229.tendsto_nnAlphaFractalMap`,
  `Papers.arxiv_2505_06229.tendsto_nnAlphaFractalMap_pnat`,
  `Papers.arxiv_2505_06229.tendstoUniformlyOn_nnAlphaFractalFun`.
- `Papers.arxiv_2505_06229.nnAlphaFractalMap_add`,
  `Papers.arxiv_2505_06229.nnAlphaFractalMap_smul`,
  `Papers.arxiv_2505_06229.nnAlphaFractalMap_zero`,
  `Papers.arxiv_2505_06229.nnAlphaFractalCLM_zero`,
  `Papers.arxiv_2505_06229.norm_nnAlphaFractalCLM_le`,
  `Papers.arxiv_2505_06229.norm_nnAlphaFractalCLM_le_div`.
- `Papers.arxiv_2505_06229.discreteNNAlphaFractalFun`,
  `Papers.arxiv_2505_06229.discreteNNAlphaFractalMap`,
  `Papers.arxiv_2505_06229.discreteNNAlphaFractalFun_node`,
  `Papers.arxiv_2505_06229.discreteNNAlphaFractalFun_eq_on_Icc`,
  `Papers.arxiv_2505_06229.norm_discreteNNAlphaFractalMap_sub_le`,
  `Papers.arxiv_2505_06229.abs_discreteNNAlphaFractalFun_sub_le`,
  `Papers.arxiv_2505_06229.tendsto_discreteNNAlphaFractalMap`,
  `Papers.arxiv_2505_06229.tendsto_discreteNNAlphaFractalMap_pnat`.
- `Papers.arxiv_2505_06229.exists_nondegenerate_nnAlphaFractal_witness`,
  `Papers.arxiv_2505_06229.exists_nondegenerate_discreteNNAlphaFractal_witness`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`):
  - Section 3, construction of $f_n^\alpha$ with sigmoidal activation $\rho$
    and Eq. (16) (lines 220–269):
    `Papers.arxiv_2505_06229.nnAlphaFractalFun`,
    `Papers.arxiv_2505_06229.nnAlphaFractalMap`,
    `Papers.arxiv_2505_06229.nnAlphaFractalFun_eq_on_Icc`,
    `Papers.arxiv_2505_06229.nnAlphaFractalGraph_eq_iUnion`.
  - Section 3, Definition 3.1 ($\mathfrak{J}_\Delta^\alpha$, lines 279–286):
    `Papers.arxiv_2505_06229.nnAlphaFractalOp`,
    `Papers.arxiv_2505_06229.nnAlphaFractalCLM`.
  - Section 3, Theorem 3.1 (lines 290–303) and Eq. (17)
    (line 300; see also `tendsto_alphaFractalMap_of_maxScale_tendsto_zero` in
    `FractalInterpolation.lean` for general base function $\ss$):
    `Papers.arxiv_2505_06229.norm_nnAlphaFractalMap_sub_le_nnInterpMap`,
    `Papers.arxiv_2505_06229.tendsto_nnAlphaFractalMap_of_maxScale_tendsto_zero`,
    `Papers.arxiv_2505_06229.tendstoUniformlyOn_nnAlphaFractalFun_of_maxScale_tendsto_zero`.
  - Section 3, Theorem 3.2 (lines 310–331):
    `Papers.arxiv_2505_06229.norm_nnAlphaFractalMap_sub_le`,
    `Papers.arxiv_2505_06229.abs_nnAlphaFractalFun_sub_le`,
    `Papers.arxiv_2505_06229.tendsto_nnAlphaFractalMap`,
    `Papers.arxiv_2505_06229.tendsto_nnAlphaFractalMap_pnat`,
    `Papers.arxiv_2505_06229.tendstoUniformlyOn_nnAlphaFractalFun`.
  - Section 3, Theorem 3.3 (lines 334–387):
    `Papers.arxiv_2505_06229.nnAlphaFractalMap_add`,
    `Papers.arxiv_2505_06229.nnAlphaFractalMap_smul`,
    `Papers.arxiv_2505_06229.nnAlphaFractalMap_zero`,
    `Papers.arxiv_2505_06229.nnAlphaFractalCLM_zero`,
    `Papers.arxiv_2505_06229.norm_nnAlphaFractalCLM_le`,
    `Papers.arxiv_2505_06229.norm_nnAlphaFractalCLM_le_div`.
  - Section 5, Eq. (36) (line 643), Eq. (37)
    (lines 654–658), and Theorem 5.1 (lines 660–666), using
    `Papers.arxiv_2505_06229.uniformPartition` from `SigmoidalKernel.lean`:
    `Papers.arxiv_2505_06229.discreteNNAlphaFractalFun`,
    `Papers.arxiv_2505_06229.discreteNNAlphaFractalMap`,
    `Papers.arxiv_2505_06229.discreteNNAlphaFractalFun_node`,
    `Papers.arxiv_2505_06229.discreteNNAlphaFractalFun_eq_on_Icc`,
    `Papers.arxiv_2505_06229.norm_discreteNNAlphaFractalMap_sub_le_nnInterpMap`,
    `Papers.arxiv_2505_06229.norm_discreteNNAlphaFractalMap_sub_le`,
    `Papers.arxiv_2505_06229.abs_discreteNNAlphaFractalFun_sub_le`,
    `Papers.arxiv_2505_06229.tendsto_discreteNNAlphaFractalMap`,
    `Papers.arxiv_2505_06229.tendsto_discreteNNAlphaFractalMap_pnat`.

## Formalization Notes

- In `arXiv:2505.06229v2`, the statement of Theorem 3.3 (`AA_AK_MI_Fractal_2026.tex:334-387`)
  is valid under standard assumptions, but its proof (`AA_AK_MI_Fractal_2026.tex:376-380`)
  asserts that uniform pointwise convergence of $S_{n, \rho}$ implies operator-norm convergence
  $\|Id - S_{n, \rho}\|_{\infty^*} \to 0$ as $n \to \infty$. Because strong convergence does not
  yield operator-norm convergence (and functions vanishing on all nodes give
  $\|(Id - S_{n, \rho}) f\|_\infty = \|f\|_\infty$), we prove boundedness directly via
  `norm_nnInterpCLM_le_one`, obtaining the explicit uniform bound
  $\|\mathfrak{J}_n^\alpha\| \le (1 + |\alpha|_\infty) / (1 - |\alpha|_\infty)$.
- Theorem 5.1 (`AA_AK_MI_Fractal_2026.tex:660-666`, `arXiv:2505.06229v2`)
  requires the uniform vertical contraction bound
  $\exists \kappa < 1,\, \forall N,\, \forall i \in \mathrm{Fin}\, N,\, |\alpha_i(N)| \le \kappa$
  so that $(1 - |\alpha(N)|_\infty)^{-1}$ in Eq. (37) remains uniformly bounded as
  $N \to \infty$; without uniform $\kappa < 1$, pointwise $|\alpha_i(N)| < 1$ is insufficient for
  uniform convergence (see `Papers/arxiv_2505_06229/README.md` and
  `Papers/arxiv_2505_06229/Counterexamples.lean`).
- In the intermediate derivation of the discrete error bound in Section 5
  (`AA_AK_MI_Fractal_2026.tex:649-652`), the source writes $f_n^\alpha$ (and $f_\alpha^n$) in
  place of $f_{n, N}^\alpha$; the resulting inequalities and convergence theorem hold verbatim
  with $f_{n, N}^\alpha$.
-/

public section

namespace Papers.arxiv_2505_06229

open Dynamics Filter Set
open NumericalAnalysis (uniformNode uniformNode_def uniformNode_zero uniformNode_self)
open scoped NNReal Topology

section NeuralNetworkAlphaFractal

/-- Left-endpoint matching $S_{n, \sigma}(f, p_0) = f(p_0)$ for a strictly monotone partition. -/
theorem nnInterpEval_left_eq_of_strictMono {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    nnInterpEval m σ (p 0) (p (Fin.last N)) n f (p 0) = f (p 0) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  simpa [uniformNode_zero] using nnInterpEval_node hσ hab hn f (Nat.zero_le n)

/-- Right-endpoint matching $S_{n, \sigma}(f, p_N) = f(p_N)$ for a strictly monotone
partition. -/
theorem nnInterpEval_right_eq_of_strictMono {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    nnInterpEval m σ (p 0) (p (Fin.last N)) n f (p (Fin.last N)) = f (p (Fin.last N)) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  simpa [uniformNode_self _ _ hn.ne'] using nnInterpEval_node hσ hab hn f le_rfl

section FunTheory

variable {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
  {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
  {α : Fin N → ℝ} (hα : IsRBVerticallyContractive α)
  {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
  (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))

/-- Neural network $\alpha$-fractal interpolation function $f_n^\alpha : \mathbb{R} \to
\mathbb{R}$ obtained from `alphaFractalFun` with Qian–Yu base function
$\ss = S_{n, \sigma}(f, \cdot)$. -/
noncomputable def nnAlphaFractalFun (x : ℝ) : ℝ :=
  alphaFractalFun hp hα
    (continuous_nnInterpEval hσc (p 0) (p (Fin.last N)) n f).continuousOn hf
    (nnInterpEval_left_eq_of_strictMono hσ hp hn f)
    (nnInterpEval_right_eq_of_strictMono hσ hp hn f) x

/-- Definitional equation for `nnAlphaFractalFun`. -/
lemma nnAlphaFractalFun_def :
    nnAlphaFractalFun hσ hσc hp hα hn hf =
      alphaFractalFun hp hα
        (continuous_nnInterpEval hσc (p 0) (p (Fin.last N)) n f).continuousOn hf
        (nnInterpEval_left_eq_of_strictMono hσ hp hn f)
        (nnInterpEval_right_eq_of_strictMono hσ hp hn f) := by
  rfl

/-- Pointwise unfolding of `nnAlphaFractalFun` in terms of `alphaFractalFun`. -/
@[simp] theorem nnAlphaFractalFun_apply (x : ℝ) :
    nnAlphaFractalFun hσ hσc hp hα hn hf x =
      alphaFractalFun hp hα
        (continuous_nnInterpEval hσc (p 0) (p (Fin.last N)) n f).continuousOn hf
        (nnInterpEval_left_eq_of_strictMono hσ hp hn f)
        (nnInterpEval_right_eq_of_strictMono hσ hp hn f) x := by
  rfl

/-- Global continuity of `nnAlphaFractalFun` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_nnAlphaFractalFun :
    Continuous (nnAlphaFractalFun hσ hσc hp hα hn hf) := by
  rw [nnAlphaFractalFun_def]
  exact continuous_alphaFractalFun hp hα _ hf _ _

/-- Continuity of `nnAlphaFractalFun` on $[p_0, p_N]$. -/
theorem continuousOn_nnAlphaFractalFun :
    ContinuousOn (nnAlphaFractalFun hσ hσc hp hα hn hf) (Set.Icc (p 0) (p (Fin.last N))) :=
  (continuous_nnAlphaFractalFun hσ hσc hp hα hn hf).continuousOn

/-- Node interpolation $f_n^\alpha(p_k) = f(p_k)$ for all $k \in \mathrm{Fin}\,(N + 1)$. -/
theorem nnAlphaFractalFun_node (k : Fin (N + 1)) :
    nnAlphaFractalFun hσ hσc hp hα hn hf (p k) = f (p k) := by
  simp

/-- Domain self-referential equation for `nnAlphaFractalFun`:
$f_n^\alpha(\mathcal{L}_i(t)) = \alpha_i f_n^\alpha(t) + f(\mathcal{L}_i(t)) -
\alpha_i S_{n, \sigma}(f, t)$ for $t \in [p_0, p_N]$. -/
theorem nnAlphaFractalFun_fifSubMap_eq (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Icc (p 0) (p (Fin.last N))) :
    nnAlphaFractalFun hσ hσc hp hα hn hf (fifSubMap p i t) =
      α i * nnAlphaFractalFun hσ hσc hp hα hn hf t +
        f (fifSubMap p i t) - α i * nnInterpEval m σ (p 0) (p (Fin.last N)) n f t := by
  rw [nnAlphaFractalFun_apply, nnAlphaFractalFun_apply]
  exact alphaFractalFun_fifSubMap_eq hp hα _ hf _ _ i ht

/-- Subinterval self-referential equation for `nnAlphaFractalFun`:
$f_n^\alpha(x) = \alpha_i f_n^\alpha(\mathcal{L}_i^{-1}(x)) + f(x) -
\alpha_i S_{n, \sigma}(f, \mathcal{L}_i^{-1}(x))$ for $x \in [p_i, p_{i+1}]$. -/
theorem nnAlphaFractalFun_eq_on_Icc (i : Fin N) {x : ℝ}
    (hx : x ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    nnAlphaFractalFun hσ hσc hp hα hn hf x =
      α i * nnAlphaFractalFun hσ hσc hp hα hn hf (fifSubInvMap p i x) +
        f x - α i * nnInterpEval m σ (p 0) (p (Fin.last N)) n f (fifSubInvMap p i x) := by
  rw [nnAlphaFractalFun_apply, nnAlphaFractalFun_apply]
  exact alphaFractalFun_eq_on_Icc hp hα _ hf _ _ i hx

/-- Characterization of `nnAlphaFractalFun` on $[p_0, p_N]$ among continuous functions on
$[p_0, p_N]$ via the self-referential functional equation. -/
theorem eqOn_nnAlphaFractalFun_iff {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (p 0) (p (Fin.last N)))) :
    EqOn φ (nnAlphaFractalFun hσ hσc hp hα hn hf) (Set.Icc (p 0) (p (Fin.last N))) ↔
      ∀ i : Fin N, ∀ t ∈ Set.Icc (p 0) (p (Fin.last N)),
        φ (fifSubMap p i t) =
          α i * φ t + f (fifSubMap p i t) -
            α i * nnInterpEval m σ (p 0) (p (Fin.last N)) n f t := by
  rw [nnAlphaFractalFun_def]
  exact eqOn_alphaFractalFun_iff hp hα _ hf _ _ hφ

/-- Planar graph $G(f_n^\alpha) := \{(x, f_n^\alpha(x)) \mid x \in [p_0, p_N]\}$ of
`nnAlphaFractalFun`. -/
noncomputable def nnAlphaFractalGraph : Set (ℝ × ℝ) :=
  alphaFractalGraph hp hα
    (continuous_nnInterpEval hσc (p 0) (p (Fin.last N)) n f).continuousOn hf
    (nnInterpEval_left_eq_of_strictMono hσ hp hn f)
    (nnInterpEval_right_eq_of_strictMono hσ hp hn f)

/-- Definitional equation for `nnAlphaFractalGraph`. -/
lemma nnAlphaFractalGraph_def :
    nnAlphaFractalGraph hσ hσc hp hα hn hf =
      alphaFractalGraph hp hα
        (continuous_nnInterpEval hσc (p 0) (p (Fin.last N)) n f).continuousOn hf
        (nnInterpEval_left_eq_of_strictMono hσ hp hn f)
        (nnInterpEval_right_eq_of_strictMono hσ hp hn f) := by
  rfl

/-- Membership characterization for `nnAlphaFractalGraph`. -/
@[simp, grind =] lemma mem_nnAlphaFractalGraph_iff {u : ℝ × ℝ} :
    u ∈ nnAlphaFractalGraph hσ hσc hp hα hn hf ↔
      ∃ x ∈ Set.Icc (p 0) (p (Fin.last N)),
        (x, nnAlphaFractalFun hσ hσc hp hα hn hf x) = u := by
  rw [nnAlphaFractalGraph_def, mem_alphaFractalGraph_iff]
  rfl

/-- Self-referential planar graph invariance
$G(f_n^\alpha) = \bigcup_{i \in \mathrm{Fin}\, N} \lambda_i(G(f_n^\alpha))$. -/
theorem nnAlphaFractalGraph_eq_iUnion :
    (⋃ i : Fin N,
        rbSkewMap (fifSubMap p i) (α i)
          (fun t ↦ f (fifSubMap p i t) -
            α i * nnInterpEval m σ (p 0) (p (Fin.last N)) n f t) ''
          nnAlphaFractalGraph hσ hσc hp hα hn hf) =
      nnAlphaFractalGraph hσ hσc hp hα hn hf := by
  rw [nnAlphaFractalGraph_def]
  exact alphaFractalGraph_eq_iUnion hp hα _ hf _ _

end FunTheory

/-- Agreement of `nnInterpEval` for functions that agree on $[a, b]$. -/
private lemma nnInterpEval_eq_of_eqOn {m : ℝ} {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    {f g : ℝ → ℝ} (hfg : EqOn f g (Set.Icc a b)) (x : ℝ) :
    nnInterpEval m σ a b n f x = nnInterpEval m σ a b n g x := by
  rw [nnInterpEval_apply, nnInterpEval_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmem : uniformNode a b n k ∈ Set.Icc a b :=
    uniformNode_mem_Icc hab n (Finset.mem_range_succ_iff.mp hk)
  rw [hfg hmem]

/-- Congruence of `nnAlphaFractalFun` on $[p_0, p_N]$ under agreement of the target function
on $[p_0, p_N]$. -/
theorem eqOn_nnAlphaFractalFun_of_eqOn {m : ℝ} {σ : ℝ → ℝ}
    (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {α : Fin N → ℝ} (hα : IsRBVerticallyContractive α)
    {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (hg : ContinuousOn g (Set.Icc (p 0) (p (Fin.last N))))
    (hfg : EqOn f g (Set.Icc (p 0) (p (Fin.last N)))) :
    EqOn (nnAlphaFractalFun hσ hσc hp hα hn hf)
      (nnAlphaFractalFun hσ hσc hp hα hn hg) (Set.Icc (p 0) (p (Fin.last N))) := by
  rw [eqOn_nnAlphaFractalFun_iff hσ hσc hp hα hn hg
    (continuousOn_nnAlphaFractalFun hσ hσc hp hα hn hf)]
  intro i t ht
  have hmem : fifSubMap p i t ∈ Set.Icc (p 0) (p (Fin.last N)) :=
    Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
      ((image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ ht)
  rw [nnAlphaFractalFun_fifSubMap_eq hσ hσc hp hα hn hf i ht, hfg hmem,
    nnInterpEval_eq_of_eqOn (hp.monotone (Fin.zero_le _)) n hfg t]

section MapTheory

variable {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
  {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
  {α : Fin N → ℝ} (hα : IsRBVerticallyContractive α)
  {n : ℕ} (hn : 0 < n)

/-- Bundled neural network $\alpha$-fractal interpolation function
$f_n^\alpha \in C([p_0, p_N], \mathbb{R})$ acting on $f \in C([p_0, p_N], \mathbb{R})$. -/
noncomputable def nnAlphaFractalMap (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    C(Set.Icc (p 0) (p (Fin.last N)), ℝ) :=
  ⟨(Set.Icc (p 0) (p (Fin.last N))).domRestrict
    (nnAlphaFractalFun hσ hσc hp hα hn
      (f.continuous.comp (continuous_clampIcc (hp.monotone (Fin.zero_le _)))).continuousOn),
    (continuousOn_nnAlphaFractalFun hσ hσc hp hα hn _).domRestrict⟩

/-- Definitional equation for `nnAlphaFractalMap`. -/
lemma nnAlphaFractalMap_def (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    nnAlphaFractalMap hσ hσc hp hα hn f =
      ⟨(Set.Icc (p 0) (p (Fin.last N))).domRestrict
        (nnAlphaFractalFun hσ hσc hp hα hn
          (f.continuous.comp (continuous_clampIcc (hp.monotone (Fin.zero_le _)))).continuousOn),
        (continuousOn_nnAlphaFractalFun hσ hσc hp hα hn _).domRestrict⟩ := by
  rfl

/-- Pointwise evaluation of `nnAlphaFractalMap`. -/
@[simp] theorem nnAlphaFractalMap_apply (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ))
    (x : Set.Icc (p 0) (p (Fin.last N))) :
    nnAlphaFractalMap hσ hσc hp hα hn f x =
      nnAlphaFractalFun hσ hσc hp hα hn
        (f.continuous.comp (continuous_clampIcc (hp.monotone (Fin.zero_le _)))).continuousOn
        x.1 := by
  rfl

/-- Agreement of `nnAlphaFractalMap` with `nnAlphaFractalFun` on $[p_0, p_N]$ for any real
extension of $f$. -/
theorem nnAlphaFractalMap_eq_nnAlphaFractalFun (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ))
    (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (p 0) (p (Fin.last N))))
    (hfg : ∀ u (hu : u ∈ Set.Icc (p 0) (p (Fin.last N))), g u = f ⟨u, hu⟩)
    (x : Set.Icc (p 0) (p (Fin.last N))) :
    nnAlphaFractalMap hσ hσc hp hα hn f x = nnAlphaFractalFun hσ hσc hp hα hn hg x.1 := by
  rw [nnAlphaFractalMap_apply]
  refine eqOn_nnAlphaFractalFun_of_eqOn hσ hσc hp hα hn _ hg (fun u hu ↦ ?_) x.2
  dsimp only [Function.comp_apply]
  rw [clampIcc_of_mem (hp.monotone (Fin.zero_le _)) hu, hfg u hu]

/-- Node interpolation for `nnAlphaFractalMap`: $f_n^\alpha(p_k) = f(p_k)$ for all
$k \in \mathrm{Fin}\,(N + 1)$. -/
theorem nnAlphaFractalMap_node (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) (k : Fin (N + 1)) :
    nnAlphaFractalMap hσ hσc hp hα hn f
        ⟨p k, hp.monotone (Fin.zero_le k), hp.monotone (Fin.le_last k)⟩ =
      f ⟨p k, hp.monotone (Fin.zero_le k), hp.monotone (Fin.le_last k)⟩ := by
  have hk_mem : p k ∈ Set.Icc (p 0) (p (Fin.last N)) :=
    ⟨hp.monotone (Fin.zero_le k), hp.monotone (Fin.le_last k)⟩
  simp [clampIcc_of_mem (hp.monotone (Fin.zero_le _)) hk_mem]

/-- Membership of `nnAlphaFractalMap` in the endpoint interpolation space
$X_{f(p_0)}^{f(p_N)}$. -/
theorem nnAlphaFractalMap_mem_endpointInterpSpace (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    nnAlphaFractalMap hσ hσc hp hα hn f ∈
      endpointInterpSpace (p 0) (p (Fin.last N))
        (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
        (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) :=
  ⟨fun _ ↦ nnAlphaFractalMap_node hσ hσc hp hα hn f 0,
   fun _ ↦ nnAlphaFractalMap_node hσ hσc hp hα hn f (Fin.last N)⟩

/-- The neural network $\alpha$-fractal operator $\mathfrak{J}_\Delta^\alpha :
C([p_0, p_N], \mathbb{R}) \to C([p_0, p_N], \mathbb{R})$ mapping $f \mapsto f_n^\alpha$. -/
noncomputable def nnAlphaFractalOp :
    C(Set.Icc (p 0) (p (Fin.last N)), ℝ) → C(Set.Icc (p 0) (p (Fin.last N)), ℝ) :=
  nnAlphaFractalMap hσ hσc hp hα hn

/-- Definitional equation for `nnAlphaFractalOp`. -/
lemma nnAlphaFractalOp_def :
    nnAlphaFractalOp hσ hσc hp hα hn = nnAlphaFractalMap hσ hσc hp hα hn := by
  rfl

/-- Evaluation of `nnAlphaFractalOp` on $f \in C([p_0, p_N], \mathbb{R})$. -/
@[simp] theorem nnAlphaFractalOp_apply (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    nnAlphaFractalOp hσ hσc hp hα hn f = nnAlphaFractalMap hσ hσc hp hα hn f := by
  rfl

end MapTheory

end NeuralNetworkAlphaFractal

section Theorem3_1

section UniformErrorEstimate

variable {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
  {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
  {α : Fin N → ℝ} (hα : IsRBVerticallyContractive α)
  {n : ℕ} (hn : 0 < n)

/-- Uniform error estimate $\|f_n^\alpha - f\|_\infty \le \frac{|\alpha|_\infty}{1 -
|\alpha|_\infty} \|f - S_{n, \sigma} f\|_\infty$ for `nnAlphaFractalMap`
(Eq. (17)). -/
theorem norm_nnAlphaFractalMap_sub_le_nnInterpMap
    (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    ‖nnAlphaFractalMap hσ hσc hp hα hn f - f‖ ≤
      (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
        ‖f - nnInterpMap m σ hσc (p 0) (p (Fin.last N)) n f‖ := by
  let hab : p 0 ≤ p (Fin.last N) := hp.monotone (Fin.zero_le _)
  let f_ext : ℝ → ℝ := fun u ↦ f (clampIcc hab u)
  have hf_ext : ContinuousOn f_ext (Set.Icc (p 0) (p (Fin.last N))) :=
    (f.continuous.comp (continuous_clampIcc hab)).continuousOn
  let s_ext : ℝ → ℝ := nnInterpEval m σ (p 0) (p (Fin.last N)) n f_ext
  have hs_ext : ContinuousOn s_ext (Set.Icc (p 0) (p (Fin.last N))) :=
    (continuous_nnInterpEval hσc (p 0) (p (Fin.last N)) n f_ext).continuousOn
  have h0 := nnInterpEval_left_eq_of_strictMono hσ hp hn f_ext
  have hN := nnInterpEval_right_eq_of_strictMono hσ hp hn f_ext
  have hbound := norm_alphaFractalMap_sub_le hp hα hs_ext hf_ext h0 hN
  have hf_eq : (⟨_, hf_ext.domRestrict⟩ : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) = f := by
    ext x
    simp [f_ext, clampIcc_of_mem hab x.2]
  have hs_eq : (⟨_, hs_ext.domRestrict⟩ : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) =
      nnInterpMap m σ hσc (p 0) (p (Fin.last N)) n f := by
    ext x
    change nnInterpEval m σ (p 0) (p (Fin.last N)) n f_ext x.1 = _
    exact (nnInterpMap_eq_nnInterpEval hσc hab n f f_ext
      (fun u hu ↦ by simp [f_ext, clampIcc_of_mem hab hu]) x).symm
  have hmap_eq : alphaFractalMap hp hα hs_ext hf_ext h0 hN =
      nnAlphaFractalMap hσ hσc hp hα hn f := by
    ext x
    rfl
  rwa [hmap_eq, hf_eq, hs_eq] at hbound

end UniformErrorEstimate

/-- Uniform convergence $f_n^\alpha \to f$ in $C([p_0, p_N], \mathbb{R})$ as
$|\alpha|_\infty \to 0$ for fixed partition $p$ and neural network base function
$S_{n, \sigma} f$. -/
theorem tendsto_nnAlphaFractalMap_of_maxScale_tendsto_zero {ι : Type*} {l : Filter ι}
    {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {α : ι → Fin N → ℝ} (hα : ∀ k, IsRBVerticallyContractive (α k))
    {n : ℕ} (hn : 0 < n) (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ))
    (htend : Tendsto (fun k ↦ (rbMaxScale (α k) : ℝ)) l (𝓝 0)) :
    Tendsto (fun k ↦ nnAlphaFractalMap hσ hσc hp (hα k) hn f) l (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := ‖f - nnInterpMap m σ hσc (p 0) (p (Fin.last N)) n f‖
  have hbound : Tendsto (fun k ↦ (rbMaxScale (α k) : ℝ) / (1 - (rbMaxScale (α k) : ℝ)) * C)
      l (𝓝 0) := by
    have hden : Tendsto (fun k ↦ 1 - (rbMaxScale (α k) : ℝ)) l (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub htend
    have hdiv : Tendsto (fun k ↦ (rbMaxScale (α k) : ℝ) / (1 - (rbMaxScale (α k) : ℝ)))
        l (𝓝 (0 / (1 - 0))) := htend.div hden (by norm_num)
    simpa using hdiv.mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_nnAlphaFractalMap_sub_le_nnInterpMap hσ hσc hp (hα k) hn f)

/-- Uniform convergence `TendstoUniformlyOn` of `nnAlphaFractalFun` to $f$ on $[p_0, p_N]$ as
$|\alpha|_\infty \to 0$. -/
theorem tendstoUniformlyOn_nnAlphaFractalFun_of_maxScale_tendsto_zero {ι : Type*} {l : Filter ι}
    {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {α : ι → Fin N → ℝ} (hα : ∀ k, IsRBVerticallyContractive (α k))
    {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (htend : Tendsto (fun k ↦ (rbMaxScale (α k) : ℝ)) l (𝓝 0)) :
    TendstoUniformlyOn (fun k ↦ nnAlphaFractalFun hσ hσc hp (hα k) hn hf)
      f l (Set.Icc (p 0) (p (Fin.last N))) := by
  simpa only [nnAlphaFractalFun_def] using
    tendstoUniformlyOn_alphaFractalFun_of_maxScale_tendsto_zero hp hα
      (continuous_nnInterpEval hσc (p 0) (p (Fin.last N)) n f).continuousOn hf
      (nnInterpEval_left_eq_of_strictMono hσ hp hn f)
      (nnInterpEval_right_eq_of_strictMono hσ hp hn f) htend

end Theorem3_1

section Theorem3_2

section ErrorBounds

variable {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
  {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
  {α : Fin N → ℝ} (hα : IsRBVerticallyContractive α)
  {n : ℕ} (hn : 0 < n)

/-- Quantitative modulus-of-continuity uniform error bound for `nnAlphaFractalMap`:
$\|f_n^\alpha - f\|_\infty \le \frac{|\alpha|_\infty}{1 - |\alpha|_\infty}
\omega\bigl(f, \frac{p_N - p_0}{n}\bigr)$. -/
theorem norm_nnAlphaFractalMap_sub_le (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    ‖nnAlphaFractalMap hσ hσc hp hα hn f - f‖ ≤
      (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
        Metric.modulusOfContinuity f ((p (Fin.last N) - p 0) / n) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  have h1M_pos : 0 < 1 - (rbMaxScale α : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (rbMaxScale_lt_one hα))
  have hM_nonneg : 0 ≤ (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) :=
    div_nonneg (rbMaxScale α).coe_nonneg h1M_pos.le
  exact (norm_nnAlphaFractalMap_sub_le_nnInterpMap hσ hσc hp hα hn f).trans
    (mul_le_mul_of_nonneg_left (norm_sub_nnInterpMap_le_modulus hσ hσc hab hn f) hM_nonneg)

/-- Pointwise quantitative modulus-of-continuity error bound for `nnAlphaFractalFun` on
$[p_0, p_N]$: $|f_n^\alpha(x) - f(x)| \le \frac{|\alpha|_\infty}{1 - |\alpha|_\infty}
\omega_{[p_0, p_N]}\bigl(f, \frac{p_N - p_0}{n}\bigr)$. -/
theorem abs_nnAlphaFractalFun_sub_le {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    {x : ℝ} (hx : x ∈ Set.Icc (p 0) (p (Fin.last N))) :
    |nnAlphaFractalFun hσ hσc hp hα hn hf x - f x| ≤
      (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
        Metric.modulusOfContinuityOn f (Set.Icc (p 0) (p (Fin.last N)))
          ((p (Fin.last N) - p 0) / n) := by
  let fC : C(Set.Icc (p 0) (p (Fin.last N)), ℝ) := ⟨_, hf.domRestrict⟩
  have hval : nnAlphaFractalMap hσ hσc hp hα hn fC ⟨x, hx⟩ =
      nnAlphaFractalFun hσ hσc hp hα hn hf x :=
    nnAlphaFractalMap_eq_nnAlphaFractalFun hσ hσc hp hα hn fC f hf (fun _ _ ↦ rfl) ⟨x, hx⟩
  have hpt : |nnAlphaFractalFun hσ hσc hp hα hn hf x - f x| ≤
      ‖nnAlphaFractalMap hσ hσc hp hα hn fC - fC‖ := by
    have hcoe := (nnAlphaFractalMap hσ hσc hp hα hn fC - fC).norm_coe_le_norm ⟨x, hx⟩
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hval] at hcoe
    exact hcoe
  have hmod : Metric.modulusOfContinuity fC ((p (Fin.last N) - p 0) / n) =
      Metric.modulusOfContinuityOn f (Set.Icc (p 0) (p (Fin.last N)))
        ((p (Fin.last N) - p 0) / n) := by
    rw [← Metric.modulusOfContinuity_comp_subtype (Set.Icc (p 0) (p (Fin.last N)))]
    rfl
  exact hpt.trans ((norm_nnAlphaFractalMap_sub_le hσ hσc hp hα hn fC).trans_eq (by rw [hmod]))

end ErrorBounds

section Convergence

variable {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
  {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
  {α : Fin N → ℝ} (hα : IsRBVerticallyContractive α)

/-- Uniform convergence $f_n^\alpha \to f$ in $C([p_0, p_N], \mathbb{R})$ as $n \to \infty$ for
every contractive scaling vector $\alpha$. -/
theorem tendsto_nnAlphaFractalMap (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    Tendsto (fun n : ℕ ↦ nnAlphaFractalMap hσ hσc hp hα (Nat.succ_pos n) f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  have hstep_pos : ∀ n : ℕ, 0 < (p (Fin.last N) - p 0) / ((n + 1 : ℕ) : ℝ) := fun n ↦
    div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hnat_succ : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hstep_lim :
      Tendsto (fun n : ℕ ↦ (p (Fin.last N) - p 0) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop hnat_succ) (Eventually.of_forall hstep_pos)
  have : CompactSpace (Set.Icc (p 0) (p (Fin.last N))) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hmod_lim : Tendsto
      (fun n : ℕ ↦ Metric.modulusOfContinuity f ((p (Fin.last N) - p 0) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) :=
    (Metric.tendsto_modulusOfContinuity_of_compactSpace f).comp hstep_lim
  let C : ℝ := (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ))
  have hbound : Tendsto
      (fun n : ℕ ↦
        C * Metric.modulusOfContinuity f ((p (Fin.last N) - p 0) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa using hmod_lim.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun n ↦ ?_) hbound
  exact norm_nnAlphaFractalMap_sub_le hσ hσc hp hα (Nat.succ_pos n) f

/-- Uniform convergence $f_n^\alpha \to f$ in $C([p_0, p_N], \mathbb{R})$ indexed over
$n \in \mathbb{N}^+$. -/
theorem tendsto_nnAlphaFractalMap_pnat (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    Tendsto (fun n : ℕ+ ↦ nnAlphaFractalMap hσ hσc hp hα n.pos f) atTop (𝓝 f) := by
  have hsucc : Tendsto (fun n : ℕ+ ↦ (n : ℕ) - 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      eventually_atTop.mpr ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ by
        have hn' : b + 1 ≤ (n : ℕ) := hn
        omega⟩
  have hcomp := (tendsto_nnAlphaFractalMap hσ hσc hp hα f).comp hsucc
  refine hcomp.congr fun n ↦ ?_
  have hsub : (n : ℕ) - 1 + 1 = (n : ℕ) := Nat.sub_add_cancel n.pos
  simp only [Function.comp_apply]
  congr 1

/-- Uniform convergence `TendstoUniformlyOn` of `nnAlphaFractalFun` to $f$ on $[p_0, p_N]$ as
$n \to \infty$. -/
theorem tendstoUniformlyOn_nnAlphaFractalFun {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N)))) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ nnAlphaFractalFun hσ hσc hp hα (Nat.succ_pos n) hf)
      f atTop (Set.Icc (p 0) (p (Fin.last N))) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let fC : C(Set.Icc (p 0) (p (Fin.last N)), ℝ) := ⟨_, hf.domRestrict⟩
  have hlim := (Metric.tendsto_nhds.mp (tendsto_nnAlphaFractalMap hσ hσc hp hα fC)) ε hε
  refine hlim.mono fun n hn x hx ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]
  have hval : nnAlphaFractalMap hσ hσc hp hα (Nat.succ_pos n) fC ⟨x, hx⟩ =
      nnAlphaFractalFun hσ hσc hp hα (Nat.succ_pos n) hf x :=
    nnAlphaFractalMap_eq_nnAlphaFractalFun hσ hσc hp hα (Nat.succ_pos n) fC f hf
      (fun _ _ ↦ rfl) ⟨x, hx⟩
  have hpt : |nnAlphaFractalFun hσ hσc hp hα (Nat.succ_pos n) hf x - f x| ≤
      dist (nnAlphaFractalMap hσ hσc hp hα (Nat.succ_pos n) fC) fC := by
    have hdist := ContinuousMap.dist_apply_le_dist
      (f := nnAlphaFractalMap hσ hσc hp hα (Nat.succ_pos n) fC) (g := fC) ⟨x, hx⟩
    rw [Real.dist_eq, hval] at hdist
    exact hdist
  exact hpt.trans_lt hn

end Convergence

end Theorem3_2

section Theorem3_3

section LinearityAndBoundedness

variable {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
  {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
  {α : Fin N → ℝ} (hα : IsRBVerticallyContractive α)
  {n : ℕ} (hn : 0 < n)

/-- Pointwise additivity of `nnAlphaFractalFun` on $[p_0, p_N]$ proved via fixed-point
uniqueness of the self-referential functional equation. -/
theorem nnAlphaFractalFun_add {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (hg : ContinuousOn g (Set.Icc (p 0) (p (Fin.last N)))) :
    EqOn (nnAlphaFractalFun hσ hσc hp hα hn (hf.add hg))
      (nnAlphaFractalFun hσ hσc hp hα hn hf + nnAlphaFractalFun hσ hσc hp hα hn hg)
      (Set.Icc (p 0) (p (Fin.last N))) := by
  refine EqOn.symm ?_
  rw [eqOn_nnAlphaFractalFun_iff hσ hσc hp hα hn (hf.add hg)
    ((continuousOn_nnAlphaFractalFun hσ hσc hp hα hn hf).add
      (continuousOn_nnAlphaFractalFun hσ hσc hp hα hn hg))]
  intro i t ht
  simp only [Pi.add_apply, nnInterpEval_add]
  rw [nnAlphaFractalFun_fifSubMap_eq hσ hσc hp hα hn hf i ht,
    nnAlphaFractalFun_fifSubMap_eq hσ hσc hp hα hn hg i ht]
  ring

/-- Pointwise scalar homogeneity of `nnAlphaFractalFun` on $[p_0, p_N]$ proved via fixed-point
uniqueness of the self-referential functional equation. -/
theorem nnAlphaFractalFun_smul (c : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N)))) :
    EqOn (nnAlphaFractalFun hσ hσc hp hα hn (hf.const_smul c))
      (c • nnAlphaFractalFun hσ hσc hp hα hn hf) (Set.Icc (p 0) (p (Fin.last N))) := by
  refine EqOn.symm ?_
  rw [eqOn_nnAlphaFractalFun_iff hσ hσc hp hα hn (hf.const_smul c)
    ((continuousOn_nnAlphaFractalFun hσ hσc hp hα hn hf).const_smul c)]
  intro i t ht
  simp only [Pi.smul_apply, smul_eq_mul, nnInterpEval_smul]
  rw [nnAlphaFractalFun_fifSubMap_eq hσ hσc hp hα hn hf i ht]
  ring

/-- Additivity of `nnAlphaFractalMap` on $C([p_0, p_N], \mathbb{R})$. -/
theorem nnAlphaFractalMap_add (f g : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    nnAlphaFractalMap hσ hσc hp hα hn (f + g) =
      nnAlphaFractalMap hσ hσc hp hα hn f + nnAlphaFractalMap hσ hσc hp hα hn g := by
  ext x
  let hab : p 0 ≤ p (Fin.last N) := hp.monotone (Fin.zero_le _)
  let f_ext : ℝ → ℝ := fun u ↦ f (clampIcc hab u)
  let g_ext : ℝ → ℝ := fun u ↦ g (clampIcc hab u)
  have hf_ext : ContinuousOn f_ext (Set.Icc (p 0) (p (Fin.last N))) :=
    (f.continuous.comp (continuous_clampIcc hab)).continuousOn
  have hg_ext : ContinuousOn g_ext (Set.Icc (p 0) (p (Fin.last N))) :=
    (g.continuous.comp (continuous_clampIcc hab)).continuousOn
  rw [ContinuousMap.add_apply,
    nnAlphaFractalMap_eq_nnAlphaFractalFun hσ hσc hp hα hn (f + g) (f_ext + g_ext)
      (hf_ext.add hg_ext) (fun u hu ↦ by
        simp only [Pi.add_apply, ContinuousMap.add_apply, f_ext, g_ext,
          clampIcc_of_mem hab hu]) x,
    nnAlphaFractalFun_add hσ hσc hp hα hn hf_ext hg_ext x.2]
  rfl

/-- Scalar homogeneity of `nnAlphaFractalMap` on $C([p_0, p_N], \mathbb{R})$. -/
theorem nnAlphaFractalMap_smul (c : ℝ) (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    nnAlphaFractalMap hσ hσc hp hα hn (c • f) =
      c • nnAlphaFractalMap hσ hσc hp hα hn f := by
  ext x
  let hab : p 0 ≤ p (Fin.last N) := hp.monotone (Fin.zero_le _)
  let f_ext : ℝ → ℝ := fun u ↦ f (clampIcc hab u)
  have hf_ext : ContinuousOn f_ext (Set.Icc (p 0) (p (Fin.last N))) :=
    (f.continuous.comp (continuous_clampIcc hab)).continuousOn
  rw [ContinuousMap.smul_apply, smul_eq_mul,
    nnAlphaFractalMap_eq_nnAlphaFractalFun hσ hσc hp hα hn (c • f) (c • f_ext)
      (hf_ext.const_smul c) (fun u hu ↦ by
        simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, f_ext,
          clampIcc_of_mem hab hu]) x,
    nnAlphaFractalFun_smul hσ hσc hp hα hn c hf_ext x.2]
  rfl

/-- Operator norm estimate for `nnAlphaFractalMap` in terms of $\|Id - S_{n, \sigma}\|$. -/
theorem norm_nnAlphaFractalMap_le_opNorm (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    ‖nnAlphaFractalMap hσ hσc hp hα hn f‖ ≤
      (1 + (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
        ‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
          nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖) * ‖f‖ := by
  have h1M_pos : 0 < 1 - (rbMaxScale α : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (rbMaxScale_lt_one hα))
  have hM_nonneg : 0 ≤ (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) :=
    div_nonneg (rbMaxScale α).coe_nonneg h1M_pos.le
  have htri : ‖nnAlphaFractalMap hσ hσc hp hα hn f‖ ≤
      ‖f‖ + ‖nnAlphaFractalMap hσ hσc hp hα hn f - f‖ := by
    calc ‖nnAlphaFractalMap hσ hσc hp hα hn f‖
        = ‖(nnAlphaFractalMap hσ hσc hp hα hn f - f) + f‖ := by abel_nf
      _ ≤ ‖nnAlphaFractalMap hσ hσc hp hα hn f - f‖ + ‖f‖ := norm_add_le _ _
      _ = ‖f‖ + ‖nnAlphaFractalMap hσ hσc hp hα hn f - f‖ := add_comm _ _
  have hop : ‖f - nnInterpMap m σ hσc (p 0) (p (Fin.last N)) n f‖ ≤
      ‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
        nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖ * ‖f‖ := by
    simpa [ContinuousLinearMap.id_apply, nnInterpCLM_apply] using
      (ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
        nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n).le_opNorm f
  calc ‖nnAlphaFractalMap hσ hσc hp hα hn f‖
      ≤ ‖f‖ + ‖nnAlphaFractalMap hσ hσc hp hα hn f - f‖ := htri
    _ ≤ ‖f‖ + (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
          ‖f - nnInterpMap m σ hσc (p 0) (p (Fin.last N)) n f‖ :=
        add_le_add_right (norm_nnAlphaFractalMap_sub_le_nnInterpMap hσ hσc hp hα hn f) _
    _ ≤ ‖f‖ + (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
          (‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
            nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖ * ‖f‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hop hM_nonneg) _
    _ = (1 + (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
          ‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
            nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖) * ‖f‖ := by ring

/-- The neural network $\alpha$-fractal operator as a bounded linear operator
$\mathfrak{J}_n^\alpha : C([p_0, p_N], \mathbb{R}) \to_L C([p_0, p_N], \mathbb{R})$. -/
noncomputable def nnAlphaFractalCLM :
    C(Set.Icc (p 0) (p (Fin.last N)), ℝ) →L[ℝ] C(Set.Icc (p 0) (p (Fin.last N)), ℝ) :=
  LinearMap.mkContinuous
    { toFun := nnAlphaFractalMap hσ hσc hp hα hn
      map_add' := nnAlphaFractalMap_add hσ hσc hp hα hn
      map_smul' := nnAlphaFractalMap_smul hσ hσc hp hα hn }
    (1 + (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
      ‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
        nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖)
    (norm_nnAlphaFractalMap_le_opNorm hσ hσc hp hα hn)

/-- Definitional equation for `nnAlphaFractalCLM`. -/
lemma nnAlphaFractalCLM_def :
    ⇑(nnAlphaFractalCLM hσ hσc hp hα hn) = nnAlphaFractalMap hσ hσc hp hα hn := by
  rfl

/-- Evaluation of `nnAlphaFractalCLM` on $f \in C([p_0, p_N], \mathbb{R})$. -/
@[simp] theorem nnAlphaFractalCLM_apply (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    nnAlphaFractalCLM hσ hσc hp hα hn f = nnAlphaFractalMap hσ hσc hp hα hn f := by
  rfl

/-- Operator-norm bound for `nnAlphaFractalCLM` in terms of $\|Id - S_{n, \sigma}\|$:
$\|\mathfrak{J}_n^\alpha\| \le 1 + \frac{|\alpha|_\infty}{1 - |\alpha|_\infty}
\|Id - S_{n, \sigma}\|$. -/
theorem norm_nnAlphaFractalCLM_le :
    ‖nnAlphaFractalCLM hσ hσc hp hα hn‖ ≤
      1 + (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
        ‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
          nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖ := by
  refine LinearMap.mkContinuous_norm_le _ ?_ _
  have h1M_pos : 0 < 1 - (rbMaxScale α : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (rbMaxScale_lt_one hα))
  have hM_nonneg : 0 ≤ (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) :=
    div_nonneg (rbMaxScale α).coe_nonneg h1M_pos.le
  exact add_nonneg zero_le_one
    (mul_nonneg hM_nonneg
      (norm_nonneg (ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
        nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n)))

/-- Explicit uniform operator-norm bound
$\|\mathfrak{J}_n^\alpha\| \le \frac{1 + |\alpha|_\infty}{1 - |\alpha|_\infty}$
derived directly from $\|S_{n, \sigma}\| \le 1$. -/
theorem norm_nnAlphaFractalCLM_le_div :
    ‖nnAlphaFractalCLM hσ hσc hp hα hn‖ ≤
      (1 + (rbMaxScale α : ℝ)) / (1 - (rbMaxScale α : ℝ)) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  have hS_le : ‖nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖ ≤ 1 :=
    norm_nnInterpCLM_le_one hσ hσc hab hn
  have hid_le :
      ‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
        nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖ ≤ 2 := by
    calc ‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
          nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖
        ≤ ‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ))‖ +
            ‖nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖ :=
          norm_sub_le (ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)))
            (nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n)
      _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le hS_le
      _ = 2 := by norm_num
  have h1M_pos : 0 < 1 - (rbMaxScale α : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (rbMaxScale_lt_one hα))
  have hM_nonneg : 0 ≤ (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) :=
    div_nonneg (rbMaxScale α).coe_nonneg h1M_pos.le
  calc ‖nnAlphaFractalCLM hσ hσc hp hα hn‖
      ≤ 1 + (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
          ‖ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
            nnInterpCLM m σ hσc (p 0) (p (Fin.last N)) n‖ :=
        norm_nnAlphaFractalCLM_le hσ hσc hp hα hn
    _ ≤ 1 + (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) * 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hid_le hM_nonneg) 1
    _ = (1 + (rbMaxScale α : ℝ)) / (1 - (rbMaxScale α : ℝ)) := by
        have h1M_ne : 1 - (rbMaxScale α : ℝ) ≠ 0 := h1M_pos.ne'
        field_simp
        ring

end LinearityAndBoundedness

/-- The zero scaling vector is vertically contractive. -/
theorem isRBVerticallyContractive_zero (N : ℕ) :
    IsRBVerticallyContractive (0 : Fin N → ℝ) := fun _ ↦ by simp

/-- Reduction of `nnAlphaFractalMap` to the identity when $\alpha = 0$. -/
theorem nnAlphaFractalMap_zero {m : ℝ} {σ : ℝ → ℝ}
    (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (h0 : IsRBVerticallyContractive (0 : Fin N → ℝ))
    {n : ℕ} (hn : 0 < n) (f : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) :
    nnAlphaFractalMap hσ hσc hp h0 hn f = f := by
  ext x
  have hx_u : x.1 ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) :=
    (iUnion_Icc_eq_Icc hp.monotone).symm ▸ x.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx_u
  let hab : p 0 ≤ p (Fin.last N) := hp.monotone (Fin.zero_le _)
  let f_ext : ℝ → ℝ := fun u ↦ f (clampIcc hab u)
  have hf_ext : ContinuousOn f_ext (Set.Icc (p 0) (p (Fin.last N))) :=
    (f.continuous.comp (continuous_clampIcc hab)).continuousOn
  rw [nnAlphaFractalMap_eq_nnAlphaFractalFun hσ hσc hp h0 hn f f_ext hf_ext
      (fun u hu ↦ by simp [f_ext, clampIcc_of_mem hab hu]) x,
    nnAlphaFractalFun_eq_on_Icc hσ hσc hp h0 hn hf_ext i hi]
  simp [f_ext, clampIcc_of_mem hab x.2]

/-- Reduction of `nnAlphaFractalCLM` to the identity operator when $\alpha = 0$. -/
theorem nnAlphaFractalCLM_zero {m : ℝ} {σ : ℝ → ℝ}
    (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (h0 : IsRBVerticallyContractive (0 : Fin N → ℝ))
    {n : ℕ} (hn : 0 < n) :
    nnAlphaFractalCLM hσ hσc hp h0 hn =
      ContinuousLinearMap.id ℝ (C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) := by
  ext f x
  simp [nnAlphaFractalMap_zero hσ hσc hp h0 hn f]

end Theorem3_3

section DiscreteNeuralNetworkFIF

/-- Left-endpoint matching $S_{n, \sigma}(f, x_0) = S_{N, \sigma}(f, x_0)$ on a uniform
partition. -/
theorem nnInterpEval_uniformPartition_zero_eq {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {a b : ℝ} (hab : a < b) {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (f : ℝ → ℝ) :
    nnInterpEval m σ a b n f (uniformPartition a b N 0) =
      nnInterpEval m σ a b N f (uniformPartition a b N 0) := by
  rw [uniformPartition_zero]
  have h1 : nnInterpEval m σ a b n f a = f a := by
    simpa [uniformNode_zero] using nnInterpEval_node hσ hab hn f (Nat.zero_le n)
  have h2 : nnInterpEval m σ a b N f a = f a := by
    simpa [uniformNode_zero] using nnInterpEval_node hσ hab hN f (Nat.zero_le N)
  rw [h1, h2]

/-- Right-endpoint matching $S_{n, \sigma}(f, x_N) = S_{N, \sigma}(f, x_N)$ on a uniform
partition. -/
theorem nnInterpEval_uniformPartition_last_eq {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {a b : ℝ} (hab : a < b) {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (f : ℝ → ℝ) :
    nnInterpEval m σ a b n f (uniformPartition a b N (Fin.last N)) =
      nnInterpEval m σ a b N f (uniformPartition a b N (Fin.last N)) := by
  rw [uniformPartition_last a b hN]
  have h1 : nnInterpEval m σ a b n f b = f b := by
    simpa [uniformNode_self _ _ hn.ne'] using nnInterpEval_node hσ hab hn f le_rfl
  have h2 : nnInterpEval m σ a b N f b = f b := by
    simpa [uniformNode_self _ _ hN.ne'] using nnInterpEval_node hσ hab hN f le_rfl
  rw [h1, h2]

section DiscreteTheory

variable {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
  {a b : ℝ} (hab : a < b) {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
  {α : Fin N → ℝ} (hα : IsRBVerticallyContractive α)

/-- Discrete neural network $\alpha$-fractal interpolation function $f_{n, N}^\alpha :
\mathbb{R} \to \mathbb{R}$ constructed on `uniformPartition a b N` with height function
$h = S_{N, \sigma}(f, \cdot)$ and base function $\ss = S_{n, \sigma}(f, \cdot)$. -/
noncomputable def discreteNNAlphaFractalFun (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let : NeZero N := ⟨hN.ne'⟩
  alphaFractalFun (strictMono_uniformPartition hab N) hα
    (continuous_nnInterpEval hσc a b n f).continuousOn
    (continuous_nnInterpEval hσc a b N f).continuousOn
    (nnInterpEval_uniformPartition_zero_eq hσ hab hn hN f)
    (nnInterpEval_uniformPartition_last_eq hσ hab hn hN f) x

/-- Definitional equation for `discreteNNAlphaFractalFun`. -/
lemma discreteNNAlphaFractalFun_def (f : ℝ → ℝ) :
    discreteNNAlphaFractalFun hσ hσc hab hn hN hα f =
      let : NeZero N := ⟨hN.ne'⟩
      alphaFractalFun (strictMono_uniformPartition hab N) hα
        (continuous_nnInterpEval hσc a b n f).continuousOn
        (continuous_nnInterpEval hσc a b N f).continuousOn
        (nnInterpEval_uniformPartition_zero_eq hσ hab hn hN f)
        (nnInterpEval_uniformPartition_last_eq hσ hab hn hN f) := by
  rfl

/-- Pointwise unfolding of `discreteNNAlphaFractalFun` in terms of `alphaFractalFun`. -/
@[simp] theorem discreteNNAlphaFractalFun_apply (f : ℝ → ℝ) (x : ℝ) :
    discreteNNAlphaFractalFun hσ hσc hab hn hN hα f x =
      let : NeZero N := ⟨hN.ne'⟩
      alphaFractalFun (strictMono_uniformPartition hab N) hα
        (continuous_nnInterpEval hσc a b n f).continuousOn
        (continuous_nnInterpEval hσc a b N f).continuousOn
        (nnInterpEval_uniformPartition_zero_eq hσ hab hn hN f)
        (nnInterpEval_uniformPartition_last_eq hσ hab hn hN f) x := by
  rfl

/-- Global continuity of `discreteNNAlphaFractalFun` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_discreteNNAlphaFractalFun (f : ℝ → ℝ) :
    Continuous (discreteNNAlphaFractalFun hσ hσc hab hn hN hα f) := by
  let : NeZero N := ⟨hN.ne'⟩
  rw [discreteNNAlphaFractalFun_def]
  exact continuous_alphaFractalFun (strictMono_uniformPartition hab N) hα _ _ _ _

/-- Node interpolation $f_{n, N}^\alpha(x_k) = f(x_k)$ for all $k \in \mathrm{Fin}\,(N + 1)$. -/
theorem discreteNNAlphaFractalFun_node (f : ℝ → ℝ) (k : Fin (N + 1)) :
    discreteNNAlphaFractalFun hσ hσc hab hn hN hα f (uniformPartition a b N k) =
      f (uniformPartition a b N k) := by
  let : NeZero N := ⟨hN.ne'⟩
  rw [discreteNNAlphaFractalFun_apply, alphaFractalFun_node]
  exact nnInterpEval_node hσ hab hN f (Fin.is_le k)

/-- Subinterval self-referential functional equation for `discreteNNAlphaFractalFun`:
$f_{n, N}^\alpha(x) = \alpha_i f_{n, N}^\alpha(\mathcal{L}_i^{-1}(x)) + S_{N, \sigma}(f, x) -
\alpha_i S_{n, \sigma}(f, \mathcal{L}_i^{-1}(x))$ for $x \in [x_i, x_{i+1}]$. -/
theorem discreteNNAlphaFractalFun_eq_on_Icc (f : ℝ → ℝ) (i : Fin N) {x : ℝ}
    (hx : x ∈ Set.Icc (uniformPartition a b N i.castSucc) (uniformPartition a b N i.succ)) :
    discreteNNAlphaFractalFun hσ hσc hab hn hN hα f x =
      α i * discreteNNAlphaFractalFun hσ hσc hab hn hN hα f
          (fifSubInvMap (uniformPartition a b N) i x) +
        nnInterpEval m σ a b N f x -
        α i * nnInterpEval m σ a b n f (fifSubInvMap (uniformPartition a b N) i x) := by
  let : NeZero N := ⟨hN.ne'⟩
  rw [discreteNNAlphaFractalFun_apply, discreteNNAlphaFractalFun_apply]
  exact alphaFractalFun_eq_on_Icc (strictMono_uniformPartition hab N) hα _ _ _ _ i hx

/-- Domain self-referential functional equation for `discreteNNAlphaFractalFun`:
$f_{n, N}^\alpha(\mathcal{L}_i(t)) = \alpha_i f_{n, N}^\alpha(t) +
S_{N, \sigma}(f, \mathcal{L}_i(t)) - \alpha_i S_{n, \sigma}(f, t)$ for $t \in [a, b]$. -/
theorem discreteNNAlphaFractalFun_fifSubMap_eq (f : ℝ → ℝ) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    discreteNNAlphaFractalFun hσ hσc hab hn hN hα f
        (fifSubMap (uniformPartition a b N) i t) =
      α i * discreteNNAlphaFractalFun hσ hσc hab hn hN hα f t +
        nnInterpEval m σ a b N f (fifSubMap (uniformPartition a b N) i t) -
        α i * nnInterpEval m σ a b n f t := by
  let : NeZero N := ⟨hN.ne'⟩
  rw [discreteNNAlphaFractalFun_apply, discreteNNAlphaFractalFun_apply]
  have ht' : t ∈ Set.Icc (uniformPartition a b N 0) (uniformPartition a b N (Fin.last N)) := by
    rwa [Icc_uniformPartition a b hN]
  exact alphaFractalFun_fifSubMap_eq (strictMono_uniformPartition hab N) hα _ _ _ _ i ht'

/-- Congruence of `discreteNNAlphaFractalFun` on $[a, b]$ under agreement of the target function
on $[a, b]$. -/
theorem eqOn_discreteNNAlphaFractalFun_of_eqOn {f g : ℝ → ℝ} (hfg : EqOn f g (Set.Icc a b)) :
    EqOn (discreteNNAlphaFractalFun hσ hσc hab hn hN hα f)
      (discreteNNAlphaFractalFun hσ hσc hab hn hN hα g) (Set.Icc a b) := by
  let : NeZero N := ⟨hN.ne'⟩
  intro x hx
  have hx' : x ∈ Set.Icc (uniformPartition a b N 0) (uniformPartition a b N (Fin.last N)) := by
    rwa [Icc_uniformPartition a b hN]
  rw [discreteNNAlphaFractalFun_apply]
  refine (eqOn_alphaFractalFun_iff (strictMono_uniformPartition hab N) hα
    (continuous_nnInterpEval hσc a b n g).continuousOn
    (continuous_nnInterpEval hσc a b N g).continuousOn
    (nnInterpEval_uniformPartition_zero_eq hσ hab hn hN g)
    (nnInterpEval_uniformPartition_last_eq hσ hab hn hN g)
    (continuous_discreteNNAlphaFractalFun hσ hσc hab hn hN hα f).continuousOn).mpr
    (fun i t ht ↦ ?_) hx'
  have ht_ab : t ∈ Set.Icc a b := by rwa [← Icc_uniformPartition a b hN]
  rw [discreteNNAlphaFractalFun_fifSubMap_eq hσ hσc hab hn hN hα f i ht_ab,
    nnInterpEval_eq_of_eqOn hab.le N hfg _,
    nnInterpEval_eq_of_eqOn hab.le n hfg t]

/-- Bundled discrete neural network $\alpha$-fractal interpolation function
$f_{n, N}^\alpha \in C([a, b], \mathbb{R})$ acting on $f \in C([a, b], \mathbb{R})$. -/
noncomputable def discreteNNAlphaFractalMap (f : C(Set.Icc a b, ℝ)) : C(Set.Icc a b, ℝ) :=
  ⟨(Set.Icc a b).domRestrict
    (discreteNNAlphaFractalFun hσ hσc hab hn hN hα (fun u ↦ f (clampIcc hab.le u))),
    (continuous_discreteNNAlphaFractalFun hσ hσc hab hn hN hα _).continuousOn.domRestrict⟩

/-- Definitional equation for `discreteNNAlphaFractalMap`. -/
lemma discreteNNAlphaFractalMap_def (f : C(Set.Icc a b, ℝ)) :
    discreteNNAlphaFractalMap hσ hσc hab hn hN hα f =
      ⟨(Set.Icc a b).domRestrict
        (discreteNNAlphaFractalFun hσ hσc hab hn hN hα (fun u ↦ f (clampIcc hab.le u))),
        (continuous_discreteNNAlphaFractalFun hσ hσc hab hn hN hα
          _).continuousOn.domRestrict⟩ := by
  rfl

/-- Pointwise evaluation of `discreteNNAlphaFractalMap`. -/
@[simp] theorem discreteNNAlphaFractalMap_apply (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    discreteNNAlphaFractalMap hσ hσc hab hn hN hα f x =
      discreteNNAlphaFractalFun hσ hσc hab hn hN hα
        (fun u ↦ f (clampIcc hab.le u)) x.1 := by
  rfl

/-- Agreement of `discreteNNAlphaFractalMap` with `discreteNNAlphaFractalFun` on $[a, b]$ for
any real extension of $f$. -/
theorem discreteNNAlphaFractalMap_eq_discreteNNAlphaFractalFun (f : C(Set.Icc a b, ℝ))
    (g : ℝ → ℝ) (hfg : ∀ u (hu : u ∈ Set.Icc a b), g u = f ⟨u, hu⟩) (x : Set.Icc a b) :
    discreteNNAlphaFractalMap hσ hσc hab hn hN hα f x =
      discreteNNAlphaFractalFun hσ hσc hab hn hN hα g x.1 := by
  rw [discreteNNAlphaFractalMap_apply]
  refine eqOn_discreteNNAlphaFractalFun_of_eqOn hσ hσc hab hn hN hα (fun u hu ↦ ?_) x.2
  rw [clampIcc_of_mem hab.le hu, hfg u hu]

/-- Node interpolation for `discreteNNAlphaFractalMap`: $f_{n, N}^\alpha(x_k) = f(x_k)$ for
all $k \in \mathrm{Fin}\,(N + 1)$. -/
theorem discreteNNAlphaFractalMap_node (f : C(Set.Icc a b, ℝ)) (k : Fin (N + 1)) :
    discreteNNAlphaFractalMap hσ hσc hab hn hN hα f
        ⟨uniformPartition a b N k, uniformPartition_mem_Icc hab.le N k⟩ =
      f ⟨uniformPartition a b N k, uniformPartition_mem_Icc hab.le N k⟩ := by
  rw [discreteNNAlphaFractalMap_apply, discreteNNAlphaFractalFun_node,
    clampIcc_of_mem hab.le (uniformPartition_mem_Icc hab.le N k)]

/-- Membership of `discreteNNAlphaFractalMap` in $X_{f(a)}^{f(b)}$. -/
theorem discreteNNAlphaFractalMap_mem_endpointInterpSpace (f : C(Set.Icc a b, ℝ)) :
    discreteNNAlphaFractalMap hσ hσc hab hn hN hα f ∈
      endpointInterpSpace a b
        (f ⟨a, left_mem_Icc.mpr hab.le⟩) (f ⟨b, right_mem_Icc.mpr hab.le⟩) := by
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
  · have h0 := discreteNNAlphaFractalMap_node hσ hσc hab hn hN hα f 0
    have hpt : (⟨uniformPartition a b N 0, uniformPartition_mem_Icc hab.le N 0⟩ :
        Set.Icc a b) = ⟨a, ha⟩ := Subtype.ext (uniformPartition_zero a b N)
    simpa only [hpt] using h0
  · have hlast := discreteNNAlphaFractalMap_node hσ hσc hab hn hN hα f (Fin.last N)
    have hpt : (⟨uniformPartition a b N (Fin.last N),
        uniformPartition_mem_Icc hab.le N (Fin.last N)⟩ : Set.Icc a b) = ⟨b, hb⟩ :=
      Subtype.ext (uniformPartition_last a b hN)
    simpa only [hpt] using hlast

/-- Uniform error estimate for `discreteNNAlphaFractalMap` in terms of
$\|f - S_{n, \sigma} f\|_\infty$ and $\|S_{N, \sigma} f - f\|_\infty$:
$\|f_{n, N}^\alpha - f\|_\infty \le \frac{|\alpha|_\infty}{1 - |\alpha|_\infty}
\|f - S_{n, \sigma} f\|_\infty + \frac{1}{1 - |\alpha|_\infty} \|S_{N, \sigma} f - f\|_\infty$. -/
theorem norm_discreteNNAlphaFractalMap_sub_le_nnInterpMap (f : C(Set.Icc a b, ℝ)) :
    ‖discreteNNAlphaFractalMap hσ hσc hab hn hN hα f - f‖ ≤
      (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
          ‖f - nnInterpMap m σ hσc a b n f‖ +
        1 / (1 - (rbMaxScale α : ℝ)) *
          ‖nnInterpMap m σ hσc a b N f - f‖ := by
  let : NeZero N := ⟨hN.ne'⟩
  let f_ext : ℝ → ℝ := fun u ↦ f (clampIcc hab.le u)
  let fαC := discreteNNAlphaFractalMap hσ hσc hab hn hN hα f
  let hC := nnInterpMap m σ hσc a b N f
  let sC := nnInterpMap m σ hσc a b n f
  let M : ℝ := (rbMaxScale α : ℝ)
  have hM_nonneg : 0 ≤ M := (rbMaxScale α).coe_nonneg
  have hM_lt : M < 1 := rbMaxScale_lt_one hα
  have h1M_pos : 0 < 1 - M := sub_pos.mpr hM_lt
  have hp : StrictMono (uniformPartition a b N) := strictMono_uniformPartition hab N
  have hpt : ∀ x : Set.Icc a b,
      ‖(fαC - f) x‖ ≤ M * (‖fαC - f‖ + ‖f - sC‖) + ‖hC - f‖ := by
    intro x
    have hx_p : x.1 ∈
        Set.Icc (uniformPartition a b N 0) (uniformPartition a b N (Fin.last N)) := by
      rw [Icc_uniformPartition a b hN]
      exact x.2
    have hx_u : x.1 ∈ ⋃ i : Fin N,
        Set.Icc (uniformPartition a b N i.castSucc) (uniformPartition a b N i.succ) :=
      (iUnion_Icc_eq_Icc hp.monotone).symm ▸ hx_p
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx_u
    have ht_mem : fifSubInvMap (uniformPartition a b N) i x.1 ∈ Set.Icc a b := by
      have hsub := fifSubInvMap_mem_Icc hp i hi
      rwa [Icc_uniformPartition a b hN] at hsub
    let t : Set.Icc a b := ⟨fifSubInvMap (uniformPartition a b N) i x.1, ht_mem⟩
    have hself := discreteNNAlphaFractalFun_eq_on_Icc hσ hσc hab hn hN hα f_ext i hi
    have hs_val : nnInterpEval m σ a b n f_ext t.1 = sC t :=
      (nnInterpMap_eq_nnInterpEval hσc hab.le n f f_ext
        (fun u hu ↦ by simp [f_ext, clampIcc_of_mem hab.le hu]) t).symm
    have hh_val : nnInterpEval m σ a b N f_ext x.1 = hC x :=
      (nnInterpMap_eq_nnInterpEval hσc hab.le N f f_ext
        (fun u hu ↦ by simp [f_ext, clampIcc_of_mem hab.le hu]) x).symm
    have hsub : fαC x - f x = α i * ((fαC t - f t) + (f t - sC t)) + (hC x - f x) := by
      change discreteNNAlphaFractalFun hσ hσc hab hn hN hα f_ext x.1 - f x =
        α i * (discreteNNAlphaFractalFun hσ hσc hab hn hN hα f_ext t.1 - f t + (f t - sC t)) +
          (hC x - f x)
      rw [hself, hs_val, hh_val]
      ring
    have hnorm1 : ‖(fαC - f) t‖ ≤ ‖fαC - f‖ := (fαC - f).norm_coe_le_norm t
    have hnorm2 : ‖(f - sC) t‖ ≤ ‖f - sC‖ := (f - sC).norm_coe_le_norm t
    have hnorm3 : ‖(hC - f) x‖ ≤ ‖hC - f‖ := (hC - f).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hnorm1 hnorm2 hnorm3 ⊢
    change |fαC x - f x| ≤ M * (‖fαC - f‖ + ‖f - sC‖) + ‖hC - f‖
    rw [hsub]
    have habs_tri : |α i * ((fαC t - f t) + (f t - sC t)) + (hC x - f x)| ≤
        |α i| * (‖fαC - f‖ + ‖f - sC‖) + ‖hC - f‖ := by
      calc |α i * ((fαC t - f t) + (f t - sC t)) + (hC x - f x)|
          ≤ |α i * ((fαC t - f t) + (f t - sC t))| + |hC x - f x| := abs_add_le _ _
        _ = |α i| * |(fαC t - f t) + (f t - sC t)| + |hC x - f x| := by rw [abs_mul]
        _ ≤ |α i| * (‖fαC - f‖ + ‖f - sC‖) + ‖hC - f‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hnorm1 hnorm2))
                (abs_nonneg _))
              hnorm3
    exact habs_tri.trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (abs_le_rbMaxScale α i) (by positivity)) _)
  have hnorm_le : ‖fαC - f‖ ≤ M * (‖fαC - f‖ + ‖f - sC‖) + ‖hC - f‖ :=
    (ContinuousMap.norm_le (fαC - f) (by positivity)).mpr hpt
  have hmul : (1 - M) * ‖fαC - f‖ ≤ M * ‖f - sC‖ + ‖hC - f‖ := by linarith
  calc ‖fαC - f‖
      = (1 - M) * ‖fαC - f‖ / (1 - M) := by rw [mul_div_cancel_left₀ _ h1M_pos.ne']
    _ ≤ (M * ‖f - sC‖ + ‖hC - f‖) / (1 - M) := div_le_div_of_nonneg_right hmul h1M_pos.le
    _ = M / (1 - M) * ‖f - sC‖ + 1 / (1 - M) * ‖hC - f‖ := by ring

/-- Quantitative modulus-of-continuity uniform error bound for `discreteNNAlphaFractalMap`:
$\|f_{n, N}^\alpha - f\|_\infty \le \frac{|\alpha|_\infty}{1 - |\alpha|_\infty}
\omega\bigl(f, \frac{b - a}{n}\bigr) + \frac{1}{1 - |\alpha|_\infty}
\omega\bigl(f, \frac{b - a}{N}\bigr)$. -/
theorem norm_discreteNNAlphaFractalMap_sub_le (f : C(Set.Icc a b, ℝ)) :
    ‖discreteNNAlphaFractalMap hσ hσc hab hn hN hα f - f‖ ≤
      (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
          Metric.modulusOfContinuity f ((b - a) / n) +
        1 / (1 - (rbMaxScale α : ℝ)) *
          Metric.modulusOfContinuity f ((b - a) / N) := by
  have h1M_pos : 0 < 1 - (rbMaxScale α : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (rbMaxScale_lt_one hα))
  have hM_nonneg : 0 ≤ (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) :=
    div_nonneg (rbMaxScale α).coe_nonneg h1M_pos.le
  have hinv_nonneg : 0 ≤ 1 / (1 - (rbMaxScale α : ℝ)) := div_nonneg zero_le_one h1M_pos.le
  have h1 := norm_sub_nnInterpMap_le_modulus hσ hσc hab hn f
  have h2 : ‖nnInterpMap m σ hσc a b N f - f‖ ≤ Metric.modulusOfContinuity f ((b - a) / N) := by
    rw [norm_sub_rev]
    exact norm_sub_nnInterpMap_le_modulus hσ hσc hab hN f
  exact (norm_discreteNNAlphaFractalMap_sub_le_nnInterpMap hσ hσc hab hn hN hα f).trans
    (add_le_add (mul_le_mul_of_nonneg_left h1 hM_nonneg)
      (mul_le_mul_of_nonneg_left h2 hinv_nonneg))

/-- Pointwise quantitative modulus-of-continuity error bound for `discreteNNAlphaFractalFun` on
$[a, b]$: $|f_{n, N}^\alpha(x) - f(x)| \le \frac{|\alpha|_\infty}{1 - |\alpha|_\infty}
\omega_{[a, b]}\bigl(f, \frac{b - a}{n}\bigr) + \frac{1}{1 - |\alpha|_\infty}
\omega_{[a, b]}\bigl(f, \frac{b - a}{N}\bigr)$. -/
theorem abs_discreteNNAlphaFractalFun_sub_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |discreteNNAlphaFractalFun hσ hσc hab hn hN hα f x - f x| ≤
      (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
          Metric.modulusOfContinuityOn f (Set.Icc a b) ((b - a) / n) +
        1 / (1 - (rbMaxScale α : ℝ)) *
          Metric.modulusOfContinuityOn f (Set.Icc a b) ((b - a) / N) := by
  let fC : C(Set.Icc a b, ℝ) := ⟨_, hf.domRestrict⟩
  have hval : discreteNNAlphaFractalMap hσ hσc hab hn hN hα fC ⟨x, hx⟩ =
      discreteNNAlphaFractalFun hσ hσc hab hn hN hα f x :=
    discreteNNAlphaFractalMap_eq_discreteNNAlphaFractalFun hσ hσc hab hn hN hα fC f
      (fun _ _ ↦ rfl) ⟨x, hx⟩
  have hpt : |discreteNNAlphaFractalFun hσ hσc hab hn hN hα f x - f x| ≤
      ‖discreteNNAlphaFractalMap hσ hσc hab hn hN hα fC - fC‖ := by
    have hcoe := (discreteNNAlphaFractalMap hσ hσc hab hn hN hα fC - fC).norm_coe_le_norm ⟨x, hx⟩
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hval] at hcoe
    exact hcoe
  have hmod_n : Metric.modulusOfContinuity fC ((b - a) / n) =
      Metric.modulusOfContinuityOn f (Set.Icc a b) ((b - a) / n) := by
    rw [← Metric.modulusOfContinuity_comp_subtype (Set.Icc a b)]
    rfl
  have hmod_N : Metric.modulusOfContinuity fC ((b - a) / N) =
      Metric.modulusOfContinuityOn f (Set.Icc a b) ((b - a) / N) := by
    rw [← Metric.modulusOfContinuity_comp_subtype (Set.Icc a b)]
    rfl
  exact hpt.trans ((norm_discreteNNAlphaFractalMap_sub_le hσ hσc hab hn hN hα fC).trans_eq
    (by rw [hmod_n, hmod_N]))

end DiscreteTheory

/-- Helper converting a uniform vertical bound $|\alpha(N)_i| \le \kappa < 1$ into a bound on
`rbMaxScale (α N)`. -/
private lemma rbMaxScale_le_of_uniform_bound {α : ∀ N : ℕ, Fin N → ℝ} {κ : ℝ}
    (hbound : ∀ (N : ℕ) (i : Fin N), |α N i| ≤ κ) (N : ℕ) (hN : 0 < N) :
    (rbMaxScale (α N) : ℝ) ≤ κ := by
  have hκ_nonneg : 0 ≤ κ := (abs_nonneg _).trans (hbound N ⟨0, hN⟩)
  rw [rbMaxScale_def]
  exact NNReal.coe_le_coe.mpr
    (Finset.sup_le fun i _ ↦ (Subtype.mk_le_mk (hy := hκ_nonneg)).mpr (hbound N i))

/-- Double-sequence uniform convergence of $f_{n, N}^{\alpha(N)}$ to $f$ in
$C([a, b], \mathbb{R})$ as $(n, N) \to (\infty, \infty)$ under the uniform vertical contraction
bound $\exists \kappa < 1,\, \forall N,\, \forall i \in \mathrm{Fin}\, N,\, |\alpha_i(N)| \le
\kappa$. -/
theorem tendsto_discreteNNAlphaFractalMap {m : ℝ} {σ : ℝ → ℝ}
    (hσ : InSigmoidalClass m σ) (hσc : Continuous σ) {a b : ℝ} (hab : a < b)
    {α : ∀ N : ℕ, Fin N → ℝ} (hα : ∃ κ < 1, ∀ (N : ℕ) (i : Fin N), |α N i| ≤ κ)
    (f : C(Set.Icc a b, ℝ)) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        discreteNNAlphaFractalMap hσ hσc hab (Nat.succ_pos p.1) (Nat.succ_pos p.2)
          (fun i ↦ lt_of_le_of_lt (hα.choose_spec.2 (p.2 + 1) i) hα.choose_spec.1) f)
      (atTop ×ˢ atTop) (𝓝 f) := by
  obtain ⟨κ, hκ_lt, hbound⟩ := hα
  let κ' : ℝ := max κ 0
  have hκ'_nonneg : 0 ≤ κ' := le_max_right κ 0
  have hκ'_lt : κ' < 1 := max_lt hκ_lt zero_lt_one
  have h1κ'_pos : 0 < 1 - κ' := sub_pos.mpr hκ'_lt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hstep_lim :
      Tendsto (fun k : ℕ ↦ (b - a) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      (Eventually.of_forall fun k ↦ div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.succ_pos k)))
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hmod_lim :
      Tendsto (fun k : ℕ ↦ Metric.modulusOfContinuity f ((b - a) / ((k + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) :=
    (Metric.tendsto_modulusOfContinuity_of_compactSpace f).comp hstep_lim
  have hmod_fst :
      Tendsto (fun p : ℕ × ℕ ↦ Metric.modulusOfContinuity f ((b - a) / ((p.1 + 1 : ℕ) : ℝ)))
        (atTop ×ˢ atTop) (𝓝 0) :=
    hmod_lim.comp tendsto_fst
  have hmod_snd :
      Tendsto (fun p : ℕ × ℕ ↦ Metric.modulusOfContinuity f ((b - a) / ((p.2 + 1 : ℕ) : ℝ)))
        (atTop ×ˢ atTop) (𝓝 0) :=
    hmod_lim.comp tendsto_snd
  have hbound_lim :
      Tendsto
        (fun p : ℕ × ℕ ↦
          κ' / (1 - κ') * Metric.modulusOfContinuity f ((b - a) / ((p.1 + 1 : ℕ) : ℝ)) +
            1 / (1 - κ') * Metric.modulusOfContinuity f ((b - a) / ((p.2 + 1 : ℕ) : ℝ)))
        (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (hmod_fst.const_mul (κ' / (1 - κ'))).add (hmod_snd.const_mul (1 / (1 - κ')))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun p ↦ ?_) hbound_lim
  have hαN : IsRBVerticallyContractive (α (p.2 + 1)) :=
    fun i ↦ lt_of_le_of_lt (hbound (p.2 + 1) i) hκ_lt
  have hM_le : (rbMaxScale (α (p.2 + 1)) : ℝ) ≤ κ' :=
    (rbMaxScale_le_of_uniform_bound hbound (p.2 + 1) (Nat.succ_pos p.2)).trans (le_max_left κ 0)
  have h1M_pos : 0 < 1 - (rbMaxScale (α (p.2 + 1)) : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (rbMaxScale_lt_one hαN))
  have h1M_ge : 1 - κ' ≤ 1 - (rbMaxScale (α (p.2 + 1)) : ℝ) := sub_le_sub_left hM_le 1
  have hcoeff1 : (rbMaxScale (α (p.2 + 1)) : ℝ) / (1 - (rbMaxScale (α (p.2 + 1)) : ℝ)) ≤
      κ' / (1 - κ') :=
    div_le_div₀ hκ'_nonneg hM_le h1κ'_pos h1M_ge
  have hcoeff2 : 1 / (1 - (rbMaxScale (α (p.2 + 1)) : ℝ)) ≤ 1 / (1 - κ') :=
    one_div_le_one_div_of_le h1κ'_pos h1M_ge
  exact (norm_discreteNNAlphaFractalMap_sub_le hσ hσc hab (Nat.succ_pos p.1) (Nat.succ_pos p.2)
    hαN f).trans
    (add_le_add
      (mul_le_mul_of_nonneg_right hcoeff1 (Metric.modulusOfContinuity_nonneg f _))
      (mul_le_mul_of_nonneg_right hcoeff2 (Metric.modulusOfContinuity_nonneg f _)))

private lemma discreteNNAlphaFractalMap_congr_N {m : ℝ} {σ : ℝ → ℝ}
    (hσ : InSigmoidalClass m σ) (hσc : Continuous σ) {a b : ℝ} (hab : a < b)
    {n N₁ N₂ : ℕ} (hn : 0 < n) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (α : ∀ N : ℕ, Fin N → ℝ)
    (hα₁ : IsRBVerticallyContractive (α N₁)) (hα₂ : IsRBVerticallyContractive (α N₂))
    (hN_eq : N₁ = N₂) (f : C(Set.Icc a b, ℝ)) :
    discreteNNAlphaFractalMap hσ hσc hab hn hN₁ hα₁ f =
      discreteNNAlphaFractalMap hσ hσc hab hn hN₂ hα₂ f := by
  subst hN_eq
  rfl

/-- Double-sequence uniform convergence of $f_{n, N}^{\alpha(N)}$ to $f$ in
$C([a, b], \mathbb{R})$ indexed over $(n, N) \in \mathbb{N}^+ \times \mathbb{N}^+$. -/
theorem tendsto_discreteNNAlphaFractalMap_pnat {m : ℝ} {σ : ℝ → ℝ}
    (hσ : InSigmoidalClass m σ) (hσc : Continuous σ) {a b : ℝ} (hab : a < b)
    {α : ∀ N : ℕ, Fin N → ℝ} (hα : ∃ κ < 1, ∀ (N : ℕ) (i : Fin N), |α N i| ≤ κ)
    (f : C(Set.Icc a b, ℝ)) :
    Tendsto
      (fun p : ℕ+ × ℕ+ ↦
        discreteNNAlphaFractalMap hσ hσc hab p.1.pos p.2.pos
          (fun i ↦ lt_of_le_of_lt (hα.choose_spec.2 p.2 i) hα.choose_spec.1) f)
      (atTop ×ˢ atTop) (𝓝 f) := by
  have hpred : Tendsto (fun k : ℕ+ ↦ (k : ℕ) - 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b₀ ↦
      eventually_atTop.mpr ⟨⟨b₀ + 1, Nat.succ_pos b₀⟩, fun k hk ↦ by
        have hk' : b₀ + 1 ≤ (k : ℕ) := hk
        omega⟩
  have hprod : Tendsto (fun p : ℕ+ × ℕ+ ↦ ((p.1 : ℕ) - 1, (p.2 : ℕ) - 1))
      (atTop ×ˢ atTop) (atTop ×ˢ atTop) :=
    (hpred.comp tendsto_fst).prodMk (hpred.comp tendsto_snd)
  have hcomp := (tendsto_discreteNNAlphaFractalMap hσ hσc hab hα f).comp hprod
  refine hcomp.congr fun p ↦ ?_
  simp only [Function.comp_apply]
  have h1 : (p.1 : ℕ) - 1 + 1 = (p.1 : ℕ) := Nat.sub_add_cancel p.1.pos
  have h2 : (p.2 : ℕ) - 1 + 1 = (p.2 : ℕ) := Nat.sub_add_cancel p.2.pos
  have hstep1 :
      discreteNNAlphaFractalMap hσ hσc hab (Nat.succ_pos ((p.1 : ℕ) - 1))
        (Nat.succ_pos ((p.2 : ℕ) - 1))
        (fun i ↦ lt_of_le_of_lt (hα.choose_spec.2 ((p.2 : ℕ) - 1 + 1) i) hα.choose_spec.1) f =
      discreteNNAlphaFractalMap hσ hσc hab p.1.pos
        (Nat.succ_pos ((p.2 : ℕ) - 1))
        (fun i ↦ lt_of_le_of_lt (hα.choose_spec.2 ((p.2 : ℕ) - 1 + 1) i) hα.choose_spec.1) f := by
    congr 1
  exact hstep1.trans (discreteNNAlphaFractalMap_congr_N hσ hσc hab p.1.pos _ p.2.pos α _ _ h2 f)

end DiscreteNeuralNetworkFIF

section Witnesses

private def witnessGrid : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

private lemma strictMono_witnessGrid : StrictMono witnessGrid := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [witnessGrid]; norm_num at *

private noncomputable def witnessContraction : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 3
  | ⟨1, _⟩ => -(1 / 4)
  | ⟨2, _⟩ => 1 / 3

private lemma isRBVerticallyContractive_witnessContraction :
    IsRBVerticallyContractive witnessContraction := by
  intro i
  fin_cases i <;> norm_num [witnessContraction]

/-- Non-degenerate Section 3 witness ($N = 3$, $n = 4$, `rampSigmoidal 1`, non-zero scaling
vector $\alpha$, and quadratic $f(x) = x(4 - x)$) verifying node interpolation, strict
non-identity $f_n^\alpha \ne f$, and the Theorem 3.2 quantitative error bound. -/
theorem exists_nondegenerate_nnAlphaFractal_witness :
    ∃ (m : ℝ) (σ : ℝ → ℝ) (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
      (p : Fin 4 → ℝ) (hp : StrictMono p) (α : Fin 3 → ℝ) (hα : IsRBVerticallyContractive α)
      (n : ℕ) (hn : 0 < n) (fC : C(Set.Icc (p 0) (p (Fin.last 3)), ℝ)),
      α ≠ 0 ∧
      nnAlphaFractalMap hσ hσc hp hα hn fC
          ⟨p 1, hp.monotone (Fin.zero_le 1), hp.monotone (Fin.le_last 1)⟩ =
        fC ⟨p 1, hp.monotone (Fin.zero_le 1), hp.monotone (Fin.le_last 1)⟩ ∧
      nnAlphaFractalMap hσ hσc hp hα hn fC ≠ fC ∧
      ‖nnAlphaFractalMap hσ hσc hp hα hn fC - fC‖ ≤
        (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
          Metric.modulusOfContinuity fC ((p (Fin.last 3) - p 0) / n) := by
  let f : ℝ → ℝ := fun x ↦ x * (4 - x)
  have hf : ContinuousOn f (Set.Icc (witnessGrid 0) (witnessGrid (Fin.last 3))) := by fun_prop
  let fC : C(Set.Icc (witnessGrid 0) (witnessGrid (Fin.last 3)), ℝ) := ⟨_, hf.domRestrict⟩
  have hσ := inSigmoidalClass_rampSigmoidal (m := 1) one_pos
  have hσc := continuous_rampSigmoidal 1
  have hn : (0 : ℕ) < 4 := by norm_num
  refine ⟨1, rampSigmoidal 1, hσ, hσc, witnessGrid, strictMono_witnessGrid,
    witnessContraction, isRBVerticallyContractive_witnessContraction, 4, hn, fC,
    ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    norm_num [witnessContraction] at this
  · exact nnAlphaFractalMap_node hσ hσc strictMono_witnessGrid
      isRBVerticallyContractive_witnessContraction hn fC 1
  · intro heq
    have hmem : (3 / 8 : ℝ) ∈ Set.Icc (witnessGrid 0) (witnessGrid (Fin.last 3)) := by
      norm_num [witnessGrid, Fin.last]
    have hmap_mem : fifSubMap witnessGrid 0 (3 / 8) ∈
        Set.Icc (witnessGrid 0) (witnessGrid (Fin.last 3)) := by
      have hp := strictMono_witnessGrid
      exact Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
        ((image_fifSubMap_Icc hp 0) ▸ Set.mem_image_of_mem _ hmem)
    have hval1 : nnAlphaFractalFun hσ hσc strictMono_witnessGrid
        isRBVerticallyContractive_witnessContraction hn hf
        (fifSubMap witnessGrid 0 (3 / 8)) = f (fifSubMap witnessGrid 0 (3 / 8)) := by
      have h1 := congrArg (fun g : C(Set.Icc (witnessGrid 0) (witnessGrid (Fin.last 3)), ℝ) ↦
          g ⟨fifSubMap witnessGrid 0 (3 / 8), hmap_mem⟩) heq
      rw [nnAlphaFractalMap_eq_nnAlphaFractalFun hσ hσc strictMono_witnessGrid
        isRBVerticallyContractive_witnessContraction hn fC f hf
        (fun _ _ ↦ rfl) ⟨fifSubMap witnessGrid 0 (3 / 8), hmap_mem⟩] at h1
      exact h1
    have hval2 : nnAlphaFractalFun hσ hσc strictMono_witnessGrid
        isRBVerticallyContractive_witnessContraction hn hf (3 / 8) = f (3 / 8) := by
      have h2 := congrArg (fun g : C(Set.Icc (witnessGrid 0) (witnessGrid (Fin.last 3)), ℝ) ↦
          g ⟨3 / 8, hmem⟩) heq
      rw [nnAlphaFractalMap_eq_nnAlphaFractalFun hσ hσc strictMono_witnessGrid
        isRBVerticallyContractive_witnessContraction hn fC f hf
        (fun _ _ ↦ rfl) ⟨3 / 8, hmem⟩] at h2
      exact h2
    have hself := nnAlphaFractalFun_fifSubMap_eq hσ hσc strictMono_witnessGrid
      isRBVerticallyContractive_witnessContraction hn hf 0 hmem
    rw [hval1, hval2] at hself
    have hs_eval : nnInterpEval 1 (rampSigmoidal 1) (witnessGrid 0) (witnessGrid (Fin.last 3)) 4 f
        (3 / 8) = 39 / 32 := by
      rw [nnInterpEval_apply]
      simp [Finset.sum_range_succ, witnessGrid, Fin.last, uniformNode_def, f]
      norm_num
    have hf_eval : f (3 / 8) = 87 / 64 := by norm_num [f]
    rw [hs_eval, hf_eval] at hself
    norm_num [witnessContraction, f] at hself
    linarith
  · exact norm_nnAlphaFractalMap_sub_le hσ hσc strictMono_witnessGrid
      isRBVerticallyContractive_witnessContraction hn fC

/-- Non-degenerate Section 5 witness ($[a, b] = [0, 3]$, $N = 3$, $n = 4$, `rampSigmoidal 1`,
non-zero scaling vector $\alpha$, and quadratic $f(x) = x(4 - x)$) verifying node interpolation,
strict non-identity $f_{n, N}^\alpha \ne f$, and the Section 5 joint modulus error bound. -/
theorem exists_nondegenerate_discreteNNAlphaFractal_witness :
    ∃ (m : ℝ) (σ : ℝ → ℝ) (hσ : InSigmoidalClass m σ) (hσc : Continuous σ)
      (a b : ℝ) (hab : a < b) (n N : ℕ) (hn : 0 < n) (hN : 0 < N)
      (α : Fin N → ℝ) (hα : IsRBVerticallyContractive α) (fC : C(Set.Icc a b, ℝ)),
      α ≠ 0 ∧
      discreteNNAlphaFractalMap hσ hσc hab hn hN hα fC
          ⟨uniformPartition a b N ⟨1, by omega⟩,
            uniformPartition_mem_Icc hab.le N ⟨1, by omega⟩⟩ =
        fC ⟨uniformPartition a b N ⟨1, by omega⟩,
            uniformPartition_mem_Icc hab.le N ⟨1, by omega⟩⟩ ∧
      discreteNNAlphaFractalMap hσ hσc hab hn hN hα fC ≠ fC ∧
      ‖discreteNNAlphaFractalMap hσ hσc hab hn hN hα fC - fC‖ ≤
        (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
            Metric.modulusOfContinuity fC ((b - a) / n) +
          1 / (1 - (rbMaxScale α : ℝ)) *
            Metric.modulusOfContinuity fC ((b - a) / N) := by
  let f : ℝ → ℝ := fun x ↦ x * (4 - x)
  have hf : ContinuousOn f (Set.Icc (0 : ℝ) 3) := by fun_prop
  let fC : C(Set.Icc (0 : ℝ) 3, ℝ) := ⟨_, hf.domRestrict⟩
  have hσ := inSigmoidalClass_rampSigmoidal (m := 1) one_pos
  have hσc := continuous_rampSigmoidal 1
  have hab : (0 : ℝ) < 3 := by norm_num
  have hn : (0 : ℕ) < 4 := by norm_num
  have hN : (0 : ℕ) < 3 := by norm_num
  refine ⟨1, rampSigmoidal 1, hσ, hσc, 0, 3, hab, 4, 3, hn, hN,
    witnessContraction, isRBVerticallyContractive_witnessContraction, fC, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    norm_num [witnessContraction] at this
  · exact discreteNNAlphaFractalMap_node hσ hσc hab hn hN
      isRBVerticallyContractive_witnessContraction fC ⟨1, by omega⟩
  · intro heq
    have hmem : (3 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := by norm_num
    have hmap_val : fifSubMap (uniformPartition (0 : ℝ) 3 3) 0 (3 / 2) = 1 / 2 := by
      rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, uniformPartition_zero,
        uniformPartition_last 0 3 hN]
      simp [uniformPartition_apply, uniformNode_def]
      norm_num
    have hmap_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := by norm_num
    have hval1 : discreteNNAlphaFractalFun hσ hσc hab hn hN
        isRBVerticallyContractive_witnessContraction f (1 / 2) = f (1 / 2) := by
      have h1 := congrArg (fun g : C(Set.Icc (0 : ℝ) 3, ℝ) ↦ g ⟨1 / 2, hmap_mem⟩) heq
      rw [discreteNNAlphaFractalMap_eq_discreteNNAlphaFractalFun hσ hσc hab hn hN
        isRBVerticallyContractive_witnessContraction fC f (fun _ _ ↦ rfl)
        ⟨1 / 2, hmap_mem⟩] at h1
      exact h1
    have hval2 : discreteNNAlphaFractalFun hσ hσc hab hn hN
        isRBVerticallyContractive_witnessContraction f (3 / 2) = f (3 / 2) := by
      have h2 := congrArg (fun g : C(Set.Icc (0 : ℝ) 3, ℝ) ↦ g ⟨3 / 2, hmem⟩) heq
      rw [discreteNNAlphaFractalMap_eq_discreteNNAlphaFractalFun hσ hσc hab hn hN
        isRBVerticallyContractive_witnessContraction fC f (fun _ _ ↦ rfl)
        ⟨3 / 2, hmem⟩] at h2
      exact h2
    have hself := discreteNNAlphaFractalFun_fifSubMap_eq hσ hσc hab hn hN
      isRBVerticallyContractive_witnessContraction f 0 hmem
    rw [hmap_val, hval1, hval2] at hself
    have hs_node : nnInterpEval 1 (rampSigmoidal 1) 0 3 4 f (3 / 2) = f (3 / 2) := by
      have hnode := nnInterpEval_node hσ hab hn f (j := 2) (by norm_num)
      have hu : uniformNode (0 : ℝ) 3 4 2 = 3 / 2 := by rw [uniformNode_def]; norm_num
      rwa [hu] at hnode
    have hh_eval : nnInterpEval 1 (rampSigmoidal 1) 0 3 3 f (1 / 2) = 3 / 2 := by
      rw [nnInterpEval_apply]
      simp [Finset.sum_range_succ, uniformNode_def, f]
      norm_num
    rw [hs_node, hh_eval] at hself
    norm_num [f] at hself
  · exact norm_discreteNNAlphaFractalMap_sub_le hσ hσc hab hn hN
      isRBVerticallyContractive_witnessContraction fC

end Witnesses

end Papers.arxiv_2505_06229
