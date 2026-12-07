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

public import Papers.arxiv_2505_06229.HolderVarRBOpIter

import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Network $\alpha$-Fractal Convergence in Hölderian Spaces

Formalization of Theorem 4.2 of Bhat, Khan, and Mursaleen (`arXiv:2505.06229v2`),
establishing quantitative $\|\cdot\|_{0,\mu}$ approximation error bounds for $f_n^\alpha$ and
convergence $f_n^\alpha \to f$ as $n \to \infty$ in $\|\cdot\|_{0,\mu}$ for functions of strictly
higher Hölder regularity $f \in \mathcal{H}^{0,\nu}([a,b])$ ($\nu > \mu$, including Lipschitz and
$C^1$ functions) as well as sub-exponent convergence in $\|\cdot\|_{0,\mu'}$ ($0 < \mu' < \mu$)
for every $f \in \mathcal{H}^{0,\mu}([a,b])$ under $\sigma \in \mathcal{A}(m) \cap
\mathcal{H}^{0,\mu}$ and $M = \max_i (\|\alpha_i\|_\infty / a_i^\mu) < 1$.

## Main declarations

- `Papers.arxiv_2505_06229.holderPaperNorm_holderNNAlphaFractal_sub_le`,
  `Papers.arxiv_2505_06229.holderPaperNorm_holderNNAlphaFractal_sub_le_of_supBound_lt_one`,
  `Papers.arxiv_2505_06229.holderPaperNorm_holderNNAlphaFractal_sub_le_of_supBound_lt_half`,
  `Papers.arxiv_2505_06229.holderWith_of_inSigmoidalClass_lipschitzWith`,
  `Papers.arxiv_2505_06229.holderWith_of_inSigmoidalClass_holderWith_le`,
  `Papers.arxiv_2505_06229.holderOnWith_of_lipschitzWith`,
  `tendsto_holderPaperNorm_nnInterpHolder_of_strictly_higher_holder`,
  `tendsto_holderPaperNorm_holderNNAlphaFractal_of_strictly_higher_holder`,
  `tendsto_holderPaperNorm_holderNNAlphaFractal_of_lipschitz`,
  `tendsto_holderPaperNorm_holderNNAlphaFractal_sub_exponent`,
  `exists_nondegenerate_holderNNAlphaFractal_witness`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`, Section 4):
  - Theorem 4.2 (lines 583–601):
    `holderPaperNorm_holderNNAlphaFractal_sub_le`,
    `holderPaperNorm_holderNNAlphaFractal_sub_le_of_supBound_lt_one`,
    `holderPaperNorm_holderNNAlphaFractal_sub_le_of_supBound_lt_half`,
    `tendsto_holderPaperNorm_holderNNAlphaFractal_of_strictly_higher_holder`,
    `tendsto_holderPaperNorm_holderNNAlphaFractal_sub_exponent`.

## Formalization Notes

- In `arXiv:2505.06229v2`, Theorem 4.2 (lines 583–601) asserts $\|f_n^\alpha - f\|_{0,\mu} \to 0$
  as $n \to \infty$ for arbitrary $f \in \mathcal{H}^{0,\mu}([a,b])$ via
  $\|f - S_{n,\rho}(f)\|_{0,\mu} \to 0$ (Eq. (31), line 597). Because
  piecewise-linear/sigmoidal interpolants at spacing $h = (b - a)/n$ retain $O(1)$ Hölder seminorm
  error on functions of exact regularity $\mathcal{H}^{0,\mu}$, the $\|\cdot\|_{0,\mu}$ error
  bound holds with combined factor $4 M'$ when $4 M' < 1$ (and in the weighted norm for all
  variable $\alpha$ with $M < 1$), while $\|f - S_{n,\rho}(f)\|_{0,\mu} \to 0$ holds whenever
  $f \in \mathcal{H}^{0,\nu}([a,b])$ for some $\nu > \mu$ (including Lipschitz and $C^1$ functions),
  and $\|f_n^\alpha - f\|_{0,\mu'} \to 0$ holds for every $f \in \mathcal{H}^{0,\mu}([a,b])$ and
  every $0 < \mu' < \mu$.
- See `Papers/arxiv_2505_06229/README.md` and `Counterexamples.lean` for an explicit
  counterexample on $[0, 1]$.
-/

public section

namespace Papers.arxiv_2505_06229

section HolderConvergence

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
      (σ (x + m) - σ (y + m)) - (σ (x - m) - σ (y - m)) by ring]
    exact abs_sub _ _
  linarith

private lemma f_mem_holderEndpointInterpSpace {μ : ℝ≥0} {N : ℕ} {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p) (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    f ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma varRBOp_self_sub_eq {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {i : Fin N} {x : Set.Icc (p 0) (p (Fin.last N))}
    (hx : x.1 ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    (holderVarRBOp hσ hσ_holder hμ0 hp α hn f f (f_mem_holderEndpointInterpSpace hp f) - f) x =
      α i ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ *
        (f - nnInterpHolder (m := m) hσ_holder hμ0 (hp (Fin.lt_def.mpr (NeZero.pos N))) n f)
          ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ := by
  rw [TauCeti.HolderSpace.sub_apply,
    holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f f
      (f_mem_holderEndpointInterpSpace hp f) hx, TauCeti.HolderSpace.sub_apply]; ring

private lemma sup_and_seminorm_varRBOp_self_sub_le {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    let hab := hp (Fin.lt_def.mpr (NeZero.pos N))
    let Tf := holderVarRBOp hσ hσ_holder hμ0 hp α hn f f (f_mem_holderEndpointInterpSpace hp f)
    let diff := f - nnInterpHolder (m := m) hσ_holder hμ0 hab n f
    ‖(Tf - f).toBoundedContinuousFunction‖ ≤
        holderVarScaleSupBound μ p α * ‖diff.toBoundedContinuousFunction‖ ∧
      holderPaperSeminorm μ (Tf - f) ≤
        2 * (holderVarScaleSupBound μ p α * holderPaperSeminorm μ diff +
          holderVarScaleSeminormBound μ p α * ‖diff.toBoundedContinuousFunction‖) := by
  intro hab Tf diff
  have hf_mem := f_mem_holderEndpointInterpSpace hp f
  have hsub_sup := norm_toBoundedContinuousFunction_varRBOp_sub_le hσ hσ_holder hμ0 hp α hn f f
    (nnInterpHolder (m := m) hσ_holder hμ0 hab n f) hf_mem
  have hsub_sem := holderPaperSeminorm_varRBOp_sub_le hσ hσ_holder hμ0 hp α hn f f
    (nnInterpHolder (m := m) hσ_holder hμ0 hab n f) hf_mem
  have hsn_mem : nnInterpHolder (m := m) hσ_holder hμ0 hab n f ∈
      holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
        (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
        (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) := by
    refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
    · rw [nnInterpHolder_apply, nnInterpMap_left hσ (hσ_holder.continuous hμ0) hab hn,
        BoundedContinuousFunction.coe_toContinuousMap,
        TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    · rw [nnInterpHolder_apply, nnInterpMap_right hσ (hσ_holder.continuous hμ0) hab hn,
        BoundedContinuousFunction.coe_toContinuousMap,
        TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
  have hTsn : holderVarRBOp hσ hσ_holder hμ0 hp α hn f
      (nnInterpHolder (m := m) hσ_holder hμ0 hab n f) hsn_mem = f := by
    refine TauCeti.HolderSpace.ext fun x ↦ ?_
    have hxU : x.1 ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) :=
      (iUnion_Icc_eq_Icc hp.monotone).symm ▸ x.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    rw [holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f _ hsn_mem hi]; ring
  have hsup' := hsub_sup hsn_mem
  have hsem' := hsub_sem hsn_mem
  rw [hTsn] at hsup' hsem'
  exact ⟨hsup', hsem'⟩

/-- Quantitative Hölder error estimate (repaired Eq. (30) of Theorem 4.2):
$\|f_n^\alpha - f\|_{0,\mu} \le \frac{4 M'}{1 - 4 M'} \|f - S_{n,\sigma} f\|_{0,\mu}$
whenever $4 M' < 1$. -/
theorem holderPaperNorm_holderNNAlphaFractal_sub_le {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα_comb : 4 * holderVarScaleCombinedBound μ p α < 1)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    let hab := hp (Fin.lt_def.mpr (NeZero.pos N))
    let hα : holderVarScaleSupBound μ p α < 1 := by
      have h1 : holderVarScaleSupBound μ p α ≤ holderVarScaleCombinedBound μ p α :=
        Finset.sup'_le _ _ fun i _ ↦ (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (holderPaperSeminorm_nonneg μ _))
          (Real.rpow_pos_of_pos (fifScaleCoeff_pos hp i) _).le).trans
          (le_holderVarScaleCombinedBound i)
      linarith
    holderPaperNorm μ (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f - f) ≤
      (4 * holderVarScaleCombinedBound μ p α / (1 - 4 * holderVarScaleCombinedBound μ p α)) *
        holderPaperNorm μ (f - nnInterpHolder (m := m) hσ_holder hμ0 hab n f) := by
  intro hab hα
  let fn := holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f
  let Tf := holderVarRBOp hσ hσ_holder hμ0 hp α hn f f (f_mem_holderEndpointInterpSpace hp f)
  let diff := f - nnInterpHolder (m := m) hσ_holder hμ0 hab n f
  let K := 4 * holderVarScaleCombinedBound μ p α
  have hM0 := holderVarScaleSupBound_nonneg μ hp α
  have hL0 := holderVarScaleSeminormBound_nonneg μ hp α
  have hM_le_comb : holderVarScaleSupBound μ p α ≤ holderVarScaleCombinedBound μ p α :=
    Finset.sup'_le _ _ fun i _ ↦ (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (holderPaperSeminorm_nonneg μ _))
      (Real.rpow_pos_of_pos (fifScaleCoeff_pos hp i) _).le).trans
      (le_holderVarScaleCombinedBound i)
  have hK0 : 0 ≤ K := by dsimp [K]; linarith
  have h1K : 0 < 1 - K := by dsimp [K]; linarith
  have hTf_bound : holderPaperNorm μ (Tf - f) ≤ K * holderPaperNorm μ diff := by
    obtain ⟨hsup, hsem⟩ := sup_and_seminorm_varRBOp_self_sub_le hσ hσ_holder hμ0 hp α hn f
    have hML : holderVarScaleSupBound μ p α + holderVarScaleSeminormBound μ p α ≤
        2 * holderVarScaleCombinedBound μ p α := by
      have h2 : holderVarScaleSeminormBound μ p α ≤ holderVarScaleCombinedBound μ p α :=
        Finset.sup'_le _ _ fun i _ ↦ (div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (norm_nonneg _))
          (Real.rpow_pos_of_pos (fifScaleCoeff_pos hp i) _).le).trans
          (le_holderVarScaleCombinedBound i)
      linarith
    rw [holderPaperNorm_apply]
    refine max_le ?_ ?_
    · exact hsup.trans (mul_le_mul (by dsimp [K]; linarith) (le_max_left _ _) (norm_nonneg _) hK0)
    · calc
        holderPaperSeminorm μ (Tf - f) ≤
            2 * (holderVarScaleSupBound μ p α * holderPaperSeminorm μ diff +
              holderVarScaleSeminormBound μ p α * ‖diff.toBoundedContinuousFunction‖) := hsem
        _ ≤ 2 * (holderVarScaleSupBound μ p α * holderPaperNorm μ diff +
              holderVarScaleSeminormBound μ p α * holderPaperNorm μ diff) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
        _ = 2 * (holderVarScaleSupBound μ p α + holderVarScaleSeminormBound μ p α) *
              holderPaperNorm μ diff := by ring
        _ ≤ 2 * (2 * holderVarScaleCombinedBound μ p α) * holderPaperNorm μ diff := by
          gcongr; exact holderPaperNorm_nonneg μ diff
        _ = K * holderPaperNorm μ diff := by dsimp [K]; ring
  have hfix := holderNNAlphaFractal_fixedPoint hσ hσ_holder hμ0 hμ1 hp α hα hn f
  have htri : holderPaperNorm μ (fn - f) ≤
      holderPaperNorm μ (holderVarRBOp hσ hσ_holder hμ0 hp α hn f fn
        (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα hn f) - Tf) +
      holderPaperNorm μ (Tf - f) := by
    have hsplit : fn - f =
        (holderVarRBOp hσ hσ_holder hμ0 hp α hn f fn
          (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα hn f) - Tf) +
          (Tf - f) := by rw [hfix]; abel
    rw [hsplit]; exact holderPaperNorm_add_le μ _ _
  have hlip := holderPaperNorm_varRBOp_sub_le hσ hσ_holder hμ0 hp α hn f fn f
    (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα hn f)
    (f_mem_holderEndpointInterpSpace hp f)
  have hle : holderPaperNorm μ (fn - f) ≤
      K * holderPaperNorm μ (fn - f) + K * holderPaperNorm μ diff := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1K]; linarith

private lemma holderVarRBOpIter_fixed_eq {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    (hfix : holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ = φ) :
    ∀ k : ℕ, holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k φ hφ = φ
  | 0 => rfl
  | k + 1 => by
      have hk := holderVarRBOpIter_fixed_eq hσ hσ_holder hμ0 hp α hn f φ hφ hfix k
      rw [holderVarRBOpIter_succ_apply]
      conv_rhs => rw [← hfix]
      congr 1

/-- Quantitative Hölder error bound valid uniformly in `n` and `f` for **all** variable scaling
functions $\alpha_i \in \mathcal{H}^{0,\mu}$ satisfying $M = \max_i (\|\alpha_i\|_\infty /
a_i^\mu) < 1$ (without smallness restrictions on $|\alpha_i|_\mu$). -/
theorem holderPaperNorm_holderNNAlphaFractal_sub_le_of_supBound_lt_one
    {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1) :
    let hab := hp (Fin.lt_def.mpr (NeZero.pos N))
    ∃ C ≥ 0, ∀ {n : ℕ} (hn : 0 < n)
      (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ),
      holderPaperNorm μ (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f - f) ≤
        C * holderPaperNorm μ (f - nnInterpHolder (m := m) hσ_holder hμ0 hab n f) := by
  intro hab
  let M := holderVarScaleSupBound μ p α
  let L := holderVarScaleSeminormBound μ p α
  have hM0 : 0 ≤ M := holderVarScaleSupBound_nonneg μ hp α
  have hL0 : 0 ≤ L := holderVarScaleSeminormBound_nonneg μ hp α
  have hpow_lim : Tendsto (fun k : ℕ ↦ 2 * M ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hM0 hα).const_mul 2
  obtain ⟨k₀, hk₀⟩ :=
    eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let k : ℕ := max k₀ 1
  have hk_lt : 2 * M ^ k < 1 / 2 := hk₀ k (le_max_left _ _)
  let Mk : ℝ := M ^ k
  let Lk : ℝ := (k : ℝ) * M ^ (k - 1) * L
  have hMk0 : 0 ≤ Mk := pow_nonneg hM0 k
  have hLk0 : 0 ≤ Lk := by dsimp [Lk]; positivity
  let w : ℝ := (1 - 2 * Mk) / (4 * (Lk + 1))
  have hw : 0 < w := div_pos (by dsimp [Mk]; linarith) (by linarith)
  let q : ℝ := (1 + 2 * Mk) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have h1q : 0 < 1 - q := by dsimp [q, Mk]; linarith
  let K1 : ℝ := max M (2 * w * (M + L) * max 1 w⁻¹)
  let K0 : ℝ := max M (2 * w * (M + L))
  have hK1_0 : 0 ≤ K1 := le_max_of_le_left hM0
  have hK0_0 : 0 ≤ K0 := le_max_of_le_left hM0
  let Cseq : ℕ → ℝ := Nat.rec 0 (fun _ c ↦ K1 * c + K0)
  have hCseq0 : ∀ r : ℕ, 0 ≤ Cseq r := by
    intro r
    induction r with
    | zero => exact le_rfl
    | succ r ihr => exact add_nonneg (mul_nonneg hK1_0 ihr) hK0_0
  let Nw : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ → ℝ :=
    fun φ ↦ max ‖φ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ φ)
  have hNw_nonneg : ∀ φ, 0 ≤ Nw φ := fun _ ↦ le_max_of_le_left (norm_nonneg _)
  have hNw_add : ∀ φ ψ, Nw (φ + ψ) ≤ Nw φ + Nw ψ := fun φ ψ ↦ by
    change max ‖(φ + ψ).toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ (φ + ψ)) ≤
      max ‖φ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ φ) +
        max ‖ψ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ ψ)
    refine max_le ?_ ?_
    · rw [TauCeti.HolderSpace.toBoundedContinuousFunction_add]
      exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · have hadd := holderPaperSeminorm_add_le μ φ ψ
      have hmul := mul_le_mul_of_nonneg_left hadd hw.le
      linarith [le_max_right ‖φ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ φ),
        le_max_right ‖ψ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ ψ)]
  refine ⟨max 1 w⁻¹ * (Cseq k / (1 - q)),
    mul_nonneg (by positivity) (div_nonneg (hCseq0 k) h1q.le), fun {n} hn f ↦ ?_⟩
  let fn := holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f
  let hfn := holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα hn f
  let hf := f_mem_holderEndpointInterpSpace hp f
  let diff := f - nnInterpHolder (m := m) hσ_holder hμ0 hab n f
  let Tkf := holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k f hf
  have hTkfn : holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k fn hfn = fn :=
    holderVarRBOpIter_fixed_eq hσ hσ_holder hμ0 hp α hn f fn hfn
      (holderNNAlphaFractal_fixedPoint hσ hσ_holder hμ0 hμ1 hp α hα hn f) k
  have hNw_contr : Nw (fn - Tkf) ≤ q * Nw (fn - f) := by
    conv_lhs => rw [← hTkfn]
    have hsup := norm_toBoundedContinuousFunction_varRBOpIter_sub_le
      hσ hσ_holder hμ0 hp α hn f k fn f hfn hf
    have hsem := holderPaperSeminorm_varRBOpIter_sub_le
      hσ hσ_holder hμ0 hp α hn f k fn f hfn hf
    change max _ _ ≤ _
    refine max_le ?_ ?_
    · exact hsup.trans (mul_le_mul (by dsimp [q, Mk]; linarith)
        (le_max_left ‖(fn - f).toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ (fn - f)))
        (norm_nonneg _) hq0)
    · have hwL : 2 * w * Lk ≤ (1 - 2 * Mk) / 2 := by
        have h1 : 2 * w * Lk = ((1 - 2 * Mk) / 2) * (Lk / (Lk + 1)) := by
          dsimp [w]; field_simp; ring
        have h2 : Lk / (Lk + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hhalf : 0 ≤ (1 - 2 * Mk) / 2 := by dsimp [Mk]; linarith
        rw [h1]; nlinarith
      have hhalf : 0 ≤ (1 - 2 * Mk) / 2 := by dsimp [Mk]; linarith
      calc
        w * holderPaperSeminorm μ (holderVarRBOpIter _ _ _ _ _ _ _ k fn hfn - Tkf) ≤
            w * (2 * (Mk * holderPaperSeminorm μ (fn - f) +
              Lk * ‖(fn - f).toBoundedContinuousFunction‖)) :=
          mul_le_mul_of_nonneg_left hsem hw.le
        _ = 2 * Mk * (w * holderPaperSeminorm μ (fn - f)) +
              (2 * w * Lk) * ‖(fn - f).toBoundedContinuousFunction‖ := by ring
        _ ≤ 2 * Mk * Nw (fn - f) + ((1 - 2 * Mk) / 2) * Nw (fn - f) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
        _ = q * Nw (fn - f) := by dsimp [q]; ring
  have hiter_f : ∀ r : ℕ,
      Nw (holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f r f hf - f) ≤
        Cseq r * holderPaperNorm μ diff := by
    intro r
    induction r with
    | zero =>
      rw [holderVarRBOpIter_zero, sub_self]
      have hnw0 : Nw 0 = 0 := by
        let z : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ := 0
        change max ‖z.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ z) = 0
        rw [show z = 0 from rfl, TauCeti.HolderSpace.toBoundedContinuousFunction_zero, norm_zero,
          holderPaperSeminorm_zero, mul_zero, max_self]
      rw [hnw0]
      exact mul_nonneg (hCseq0 0) (holderPaperNorm_nonneg μ diff)
    | succ r ihr =>
      let ψ := holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f r f hf
      have hψ : ψ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
          (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
          (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) :=
        holderVarRBOpIter_mem hσ hσ_holder hμ0 hp α hn f r f hf
      let Tf := holderVarRBOp hσ hσ_holder hμ0 hp α hn f f hf
      have hsup1 := norm_toBoundedContinuousFunction_varRBOp_sub_le
        hσ hσ_holder hμ0 hp α hn f ψ f hψ hf
      have hsem1 := holderPaperSeminorm_varRBOp_sub_le
        hσ hσ_holder hμ0 hp α hn f ψ f hψ hf
      have hNw1 : Nw (holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ - Tf) ≤
          K1 * Nw (ψ - f) := by
        change max _ _ ≤ _
        refine max_le ?_ ?_
        · exact hsup1.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
            (norm_nonneg _) hK1_0)
        · have hpn : holderPaperSeminorm μ (ψ - f) ≤ max 1 w⁻¹ * Nw (ψ - f) ∧
              ‖(ψ - f).toBoundedContinuousFunction‖ ≤ max 1 w⁻¹ * Nw (ψ - f) := by
            refine ⟨?_, ?_⟩
            · calc
                holderPaperSeminorm μ (ψ - f) = w⁻¹ * (w * holderPaperSeminorm μ (ψ - f)) := by
                  field_simp
                _ ≤ max 1 w⁻¹ * Nw (ψ - f) :=
                  mul_le_mul (le_max_right 1 _) (le_max_right _ _)
                    (mul_nonneg hw.le (holderPaperSeminorm_nonneg μ _)) (by positivity)
            · exact (le_max_left _ _).trans
                (le_mul_of_one_le_left (hNw_nonneg _) (le_max_left 1 _))
          calc
            w * holderPaperSeminorm μ (holderVarRBOp _ _ _ _ _ _ _ ψ hψ - Tf) ≤
                w * (2 * (M * holderPaperSeminorm μ (ψ - f) +
                  L * ‖(ψ - f).toBoundedContinuousFunction‖)) :=
              mul_le_mul_of_nonneg_left hsem1 hw.le
            _ ≤ w * (2 * (M * (max 1 w⁻¹ * Nw (ψ - f)) +
                  L * (max 1 w⁻¹ * Nw (ψ - f)))) := by
              gcongr
              · exact hpn.1
              · exact hpn.2
            _ = (2 * w * (M + L) * max 1 w⁻¹) * Nw (ψ - f) := by ring
            _ ≤ K1 * Nw (ψ - f) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (hNw_nonneg _)
      have hNw_Tf : Nw (Tf - f) ≤ K0 * holderPaperNorm μ diff := by
        obtain ⟨hsup, hsem⟩ := sup_and_seminorm_varRBOp_self_sub_le hσ hσ_holder hμ0 hp α hn f
        change max _ _ ≤ _
        refine max_le ?_ ?_
        · exact hsup.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
            (norm_nonneg _) hK0_0)
        · calc
            w * holderPaperSeminorm μ (Tf - f) ≤
                w * (2 * (M * holderPaperSeminorm μ diff +
                  L * ‖diff.toBoundedContinuousFunction‖)) :=
              mul_le_mul_of_nonneg_left hsem hw.le
            _ ≤ w * (2 * (M * holderPaperNorm μ diff + L * holderPaperNorm μ diff)) := by
              gcongr
              · exact le_max_right _ _
              · exact le_max_left _ _
            _ = (2 * w * (M + L)) * holderPaperNorm μ diff := by ring
            _ ≤ K0 * holderPaperNorm μ diff :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (holderPaperNorm_nonneg μ diff)
      rw [holderVarRBOpIter_succ_apply]
      have hsplit : holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ - f =
          (holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ - Tf) + (Tf - f) := by abel
      rw [hsplit]
      change Nw _ ≤ (K1 * Cseq r + K0) * holderPaperNorm μ diff
      calc
        Nw ((holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ - Tf) + (Tf - f)) ≤
            Nw (holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ - Tf) + Nw (Tf - f) := hNw_add _ _
        _ ≤ K1 * Nw (ψ - f) + K0 * holderPaperNorm μ diff := add_le_add hNw1 hNw_Tf
        _ ≤ K1 * (Cseq r * holderPaperNorm μ diff) + K0 * holderPaperNorm μ diff := by gcongr
        _ = (K1 * Cseq r + K0) * holderPaperNorm μ diff := by ring
  have hCk := hiter_f k
  have hNw_tri : Nw (fn - f) ≤ Nw (fn - Tkf) + Nw (Tkf - f) := by
    have hsplit : fn - f = (fn - Tkf) + (Tkf - f) := by abel
    rw [hsplit]; exact hNw_add _ _
  have hNw_le : Nw (fn - f) ≤ (Cseq k / (1 - q)) * holderPaperNorm μ diff := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1q]; linarith
  have hpn_le : holderPaperNorm μ (fn - f) ≤ max 1 w⁻¹ * Nw (fn - f) := by
    rw [holderPaperNorm_apply]
    refine max_le ?_ ?_
    · exact (le_max_left _ _).trans (le_mul_of_one_le_left (hNw_nonneg _) (le_max_left 1 _))
    · calc
        holderPaperSeminorm μ (fn - f) = w⁻¹ * (w * holderPaperSeminorm μ (fn - f)) := by
          field_simp
        _ ≤ max 1 w⁻¹ * Nw (fn - f) :=
          mul_le_mul (le_max_right 1 _) (le_max_right _ _)
            (mul_nonneg hw.le (holderPaperSeminorm_nonneg μ _)) (by positivity)
  calc
    holderPaperNorm μ (fn - f) ≤ max 1 w⁻¹ * Nw (fn - f) := hpn_le
    _ ≤ max 1 w⁻¹ * ((Cseq k / (1 - q)) * holderPaperNorm μ diff) :=
      mul_le_mul_of_nonneg_left hNw_le (by positivity)
    _ = (max 1 w⁻¹ * (Cseq k / (1 - q))) * holderPaperNorm μ diff := by ring

/-- Quantitative Hölder error bound valid for **all** variable scaling functions $\alpha_i \in
\mathcal{H}^{0,\mu}$ satisfying $M = \max_i (\|\alpha_i\|_\infty / a_i^\mu) < 1/2$
(without smallness restrictions on $|\alpha_i|_\mu$). -/
theorem holderPaperNorm_holderNNAlphaFractal_sub_le_of_supBound_lt_half
    {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1 / 2)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    let hab := hp (Fin.lt_def.mpr (NeZero.pos N))
    let hα1 : holderVarScaleSupBound μ p α < 1 := hα.trans (by norm_num)
    let M := holderVarScaleSupBound μ p α
    let L := holderVarScaleSeminormBound μ p α
    let w := (1 - 2 * M) / (4 * (L + 1))
    holderPaperNorm μ (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα1 hn f - f) ≤
      (max 1 w⁻¹ * max M (2 * w * (M + L)) / ((1 - 2 * M) / 2)) *
        holderPaperNorm μ (f - nnInterpHolder (m := m) hσ_holder hμ0 hab n f) := by
  intro hab hα1 M L w
  let fn := holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα1 hn f
  let Tf := holderVarRBOp hσ hσ_holder hμ0 hp α hn f f (f_mem_holderEndpointInterpSpace hp f)
  let diff := f - nnInterpHolder (m := m) hσ_holder hμ0 hab n f
  have hM0 : 0 ≤ M := holderVarScaleSupBound_nonneg μ hp α
  have hL0 : 0 ≤ L := holderVarScaleSeminormBound_nonneg μ hp α
  have h1M : 0 ≤ 1 - 2 * M := by dsimp [M]; linarith
  have hw : 0 < w := div_pos (by dsimp [M]; linarith) (by linarith)
  let q := (1 + 2 * M) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have h1q : 0 < 1 - q := by dsimp [q]; linarith
  let Nw : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ → ℝ :=
    fun φ ↦ max ‖φ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ φ)
  have hNw_nonneg : ∀ φ, 0 ≤ Nw φ := fun _ ↦ le_max_of_le_left (norm_nonneg _)
  have hNw_add : ∀ φ ψ, Nw (φ + ψ) ≤ Nw φ + Nw ψ := fun φ ψ ↦ by
    change max ‖(φ + ψ).toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ (φ + ψ)) ≤
      max ‖φ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ φ) +
        max ‖ψ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ ψ)
    refine max_le ?_ ?_
    · rw [TauCeti.HolderSpace.toBoundedContinuousFunction_add]
      exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · have hadd := holderPaperSeminorm_add_le μ φ ψ
      have hmul := mul_le_mul_of_nonneg_left hadd hw.le
      linarith [le_max_right ‖φ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ φ),
        le_max_right ‖ψ.toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ ψ)]
  have hNw_contr : Nw (holderVarRBOp hσ hσ_holder hμ0 hp α hn f fn
      (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα1 hn f) - Tf) ≤
      q * Nw (fn - f) := by
    have hsup := norm_toBoundedContinuousFunction_varRBOp_sub_le hσ hσ_holder hμ0 hp α hn f fn f
      (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα1 hn f)
      (f_mem_holderEndpointInterpSpace hp f)
    have hsem := holderPaperSeminorm_varRBOp_sub_le hσ hσ_holder hμ0 hp α hn f fn f
      (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα1 hn f)
      (f_mem_holderEndpointInterpSpace hp f)
    change max _ _ ≤ _
    refine max_le ?_ ?_
    · exact hsup.trans (mul_le_mul (by dsimp [q]; linarith)
        (le_max_left ‖(fn - f).toBoundedContinuousFunction‖ (w * holderPaperSeminorm μ (fn - f)))
        (norm_nonneg _) hq0)
    · have hwL : 2 * w * L ≤ (1 - 2 * M) / 2 := by
        have h1 : 2 * w * L = ((1 - 2 * M) / 2) * (L / (L + 1)) := by
          dsimp [w]; field_simp; ring
        have h2 : L / (L + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        rw [h1]; nlinarith
      calc
        w * holderPaperSeminorm μ (holderVarRBOp _ _ _ _ _ _ _ _ _ - Tf) ≤
            w * (2 * (M * holderPaperSeminorm μ (fn - f) +
              L * ‖(fn - f).toBoundedContinuousFunction‖)) :=
          mul_le_mul_of_nonneg_left hsem hw.le
        _ = 2 * M * (w * holderPaperSeminorm μ (fn - f)) +
              (2 * w * L) * ‖(fn - f).toBoundedContinuousFunction‖ := by ring
        _ ≤ 2 * M * Nw (fn - f) + ((1 - 2 * M) / 2) * Nw (fn - f) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
        _ = q * Nw (fn - f) := by dsimp [q]; ring
  have hNw_Tf : Nw (Tf - f) ≤ max M (2 * w * (M + L)) * holderPaperNorm μ diff := by
    obtain ⟨hsup, hsem⟩ := sup_and_seminorm_varRBOp_self_sub_le hσ hσ_holder hμ0 hp α hn f
    change max _ _ ≤ _
    refine max_le ?_ ?_
    · exact hsup.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (norm_nonneg _) (le_max_of_le_left hM0))
    · calc
        w * holderPaperSeminorm μ (Tf - f) ≤
            w * (2 * (M * holderPaperSeminorm μ diff +
              L * ‖diff.toBoundedContinuousFunction‖)) :=
          mul_le_mul_of_nonneg_left hsem hw.le
        _ ≤ w * (2 * (M * holderPaperNorm μ diff + L * holderPaperNorm μ diff)) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
        _ = (2 * w * (M + L)) * holderPaperNorm μ diff := by ring
        _ ≤ max M (2 * w * (M + L)) * holderPaperNorm μ diff :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (holderPaperNorm_nonneg μ diff)
  have hfix := holderNNAlphaFractal_fixedPoint hσ hσ_holder hμ0 hμ1 hp α hα1 hn f
  have hNw_tri : Nw (fn - f) ≤
      Nw (holderVarRBOp hσ hσ_holder hμ0 hp α hn f fn
        (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα1 hn f) - Tf) +
      Nw (Tf - f) := by
    have hsplit : fn - f =
        (holderVarRBOp hσ hσ_holder hμ0 hp α hn f fn
          (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα1 hn f) - Tf) +
          (Tf - f) := by rw [hfix]; abel
    rw [hsplit]; exact hNw_add _ _
  have hNw_le : Nw (fn - f) ≤
      (max M (2 * w * (M + L)) / ((1 - 2 * M) / 2)) * holderPaperNorm μ diff := by
    have h1q_eq : 1 - q = (1 - 2 * M) / 2 := by dsimp [q]; ring
    rw [← h1q_eq, div_mul_eq_mul_div, le_div_iff₀ h1q]; linarith
  have hpn_le : holderPaperNorm μ (fn - f) ≤ max 1 w⁻¹ * Nw (fn - f) := by
    rw [holderPaperNorm_apply]
    refine max_le ?_ ?_
    · exact (le_max_left _ _).trans (le_mul_of_one_le_left (hNw_nonneg _) (le_max_left 1 _))
    · calc
        holderPaperSeminorm μ (fn - f) = w⁻¹ * (w * holderPaperSeminorm μ (fn - f)) := by
          field_simp
        _ ≤ max 1 w⁻¹ * Nw (fn - f) :=
          mul_le_mul (le_max_right 1 _) (le_max_right _ _)
            (mul_nonneg hw.le (holderPaperSeminorm_nonneg μ _)) (by positivity)
  calc
    holderPaperNorm μ (fn - f) ≤ max 1 w⁻¹ * Nw (fn - f) := hpn_le
    _ ≤ max 1 w⁻¹ * ((max M (2 * w * (M + L)) / ((1 - 2 * M) / 2)) * holderPaperNorm μ diff) :=
      mul_le_mul_of_nonneg_left hNw_le (by positivity)
    _ = (max 1 w⁻¹ * max M (2 * w * (M + L)) / ((1 - 2 * M) / 2)) * holderPaperNorm μ diff := by
      ring

/-- A globally `Kσ`-Lipschitz function in $\mathcal{A}(m)$ is globally `(Kσ + 1)`-Hölder of
every exponent $0 < \mu \le 1$. -/
theorem holderWith_of_inSigmoidalClass_lipschitzWith {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_lip : LipschitzWith Kσ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    HolderWith (Kσ + 1) μ σ := by
  rw [holderWith_real_iff]
  intro x y
  push_cast
  rcases le_or_gt |x - y| 1 with hle | hgt
  · have hlip : |σ x - σ y| ≤ (Kσ : ℝ) * |x - y| := by
      simpa [Real.dist_eq] using hσ_lip.dist_le_mul x y
    have hrpow : |x - y| ≤ |x - y| ^ (μ : ℝ) :=
      Real.self_le_rpow_of_le_one (abs_nonneg _) hle hμ1
    calc
      |σ x - σ y| ≤ (Kσ : ℝ) * |x - y| ^ (μ : ℝ) :=
        hlip.trans (mul_le_mul_of_nonneg_left hrpow (NNReal.coe_nonneg _))
      _ ≤ ((Kσ : ℝ) + 1) * |x - y| ^ (μ : ℝ) := by
        nlinarith [Real.rpow_nonneg (abs_nonneg (x - y)) (μ : ℝ)]
  · have h01 : |σ x - σ y| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hσ.nonneg x, hσ.le_one y], by linarith [hσ.le_one x, hσ.nonneg y]⟩
    have hrpow : 1 ≤ |x - y| ^ (μ : ℝ) := (Real.one_lt_rpow hgt hμ0).le
    calc
      |σ x - σ y| ≤ 1 := h01
      _ ≤ 1 * |x - y| ^ (μ : ℝ) := by linarith
      _ ≤ ((Kσ : ℝ) + 1) * |x - y| ^ (μ : ℝ) := by
        nlinarith [NNReal.coe_nonneg Kσ, Real.rpow_nonneg (abs_nonneg (x - y)) (μ : ℝ)]

/-- A globally `Kσ`-Hölder function of exponent $\mu$ in $\mathcal{A}(m)$ is globally
`(Kσ + 1)`-Hölder of every lower exponent $0 < \mu' \le \mu$. -/
theorem holderWith_of_inSigmoidalClass_holderWith_le {m : ℝ} {σ : ℝ → ℝ} {Kσ μ μ' : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ)
    (hμ'0 : 0 < μ') (hμ'μ : μ' ≤ μ) :
    HolderWith (Kσ + 1) μ' σ := by
  rw [holderWith_real_iff] at hσ_holder ⊢
  intro x y
  push_cast
  rcases le_or_gt |x - y| 1 with hle | hgt
  · have hhold : |σ x - σ y| ≤ (Kσ : ℝ) * |x - y| ^ (μ : ℝ) := hσ_holder x y
    have hrpow : |x - y| ^ (μ : ℝ) ≤ |x - y| ^ (μ' : ℝ) := by
      rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (NNReal.coe_pos.mpr (hμ'0.trans_le hμ'μ)).ne',
          Real.zero_rpow (NNReal.coe_pos.mpr hμ'0).ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hle (NNReal.coe_le_coe.mpr hμ'μ)
    calc
      |σ x - σ y| ≤ (Kσ : ℝ) * |x - y| ^ (μ' : ℝ) :=
        hhold.trans (mul_le_mul_of_nonneg_left hrpow (NNReal.coe_nonneg _))
      _ ≤ ((Kσ : ℝ) + 1) * |x - y| ^ (μ' : ℝ) := by
        nlinarith [Real.rpow_nonneg (abs_nonneg (x - y)) (μ' : ℝ)]
  · have h01 : |σ x - σ y| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hσ.nonneg x, hσ.le_one y], by linarith [hσ.le_one x, hσ.nonneg y]⟩
    have hrpow : 1 ≤ |x - y| ^ (μ' : ℝ) := (Real.one_lt_rpow hgt hμ'0).le
    calc
      |σ x - σ y| ≤ 1 := h01
      _ ≤ 1 * |x - y| ^ (μ' : ℝ) := by linarith
      _ ≤ ((Kσ : ℝ) + 1) * |x - y| ^ (μ' : ℝ) := by
        nlinarith [NNReal.coe_nonneg Kσ, Real.rpow_nonneg (abs_nonneg (x - y)) (μ' : ℝ)]

/-- A `K`-Lipschitz function on $\mathbb{R}$ is $\mu$-Hölder on $[a, b]$ for $0 \le \mu \le 1$. -/
theorem holderOnWith_of_lipschitzWith {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g)
    {μ : ℝ≥0} (hμ1 : μ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    HolderOnWith (K * Real.toNNReal ((b - a) ^ (1 - (μ : ℝ)))) μ g (Set.Icc a b) := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mul,
    Real.coe_toNNReal _ (Real.rpow_nonneg (sub_nonneg.mpr hab) _)]
  have hlip : |g x - g y| ≤ (K : ℝ) * |x - y| := by
    simpa [Real.dist_eq] using hg.dist_le_mul x y
  have hxy_le : |x - y| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hrpow : |x - y| = |x - y| ^ (1 - (μ : ℝ)) * |x - y| ^ (μ : ℝ) := by
    have h1 : |x - y| ^ ((1 : ℝ) - (μ : ℝ) + (μ : ℝ)) =
        |x - y| ^ (1 - (μ : ℝ)) * |x - y| ^ (μ : ℝ) :=
      Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hμ1) (NNReal.coe_nonneg μ)
    simpa using h1
  have hpow : |x - y| ^ (1 - (μ : ℝ)) ≤ (b - a) ^ (1 - (μ : ℝ)) :=
    Real.rpow_le_rpow (abs_nonneg _) hxy_le (sub_nonneg.mpr hμ1)
  calc
    |g x - g y| ≤ (K : ℝ) * (|x - y| ^ (1 - (μ : ℝ)) * |x - y| ^ (μ : ℝ)) := hrpow ▸ hlip
    _ ≤ (K : ℝ) * ((b - a) ^ (1 - (μ : ℝ)) * |x - y| ^ (μ : ℝ)) := by gcongr
    _ = (K : ℝ) * (b - a) ^ (1 - (μ : ℝ)) * |x - y| ^ (μ : ℝ) := by ring

private lemma card_active_uniformNodes_le_five {a b x : ℝ} {n : ℕ} (hn : 0 < n)
    (hab : a < b) :
    let h : ℝ := (b - a) / n
    ((Finset.range (n + 1)).filter fun k ↦ |x - uniformNode a b n k| < 2 * h).card ≤ 5 := by
  intro h
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  let t : ℝ := (x - a) / h
  let lo : ℕ := ⌊t - 2⌋₊
  let hi : ℕ := ⌊t + 2⌋₊
  have hsub : ((Finset.range (n + 1)).filter fun k ↦ |x - uniformNode a b n k| < 2 * h) ⊆
      Finset.Icc lo hi := by
    intro k hk
    have hdist : |x - uniformNode a b n k| < 2 * h := (Finset.mem_filter.mp hk).2
    rw [uniformNode_def, abs_lt] at hdist
    have hn_eq : a + (k : ℝ) * ((b - a) / n) = a + (k : ℝ) * h := rfl
    rw [hn_eq] at hdist
    have hlo : t - 2 < (k : ℝ) := by
      dsimp [t]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hh]; linarith [hdist.2]
    have hhi : (k : ℝ) < t + 2 := by
      dsimp [t]; rw [← sub_lt_iff_lt_add, lt_div_iff₀ hh]; linarith [hdist.1]
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · by_cases hneg : t - 2 < 0
      · simp [lo, Nat.floor_of_nonpos hneg.le]
      · push Not at hneg
        exact Nat.floor_le_of_le hlo.le
    · have ht2 : 0 < t + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hhi_lt : (k : ℝ) < (hi : ℝ) + 1 := hhi.trans (Nat.lt_floor_add_one (t + 2))
      have hnat : k < hi + 1 := Nat.cast_lt.mp (by push_cast; exact hhi_lt)
      omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  by_cases ht2 : t + 2 ≤ 0
  · simp [lo, hi, Nat.floor_of_nonpos ht2, Nat.floor_of_nonpos (by linarith : t - 2 ≤ 0)]
  · push Not at ht2
    have hhi_le : (hi : ℝ) ≤ t + 2 := Nat.floor_le ht2.le
    have hlo_gt : t - 2 - 1 < (lo : ℝ) := Nat.sub_one_lt_floor (t - 2)
    have hcast : (hi : ℝ) < ((lo + 5 : ℕ) : ℝ) := by push_cast; linarith
    have hlt : hi < lo + 5 := Nat.cast_lt.mp hcast
    omega

/-- Convergence $\|f - S_{n,\sigma} f\|_{0,\mu} \to 0$ as $n \to \infty$ whenever
$f \in \mathcal{H}^{0,\nu}([a,b])$ for strictly higher exponent $0 < \mu < \nu$ and
$\sigma \in \mathcal{A}(m) \cap \mathcal{H}^{0,\mu}(\mathbb{R})$ (repaired Eq. (31) of
Theorem 4.2). -/
theorem tendsto_holderPaperNorm_nnInterpHolder_of_strictly_higher_holder
    {m : ℝ} {σ : ℝ → ℝ} {Kσ μ ν : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ)
    (hμ0 : 0 < μ) (hμν : μ < ν)
    {a b : ℝ} (hab : a < b)
    (f : TauCeti.HolderSpace ν (Set.Icc a b) ℝ) :
    Tendsto (fun n ↦ holderPaperNorm μ
      (holderSpaceSubExponent hμ0 hμν.le hab.le f -
        nnInterpHolder (m := m) hσ_holder hμ0 hab n
          (holderSpaceSubExponent hμ0 hμν.le hab.le f))) atTop (𝓝 0) := by
  let fμ := holderSpaceSubExponent hμ0 hμν.le hab.le f
  let Kf : ℝ := holderPaperSeminorm ν f
  have hKf0 : 0 ≤ Kf := holderPaperSeminorm_nonneg ν f
  let C : ℝ := Kf * ((b - a) ^ (μ : ℝ) + 2 +
    10 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) * (2 : ℝ) ^ (ν : ℝ))
  have hC0 : 0 ≤ C := by
    have hm0 : 0 < m := hσ.pos
    have : 0 ≤ (b - a) ^ (μ : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr hab.le) _
    have : 0 ≤ (2 * m) ^ (μ : ℝ) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ (2 : ℝ) ^ (ν : ℝ) := Real.rpow_nonneg zero_le_two _
    dsimp [C]; positivity
  have hbound : ∀ {n : ℕ} (hn : 0 < n),
      holderPaperNorm μ (fμ - nnInterpHolder (m := m) hσ_holder hμ0 hab n fμ) ≤
        C * ((b - a) / n) ^ ((ν : ℝ) - (μ : ℝ)) := by
    intro n hn
    set h : ℝ := (b - a) / n
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
    set sn := nnInterpHolder (m := m) hσ_holder hμ0 hab n fμ
    have hsn_eq : ∀ x : Set.Icc a b, sn x =
        ∑ k ∈ Finset.range (n + 1),
          f (clampIcc hab.le (uniformNode a b n k)) *
            sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)) := by
      intro x
      dsimp [sn]
      rw [nnInterpHolder_apply,
        nnInterpMap_eq_nnInterpEval (hσ_holder.continuous hμ0) hab.le n
          fμ.toBoundedContinuousFunction.toContinuousMap
          (fun u ↦ f (clampIcc hab.le u))
          (fun u hu ↦ by
            rw [clampIcc_of_mem hab.le hu, BoundedContinuousFunction.coe_toContinuousMap,
              TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
            exact (holderSpaceSubExponent_apply hμ0 hμν.le hab.le f ⟨u, hu⟩).symm),
        nnInterpEval_apply]
      rfl
    have hsup_pt : ∀ x : Set.Icc a b, |(fμ - sn) x| ≤ Kf * h ^ (ν : ℝ) := by
      intro x
      have hsum : ∑ k ∈ Finset.range (n + 1),
          sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)) = 1 :=
        sum_sigmoidalKernel_eq_one hσ hab hn x.2
      rw [TauCeti.HolderSpace.sub_apply, hsn_eq x]
      have hdiff : fμ x - ∑ k ∈ Finset.range (n + 1),
          f (clampIcc hab.le (uniformNode a b n k)) *
            sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)) =
          ∑ k ∈ Finset.range (n + 1),
            (f x - f (clampIcc hab.le (uniformNode a b n k))) *
              sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)) := by
        have hfx : fμ x = f x := holderSpaceSubExponent_apply hμ0 hμν.le hab.le f x
        rw [hfx]
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
      rw [hdiff]
      calc
        |∑ k ∈ Finset.range (n + 1), _ * _| ≤
            ∑ k ∈ Finset.range (n + 1),
              |(f x - f (clampIcc hab.le (uniformNode a b n k))) *
                sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              (Kf * h ^ (ν : ℝ)) *
                sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hw0 : 0 ≤ sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)) :=
            sigmoidalKernel_nonneg hσ _
          rw [abs_mul, abs_of_nonneg hw0]
          by_cases hd : |x.1 - uniformNode a b n k| ≤ h
          · have hk_mem := uniformNode_mem_Icc hab.le n (Finset.mem_range_succ_iff.mp hk)
            have hcl : (clampIcc hab.le (uniformNode a b n k)).1 = uniformNode a b n k :=
              congrArg Subtype.val (clampIcc_of_mem hab.le hk_mem)
            have hinc := abs_sub_le_holderPaperSeminorm_mul ν f x
              (clampIcc hab.le (uniformNode a b n k))
            rw [hcl] at hinc
            have hp := Real.rpow_le_rpow (abs_nonneg _) hd (NNReal.coe_nonneg ν)
            exact mul_le_mul_of_nonneg_right
              (hinc.trans (mul_le_mul_of_nonneg_left hp hKf0)) hw0
          · have hgt : h ≤ |x.1 - uniformNode a b n k| := (lt_of_not_ge hd).le
            have habs : 2 * m ≤ |2 * m / h * (x.1 - uniformNode a b n k)| := by
              rw [abs_mul, abs_div, abs_of_pos (by linarith [hσ.pos]), abs_of_pos hh_pos]
              calc
                2 * m = (2 * m / h) * h := by field_simp
                _ ≤ (2 * m / h) * |x.1 - uniformNode a b n k| :=
                  mul_le_mul_of_nonneg_left hgt (div_nonneg (by linarith [hσ.pos]) hh_pos.le)
            rw [sigmoidalKernel_eq_zero_of_abs_ge hσ habs, mul_zero]
            positivity
        _ = (Kf * h ^ (ν : ℝ)) * ∑ k ∈ Finset.range (n + 1),
              sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)) := by
          rw [← Finset.mul_sum]
        _ = Kf * h ^ (ν : ℝ) := by rw [hsum, mul_one]
    have hsup : ‖(fμ - sn).toBoundedContinuousFunction‖ ≤
        C * h ^ ((ν : ℝ) - (μ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg hC0 (Real.rpow_nonneg hh_pos.le _))]
      intro x
      rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs]
      have hh_le : h ≤ b - a := by
        dsimp [h]; rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
        nlinarith [sub_pos.mpr hab, (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
      have hpow : h ^ (ν : ℝ) ≤ (b - a) ^ (μ : ℝ) * h ^ ((ν : ℝ) - (μ : ℝ)) := by
        have h1 : h ^ (ν : ℝ) = h ^ (μ : ℝ) * h ^ ((ν : ℝ) - (μ : ℝ)) := by
          rw [← Real.rpow_add hh_pos, add_sub_cancel]
        have h2 := Real.rpow_le_rpow hh_pos.le hh_le (NNReal.coe_nonneg μ)
        rw [h1]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hh_pos.le _)
      refine (hsup_pt x).trans ((mul_le_mul_of_nonneg_left hpow hKf0).trans ?_)
      have hC_ge : Kf * (b - a) ^ (μ : ℝ) ≤ C := by
        have h2ν : 0 ≤ (2 : ℝ) ^ (ν : ℝ) := Real.rpow_nonneg zero_le_two _
        have hm0 : 0 < m := hσ.pos
        have h2mμ : 0 ≤ (2 * m) ^ (μ : ℝ) := Real.rpow_nonneg (by positivity) _
        have hterm0 : 0 ≤ 2 + 10 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) * (2 : ℝ) ^ (ν : ℝ) := by
          positivity
        dsimp [C]; nlinarith
      calc
        Kf * ((b - a) ^ (μ : ℝ) * h ^ ((ν : ℝ) - (μ : ℝ))) =
            (Kf * (b - a) ^ (μ : ℝ)) * h ^ ((ν : ℝ) - (μ : ℝ)) := by ring
        _ ≤ C * h ^ ((ν : ℝ) - (μ : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hh_pos.le _)
    have hsem : holderPaperSeminorm μ (fμ - sn) ≤ C * h ^ ((ν : ℝ) - (μ : ℝ)) := by
      let Ksem : ℝ := Kf * (2 + 10 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) * (2 : ℝ) ^ (ν : ℝ)) *
        h ^ ((ν : ℝ) - (μ : ℝ))
      have hKsem0 : 0 ≤ Ksem := by
        have : 0 ≤ (2 : ℝ) ^ (ν : ℝ) := Real.rpow_nonneg zero_le_two _
        have : 0 < m := hσ.pos
        have : 0 ≤ (2 * m) ^ (μ : ℝ) := Real.rpow_nonneg (by positivity) _
        dsimp [Ksem]; positivity
      have hwith : HolderWith (Real.toNNReal Ksem) μ
          ((fμ - sn : TauCeti.HolderSpace _ _ _) : Set.Icc a b → ℝ) := by
        intro x y
        rw [Subtype.edist_eq, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
          ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg _),
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.coe_toNNReal Ksem hKsem0]
        by_cases hfar : h ≤ |x.1 - y.1|
        · have hp1 : h ^ (ν : ℝ) = h ^ ((ν : ℝ) - (μ : ℝ)) * h ^ (μ : ℝ) := by
            rw [← Real.rpow_add hh_pos, sub_add_cancel]
          have hp2 := Real.rpow_le_rpow hh_pos.le hfar (NNReal.coe_nonneg μ)
          have htri : |(fμ - sn) x - (fμ - sn) y| ≤ |(fμ - sn) x| + |(fμ - sn) y| :=
            abs_sub _ _
          have h2 : |(fμ - sn) x - (fμ - sn) y| ≤
              (2 * Kf * h ^ ((ν : ℝ) - (μ : ℝ))) * |x.1 - y.1| ^ (μ : ℝ) := by
            calc
              |(fμ - sn) x - (fμ - sn) y| ≤ |(fμ - sn) x| + |(fμ - sn) y| := htri
              _ ≤ Kf * h ^ (ν : ℝ) + Kf * h ^ (ν : ℝ) := add_le_add (hsup_pt x) (hsup_pt y)
              _ = (2 * Kf * h ^ ((ν : ℝ) - (μ : ℝ))) * h ^ (μ : ℝ) := by rw [hp1]; ring
              _ ≤ (2 * Kf * h ^ ((ν : ℝ) - (μ : ℝ))) * |x.1 - y.1| ^ (μ : ℝ) :=
                mul_le_mul_of_nonneg_left hp2 (by positivity)
          refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
          have h2ν : 0 ≤ (2 : ℝ) ^ (ν : ℝ) := Real.rpow_nonneg zero_le_two _
          have hm0 : 0 < m := hσ.pos
          have h2mμ : 0 ≤ (2 * m) ^ (μ : ℝ) := Real.rpow_nonneg (by positivity) _
          have hterm0 : 0 ≤ 10 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) * (2 : ℝ) ^ (ν : ℝ) := by
            positivity
          dsimp [Ksem]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh_pos.le _)
          nlinarith
        · push Not at hfar
          have hsum_x : ∑ k ∈ Finset.range (n + 1),
              sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)) = 1 :=
            sum_sigmoidalKernel_eq_one hσ hab hn x.2
          have hsum_y : ∑ k ∈ Finset.range (n + 1),
              sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) = 1 :=
            sum_sigmoidalKernel_eq_one hσ hab hn y.2
          have hfx : fμ x = f x := holderSpaceSubExponent_apply hμ0 hμν.le hab.le f x
          have hfy : fμ y = f y := holderSpaceSubExponent_apply hμ0 hμν.le hab.le f y
          have hsplit : (fμ - sn) x - (fμ - sn) y = (f x - f y) -
              ∑ k ∈ Finset.range (n + 1),
                (f x - f (clampIcc hab.le (uniformNode a b n k))) *
                  (sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                    sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))) := by
            let sx := ∑ k ∈ Finset.range (n + 1),
              f (clampIcc hab.le (uniformNode a b n k)) *
                sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))
            let sy := ∑ k ∈ Finset.range (n + 1),
              f (clampIcc hab.le (uniformNode a b n k)) *
                sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k))
            have hsum_diff : ∑ k ∈ Finset.range (n + 1),
                (f x - f (clampIcc hab.le (uniformNode a b n k))) *
                  (sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                    sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))) =
                sx - sy := by
              have h1 : ∀ k,
                  (f x - f (clampIcc hab.le (uniformNode a b n k))) *
                    (sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                      sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))) =
                  (f x * sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                    f x * sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))) -
                  (f (clampIcc hab.le (uniformNode a b n k)) *
                    sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                    f (clampIcc hab.le (uniformNode a b n k)) *
                      sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))) :=
                fun _ ↦ by ring
              simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_x, hsum_y]
              change (f x * 1 - f x * 1) - (sy - sx) = sx - sy
              ring
            rw [TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.sub_apply, hfx, hfy,
              hsn_eq x, hsn_eq y, hsum_diff]
            change (f x - sx) - (f y - sy) = (f x - f y) - (sx - sy)
            ring
          rw [hsplit]
          have hterm1 : |f x - f y| ≤ Kf * h ^ ((ν : ℝ) - (μ : ℝ)) * |x.1 - y.1| ^ (μ : ℝ) := by
            have hinc := abs_sub_le_holderPaperSeminorm_mul ν f x y
            have hνμ_nn : 0 ≤ (ν : ℝ) - (μ : ℝ) :=
              sub_nonneg.mpr (NNReal.coe_le_coe.mpr hμν.le)
            have hp1 : |x.1 - y.1| ^ (ν : ℝ) =
                |x.1 - y.1| ^ ((ν : ℝ) - (μ : ℝ)) * |x.1 - y.1| ^ (μ : ℝ) := by
              have h2 := Real.rpow_add_of_nonneg (abs_nonneg (x.1 - y.1))
                hνμ_nn (NNReal.coe_nonneg μ)
              rwa [sub_add_cancel] at h2
            have hp2 := Real.rpow_le_rpow (abs_nonneg _) hfar.le hνμ_nn
            calc
              |f x - f y| ≤ Kf * (|x.1 - y.1| ^ ((ν : ℝ) - (μ : ℝ)) * |x.1 - y.1| ^ (μ : ℝ)) :=
                hp1 ▸ hinc
              _ ≤ Kf * (h ^ ((ν : ℝ) - (μ : ℝ)) * |x.1 - y.1| ^ (μ : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg (abs_nonneg _) _)) hKf0
              _ = Kf * h ^ ((ν : ℝ) - (μ : ℝ)) * |x.1 - y.1| ^ (μ : ℝ) := by ring
          let act := (Finset.range (n + 1)).filter fun k ↦ |x.1 - uniformNode a b n k| < 2 * h
          have hsum_act : ∑ k ∈ Finset.range (n + 1),
              (f x - f (clampIcc hab.le (uniformNode a b n k))) *
                (sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                  sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))) =
              ∑ k ∈ act,
                (f x - f (clampIcc hab.le (uniformNode a b n k))) *
                  (sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                    sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
            have hge : 2 * h ≤ |x.1 - uniformNode a b n k| := by
              have : ¬ (|x.1 - uniformNode a b n k| < 2 * h) := fun hlt ↦
                hnot (Finset.mem_filter.mpr ⟨hk, hlt⟩)
              linarith
            have hge_y : h ≤ |y.1 - uniformNode a b n k| := by
              have htri : |x.1 - uniformNode a b n k| ≤
                  |x.1 - y.1| + |y.1 - uniformNode a b n k| := by
                simpa using abs_sub_le x.1 y.1 (uniformNode a b n k)
              linarith
            have ha_x : 2 * m ≤ |2 * m / h * (x.1 - uniformNode a b n k)| := by
              rw [abs_mul, abs_div, abs_of_pos (by linarith [hσ.pos]), abs_of_pos hh_pos]
              calc
                2 * m = (2 * m / h) * h := by field_simp
                _ ≤ (2 * m / h) * |x.1 - uniformNode a b n k| :=
                  mul_le_mul_of_nonneg_left (by linarith)
                    (div_nonneg (by linarith [hσ.pos]) hh_pos.le)
            have ha_y : 2 * m ≤ |2 * m / h * (y.1 - uniformNode a b n k)| := by
              rw [abs_mul, abs_div, abs_of_pos (by linarith [hσ.pos]), abs_of_pos hh_pos]
              calc
                2 * m = (2 * m / h) * h := by field_simp
                _ ≤ (2 * m / h) * |y.1 - uniformNode a b n k| :=
                  mul_le_mul_of_nonneg_left hge_y (div_nonneg (by linarith [hσ.pos]) hh_pos.le)
            rw [sigmoidalKernel_eq_zero_of_abs_ge hσ ha_x,
              sigmoidalKernel_eq_zero_of_abs_ge hσ ha_y, sub_self, mul_zero]
          have hker_holder := holderWith_real_iff.mp (holderWith_sigmoidalKernel (m := m) hσ_holder)
          have hterm2 : |∑ k ∈ act,
              (f x - f (clampIcc hab.le (uniformNode a b n k))) *
                (sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                  sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)))| ≤
              (Kf * (10 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) * (2 : ℝ) ^ (ν : ℝ)) *
                h ^ ((ν : ℝ) - (μ : ℝ))) * |x.1 - y.1| ^ (μ : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            let B : ℝ := Kf * (2 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) * (2 : ℝ) ^ (ν : ℝ)) *
              h ^ ((ν : ℝ) - (μ : ℝ)) * |x.1 - y.1| ^ (μ : ℝ)
            have hB0 : 0 ≤ B := by
              have : 0 ≤ (2 : ℝ) ^ (ν : ℝ) := Real.rpow_nonneg zero_le_two _
              have : 0 < m := hσ.pos
              have : 0 ≤ (2 * m) ^ (μ : ℝ) := Real.rpow_nonneg (by positivity) _
              dsimp [B]; positivity
            have h_each : ∀ k ∈ act,
                |(f x - f (clampIcc hab.le (uniformNode a b n k))) *
                  (sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                    sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k)))| ≤ B := by
              intro k hk
              obtain ⟨hk_r, hk_d⟩ := Finset.mem_filter.mp hk
              have hk_mem := uniformNode_mem_Icc hab.le n (Finset.mem_range_succ_iff.mp hk_r)
              have hcl : (clampIcc hab.le (uniformNode a b n k)).1 = uniformNode a b n k :=
                congrArg Subtype.val (clampIcc_of_mem hab.le hk_mem)
              have hinc_f : |f x - f (clampIcc hab.le (uniformNode a b n k))| ≤
                  Kf * (2 * h) ^ (ν : ℝ) := by
                have h1 := abs_sub_le_holderPaperSeminorm_mul ν f x
                  (clampIcc hab.le (uniformNode a b n k))
                rw [hcl] at h1
                exact h1.trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (abs_nonneg _) hk_d.le (NNReal.coe_nonneg ν)) hKf0)
              have hinc_k : |sigmoidalKernel m σ (2 * m / h * (y.1 - uniformNode a b n k)) -
                  sigmoidalKernel m σ (2 * m / h * (x.1 - uniformNode a b n k))| ≤
                  2 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) * h ^ (-(μ : ℝ)) * |x.1 - y.1| ^ (μ : ℝ) := by
                have hk1 := hker_holder (2 * m / h * (y.1 - uniformNode a b n k))
                  (2 * m / h * (x.1 - uniformNode a b n k))
                rw [NNReal.coe_mul, NNReal.coe_ofNat,
                  show 2 * m / h * (y.1 - uniformNode a b n k) -
                    2 * m / h * (x.1 - uniformNode a b n k) =
                      2 * m / h * (y.1 - x.1) by ring] at hk1
                have habs_m : |2 * m / h * (y.1 - x.1)| = (2 * m / h) * |x.1 - y.1| := by
                  rw [abs_mul, abs_div, abs_of_pos (by linarith [hσ.pos]), abs_of_pos hh_pos,
                    abs_sub_comm y.1 x.1]
                have hm_pos : 0 < 2 * m := by linarith [hσ.pos]
                rw [habs_m, Real.mul_rpow (div_nonneg hm_pos.le hh_pos.le) (abs_nonneg _),
                  Real.div_rpow hm_pos.le hh_pos.le] at hk1
                rw [Real.rpow_neg hh_pos.le]
                have hk2 : 2 * (Kσ : ℝ) *
                      ((2 * m) ^ (μ : ℝ) / h ^ (μ : ℝ) * |x.1 - y.1| ^ (μ : ℝ)) =
                    2 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) *
                      (h ^ (μ : ℝ))⁻¹ * |x.1 - y.1| ^ (μ : ℝ) := by
                  ring
                exact hk1.trans_eq hk2
              rw [abs_mul]
              calc
                |f x - f _| * |sigmoidalKernel _ _ _ - sigmoidalKernel _ _ _| ≤
                    (Kf * (2 * h) ^ (ν : ℝ)) *
                      (2 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) *
                        h ^ (-(μ : ℝ)) * |x.1 - y.1| ^ (μ : ℝ)) :=
                  mul_le_mul hinc_f hinc_k (abs_nonneg _)
                    (mul_nonneg hKf0 (Real.rpow_nonneg (by positivity) _))
                _ = Kf * (2 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) * (2 : ℝ) ^ (ν : ℝ)) *
                      (h ^ (ν : ℝ) * h ^ (-(μ : ℝ))) * |x.1 - y.1| ^ (μ : ℝ) := by
                  rw [Real.mul_rpow zero_le_two hh_pos.le]; ring
                _ = B := by
                  rw [← Real.rpow_add hh_pos, ← sub_eq_add_neg]
            calc
              ∑ k ∈ act, _ ≤ ∑ _k ∈ act, B := Finset.sum_le_sum h_each
              _ = (act.card : ℝ) * B := by simp
              _ ≤ 5 * B := mul_le_mul_of_nonneg_right
                (by exact_mod_cast card_active_uniformNodes_le_five hn hab (x := x.1)) hB0
              _ = (Kf * (10 * (Kσ : ℝ) * (2 * m) ^ (μ : ℝ) * (2 : ℝ) ^ (ν : ℝ)) *
                    h ^ ((ν : ℝ) - (μ : ℝ))) * |x.1 - y.1| ^ (μ : ℝ) := by dsimp [B]; ring
          refine (abs_sub _ _).trans ?_
          rw [hsum_act]
          refine (add_le_add hterm1 hterm2).trans ?_
          have hnonneg : 0 ≤ Kf * h ^ ((ν : ℝ) - (μ : ℝ)) * |x.1 - y.1| ^ (μ : ℝ) :=
            mul_nonneg (mul_nonneg hKf0 (Real.rpow_nonneg hh_pos.le _))
              (Real.rpow_nonneg (abs_nonneg _) _)
          dsimp [Ksem]
          linarith
      calc
        holderPaperSeminorm μ (fμ - sn) ≤ (Real.toNNReal Ksem : ℝ) := by
          exact_mod_cast hwith.nnholderNorm_le
        _ = Ksem := Real.coe_toNNReal Ksem hKsem0
        _ ≤ C * h ^ ((ν : ℝ) - (μ : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh_pos.le _)
          have : 0 ≤ (b - a) ^ (μ : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr hab.le) _
          dsimp [C]; nlinarith
    rw [holderPaperNorm_apply]
    exact max_le hsup hsem
  have hstep : Tendsto (fun n : ℕ ↦ (b - a) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrpow_lim : Tendsto (fun n : ℕ ↦ C * ((b - a) / (n : ℝ)) ^ ((ν : ℝ) - (μ : ℝ)))
      atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ C * t ^ ((ν : ℝ) - (μ : ℝ))) :=
      continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hμν.le))
    have h0 : C * (0 : ℝ) ^ ((ν : ℝ) - (μ : ℝ)) = 0 := by
      rw [Real.zero_rpow (sub_pos.mpr (NNReal.coe_lt_coe.mpr hμν)).ne', mul_zero]
    simpa [Function.comp_def, h0] using (hcont.tendsto 0).comp hstep
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ holderPaperNorm_nonneg μ _)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ hbound hn⟩) hrpow_lim

/-- Convergence $\|f_n^\alpha - f\|_{0,\mu} \to 0$ as $n \to \infty$ whenever
$f \in \mathcal{H}^{0,\nu}([a,b])$ for strictly higher exponent $0 < \mu < \nu \le 1$,
$\sigma \in \mathcal{A}(m) \cap \mathcal{H}^{0,\mu}(\mathbb{R})$, and
$M = \max_i (\|\alpha_i\|_\infty / a_i^\mu) < 1$ (repaired Theorem 4.2). -/
theorem tendsto_holderPaperNorm_holderNNAlphaFractal_of_strictly_higher_holder
    {m : ℝ} {σ : ℝ → ℝ} {Kσ μ ν : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ)
    (hμ0 : 0 < μ) (hμν : μ < ν) (hν1 : ν ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1)
    (f : TauCeti.HolderSpace ν (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    let hμ1 : μ ≤ 1 := hμν.le.trans hν1
    let hab := hp (Fin.lt_def.mpr (NeZero.pos N))
    let fμ := holderSpaceSubExponent hμ0 hμν.le hab.le f
    Tendsto (fun n ↦ holderPaperNorm μ
      (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα
        (Nat.succ_pos n) fμ - fμ)) atTop (𝓝 0) := by
  intro hμ1 hab fμ
  obtain ⟨C, _, hC⟩ := holderPaperNorm_holderNNAlphaFractal_sub_le_of_supBound_lt_one
    hσ hσ_holder hμ0 hμ1 hp α hα
  have hS := tendsto_holderPaperNorm_nnInterpHolder_of_strictly_higher_holder
    hσ hσ_holder hμ0 hμν hab f
  have hS_shift : Tendsto (fun n ↦ holderPaperNorm μ
      (fμ - nnInterpHolder (m := m) hσ_holder hμ0 hab (n + 1) fμ)) atTop (𝓝 0) :=
    hS.comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ holderPaperNorm_nonneg μ _)
    (Eventually.of_forall fun n ↦ hC (Nat.succ_pos n) fμ) ?_
  simpa [mul_zero] using hS_shift.const_mul C

/-- Convergence $\|f_n^\alpha - f\|_{0,\mu} \to 0$ as $n \to \infty$ for every Lipschitz
(in particular $C^1$) function $f$ on $[p_0, p_N]$, every $0 < \mu < 1$,
$\sigma \in \mathcal{A}(m) \cap \mathcal{H}^{0,\mu}(\mathbb{R})$, and
$M = \max_i (\|\alpha_i\|_\infty / a_i^\mu) < 1$ (Theorem 4.2). -/
theorem tendsto_holderPaperNorm_holderNNAlphaFractal_of_lipschitz
    {m : ℝ} {σ : ℝ → ℝ} {Kσ Kf μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1)
    {f : ℝ → ℝ} (hf : LipschitzWith Kf f) :
    let hab := hp (Fin.lt_def.mpr (NeZero.pos N))
    let fμ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ :=
      holderSpaceOfHolderOnWith hμ0 (holderOnWith_of_lipschitzWith hf hμ1.le hab.le)
    Tendsto (fun n ↦ holderPaperNorm μ
      (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1.le hp α hα
        (Nat.succ_pos n) fμ - fμ)) atTop (𝓝 0) := by
  intro hab fμ
  let f₁ : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last N))) ℝ :=
    holderSpaceOfHolderOnWith zero_lt_one
      (holderOnWith_of_lipschitzWith hf le_rfl hab.le)
  have heq : holderSpaceSubExponent hμ0 hμ1.le hab.le f₁ = fμ :=
    TauCeti.HolderSpace.ext fun x ↦ by simp [f₁, fμ]
  simpa only [heq] using tendsto_holderPaperNorm_holderNNAlphaFractal_of_strictly_higher_holder
    hσ hσ_holder hμ0 hμ1 le_rfl hp α hα f₁

/-- Sub-exponent convergence $\|f_n^\alpha - f\|_{0,\mu'} \to 0$ as $n \to \infty$ for every
$f \in \mathcal{H}^{0,\mu}([p_0, p_N])$, every $0 < \mu' < \mu \le 1$,
$\sigma \in \mathcal{A}(m) \cap \mathcal{H}^{0,\mu}(\mathbb{R})$, and
$M = \max_i (\|\alpha_i\|_\infty / a_i^\mu) < 1$ (Theorem 4.2). -/
theorem tendsto_holderPaperNorm_holderNNAlphaFractal_sub_exponent
    {m : ℝ} {σ : ℝ → ℝ} {Kσ μ μ' : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ)
    (hμ'0 : 0 < μ') (hμ'μ : μ' < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    let hμ0 : 0 < μ := hμ'0.trans hμ'μ
    let hab := hp (Fin.lt_def.mpr (NeZero.pos N))
    let emb := holderSpaceSubExponent hμ'0 hμ'μ.le hab.le
    Tendsto (fun n ↦ holderPaperNorm μ'
      (emb (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα (Nat.succ_pos n) f) - emb f))
      atTop (𝓝 0) := by
  intro hμ0 hab emb
  have hμ'1 : μ' ≤ 1 := hμ'μ.le.trans hμ1
  let hσ_holder' : HolderWith (Kσ + 1) μ' σ :=
    holderWith_of_inSigmoidalClass_holderWith_le hσ hσ_holder hμ'0 hμ'μ.le
  let α' : Fin N → TauCeti.HolderSpace μ' (Set.Icc (p 0) (p (Fin.last N))) ℝ := fun i ↦ emb (α i)
  have hα' : holderVarScaleSupBound μ' p α' < 1 := by
    refine lt_of_le_of_lt (Finset.sup'_le _ _ fun i _ ↦ ?_) hα
    have ha_pos : 0 < fifScaleCoeff p i := fifScaleCoeff_pos hp i
    have ha_le : fifScaleCoeff p i ≤ 1 := by
      rw [fifScaleCoeff_apply, div_le_one (sub_pos.mpr hab)]
      exact sub_le_sub (hp.monotone (Fin.le_last _)) (hp.monotone (Fin.zero_le _))
    have hnrm : ‖(α' i).toBoundedContinuousFunction‖ = ‖(α i).toBoundedContinuousFunction‖ := by
      congr 1
      ext x
      rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
        TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
      exact holderSpaceSubExponent_apply hμ'0 hμ'μ.le hab.le (α i) x
    have hrpow : (fifScaleCoeff p i) ^ (μ : ℝ) ≤ (fifScaleCoeff p i) ^ (μ' : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le hμ'μ.le
    rw [hnrm]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos ha_pos _) hrpow).trans
      (Finset.le_sup' (fun j : Fin N ↦
        ‖(α j).toBoundedContinuousFunction‖ / (fifScaleCoeff p j) ^ (μ : ℝ)) (Finset.mem_univ i))
  have heq : ∀ n : ℕ,
      emb (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα (Nat.succ_pos n) f) =
      holderNNAlphaFractal hσ hσ_holder' hμ'0 hμ'1 hp α' hα' (Nat.succ_pos n) (emb f) := by
    intro n
    let fn := holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα (Nat.succ_pos n) f
    have hmem_fn := holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα
      (Nat.succ_pos n) f
    have hmem' : emb fn ∈ holderEndpointInterpSpace μ' (p 0) (p (Fin.last N))
        (emb f ⟨p 0, left_mem_Icc.mpr hab.le⟩) (emb f ⟨p (Fin.last N), right_mem_Icc.mpr hab.le⟩) :=
      ⟨fun ha ↦ by simpa [emb] using hmem_fn.1 ha, fun hb ↦ by simpa [emb] using hmem_fn.2 hb⟩
    have hfix' : holderVarRBOp hσ hσ_holder' hμ'0 hp α' (Nat.succ_pos n) (emb f) (emb fn) hmem' =
        emb fn := by
      refine TauCeti.HolderSpace.ext fun x ↦ ?_
      have hxU : x.1 ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) :=
        (iUnion_Icc_eq_Icc hp.monotone).symm ▸ x.2
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      rw [holderVarRBOp_apply_of_mem hσ hσ_holder' hμ'0 hp α' (Nat.succ_pos n) (emb f) (emb fn)
        hmem' hi]
      conv_rhs =>
        rw [show emb fn x = fn x from holderSpaceSubExponent_apply hμ'0 hμ'μ.le hab.le fn x,
          holderNNAlphaFractal_eq_of_mem hσ hσ_holder hμ0 hμ1 hp α hα (Nat.succ_pos n) f hi]
      let u : Set.Icc (p 0) (p (Fin.last N)) :=
        ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hi⟩
      have h1 : emb f x = f x := holderSpaceSubExponent_apply hμ'0 hμ'μ.le hab.le f x
      have h2 : α' i u = α i u := holderSpaceSubExponent_apply hμ'0 hμ'μ.le hab.le (α i) u
      have h3 : emb fn u = fn u := holderSpaceSubExponent_apply hμ'0 hμ'μ.le hab.le fn u
      have h4 : nnInterpHolder (m := m) hσ_holder' hμ'0 hab (n + 1) (emb f) u =
          nnInterpHolder (m := m) hσ_holder hμ0 hab (n + 1) f u := by
        rw [nnInterpHolder_apply, nnInterpHolder_apply, nnInterpMap_apply, nnInterpMap_apply,
          nnInterpEval_apply, nnInterpEval_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [BoundedContinuousFunction.coe_toContinuousMap,
          BoundedContinuousFunction.coe_toContinuousMap,
          TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
          TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
        exact holderSpaceSubExponent_apply hμ'0 hμ'μ.le hab.le f _
      change emb f x + α' i u * (emb fn u -
          nnInterpHolder (m := m) hσ_holder' hμ'0 hab (n + 1) (emb f) u) =
        f x + α i u * (fn u - nnInterpHolder (m := m) hσ_holder hμ0 hab (n + 1) f u)
      rw [h1, h2, h3, h4]
    exact (existsUnique_holderNNAlphaFractal_fixedPoint hσ hσ_holder' hμ'0 hμ'1 hp α' hα'
      (Nat.succ_pos n) (emb f)).unique ⟨hmem', hfix'⟩
      ⟨holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder' hμ'0 hμ'1 hp α' hα'
        (Nat.succ_pos n) (emb f),
       holderNNAlphaFractal_fixedPoint hσ hσ_holder' hμ'0 hμ'1 hp α' hα' (Nat.succ_pos n) (emb f)⟩
  simpa only [heq] using tendsto_holderPaperNorm_holderNNAlphaFractal_of_strictly_higher_holder
    hσ hσ_holder' hμ'0 hμ'μ hμ1 hp α' hα' f

/-- Non-degenerate constructive witness on $[0, 1]$ with $\mu = 1/2$, $N = 3$
($p = (0, 1/3, 2/3, 1)$), ramp sigmoidal $\sigma \in \mathcal{A}(1) \cap \mathcal{H}^{0,1/2}$,
variable scaling functions $\alpha_0(t) = (1 + t)/36$, $\alpha_1(t) = (2 - t)/48$,
$\alpha_2(t) = (1 + t)/48$ (with $4 M' < 2/3 < 1$ and $M < 1/6 < 1/2 < 1$), and identity base
$f(t) = t$, exhibiting fixed points $f_n^\alpha \in \mathcal{H}^{0,1/2}_{0,1}([0,1])$
satisfying Theorem 4.2's quantitative bound and converging to $f$ in both $\|\cdot\|_{0,1/2}$
and $\|\cdot\|_{0,1/4}$. -/
theorem exists_nondegenerate_holderNNAlphaFractal_witness :
    let μ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let μ' : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    let hμ0 : (0 : ℝ≥0) < μ := Subtype.mk_lt_mk.mpr (by norm_num : (0 : ℝ) < 1 / 2)
    let hμ1 : μ ≤ 1 := Subtype.mk_le_mk.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let hμ'0 : (0 : ℝ≥0) < μ' := Subtype.mk_lt_mk.mpr (by norm_num : (0 : ℝ) < 1 / 4)
    let hμ'μ : μ' ≤ μ := Subtype.mk_le_mk.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    ∃ (m : ℝ) (σ : ℝ → ℝ) (Kσ : ℝ≥0)
      (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ)
      (p : Fin 4 → ℝ) (hp : StrictMono p)
      (α : Fin 3 → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last 3))) ℝ)
      (_ : 4 * holderVarScaleCombinedBound μ p α < 1)
      (_ : holderVarScaleSupBound μ p α < 1 / 2)
      (hα : holderVarScaleSupBound μ p α < 1)
      (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last 3))) ℝ),
      0 < m ∧ (∀ i : Fin 3, α i ≠ 0) ∧ α 0 ≠ α 1 ∧
      f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩ ≠
        f ⟨p (Fin.last 3), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩ ∧
      (∀ n : ℕ,
        holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα (Nat.succ_pos n) f
          ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩ =
          f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩ ∧
        holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα (Nat.succ_pos n) f
          ⟨p (Fin.last 3), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩ =
          f ⟨p (Fin.last 3), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) ∧
      (∀ n : ℕ,
        holderPaperNorm μ (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα
          (Nat.succ_pos n) f - f) ≤
          (4 * holderVarScaleCombinedBound μ p α /
            (1 - 4 * holderVarScaleCombinedBound μ p α)) *
            holderPaperNorm μ (f - nnInterpHolder (m := m) hσ_holder hμ0
              (hp (Fin.lt_def.mpr (NeZero.pos 3))) (n + 1) f)) ∧
      Tendsto (fun n ↦ holderPaperNorm μ
        (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα (Nat.succ_pos n) f - f))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ holderPaperNorm μ'
        (holderSpaceSubExponent hμ'0 hμ'μ (hp.monotone (Fin.zero_le _))
          (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα (Nat.succ_pos n) f) -
          holderSpaceSubExponent hμ'0 hμ'μ (hp.monotone (Fin.zero_le _)) f))
        atTop (𝓝 0) := by
  intro μ μ' hμ0 hμ1 hμ'0 hμ'μ
  have hμlt1 : μ < 1 := Subtype.mk_lt_mk.mpr (by norm_num : (1 / 2 : ℝ) < 1)
  have hμ'lt : μ' < μ := Subtype.mk_lt_mk.mpr (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hσ : InSigmoidalClass 1 (rampSigmoidal 1) := inSigmoidalClass_rampSigmoidal zero_lt_one
  have hσ_lip : LipschitzWith 1 (rampSigmoidal 1) := by
    let half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    have hlin : LipschitzWith half (fun x : ℝ ↦ (x + 1) / (2 * (1 : ℝ))) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        change |(x + 1) / (2 * 1) - (y + 1) / (2 * 1)| ≤ (1 / 2 : ℝ) * |x - y|
        rw [show (x + 1) / (2 * 1) - (y + 1) / (2 * 1) = (x - y) / 2 by ring,
          abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
        linarith [abs_nonneg (x - y)]
    have hmin : LipschitzWith (1 * half) (fun x : ℝ ↦ min 1 ((x + 1) / (2 * (1 : ℝ)))) :=
      (LipschitzWith.id.const_min 1).comp hlin
    have hmax : LipschitzWith (1 * (1 * half)) (rampSigmoidal 1) :=
      (LipschitzWith.id.const_max 0).comp hmin
    exact hmax.weaken (by change (1 : ℝ) * (1 * (1 / 2)) ≤ 1; norm_num)
  let p : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  have hp : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [p]
  have ha_eq : ∀ i : Fin 3, fifScaleCoeff p i = 1 / 3 := fun i ↦ by
    fin_cases i <;> norm_num [fifScaleCoeff_apply, p]
  have ha_rpow : (1 / 2 : ℝ) < (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((1 / 2 : ℝ)) ^ (2 : ℕ) < (((1 / 3 : ℝ) ^ (1 / 2 : ℝ))) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((1 / 3 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (1 / 2 : ℝ)]
  have hp_le : p 0 ≤ p (Fin.last 3) := hp.monotone (Fin.zero_le _)
  let c36 : ℝ≥0 := ⟨1 / 36, by norm_num⟩
  have hα0_lip : HolderOnWith (c36 * Real.toNNReal ((p (Fin.last 3) - p 0) ^ (1 - (μ : ℝ)))) μ
      (fun t : ℝ ↦ (1 + t) / 36) (Set.Icc (p 0) (p (Fin.last 3))) :=
    holderOnWith_of_lipschitzWith (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        show (1 + x) / 36 - (1 + y) / 36 = (x - y) / 36 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 36)]
      change |x - y| / 36 ≤ (1 / 36 : ℝ) * |x - y|
      linarith [abs_nonneg (x - y)]) hμ1 hp_le
  have hα1_lip : HolderOnWith (c36 * Real.toNNReal ((p (Fin.last 3) - p 0) ^ (1 - (μ : ℝ)))) μ
      (fun t : ℝ ↦ (2 - t) / 48) (Set.Icc (p 0) (p (Fin.last 3))) :=
    holderOnWith_of_lipschitzWith (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        show (2 - x) / 48 - (2 - y) / 48 = -(x - y) / 48 by ring, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 48)]
      change |x - y| / 48 ≤ (1 / 36 : ℝ) * |x - y|
      linarith [abs_nonneg (x - y)]) hμ1 hp_le
  have hα2_lip : HolderOnWith (c36 * Real.toNNReal ((p (Fin.last 3) - p 0) ^ (1 - (μ : ℝ)))) μ
      (fun t : ℝ ↦ (1 + t) / 48) (Set.Icc (p 0) (p (Fin.last 3))) :=
    holderOnWith_of_lipschitzWith (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        show (1 + x) / 48 - (1 + y) / 48 = (x - y) / 48 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 48)]
      change |x - y| / 48 ≤ (1 / 36 : ℝ) * |x - y|
      linarith [abs_nonneg (x - y)]) hμ1 hp_le
  let α0 : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last 3))) ℝ :=
    holderSpaceOfHolderOnWith hμ0 hα0_lip
  let α1 : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last 3))) ℝ :=
    holderSpaceOfHolderOnWith hμ0 hα1_lip
  let α2 : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last 3))) ℝ :=
    holderSpaceOfHolderOnWith hμ0 hα2_lip
  let α : Fin 3 → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last 3))) ℝ := ![α0, α1, α2]
  have hα_comb : 4 * holderVarScaleCombinedBound μ p α < 1 := by
    have hcomb_lt : holderVarScaleCombinedBound μ p α < 1 / 6 := by
      rw [holderVarScaleCombinedBound_def]
      refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
      have hnrm : ‖(α i).toBoundedContinuousFunction‖ ≤ 1 / 18 := by
        rw [BoundedContinuousFunction.norm_le (by norm_num)]
        intro x
        rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs]
        have hx0 : 0 ≤ x.1 := x.2.1
        have hx1 : x.1 ≤ 1 := x.2.2
        fin_cases i
        · change |α0 x| ≤ 1 / 18
          rw [holderSpaceOfHolderOnWith_apply, abs_le]; constructor <;> linarith
        · change |α1 x| ≤ 1 / 18
          rw [holderSpaceOfHolderOnWith_apply, abs_le]; constructor <;> linarith
        · change |α2 x| ≤ 1 / 18
          rw [holderSpaceOfHolderOnWith_apply, abs_le]; constructor <;> linarith
      have hp_diff : p (Fin.last 3) - p 0 = 1 := by norm_num [p]
      have hK_coe :
          ((c36 * Real.toNNReal ((p (Fin.last 3) - p 0) ^ (1 - (μ : ℝ))) : ℝ≥0) : ℝ) =
            1 / 36 := by
        rw [hp_diff, Real.one_rpow, Real.toNNReal_one, mul_one]; rfl
      have hsem : holderPaperSeminorm μ (α i) ≤ 1 / 36 := by
        fin_cases i
        · exact (holderPaperSeminorm_holderSpaceOfHolderOnWith_le hμ0 hα0_lip).trans_eq hK_coe
        · exact (holderPaperSeminorm_holderSpaceOfHolderOnWith_le hμ0 hα1_lip).trans_eq hK_coe
        · exact (holderPaperSeminorm_holderSpaceOfHolderOnWith_le hμ0 hα2_lip).trans_eq hK_coe
      have hnum : ‖(α i).toBoundedContinuousFunction‖ + holderPaperSeminorm μ (α i) ≤ 1 / 12 := by
        linarith
      rw [ha_eq i]
      have hden_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      calc
        (‖(α i).toBoundedContinuousFunction‖ + holderPaperSeminorm μ (α i)) /
            (1 / 3 : ℝ) ^ (μ : ℝ)
          ≤ (1 / 12 : ℝ) / (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
            exact div_le_div_of_nonneg_right hnum hden_pos.le
        _ < (1 / 12 : ℝ) / (1 / 2 : ℝ) := by
            exact div_lt_div_of_pos_left (by norm_num) (by norm_num) ha_rpow
        _ = 1 / 6 := by norm_num
    linarith
  have hα_sup_le : holderVarScaleSupBound μ p α ≤ holderVarScaleCombinedBound μ p α :=
    Finset.sup'_le _ _ fun i _ ↦ (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (holderPaperSeminorm_nonneg μ _))
      (Real.rpow_pos_of_pos (fifScaleCoeff_pos hp i) _).le).trans
      (le_holderVarScaleCombinedBound i)
  have hα_half : holderVarScaleSupBound μ p α < 1 / 2 := by linarith
  have hα : holderVarScaleSupBound μ p α < 1 := by linarith
  let hσ_holder := holderWith_of_inSigmoidalClass_lipschitzWith hσ hσ_lip hμ0 hμ1
  let f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last 3))) ℝ :=
    holderSpaceOfHolderOnWith hμ0
      (holderOnWith_of_lipschitzWith (LipschitzWith.id (α := ℝ)) hμ1 zero_le_one)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (p 0) (p (Fin.last 3)) := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (p 0) (p (Fin.last 3)) := ⟨zero_le_one, le_rfl⟩
  have hα_nz : ∀ i : Fin 3, α i ≠ 0 := by
    intro i hi
    have hx := congrArg (fun g ↦ g ⟨0, h0_mem⟩) hi
    fin_cases i <;>
      · dsimp [α, α0, α1, α2] at hx
        rw [holderSpaceOfHolderOnWith_apply] at hx
        norm_num at hx
  have hα01 : α 0 ≠ α 1 := by
    intro hi
    have hx := congrArg (fun g ↦ g ⟨0, h0_mem⟩) hi
    dsimp [α, α0, α1] at hx
    rw [holderSpaceOfHolderOnWith_apply, holderSpaceOfHolderOnWith_apply] at hx
    norm_num at hx
  have hf0 : f ⟨p 0, left_mem_Icc.mpr hp_le⟩ = 0 := by
    rw [holderSpaceOfHolderOnWith_apply]; norm_num [p]
  have hf1 : f ⟨p (Fin.last 3), right_mem_Icc.mpr hp_le⟩ = 1 := by
    rw [holderSpaceOfHolderOnWith_apply]; norm_num [p]
  have hf_ne : f ⟨p 0, left_mem_Icc.mpr hp_le⟩ ≠
      f ⟨p (Fin.last 3), right_mem_Icc.mpr hp_le⟩ := by
    rw [hf0, hf1]; norm_num
  refine ⟨1, rampSigmoidal 1, _, hσ, hσ_holder, p, hp, α, hα_comb, hα_half, hα, f,
    zero_lt_one, hα_nz, hα01, hf_ne, fun n ↦ ⟨?_, ?_⟩, fun n ↦ ?_, ?_, ?_⟩
  · exact (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα
      (Nat.succ_pos n) f).1 (left_mem_Icc.mpr hp_le)
  · exact (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα
      (Nat.succ_pos n) f).2 (right_mem_Icc.mpr hp_le)
  · exact holderPaperNorm_holderNNAlphaFractal_sub_le hσ hσ_holder hμ0 hμ1 hp α hα_comb
      (Nat.succ_pos n) f
  · exact tendsto_holderPaperNorm_holderNNAlphaFractal_of_lipschitz
      hσ hσ_holder hμ0 hμlt1 hp α hα (LipschitzWith.id (α := ℝ))
  · exact tendsto_holderPaperNorm_holderNNAlphaFractal_sub_exponent
      hσ hσ_holder hμ'0 hμ'lt hμ1 hp α hα f

end HolderConvergence

end Papers.arxiv_2505_06229
