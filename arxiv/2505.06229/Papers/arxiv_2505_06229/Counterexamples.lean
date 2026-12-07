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

public import Papers.arxiv_2505_06229.FractalBoxDimension
public import Papers.arxiv_2505_06229.HolderVarRBOpIter
public import Papers.arxiv_2505_06229.NeuralFractalApprox
public import Papers.arxiv_2505_06229.SmoothFractalApprox

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples for `arXiv:2505.06229v2`

Formalizes compiling counterexamples on genuine canonical carriers (`C(Set.Icc 0 1, ℝ)`,
`Metric.upperBoxDim`, `TauCeti.HolderSpace`) demonstrating why six specific claims or proof steps
in `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`) fail under
the paper's stated hypotheses and require the repaired formulations proved in the main modules:

1. **Section 3, Proof of Theorem 3.3 (lines 376–380)**: Strong convergence $S_{n,\rho} f \to f$
   does not imply operator-norm convergence $\|Id - S_{n,\rho}\|_{\infty^*} \to 0$; in fact
   $\|Id - S_{n,\rho}\|_{\infty^*} \ge 1$ for every $n \ge 1$.
2. **Section 4, Proposition 4.1 (lines 503–512)**: Even on a uniform partition
   of $[0, 1]$ with Lipschitz data $f, \ss$, $\ss \ne f$, noncollinear nodes, and
   $\kappa = \sum_{i=1}^N |\alpha_i| = 3/2 > 1$, the box dimension of $G(f^\alpha)$ can equal
   $1 \ne 1 + \log_3(3/2)$.
3. **Section 4, Theorem 4.1 (lines 533–581, Eq. (28), line 569)**: On
   $[0, 1]$ with $N = 3$ ($p = (0, 1/3, 2/3, 1)$) and variable scaling functions $\alpha_i \in
   \mathcal{H}^{0,1}([0, 1])$ satisfying $M = \max_i (\|\alpha_i\|_\infty / a_i) = 1/2 < 1$, the
   raw one-step seminorm contraction $|T\phi - T\psi|_1 \le M |\phi - \psi|_1$ fails
   ($|T\phi - T\psi|_1 \ge 8 > 4 \ge M |\phi - \psi|_1$).
4. **Section 4, Theorem 4.2 (lines 583–601, Eq. (31), line 597)**: On $[0, 1]$ with
   $N = 3$ ($p = (0, 1/3, 2/3, 1)$), $\mu = 1$, ramp sigmoidal $\sigma \in \mathcal{A}(1)$,
   $f(x) = 1/2 - |x - 1/2| \in \mathcal{H}^{0,1}([0, 1])$, and $\alpha = (1/12, 0, 0)$ ($M = 1/4
   < 1$), neither $\|f - S_{n,\rho} f\|_{0,1}$ nor $\|f_n^\alpha - f\|_{0,1}$ tends to $0$ as
   $n \to \infty$ ($\|f - S_{2j+1,\rho} f\|_{0,1} \ge 1$ and $\|f_{2j+1}^\alpha - f\|_{0,1}
   \ge 1/5$ for all $j \in \mathbb{N}$).
5. **Section 5, Theorem 5.1 (lines 660–666)**: Pointwise vertical contractivity
   $|\alpha_i(N)| < 1$ for each $N$ without a uniform bound $\sup_{N,i} |\alpha_i(N)| \le \kappa <
   1$ does not imply double-sequence uniform convergence $f_{n,N}^{\alpha(N)} \to f$ as
   $n, N \to \infty$: for $f(x) = 1/2 - |x - 1/2|$ on $[0, 1]$, $\sigma \in \mathcal{A}(1)$ the
   ramp sigmoidal, and $\alpha_i(N) = 1 - \frac{1}{N+1} < 1$, there exist arbitrarily large
   $(n, N)$ with $\|f_{n,N}^{\alpha(N)} - f\|_\infty \ge 1$.
6. **Section 6, Theorem 6.2 (lines 742–791)**: Requiring $\psi \in C^r[a, b]$ (where $\xi$ is
   denoted $\psi$ on lines 739–743) rather than global $C^r$ regularity $\psi \in C^r(\mathbb{R})$
   does not ensure $C^r[a, b]$ regularity—or even continuity—of $S_{n,r,\rho}(f, \cdot)$, $q_i$,
   or $f^\alpha$ on $[a, b]$.

See `Papers/arxiv_2505_06229/README.md` (`## Formalization Notes`) for full mathematical discussion.
-/

public section

namespace Papers.arxiv_2505_06229

section Counterexamples

open NumericalAnalysis Dynamics Filter Set
open scoped NNReal Topology BoundedContinuousFunction

/-! ### 1. Operator-norm non-convergence in the proof of Theorem 3.3 -/

/-- For every $n \ge 1$, $m \in \mathbb{R}$, and continuous $\sigma : \mathbb{R} \to \mathbb{R}$,
the operator norm $\|Id - S_{n,\rho}\|_{\infty^*}$ on $C([0, 1], \mathbb{R})$ is at least $1$. -/
theorem norm_id_sub_nnInterpCLM_ge_one {m : ℝ} {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) ≤
      ‖ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) -
        nnInterpCLM m σ hσ_cont (0 : ℝ) 1 n‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  let mid : ℝ := 1 / (2 * n)
  have hmid_mem : mid ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp [mid]
    rw [div_le_one h2n_pos]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ max 0 (1 - 2 * n * |x.1 - mid|), by fun_prop⟩
  have hg_mid : g ⟨mid, hmid_mem⟩ = 1 := by
    simp [g, mid]
  have hg_norm : ‖g‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by nlinarith [abs_nonneg (x.1 - mid)])
    · calc
        (1 : ℝ) = |g ⟨mid, hmid_mem⟩| := by rw [hg_mid, abs_one]
        _ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g ⟨mid, hmid_mem⟩
  have hS_zero : nnInterpCLM m σ hσ_cont (0 : ℝ) 1 n g = 0 := by
    ext x
    rw [nnInterpCLM_apply, nnInterpMap_apply, nnInterpEval_apply, ContinuousMap.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hk_mem := uniformNode_mem_Icc (zero_le_one : (0 : ℝ) ≤ 1) n hk_le
    have harg : (⟨min (max (uniformNode 0 1 n k) 0) 1,
        le_min (le_max_right _ _) (hk_mem.1.trans hk_mem.2), min_le_right _ _⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨uniformNode 0 1 n k, hk_mem⟩ := by
      ext; simp [min_eq_left hk_mem.2, max_eq_left hk_mem.1]
    rw [harg]
    have hgk : g ⟨uniformNode 0 1 n k, hk_mem⟩ = 0 := by
      dsimp [g, mid]
      rw [uniformNode_def, max_eq_left_iff]
      have hdiff : ((0 : ℝ) + (k : ℝ) * ((1 - 0) / n)) - 1 / (2 * n) =
          ((2 * (k : ℝ) - 1) / (2 * n)) := by field_simp; ring
      rw [hdiff, abs_div, abs_of_pos h2n_pos]
      have hmul : 2 * (n : ℝ) * (|2 * (k : ℝ) - 1| / (2 * n)) = |2 * (k : ℝ) - 1| := by
        field_simp
      rw [hmul]
      have hint : (1 : ℝ) ≤ |(2 * (k : ℤ) - 1 : ℤ)| := by
        have hne : (2 * (k : ℤ) - 1 : ℤ) ≠ 0 := by omega
        exact_mod_cast Int.one_le_abs hne
      push_cast at hint
      linarith
    rw [hgk, zero_mul]
  let L := ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) -
    nnInterpCLM m σ hσ_cont (0 : ℝ) 1 n
  have hLg : L g = g := by
    simp [L, sub_apply, hS_zero]
  have hbound := L.le_opNorm g
  rw [hLg, hg_norm, mul_one] at hbound
  exact hbound

/-- Counterexample to lines 376–380 of `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`, proof of
Theorem 3.3): for every $m > 0$, the ramp sigmoidal $\sigma \in \mathcal{A}(m)$ satisfies
$\|Id - S_{n,\rho}\|_{\infty^*} \ge 1$ on $C([0, 1], \mathbb{R})$ for all $n \ge 1$, so
$\|Id - S_{n,\rho}\|_{\infty^*} \not\to 0$ as $n \to \infty$. -/
theorem counterexample_theorem3_3_operatorNorm_not_tendsto_zero {m : ℝ} (hm : 0 < m) :
    ∃ (σ : ℝ → ℝ) (hσ_cont : Continuous σ),
      InSigmoidalClass m σ ∧
      (∀ n : ℕ, 0 < n →
        (1 : ℝ) ≤
          ‖ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) -
            nnInterpCLM m σ hσ_cont (0 : ℝ) 1 n‖) ∧
      ¬ Tendsto
        (fun n : ℕ ↦
          ‖ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) -
            nnInterpCLM m σ hσ_cont (0 : ℝ) 1 (n + 1)‖)
        atTop (𝓝 0) := by
  refine ⟨rampSigmoidal m, continuous_rampSigmoidal m, inSigmoidalClass_rampSigmoidal hm,
    fun _ hn ↦ norm_id_sub_nnInterpCLM_ge_one (continuous_rampSigmoidal m) hn, fun htend ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_lt] at hlt
  have hge := norm_id_sub_nnInterpCLM_ge_one (m := m) (continuous_rampSigmoidal m)
    (by omega : 0 < N + 1)
  linarith [hlt.2, hge]

/-! ### 2. Box-dimension formula failure in Proposition 4.1 -/

private def boxCeTarget (x : ℝ) : ℝ := max 0 (3 * x - 2)

private lemma lipschitzWith_boxCeTarget : LipschitzWith 3 boxCeTarget := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]
  dsimp [boxCeTarget]
  rcases le_total 0 (3 * x - 2) with hx | hx <;> rcases le_total 0 (3 * y - 2) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy,
      show 3 * x - 2 - (3 * y - 2) = 3 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
    have : 3 * x - 2 ≤ 3 * |x - y| := by
      have : x - y ≤ |x - y| := le_abs_self _
      linarith
    exact this
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
    have : 3 * y - 2 ≤ 3 * |x - y| := by
      have : y - x ≤ |x - y| := abs_sub_comm x y ▸ le_abs_self _
      linarith
    exact this
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
    positivity

private noncomputable def boxCeBase (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then -(3 / 4) * (boxCeTarget (3 * x) - 3 * x)
  else if x ≤ 2 / 3 then -(3 / 4) * (boxCeTarget (3 * x - 1) - (3 * x - 1))
  else boxCeTarget x

private lemma boxCeBase_eq_first {x : ℝ} (hx : x ≤ 1 / 3) :
    boxCeBase x = -(3 / 4) * (boxCeTarget (3 * x) - 3 * x) := by
  rw [boxCeBase, ite_eq_left hx]

private lemma boxCeBase_eq_second {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    boxCeBase x = -(3 / 4) * (boxCeTarget (3 * x - 1) - (3 * x - 1)) := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · dsimp only [boxCeBase, boxCeTarget]; norm_num
  · rw [boxCeBase, ite_eq_right (not_le.mpr hlt), ite_eq_left hx2]

private lemma boxCeBase_eq_third {x : ℝ} (hx : 2 / 3 ≤ x) :
    boxCeBase x = boxCeTarget x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · dsimp only [boxCeBase, boxCeTarget]; norm_num
  · have hlt1 : ¬ x ≤ 1 / 3 := by linarith
    rw [boxCeBase, ite_eq_right hlt1, ite_eq_right (not_le.mpr hlt)]

private lemma lipschitzWith_boxCeBase : LipschitzWith 9 boxCeBase := by
  have h1 : LipschitzWith 9 (fun x : ℝ ↦ -(3 / 4) * (boxCeTarget (3 * x) - 3 * x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]
    have ht := lipschitzWith_boxCeTarget.dist_le_mul (3 * x) (3 * y)
    rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq,
      show 3 * x - 3 * y = 3 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ht
    have heq : -(3 / 4) * (boxCeTarget (3 * x) - 3 * x) -
        -(3 / 4) * (boxCeTarget (3 * y) - 3 * y) =
        -(3 / 4) * ((boxCeTarget (3 * x) - boxCeTarget (3 * y)) - 3 * (x - y)) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have htri : |(boxCeTarget (3 * x) - boxCeTarget (3 * y)) - 3 * (x - y)| ≤
        |boxCeTarget (3 * x) - boxCeTarget (3 * y)| + 3 * |x - y| := by
      have := abs_sub (boxCeTarget (3 * x) - boxCeTarget (3 * y)) (3 * (x - y))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
      exact this
    linarith
  have h2 : LipschitzWith 9
      (fun x : ℝ ↦ -(3 / 4) * (boxCeTarget (3 * x - 1) - (3 * x - 1))) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]
    have ht := lipschitzWith_boxCeTarget.dist_le_mul (3 * x - 1) (3 * y - 1)
    rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq,
      show 3 * x - 1 - (3 * y - 1) = 3 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ht
    have heq : -(3 / 4) * (boxCeTarget (3 * x - 1) - (3 * x - 1)) -
        -(3 / 4) * (boxCeTarget (3 * y - 1) - (3 * y - 1)) =
        -(3 / 4) * ((boxCeTarget (3 * x - 1) - boxCeTarget (3 * y - 1)) - 3 * (x - y)) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have htri : |(boxCeTarget (3 * x - 1) - boxCeTarget (3 * y - 1)) - 3 * (x - y)| ≤
        |boxCeTarget (3 * x - 1) - boxCeTarget (3 * y - 1)| + 3 * |x - y| := by
      have := abs_sub (boxCeTarget (3 * x - 1) - boxCeTarget (3 * y - 1)) (3 * (x - y))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
      exact this
    linarith
  have h3 : LipschitzWith 9 boxCeTarget :=
    lipschitzWith_boxCeTarget.weaken (by norm_num)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hmono : ∀ {u v : ℝ}, u ≤ v → dist (boxCeBase u) (boxCeBase v) ≤ (9 : ℝ≥0) * dist u v := by
    intro u v huv
    by_cases hv1 : v ≤ 1 / 3
    · rw [boxCeBase_eq_first (huv.trans hv1), boxCeBase_eq_first hv1]
      exact h1.dist_le_mul u v
    · push Not at hv1
      by_cases hu1 : u ≤ 1 / 3
      · by_cases hv2 : v ≤ 2 / 3
        · have hd1 := h1.dist_le_mul u (1 / 3)
          have hd2 := h2.dist_le_mul (1 / 3) v
          rw [← boxCeBase_eq_first hu1, ← boxCeBase_eq_first le_rfl] at hd1
          rw [← boxCeBase_eq_second le_rfl (by norm_num), ← boxCeBase_eq_second hv1.le hv2] at hd2
          have htri := dist_triangle (boxCeBase u) (boxCeBase (1 / 3)) (boxCeBase v)
          have hadd : dist u (1 / 3) + dist (1 / 3) v = dist u v := by
            simp only [Real.dist_eq]
            rw [abs_of_nonpos (sub_nonpos.mpr hu1),
              abs_of_nonpos (sub_nonpos.mpr hv1.le), abs_of_nonpos (sub_nonpos.mpr huv)]; ring
          rw [NNReal.coe_ofNat] at hd1 hd2 ⊢
          linarith
        · push Not at hv2
          have hd1 := h1.dist_le_mul u (1 / 3)
          have hd2 := h2.dist_le_mul (1 / 3) (2 / 3)
          have hd3 := h3.dist_le_mul (2 / 3) v
          rw [← boxCeBase_eq_first hu1, ← boxCeBase_eq_first le_rfl] at hd1
          rw [← boxCeBase_eq_second le_rfl (by norm_num),
            ← boxCeBase_eq_second (by norm_num) le_rfl] at hd2
          rw [← boxCeBase_eq_third le_rfl, ← boxCeBase_eq_third hv2.le] at hd3
          have htri1 := dist_triangle (boxCeBase u) (boxCeBase (1 / 3)) (boxCeBase (2 / 3))
          have htri2 := dist_triangle (boxCeBase u) (boxCeBase (2 / 3)) (boxCeBase v)
          have hadd :
              dist u (1 / 3) + dist (1 / 3 : ℝ) (2 / 3 : ℝ) + dist (2 / 3) v = dist u v := by
            rw [Real.dist_eq u (1 / 3), Real.dist_eq (1 / 3 : ℝ) (2 / 3 : ℝ),
              Real.dist_eq (2 / 3) v, Real.dist_eq u v]
            have h12 : |(1 / 3 : ℝ) - 2 / 3| = 1 / 3 := by norm_num
            rw [h12, abs_of_nonpos (sub_nonpos.mpr hu1),
              abs_of_nonpos (sub_nonpos.mpr hv2.le), abs_of_nonpos (sub_nonpos.mpr huv)]; ring
          rw [NNReal.coe_ofNat] at hd1 hd2 hd3 ⊢
          linarith
      · push Not at hu1
        by_cases hv2 : v ≤ 2 / 3
        · rw [boxCeBase_eq_second hu1.le (huv.trans hv2), boxCeBase_eq_second hv1.le hv2]
          exact h2.dist_le_mul u v
        · push Not at hv2
          by_cases hu2 : u ≤ 2 / 3
          · have hd2 := h2.dist_le_mul u (2 / 3)
            have hd3 := h3.dist_le_mul (2 / 3) v
            rw [← boxCeBase_eq_second hu1.le hu2,
              ← boxCeBase_eq_second (by norm_num) le_rfl] at hd2
            rw [← boxCeBase_eq_third le_rfl, ← boxCeBase_eq_third hv2.le] at hd3
            have htri := dist_triangle (boxCeBase u) (boxCeBase (2 / 3)) (boxCeBase v)
            have hadd : dist u (2 / 3) + dist (2 / 3) v = dist u v := by
              simp only [Real.dist_eq]
              rw [abs_of_nonpos (sub_nonpos.mpr hu2),
                abs_of_nonpos (sub_nonpos.mpr hv2.le), abs_of_nonpos (sub_nonpos.mpr huv)]; ring
            rw [NNReal.coe_ofNat] at hd2 hd3 ⊢
            linarith
          · push Not at hu2
            rw [boxCeBase_eq_third hu2.le, boxCeBase_eq_third hv2.le]
            exact h3.dist_le_mul u v
  rcases le_total x y with hxy | hyx
  · exact hmono hxy
  · rw [dist_comm (boxCeBase x), dist_comm x]; exact hmono hyx

/-- Counterexample to Proposition 4.1 (lines 503–512 of
`AA_AK_MI_Fractal_2026.tex` in `arXiv:2505.06229v2`): on $[0, 1]$ with the uniform $3$-subinterval
partition $\Delta = \{0, 1/3, 2/3, 1\}$, Lipschitz data $f, \ss$ satisfying $\ss(0) = f(0)$,
$\ss(1) = f(1)$, $\ss \ne f$, noncollinear nodes $\{(x_i, f(x_i))\}_{i=0}^3$, and scaling vector
$\alpha = (3/4, 3/4, 0)$ with $\kappa = \sum_{i=1}^3 |\alpha_i| = 3/2 > 1$, the graph of $f^\alpha$
has box dimension $1 \ne 1 + \log_3 \kappa$. -/
theorem counterexample_proposition4_1_boxDim_formula :
    ∃ (p : Fin 4 → ℝ) (α : Fin 3 → ℝ) (s f : ℝ → ℝ)
      (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
      (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last 3))))
      (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last 3))))
      (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last 3)) = f (p (Fin.last 3))),
      (∃ Lf Ls : ℝ≥0, LipschitzOnWith Lf f (Set.Icc (p 0) (p (Fin.last 3))) ∧
        LipschitzOnWith Ls s (Set.Icc (p 0) (p (Fin.last 3)))) ∧
      p 0 = 0 ∧ p 1 = 1 / 3 ∧ p 2 = 2 / 3 ∧ p (Fin.last 3) = 1 ∧
      s (p 1) ≠ f (p 1) ∧
      (f (p 1) - f (p 0)) / (p 1 - p 0) ≠ (f (p 3) - f (p 1)) / (p 3 - p 1) ∧
      1 < (∑ i : Fin 3, |α i|) ∧
      Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) = 1 ∧
      Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) = 1 ∧
      Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) ≠
        ENNReal.ofReal (1 + Real.log (∑ i : Fin 3, |α i|) / Real.log 3) := by
  let p : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  let α : Fin 3 → ℝ := ![3 / 4, 3 / 4, 0]
  let s : ℝ → ℝ := id
  let f : ℝ → ℝ := boxCeBase
  have hp : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [p]
  have hα : IsRBVerticallyContractive α := fun i ↦ by
    fin_cases i <;> norm_num [α]
  have hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last 3))) := continuousOn_id
  have hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last 3))) :=
    lipschitzWith_boxCeBase.continuous.continuousOn
  have hs0 : s (p 0) = 0 := rfl
  have hs1 : s (p 1) = 1 / 3 := rfl
  have hs3 : s (p (Fin.last 3)) = 1 := rfl
  have hf0 : f (p 0) = 0 := by
    change boxCeBase 0 = 0
    rw [boxCeBase_eq_first (by norm_num)]
    dsimp only [boxCeTarget]; norm_num
  have hf1 : f (p 1) = 0 := by
    have hp1 : p 1 = 1 / 3 := rfl
    dsimp only [f]
    rw [hp1, boxCeBase_eq_first le_rfl]
    dsimp only [boxCeTarget]; norm_num
  have hf3 : f (p (Fin.last 3)) = 1 := by
    change boxCeBase 1 = 1
    rw [boxCeBase_eq_third (by norm_num)]
    dsimp only [boxCeTarget]; norm_num
  have h0 : s (p 0) = f (p 0) := hs0.trans hf0.symm
  have hN : s (p (Fin.last 3)) = f (p (Fin.last 3)) := hs3.trans hf3.symm
  have hκ : (∑ i : Fin 3, |α i|) = 3 / 2 := by
    norm_num [Fin.sum_univ_three, α]
  have hfix : EqOn boxCeTarget (alphaFractalFun hp hα hs hf h0 hN)
      (Set.Icc (p 0) (p (Fin.last 3))) := by
    rw [eqOn_alphaFractalFun_iff hp hα hs hf h0 hN
      lipschitzWith_boxCeTarget.continuous.continuousOn]
    intro i x hx
    have hx0 : 0 ≤ x := by
      have hp0 : p 0 = 0 := rfl
      exact hp0 ▸ hx.1
    have hx1 : x ≤ 1 := by
      have hp3 : p (Fin.last 3) = 1 := rfl
      exact hp3 ▸ hx.2
    fin_cases i
    · dsimp only
      change boxCeTarget (fifSubMap p 0 x) =
        α 0 * boxCeTarget x + f (fifSubMap p 0 x) - α 0 * s x
      have hsub : fifSubMap p 0 x = x / 3 := by
        simp [fifSubMap_apply, fifScaleCoeff_apply, fifShiftCoeff_apply, p]; ring
      have hle : x / 3 ≤ 1 / 3 := by linarith
      have hα0 : α 0 = 3 / 4 := rfl
      rw [hsub, hα0]
      dsimp only [f, s, id]
      have ht0 : boxCeTarget (x / 3) = 0 := by
        rw [boxCeTarget, max_eq_left (by linarith)]
      rw [ht0, boxCeBase_eq_first hle, show 3 * (x / 3) = x by ring]
      ring
    · dsimp only
      change boxCeTarget (fifSubMap p 1 x) =
        α 1 * boxCeTarget x + f (fifSubMap p 1 x) - α 1 * s x
      have hsub : fifSubMap p 1 x = (x + 1) / 3 := by
        simp [fifSubMap_apply, fifScaleCoeff_apply, fifShiftCoeff_apply, p]; ring
      have hle1 : 1 / 3 ≤ (x + 1) / 3 := by linarith
      have hle2 : (x + 1) / 3 ≤ 2 / 3 := by linarith
      have hα1 : α 1 = 3 / 4 := rfl
      rw [hsub, hα1]
      dsimp only [f, s, id]
      have ht1 : boxCeTarget ((x + 1) / 3) = 0 := by
        rw [boxCeTarget, max_eq_left (by linarith)]
      rw [ht1, boxCeBase_eq_second hle1 hle2,
        show 3 * ((x + 1) / 3) - 1 = x by ring]
      ring
    · dsimp only
      change boxCeTarget (fifSubMap p 2 x) =
        α 2 * boxCeTarget x + f (fifSubMap p 2 x) - α 2 * s x
      have hsub : fifSubMap p 2 x = (x + 2) / 3 := by
        simp [fifSubMap_apply, fifScaleCoeff_apply, fifShiftCoeff_apply, p]; ring
      have hge : 2 / 3 ≤ (x + 2) / 3 := by linarith
      have hα2 : α 2 = 0 := rfl
      rw [hsub, hα2]
      dsimp only [f, s, id]
      rw [boxCeBase_eq_third hge]
      ring
  have hgraph : alphaFractalGraph hp hα hs hf h0 hN =
      (fun x : ℝ ↦ (x, boxCeTarget x)) '' Set.Icc (p 0) (p (Fin.last 3)) := by
    ext ⟨x, y⟩
    simp only [mem_alphaFractalGraph_iff, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨t, ht, rfl, rfl⟩
      exact ⟨t, ht, rfl, hfix ht⟩
    · rintro ⟨t, ht, rfl, rfl⟩
      exact ⟨t, ht, rfl, (hfix ht).symm⟩
  have hlt03 : p 0 < p (Fin.last 3) := hp (Fin.lt_def.mpr (by norm_num))
  have hlo : Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) = 1 := by
    rw [hgraph]
    exact lowerBoxDim_graph_of_lipschitzOnWith hlt03
      lipschitzWith_boxCeTarget.lipschitzOnWith
  have hhi : Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) = 1 := by
    rw [hgraph]
    exact upperBoxDim_graph_of_lipschitzOnWith hlt03
      lipschitzWith_boxCeTarget.lipschitzOnWith
  have hlog_pos : 0 < Real.log (3 / 2) / Real.log 3 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  refine ⟨p, α, s, f, hp, hα, hs, hf, h0, hN,
    ⟨9, 1, lipschitzWith_boxCeBase.lipschitzOnWith,
      (LipschitzWith.id (α := ℝ)).lipschitzOnWith⟩,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, hlo, hhi, ?_⟩
  · rw [hs1, hf1]; norm_num
  · have hf3' : f (p 3) = 1 := hf3
    rw [hf0, hf1, hf3', show p 0 = 0 from rfl, show p 1 = 1 / 3 from rfl,
      show p 3 = 1 from rfl]
    norm_num
  · rw [hκ]; norm_num
  · rw [hhi, hκ, ← ENNReal.ofReal_one]
    intro heq
    have h1 := (ENNReal.ofReal_eq_ofReal_iff zero_le_one (by positivity)).mp heq
    linarith

/-! ### 3. Seminorm contraction failure in Theorem 4.1 (Eq. (28)) -/

private noncomputable def varScaleSpike3 (t : ℝ) : ℝ :=
  max 0 (min (1 / 6) (16 * (t - 1 / 32)))

private lemma lipschitzWith_varScaleSpike3 : LipschitzWith 16 varScaleSpike3 := by
  have hlin : LipschitzWith 16 (fun t : ℝ ↦ 16 * (t - 1 / 32)) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq,
      show 16 * (u - 1 / 32) - 16 * (v - 1 / 32) = 16 * (u - v) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have hmin : LipschitzWith (1 * 16) (fun t : ℝ ↦ min (1 / 6) (16 * (t - 1 / 32))) :=
    (LipschitzWith.id.const_min (1 / 6)).comp hlin
  have hmax : LipschitzWith (1 * (1 * 16)) varScaleSpike3 :=
    (LipschitzWith.id.const_max 0).comp hmin
  simpa using hmax

private noncomputable def flatTopTent (t : ℝ) : ℝ :=
  min (1 / 4) (min (8 * t) (8 * (1 - t)))

private lemma lipschitzWith_flatTopTent : LipschitzWith 8 flatTopTent := by
  have h1 : LipschitzWith 8 (fun t : ℝ ↦ 8 * t) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h2 : LipschitzWith 8 (fun t : ℝ ↦ 8 * (1 - t)) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq,
      show 8 * (1 - u) - 8 * (1 - v) = -8 * (u - v) by ring, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hmin1 : LipschitzWith (max 8 8) (fun t : ℝ ↦ min (8 * t) (8 * (1 - t))) :=
    h1.min h2
  have hmin2 : LipschitzWith (1 * max 8 8) flatTopTent :=
    (LipschitzWith.id.const_min (1 / 4)).comp hmin1
  simpa using hmin2

private lemma holderWith_rampSigmoidal_one : HolderWith 2 1 (rampSigmoidal 1) := by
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
  exact (hmax.weaken (by
    rw [← NNReal.coe_le_coe]
    change (1 : ℝ) * (1 * (1 / 2)) ≤ 2
    norm_num)).holderWith

/-- Counterexample to Theorem 4.1 (lines 533–581; Eq. (28), line 569 of
`AA_AK_MI_Fractal_2026.tex` in `arXiv:2505.06229v2`): for $\mu = 1$ on $[0, 1]$ with $N = 3$
($p = (0, 1/3, 2/3, 1)$) and variable scaling
$\alpha_0(t) = \max(0, \min(1/6, 16(t - 1/32)))$, $\alpha_1 = \alpha_2 = 0$ satisfying
$M = \max_i (\|\alpha_i\|_\infty / a_i) = 1/2 < 1$, there exist
$\phi, \psi \in \mathcal{H}^{0,1}_{0,0}([0, 1])$ such that
$|T\phi - T\psi|_1 \ge 8 > 4 \ge M |\phi - \psi|_1$. -/
theorem counterexample_theorem4_1_seminorm_contraction :
    ∃ (p : Fin 4 → ℝ)
      (α : Fin 3 → TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ)
      (f φ ψ : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ)
      (hp : StrictMono p) (hσ_holder : HolderWith 2 1 (rampSigmoidal 1))
      (hφ : φ ∈ holderEndpointInterpSpace 1 (p 0) (p (Fin.last 3))
        (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
        (f ⟨p (Fin.last 3), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
      (hψ : ψ ∈ holderEndpointInterpSpace 1 (p 0) (p (Fin.last 3))
        (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
        (f ⟨p (Fin.last 3), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)),
      p 0 = 0 ∧ p 1 = 1 / 3 ∧ p 2 = 2 / 3 ∧ p (Fin.last 3) = 1 ∧
      holderVarScaleSupBound 1 p α = 1 / 2 ∧
      holderVarScaleSupBound 1 p α * holderPaperSeminorm 1 (φ - ψ) ≤ 4 ∧
      (8 : ℝ) ≤ holderPaperSeminorm 1
        (holderVarRBOp (inSigmoidalClass_rampSigmoidal zero_lt_one) hσ_holder zero_lt_one
            hp α zero_lt_one f φ hφ -
          holderVarRBOp (inSigmoidalClass_rampSigmoidal zero_lt_one) hσ_holder zero_lt_one
            hp α zero_lt_one f ψ hψ) := by
  let p : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  have hp : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [p]
  have hσ : InSigmoidalClass 1 (rampSigmoidal 1) := inSigmoidalClass_rampSigmoidal zero_lt_one
  have hσ_holder : HolderWith 2 1 (rampSigmoidal 1) := holderWith_rampSigmoidal_one
  let α : Fin 3 → TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ :=
    ![holderSpaceOfHolderOnWith zero_lt_one
      lipschitzWith_varScaleSpike3.lipschitzOnWith.holderOnWith, 0, 0]
  let f : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ := 0
  let φ : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ :=
    holderSpaceOfHolderOnWith zero_lt_one lipschitzWith_flatTopTent.lipschitzOnWith.holderOnWith
  let ψ : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ := 0
  have hφ : φ ∈ holderEndpointInterpSpace 1 (p 0) (p (Fin.last 3))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last 3), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) := by
    refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
    · dsimp only [φ, f]; rw [holderSpaceOfHolderOnWith_apply]; norm_num [p, flatTopTent]
    · dsimp only [φ, f]; rw [holderSpaceOfHolderOnWith_apply]
      change flatTopTent (p 3) = 0; norm_num [p, flatTopTent]
  have hψ : ψ ∈ holderEndpointInterpSpace 1 (p 0) (p (Fin.last 3))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last 3), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have ha_eq : ∀ i : Fin 3, fifScaleCoeff p i = 1 / 3 := fun i ↦ by
    fin_cases i <;> norm_num [fifScaleCoeff_apply, p]
  have hα0_norm : ‖(α 0).toBoundedContinuousFunction‖ = 1 / 6 := by
    refine le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.norm_le (by norm_num)]
      intro x
      rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs]
      dsimp only [α]
      rw [Matrix.cons_val_zero, holderSpaceOfHolderOnWith_apply, varScaleSpike3,
        abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (min_le_left _ _)
    · have hx : (1 / 2 : ℝ) ∈ Set.Icc (p 0) (p (Fin.last 3)) :=
        ⟨by norm_num [p], by norm_num [p]⟩
      have hval : (α 0) ⟨1 / 2, hx⟩ = 1 / 6 := by
        dsimp only [α]
        rw [Matrix.cons_val_zero, holderSpaceOfHolderOnWith_apply, varScaleSpike3]
        norm_num
      calc
        (1 / 6 : ℝ) = |(α 0) ⟨1 / 2, hx⟩| := by rw [hval]; norm_num
        _ ≤ ‖(α 0).toBoundedContinuousFunction‖ := by
          rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
          exact (α 0).toBoundedContinuousFunction.norm_coe_le_norm _
  have hα1_norm : ‖(α 1).toBoundedContinuousFunction‖ = 0 := by
    dsimp only [α]; simp
  have hα2_norm : ‖(α 2).toBoundedContinuousFunction‖ = 0 := by
    dsimp only [α]; simp
  have hM : holderVarScaleSupBound 1 p α = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [holderVarScaleSupBound_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [ha_eq i, NNReal.coe_one, Real.rpow_one]
      fin_cases i
      · change ‖(α 0).toBoundedContinuousFunction‖ / (1 / 3) ≤ 1 / 2
        rw [hα0_norm]; norm_num
      · change ‖(α 1).toBoundedContinuousFunction‖ / (1 / 3) ≤ 1 / 2
        rw [hα1_norm]; norm_num
      · change ‖(α 2).toBoundedContinuousFunction‖ / (1 / 3) ≤ 1 / 2
        rw [hα2_norm]; norm_num
    · calc
        (1 / 2 : ℝ) =
            ‖(α 0).toBoundedContinuousFunction‖ /
              (fifScaleCoeff p 0) ^ ((1 : ℝ≥0) : ℝ) := by
          rw [ha_eq 0, hα0_norm, NNReal.coe_one, Real.rpow_one]; norm_num
        _ ≤ holderVarScaleSupBound 1 p α := by
          rw [holderVarScaleSupBound_def]
          exact Finset.le_sup' (fun i : Fin 3 ↦
            ‖(α i).toBoundedContinuousFunction‖ / (fifScaleCoeff p i) ^ ((1 : ℝ≥0) : ℝ))
            (Finset.mem_univ 0)
  have hφ_sem : holderPaperSeminorm 1 (φ - ψ) ≤ 8 := by
    have hsub : φ - ψ = φ := sub_zero φ
    rw [hsub]
    dsimp only [φ]
    exact holderPaperSeminorm_holderSpaceOfHolderOnWith_le zero_lt_one
      lipschitzWith_flatTopTent.lipschitzOnWith.holderOnWith
  let Tφ := holderVarRBOp hσ hσ_holder zero_lt_one hp α zero_lt_one f φ hφ
  let Tψ := holderVarRBOp hσ hσ_holder zero_lt_one hp α zero_lt_one f ψ hψ
  have hx1_mem : (1 / 96 : ℝ) ∈ Set.Icc (p 0) (p (Fin.last 3)) :=
    ⟨by norm_num [p], by norm_num [p]⟩
  have hx2_mem : (1 / 64 : ℝ) ∈ Set.Icc (p 0) (p (Fin.last 3)) :=
    ⟨by norm_num [p], by norm_num [p]⟩
  have hx1_sub : (1 / 96 : ℝ) ∈ Set.Icc (p (0 : Fin 3).castSucc) (p (0 : Fin 3).succ) :=
    ⟨by norm_num [p], by norm_num [p]⟩
  have hx2_sub : (1 / 64 : ℝ) ∈ Set.Icc (p (0 : Fin 3).castSucc) (p (0 : Fin 3).succ) :=
    ⟨by norm_num [p], by norm_num [p]⟩
  have hTψ_zero : Tψ = 0 := by
    refine TauCeti.HolderSpace.ext fun x ↦ ?_
    have hxU : x.1 ∈ ⋃ i : Fin 3, Set.Icc (p i.castSucc) (p i.succ) :=
      (iUnion_Icc_eq_Icc hp.monotone).symm ▸ x.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    dsimp [Tψ]
    rw [holderVarRBOp_apply_of_mem hσ hσ_holder zero_lt_one hp α zero_lt_one f ψ hψ hi]
    have hsn0 : nnInterpHolder (m := 1) hσ_holder zero_lt_one
        (hp (Fin.lt_def.mpr (by norm_num))) 1 f
        ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hi⟩ = 0 := by
      rw [nnInterpHolder_apply, nnInterpMap_apply, nnInterpEval_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp [f]; simp
    rw [hsn0]
    dsimp [f, ψ]; simp
  have hTφ_1 : Tφ ⟨1 / 96, hx1_mem⟩ = 0 := by
    dsimp [Tφ]
    rw [holderVarRBOp_apply_of_mem hσ hσ_holder zero_lt_one hp α zero_lt_one f φ hφ hx1_sub]
    have hinv : fifSubInvMap p 0 (1 / 96) = 1 / 32 := by
      simp [fifSubInvMap_apply, fifScaleCoeff_apply, p]; norm_num
    have hsub1 : (⟨fifSubInvMap p 0 (1 / 96), fifSubInvMap_mem_Icc hp 0 hx1_sub⟩ :
        Set.Icc (p 0) (p (Fin.last 3))) = ⟨1 / 32, ⟨by norm_num [p], by norm_num [p]⟩⟩ :=
      Subtype.ext hinv
    rw [hsub1]
    have hαval : (α 0) ⟨1 / 32, ⟨by norm_num [p], by norm_num [p]⟩⟩ = 0 := by
      dsimp only [α]
      rw [Matrix.cons_val_zero, holderSpaceOfHolderOnWith_apply, varScaleSpike3]
      norm_num
    rw [hαval]
    dsimp [f]; simp
  have hTφ_2 : Tφ ⟨1 / 64, hx2_mem⟩ = 1 / 24 := by
    dsimp [Tφ]
    rw [holderVarRBOp_apply_of_mem hσ hσ_holder zero_lt_one hp α zero_lt_one f φ hφ hx2_sub]
    have hinv : fifSubInvMap p 0 (1 / 64) = 3 / 64 := by
      simp [fifSubInvMap_apply, fifScaleCoeff_apply, p]; norm_num
    have hsub2 : (⟨fifSubInvMap p 0 (1 / 64), fifSubInvMap_mem_Icc hp 0 hx2_sub⟩ :
        Set.Icc (p 0) (p (Fin.last 3))) = ⟨3 / 64, ⟨by norm_num [p], by norm_num [p]⟩⟩ :=
      Subtype.ext hinv
    rw [hsub2]
    have hsn0 : nnInterpHolder (m := 1) hσ_holder zero_lt_one
        (hp (Fin.lt_def.mpr (by norm_num))) 1 f
        ⟨3 / 64, ⟨by norm_num [p], by norm_num [p]⟩⟩ = 0 := by
      rw [nnInterpHolder_apply, nnInterpMap_apply, nnInterpEval_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp [f]; simp
    have hαval : (α 0) ⟨3 / 64, ⟨by norm_num [p], by norm_num [p]⟩⟩ = 1 / 6 := by
      dsimp only [α]
      rw [Matrix.cons_val_zero, holderSpaceOfHolderOnWith_apply, varScaleSpike3]
      norm_num
    have hφval : φ ⟨3 / 64, ⟨by norm_num [p], by norm_num [p]⟩⟩ = 1 / 4 := by
      dsimp only [φ]
      rw [holderSpaceOfHolderOnWith_apply, flatTopTent]
      norm_num
    rw [hsn0, hαval, hφval]
    dsimp only [f]; norm_num
  have hsem_ge : (8 : ℝ) ≤ holderPaperSeminorm 1 (Tφ - Tψ) := by
    have hinc := abs_sub_le_holderPaperSeminorm_mul 1 (Tφ - Tψ)
      ⟨1 / 64, hx2_mem⟩ ⟨1 / 96, hx1_mem⟩
    rw [TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.sub_apply, hTψ_zero,
      TauCeti.HolderSpace.zero_apply, TauCeti.HolderSpace.zero_apply, sub_zero, sub_zero,
      hTφ_2, hTφ_1] at hinc
    simp only [NNReal.coe_one, Real.rpow_one] at hinc
    rw [hTψ_zero, sub_zero]
    norm_num at hinc
    linarith
  refine ⟨p, α, f, φ, ψ, hp, hσ_holder, hφ, hψ, rfl, rfl, rfl, rfl, hM, ?_, hsem_ge⟩
  rw [hM]
  linarith [holderPaperSeminorm_nonneg 1 (φ - ψ)]

/-! ### 4. Non-convergence in $\|\cdot\|_{0,\mu}$ in Theorem 4.2 -/

private noncomputable def centerTent (x : ℝ) : ℝ := 1 / 2 - |x - 1 / 2|

private lemma lipschitzWith_centerTent : LipschitzWith 1 centerTent := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  dsimp [centerTent]
  rw [show (1 / 2 - |x - 1 / 2|) - (1 / 2 - |y - 1 / 2|) = |y - 1 / 2| - |x - 1 / 2| by ring,
    abs_sub_comm]
  simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - 1 / 2) (y - 1 / 2)

private lemma nnInterpEval_centerTent_mid (j : ℕ) :
    nnInterpEval 1 (rampSigmoidal 1) 0 1 (2 * j + 1) centerTent (1 / 2) =
      (j : ℝ) / (2 * j + 1) := by
  have hσ : InSigmoidalClass 1 (rampSigmoidal 1) := inSigmoidalClass_rampSigmoidal zero_lt_one
  have hker_one : sigmoidalKernel 1 (rampSigmoidal 1) 1 = 1 / 2 := by
    simp [sigmoidalKernel_apply, rampSigmoidal_apply]; norm_num
  have hker_neg_one : sigmoidalKernel 1 (rampSigmoidal 1) (-1) = 1 / 2 := by
    simp [sigmoidalKernel_apply, rampSigmoidal_apply]; norm_num
  have hker_odd_int : ∀ z : ℤ,
      sigmoidalKernel 1 (rampSigmoidal 1) (2 * (z : ℝ) + 1) =
        if z = 0 ∨ z = -1 then 1 / 2 else 0 := by
    intro z
    split_ifs with hz
    · rcases hz with rfl | rfl
      · simpa using hker_one
      · rw [show (2 : ℝ) * ((-1 : ℤ) : ℝ) + 1 = -1 by norm_num]
        exact hker_neg_one
    · refine sigmoidalKernel_eq_zero_of_abs_ge hσ ?_
      have hz_abs : (3 : ℝ) ≤ |2 * (z : ℝ) + 1| := by
        have h3 : (3 : ℤ) ≤ |2 * z + 1| := by
          rcases le_or_gt 0 z with hz0 | hz0
          · rw [abs_of_nonneg (by omega)]; omega
          · rw [abs_of_neg (by omega)]; omega
        exact_mod_cast h3
      linarith
  let n : ℕ := 2 * j + 1
  rw [nnInterpEval_apply]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      centerTent (uniformNode 0 1 n k) *
        sigmoidalKernel 1 (rampSigmoidal 1)
          (2 * 1 / ((1 - 0) / ↑n) * (1 / 2 - uniformNode 0 1 n k)) =
      if k = j ∨ k = j + 1 then ((j : ℝ) / n) * (1 / 2) else 0 := by
    intro k _
    have hker_arg : 2 * 1 / ((1 - 0) / ↑n) * (1 / 2 - uniformNode 0 1 n k) =
        2 * ((j - k : ℤ) : ℝ) + 1 := by
      simp only [uniformNode_def, n]
      push_cast
      field_simp
      ring
    have hcond : ((j - k : ℤ) = 0 ∨ (j - k : ℤ) = -1) ↔ (k = j ∨ k = j + 1) := by omega
    rw [hker_arg, hker_odd_int (j - k : ℤ)]
    simp only [hcond]
    split_ifs with h1
    · have hfk : centerTent (uniformNode 0 1 n k) = (j : ℝ) / n := by
        dsimp only [centerTent]
        simp only [uniformNode_def, n, zero_add, sub_zero, mul_one_div]
        rcases h1 with hkj | hkj
        · rw [hkj]
          push_cast
          have hle : (j : ℝ) / (2 * (j : ℝ) + 1) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          field_simp; ring
        · rw [hkj]
          push_cast
          have hge : 1 / 2 ≤ ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) := by
            rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          field_simp; ring
      rw [hfk]
    · ring
  rw [Finset.sum_congr rfl hterm]
  have hne : j ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_self j)
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      (if k = j ∨ k = j + 1 then ((j : ℝ) / n) * (1 / 2) else 0) =
      (((j : ℝ) / n) * (1 / 2)) + (((j : ℝ) / n) * (1 / 2)) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (fun k ↦ k = j ∨ k = j + 1) = {j, j + 1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl)
        · exact ⟨by dsimp only [n]; omega, Or.inl rfl⟩
        · exact ⟨by dsimp only [n]; omega, Or.inr rfl⟩
    rw [hfilt, Finset.sum_pair hne]
  rw [hsplit]; dsimp only [n]; push_cast; ring

/-- Counterexample to Theorem 4.2 (lines 583–601, Eq. (31), line 597 of
`AA_AK_MI_Fractal_2026.tex` in `arXiv:2505.06229v2`): for $\mu = 1$ on $[0, 1]$, ramp sigmoidal
$\sigma \in \mathcal{A}(1)$, $f(x) = 1/2 - |x - 1/2| \in \mathcal{H}^{0,1}([0, 1])$, $N = 3$
($p = (0, 1/3, 2/3, 1)$), and $\alpha = (1/12, 0, 0)$ (so $M = 1/4 < 1$), for every
$j \in \mathbb{N}$ ($n = 2j + 1$), $\|f - S_{n,\rho} f\|_{0,1} \ge 1$ and
$\|f_n^\alpha - f\|_{0,1} \ge 1/5$, so $\|f_n^\alpha - f\|_{0,1} \not\to 0$ as $n \to \infty$. -/
theorem counterexample_theorem4_2_holder_convergence :
    ∃ (p : Fin 4 → ℝ)
      (α : Fin 3 → TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ)
      (f : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ)
      (hp : StrictMono p) (hσ_holder : HolderWith 2 1 (rampSigmoidal 1))
      (hα : holderVarScaleSupBound 1 p α < 1),
      p 0 = 0 ∧ p 1 = 1 / 3 ∧ p 2 = 2 / 3 ∧ p (Fin.last 3) = 1 ∧
      (∀ j : ℕ,
        (1 : ℝ) ≤ holderPaperNorm 1
          (f - nnInterpHolder (m := 1) hσ_holder zero_lt_one
            (hp (Fin.lt_def.mpr (by norm_num))) (2 * j + 1) f) ∧
        (1 / 5 : ℝ) ≤ holderPaperNorm 1
          (holderNNAlphaFractal (inSigmoidalClass_rampSigmoidal zero_lt_one)
            hσ_holder zero_lt_one le_rfl hp α hα (Nat.succ_pos (2 * j)) f - f)) ∧
      ¬ Tendsto (fun n ↦ holderPaperNorm 1
        (holderNNAlphaFractal (inSigmoidalClass_rampSigmoidal zero_lt_one)
          hσ_holder zero_lt_one le_rfl hp α hα (Nat.succ_pos n) f - f)) atTop (𝓝 0) := by
  let hσ : InSigmoidalClass 1 (rampSigmoidal 1) := inSigmoidalClass_rampSigmoidal zero_lt_one
  let p : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  have hp : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [p]
  have hσ_holder : HolderWith 2 1 (rampSigmoidal 1) := holderWith_rampSigmoidal_one
  let α : Fin 3 → TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ :=
    ![TauCeti.HolderSpace.const (1 / 12), 0, 0]
  have hp0 : p 0 = 0 := rfl
  have hp3 : p (Fin.last 3) = 1 := rfl
  have hab : p 0 < p (Fin.last 3) := hp (Fin.lt_def.mpr (by norm_num))
  have hα : holderVarScaleSupBound 1 p α < 1 := by
    have ha_eq : ∀ i : Fin 3, fifScaleCoeff p i = 1 / 3 := fun i ↦ by
      fin_cases i <;> norm_num [fifScaleCoeff_apply, p]
    rw [holderVarScaleSupBound_def]
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
    rw [ha_eq i, NNReal.coe_one, Real.rpow_one]
    fin_cases i
    · have hnrm : ‖(α 0).toBoundedContinuousFunction‖ ≤ 1 / 12 := by
        rw [BoundedContinuousFunction.norm_le (by norm_num)]
        intro x
        rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs]
        dsimp only [α]
        rw [Matrix.cons_val_zero, TauCeti.HolderSpace.const_apply]
        norm_num
      change ‖(α 0).toBoundedContinuousFunction‖ / (1 / 3) < 1
      linarith
    · have hnrm : ‖(α 1).toBoundedContinuousFunction‖ = 0 := by
        dsimp only [α]; simp
      change ‖(α 1).toBoundedContinuousFunction‖ / (1 / 3) < 1
      rw [hnrm]; norm_num
    · have hnrm : ‖(α 2).toBoundedContinuousFunction‖ = 0 := by
        dsimp only [α]; simp
      change ‖(α 2).toBoundedContinuousFunction‖ / (1 / 3) < 1
      rw [hnrm]; norm_num
  let f : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ :=
    holderSpaceOfHolderOnWith zero_lt_one lipschitzWith_centerTent.lipschitzOnWith.holderOnWith
  let fn : ℕ → TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 3))) ℝ := fun n ↦
    holderNNAlphaFractal hσ hσ_holder zero_lt_one le_rfl hp α hα (Nat.succ_pos n) f
  have hodd_bound : ∀ j : ℕ,
      (1 : ℝ) ≤ holderPaperNorm 1
        (f - nnInterpHolder (m := 1) hσ_holder zero_lt_one hab (2 * j + 1) f) ∧
      (1 / 5 : ℝ) ≤ holderPaperNorm 1 (fn (2 * j) - f) := by
    intro j
    let n : ℕ := 2 * j + 1
    have hn : 0 < n := Nat.succ_pos _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmid_mem : (1 / 2 : ℝ) ∈ Set.Icc (p 0) (p (Fin.last 3)) :=
      ⟨by norm_num [p], by norm_num [p]⟩
    have hnode_mem : (j / (n : ℝ)) ∈ Set.Icc (p 0) (p (Fin.last 3)) := by
      refine ⟨by positivity, ?_⟩
      change (j : ℝ) / n ≤ 1
      rw [div_le_one hn_pos]
      have : (j : ℝ) ≤ n := by dsimp only [n]; push_cast; linarith
      exact this
    let sn := nnInterpHolder (m := 1) hσ_holder zero_lt_one hab n f
    have hsn_node : sn ⟨j / (n : ℝ), hnode_mem⟩ = f ⟨j / (n : ℝ), hnode_mem⟩ := by
      have hunif : uniformNode (p 0) (p (Fin.last 3)) n j = j / (n : ℝ) := by
        rw [uniformNode_def, hp0, hp3]
        ring
      change nnInterpHolder (m := 1) hσ_holder zero_lt_one hab n f ⟨j / (n : ℝ), hnode_mem⟩ =
        f ⟨j / (n : ℝ), hnode_mem⟩
      rw [nnInterpHolder_apply, nnInterpMap_apply]
      have harg : (⟨j / (n : ℝ), hnode_mem⟩ : Set.Icc (p 0) (p (Fin.last 3))) =
          ⟨uniformNode (p 0) (p (Fin.last 3)) n j, by rw [hunif]; exact hnode_mem⟩ :=
        Subtype.ext hunif.symm
      rw [harg]
      have hj_le : j ≤ n := by dsimp only [n]; omega
      have hnode := nnInterpEval_node hσ hab hn
        (fun u ↦ f.toBoundedContinuousFunction.toContinuousMap
          ⟨min (max u (p 0)) (p (Fin.last 3)),
            le_min (le_max_right _ _) (hab.le), min_le_right _ _⟩)
        hj_le
      rw [hnode, BoundedContinuousFunction.coe_toContinuousMap,
        TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
      congr 1
      ext
      dsimp only
      rw [max_eq_left (uniformNode_mem_Icc hab.le n hj_le).1,
        min_eq_left (uniformNode_mem_Icc hab.le n hj_le).2]
    have hsn_mid : sn ⟨1 / 2, hmid_mem⟩ = (j : ℝ) / n := by
      change nnInterpHolder (m := 1) hσ_holder zero_lt_one hab n f ⟨1 / 2, hmid_mem⟩ = (j : ℝ) / n
      rw [nnInterpHolder_apply, nnInterpMap_apply]
      have heq_eval :
          nnInterpEval 1 (rampSigmoidal 1) (p 0) (p (Fin.last 3)) n
            (fun u ↦ f.toBoundedContinuousFunction.toContinuousMap
              ⟨min (max u (p 0)) (p (Fin.last 3)),
                le_min (le_max_right _ _) hab.le, min_le_right _ _⟩) (1 / 2) =
          nnInterpEval 1 (rampSigmoidal 1) 0 1 n centerTent (1 / 2) := by
        rw [nnInterpEval_apply, nnInterpEval_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
        have hk_mem := uniformNode_mem_Icc hab.le n hk_le
        have hcl :
            (⟨min (max (uniformNode (p 0) (p (Fin.last 3)) n k) (p 0)) (p (Fin.last 3)),
              le_min (le_max_right _ _) hab.le, min_le_right _ _⟩ :
                Set.Icc (p 0) (p (Fin.last 3))) =
            ⟨uniformNode (p 0) (p (Fin.last 3)) n k, hk_mem⟩ := by
          ext; dsimp only; rw [max_eq_left hk_mem.1, min_eq_left hk_mem.2]
        have hnode_eq : uniformNode (p 0) (p (Fin.last 3)) n k = uniformNode 0 1 n k := by
          simp only [uniformNode_def, hp0, hp3]
        rw [BoundedContinuousFunction.coe_toContinuousMap,
          TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
        have hf_eq :
            f ⟨min (max (uniformNode (p 0) (p (Fin.last 3)) n k) (p 0)) (p (Fin.last 3)),
              le_min (le_max_right _ _) hab.le, min_le_right _ _⟩ =
            centerTent (uniformNode 0 1 n k) := by
          rw [hcl]
          dsimp only [f]
          rw [holderSpaceOfHolderOnWith_apply]
          dsimp only
          rw [hnode_eq]
        rw [hf_eq, hp0, hp3]
      rw [heq_eval]
      dsimp only [n]
      push_cast
      exact nnInterpEval_centerTent_mid j
    have hf_mid : f ⟨1 / 2, hmid_mem⟩ = 1 / 2 := by
      dsimp only [f]
      rw [holderSpaceOfHolderOnWith_apply]
      dsimp only [centerTent]
      norm_num
    have hsn_sem : (1 : ℝ) ≤ holderPaperSeminorm 1 (f - sn) := by
      have hinc := abs_sub_le_holderPaperSeminorm_mul 1 (f - sn)
        ⟨1 / 2, hmid_mem⟩ ⟨j / (n : ℝ), hnode_mem⟩
      rw [TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.sub_apply, hsn_node, sub_self,
        sub_zero, hf_mid, hsn_mid] at hinc
      simp only [NNReal.coe_one, Real.rpow_one] at hinc
      have hdiff1 : (1 / 2 : ℝ) - (j : ℝ) / n = 1 / (2 * (n : ℝ)) := by
        dsimp only [n]; push_cast; field_simp; ring
      have hdiff2 : |(1 / 2 : ℝ) - (j : ℝ) / n| = 1 / (2 * (n : ℝ)) := by
        rw [hdiff1, abs_of_pos (by positivity)]
      rw [hdiff2] at hinc
      have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
      exact (mul_le_mul_iff_of_pos_right hpos).mp (by linarith)
    have hsn_norm : (1 : ℝ) ≤ holderPaperNorm 1 (f - sn) :=
      hsn_sem.trans (holderPaperSeminorm_le_holderPaperNorm 1 _)
    let u₁ : Set.Icc (p 0) (p (Fin.last 3)) :=
      ⟨1 / 6, ⟨by norm_num [p], by norm_num [p]⟩⟩
    let u₂ : Set.Icc (p 0) (p (Fin.last 3)) :=
      ⟨(j : ℝ) / (3 * (n : ℝ)), by
        refine ⟨by positivity, ?_⟩
        change (j : ℝ) / (3 * (n : ℝ)) ≤ 1
        rw [div_le_one (by positivity)]
        have : (j : ℝ) ≤ n := by dsimp only [n]; push_cast; linarith
        linarith⟩
    have hu1_sub : u₁.1 ∈ Set.Icc (p (0 : Fin 3).castSucc) (p (0 : Fin 3).succ) :=
      ⟨by norm_num [u₁, p], by norm_num [u₁, p]⟩
    have hu2_sub : u₂.1 ∈ Set.Icc (p (0 : Fin 3).castSucc) (p (0 : Fin 3).succ) := by
      refine ⟨by dsimp only [u₂]; positivity, ?_⟩
      change (j : ℝ) / (3 * (n : ℝ)) ≤ 1 / 3
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (j : ℝ) ≤ n := by dsimp only [n]; push_cast; linarith
      linarith
    have hinv1 : ⟨fifSubInvMap p 0 u₁.1, fifSubInvMap_mem_Icc hp 0 hu1_sub⟩ =
        (⟨1 / 2, hmid_mem⟩ : Set.Icc (p 0) (p (Fin.last 3))) := by
      ext; simp [u₁, fifSubInvMap_apply, fifScaleCoeff_apply, p]; norm_num
    have hinv2 : ⟨fifSubInvMap p 0 u₂.1, fifSubInvMap_mem_Icc hp 0 hu2_sub⟩ =
        (⟨j / (n : ℝ), hnode_mem⟩ : Set.Icc (p 0) (p (Fin.last 3))) := by
      ext; simp [u₂, fifSubInvMap_apply, fifScaleCoeff_apply, p]; field_simp
    have hfn_eq1 : (fn (2 * j) - f) u₁ =
        (1 / 12 : ℝ) * ((fn (2 * j) - f) ⟨1 / 2, hmid_mem⟩ + (f - sn) ⟨1 / 2, hmid_mem⟩) := by
      rw [TauCeti.HolderSpace.sub_apply]
      dsimp only [fn]
      rw [holderNNAlphaFractal_eq_of_mem hσ hσ_holder zero_lt_one le_rfl hp α hα
        (Nat.succ_pos (2 * j)) f hu1_sub, hinv1]
      have hα0 : (α 0) ⟨1 / 2, hmid_mem⟩ = 1 / 12 := by
        change (TauCeti.HolderSpace.const (1 / 12)) _ = 1 / 12
        rw [TauCeti.HolderSpace.const_apply]
      rw [hα0]
      change f u₁ + 1 / 12 * (fn (2 * j) ⟨1 / 2, hmid_mem⟩ - sn ⟨1 / 2, hmid_mem⟩) - f u₁ = _
      simp only [TauCeti.HolderSpace.sub_apply]; ring
    have hfn_eq2 : (fn (2 * j) - f) u₂ =
        (1 / 12 : ℝ) *
          ((fn (2 * j) - f) ⟨j / (n : ℝ), hnode_mem⟩ + (f - sn) ⟨j / (n : ℝ), hnode_mem⟩) := by
      rw [TauCeti.HolderSpace.sub_apply]
      dsimp only [fn]
      rw [holderNNAlphaFractal_eq_of_mem hσ hσ_holder zero_lt_one le_rfl hp α hα
        (Nat.succ_pos (2 * j)) f hu2_sub, hinv2]
      have hα0 : (α 0) ⟨j / (n : ℝ), hnode_mem⟩ = 1 / 12 := by
        change (TauCeti.HolderSpace.const (1 / 12)) _ = 1 / 12
        rw [TauCeti.HolderSpace.const_apply]
      rw [hα0]
      change f u₂ + 1 / 12 * (fn (2 * j) ⟨j / (n : ℝ), hnode_mem⟩ - sn ⟨j / (n : ℝ), hnode_mem⟩) -
        f u₂ = _
      simp only [TauCeti.HolderSpace.sub_apply]; ring
    have hfn_sem : (1 / 5 : ℝ) ≤ holderPaperSeminorm 1 (fn (2 * j) - f) := by
      set S := holderPaperSeminorm 1 (fn (2 * j) - f)
      have h_u : |(fn (2 * j) - f) u₁ - (fn (2 * j) - f) u₂| ≤
          S * (1 / (6 * (n : ℝ))) := by
        have h1 := abs_sub_le_holderPaperSeminorm_mul 1 (fn (2 * j) - f) u₁ u₂
        simp only [NNReal.coe_one, Real.rpow_one] at h1
        have hdist : |u₁.1 - u₂.1| = 1 / (6 * (n : ℝ)) := by
          have hd : u₁.1 - u₂.1 = 1 / (6 * (n : ℝ)) := by
            dsimp only [u₁, u₂, n]; push_cast; field_simp; ring
          rw [hd, abs_of_pos (by positivity)]
        rwa [hdist] at h1
      have h_mid : |(fn (2 * j) - f) ⟨1 / 2, hmid_mem⟩ -
          (fn (2 * j) - f) ⟨j / (n : ℝ), hnode_mem⟩| ≤ S * (1 / (2 * (n : ℝ))) := by
        have h1 := abs_sub_le_holderPaperSeminorm_mul 1 (fn (2 * j) - f)
          ⟨1 / 2, hmid_mem⟩ ⟨j / (n : ℝ), hnode_mem⟩
        simp only [NNReal.coe_one, Real.rpow_one] at h1
        have hdist : |(1 / 2 : ℝ) - (j : ℝ) / n| = 1 / (2 * (n : ℝ)) := by
          have hd : (1 / 2 : ℝ) - (j : ℝ) / n = 1 / (2 * (n : ℝ)) := by
            dsimp only [n]; push_cast; field_simp; ring
          rw [hd, abs_of_pos (by positivity)]
        rwa [hdist] at h1
      have h_sn_pt : |(f - sn) ⟨1 / 2, hmid_mem⟩ - (f - sn) ⟨j / (n : ℝ), hnode_mem⟩| =
          1 / (2 * (n : ℝ)) := by
        rw [TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.sub_apply, hsn_node, sub_self,
          sub_zero, hf_mid, hsn_mid]
        have hd : (1 / 2 : ℝ) - (j : ℝ) / n = 1 / (2 * (n : ℝ)) := by
          dsimp only [n]; push_cast; field_simp; ring
        rw [hd, abs_of_pos (by positivity)]
      have h_rel : (1 / 12 : ℝ) * (1 / (2 * (n : ℝ))) ≤
          |(fn (2 * j) - f) u₁ - (fn (2 * j) - f) u₂| +
          (1 / 12 : ℝ) * |(fn (2 * j) - f) ⟨1 / 2, hmid_mem⟩ -
            (fn (2 * j) - f) ⟨j / (n : ℝ), hnode_mem⟩| := by
        rw [hfn_eq1, hfn_eq2]
        have htri := abs_add_le
          ((1 / 12 : ℝ) * ((fn (2 * j) - f) ⟨1 / 2, hmid_mem⟩ + (f - sn) ⟨1 / 2, hmid_mem⟩) -
            (1 / 12 : ℝ) * ((fn (2 * j) - f) ⟨j / (n : ℝ), hnode_mem⟩ +
              (f - sn) ⟨j / (n : ℝ), hnode_mem⟩))
          (-((1 / 12 : ℝ) * ((fn (2 * j) - f) ⟨1 / 2, hmid_mem⟩ -
            (fn (2 * j) - f) ⟨j / (n : ℝ), hnode_mem⟩)))
        have halg :
            ((1 / 12 : ℝ) * ((fn (2 * j) - f) ⟨1 / 2, hmid_mem⟩ + (f - sn) ⟨1 / 2, hmid_mem⟩) -
              (1 / 12 : ℝ) * ((fn (2 * j) - f) ⟨j / (n : ℝ), hnode_mem⟩ +
                (f - sn) ⟨j / (n : ℝ), hnode_mem⟩)) +
            (-((1 / 12 : ℝ) * ((fn (2 * j) - f) ⟨1 / 2, hmid_mem⟩ -
              (fn (2 * j) - f) ⟨j / (n : ℝ), hnode_mem⟩))) =
            (1 / 12 : ℝ) * ((f - sn) ⟨1 / 2, hmid_mem⟩ - (f - sn) ⟨j / (n : ℝ), hnode_mem⟩) := by
          ring
        rw [halg, abs_mul, abs_neg, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12), h_sn_pt] at htri
        exact htri
      have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
      have hcomb : (1 / 12 : ℝ) * (1 / (2 * (n : ℝ))) ≤
          (5 / 12 : ℝ) * S * (1 / (2 * (n : ℝ))) := by
        have h1 : S * (1 / (6 * (n : ℝ))) = (1 / 3 : ℝ) * S * (1 / (2 * (n : ℝ))) := by
          field_simp; ring
        linarith
      have h5 : (1 / 12 : ℝ) ≤ (5 / 12 : ℝ) * S := (mul_le_mul_iff_of_pos_right hpos).mp hcomb
      linarith
    exact ⟨hsn_norm, hfn_sem.trans (holderPaperSeminorm_le_holderPaperNorm 1 _)⟩
  refine ⟨p, α, f, hp, hσ_holder, hα, rfl, rfl, rfl, rfl, hodd_bound, fun htend ↦ ?_⟩
  have h2j : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ by omega⟩
  have hsub := htend.comp h2j
  have hlim := Metric.tendsto_atTop.mp hsub (1 / 5) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := hlim
  have hge := (hodd_bound N₀).2
  dsimp only [fn] at hge
  have hlt := hN₀ N₀ le_rfl
  dsimp only [Function.comp] at hlt
  rw [Real.dist_eq, sub_zero, abs_lt] at hlt
  linarith [hlt.2, hge]

/-! ### 5. Non-uniform scaling counterexample in Theorem 5.1 -/

/-- Counterexample to Theorem 5.1 (lines 660–666 of `AA_AK_MI_Fractal_2026.tex`
in `arXiv:2505.06229v2`): pointwise vertical contractivity $|\alpha_i(N)| < 1$ for every $N \ge 1$
and $i \in \mathrm{Fin}\,N$, without a uniform contraction bound $\sup_{N,i} |\alpha_i(N)| \le
\kappa < 1$, does not guarantee double-sequence uniform convergence $f_{n,N}^{\alpha(N)} \to f$
as $n, N \to \infty$. On $[0, 1]$ with $f(x) = 1/2 - |x - 1/2|$, ramp sigmoidal $\sigma \in
\mathcal{A}(1)$, and $\alpha_i(N) = 1 - \frac{1}{N + 1} < 1$, for every $K \in \mathbb{N}$ there
exist $n \ge K$ and $N \ge K$ with $\|f_{n+1,N+1}^{\alpha(N+1)} - f\|_\infty \ge 1$, so
$f_{n,N}^{\alpha(N)} \not\to f$ as $(n, N) \to (\infty, \infty)$. -/
theorem counterexample_theorem5_1_nonuniform_scaling :
    ∃ (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (α : ∀ N : ℕ, Fin N → ℝ)
      (hα : ∀ N : ℕ, IsRBVerticallyContractive (α N)),
      f ⟨0, by norm_num⟩ ≠ f ⟨1 / 2, by norm_num⟩ ∧
      (∀ (N : ℕ) (i : Fin N), |α N i| < 1) ∧
      (∀ K : ℕ, ∃ n ≥ K, ∃ N ≥ K,
        (1 : ℝ) ≤
          ‖discreteNNAlphaFractalMap (inSigmoidalClass_rampSigmoidal zero_lt_one)
            (continuous_rampSigmoidal 1) zero_lt_one (Nat.succ_pos n) (Nat.succ_pos N)
            (hα (N + 1)) f - f‖) ∧
      ¬ Tendsto
        (fun p : ℕ × ℕ ↦
          discreteNNAlphaFractalMap (inSigmoidalClass_rampSigmoidal zero_lt_one)
            (continuous_rampSigmoidal 1) zero_lt_one (Nat.succ_pos p.1) (Nat.succ_pos p.2)
            (hα (p.2 + 1)) f)
        (atTop ×ˢ atTop) (𝓝 f) := by
  let hσ : InSigmoidalClass 1 (rampSigmoidal 1) := inSigmoidalClass_rampSigmoidal zero_lt_one
  let hσc : Continuous (rampSigmoidal 1) := continuous_rampSigmoidal 1
  have hab : (0 : ℝ) < 1 := zero_lt_one
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ centerTent x.1,
      lipschitzWith_centerTent.continuous.comp continuous_subtype_val⟩
  let α : ∀ N : ℕ, Fin N → ℝ := fun N _ ↦ 1 - 1 / ((N : ℝ) + 1)
  have hα : ∀ N : ℕ, IsRBVerticallyContractive (α N) := by
    intro N i
    dsimp only [α]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hpos : 0 < 1 / ((N : ℝ) + 1) := by positivity
    have hle1 : 1 / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hN1
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hnonconst : f ⟨0, by norm_num⟩ ≠ f ⟨1 / 2, by norm_num⟩ := by
    dsimp only [f, centerTent]; norm_num
  have hlarge : ∀ K : ℕ, ∃ n ≥ K, ∃ N ≥ K,
      (1 : ℝ) ≤
        ‖discreteNNAlphaFractalMap hσ hσc hab (Nat.succ_pos n) (Nat.succ_pos N)
          (hα (N + 1)) f - f‖ := by
    intro K
    let p : ℕ := K + 1
    let q : ℕ := 2 * (2 * p + 1) + K
    let n : ℕ := 2 * p
    let N : ℕ := 2 * q
    have hn_ge : K ≤ n := by dsimp only [n, p]; omega
    have hN_ge : K ≤ N := by dsimp only [N, q, p]; omega
    refine ⟨n, hn_ge, N, hN_ge, ?_⟩
    have hn1 : n + 1 = 2 * p + 1 := rfl
    have hN1 : N + 1 = 2 * q + 1 := rfl
    have hmid_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let F : ℝ := discreteNNAlphaFractalFun hσ hσc hab (Nat.succ_pos n) (Nat.succ_pos N)
      (hα (N + 1)) centerTent (1 / 2)
    have hval_map :
        discreteNNAlphaFractalMap hσ hσc hab (Nat.succ_pos n) (Nat.succ_pos N)
          (hα (N + 1)) f ⟨1 / 2, hmid_mem⟩ = F :=
      discreteNNAlphaFractalMap_eq_discreteNNAlphaFractalFun hσ hσc hab
        (Nat.succ_pos n) (Nat.succ_pos N) (hα (N + 1)) f centerTent
        (fun _ _ ↦ rfl) ⟨1 / 2, hmid_mem⟩
    let iq : Fin (N + 1) := ⟨q, by dsimp only [N]; omega⟩
    have hsub_mid : fifSubMap (uniformPartition (0 : ℝ) 1 (N + 1)) iq (1 / 2) = 1 / 2 := by
      rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, uniformPartition_zero,
        uniformPartition_last 0 1 (Nat.succ_pos N)]
      simp only [uniformPartition_apply, uniformNode_def, iq, hN1, Fin.val_succ, Fin.val_castSucc]
      push_cast
      field_simp
      ring
    have hself := discreteNNAlphaFractalFun_fifSubMap_eq hσ hσc hab
      (Nat.succ_pos n) (Nat.succ_pos N) (hα (N + 1)) centerTent iq hmid_mem
    rw [hsub_mid] at hself
    change F = α (N + 1) iq * F +
      nnInterpEval 1 (rampSigmoidal 1) 0 1 (N + 1) centerTent (1 / 2) -
      α (N + 1) iq * nnInterpEval 1 (rampSigmoidal 1) 0 1 (n + 1) centerTent (1 / 2) at hself
    have hsn_mid : nnInterpEval 1 (rampSigmoidal 1) 0 1 (n + 1) centerTent (1 / 2) =
        (p : ℝ) / (2 * p + 1) := by
      rw [hn1]; exact nnInterpEval_centerTent_mid p
    have hsN_mid : nnInterpEval 1 (rampSigmoidal 1) 0 1 (N + 1) centerTent (1 / 2) =
        (q : ℝ) / (2 * q + 1) := by
      rw [hN1]; exact nnInterpEval_centerTent_mid q
    have hα_val : α (N + 1) iq = 1 - 1 / (2 * (q : ℝ) + 2) := by
      dsimp only [α]
      rw [hN1]
      push_cast
      ring
    rw [hsn_mid, hsN_mid, hα_val] at hself
    have hden_p : (0 : ℝ) < 2 * (p : ℝ) + 1 := by positivity
    have hden_q1 : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
    have hden_q2 : (0 : ℝ) < 2 * (q : ℝ) + 2 := by positivity
    have hF_ge : (1 : ℝ) ≤ F - 1 / 2 := by
      have hF_eq : (2 * (q : ℝ) + 1) * (2 * (p : ℝ) + 1) * F =
          (2 * (q : ℝ) + 2) * (q : ℝ) * (2 * (p : ℝ) + 1) -
            (2 * (q : ℝ) + 1) ^ 2 * (p : ℝ) := by
        have hmul : (1 / (2 * (q : ℝ) + 2)) * F =
            (q : ℝ) / (2 * (q : ℝ) + 1) -
              (1 - 1 / (2 * (q : ℝ) + 2)) * ((p : ℝ) / (2 * (p : ℝ) + 1)) := by linarith
        have h2 : F = (2 * (q : ℝ) + 2) * ((q : ℝ) / (2 * (q : ℝ) + 1)) -
            (2 * (q : ℝ) + 1) * ((p : ℝ) / (2 * (p : ℝ) + 1)) := by
          calc
            F = (2 * (q : ℝ) + 2) * ((1 / (2 * (q : ℝ) + 2)) * F) := by field_simp
            _ = (2 * (q : ℝ) + 2) * ((q : ℝ) / (2 * (q : ℝ) + 1) -
                  (1 - 1 / (2 * (q : ℝ) + 2)) * ((p : ℝ) / (2 * (p : ℝ) + 1))) := by rw [hmul]
            _ = (2 * (q : ℝ) + 2) * ((q : ℝ) / (2 * (q : ℝ) + 1)) -
                  (2 * (q : ℝ) + 1) * ((p : ℝ) / (2 * (p : ℝ) + 1)) := by field_simp; ring
        calc
          (2 * (q : ℝ) + 1) * (2 * (p : ℝ) + 1) * F =
              ((2 * (q : ℝ) + 2) * ((q : ℝ) / (2 * (q : ℝ) + 1)) -
                (2 * (q : ℝ) + 1) * ((p : ℝ) / (2 * (p : ℝ) + 1))) *
                ((2 * (q : ℝ) + 1) * (2 * (p : ℝ) + 1)) := by rw [h2]; ring
          _ = (2 * (q : ℝ) + 2) * (q : ℝ) * (2 * (p : ℝ) + 1) -
                (2 * (q : ℝ) + 1) ^ 2 * (p : ℝ) := by field_simp
      have hclear : 2 * (2 * (q : ℝ) + 1) * (2 * (p : ℝ) + 1) * (F - 1 / 2 - 1) =
          4 * (q : ℝ) ^ 2 - 12 * (p : ℝ) * (q : ℝ) - 2 * (q : ℝ) - 8 * (p : ℝ) - 3 := by
        linarith
      have hp_ge : (1 : ℝ) ≤ p := by
        dsimp only [p]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]
      have hq_ge : 4 * (p : ℝ) + 2 ≤ q := by
        dsimp only [q]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]
      have hpos_diff :
          0 ≤ 4 * (q : ℝ) ^ 2 - 12 * (p : ℝ) * (q : ℝ) - 2 * (q : ℝ) - 8 * (p : ℝ) - 3 := by
        have h1 : 4 * (p : ℝ) + 6 ≤ 4 * (q : ℝ) - 12 * (p : ℝ) - 2 := by linarith
        have h2 : (4 * (p : ℝ) + 2) * (4 * (p : ℝ) + 6) ≤
            (q : ℝ) * (4 * (q : ℝ) - 12 * (p : ℝ) - 2) := by nlinarith
        nlinarith
      have hprod_pos : 0 < 2 * (2 * (q : ℝ) + 1) * (2 * (p : ℝ) + 1) := by positivity
      have hmul_nn : 0 ≤ 2 * (2 * (q : ℝ) + 1) * (2 * (p : ℝ) + 1) * (F - 1 / 2 - 1) := by
        linarith
      linarith [nonneg_of_mul_nonneg_right hmul_nn hprod_pos]
    have hf_mid : f ⟨1 / 2, hmid_mem⟩ = 1 / 2 := by
      dsimp only [f, centerTent]; norm_num
    have hpt : (1 : ℝ) ≤
        |(discreteNNAlphaFractalMap hσ hσc hab (Nat.succ_pos n) (Nat.succ_pos N)
          (hα (N + 1)) f - f) ⟨1 / 2, hmid_mem⟩| := by
      rw [ContinuousMap.sub_apply, hval_map, hf_mid, abs_of_nonneg (by linarith)]
      exact hF_ge
    exact hpt.trans (by
      rw [← Real.norm_eq_abs]
      exact (discreteNNAlphaFractalMap hσ hσc hab (Nat.succ_pos n) (Nat.succ_pos N)
        (hα (N + 1)) f - f).norm_coe_le_norm ⟨1 / 2, hmid_mem⟩)
  refine ⟨f, α, hα, hnonconst, hα, hlarge, fun htend ↦ ?_⟩
  have hlim := Metric.tendsto_nhds.mp htend 1 zero_lt_one
  rw [Filter.eventually_prod_iff] at hlim
  obtain ⟨pa, hpa, pb, hpb, hK⟩ := hlim
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hpa
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp hpb
  obtain ⟨n, hn_ge, N, hN_ge, hge⟩ := hlarge (max K₁ K₂)
  have hlt := hK (hK₁ n ((le_max_left K₁ K₂).trans hn_ge))
    (hK₂ N ((le_max_right K₁ K₂).trans hN_ge))
  rw [dist_eq_norm] at hlt
  linarith

/-! ### 6. Interval-restricted regularity counterexample in Theorem 6.2 -/

private noncomputable def stepSigmoidal (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u < 1 then 1 / 2 else 1

private lemma inSigmoidalClass_stepSigmoidal : InSigmoidalClass 1 stepSigmoidal := by
  refine ⟨zero_lt_one, fun x y hxy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [stepSigmoidal]; split_ifs <;> linarith
  · dsimp only [stepSigmoidal]; split_ifs <;> linarith
  · dsimp only [stepSigmoidal]; split_ifs <;> linarith

private lemma sigmoidalKernel_stepSigmoidal_eq_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sigmoidalKernel 1 stepSigmoidal t = 1 := by
  dsimp only [sigmoidalKernel_apply, stepSigmoidal]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  split_ifs <;> linarith

private lemma fourLayerNNInterpEval_stepSigmoidal_sq (x : ℝ) :
    fourLayerNNInterpEval 1 stepSigmoidal 0 1 1 1 (fun t : ℝ ↦ t ^ 2) x =
      (2 * x - 1) * sigmoidalKernel 1 stepSigmoidal (2 * x - 2) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  have hf_cd : ContDiff ℝ 1 f := contDiff_id.pow 2
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) 1) t = 2 * t := by
    intro t ht
    have hd : HasDerivAt f (2 * t) t := by simpa using hasDerivAt_pow 2 t
    rw [iteratedDerivWithin_one,
      hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  have hd1_0 : iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    rw [hd1 0 ⟨le_rfl, zero_le_one⟩]; norm_num
  have hd1_1 : iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) 1) 1 = 2 := by
    rw [hd1 1 ⟨zero_le_one, le_rfl⟩]; norm_num
  rw [fourLayerNNInterpEval_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hermiteWeight_apply, hermiteKernel_apply, uniformNode_def, iteratedDerivWithin_zero]
  norm_num [f, hd1_0, hd1_1]
  rw [show 2 * (x - 1) + 1 = 2 * x - 2 + 1 by ring,
    show 2 * (x - 1) - 1 = 2 * x - 2 - 1 by ring]
  ring

private lemma fourLayerNNInterpEval_stepSigmoidal_sq_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    fourLayerNNInterpEval 1 stepSigmoidal 0 1 1 1 (fun t : ℝ ↦ t ^ 2) x = x - 1 / 2 := by
  rw [fourLayerNNInterpEval_stepSigmoidal_sq]
  have hker : sigmoidalKernel 1 stepSigmoidal (2 * x - 2) = 1 / 2 := by
    dsimp only [sigmoidalKernel_apply, stepSigmoidal]
    have hx1 : 1 / 2 < x := hx.1
    have hx2 : x < 1 := hx.2
    split_ifs <;> linarith
  rw [hker]
  ring

private lemma fourLayerNNInterpEval_stepSigmoidal_sq_one :
    fourLayerNNInterpEval 1 stepSigmoidal 0 1 1 1 (fun t : ℝ ↦ t ^ 2) 1 = 1 := by
  rw [fourLayerNNInterpEval_stepSigmoidal_sq]
  have hker : sigmoidalKernel 1 stepSigmoidal (2 * (1 : ℝ) - 2) = 1 := by
    dsimp only [sigmoidalKernel_apply, stepSigmoidal]
    split_ifs <;> linarith
  rw [hker]
  norm_num

/-- Counterexample to Theorem 6.2 (lines 742–791 of `AA_AK_MI_Fractal_2026.tex` in
`arXiv:2505.06229v2`; note $\xi$ is denoted $\psi$ on lines 739–743): requiring
$\psi \in C^r[a, b]$ rather than global regularity $\psi \in C^r(\mathbb{R})$ does not ensure
$C^r[a, b]$ regularity—or even continuity—of $S_{n,r,\rho}(f, \cdot)$, $q_i$, or the resulting
fractal interpolation function $f^\alpha$ on $[a, b]$. With $m = 1$, $\sigma(u) = 0$ ($u \le 0$),
$1/2$ ($0 < u < 1$), $1$ ($u \ge 1$) in $\mathcal{A}(1)$, $\psi \equiv 1$ is $C^\infty$ on
$[0, 1]$, yet for $f(x) = x^2$, $n = r = 1$, $N = 3$, and $\alpha = (1/6, 0, 0)$,
$S_{1,1,\rho}(f, \cdot)$, $q_0$, and every Read–Bajraktarević fixed point $\phi$ fail to be
continuous (and hence fail to be $C^1$) on $[0, 1]$. -/
theorem counterexample_theorem6_2_xi_restricted_regularity :
    ∃ (σ : ℝ → ℝ) (f : ℝ → ℝ) (α : Fin 3 → ℝ),
      InSigmoidalClass 1 σ ∧
      ContDiffOn ℝ 1 (sigmoidalKernel 1 σ) (Set.Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 3, |α i| < 1 / (3 : ℝ) ^ 1) ∧
      ¬ ContinuousOn (fourLayerNNInterpEval 1 σ 0 1 1 1 f) (Set.Icc (0 : ℝ) 1) ∧
      ¬ ContDiffOn ℝ 1 (fourLayerNNInterpEval 1 σ 0 1 1 1 f) (Set.Icc (0 : ℝ) 1) ∧
      ¬ ContinuousOn (smoothNNAlphaFractalVertical 0 1 1 σ 3 1 1 α f 0) (Set.Icc (0 : ℝ) 1) ∧
      ¬ ContDiffOn ℝ 1 (smoothNNAlphaFractalVertical 0 1 1 σ 3 1 1 α f 0) (Set.Icc (0 : ℝ) 1) ∧
      ∀ φ : ℝ → ℝ,
        (∀ (i : Fin 3) (x : ℝ),
          x ∈ Set.Icc (uniformPartition 0 1 3 i.castSucc) (uniformPartition 0 1 3 i.succ) →
          φ x = α i * φ (fifSubInvMap (uniformPartition 0 1 3) i x) +
            smoothNNAlphaFractalVertical 0 1 1 σ 3 1 1 α f i
              (fifSubInvMap (uniformPartition 0 1 3) i x)) →
        ¬ ContinuousOn φ (Set.Icc (0 : ℝ) 1) ∧ ¬ ContDiffOn ℝ 1 φ (Set.Icc (0 : ℝ) 1) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let α : Fin 3 → ℝ := ![1 / 6, 0, 0]
  have hξ_cd : ContDiffOn ℝ 1 (sigmoidalKernel 1 stepSigmoidal) (Set.Icc (0 : ℝ) 1) :=
    (contDiffOn_const (c := (1 : ℝ))).congr fun _ ht ↦ sigmoidalKernel_stepSigmoidal_eq_one ht
  have hf_cd : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) := (contDiff_id.pow 2).contDiffOn
  have hα : ∀ i : Fin 3, |α i| < 1 / (3 : ℝ) ^ 1 := by
    intro i; fin_cases i <;> norm_num [α]
  let y : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 4)
  have hy_Ioo : ∀ k : ℕ, y k ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    intro k
    dsimp only [y]
    have hk : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < 1 / ((k : ℝ) + 4) := by positivity
    have hle : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk
    exact ⟨by linarith, by linarith⟩
  have hy_Icc : ∀ k : ℕ, y k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by linarith [(hy_Ioo k).1], (hy_Ioo k).2.le⟩
  have hy_lim : Tendsto y atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop)
    simpa [y] using tendsto_const_nhds.sub hinv
  have hy_within : Tendsto y atTop (𝓝[Set.Icc (0 : ℝ) 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_lim
      (Eventually.of_forall hy_Icc)
  have hs_not_cont :
      ¬ ContinuousOn (fourLayerNNInterpEval 1 stepSigmoidal 0 1 1 1 f) (Set.Icc (0 : ℝ) 1) := by
    intro hcont
    have hlim1 := (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hy_within
    rw [fourLayerNNInterpEval_stepSigmoidal_sq_one] at hlim1
    have hlim2 : Tendsto (fun k : ℕ ↦ fourLayerNNInterpEval 1 stepSigmoidal 0 1 1 1 f (y k))
        atTop (𝓝 (1 / 2)) := by
      have heq : (fun k : ℕ ↦ fourLayerNNInterpEval 1 stepSigmoidal 0 1 1 1 f (y k)) =
          fun k ↦ y k - 1 / 2 :=
        funext fun k ↦ fourLayerNNInterpEval_stepSigmoidal_sq_Ioo (hy_Ioo k)
      rw [heq]
      convert hy_lim.sub (tendsto_const_nhds (x := (1 / 2 : ℝ))) using 2
      norm_num
    have huniq := tendsto_nhds_unique hlim1 hlim2
    norm_num at huniq
  have hq0_not_cont :
      ¬ ContinuousOn (smoothNNAlphaFractalVertical 0 1 1 stepSigmoidal 3 1 1 α f 0)
        (Set.Icc (0 : ℝ) 1) := by
    intro hcont
    have hlim1 := (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hy_within
    have hq0_one : smoothNNAlphaFractalVertical 0 1 1 stepSigmoidal 3 1 1 α f 0 1 = -(1 / 18) := by
      rw [smoothNNAlphaFractalVertical_apply, fourLayerNNInterpEval_stepSigmoidal_sq_one]
      have hmap : fifSubMap (uniformPartition (0 : ℝ) 1 3) 0 1 = 1 / 3 := by
        rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, uniformPartition_zero,
          uniformPartition_last 0 1 (by norm_num)]
        simp [uniformPartition_apply, uniformNode_def]
      rw [hmap]
      norm_num [f, α]
    rw [hq0_one] at hlim1
    have hlim2 :
        Tendsto (fun k : ℕ ↦ smoothNNAlphaFractalVertical 0 1 1 stepSigmoidal 3 1 1 α f 0 (y k))
          atTop (𝓝 (1 / 36)) := by
      have heq :
          (fun k : ℕ ↦ smoothNNAlphaFractalVertical 0 1 1 stepSigmoidal 3 1 1 α f 0 (y k)) =
          fun k ↦ (y k / 3) ^ 2 - (1 / 6) * (y k - 1 / 2) := by
        ext k
        rw [smoothNNAlphaFractalVertical_apply,
          fourLayerNNInterpEval_stepSigmoidal_sq_Ioo (hy_Ioo k)]
        have hmap : fifSubMap (uniformPartition (0 : ℝ) 1 3) 0 (y k) = y k / 3 := by
          rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, uniformPartition_zero,
            uniformPartition_last 0 1 (by norm_num)]
          simp [uniformPartition_apply, uniformNode_def]; ring
        rw [hmap]
        dsimp only [f, α]
        norm_num
      rw [heq]
      have hlim_sub : Tendsto (fun k : ℕ ↦ (y k / 3) ^ 2 - (1 / 6) * (y k - 1 / 2))
          atTop (𝓝 ((1 / 3) ^ 2 - (1 / 6) * (1 - 1 / 2))) :=
        ((hy_lim.div_const 3).pow 2).sub (tendsto_const_nhds.mul (hy_lim.sub tendsto_const_nhds))
      norm_num at hlim_sub
      exact hlim_sub
    have huniq := tendsto_nhds_unique hlim1 hlim2
    norm_num at huniq
  refine ⟨stepSigmoidal, f, α, inSigmoidalClass_stepSigmoidal, hξ_cd, hf_cd, hα,
    hs_not_cont, fun hcd ↦ hs_not_cont hcd.continuousOn,
    hq0_not_cont, fun hcd ↦ hq0_not_cont hcd.continuousOn, fun φ hφ ↦ ?_⟩
  have hp_node0 : uniformPartition (0 : ℝ) 1 3 (0 : Fin 4) = 0 := by
    simp [uniformPartition_apply, uniformNode_def]
  have hp_node1 : uniformPartition (0 : ℝ) 1 3 (1 : Fin 4) = 1 / 3 := by
    simp [uniformPartition_apply, uniformNode_def]
  have hp_node2 : uniformPartition (0 : ℝ) 1 3 (2 : Fin 4) = 2 / 3 := by
    simp [uniformPartition_apply, uniformNode_def]; norm_num
  have hp_node3 : uniformPartition (0 : ℝ) 1 3 (3 : Fin 4) = 1 := by
    simp [uniformPartition_apply]
  have hφ_on_mid : ∀ x ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), φ x = f x := by
    intro x hx
    have hx' : x ∈ Set.Icc (uniformPartition (0 : ℝ) 1 3 (1 : Fin 3).castSucc)
        (uniformPartition (0 : ℝ) 1 3 (1 : Fin 3).succ) := by
      change x ∈ Set.Icc (uniformPartition (0 : ℝ) 1 3 1) (uniformPartition (0 : ℝ) 1 3 2)
      rwa [hp_node1, hp_node2]
    have h1 := hφ 1 x hx'
    rw [smoothNNAlphaFractalVertical_apply] at h1
    have hα1 : α 1 = 0 := rfl
    have hinv : fifSubMap (uniformPartition (0 : ℝ) 1 3) 1
        (fifSubInvMap (uniformPartition (0 : ℝ) 1 3) 1 x) = x :=
      fifSubMap_fifSubInvMap (strictMono_uniformPartition zero_lt_one 3) 1 x
    rw [hα1, hinv] at h1
    linarith
  have hφ_on_right : ∀ x ∈ Set.Icc (2 / 3 : ℝ) 1, φ x = f x := by
    intro x hx
    have hx' : x ∈ Set.Icc (uniformPartition (0 : ℝ) 1 3 (2 : Fin 3).castSucc)
        (uniformPartition (0 : ℝ) 1 3 (2 : Fin 3).succ) := by
      change x ∈ Set.Icc (uniformPartition (0 : ℝ) 1 3 2) (uniformPartition (0 : ℝ) 1 3 3)
      rwa [hp_node2, hp_node3]
    have h2 := hφ 2 x hx'
    rw [smoothNNAlphaFractalVertical_apply] at h2
    have hα2 : α 2 = 0 := rfl
    have hinv : fifSubMap (uniformPartition (0 : ℝ) 1 3) 2
        (fifSubInvMap (uniformPartition (0 : ℝ) 1 3) 2 x) = x :=
      fifSubMap_fifSubInvMap (strictMono_uniformPartition zero_lt_one 3) 2 x
    rw [hα2, hinv] at h2
    linarith
  have hφ_third : φ (1 / 3) = 1 / 9 := by
    rw [hφ_on_mid (1 / 3) ⟨le_rfl, by norm_num⟩]
    norm_num [f]
  let z : ℕ → ℝ := fun k ↦ y k / 3
  have hz_Icc : ∀ k : ℕ, z k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by dsimp only [z]; linarith [(hy_Icc k).1], by dsimp only [z]; linarith [(hy_Icc k).2]⟩
  have hz_sub0 : ∀ k : ℕ,
      z k ∈ Set.Icc (uniformPartition (0 : ℝ) 1 3 (0 : Fin 3).castSucc)
        (uniformPartition (0 : ℝ) 1 3 (0 : Fin 3).succ) := by
    intro k
    change z k ∈ Set.Icc (uniformPartition (0 : ℝ) 1 3 0) (uniformPartition (0 : ℝ) 1 3 1)
    rw [hp_node0, hp_node1]
    exact ⟨by dsimp only [z]; linarith [(hy_Icc k).1], by dsimp only [z]; linarith [(hy_Icc k).2]⟩
  have hy_ge_two_thirds : ∀ k : ℕ, 2 / 3 ≤ y k := by
    intro k
    dsimp only [y]
    have hk : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk
    linarith
  have hz_val : ∀ k : ℕ, φ (z k) = (1 / 6) * (y k) ^ 2 + (z k) ^ 2 - (1 / 6) * (y k - 1 / 2) := by
    intro k
    have h0 := hφ 0 (z k) (hz_sub0 k)
    have hinv : fifSubInvMap (uniformPartition (0 : ℝ) 1 3) 0 (z k) = y k := by
      rw [fifSubInvMap_apply, fifScaleCoeff_apply, uniformPartition_zero,
        uniformPartition_last 0 1 (by norm_num),
        show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
        show (0 : Fin 3).succ = (1 : Fin 4) from rfl, hp_node0, hp_node1]
      dsimp only [z]; field_simp; ring
    rw [hinv, smoothNNAlphaFractalVertical_apply,
      fourLayerNNInterpEval_stepSigmoidal_sq_Ioo (hy_Ioo k)] at h0
    have hmap : fifSubMap (uniformPartition (0 : ℝ) 1 3) 0 (y k) = z k := by
      rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, uniformPartition_zero,
        uniformPartition_last 0 1 (by norm_num),
        show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
        show (0 : Fin 3).succ = (1 : Fin 4) from rfl, hp_node0, hp_node1]
      dsimp only [z]; ring
    rw [hmap, hφ_on_right (y k) ⟨hy_ge_two_thirds k, (hy_Icc k).2⟩] at h0
    have hα0 : α 0 = 1 / 6 := rfl
    rw [hα0] at h0
    dsimp only [f] at h0
    linarith
  have hz_lim : Tendsto z atTop (𝓝 (1 / 3)) := by
    simpa [z] using hy_lim.div_const 3
  have hz_within : Tendsto z atTop (𝓝[Set.Icc (0 : ℝ) 1] (1 / 3)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_lim
      (Eventually.of_forall hz_Icc)
  have hφ_not_cont : ¬ ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    intro hcont
    have hlim1 := (hcont (1 / 3) ⟨by norm_num, by norm_num⟩).tendsto.comp hz_within
    rw [hφ_third] at hlim1
    have hlim2 : Tendsto (fun k : ℕ ↦ φ (z k)) atTop (𝓝 (7 / 36)) := by
      rw [funext hz_val]
      have hlim_rhs :
          Tendsto (fun k : ℕ ↦ (1 / 6) * (y k) ^ 2 + (z k) ^ 2 - (1 / 6) * (y k - 1 / 2))
            atTop (𝓝 ((1 / 6) * 1 ^ 2 + (1 / 3) ^ 2 - (1 / 6) * (1 - 1 / 2))) :=
        ((tendsto_const_nhds.mul (hy_lim.pow 2)).add (hz_lim.pow 2)).sub
          (tendsto_const_nhds.mul (hy_lim.sub tendsto_const_nhds))
      norm_num at hlim_rhs
      exact hlim_rhs
    have huniq := tendsto_nhds_unique hlim1 hlim2
    norm_num at huniq
  exact ⟨hφ_not_cont, fun hcd ↦ hφ_not_cont hcd.continuousOn⟩

end Counterexamples

end Papers.arxiv_2505_06229
