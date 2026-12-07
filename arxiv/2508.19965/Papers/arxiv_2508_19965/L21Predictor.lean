module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hong Wang, Hongfei Fu,
   "High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional
   Allen-Cahn equation", arXiv:2508.19965, https://arxiv.org/abs/2508.19965. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_19965.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonuniform $L2$-$1_\sigma$ Kernel Properties, Spatial Dissipation, and Predictor Iteration

Formalizes Sections 4–4.1 and Appendix B of Zhang, Wang, and Fu (`arXiv:2508.19965`) on the
two-dimensional periodic finite-difference grid `ZMod M × ZMod M → ℝ` (`[NeZero M]`) under
standard Lean axioms:

1. **Kernel properties & 2D spatial dissipation** (Lemmas 4.1–4.2): `l21Kernel_diag_gt_of_step_le`,
   `lem_L21_DC`, `l21GridEnergyFunctional`, `lem_L21_DC_positive_2D`,
   `lem_L21_DC_positive_2D_of_four_sevenths`, `lem_L21_DC_positive_2D_sum_nonneg`,
   `lem_L21_DC_positive_2D_sum_nonneg_of_four_sevenths`.
2. **First-step predictor iteration** (Theorem 4.3 / Appendix B):
   `isL21PredIterSeq_iff_weightedIterate`, `isL21PredSolution_iff_isFixedPt`,
   `l21PredIterMap_mem_closedBall`, `l21PredIterSeq_mbp`, `l21PredIterMap_lipschitz`,
   `lem_L21_iter`, `l21PredSolution_mbp_of_isPotentialMonotone`.

## Main declarations

- `Papers.arxiv_2508_19965.l21Kernel_diag_gt_of_step_le`,
  `Papers.arxiv_2508_19965.lem_L21_DC`,
  `Papers.arxiv_2508_19965.lem_L21_DC_positive_1D`,
  `Papers.arxiv_2508_19965.l21GridEnergyFunctional`,
  `Papers.arxiv_2508_19965.l21GridEnergyFunctional_zero`,
  `Papers.arxiv_2508_19965.l21GridEnergyFunctional_nonneg`,
  `Papers.arxiv_2508_19965.lem_L21_DC_positive_2D`,
  `Papers.arxiv_2508_19965.lem_L21_DC_positive_2D_of_four_sevenths`,
  `Papers.arxiv_2508_19965.lem_L21_DC_positive_2D_sum_nonneg`,
  `Papers.arxiv_2508_19965.lem_L21_DC_positive_2D_sum_nonneg_of_four_sevenths`.
- `Papers.arxiv_2508_19965.isL21PredIterSeq_iff_weightedIterate`,
  `Papers.arxiv_2508_19965.isL21PredSolution_iff_isFixedPt`,
  `Papers.arxiv_2508_19965.l21PredIterMap_mem_closedBall`,
  `Papers.arxiv_2508_19965.l21PredIterSeq_mbp`,
  `Papers.arxiv_2508_19965.l21PredIterMap_lipschitz`,
  `Papers.arxiv_2508_19965.lem_L21_iter`,
  `Papers.arxiv_2508_19965.l21PredSolution_mbp_of_isPotentialMonotone`,
  `Papers.arxiv_2508_19965.lem_L21_iter_dom_unique`.

## Source correspondence

- `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965`):
  - Section 4 Lemma 4.1 (L1399–1417): `lem_L21_DC`.
  - Section 4 Lemma 4.2 (L1419–1432):
    `l21GridEnergyFunctional`, `lem_L21_DC_positive_2D`, `lem_L21_DC_positive_2D_sum_nonneg`.
  - Section 4.1 Remark 5 & Theorem 4.3 / Appendix B (Eq. (4.3), Eqs. (4.8)–(4.10),
    L1467–1489, L2137–2176): `isL21PredIterSeq_iff_weightedIterate`,
    `isL21PredSolution_iff_isFixedPt`, `l21PredIterMap_mem_closedBall`, `l21PredIterSeq_mbp`,
    `l21PredIterMap_lipschitz`, `lem_L21_iter`, `l21PredSolution_mbp_of_isPotentialMonotone`.

## Formalization Notes

- Lemma 4.1(i): the off-diagonal lower bound uses local interval `[t (k - 1), t k]`
  and step `gridStep t k` rather than `[t (n - 1), t n]` and `gridStep t n`
  (see `NumericalAnalysis.l21Kernel_uniform_offdiag_lt_four_elevenths_diag`).
- Lemma 4.2 (`tFAC_sESAV_MBP.tex` L1419–1432): states
  $r_k \ge r_*(\alpha)$ with $r_*(\alpha) \in (0.3865, 0.4037)$ for $\alpha \in (0, 1)$ (without
  an explicit root equation in the staged `arXiv:2508.19965v2` source). `lem_L21_DC_positive_1D`
  proves the existential statement using the uniform constant `l21RatioThreshold = 4036 / 10000`
  from `PaperLib.NumericalAnalysis.TimeIntegration.CaputoL21Sigma`, and
  `lem_L21_DC_positive_2D` uses `l21RatioThreshold` directly (sufficient for Theorems 4.4–4.7,
  which also invoke Theorem 4.3's $4 / 7$ mesh-ratio condition).
-/

public section

namespace Papers.arxiv_2508_19965

open Filter Matrix NumericalAnalysis Real Set
open scoped BigOperators NNReal Topology

/-! ### 1. Kernel Properties (Lemma 4.1) and Spatial Dissipation Functional (Lemma 4.2) -/

section KernelAndDissipation

/-- Time-step upper bound implication for the diagonal $L2$-$1_\sigma$ kernel:
`τ_n ≤ (4 / (11 C Γ(2 - α)))^(1 / α)` implies `C < B_0^(n)`. -/
theorem l21Kernel_diag_gt_of_step_le {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C)
    {t : ℕ → ℝ} (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n)
    (hτ : gridStep t n ≤ (4 / (11 * C * Real.Gamma (2 - α))) ^ (1 / α)) :
    C < l21Kernel α t n n := by
  have hτ_pos : 0 < gridStep t n := gridStep_pos ht hn
  have hΓ : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hX : 0 < 4 / (11 * C * Real.Gamma (2 - α)) := by positivity
  have hpow : gridStep t n ^ α ≤ 4 / (11 * C * Real.Gamma (2 - α)) := by
    have h1 := Real.rpow_le_rpow hτ_pos.le hτ hα0.le
    rwa [← Real.rpow_mul hX.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
  have hτ_pow : 0 < gridStep t n ^ α := Real.rpow_pos_of_pos hτ_pos α
  have hC_le : C ≤ (4 / 11) * (gridStep t n ^ (-α) / Real.Gamma (2 - α)) := by
    rw [Real.rpow_neg hτ_pos.le]
    have hmul := (le_div_iff₀ (by positivity)).mp hpow
    have hrew : (4 / 11) * ((gridStep t n ^ α)⁻¹ / Real.Gamma (2 - α)) =
        4 / (11 * gridStep t n ^ α * Real.Gamma (2 - α)) := by
      have h1 := hτ_pow.ne'; have h2 := hΓ.ne'; field_simp
    rw [hrew, le_div_iff₀ (by positivity)]; linarith
  exact hC_le.trans_lt (l21Kernel_diag_gt hα0 hα1 ht hn)

private lemma sum_Icc_sub_telescope (E : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (E k - E (k - 1)) = E n - E 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), Nat.add_sub_cancel, ih]; ring

/-- Properties of the nonuniform $L2$-$1_\sigma$ discrete convolution kernels $B_{n-k}^{(n)}$
under adjacent step ratios $r_j \ge 4 / 7$ ($2 \le j \le n$): diagonal upper bound, repaired
local-step lower bound, strict diagonal lower bound, strict monotonicity, and dominant-diagonal
separation $\frac{1 - \alpha}{1 - \alpha / 2} B_0^{(n)} - B_1^{(n)} > 0$. -/
theorem lem_L21_DC {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t)
    {n : ℕ} (hn : 1 ≤ n) (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j) :
    l21Kernel α t n n ≤
        (24 / 11) * ((∫ s in t (n - 1)..t n, rlKernel (1 - α) (t n - s)) / gridStep t n) ∧
      (∀ k, 1 ≤ k → k ≤ n →
        (4 / 11) * ((∫ s in t (k - 1)..t k, rlKernel (1 - α) (t n - s)) / gridStep t k) ≤
          l21Kernel α t n k) ∧
      4 / (11 * Real.Gamma (2 - α) * gridStep t n ^ α) < l21Kernel α t n n ∧
      (∀ k, 2 ≤ k → k ≤ n → l21Kernel α t n (k - 1) < l21Kernel α t n k) ∧
      (2 ≤ n → 0 < ((1 - α) / (1 - α / 2)) * l21Kernel α t n n - l21Kernel α t n (n - 1)) := by
  refine ⟨by simpa only [l1Kernel_eq_integral hα1] using l21Kernel_diag_le hα0 hα1 ht hn hr,
    fun k hk1 hkn ↦ by
      simpa only [l1Kernel_eq_integral hα1] using
        l21Kernel_ge_four_elevenths_l1Kernel hα0 hα1 ht hk1 hkn hr,
    ?_, fun k hk2 hkn ↦ l21Kernel_strictMono hα0 hα1 ht hk2 hkn hr,
    fun hn2 ↦ l21Kernel_first_gt_second hα0 hα1 ht hn2 hr⟩
  have hτ : 0 < gridStep t n := gridStep_pos ht hn
  have hΓ : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpow : gridStep t n ^ α ≠ 0 := (Real.rpow_pos_of_pos hτ α).ne'
  have heq : 4 / (11 * Real.Gamma (2 - α) * gridStep t n ^ α) =
      (4 / 11) * (gridStep t n ^ (-α) / Real.Gamma (2 - α)) := by
    rw [Real.rpow_neg hτ.le]; field_simp
  rw [heq]; exact l21Kernel_diag_gt hα0 hα1 ht hn

/-- **Lemma 4.2 (`lem:L21_DC_positive`, literal 1D statement with threshold $r_*(\alpha) \in
(0.3865, 0.4037)$)**: there exists a mesh-ratio threshold $r_* : \mathbb{R} \to \mathbb{R}$ taking
values in $(0.3865, 0.4037)$ for $\alpha \in (0, 1)$ (concretely $r_*(\alpha) = 4036 / 10000$) such
that whenever $r_k \ge r_*(\alpha)$ for $2 \le k \le n$, the discrete $L2$-$1_\sigma$ Caputo
operator satisfies $\mathcal{G}[\nabla_\tau w^n] \ge 0$, $\mathcal{G}[w^0] = 0$, and
$(\nabla_\tau w^n) \tilde{\mathbb{D}}_\tau^\alpha w^n \ge \mathcal{G}[\nabla_\tau w^n] -
\mathcal{G}[\nabla_\tau w^{n-1}] + \frac{\alpha a_0^{(n)}}{2 - \alpha} (\nabla_\tau w^n)^2$. -/
theorem lem_L21_DC_positive_1D :
    ∃ r_star : ℝ → ℝ,
      (∀ α ∈ Ioo (0 : ℝ) 1, r_star α ∈ Ioo (3865 / 10000 : ℝ) (4037 / 10000 : ℝ)) ∧
        ∀ {α : ℝ}, 0 < α → α < 1 → ∀ {t : ℕ → ℝ}, StrictMono t → ∀ (w : ℕ → ℝ),
          l21EnergyFunctional α t w 0 = 0 ∧
            (∀ n : ℕ, (∀ k, 2 ≤ k → k ≤ n → r_star α ≤ gridRatio t k) →
              0 ≤ l21EnergyFunctional α t w n) ∧
            (∀ {n : ℕ}, 1 ≤ n → (∀ k, 2 ≤ k → k ≤ n → r_star α ≤ gridRatio t k) →
              l21EnergyFunctional α t (fun k ↦ w k - w (k - 1)) n -
                  l21EnergyFunctional α t (fun k ↦ w k - w (k - 1)) (n - 1) +
                  (α * l21CoeffA α t n n / (2 - α)) * (w n - w (n - 1)) ^ 2 ≤
                (w n - w (n - 1)) * l21Caputo α t w n) := by
  refine ⟨fun _ ↦ l21RatioThreshold,
    fun _ _ ↦ ⟨by rw [l21RatioThreshold_def]; norm_num, by rw [l21RatioThreshold_def]; norm_num⟩,
    ?_⟩
  intro α hα0 hα1 t ht w
  refine ⟨l21EnergyFunctional_zero α t w, fun n hr ↦ l21EnergyFunctional_nonneg hα0 hα1 ht w n hr,
    ?_⟩
  intro n hn hr
  exact l21Caputo_mul_diff_ge hα0 hα1 ht w hn hr

/-- Spatial quadrature-weighted discrete $L2$-$1_\sigma$ history energy functional
$\langle \mathcal{G}[v^n], 1 \rangle = h^2 \sum_{p \in \mathbb{Z}_M^2} \mathcal{G}[v^n_p]$. -/
noncomputable def l21GridEnergyFunctional (M : ℕ) [NeZero M] (α h : ℝ) (t : ℕ → ℝ)
    (v : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ) : ℝ :=
  periodicInner M h (fun p ↦ l21EnergyFunctional α t (fun k ↦ v k p) n) (fun _ ↦ 1)

/-- Unfolding identity for `l21GridEnergyFunctional`. -/
lemma l21GridEnergyFunctional_def (M : ℕ) [NeZero M] (α h : ℝ) (t : ℕ → ℝ)
    (v : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    l21GridEnergyFunctional M α h t v n =
      periodicInner M h (fun p ↦ l21EnergyFunctional α t (fun k ↦ v k p) n) (fun _ ↦ 1) :=
  (rfl)

/-- Pointwise sum evaluation for `l21GridEnergyFunctional`. -/
@[simp, grind =] theorem l21GridEnergyFunctional_eq_sum (M : ℕ) [NeZero M] (α h : ℝ)
    (t : ℕ → ℝ) (v : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    l21GridEnergyFunctional M α h t v n =
      h ^ 2 * ∑ p : ZMod M × ZMod M, l21EnergyFunctional α t (fun k ↦ v k p) n := by
  simp [l21GridEnergyFunctional_def, periodicInner_def, dotProduct]

/-- Vanishing at time level `n = 0` for `l21GridEnergyFunctional`. -/
theorem l21GridEnergyFunctional_zero (M : ℕ) [NeZero M] (α h : ℝ)
    (t : ℕ → ℝ) (v : ℕ → ZMod M × ZMod M → ℝ) :
    l21GridEnergyFunctional M α h t v 0 = 0 := by
  simp [l21GridEnergyFunctional_eq_sum]

/-- Nonnegativity of `l21GridEnergyFunctional` under `r_k ≥ l21RatioThreshold` (`2 ≤ k ≤ n`). -/
theorem l21GridEnergyFunctional_nonneg (M : ℕ) [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : ℝ) {t : ℕ → ℝ} (ht : StrictMono t) (v : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    0 ≤ l21GridEnergyFunctional M α h t v n := by
  rw [l21GridEnergyFunctional_eq_sum]
  exact mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦
    l21EnergyFunctional_nonneg hα0 hα1 ht (fun k ↦ v k p) n hr)

/-- Single-step spatial dissipation inequality for the discrete $L2$-$1_\sigma$ Caputo operator on
`ZMod M × ZMod M → ℝ` under $r_k \ge r_* = 4036 / 10000$ ($2 \le k \le n$). -/
theorem lem_L21_DC_positive_2D (M : ℕ) [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : ℝ) {t : ℕ → ℝ} (ht : StrictMono t) (φ : ℕ → ZMod M × ZMod M → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    l21GridEnergyFunctional M α h t (fun k ↦ φ k - φ (k - 1)) n -
        l21GridEnergyFunctional M α h t (fun k ↦ φ k - φ (k - 1)) (n - 1) +
        (α * l21CoeffA α t n n / (2 - α)) * periodicNormSq M h (φ n - φ (n - 1)) ≤
      periodicInner M h (fun p ↦ l21Caputo α t (fun j ↦ φ j p) n) (φ n - φ (n - 1)) := by
  rw [l21GridEnergyFunctional_eq_sum, l21GridEnergyFunctional_eq_sum, periodicNormSq_def,
    periodicInner_def, periodicInner_def]
  simp only [dotProduct, Pi.sub_apply]
  have hsum := Finset.sum_le_sum fun (p : ZMod M × ZMod M) (_ : p ∈ Finset.univ) ↦
    (l21Caputo_mul_diff_ge hα0 hα1 ht (fun j ↦ φ j p) hn hr).trans_eq (mul_comm _ _)
  have hlhs : h ^ 2 * ∑ p : ZMod M × ZMod M,
        (l21EnergyFunctional α t (fun k ↦ φ k p - φ (k - 1) p) n -
          l21EnergyFunctional α t (fun k ↦ φ k p - φ (k - 1) p) (n - 1) +
          (α * l21CoeffA α t n n / (2 - α)) * (φ n p - φ (n - 1) p) ^ 2) =
      h ^ 2 * ∑ p : ZMod M × ZMod M, l21EnergyFunctional α t (fun k ↦ φ k p - φ (k - 1) p) n -
        h ^ 2 * ∑ p : ZMod M × ZMod M,
          l21EnergyFunctional α t (fun k ↦ φ k p - φ (k - 1) p) (n - 1) +
        (α * l21CoeffA α t n n / (2 - α)) *
          (h ^ 2 * ∑ p : ZMod M × ZMod M, (φ n p - φ (n - 1) p) * (φ n p - φ (n - 1) p)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sq]; ring
  rw [← hlhs]; exact mul_le_mul_of_nonneg_left hsum (sq_nonneg h)

/-- Corollary of `lem_L21_DC_positive_2D` under `4 / 7 ≤ gridRatio`. -/
theorem lem_L21_DC_positive_2D_of_four_sevenths (M : ℕ) [NeZero M] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (h : ℝ) {t : ℕ → ℝ} (ht : StrictMono t) (φ : ℕ → ZMod M × ZMod M → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hr : ∀ k, 2 ≤ k → k ≤ n → 4 / 7 ≤ gridRatio t k) :
    l21GridEnergyFunctional M α h t (fun k ↦ φ k - φ (k - 1)) n -
        l21GridEnergyFunctional M α h t (fun k ↦ φ k - φ (k - 1)) (n - 1) +
        (α * l21CoeffA α t n n / (2 - α)) * periodicNormSq M h (φ n - φ (n - 1)) ≤
      periodicInner M h (fun p ↦ l21Caputo α t (fun j ↦ φ j p) n) (φ n - φ (n - 1)) :=
  lem_L21_DC_positive_2D M hα0 hα1 h ht φ hn fun k hk2 hkn ↦
    l21RatioThreshold_le_four_sevenths.trans (hr k hk2 hkn)

/-- Summed 2D positive semidefiniteness of the $L2$-$1_\sigma$ Caputo inner product under
`r_k ≥ l21RatioThreshold` (`2 ≤ k ≤ n`). -/
theorem lem_L21_DC_positive_2D_sum_nonneg (M : ℕ) [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : ℝ) {t : ℕ → ℝ} (ht : StrictMono t) (φ : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n,
      periodicInner M h (fun p ↦ l21Caputo α t (fun j ↦ φ j p) k) (φ k - φ (k - 1)) := by
  have hlow : ∑ k ∈ Finset.Icc 1 n,
        (l21GridEnergyFunctional M α h t (fun j ↦ φ j - φ (j - 1)) k -
          l21GridEnergyFunctional M α h t (fun j ↦ φ j - φ (j - 1)) (k - 1)) ≤
      ∑ k ∈ Finset.Icc 1 n,
        periodicInner M h (fun p ↦ l21Caputo α t (fun j ↦ φ j p) k) (φ k - φ (k - 1)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hstep := lem_L21_DC_positive_2D M hα0 hα1 h ht φ hk.1 fun j hj2 hjk ↦
      hr j hj2 (hjk.trans hk.2)
    have hnn : 0 ≤ (α * l21CoeffA α t k k / (2 - α)) * periodicNormSq M h (φ k - φ (k - 1)) :=
      mul_nonneg (div_nonneg (mul_nonneg hα0.le (l21CoeffA_diag_pos hα0 hα1 ht hk.1).le)
        (by linarith)) (periodicNormSq_nonneg M h _)
    linarith
  rw [sum_Icc_sub_telescope, l21GridEnergyFunctional_zero, sub_zero] at hlow
  exact (l21GridEnergyFunctional_nonneg M hα0 hα1 h ht _ n hr).trans hlow

/-- Summed 2D positive semidefiniteness of the $L2$-$1_\sigma$ Caputo inner product under
`4 / 7 ≤ gridRatio`. -/
theorem lem_L21_DC_positive_2D_sum_nonneg_of_four_sevenths (M : ℕ) [NeZero M] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (h : ℝ) {t : ℕ → ℝ} (ht : StrictMono t)
    (φ : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ)
    (hr : ∀ k, 2 ≤ k → k ≤ n → 4 / 7 ≤ gridRatio t k) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n,
      periodicInner M h (fun p ↦ l21Caputo α t (fun j ↦ φ j p) k) (φ k - φ (k - 1)) :=
  lem_L21_DC_positive_2D_sum_nonneg M hα0 hα1 h ht φ n fun k hk2 hkn ↦
    l21RatioThreshold_le_four_sevenths.trans (hr k hk2 hkn)

end KernelAndDissipation

/-! ### 2. First-Step Nonlinear Predictor Iteration (Theorem 4.3 / Appendix B) -/

section PredictorIteration

private lemma weighted_sub_eq_smul {M : ℕ} (α : ℝ) (ψ φ₀ : ZMod M × ZMod M → ℝ) :
    ((1 - l21Sigma α) • ψ + l21Sigma α • φ₀) - φ₀ = (1 - l21Sigma α) • (ψ - φ₀) := by
  ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma l21Pred_step_iff_map (M : ℕ) [NeZero M] {α h m ε κ : ℝ} {t : ℕ → ℝ}
    (hlam : 0 < l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m)
    (hc : 0 ≤ m * ε ^ 2) (hh : h ≠ 0) (hα2 : α < 2) (f : ℝ → ℝ) (φ₀ u v : ZMod M × ZMod M → ℝ) :
    let w1 := (1 - l21Sigma α) • u + l21Sigma α • φ₀
    let w0 := (1 - l21Sigma α) • v + l21Sigma α • φ₀
    (l21Kernel α t 1 1 • (u - φ₀) =
        m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ w1) +
          (fun p ↦ f (w0 p)) - κ • (w1 - w0))) ↔
      w1 = l21PredIterMap M α h m ε κ t f φ₀ w0 := by
  intro w1 w0
  have h1σ : 1 - l21Sigma α ≠ 0 := by rw [l21Sigma_def]; linarith
  let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
    (l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m) • (1 : Matrix _ _ ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp
      (isUnit_scalar_sub_smul_periodicLaplacian2DMatrix M hlam hc hh)
  have hAw : A *ᵥ w1 = (l21Kernel α t 1 1 / (1 - l21Sigma α)) • φ₀ +
      m • (κ • w0 + fun p ↦ f (w0 p)) ↔ w1 = l21PredIterMap M α h m ε κ t f φ₀ w0 :=
    ⟨fun hEq ↦ by
        rw [l21PredIterMap_def]
        change w1 = A⁻¹ *ᵥ ((l21Kernel α t 1 1 / (1 - l21Sigma α)) • φ₀ +
          m • (κ • w0 + fun p ↦ f (w0 p)))
        rw [← hEq, mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, one_mulVec],
      fun hEq ↦ hEq ▸ scalar_sub_smul_mulVec_l21PredIterMap M hlam hc hh f φ₀ w0⟩
  rw [← hAw]
  have hpt : ∀ p, l21Kernel α t 1 1 * (u p - φ₀ p) =
      (l21Kernel α t 1 1 / (1 - l21Sigma α)) * (w1 p - φ₀ p) := fun p ↦ by
    have hw : w1 p - φ₀ p = (1 - l21Sigma α) * (u p - φ₀ p) := by
      dsimp only [w1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hw]; field_simp [h1σ]
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · ext p; have hp := congrFun hEq p
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hp
    rw [hpt p] at hp; change (A *ᵥ w1) p = _
    simp only [A, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; linarith
  · ext p; have hp := congrFun hEq p; change (A *ᵥ w1) p = _ at hp
    simp only [A, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hp
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; rw [hpt p]; linarith

/-- Equivalence between `IsL21PredIterSeq` (Eq. (4.8)) and iterates of
`l21PredIterMap` on the offset-weighted state `w s = (1 - σ) • ψseq s + σ • φ₀`. -/
theorem isL21PredIterSeq_iff_weightedIterate (M : ℕ) [NeZero M] {α h m ε κ : ℝ} {t : ℕ → ℝ}
    (hlam : 0 < l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m) (hc : 0 ≤ m * ε ^ 2)
    (hh : h ≠ 0) (hα2 : α < 2) (f : ℝ → ℝ) (φ₀ : ZMod M × ZMod M → ℝ)
    (ψseq : ℕ → ZMod M × ZMod M → ℝ) :
    IsL21PredIterSeq M α h m ε κ t f φ₀ ψseq ↔
      ∀ s : ℕ, (1 - l21Sigma α) • ψseq s + l21Sigma α • φ₀ =
        (l21PredIterMap M α h m ε κ t f φ₀)^[s] φ₀ := by
  have h1σ : 1 - l21Sigma α ≠ 0 := by rw [l21Sigma_def]; linarith
  rw [isL21PredIterSeq_iff]
  refine ⟨fun ⟨h0, hstep⟩ s ↦ ?_, fun hiter ↦ ⟨?_, fun s ↦ ?_⟩⟩
  · induction s with
    | zero =>
      simp only [Function.iterate_zero, id_eq, h0]
      ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    | succ s ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact (l21Pred_step_iff_map M hlam hc hh hα2 f φ₀ (ψseq (s + 1)) (ψseq s)).mp (hstep s)
  · have h0 := hiter 0; simp only [Function.iterate_zero, id_eq] at h0
    have hsub : (1 - l21Sigma α) • (ψseq 0 - φ₀) = 0 := by
      rw [← weighted_sub_eq_smul, h0, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left h1σ)
  · exact (l21Pred_step_iff_map M hlam hc hh hα2 f φ₀ _ _).mpr
      (by rw [hiter (s + 1), hiter s, Function.iterate_succ_apply'])

/-- Equivalence between `IsL21PredSolution` (Eq. (4.3)) and being a fixed point of
`l21PredIterMap` at the offset-weighted state `(1 - σ) • ψ + σ • φ₀`. -/
theorem isL21PredSolution_iff_isFixedPt (M : ℕ) [NeZero M] {α h m ε κ : ℝ} {t : ℕ → ℝ}
    (hlam : 0 < l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m) (hc : 0 ≤ m * ε ^ 2)
    (hh : h ≠ 0) (hα2 : α < 2) (f : ℝ → ℝ) (φ₀ ψ : ZMod M × ZMod M → ℝ) :
    IsL21PredSolution M α h m ε t f φ₀ ψ ↔
      Function.IsFixedPt (l21PredIterMap M α h m ε κ t f φ₀)
        ((1 - l21Sigma α) • ψ + l21Sigma α • φ₀) := by
  rw [isL21PredSolution_iff, Function.IsFixedPt]
  have h := l21Pred_step_iff_map M hlam hc hh hα2 f φ₀ ψ ψ
  simp only [sub_self, smul_zero, sub_zero] at h; exact h.trans eq_comm

/-- Unconditional closed-ball invariance of `l21PredIterMap` on `Metric.closedBall 0 β`:
whenever `‖φ₀‖_∞ ≤ β` and `‖v‖_∞ ≤ β`, `‖l21PredIterMap ... v‖_∞ ≤ β` for any `τ₁ > 0`. -/
theorem l21PredIterMap_mem_closedBall (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hκ0 : 0 ≤ κ)
    {f : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    {φ₀ v : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β) (hv : gridSupNorm M v ≤ β) :
    gridSupNorm M (l21PredIterMap M α h m ε κ t f φ₀ v) ≤ β := by
  have h1σ : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hB0_div : 0 < l21Kernel α t 1 1 / (1 - l21Sigma α) :=
    div_pos (l21Kernel_pos hα0 hα1 ht le_rfl le_rfl) h1σ
  have hlam : 0 < l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m := by positivity
  have hc : 0 ≤ m * ε ^ 2 := mul_nonneg hm.le (sq_nonneg ε)
  have hcoerc := mul_gridSupNorm_le_gridSupNorm_sub_smul M hlam.le hc hh
    (l21PredIterMap M α h m ε κ t f φ₀ v)
  rw [scalar_sub_smul_mulVec_l21PredIterMap M hlam hc hh f φ₀ v] at hcoerc
  have hrhs1 : gridSupNorm M ((l21Kernel α t 1 1 / (1 - l21Sigma α)) • φ₀) ≤
      (l21Kernel α t 1 1 / (1 - l21Sigma α)) * β := by
    rw [gridSupNorm_smul, abs_of_pos hB0_div]; exact mul_le_mul_of_nonneg_left hφ₀ hB0_div.le
  have hrhs2 : gridSupNorm M (m • (κ • v + fun p ↦ f (v p))) ≤ m * (κ * β) := by
    rw [gridSupNorm_smul, abs_of_pos hm]
    refine mul_le_mul_of_nonneg_left ((gridSupNorm_le_iff M).mpr fun p ↦ ?_) hm.le
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm] using
      lem_MBP_right hf_neg hf_pos hdiff hκ (abs_le.mp ((abs_le_gridSupNorm M v p).trans hv))
  exact le_of_mul_le_mul_left (by linarith [hcoerc.trans (gridSupNorm_add_le M _ _)]) hlam

/-- First-step MBP invariance for the predictor iteration: under Eq. (4.9), every
iterate `ψseq s` of Eq. (4.8) and its offset-weighted state satisfy
`‖ψseq s‖_∞ ≤ β` and `‖(1 - σ) • ψseq s + σ • φ₀‖_∞ ≤ β`. -/
theorem l21PredIterSeq_mbp (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hκ0 : 0 ≤ κ) {f : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) {φ₀ : ZMod M × ZMod M → ℝ}
    (hφ₀ : gridSupNorm M φ₀ ≤ β)
    (hτ_mbp : gridStep t 1 ≤
      (4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α))) ^ (1 / α))
    {ψseq : ℕ → ZMod M × ZMod M → ℝ} (hseq : IsL21PredIterSeq M α h m ε κ t f φ₀ ψseq) :
    ∀ s : ℕ, gridSupNorm M (ψseq s) ≤ β ∧
      gridSupNorm M ((1 - l21Sigma α) • ψseq s + l21Sigma α • φ₀) ≤ β := by
  have hσ_pos : 0 < l21Sigma α := by rw [l21Sigma_def]; linarith
  have h1σ_pos : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hC_pos : 0 < l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) :=
    mul_pos (mul_pos hσ_pos hm) (by
      have : 0 < 4 * ε ^ 2 / h ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero hh); linarith)
  have hB0_gt := l21Kernel_diag_gt_of_step_le hα0 hα1 hC_pos ht le_rfl
    (by simpa only [mul_assoc] using hτ_mbp)
  have hcfl : 4 * (l21Sigma α * m * ε ^ 2) / h ^ 2 ≤ l21Kernel α t 1 1 - κ * l21Sigma α * m := by
    linarith [show 4 * (l21Sigma α * m * ε ^ 2) / h ^ 2 + κ * l21Sigma α * m =
      l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) by ring]
  have hμ_nn : 0 ≤ l21Kernel α t 1 1 - κ * l21Sigma α * m :=
    le_trans (by positivity : 0 ≤ 4 * (l21Sigma α * m * ε ^ 2) / h ^ 2) hcfl
  have hlam : 0 < l21Kernel α t 1 1 + κ * (1 - l21Sigma α) * m := by
    have := l21Kernel_pos hα0 hα1 ht le_rfl le_rfl
    have : 0 ≤ κ * (1 - l21Sigma α) * m := by positivity
    linarith
  rw [isL21PredIterSeq_iff] at hseq; rcases hseq with ⟨h0, hstep⟩
  intro s; induction s with
  | zero =>
    rw [h0]
    exact ⟨hφ₀, gridSupNorm_convex_combo_le M hσ_pos.le (by rw [l21Sigma_def]; linarith) hφ₀ hφ₀⟩
  | succ s ih =>
    set w0 : ZMod M × ZMod M → ℝ := (1 - l21Sigma α) • ψseq s + l21Sigma α • φ₀
    have hrew : ((l21Kernel α t 1 1 + κ * (1 - l21Sigma α) * m) • (1 : Matrix _ _ ℝ) -
            ((1 - l21Sigma α) * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ ψseq (s + 1) =
          ((l21Kernel α t 1 1 - κ * l21Sigma α * m) • (1 : Matrix _ _ ℝ) +
              (l21Sigma α * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ₀ +
            m • (κ • w0 + fun p ↦ f (w0 p)) := by
      ext p; have hp := congrFun (hstep s) p
      simp only [w0, mulVec_add, mulVec_smul, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith
    have hcoerc := mul_gridSupNorm_le_gridSupNorm_sub_smul M hlam.le
      (by positivity : 0 ≤ (1 - l21Sigma α) * m * ε ^ 2) hh (ψseq (s + 1))
    rw [hrew] at hcoerc
    have hM1 : gridSupNorm M (((l21Kernel α t 1 1 - κ * l21Sigma α * m) • (1 : Matrix _ _ ℝ) +
        (l21Sigma α * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ₀) ≤
        (l21Kernel α t 1 1 - κ * l21Sigma α * m) * β := (gridSupNorm_le_iff M).mpr fun p ↦ by
      have hbd := abs_scalar_add_smul_periodicLaplacian2DMatrix_mulVec_le M
        (by positivity : 0 ≤ l21Sigma α * m * ε ^ 2) hh hcfl φ₀ p
      rw [← gridSupNorm_def] at hbd; exact hbd.trans (mul_le_mul_of_nonneg_left hφ₀ hμ_nn)
    have hreact : gridSupNorm M (m • (κ • w0 + fun p ↦ f (w0 p))) ≤ m * (κ * β) := by
      rw [gridSupNorm_smul, abs_of_pos hm]
      refine mul_le_mul_of_nonneg_left ((gridSupNorm_le_iff M).mpr fun p ↦ ?_) hm.le
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm] using
        lem_MBP_right hf_neg hf_pos hdiff hκ (abs_le.mp ((abs_le_gridSupNorm M w0 p).trans ih.2))
    have hψ : gridSupNorm M (ψseq (s + 1)) ≤ β :=
      le_of_mul_le_mul_left (by linarith [hcoerc.trans (gridSupNorm_add_le M _ _)]) hlam
    exact ⟨hψ, gridSupNorm_convex_combo_le M hσ_pos.le (by rw [l21Sigma_def]; linarith) hψ hφ₀⟩

/-- Lipschitz estimate for `l21PredIterMap` on `Metric.closedBall 0 β` with constant
$L = \frac{2 \kappa m}{B_0^{(1)} / (1 - \varsigma) + \kappa m}$. -/
theorem l21PredIterMap_lipschitz (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hκ0 : 0 ≤ κ)
    {f : ℝ → ℝ} (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (φ₀ : ZMod M × ZMod M → ℝ)
    {u v : ZMod M × ZMod M → ℝ} (hu : gridSupNorm M u ≤ β) (hv : gridSupNorm M v ≤ β) :
    gridSupNorm M (l21PredIterMap M α h m ε κ t f φ₀ u -
        l21PredIterMap M α h m ε κ t f φ₀ v) ≤
      (2 * κ * m / (l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m)) *
        gridSupNorm M (u - v) := by
  have h1σ : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hB0 : 0 < l21Kernel α t 1 1 := l21Kernel_pos hα0 hα1 ht le_rfl le_rfl
  have hlam : 0 < l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m := by positivity
  have hc : 0 ≤ m * ε ^ 2 := mul_nonneg hm.le (sq_nonneg ε)
  have hdiff_sys : ((l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m) • (1 : Matrix _ _ ℝ) -
          (m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ
        (l21PredIterMap M α h m ε κ t f φ₀ u - l21PredIterMap M α h m ε κ t f φ₀ v) =
        m • (κ • (u - v) + fun p ↦ f (u p) - f (v p)) := by
    rw [mulVec_sub, scalar_sub_smul_mulVec_l21PredIterMap M hlam hc hh f φ₀ u,
      scalar_sub_smul_mulVec_l21PredIterMap M hlam hc hh f φ₀ v]
    ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcoerc := mul_gridSupNorm_le_gridSupNorm_sub_smul M hlam.le hc hh
    (l21PredIterMap M α h m ε κ t f φ₀ u - l21PredIterMap M α h m ε κ t f φ₀ v)
  rw [hdiff_sys] at hcoerc
  have hrhs : gridSupNorm M (m • (κ • (u - v) + fun p ↦ f (u p) - f (v p))) ≤
      (2 * κ * m) * gridSupNorm M (u - v) := (gridSupNorm_le_iff M).mpr fun p ↦ by
    have hlip := lem_MBP_right_lipschitz hdiff hκ
      (abs_le.mp ((abs_le_gridSupNorm M u p).trans hu))
      (abs_le.mp ((abs_le_gridSupNorm M v p).trans hv))
    have hpt : |(m • (κ • (u - v) + fun q ↦ f (u q) - f (v q))) p| ≤ 2 * κ * m * |u p - v p| := by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [abs_mul, abs_of_pos hm]
      have htri := abs_add_le (κ * (u p - v p)) (f (u p) - f (v p))
      rw [abs_mul, abs_of_nonneg hκ0] at htri; nlinarith
    exact hpt.trans (mul_le_mul_of_nonneg_left (abs_le_gridSupNorm M (u - v) p) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀' hlam]; exact hcoerc.trans hrhs

/-- Well-posedness, MBP invariance, and convergence of the first-step nonlinear predictor iteration:
under Eq. (4.9) and Eq. (4.10), Eq. (4.3) admits a
unique solution $\hat{\phi}^1$ in the closed ball `‖(1 - σ) ψ + σ φ₀‖_∞ ≤ β`, satisfying
`‖\hat{\phi}^1‖_∞ ≤ β`, and every iterative sequence `ψseq` solving Eq. (4.8)
stays inside `[-β, β]` and converges to $\hat{\phi}^1$ in `gridSupNorm`. -/
theorem lem_L21_iter (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hκ0 : 0 ≤ κ) {f : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) {φ₀ : ZMod M × ZMod M → ℝ}
    (hφ₀ : gridSupNorm M φ₀ ≤ β)
    (hτ_mbp : gridStep t 1 ≤
      (4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α))) ^ (1 / α))
    (hτ_cov : κ = 0 ∨ gridStep t 1 ≤
      (4 / (11 * κ * (1 - l21Sigma α) * m * Real.Gamma (2 - α))) ^ (1 / α)) :
    ∃ φhat₁ : ZMod M × ZMod M → ℝ,
      gridSupNorm M φhat₁ ≤ β ∧
      IsL21PredSolution M α h m ε t f φ₀ φhat₁ ∧
      (∀ ψ : ZMod M × ZMod M → ℝ,
        gridSupNorm M ((1 - l21Sigma α) • ψ + l21Sigma α • φ₀) ≤ β →
        IsL21PredSolution M α h m ε t f φ₀ ψ → ψ = φhat₁) ∧
      (∀ ψseq : ℕ → ZMod M × ZMod M → ℝ,
        IsL21PredIterSeq M α h m ε κ t f φ₀ ψseq →
        (∀ s, gridSupNorm M (ψseq s) ≤ β) ∧ Tendsto ψseq atTop (𝓝 φhat₁) ∧
        Tendsto (fun s ↦ gridSupNorm M (ψseq s - φhat₁)) atTop (𝓝 0)) := by
  have h1σ_pos : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hB0 : 0 < l21Kernel α t 1 1 := l21Kernel_pos hα0 hα1 ht le_rfl le_rfl
  have hlam : 0 < l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m := by positivity
  have hc : 0 ≤ m * ε ^ 2 := mul_nonneg hm.le (sq_nonneg ε)
  have hκ_lt : κ * (1 - l21Sigma α) * m < l21Kernel α t 1 1 := by
    rcases hτ_cov with rfl | hcov
    · simpa using hB0
    · rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
      · simpa using hB0
      · exact l21Kernel_diag_gt_of_step_le hα0 hα1 (by positivity) ht le_rfl
          (by simpa only [mul_assoc] using hcov)
  set L : ℝ := 2 * κ * m / (l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m)
  have hL1 : L < 1 := by
    rw [div_lt_one hlam]
    have : κ * m < l21Kernel α t 1 1 / (1 - l21Sigma α) := (lt_div_iff₀ h1σ_pos).mpr (by linarith)
    linarith
  let C := Metric.closedBall (0 : ZMod M × ZMod M → ℝ) β
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have : CompleteSpace C := hC_closed.completeSpace_coe
  let T := l21PredIterMap M α h m ε κ t f φ₀
  let T_ball : C → C := fun v ↦
    ⟨T v.1, (mem_closedBall_zero_iff_gridSupNorm_le M).mpr
      (l21PredIterMap_mem_closedBall M hα0 hα1 ht hh hm hκ0 hf_neg hf_pos hdiff hκ hφ₀
        ((mem_closedBall_zero_iff_gridSupNorm_le M).mp v.2))⟩
  have hcontr : ContractingWith ⟨L, div_nonneg (by positivity) hlam.le⟩ T_ball := by
    refine ⟨hL1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (T u.1) (T v.1) ≤ L * dist u.1 v.1
    rw [← gridSupNorm_sub_eq_dist, ← gridSupNorm_sub_eq_dist]
    exact l21PredIterMap_lipschitz M hα0 hα1 ht hh hm hκ0 hdiff hκ φ₀
      ((mem_closedBall_zero_iff_gridSupNorm_le M).mp u.2)
      ((mem_closedBall_zero_iff_gridSupNorm_le M).mp v.2)
  let φ₀C : C := ⟨φ₀, (mem_closedBall_zero_iff_gridSupNorm_le M).mpr hφ₀⟩
  have : Nonempty C := ⟨φ₀C⟩
  let wstarC : C := hcontr.fixedPoint T_ball
  have htend_w : Tendsto (fun s ↦ T^[s] φ₀) atTop (𝓝 wstarC.1) := by
    have htC : Tendsto (fun s ↦ (T_ball^[s] φ₀C).1) atTop (𝓝 wstarC.1) :=
      (continuous_subtype_val.tendsto wstarC).comp (hcontr.tendsto_iterate_fixedPoint φ₀C)
    have heq : (fun s ↦ (T_ball^[s] φ₀C).1) = (fun s ↦ T^[s] φ₀) := by
      funext s; induction s with
      | zero => rfl
      | succ s ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg T ih
    rwa [heq] at htC
  let φhat₁ : ZMod M × ZMod M → ℝ := (1 - l21Sigma α)⁻¹ • (wstarC.1 - l21Sigma α • φ₀)
  have hφhat₁_w : (1 - l21Sigma α) • φhat₁ + l21Sigma α • φ₀ = wstarC.1 := by
    ext p; simp only [φhat₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := h1σ_pos.ne'; field_simp; ring
  have hsol : IsL21PredSolution M α h m ε t f φ₀ φhat₁ :=
    (isL21PredSolution_iff_isFixedPt M hlam hc hh (by linarith) f φ₀ φhat₁).mpr
      (hφhat₁_w.symm ▸ congrArg Subtype.val hcontr.fixedPoint_isFixedPt)
  have huniq : ∀ ψ : ZMod M × ZMod M → ℝ,
      gridSupNorm M ((1 - l21Sigma α) • ψ + l21Sigma α • φ₀) ≤ β →
      IsL21PredSolution M α h m ε t f φ₀ ψ → ψ = φhat₁ := by
    intro ψ hψw hψsol
    have hfix := (isL21PredSolution_iff_isFixedPt M hlam hc hh (by linarith) f φ₀ ψ).mp hψsol
    have hweq : (1 - l21Sigma α) • ψ + l21Sigma α • φ₀ = wstarC.1 :=
      congrArg Subtype.val
        (hcontr.fixedPoint_unique (x := ⟨_, (mem_closedBall_zero_iff_gridSupNorm_le M).mpr hψw⟩)
          (Subtype.ext hfix))
    rw [← hφhat₁_w] at hweq
    have hsub : (1 - l21Sigma α) • (ψ - φhat₁) = 0 := by
      ext p; have hp := congrFun hweq p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hp ⊢
      linarith
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left h1σ_pos.ne')
  have hconv_any : ∀ ψseq : ℕ → ZMod M × ZMod M → ℝ,
      IsL21PredIterSeq M α h m ε κ t f φ₀ ψseq →
      (∀ s, gridSupNorm M (ψseq s) ≤ β) ∧ Tendsto ψseq atTop (𝓝 φhat₁) ∧
      Tendsto (fun s ↦ gridSupNorm M (ψseq s - φhat₁)) atTop (𝓝 0) := by
    intro ψseq hseq
    have hiter := (isL21PredIterSeq_iff_weightedIterate M hlam hc hh (by linarith) f φ₀ ψseq).mp
      hseq
    have hψ_eq : ψseq = fun s ↦ (1 - l21Sigma α)⁻¹ • (T^[s] φ₀ - l21Sigma α • φ₀) := by
      funext s; ext p; have hp := congrFun (hiter s) p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      have h1 := h1σ_pos.ne'; field_simp; linarith
    have htend_ψ : Tendsto ψseq atTop (𝓝 φhat₁) :=
      hψ_eq ▸ (htend_w.sub tendsto_const_nhds).const_smul (1 - l21Sigma α)⁻¹
    exact ⟨fun s ↦ (l21PredIterSeq_mbp M hα0 hα1 ht hh hm hε hκ0 hf_neg hf_pos hdiff hκ hφ₀
        hτ_mbp hseq s).1, htend_ψ,
      by simpa only [gridSupNorm_sub_eq_dist] using tendsto_iff_dist_tendsto_zero.mp htend_ψ⟩
  let ψcanon : ℕ → ZMod M × ZMod M → ℝ :=
    fun s ↦ (1 - l21Sigma α)⁻¹ • (T^[s] φ₀ - l21Sigma α • φ₀)
  have hcanon_res := hconv_any ψcanon
    ((isL21PredIterSeq_iff_weightedIterate M hlam hc hh (by linarith) f φ₀ ψcanon).mpr fun s ↦ by
      ext p; simp only [ψcanon, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := h1σ_pos.ne'; field_simp; ring)
  have hφhat₁_mbp : gridSupNorm M φhat₁ ≤ β := (mem_closedBall_zero_iff_gridSupNorm_le M).mp
    (hC_closed.mem_of_tendsto hcanon_res.2.1 (Eventually.of_forall fun s ↦
      (mem_closedBall_zero_iff_gridSupNorm_le M).mpr (hcanon_res.1 s)))
  exact ⟨φhat₁, hφhat₁_mbp, hsol, huniq, hconv_any⟩

/-- Under `IsPotentialMonotone dom f β`, any solution `ψ` of `IsL21PredSolution` whose
offset-weighted state lies in `dom` automatically satisfies `‖(1 - σ) • ψ + σ • φ₀‖_∞ ≤ β`. -/
theorem l21PredSolution_mbp_of_isPotentialMonotone (M : ℕ) [NeZero M] {α h m ε β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) {dom : Set ℝ}
    {f : ℝ → ℝ} (hpot : IsPotentialMonotone dom f β) {φ₀ ψ : ZMod M × ZMod M → ℝ}
    (hφ₀ : gridSupNorm M φ₀ ≤ β) (hdom : ∀ p, ((1 - l21Sigma α) • ψ + l21Sigma α • φ₀) p ∈ dom)
    (hsol : IsL21PredSolution M α h m ε t f φ₀ ψ) :
    gridSupNorm M ((1 - l21Sigma α) • ψ + l21Sigma α • φ₀) ≤ β := by
  set w : ZMod M × ZMod M → ℝ := (1 - l21Sigma α) • ψ + l21Sigma α • φ₀
  have h1σ : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hB0_div : 0 < l21Kernel α t 1 1 / (1 - l21Sigma α) :=
    div_pos (l21Kernel_pos hα0 hα1 ht le_rfl le_rfl) h1σ
  rw [isL21PredSolution_iff] at hsol
  have heq : ∀ p, (l21Kernel α t 1 1 / (1 - l21Sigma α)) * (w p - φ₀ p) =
      m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ w) p + f (w p)) := fun p ↦ by
    have hp := congrFun hsol p
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hp
    have hw : w p - φ₀ p = (1 - l21Sigma α) * (ψ p - φ₀ p) := by
      dsimp only [w]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h1 := h1σ.ne'
    have hc : (l21Kernel α t 1 1 / (1 - l21Sigma α)) * (w p - φ₀ p) =
        l21Kernel α t 1 1 * (ψ p - φ₀ p) := by rw [hw]; field_simp
    rw [hc]; exact hp
  obtain ⟨pmax, _, hpmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨pmin, _, hpmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hupper : w pmax ≤ β := by
    by_contra hgt; push Not at hgt
    have hφ_le : φ₀ pmax ≤ β := (le_abs_self _).trans ((abs_le_gridSupNorm M φ₀ pmax).trans hφ₀)
    rcases pmax with ⟨i, j⟩
    have hlap : (periodicLaplacian2DMatrix M h *ᵥ w) (i, j) ≤ 0 := by
      rw [periodicLaplacian2DMatrix_mulVec]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_pos_of_ne_zero hh).le
      linarith [hpmax (i + 1, j) (Finset.mem_univ _), hpmax (i - 1, j) (Finset.mem_univ _),
        hpmax (i, j + 1) (Finset.mem_univ _), hpmax (i, j - 1) (Finset.mem_univ _)]
    have hlhs := mul_pos hB0_div (by linarith : 0 < w (i, j) - φ₀ (i, j))
    have hneg : ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ w) (i, j) + f (w (i, j)) < 0 := by
      nlinarith [sq_nonneg ε, hpot.neg_of_gt (hdom (i, j)) hgt]
    have hrhs := mul_neg_of_pos_of_neg hm hneg; linarith [heq (i, j)]
  have hlower : -β ≤ w pmin := by
    by_contra hlt; push Not at hlt
    have hφ_ge : -β ≤ φ₀ pmin := (abs_le.mp ((abs_le_gridSupNorm M φ₀ pmin).trans hφ₀)).1
    rcases pmin with ⟨i, j⟩
    have hlap : 0 ≤ (periodicLaplacian2DMatrix M h *ᵥ w) (i, j) := by
      rw [periodicLaplacian2DMatrix_mulVec]
      refine div_nonneg ?_ (sq_pos_of_ne_zero hh).le
      linarith [hpmin (i + 1, j) (Finset.mem_univ _), hpmin (i - 1, j) (Finset.mem_univ _),
        hpmin (i, j + 1) (Finset.mem_univ _), hpmin (i, j - 1) (Finset.mem_univ _)]
    have hlhs := mul_neg_of_pos_of_neg hB0_div (by linarith : w (i, j) - φ₀ (i, j) < 0)
    have hpos : 0 < ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ w) (i, j) + f (w (i, j)) := by
      nlinarith [sq_nonneg ε, hpot.pos_of_lt_neg (hdom (i, j)) hlt]
    have hrhs := mul_pos hm hpos; linarith [heq (i, j)]
  exact (gridSupNorm_le_iff M).mpr fun p ↦ abs_le.mpr
    ⟨hlower.trans (hpmin p (Finset.mem_univ p)), (hpmax p (Finset.mem_univ p)).trans hupper⟩

/-- Global `dom`-valued uniqueness refinement of `lem_L21_iter`: under
`IsPotentialMonotone dom f β`, the nonlinear predictor equation `IsL21PredSolution` admits a unique
solution `φhat₁` among all grid functions `ψ` whose offset-weighted state `(1 - σ) • ψ + σ • φ₀`
takes values in `dom` (without pre-assuming `‖(1 - σ) • ψ + σ • φ₀‖_∞ ≤ β`). -/
theorem lem_L21_iter_dom_unique (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hκ0 : 0 ≤ κ) {dom : Set ℝ} {f : ℝ → ℝ}
    (hpot : IsPotentialMonotone dom f β) (hsub_dom : Icc (-β) β ⊆ dom)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) {φ₀ : ZMod M × ZMod M → ℝ}
    (hφ₀ : gridSupNorm M φ₀ ≤ β)
    (hτ_mbp : gridStep t 1 ≤
      (4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α))) ^ (1 / α))
    (hτ_cov : κ = 0 ∨ gridStep t 1 ≤
      (4 / (11 * κ * (1 - l21Sigma α) * m * Real.Gamma (2 - α))) ^ (1 / α)) :
    ∃! φhat₁ : ZMod M × ZMod M → ℝ,
      (∀ p, ((1 - l21Sigma α) • φhat₁ + l21Sigma α • φ₀) p ∈ dom) ∧
        IsL21PredSolution M α h m ε t f φ₀ φhat₁ := by
  obtain ⟨φhat₁, hmbp, hsol, huniq, _⟩ :=
    lem_L21_iter M hα0 hα1 ht hh hm hε hκ0 hpot.apply_neg_beta.ge hpot.apply_beta.le hdiff hκ
      hφ₀ hτ_mbp hτ_cov
  have hσ0 : 0 ≤ l21Sigma α := by rw [l21Sigma_def]; linarith
  have hσ1 : l21Sigma α ≤ 1 := by rw [l21Sigma_def]; linarith
  have hw_mbp : gridSupNorm M ((1 - l21Sigma α) • φhat₁ + l21Sigma α • φ₀) ≤ β :=
    gridSupNorm_convex_combo_le M hσ0 hσ1 hmbp hφ₀
  have hw_dom : ∀ p, ((1 - l21Sigma α) • φhat₁ + l21Sigma α • φ₀) p ∈ dom := fun p ↦
    hsub_dom (abs_le.mp ((abs_le_gridSupNorm M _ p).trans hw_mbp))
  refine ⟨φhat₁, ⟨hw_dom, hsol⟩, fun ψ ⟨hψ_dom, hψ_sol⟩ ↦ ?_⟩
  exact huniq ψ
    (l21PredSolution_mbp_of_isPotentialMonotone M hα0 hα1 ht hh hm hpot hφ₀ hψ_dom hψ_sol)
    hψ_sol

end PredictorIteration

end Papers.arxiv_2508_19965
