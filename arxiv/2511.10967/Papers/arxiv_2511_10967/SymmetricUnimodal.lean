module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Zhang, James C. Spall,
   "Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm",
   arXiv:2511.10967 (v2), https://arxiv.org/abs/2511.10967v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10967.CovarianceFormula
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Unit-Lag Covariance and Strict Positivity for Symmetric Unimodal Targets

This module formalizes Section 3 Part 2 (`\section{Main results}`, lines 252–363) of
`arXiv:2511.10967v2`:

1. **Lemma 3.3 (`\label{leq 0.5}`, `root.tex:252-273`)**:
   For any probability density $\phi$ on $\mathbb{R}$ that is symmetric and unimodal about $0$
   (`IsProbDensity ϕ` and `IsSymmetricUnimodal0 ϕ`),
   - Pointwise bound `abs_mul_le_half_of_isSymmetricUnimodal0`: $|x|\,\phi(x) \le 1 / 2$ for all
     $x \in \mathbb{R}$.
   - Almost-everywhere strict inequality `ae_abs_mul_lt_half_of_isSymmetricUnimodal0`:
     $|x|\,\phi(x) < 1 / 2$ for Lebesgue-a.e. $x \in \mathbb{R}$, proved by showing that equality
     $|x|\,\phi(x) = 1 / 2$ can occur at most at a single positive point $x_0$ and its reflection
     $-x_0$.
   - Rescaled factor positivity `ae_one_sub_four_mul_pos_of_isSymmetricUnimodal0`:
     $0 < 1 - 4 x\,\phi(2 x)$ for a.e. $x \in (0, \infty)$.
2. **Overlap integral $f(x) := \int_{\mathbb{R}} \min\{\pi(x + y), \pi(y)\}\,\mathrm{d}y$
   (`root.tex:290-324`)**:
   - `overlapIntegral`, evenness `overlapIntegral_neg` (`root.tex:296-304`), symmetric CDF
     reflection `targetCDF_neg_of_isSymmetric0`, and explicit CDF evaluation
     `overlapIntegral_eq_two_mul_one_sub_targetCDF` ($f(x) = 2\,[1 - \Pi(x / 2)]$ for $x \ge 0$,
     `root.tex:318-324`).
3. **Target variance integration-by-parts representation Equation (8) (`\label{variance sym uni}`,
   `root.tex:333-337`)**:
   - `targetMean_eq_zero_of_isSymmetric0` and `targetMean_eq_of_isSymmetricAbout`
   - `targetVar_eq_two_mul_integral_Ioi_of_isSymmetric0`,
     `targetVar_eq_four_mul_integral_Ioi_of_isSymmetric0`, and
     `targetVar_eq_four_mul_integral_Ioi`:
     $$\sigma_\pi^2 = 4 \int_{(0, \infty)} x\,\bigl(1 - \Pi_\mu(x)\bigr)\,\mathrm{d}x.$$
4. **Theorem 3.4 (`\label{sym unimodal}`, Equation (5) `\label{formula sym unimodal}`,
   `root.tex:279-343`)**:
   For any target density $\pi$ (`IsTargetDensity π`, finite second moment) symmetric and unimodal
   about $\mu$ and any symmetric random-walk probability density $\phi$ (`IsProbDensity ϕ`,
   `IsSymmetric0 ϕ`, with no finite-moment requirement on $\phi$):
   - Intermediate representations Equation (6) and Equation (7):
     $$\mathrm{Cov}(X_t, X_{t+1}) =
       \sigma_\pi^2 -
       16 \int_{(0, \infty)} x^2\,\phi(2 x)\,\bigl(1 - \Pi_\mu(x)\bigr)\,\mathrm{d}x.$$
   - Explicit unit-lag covariance representation `mhUnitLagCov_eq_four_mul_integral_Ioi`
     (**Theorem 3.4**):
     $$\mathrm{Cov}(X_t, X_{t+1}) =
       4 \int_{(0, \infty)} x\,\bigl(1 - \Pi_\mu(x)\bigr)\,
         \bigl(1 - 4 x\,\phi(2 x)\bigr)\,\mathrm{d}x.$$
5. **Theorem 3.5 (`\label{main theorem}`, `root.tex:347-358`)**:
   - `sq_mul_one_sub_centeredTargetCDF_le_two_ninths_targetVar`: sharp Gauss-type unimodal tail
     bound $y^2\,(1 - \Pi_\mu(y)) \le \frac{2}{9}\sigma_\pi^2$ for all $y \ge 0$.
   - `one_ninth_targetVar_le_mhUnitLagCov_of_isSymmetric0` and
     `mhUnitLagCov_pos_of_isSymmetric0`: exact literal **Theorem 3.5** without assuming proposal
     unimodality — for any symmetric random-walk probability density $\phi$ (`IsProbDensity ϕ`,
     `IsSymmetric0 ϕ`) and non-degenerate symmetric unimodal target $\pi$,
     $\mathrm{Cov}(X_t, X_{t+1}) \ge \frac{1}{9}\sigma_\pi^2 > 0$.
   - `mhUnitLagCov_pos_of_isSymmetricUnimodal`: the paper's proof of strict positivity via
     Lemma 3.3 and Theorem 3.4 for symmetric unimodal proposals (`IsProbDensity ϕ`,
     `IsSymmetricUnimodal0 ϕ`).

## Main declarations

* `Papers.arxiv_2511_10967.abs_mul_le_half_of_isSymmetricUnimodal0`
* `Papers.arxiv_2511_10967.ae_abs_mul_lt_half_of_isSymmetricUnimodal0`
* `Papers.arxiv_2511_10967.ae_one_sub_four_mul_pos_of_isSymmetricUnimodal0`
* `Papers.arxiv_2511_10967.overlapIntegral`,
  `Papers.arxiv_2511_10967.overlapIntegral_neg`,
  `Papers.arxiv_2511_10967.overlapIntegral_eq_two_mul_one_sub_targetCDF`
* `Papers.arxiv_2511_10967.targetMean_eq_zero_of_isSymmetric0`,
  `Papers.arxiv_2511_10967.targetMean_eq_of_isSymmetricAbout`
* `Papers.arxiv_2511_10967.targetVar_eq_four_mul_integral_Ioi_of_isSymmetric0`,
  `Papers.arxiv_2511_10967.targetVar_eq_four_mul_integral_Ioi`
* `Papers.arxiv_2511_10967.mhUnitLagCov_eq_sub_sixteen_mul_integral_Ioi`,
  `Papers.arxiv_2511_10967.mhUnitLagCov_eq_four_mul_integral_Ioi`
* `Papers.arxiv_2511_10967.sq_mul_one_sub_centeredTargetCDF_le_two_ninths_targetVar`,
  `Papers.arxiv_2511_10967.one_ninth_targetVar_le_mhUnitLagCov_of_isSymmetric0`,
  `Papers.arxiv_2511_10967.mhUnitLagCov_pos_of_isSymmetric0`,
  `Papers.arxiv_2511_10967.mhUnitLagCov_pos_of_isSymmetricUnimodal`
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2511_10967

/-! ### Lemma 3.3: Pointwise and almost-everywhere tail bound for symmetric unimodal densities -/

/-- Helper: on $[-x, x]$ with $x \ge 0$, a symmetric unimodal probability density $\phi$ satisfies
$2 x\,\phi(x) \le \int_{[-x, x]} \phi(t)\,\mathrm{d}t$. -/
private theorem two_mul_le_setIntegral_Icc_of_isSymmetricUnimodal0 {ϕ : ℝ → ℝ}
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetricUnimodal0 ϕ) {x : ℝ} (hx : 0 ≤ x) :
    2 * x * ϕ x ≤ ∫ t in Icc (-x) x, ϕ t := by
  have hconst : (∫ _ in Icc (-x) x, ϕ x) = 2 * x * ϕ x := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [← hconst]
  refine setIntegral_mono_on
    (integrableOn_const (s := Icc (-x) x) (hs := measure_Icc_lt_top.ne))
    hϕ.integrable.integrableOn measurableSet_Icc fun t ht ↦ ?_
  have habs : |t| ≤ |x| := by
    rw [abs_of_nonneg hx, abs_le]
    exact ⟨ht.1, ht.2⟩
  exact hsym.le_of_abs_le habs

/-- Helper: for $0 \le x_1 \le x_2$, a symmetric unimodal probability density $\phi$ satisfies
$2 x_1\,\phi(x_1) + (x_2 - x_1)\,\phi(x_2) \le 1$. -/
private theorem two_mul_add_sub_mul_le_one_of_isSymmetricUnimodal0 {ϕ : ℝ → ℝ}
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetricUnimodal0 ϕ) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) :
    2 * x₁ * ϕ x₁ + (x₂ - x₁) * ϕ x₂ ≤ 1 := by
  have h1 : 2 * x₁ * ϕ x₁ ≤ ∫ t in Icc (-x₁) x₁, ϕ t :=
    two_mul_le_setIntegral_Icc_of_isSymmetricUnimodal0 hϕ hsym hx₁
  have h2 : (x₂ - x₁) * ϕ x₂ ≤ ∫ t in Ioc x₁ x₂, ϕ t := by
    have hconst : (∫ _ in Ioc x₁ x₂, ϕ x₂) = (x₂ - x₁) * ϕ x₂ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx₁₂]
    rw [← hconst]
    refine setIntegral_mono_on
      (integrableOn_const (s := Ioc x₁ x₂) (hs := measure_Ioc_lt_top.ne))
      hϕ.integrable.integrableOn measurableSet_Ioc fun t ht ↦ ?_
    have hx₂ : 0 ≤ x₂ := hx₁.trans hx₁₂
    have ht0 : 0 ≤ t := hx₁.trans (le_of_lt ht.1)
    have habs : |t| ≤ |x₂| := by
      rw [abs_of_nonneg ht0, abs_of_nonneg hx₂]
      exact ht.2
    exact hsym.le_of_abs_le habs
  have hdisj : Disjoint (Icc (-x₁) x₁) (Ioc x₁ x₂) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
  have hunion :
      (∫ t in Icc (-x₁) x₁, ϕ t) + (∫ t in Ioc x₁ x₂, ϕ t) =
        ∫ t in Icc (-x₁) x₁ ∪ Ioc x₁ x₂, ϕ t :=
    (setIntegral_union hdisj measurableSet_Ioc hϕ.integrable.integrableOn
      hϕ.integrable.integrableOn).symm
  have hle_one : (∫ t in Icc (-x₁) x₁ ∪ Ioc x₁ x₂, ϕ t) ≤ 1 := by
    rw [← hϕ.integral_eq_one]
    exact setIntegral_le_integral hϕ.integrable (ae_of_all _ hϕ.nonneg)
  linarith

/-- Pointwise bound in **Lemma 3.3 (`\label{leq 0.5}`, `root.tex:252-273`)**:
for any probability density $\phi$ on $\mathbb{R}$ that is symmetric and unimodal about $0$,
$|x|\,\phi(x) \le 1 / 2$ for every $x \in \mathbb{R}$. -/
theorem abs_mul_le_half_of_isSymmetricUnimodal0 {ϕ : ℝ → ℝ}
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetricUnimodal0 ϕ) (x : ℝ) :
    |x| * ϕ x ≤ 1 / 2 := by
  have hle :=
    two_mul_add_sub_mul_le_one_of_isSymmetricUnimodal0 hϕ hsym (abs_nonneg x) (le_refl |x|)
  rw [sub_self, zero_mul, add_zero, hsym.symm.abs_eq x] at hle
  linarith

/-- Helper: there is at most one positive $x > 0$ at which $x\,\phi(x) \ge 1 / 2$
(`root.tex:270-272`). -/
private theorem subsingleton_pos_ge_half_of_isSymmetricUnimodal0 {ϕ : ℝ → ℝ}
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetricUnimodal0 ϕ) :
    {x : ℝ | 0 < x ∧ 1 / 2 ≤ x * ϕ x}.Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  have hnot_lt : ∀ {u v : ℝ}, u ∈ {x : ℝ | 0 < x ∧ 1 / 2 ≤ x * ϕ x} →
      v ∈ {x : ℝ | 0 < x ∧ 1 / 2 ≤ x * ϕ x} → ¬(u < v) := by
    rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ huv
    have hsum :=
      two_mul_add_sub_mul_le_one_of_isSymmetricUnimodal0 hϕ hsym (le_of_lt hu1) (le_of_lt huv)
    have hϕv_pos : 0 < ϕ v := by
      by_contra hle
      push Not at hle
      have : v * ϕ v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv1) hle
      linarith
    have hpos : 0 < (v - u) * ϕ v := mul_pos (sub_pos.mpr huv) hϕv_pos
    linarith
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact False.elim (hnot_lt hx₁ hx₂ hlt)
  · rfl
  · exact False.elim (hnot_lt hx₂ hx₁ hgt)

/-- **Lemma 3.3 (`\label{leq 0.5}`, `root.tex:252-273`)**:
Let $\phi$ be any probability density on $\mathbb{R}$ that is symmetric and unimodal about $0$.
Then $|x|\,\phi(x) < 1 / 2$ almost everywhere with respect to Lebesgue measure. -/
theorem ae_abs_mul_lt_half_of_isSymmetricUnimodal0 {ϕ : ℝ → ℝ}
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetricUnimodal0 ϕ) :
    ∀ᵐ x : ℝ ∂volume, |x| * ϕ x < 1 / 2 := by
  rw [eventually_iff, mem_ae_iff]
  let Spos : Set ℝ := {x : ℝ | 0 < x ∧ 1 / 2 ≤ x * ϕ x}
  let Sneg : Set ℝ := (fun x : ℝ ↦ -x) '' Spos
  have hsubPos : Spos.Subsingleton := subsingleton_pos_ge_half_of_isSymmetricUnimodal0 hϕ hsym
  have hsubNeg : Sneg.Subsingleton := hsubPos.image _
  have hsym0 := hsym.symm
  rw [isSymmetric0_iff] at hsym0
  have hsub : {x : ℝ | |x| * ϕ x < 1 / 2}ᶜ ⊆ Spos ∪ Sneg := by
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hx
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · right
      refine ⟨-x, ⟨neg_pos.mpr hneg, ?_⟩, neg_neg x⟩
      have habs : |x| = -x := abs_of_neg hneg
      rw [hsym0 x, ← habs]
      exact hx
    · exfalso
      rw [abs_zero, zero_mul] at hx
      linarith
    · left
      refine ⟨hpos, ?_⟩
      rwa [abs_of_pos hpos] at hx
  exact measure_mono_null hsub
    ((hsubPos.countable.union hsubNeg.countable).measure_zero volume)

/-- Rescaled positive-half-line consequence of **Lemma 3.3** used in **Theorem 3.5**
(`root.tex:352-356`): for a symmetric unimodal probability density $\phi$,
$1 - 4 x\,\phi(2 x) \ge 0$ for all $x \ge 0$ and $0 < 1 - 4 x\,\phi(2 x)$ for a.e.
$x \in (0, \infty)$. -/
theorem one_sub_four_mul_nonneg_of_isSymmetricUnimodal0 {ϕ : ℝ → ℝ}
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetricUnimodal0 ϕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - 4 * x * ϕ (2 * x) := by
  have h := abs_mul_le_half_of_isSymmetricUnimodal0 hϕ hsym (2 * x)
  have hx2 : 0 ≤ 2 * x := by linarith
  rw [abs_of_nonneg hx2] at h
  linarith

/-- Almost-everywhere strict positivity $0 < 1 - 4 x\,\phi(2 x)$ on $(0, \infty)$ from
**Lemma 3.3** (`root.tex:252-273, 352-356`). -/
theorem ae_one_sub_four_mul_pos_of_isSymmetricUnimodal0 {ϕ : ℝ → ℝ}
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetricUnimodal0 ϕ) :
    ∀ᵐ x : ℝ ∂(volume.restrict (Ioi 0)), 0 < 1 - 4 * x * ϕ (2 * x) := by
  rw [ae_restrict_iff' measurableSet_Ioi, eventually_iff, mem_ae_iff]
  let S : Set ℝ := {x : ℝ | 0 < x ∧ 1 - 4 * x * ϕ (2 * x) ≤ 0}
  have hsubS : S.Subsingleton := by
    rintro x₁ ⟨hx₁_pos, hx₁_le⟩ x₂ ⟨hx₂_pos, hx₂_le⟩
    have hSpos := subsingleton_pos_ge_half_of_isSymmetricUnimodal0 hϕ hsym
    have h1 : 2 * x₁ ∈ {z : ℝ | 0 < z ∧ 1 / 2 ≤ z * ϕ z} :=
      ⟨by linarith, by linarith⟩
    have h2 : 2 * x₂ ∈ {z : ℝ | 0 < z ∧ 1 / 2 ≤ z * ϕ z} :=
      ⟨by linarith, by linarith⟩
    have heq := hSpos h1 h2
    linarith
  have hinc : {x : ℝ | x ∈ Ioi (0 : ℝ) → 0 < 1 - 4 * x * ϕ (2 * x)}ᶜ ⊆ S := by
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, mem_Ioi, not_imp, not_lt] at hx
    exact hx
  exact measure_mono_null hinc (hsubS.countable.measure_zero volume)

/-! ### Overlap integral $f(x) = \int \min\{\pi(x + y), \pi(y)\}\,\mathrm{d}y$ -/

/-- Overlap integral $f(x) := \int_{\mathbb{R}} \min\{\pi(x + y), \pi(y)\}\,\mathrm{d}y$ from the
proof of Theorem 3.4 (`root.tex:290-293`). -/
def overlapIntegral (π : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, min (π (x + y)) (π y)

/-- Definitional formula for `overlapIntegral`. -/
theorem overlapIntegral_def (π : ℝ → ℝ) :
    overlapIntegral π = fun x : ℝ ↦ ∫ y : ℝ, min (π (x + y)) (π y) := by rfl

/-- Pointwise evaluation of `overlapIntegral`. -/
@[simp, grind =]
theorem overlapIntegral_apply (π : ℝ → ℝ) (x : ℝ) :
    overlapIntegral π x = ∫ y : ℝ, min (π (x + y)) (π y) := by rfl

/-- Integrability of the overlap integrand $y \mapsto \min\{\pi(x + y), \pi(y)\}$ for a
probability density $\pi$. -/
theorem IsProbDensity.integrable_min_add {π : ℝ → ℝ} (hπ : IsProbDensity π) (x : ℝ) :
    Integrable (fun y : ℝ ↦ min (π (x + y)) (π y)) volume := by
  refine hπ.integrable.mono'
    (((hπ.measurable.comp (measurable_const.add measurable_id)).min hπ.measurable)
      |>.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  have h0 : 0 ≤ min (π (x + y)) (π y) := le_min (hπ.nonneg (x + y)) (hπ.nonneg y)
  rw [Real.norm_of_nonneg h0]
  exact min_le_right _ _

/-- For a probability density $\pi$, $0 \le \mathrm{overlapIntegral}(\pi, x) \le 1$. -/
theorem overlapIntegral_nonneg {π : ℝ → ℝ} (hπ : IsProbDensity π) (x : ℝ) :
    0 ≤ overlapIntegral π x := by
  rw [overlapIntegral_apply]
  exact integral_nonneg fun y ↦ le_min (hπ.nonneg (x + y)) (hπ.nonneg y)

/-- Upper bound $\mathrm{overlapIntegral}(\pi, x) \le 1$ for a probability density $\pi$. -/
theorem overlapIntegral_le_one {π : ℝ → ℝ} (hπ : IsProbDensity π) (x : ℝ) :
    overlapIntegral π x ≤ 1 := by
  rw [overlapIntegral_apply, ← hπ.integral_eq_one]
  exact integral_mono (hπ.integrable_min_add x) hπ.integrable fun y ↦ min_le_right _ _

/-- Evenness of the overlap integral $f(-x) = f(x)$ when $\pi$ is symmetric about $0$
(`root.tex:295-304`). -/
theorem overlapIntegral_neg {π : ℝ → ℝ} (hπ : IsSymmetric0 π) (x : ℝ) :
    overlapIntegral π (-x) = overlapIntegral π x := by
  rw [isSymmetric0_iff] at hπ
  rw [overlapIntegral_apply, overlapIntegral_apply,
    ← integral_neg_eq_self (fun y : ℝ ↦ min (π (-x + y)) (π y)) volume]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp
  have h1 : -x + -y = -(x + y) := by ring
  rw [h1, hπ (x + y), hπ y]

/-- Reflection identity $\Pi(-x) = 1 - \Pi(x)$ for the CDF of a probability density $\pi$ that is
symmetric about $0$ (`root.tex:322-323`). -/
theorem targetCDF_neg_of_isSymmetric0 {π : ℝ → ℝ}
    (hπ : IsProbDensity π) (hsym : IsSymmetric0 π) (x : ℝ) :
    targetCDF π (-x) = 1 - targetCDF π x := by
  rw [isSymmetric0_iff] at hsym
  rw [one_sub_targetCDF_eq_integral_Ioi hπ x, targetCDF_apply,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self (fun t : ℝ ↦ (Iic (-x)).indicator π t) volume]
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ x := by
    rw [eventually_iff, mem_ae_iff]
    simp
  refine integral_congr_ae ?_
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have h1 : ¬(-t ≤ -x) := by linarith
    have h2 : ¬(x < t) := by linarith
    simp [h1, h2]
  · have h1 : -t ≤ -x := by linarith
    have h2 : x < t := hgt
    simp [h1, h2, hsym t]

/-- Explicit evaluation of the overlap integral for a symmetric unimodal density about $0$ and
$x \ge 0$ (`root.tex:318-324`):
$$f(x) = \int_{\mathbb{R}} \min\{\pi(x + y), \pi(y)\}\,\mathrm{d}y =
  2\,\bigl(1 - \Pi(x / 2)\bigr).$$ -/
theorem overlapIntegral_eq_two_mul_one_sub_targetCDF {π : ℝ → ℝ}
    (hπ : IsProbDensity π) (hsym : IsSymmetricUnimodal0 π) {x : ℝ} (hx : 0 ≤ x) :
    overlapIntegral π x = 2 * (1 - targetCDF π (x / 2)) := by
  rw [overlapIntegral_apply]
  have hsplit :=
    (integral_add_compl (s := Iic (-x / 2)) measurableSet_Iic (hπ.integrable_min_add x)).symm
  rw [compl_Iic] at hsplit
  rw [hsplit]
  have hleft :
      (∫ y in Iic (-x / 2), min (π (x + y)) (π y)) = targetCDF π (-(x / 2)) := by
    have hneg_div : -x / 2 = -(x / 2) := by ring
    rw [hneg_div, targetCDF_apply]
    refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ min_eq_right ?_
    simp only [mem_Iic] at hy
    have habs : |x + y| ≤ |y| := by
      have hy0 : y ≤ 0 := by linarith
      rw [abs_of_nonpos hy0, abs_le]
      constructor <;> linarith
    exact hsym.le_of_abs_le habs
  have hright :
      (∫ y in Ioi (-x / 2), min (π (x + y)) (π y)) = 1 - targetCDF π (x / 2) := by
    have hcongr :
        (∫ y in Ioi (-x / 2), min (π (x + y)) (π y)) = ∫ y in Ioi (-x / 2), π (x + y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ min_eq_left ?_
      simp only [mem_Ioi] at hy
      have habs : |y| ≤ |x + y| := by
        have hxy0 : 0 ≤ x + y := by linarith
        rw [abs_of_nonneg hxy0, abs_le]
        constructor <;> linarith
      exact hsym.le_of_abs_le habs
    rw [hcongr, ← integral_indicator measurableSet_Ioi]
    have hind :
        (fun y : ℝ ↦ (Ioi (-x / 2)).indicator (fun t : ℝ ↦ π (x + t)) y) =
          fun y : ℝ ↦ (Ioi (x / 2)).indicator π (x + y) := by
      ext y
      by_cases hy : -x / 2 < y
      · have hxy : x / 2 < x + y := by linarith
        simp [hy, hxy]
      · have hxy : ¬(x / 2 < x + y) := by linarith
        simp [hy, hxy]
    rw [hind, integral_add_left_eq_self (μ := volume) (fun u : ℝ ↦ (Ioi (x / 2)).indicator π u) x,
      integral_indicator measurableSet_Ioi, ← one_sub_targetCDF_eq_integral_Ioi hπ (x / 2)]
  rw [hleft, hright, targetCDF_neg_of_isSymmetric0 hπ hsym.symm (x / 2)]
  ring

/-! ### Target mean and Equation (8): Variance integration-by-parts formula -/

/-- If a density $\pi$ is symmetric about $0$, then its mean is $0$. -/
theorem targetMean_eq_zero_of_isSymmetric0 {π : ℝ → ℝ}
    (hsym : IsSymmetric0 π) :
    targetMean π = 0 := by
  rw [isSymmetric0_iff] at hsym
  have hneg := integral_neg_eq_self (fun x : ℝ ↦ x * π x) volume
  have heq : (fun x : ℝ ↦ -x * π (-x)) = fun x : ℝ ↦ -(x * π x) := by
    ext x; rw [hsym x]; ring
  rw [heq, integral_neg, ← targetMean_def] at hneg
  linarith

/-- If a target density $\pi$ is symmetric about $\mu$, then its mean equals $\mu$. -/
theorem targetMean_eq_of_isSymmetricAbout {π : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hsym : IsSymmetricAbout π μ) :
    targetMean π = μ := by
  have h0 :=
    targetMean_eq_zero_of_isSymmetric0 hsym.isSymmetric0_shiftedTarget_neg
  rw [targetMean_shiftedTarget hπ (-μ)] at h0
  linarith

/-- Helper: for any integrable function $g : \mathbb{R} \to \mathbb{R}$ satisfying $g(-x) = g(x)$
and $g(0) = 0$, $\int_{\mathbb{R}} g(x)\,\mathrm{d}x = 2 \int_{(0, \infty)} g(x)\,\mathrm{d}x$. -/
private theorem integral_eq_two_mul_setIntegral_Ioi_of_even {g : ℝ → ℝ}
    (hg : Integrable g volume) (heven : ∀ x : ℝ, g (-x) = g x) (h0 : g 0 = 0) :
    (∫ x : ℝ, g x) = 2 * ∫ x in Ioi 0, g x := by
  have hsplit := (integral_add_compl (s := Iic 0) measurableSet_Iic hg).symm
  rw [compl_Iic] at hsplit
  rw [hsplit]
  have hleft : (∫ x in Iic 0, g x) = ∫ x in Ioi 0, g x := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (fun x : ℝ ↦ (Iic 0).indicator g x) volume]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have h1 : ¬(-x ≤ (0 : ℝ)) := by linarith
      have h2 : ¬((0 : ℝ) < x) := by linarith
      simp [h1, h2]
    · simp [h0]
    · have h1 : -x ≤ (0 : ℝ) := by linarith
      have h2 : (0 : ℝ) < x := hpos
      simp [h1, h2, heven x]
  rw [hleft]
  ring

/-- First equality in **Equation (8) (`\label{variance sym uni}`, `root.tex:335`)**:
for a target density $\pi$ symmetric about $0$,
$$\sigma_\pi^2 = 2 \int_{(0, \infty)} x^2\,\pi(x)\,\mathrm{d}x.$$ -/
theorem targetVar_eq_two_mul_integral_Ioi_of_isSymmetric0 {π : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hsym : IsSymmetric0 π) :
    targetVar π = 2 * ∫ x in Ioi 0, x ^ 2 * π x := by
  rw [targetVar_eq_second_moment_sub_sq hπ, targetMean_eq_zero_of_isSymmetric0 hsym]
  rw [isSymmetric0_iff] at hsym
  have h0 : (0 : ℝ) ^ 2 = 0 := by ring
  rw [h0, sub_zero]
  exact integral_eq_two_mul_setIntegral_Ioi_of_even hπ.integrable_mul_sq
    (fun x ↦ by rw [hsym x]; ring) (by ring)

/-- Helper: for $t > 0$, $\int_{(0, t)} 2 x\,\mathrm{d}x = t^2$, proved directly from translation
and reflection symmetry $x \mapsto t - x$ on $(0, t)$. -/
private theorem setIntegral_two_mul_id_Ioo {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioo 0 t, 2 * x) = t ^ 2 := by
  let g : ℝ → ℝ := (Ioo 0 t).indicator id
  have hg_int : Integrable g volume := by
    refine ((integrableOn_const (s := Ioo 0 t) (C := t)
      (hs := measure_Ioo_lt_top.ne)).integrable_indicator
      measurableSet_Ioo).mono'
      (measurable_id.indicator measurableSet_Ioo).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ioo 0 t
    · simp only [g, indicator_of_mem hx, id_eq,
        Real.norm_of_nonneg (le_of_lt hx.1), le_of_lt hx.2]
    · simp [g, hx]
  have hrefl : (∫ x : ℝ, g (t - x)) = ∫ x : ℝ, g x :=
    integral_sub_left_eq_self g volume t
  have hsum : (fun x : ℝ ↦ g (t - x) + g x) = (Ioo 0 t).indicator (fun _ ↦ t) := by
    ext x
    by_cases hx : x ∈ Ioo 0 t
    · have htx : t - x ∈ Ioo 0 t := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp [g, hx, htx]
    · have htx : t - x ∉ Ioo 0 t := by
        intro h
        exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [g, hx, htx]
  have h2 : (∫ x in Ioo 0 t, 2 * x) = (∫ x : ℝ, g (t - x)) + ∫ x : ℝ, g x := by
    rw [hrefl, ← integral_add hg_int hg_int, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ioo 0 t <;> simp [g, hx, two_mul]
  rw [h2, ← integral_add (hg_int.comp_sub_left t) hg_int, hsum,
    integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le (le_of_lt ht)]
  ring

/-- Integrability of $x \mapsto x\,\bigl(1 - \mathrm{targetCDF}(\pi, x)\bigr)$ on $(0, \infty)$
for any `IsTargetDensity π`, together with the Tonelli/integration-by-parts identity
$\int_{(0, \infty)} t^2\,\pi(t)\,\mathrm{d}t =
2 \int_{(0, \infty)} x\,\bigl(1 - \mathrm{targetCDF}(\pi, x)\bigr)\,\mathrm{d}x$. -/
theorem integral_Ioi_sq_mul_eq_two_mul_integral_Ioi_one_sub_targetCDF {π : ℝ → ℝ}
    (hπ : IsTargetDensity π) :
    IntegrableOn (fun x : ℝ ↦ x * (1 - targetCDF π x)) (Ioi 0) volume ∧
      (∫ t in Ioi 0, t ^ 2 * π t) =
        2 * ∫ x in Ioi 0, x * (1 - targetCDF π x) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  let F : ℝ × ℝ → ℝ := S.indicator (fun p ↦ 2 * p.2 * π p.1)
  have hF_meas : Measurable F :=
    (((measurable_const.mul measurable_snd).mul (hπ.measurable.comp measurable_fst)).indicator hS)
  have hF_nonneg : ∀ p : ℝ × ℝ, 0 ≤ F p := by
    intro p
    by_cases hp : p ∈ S
    · simp only [F, indicator_of_mem hp]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hp.1)) (hπ.nonneg p.1)
    · simp [F, hp]
  have hslice_t : ∀ t : ℝ,
      Integrable (fun x : ℝ ↦ F (t, x)) volume ∧
        (∫ x : ℝ, F (t, x)) = (Ioi 0).indicator (fun u : ℝ ↦ u ^ 2 * π u) t := by
    intro t
    by_cases ht : 0 < t
    · have heq : (fun x : ℝ ↦ F (t, x)) =
          (Ioo 0 t).indicator (fun x : ℝ ↦ π t * (2 * x)) := by
        ext x
        by_cases hx : x ∈ Ioo 0 t
        · have hp : (t, x) ∈ S := ⟨hx.1, hx.2⟩
          simp only [F, indicator_of_mem hp, indicator_of_mem hx]
          ring
        · have hp : (t, x) ∉ S := hx
          simp [F, hp, hx]
      rw [heq]
      have hint_x : Integrable ((Ioo 0 t).indicator (fun x : ℝ ↦ 2 * x)) volume := by
        refine ((integrableOn_const (s := Ioo 0 t) (C := 2 * t)
          (hs := measure_Ioo_lt_top.ne)).integrable_indicator
          measurableSet_Ioo).mono'
          ((measurable_const.mul measurable_id).indicator measurableSet_Ioo).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ Ioo 0 t
        · simp only [indicator_of_mem hx]
          rw [Real.norm_of_nonneg (by linarith [hx.1])]
          linarith [hx.2]
        · simp [hx]
      have hint_tx : Integrable ((Ioo 0 t).indicator (fun x : ℝ ↦ π t * (2 * x))) volume := by
        refine (hint_x.const_mul (π t)).congr (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ Ioo 0 t <;> simp [hx]
      refine ⟨hint_tx, ?_⟩
      rw [integral_indicator measurableSet_Ioo, integral_const_mul,
        setIntegral_two_mul_id_Ioo ht, indicator_of_mem (mem_Ioi.mpr ht)]
      ring
    · have heq : (fun x : ℝ ↦ F (t, x)) = 0 := by
        ext x
        have hp : (t, x) ∉ S := fun h ↦ ht (lt_trans h.1 h.2)
        simp [F, hp]
      rw [heq]
      have ht_not : t ∉ Ioi (0 : ℝ) := ht
      simp [integrable_zero, ht_not]
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t ↦ (hslice_t t).1, ?_⟩
    have hnorm : (fun t : ℝ ↦ ∫ x : ℝ, ‖F (t, x)‖) =
        (Ioi 0).indicator (fun u : ℝ ↦ u ^ 2 * π u) := by
      ext t
      have hpos : (fun x : ℝ ↦ ‖F (t, x)‖) = fun x : ℝ ↦ F (t, x) := by
        ext x
        exact Real.norm_of_nonneg (hF_nonneg (t, x))
      rw [hpos, (hslice_t t).2]
    rw [hnorm]
    exact hπ.integrable_mul_sq.integrableOn.integrable_indicator measurableSet_Ioi
  have hslice_x : ∀ x : ℝ,
      (∫ t : ℝ, F (t, x)) =
        (Ioi 0).indicator (fun u : ℝ ↦ 2 * (u * (1 - targetCDF π u))) x := by
    intro x
    by_cases hx : 0 < x
    · have heq : (fun t : ℝ ↦ F (t, x)) =
          (Ioi x).indicator (fun t : ℝ ↦ 2 * x * π t) := by
        ext t
        by_cases ht : x < t
        · have hp : (t, x) ∈ S := ⟨hx, ht⟩
          simp [F, hp, ht]
        · have hp : (t, x) ∉ S := fun h ↦ ht h.2
          simp [F, hp, ht]
      rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
        ← one_sub_targetCDF_eq_integral_Ioi hπ.toIsProbDensity x,
        indicator_of_mem (mem_Ioi.mpr hx)]
      ring
    · have heq : (fun t : ℝ ↦ F (t, x)) = 0 := by
        ext t
        have hp : (t, x) ∉ S := fun h ↦ hx h.1
        simp [F, hp]
      have hx_not : x ∉ Ioi (0 : ℝ) := hx
      simp [heq, hx_not]
  have hint_x_ind :
      Integrable ((Ioi 0).indicator (fun u : ℝ ↦ 2 * (u * (1 - targetCDF π u)))) volume := by
    have hr := hF_int.integral_prod_right
    refine hr.congr (ae_of_all _ fun x ↦ (hslice_x x))
  have hint_on : IntegrableOn (fun x : ℝ ↦ x * (1 - targetCDF π x)) (Ioi 0) volume := by
    have h2 : IntegrableOn (fun x : ℝ ↦ 2 * (x * (1 - targetCDF π x))) (Ioi 0) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mp hint_x_ind
    have hhalf :
        Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (2 * (x * (1 - targetCDF π x))))
          (volume.restrict (Ioi 0)) :=
      h2.const_mul (1 / 2 : ℝ)
    exact hhalf.congr (ae_of_all _ fun x ↦ by dsimp; ring)
  refine ⟨hint_on, ?_⟩
  have hswap := integral_integral_swap (f := fun t x : ℝ ↦ F (t, x)) hF_int
  have hL : (∫ t : ℝ, ∫ x : ℝ, F (t, x)) = ∫ t in Ioi 0, t ^ 2 * π t := by
    simp_rw [(hslice_t _).2]
    exact integral_indicator measurableSet_Ioi
  have hR : (∫ x : ℝ, ∫ t : ℝ, F (t, x)) =
      2 * ∫ x in Ioi 0, x * (1 - targetCDF π x) := by
    simp_rw [hslice_x]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul]
  linarith

/-- **Equation (8) (`\label{variance sym uni}`, `root.tex:333-337`)** for a mean-zero symmetric
target density $\pi$:
$$\sigma_\pi^2 =
  4 \int_{(0, \infty)} x\,\bigl(1 - \mathrm{targetCDF}(\pi, x)\bigr)\,\mathrm{d}x.$$ -/
theorem targetVar_eq_four_mul_integral_Ioi_of_isSymmetric0 {π : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hsym : IsSymmetric0 π) :
    targetVar π = 4 * ∫ x in Ioi 0, x * (1 - targetCDF π x) := by
  rw [targetVar_eq_two_mul_integral_Ioi_of_isSymmetric0 hπ hsym,
    (integral_Ioi_sq_mul_eq_two_mul_integral_Ioi_one_sub_targetCDF hπ).2]
  ring

/-- Integrability of $x \mapsto x\,\bigl(1 - \mathrm{centeredTargetCDF}(\pi, \mu, x)\bigr)$ on
$(0, \infty)$ for any `IsTargetDensity π` and $\mu \in \mathbb{R}$. -/
theorem IsTargetDensity.integrableOn_mul_one_sub_centeredTargetCDF_Ioi {π : ℝ → ℝ}
    (hπ : IsTargetDensity π) (μ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x * (1 - centeredTargetCDF π μ x)) (Ioi 0) volume := by
  have h :
      Integrable (fun x : ℝ ↦
          x * (1 - targetCDF (Papers.arxiv_2511_10967.shiftedTarget π (-μ)) x))
        (volume.restrict (Ioi 0)) :=
    (integral_Ioi_sq_mul_eq_two_mul_integral_Ioi_one_sub_targetCDF (hπ.shiftedTarget (-μ))).1
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  dsimp
  rw [← centeredTargetCDF_eq_targetCDF_shiftedTarget_neg]

/-- **Equation (8) (`\label{variance sym uni}`, `root.tex:333-337, 340-343`)** for a target
density $\pi$ symmetric about $\mu$:
$$\sigma_\pi^2 =
  4 \int_{(0, \infty)} x\,\bigl(1 - \mathrm{centeredTargetCDF}(\pi, \mu, x)\bigr)\,\mathrm{d}x.$$ -/
theorem targetVar_eq_four_mul_integral_Ioi {π : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hsym : IsSymmetricAbout π μ) :
    targetVar π = 4 * ∫ x in Ioi 0, x * (1 - centeredTargetCDF π μ x) := by
  rw [← targetVar_shiftedTarget hπ (-μ),
    targetVar_eq_four_mul_integral_Ioi_of_isSymmetric0 (hπ.shiftedTarget (-μ))
      hsym.isSymmetric0_shiftedTarget_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← centeredTargetCDF_eq_targetCDF_shiftedTarget_neg]

/-! ### Equations (6), (7), and Theorem 3.4: Explicit Covariance Representation -/

/-- Helper: product integrability of $(x, y) \mapsto x^2\,\phi(x)\,\min\{\pi(x + y), \pi(y)\}$ on
$\mathbb{R} \times \mathbb{R}$ when `hπ : IsTargetDensity π`, `hϕ : IsProbDensity ϕ`, and
`hϕ_sym : IsSymmetric0 ϕ` (requiring no finite-moment assumption on $\phi$). -/
private theorem integrable_prod_sq_mul_min_add {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * ϕ p.1 * min (π (p.1 + p.2)) (π p.2))
      (volume.prod volume) := by
  have hint1 :
      Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * ϕ (p.2 - p.1) * min (π p.1) (π p.2))
        (volume.prod volume) := by
    have h := integrable_prod_sub_sq_mul_mhAccept hπ hϕ.isProposalDensity_rwProposal
    refine h.congr (ae_of_all _ fun p ↦ ?_)
    have hmin :=
      mul_mhAccept_eq_mul_min_of_symm hπ.nonneg hϕ.isProposalDensity_rwProposal.nonneg
        hϕ_sym.rwProposal_symm p.1 p.2
    calc
      (p.1 - p.2) ^ 2 * π p.1 * rwProposal ϕ p.1 p.2 * mhAccept π (rwProposal ϕ) p.1 p.2
        = (p.1 - p.2) ^ 2 * (π p.1 * rwProposal ϕ p.1 p.2 * mhAccept π (rwProposal ϕ) p.1 p.2) := by
          ring
      _ = (p.1 - p.2) ^ 2 * (rwProposal ϕ p.1 p.2 * min (π p.1) (π p.2)) := by rw [hmin]
      _ = (p.1 - p.2) ^ 2 * ϕ (p.2 - p.1) * min (π p.1) (π p.2) := by
          simp only [rwProposal_apply]; ring
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 * ϕ p.1 * min (π (p.1 + p.2)) (π p.2)) (volume.prod volume) :=
    (((measurable_fst.pow_const 2).mul (hϕ.measurable.comp measurable_fst)).mul
      ((hπ.measurable.comp (measurable_fst.add measurable_snd)).min
        (hπ.measurable.comp measurable_snd))).aestronglyMeasurable
  have h1_prod := (integrable_prod_iff' hint1.aestronglyMeasurable).mp hint1
  rw [integrable_prod_iff' hmeas]
  have hEq : ∀ y u : ℝ,
      u ^ 2 * ϕ u * min (π (u + y)) (π y) =
        ((u + y) - y) ^ 2 * ϕ (y - (u + y)) * min (π (u + y)) (π y) := by
    intro y u
    have hsub : y - (u + y) = -u := by ring
    rw [add_sub_cancel_right, hsub, (isSymmetric0_iff.mp hϕ_sym) u]
  refine ⟨?_, ?_⟩
  · filter_upwards [h1_prod.1] with y hy
    refine (hy.comp_add_right y).congr (ae_of_all _ fun u ↦ (hEq y u).symm)
  · refine h1_prod.2.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← integral_add_right_eq_self
      (fun x : ℝ ↦ ‖(x - y) ^ 2 * ϕ (y - x) * min (π x) (π y)‖) y]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [hEq y u])

/-- First equality of **Equation (6) (`\label{even used}`, `root.tex:308-312`)**:
for a symmetric random-walk proposal $\phi$ (`IsProbDensity ϕ`, `IsSymmetric0 ϕ`),
$$\mathrm{Cov}(X_t, X_{t+1}) =
  \sigma_\pi^2 -
  \frac{1}{2}\int_{\mathbb{R}} x^2\,\phi(x)\,\mathrm{overlapIntegral}(\pi, x)\,\mathrm{d}x.$$ -/
theorem mhUnitLagCov_eq_sub_half_integral_overlapIntegral {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      targetVar π - (1 / 2 : ℝ) * ∫ x : ℝ, x ^ 2 * ϕ x * overlapIntegral π x := by
  rw [mhUnitLagCov_rwProposal_of_symm_isProbDensity hπ hϕ hϕ_sym]
  congr 2
  have hint1 :
      Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * ϕ (p.2 - p.1) * min (π p.1) (π p.2))
        (volume.prod volume) := by
    have h := integrable_prod_sub_sq_mul_mhAccept hπ hϕ.isProposalDensity_rwProposal
    refine h.congr (ae_of_all _ fun p ↦ ?_)
    have hmin :=
      mul_mhAccept_eq_mul_min_of_symm hπ.nonneg hϕ.isProposalDensity_rwProposal.nonneg
        hϕ_sym.rwProposal_symm p.1 p.2
    calc
      (p.1 - p.2) ^ 2 * π p.1 * rwProposal ϕ p.1 p.2 * mhAccept π (rwProposal ϕ) p.1 p.2
        = (p.1 - p.2) ^ 2 * (π p.1 * rwProposal ϕ p.1 p.2 * mhAccept π (rwProposal ϕ) p.1 p.2) := by
          ring
      _ = (p.1 - p.2) ^ 2 * (rwProposal ϕ p.1 p.2 * min (π p.1) (π p.2)) := by rw [hmin]
      _ = (p.1 - p.2) ^ 2 * ϕ (p.2 - p.1) * min (π p.1) (π p.2) := by
          simp only [rwProposal_apply]; ring
  rw [integral_integral_swap hint1]
  have hshift :
      (∫ y : ℝ, ∫ x : ℝ, (x - y) ^ 2 * ϕ (y - x) * min (π x) (π y)) =
        ∫ y : ℝ, ∫ u : ℝ, u ^ 2 * ϕ u * min (π (u + y)) (π y) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp
    have heq :
        (fun x : ℝ ↦ (x - y) ^ 2 * ϕ (y - x) * min (π x) (π y)) =
          fun x : ℝ ↦ (x - y) ^ 2 * ϕ (x - y) * min (π ((x - y) + y)) (π y) := by
      ext x
      rw [hϕ_sym.sub_comm x y, sub_add_cancel]
    rw [heq,
      integral_sub_right_eq_self (μ := volume)
        (fun u : ℝ ↦ u ^ 2 * ϕ u * min (π (u + y)) (π y)) y]
  rw [hshift]
  have hint2 := integrable_prod_sq_mul_min_add hπ hϕ hϕ_sym
  rw [← integral_integral_swap (f := fun u y : ℝ ↦ u ^ 2 * ϕ u * min (π (u + y)) (π y)) hint2]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp
  rw [overlapIntegral_apply, ← integral_const_mul]

/-- Second equality of **Equation (6) (`\label{even used}`, `root.tex:313-315`)**:
when $\pi$ is symmetric about $0$ (`IsSymmetric0 π`) and $\phi$ is symmetric about $0$
(`IsProbDensity ϕ`, `IsSymmetric0 ϕ`),
$$\mathrm{Cov}(X_t, X_{t+1}) =
  \sigma_\pi^2 -
  \int_{(0, \infty)} x^2\,\phi(x)\,\mathrm{overlapIntegral}(\pi, x)\,\mathrm{d}x.$$ -/
theorem mhUnitLagCov_eq_sub_integral_Ioi_overlapIntegral {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hπ_sym : IsSymmetric0 π)
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      targetVar π - ∫ x in Ioi 0, x ^ 2 * ϕ x * overlapIntegral π x := by
  rw [mhUnitLagCov_eq_sub_half_integral_overlapIntegral hπ hϕ hϕ_sym]
  have hint : Integrable (fun x : ℝ ↦ x ^ 2 * ϕ x * overlapIntegral π x) volume := by
    have h := (integrable_prod_sq_mul_min_add hπ hϕ hϕ_sym).integral_prod_left
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    dsimp
    rw [overlapIntegral_apply, ← integral_const_mul]
  have hϕ_even := hϕ_sym
  rw [isSymmetric0_iff] at hϕ_even
  rw [integral_eq_two_mul_setIntegral_Ioi_of_even hint
    (fun x ↦ by rw [hϕ_even x, overlapIntegral_neg hπ_sym x]; ring) (by ring)]
  ring

/-- **Equation (7) (`\label{w.o. var}`, `root.tex:326-332`)** for a mean-zero symmetric unimodal
target density $\pi$ (`IsSymmetricUnimodal0 π`) and any symmetric proposal density $\phi$
(`IsProbDensity ϕ`, `IsSymmetric0 ϕ`):
$$\mathrm{Cov}(X_t, X_{t+1}) =
  \sigma_\pi^2 -
  16 \int_{(0, \infty)} x^2\,\phi(2 x)\,
    \bigl(1 - \mathrm{targetCDF}(\pi, x)\bigr)\,\mathrm{d}x.$$ -/
theorem mhUnitLagCov_eq_sub_sixteen_mul_integral_Ioi_of_isSymmetricUnimodal0 {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodal0 π)
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      targetVar π - 16 * ∫ x in Ioi 0, x ^ 2 * ϕ (2 * x) * (1 - targetCDF π x) := by
  rw [mhUnitLagCov_eq_sub_integral_Ioi_overlapIntegral hπ hπ_uni.symm hϕ hϕ_sym]
  have h1 :
      (∫ x in Ioi 0, x ^ 2 * ϕ x * overlapIntegral π x) =
        2 * ∫ x in Ioi 0, x ^ 2 * ϕ x * (1 - targetCDF π (x / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [overlapIntegral_eq_two_mul_one_sub_targetCDF hπ.toIsProbDensity hπ_uni (le_of_lt hx)]
    ring
  rw [h1]
  let g : ℝ → ℝ := (Ioi 0).indicator (fun y : ℝ ↦ y ^ 2 * ϕ y * (1 - targetCDF π (y / 2)))
  have hscale := Measure.integral_comp_mul_left g (2 : ℝ)
  have hscale_lhs :
      (∫ x : ℝ, g (2 * x)) =
        4 * ∫ x in Ioi 0, x ^ 2 * ϕ (2 * x) * (1 - targetCDF π x) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : 0 < x
    · have h2x : 0 < 2 * x := by linarith
      simp only [g, mem_Ioi, hx, h2x, indicator_of_mem]
      have hdiv : 2 * x / 2 = x := by ring
      rw [hdiv]
      ring
    · have h2x : ¬(0 < 2 * x) := by linarith
      simp [g, hx, h2x]
  have hscale_rhs :
      |(2 : ℝ)⁻¹| • (∫ y : ℝ, g y) =
        (1 / 2 : ℝ) * ∫ y in Ioi 0, y ^ 2 * ϕ y * (1 - targetCDF π (y / 2)) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul,
      integral_indicator measurableSet_Ioi]
    ring
  rw [hscale_lhs, hscale_rhs] at hscale
  linarith

/-- **Equation (7) (`\label{w.o. var}`, `root.tex:326-332, 340-343`)** for any target density
$\pi$ that is symmetric and unimodal about $\mu$ (`IsSymmetricUnimodalAbout π μ`) and any
symmetric proposal density $\phi$ (`IsProbDensity ϕ`, `IsSymmetric0 ϕ`):
$$\mathrm{Cov}(X_t, X_{t+1}) =
  \sigma_\pi^2 -
  16 \int_{(0, \infty)} x^2\,\phi(2 x)\,
    \bigl(1 - \mathrm{centeredTargetCDF}(\pi, \mu, x)\bigr)\,\mathrm{d}x.$$ -/
theorem mhUnitLagCov_eq_sub_sixteen_mul_integral_Ioi {π ϕ : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ)
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      targetVar π - 16 * ∫ x in Ioi 0, x ^ 2 * ϕ (2 * x) * (1 - centeredTargetCDF π μ x) := by
  rw [← mhUnitLagCov_shiftedTarget_rwProposal_of_isProbDensity hπ hϕ (-μ),
    mhUnitLagCov_eq_sub_sixteen_mul_integral_Ioi_of_isSymmetricUnimodal0
      (hπ.shiftedTarget (-μ)) hπ_uni.isSymmetricUnimodal0_shiftedTarget_neg hϕ hϕ_sym,
    targetVar_shiftedTarget hπ (-μ)]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← centeredTargetCDF_eq_targetCDF_shiftedTarget_neg]

/-- Integrability of
$x \mapsto x^2\,\phi(2 x)\,\bigl(1 - \mathrm{centeredTargetCDF}(\pi, \mu, x)\bigr)$
on $(0, \infty)$ for any symmetric unimodal target density $\pi$ (`IsTargetDensity π`,
`IsSymmetricUnimodalAbout π μ`) and any symmetric proposal probability density $\phi$
(`IsProbDensity ϕ`, `IsSymmetric0 ϕ`, requiring no finite moments of $\phi$). -/
theorem integrableOn_sq_mul_one_sub_centeredTargetCDF_Ioi {π ϕ : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ)
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * ϕ (2 * x) * (1 - centeredTargetCDF π μ x))
      (Ioi 0) volume := by
  let π₀ := shiftedTarget π (-μ)
  have hπ₀ : IsTargetDensity π₀ := hπ.shiftedTarget (-μ)
  have hπ₀_uni : IsSymmetricUnimodal0 π₀ := hπ_uni.isSymmetricUnimodal0_shiftedTarget_neg
  have hint_ov : Integrable (fun u : ℝ ↦ u ^ 2 * ϕ u * overlapIntegral π₀ u) volume := by
    have h := (integrable_prod_sq_mul_min_add hπ₀ hϕ hϕ_sym).integral_prod_left
    refine h.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [overlapIntegral_apply, ← integral_const_mul]
  have hint_2x :
      Integrable (fun x : ℝ ↦ (1 / 8 : ℝ) * ((2 * x) ^ 2 * ϕ (2 * x) * overlapIntegral π₀ (2 * x)))
        volume :=
    (hint_ov.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul (1 / 8 : ℝ)
  refine hint_2x.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  have hx0 : 0 ≤ 2 * x := by linarith [mem_Ioi.mp hx]
  have hdiv : 2 * x / 2 = x := by ring
  rw [overlapIntegral_eq_two_mul_one_sub_targetCDF hπ₀.toIsProbDensity hπ₀_uni hx0, hdiv,
    ← centeredTargetCDF_eq_targetCDF_shiftedTarget_neg]
  ring

/-- **Theorem 3.4 (`\label{sym unimodal}`, Equation (5) `\label{formula sym unimodal}`,
`root.tex:279-343`)**:
For a Metropolis–Hastings chain with a symmetric random-walk proposal density $\phi$
(`IsProbDensity ϕ`, `IsSymmetric0 ϕ`) and a target density $\pi$ (`IsTargetDensity π`) that is
symmetric and unimodal about $\mu$ (`IsSymmetricUnimodalAbout π μ`), the unit-lag covariance admits
the explicit representation
$$\mathrm{Cov}(X_t, X_{t+1}) =
  4 \int_{(0, \infty)} x\,\bigl(1 - \Pi_\mu(x)\bigr)\,
    \bigl(1 - 4 x\,\phi(2 x)\bigr)\,\mathrm{d}x.$$ -/
theorem mhUnitLagCov_eq_four_mul_integral_Ioi {π ϕ : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ)
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      4 * ∫ x in Ioi 0, x * (1 - centeredTargetCDF π μ x) * (1 - 4 * x * ϕ (2 * x)) := by
  rw [mhUnitLagCov_eq_sub_sixteen_mul_integral_Ioi hπ hπ_uni hϕ hϕ_sym,
    targetVar_eq_four_mul_integral_Ioi hπ hπ_uni.symm]
  have hint1 : IntegrableOn (fun x : ℝ ↦ x * (1 - centeredTargetCDF π μ x)) (Ioi 0) volume :=
    hπ.integrableOn_mul_one_sub_centeredTargetCDF_Ioi μ
  have hint2 :
      IntegrableOn (fun x : ℝ ↦ 4 * (x ^ 2 * ϕ (2 * x) * (1 - centeredTargetCDF π μ x)))
        (Ioi 0) volume :=
    (integrableOn_sq_mul_one_sub_centeredTargetCDF_Ioi hπ hπ_uni hϕ hϕ_sym).const_mul 4
  have hsub := integral_sub hint1 hint2
  rw [integral_const_mul] at hsub
  have hcongr :
      (∫ x in Ioi 0, x * (1 - centeredTargetCDF π μ x) * (1 - 4 * x * ϕ (2 * x))) =
        ∫ x in Ioi 0,
          (x * (1 - centeredTargetCDF π μ x) -
            4 * (x ^ 2 * ϕ (2 * x) * (1 - centeredTargetCDF π μ x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  rw [hcongr, hsub]
  ring

/-! ### Theorem 3.5: Strict Positivity of Unit-Lag Covariance -/

/-- Helper: $\int_{(a, b]} x^2\,\mathrm{d}x = (b^3 - a^3) / 3$ for $a \le b$. -/
private theorem setIntegral_sq_Ioc {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Ioc a b, x ^ 2) = (b ^ 3 - a ^ 3) / 3 := by
  rw [← intervalIntegral.integral_of_le hab, integral_pow 2]
  norm_num

/-- Helper: Gauss-type unimodal tail bound $y^2\,(1 - \Pi(y)) \le \frac{2}{9}\sigma_\pi^2$
for a mean-zero symmetric unimodal target density $\pi$ and $y \ge 0$. -/
private theorem sq_mul_one_sub_targetCDF_le_two_ninths_targetVar {π : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodal0 π) {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 * (1 - targetCDF π y) ≤ (2 / 9 : ℝ) * targetVar π := by
  have hvar : targetVar π = 2 * ∫ x in Ioi 0, x ^ 2 * π x :=
    targetVar_eq_two_mul_integral_Ioi_of_isSymmetric0 hπ hπ_uni.symm
  have hvar_nonneg : 0 ≤ targetVar π := by
    rw [hvar]
    exact mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      mul_nonneg (sq_nonneg x) (hπ.nonneg x))
  set M : ℝ := π y
  set S : ℝ := 1 - targetCDF π y
  have hS_eq : S = ∫ x in Ioi y, π x := one_sub_targetCDF_eq_integral_Ioi hπ.toIsProbDensity y
  have hS_nonneg : 0 ≤ S := by
    rw [hS_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hπ.nonneg x
  rcases eq_or_lt_of_le (hπ.nonneg y) with hM0 | hM_pos
  · have hπ_zero : ∀ x ∈ Ioi y, π x = 0 := by
      intro x hx
      have habs : |y| ≤ |x| := by
        rw [abs_of_nonneg hy, abs_of_nonneg (hy.trans (le_of_lt hx))]
        exact le_of_lt hx
      have hle : π x ≤ M := hπ_uni.le_of_abs_le habs
      linarith [hπ.nonneg x, hM0]
    have hS0 : S = 0 := by
      rw [hS_eq, setIntegral_congr_fun measurableSet_Ioi hπ_zero, integral_zero]
    rw [hS0, mul_zero]
    linarith
  · set L : ℝ := S / M
    have hL_nonneg : 0 ≤ L := div_nonneg hS_nonneg hM_pos.le
    have hML : M * L = S := mul_div_cancel₀ S hM_pos.ne'
    have hint_sq_Ioc : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc 0 y) volume :=
      (continuous_id.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1 : M * (y ^ 3 / 3) ≤ ∫ x in Ioc 0 y, x ^ 2 * π x := by
      have hconst : (∫ x in Ioc 0 y, M * x ^ 2) = M * (y ^ 3 / 3) := by
        rw [integral_const_mul, setIntegral_sq_Ioc hy]
        ring
      rw [← hconst]
      refine setIntegral_mono_on (hint_sq_Ioc.const_mul M)
        hπ.integrable_mul_sq.integrableOn measurableSet_Ioc fun x hx ↦ ?_
      have habs : |x| ≤ |y| := by
        rw [abs_of_nonneg (le_of_lt hx.1), abs_of_nonneg hy]
        exact hx.2
      have hMle : M ≤ π x := hπ_uni.le_of_abs_le habs
      have hmul := mul_le_mul_of_nonneg_left hMle (sq_nonneg x)
      linarith
    have h2 : M * (((y + L) ^ 3 - y ^ 3) / 3) ≤ ∫ x in Ioi y, x ^ 2 * π x := by
      let h : ℝ → ℝ := fun x ↦ (x ^ 2 - (y + L) ^ 2) * π x
      have hh_int : IntegrableOn h (Ioi y) volume := by
        refine (hπ.integrable_mul_sq.integrableOn.sub
          (hπ.integrable.integrableOn.const_mul ((y + L) ^ 2))).congr
          (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.sub_apply, h]
        ring
      have hh_eq : (∫ x in Ioi y, h x) = (∫ x in Ioi y, x ^ 2 * π x) - (y + L) ^ 2 * S := by
        have hrew : (∫ x in Ioi y, h x) =
            ∫ x in Ioi y, (x ^ 2 * π x - (y + L) ^ 2 * π x) :=
          setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp [h]; ring
        rw [hrew, integral_sub hπ.integrable_mul_sq.integrableOn
          (hπ.integrable.integrableOn.const_mul ((y + L) ^ 2)), integral_const_mul, ← hS_eq]
      have hunion_set : Ioi y = Ioc y (y + L) ∪ Ioi (y + L) :=
        (Ioc_union_Ioi_eq_Ioi (by linarith : y ≤ y + L)).symm
      have hdisj : Disjoint (Ioc y (y + L)) (Ioi (y + L)) :=
        disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
      have hsplit : (∫ x in Ioi y, h x) =
          (∫ x in Ioc y (y + L), h x) + ∫ x in Ioi (y + L), h x := by
        rw [hunion_set, setIntegral_union hdisj measurableSet_Ioi
          (hh_int.mono_set (Ioc_subset_Ioi_self))
          (hh_int.mono_set (Ioi_subset_Ioi (by linarith)))]
      have htail : 0 ≤ ∫ x in Ioi (y + L), h x := by
        refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
        have hsq : (y + L) ^ 2 ≤ x ^ 2 :=
          pow_le_pow_left₀ (by linarith) (le_of_lt hx) 2
        exact mul_nonneg (sub_nonneg.mpr hsq) (hπ.nonneg x)
      have hint_sq_mid : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc y (y + L)) volume :=
        (continuous_id.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_const_mid : IntegrableOn (fun _ : ℝ ↦ (y + L) ^ 2) (Ioc y (y + L)) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hmid :
          M * (((y + L) ^ 3 - y ^ 3) / 3 - L * (y + L) ^ 2) ≤ ∫ x in Ioc y (y + L), h x := by
        have hmid_eq :
            (∫ x in Ioc y (y + L), M * (x ^ 2 - (y + L) ^ 2)) =
              M * (((y + L) ^ 3 - y ^ 3) / 3 - L * (y + L) ^ 2) := by
          rw [integral_const_mul, integral_sub hint_sq_mid hint_const_mid,
            setIntegral_sq_Ioc (by linarith : y ≤ y + L), setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le (by linarith : y ≤ y + L)]
          ring
        rw [← hmid_eq]
        refine setIntegral_mono_on ((hint_sq_mid.sub hint_const_mid).const_mul M)
          (hh_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun x hx ↦ ?_
        have habs : |y| ≤ |x| := by
          rw [abs_of_nonneg hy, abs_of_nonneg (hy.trans (le_of_lt hx.1))]
          exact le_of_lt hx.1
        have hleM : π x ≤ M := hπ_uni.le_of_abs_le habs
        have hsq : x ^ 2 ≤ (y + L) ^ 2 :=
          pow_le_pow_left₀ (hy.trans (le_of_lt hx.1)) hx.2 2
        have hnonpos : x ^ 2 - (y + L) ^ 2 ≤ 0 := sub_nonpos.mpr hsq
        dsimp only [h]
        nlinarith
      have hcomb : M * (((y + L) ^ 3 - y ^ 3) / 3 - L * (y + L) ^ 2) ≤
          (∫ x in Ioi y, x ^ 2 * π x) - (y + L) ^ 2 * S := by
        linarith
      have hcancel : M * (L * (y + L) ^ 2) = (y + L) ^ 2 * S := by
        calc
          M * (L * (y + L) ^ 2) = (M * L) * (y + L) ^ 2 := by ring
          _ = S * (y + L) ^ 2 := by rw [hML]
          _ = (y + L) ^ 2 * S := by ring
      linarith
    have hunion0 : Ioi (0 : ℝ) = Ioc 0 y ∪ Ioi y := (Ioc_union_Ioi_eq_Ioi hy).symm
    have hdisj0 : Disjoint (Ioc (0 : ℝ) y) (Ioi y) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
    have hsplit0 : (∫ x in Ioi 0, x ^ 2 * π x) =
        (∫ x in Ioc 0 y, x ^ 2 * π x) + ∫ x in Ioi y, x ^ 2 * π x := by
      rw [hunion0, setIntegral_union hdisj0 measurableSet_Ioi
        hπ.integrable_mul_sq.integrableOn hπ.integrable_mul_sq.integrableOn]
    have hsum : M * ((y + L) ^ 3 / 3) ≤ ∫ x in Ioi 0, x ^ 2 * π x := by
      linarith
    have halg : 27 * y ^ 2 * L ≤ 4 * (y + L) ^ 3 := by
      have hdiff : 4 * (y + L) ^ 3 - 27 * y ^ 2 * L = (y - 2 * L) ^ 2 * (4 * y + L) := by ring
      have hnn : 0 ≤ (y - 2 * L) ^ 2 * (4 * y + L) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hmul_alg : M * (27 * y ^ 2 * L) ≤ M * (4 * (y + L) ^ 3) :=
      mul_le_mul_of_nonneg_left halg hM_pos.le
    have hLHS : M * (27 * y ^ 2 * L) = 27 * (y ^ 2 * S) := by
      calc
        M * (27 * y ^ 2 * L) = 27 * (y ^ 2 * (M * L)) := by ring
        _ = 27 * (y ^ 2 * S) := by rw [hML]
    linarith

/-- Sharp Gauss-type tail inequality for symmetric unimodal target densities:
for any `IsTargetDensity π` that is symmetric and unimodal about $\mu$ and any $y \ge 0$,
$$y^2\,\bigl(1 - \Pi_\mu(y)\bigr) \le \frac{2}{9}\,\sigma_\pi^2.$$ -/
theorem sq_mul_one_sub_centeredTargetCDF_le_two_ninths_targetVar {π : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 * (1 - centeredTargetCDF π μ y) ≤ (2 / 9 : ℝ) * targetVar π := by
  rw [centeredTargetCDF_eq_targetCDF_shiftedTarget_neg, ← targetVar_shiftedTarget hπ (-μ)]
  exact sq_mul_one_sub_targetCDF_le_two_ninths_targetVar
    (hπ.shiftedTarget (-μ)) hπ_uni.isSymmetricUnimodal0_shiftedTarget_neg hy

/-- Helper: for a symmetric probability density $\phi$ (`IsProbDensity ϕ`, `IsSymmetric0 ϕ`),
$\int_{(0, \infty)} \phi(2 x)\,\mathrm{d}x = 1 / 4$. -/
private theorem setIntegral_comp_two_mul_Ioi_of_isSymmetric0 {ϕ : ℝ → ℝ}
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    (∫ x in Ioi (0 : ℝ), ϕ (2 * x)) = 1 / 4 := by
  have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hϕ.integrable
  rw [compl_Iic, hϕ.integral_eq_one] at hsplit
  have hneg : (∫ x in Iic (0 : ℝ), ϕ x) = ∫ x in Ioi (0 : ℝ), ϕ x := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hmem : -x ∈ Iio (0 : ℝ) ↔ x ∈ Ioi (0 : ℝ) := by
      simp only [mem_Iio, mem_Ioi, neg_lt_zero]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, (isSymmetric0_iff.mp hϕ_sym) x]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  have hhalf : (∫ x in Ioi (0 : ℝ), ϕ x) = 1 / 2 := by linarith
  have hscale := Measure.integral_comp_mul_left ((Ioi (0 : ℝ)).indicator ϕ) (2 : ℝ)
  have hlhs : (∫ x : ℝ, (Ioi (0 : ℝ)).indicator ϕ (2 * x)) = ∫ x in Ioi (0 : ℝ), ϕ (2 * x) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : 0 < x
    · have h2x : 0 < 2 * x := by linarith
      simp [hx, h2x]
    · have h2x : ¬(0 < 2 * x) := by linarith
      simp [hx, h2x]
  have hrhs : |(2 : ℝ)⁻¹| • (∫ y : ℝ, (Ioi (0 : ℝ)).indicator ϕ y) =
      (1 / 2 : ℝ) * ∫ y in Ioi (0 : ℝ), ϕ y := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul,
      integral_indicator measurableSet_Ioi]
    ring
  rw [hlhs, hrhs, hhalf] at hscale
  linarith

/-- Quantitative universal lower bound strengthening **Theorem 3.5 (`\label{main theorem}`,
`root.tex:347-350`)** without assuming unimodality of the proposal density:
for any symmetric unimodal target density $\pi$ (`IsTargetDensity π`,
`IsSymmetricUnimodalAbout π μ`) and any symmetric random-walk proposal probability density $\phi$
(`IsProbDensity ϕ`, `IsSymmetric0 ϕ`),
$$\frac{1}{9}\,\sigma_\pi^2 \le \mathrm{Cov}(X_t, X_{t+1}).$$ -/
theorem one_ninth_targetVar_le_mhUnitLagCov_of_isSymmetric0 {π ϕ : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ)
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    (1 / 9 : ℝ) * targetVar π ≤ mhUnitLagCov π (rwProposal ϕ) := by
  rw [mhUnitLagCov_eq_sub_sixteen_mul_integral_Ioi hπ hπ_uni hϕ hϕ_sym]
  have hint_lhs := integrableOn_sq_mul_one_sub_centeredTargetCDF_Ioi hπ hπ_uni hϕ hϕ_sym
  have hint_ϕ2 : IntegrableOn (fun x : ℝ ↦ ϕ (2 * x)) (Ioi 0) volume :=
    (hϕ.integrable.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).integrableOn
  have hle :
      (∫ x in Ioi 0, x ^ 2 * ϕ (2 * x) * (1 - centeredTargetCDF π μ x)) ≤
        ∫ x in Ioi 0, ((2 / 9 : ℝ) * targetVar π) * ϕ (2 * x) := by
    refine setIntegral_mono_on hint_lhs (hint_ϕ2.const_mul _) measurableSet_Ioi fun x hx ↦ ?_
    have hbd := sq_mul_one_sub_centeredTargetCDF_le_two_ninths_targetVar hπ hπ_uni (le_of_lt hx)
    have hmul := mul_le_mul_of_nonneg_right hbd (hϕ.nonneg (2 * x))
    linarith
  rw [integral_const_mul, setIntegral_comp_two_mul_Ioi_of_isSymmetric0 hϕ hϕ_sym] at hle
  linarith

/-- **Theorem 3.5 (`\label{main theorem}`, `root.tex:347-350`)** (exact literal statement without
proposal unimodality):
for a Metropolis–Hastings chain with any symmetric random-walk proposal density $\phi$
(`IsProbDensity ϕ`, `IsSymmetric0 ϕ`) and a non-degenerate symmetric unimodal target density $\pi$
(`IsTargetDensity π`, `IsSymmetricUnimodalAbout π μ`, `0 < targetVar π`), the unit-lag covariance
is strictly positive:
$$0 < \mathrm{Cov}(X_t, X_{t+1}).$$ -/
theorem mhUnitLagCov_pos_of_isSymmetric0 {π ϕ : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ) (hσ_pos : 0 < targetVar π)
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    0 < mhUnitLagCov π (rwProposal ϕ) := by
  have h := one_ninth_targetVar_le_mhUnitLagCov_of_isSymmetric0 hπ hπ_uni hϕ hϕ_sym
  linarith

/-- **Theorem 3.5 (`\label{main theorem}`, `root.tex:347-358`)** (paper's proof via Lemma 3.3 and
Theorem 3.4):
for a Metropolis–Hastings chain with a symmetric unimodal random-walk proposal density $\phi$
(`IsProbDensity ϕ`, `IsSymmetricUnimodal0 ϕ`) and a non-degenerate symmetric unimodal target
density $\pi$ (`IsTargetDensity π`, `IsSymmetricUnimodalAbout π μ`, `0 < targetVar π`), the
unit-lag covariance is strictly positive:
$$0 < \mathrm{Cov}(X_t, X_{t+1}).$$ -/
theorem mhUnitLagCov_pos_of_isSymmetricUnimodal {π ϕ : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ) (hσ_pos : 0 < targetVar π)
    (hϕ : IsProbDensity ϕ) (hϕ_uni : IsSymmetricUnimodal0 ϕ) :
    0 < mhUnitLagCov π (rwProposal ϕ) := by
  rw [mhUnitLagCov_eq_four_mul_integral_Ioi hπ hπ_uni hϕ hϕ_uni.symm]
  let g : ℝ → ℝ := fun x ↦ x * (1 - centeredTargetCDF π μ x)
  let F : ℝ → ℝ := fun x ↦ g x * (1 - 4 * x * ϕ (2 * x))
  have hg_int : IntegrableOn g (Ioi 0) volume :=
    hπ.integrableOn_mul_one_sub_centeredTargetCDF_Ioi μ
  have hF_int : IntegrableOn F (Ioi 0) volume := by
    have h2 :
        Integrable (fun x : ℝ ↦ 4 * (x ^ 2 * ϕ (2 * x) * (1 - centeredTargetCDF π μ x)))
          (volume.restrict (Ioi 0)) :=
      (integrableOn_sq_mul_one_sub_centeredTargetCDF_Ioi hπ hπ_uni hϕ hϕ_uni.symm).const_mul 4
    have hsub :
        Integrable (fun x : ℝ ↦ g x - 4 * (x ^ 2 * ϕ (2 * x) * (1 - centeredTargetCDF π μ x)))
          (volume.restrict (Ioi 0)) :=
      hg_int.sub h2
    refine hsub.congr (ae_of_all _ fun x ↦ ?_)
    dsimp [F, g]
    ring
  have hcdf_nonneg : ∀ x : ℝ, 0 ≤ 1 - centeredTargetCDF π μ x := by
    intro x
    simp only [centeredTargetCDF_apply]
    exact sub_nonneg.mpr (targetCDF_le_one hπ.toIsProbDensity (x + μ))
  have hg_nonneg : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi 0)), 0 ≤ g x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx ↦ mul_nonneg (le_of_lt hx) (hcdf_nonneg x)
  have hF_nonneg : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi 0)), 0 ≤ F x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx ↦
      mul_nonneg (mul_nonneg (le_of_lt hx) (hcdf_nonneg x))
        (one_sub_four_mul_nonneg_of_isSymmetricUnimodal0 hϕ hϕ_uni (le_of_lt hx))
  have hF_int_nonneg : 0 ≤ ∫ x in Ioi 0, F x := integral_nonneg_of_ae hF_nonneg
  have hF_int_ne_zero : (∫ x in Ioi 0, F x) ≠ 0 := by
    intro hzero
    have hF_ae_zero : F =ᵐ[volume.restrict (Ioi 0)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hF_nonneg hF_int).mp hzero
    have hg_ae_zero : g =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hF_ae_zero,
        ae_one_sub_four_mul_pos_of_isSymmetricUnimodal0 hϕ hϕ_uni] with x hFx hpos
      dsimp [F] at hFx
      rcases mul_eq_zero.mp hFx with hgx | hfac
      · exact hgx
      · linarith
    have hg_int_zero : (∫ x in Ioi 0, g x) = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mpr hg_ae_zero
    have hvar := targetVar_eq_four_mul_integral_Ioi hπ hπ_uni.symm
    change targetVar π = 4 * ∫ x in Ioi 0, g x at hvar
    rw [hg_int_zero, mul_zero] at hvar
    linarith
  have hF_pos : 0 < ∫ x in Ioi 0, F x := lt_of_le_of_ne hF_int_nonneg (Ne.symm hF_int_ne_zero)
  change 0 < 4 * ∫ x in Ioi 0, F x
  linarith

end Papers.arxiv_2511_10967

end
