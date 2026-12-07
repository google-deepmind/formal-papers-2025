/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Martin
   Zach, Thomas Pock, "Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau
   Envelopes [journal paper]", arXiv:2503.22258v3, https://arxiv.org/abs/2503.22258. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22258.ProximalAsymptotics

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Discrete-Time Ergodicity of Diffusion at Absolute Zero (`arXiv:2503.22258`)

Formalizes the Moreau gradient-proximal inclusion (§3) and the arbitrary-$t$ geometric ergodicity
of the DAZ ULA Markov chain (`prop:ergodic1`, `main.tex:547-619`) under standard Lean axioms via
Foster–Lyapunov geometric drift and Gaussian small-set Doeblin minorization:

1. **Moreau gradient-proximal inclusion** (§3, `main.tex:234`): at any point $x$ where $M_H^t$
   admits Fréchet gradient $g$ (with $H$ bounded below and $t > 0$),
   $g = t^{-1}(x - p)$ for every $p \in \mathrm{prox}_{tH}(x)$, and hence
   $\nabla M_H^t(x) \in t^{-1}(x - \mathrm{prox}_{tH}(x))$.
2. **Gaussian exponential moments & small-set minorization**: upper bound
   $\int \exp(s \|Z\|)\,\mathrm{d}\mathcal{N}(0, I_d) \le (2 \exp(s^2 / 2))^d$ for $s \ge 0$, and
   unconditional small-set Doeblin minorization `isSmallSetDoeblinMinorized_ulaKernel` for
   `ProbabilityTheory.ulaKernel` on closed balls where the measurable drift is bounded.
3. **Arbitrary-$t$ geometric ergodicity** (`prop:ergodic1`, `main.tex:547-619`): under
   `StandingPotential`, `RegularAssumptions`, and superexponentiality of either $G$ or $F$, for
   every $t > 0$ there exists $\tau_{\max} > 0$ such that for every $\tau \in (0, \tau_{\max})$,
   `dazKernel F G t τ` admits a unique invariant probability measure $\pi_\tau^t$ with exponential
   moment $\int \exp \|y - x^*\| \,\mathrm{d}\pi_\tau^t < \infty$ and geometric convergence in both
   $V$-weighted and unweighted total-variation distance.

## Main declarations

* `Papers.«arxiv-2503.22258».eq_smul_sub_of_hasGradientAt_moreauEnv`,
  `Papers.«arxiv-2503.22258».gradient_moreauEnv_mem_proxSet`: §3 inclusion
  $\nabla M_H^t(x) \in \frac{1}{t}(x - \mathrm{prox}_{tH}(x))$.
* `Papers.«arxiv-2503.22258».integrable_exp_mul_norm_stdGaussian`,
  `Papers.«arxiv-2503.22258».integral_exp_mul_norm_stdGaussian_le`: exponential-norm integrability
  and moment bound for standard multivariate Gaussians.
* `Papers.«arxiv-2503.22258».isSmallSetDoeblinMinorized_ulaKernel`: small-set Doeblin minorization
  of `ulaKernel` on balls of bounded drift.
* `Papers.«arxiv-2503.22258».prop_ergodic1`: geometric ergodicity of `dazKernel F G t τ` for
  arbitrary $t > 0$ (`prop:ergodic1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Moreau Gradient-Proximal Inclusion (`main.tex:234`) -/

section MoreauGradientProxInclusion

/-- At any point `x` where `moreauEnv H t` has Fréchet gradient `g` (`0 < t` and `H` bounded
below), every proximal point `p ∈ proxSet H t x` satisfies `g = t⁻¹ • (x - p)` (§3,
`main.tex:234`). -/
theorem eq_smul_sub_of_hasGradientAt_moreauEnv {d : ℕ} {H : Euc(d) → ℝ} {c t : ℝ}
    (hc : ∀ y, c ≤ H y) (ht : 0 < t) {x g p : Euc(d)}
    (hg : HasGradientAt (moreauEnv H t) g x) (hp : p ∈ proxSet H t x) :
    g = t⁻¹ • (x - p) := by
  let u : Euc(d) := g - t⁻¹ • (x - p)
  by_contra hne
  have hu_pos : 0 < ‖u‖ := norm_sub_pos_iff.2 hne
  have hsq_le : ‖u‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let ε₀ : ℝ := ε / (2 * (‖u‖ + 1))
    have hε₀_pos : 0 < ε₀ := by positivity
    have hgrad_ev := (hasGradientAt_iff_hasFDerivAt.1 hg).isLittleO.bound hε₀_pos
    obtain ⟨δ, hδ, hgrad_bd⟩ := Metric.eventually_nhds_iff.1 hgrad_ev
    let s : ℝ := min (δ / (2 * ‖u‖)) (t * ε / (‖u‖ ^ 2 + 1))
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have hs_lt : ‖(x + s • u) - x‖ < δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
      have h1 : s ≤ δ / (2 * ‖u‖) := min_le_left _ _
      calc s * ‖u‖ ≤ (δ / (2 * ‖u‖)) * ‖u‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have h_env : moreauEnv H t (x + s • u) - moreauEnv H t x ≤
        ⟪t⁻¹ • (x - p), s • u⟫ + ‖s • u‖ ^ 2 / (2 * t) := by
      have h1 := moreauEnv_le_add_div hc ht (x + s • u) p
      have h2 := moreauEnv_eq_of_mem_proxSet ht hp
      have hsq : ‖(x + s • u) - p‖ ^ 2 - ‖x - p‖ ^ 2 =
          2 * ⟪x - p, s • u⟫ + ‖s • u‖ ^ 2 := by
        rw [show (x + s • u) - p = (x - p) + s • u by abel, norm_add_sq_real]; ring
      have hdiv : (‖(x + s • u) - p‖ ^ 2 - ‖x - p‖ ^ 2) / (2 * t) =
          ⟪t⁻¹ • (x - p), s • u⟫ + ‖s • u‖ ^ 2 / (2 * t) := by
        rw [hsq, real_inner_smul_left]; field_simp
      calc moreauEnv H t (x + s • u) - moreauEnv H t x
          ≤ (H p + ‖(x + s • u) - p‖ ^ 2 / (2 * t)) - (H p + ‖x - p‖ ^ 2 / (2 * t)) :=
            sub_le_sub h1 h2.symm.le
        _ = (‖(x + s • u) - p‖ ^ 2 - ‖x - p‖ ^ 2) / (2 * t) := by ring
        _ = ⟪t⁻¹ • (x - p), s • u⟫ + ‖s • u‖ ^ 2 / (2 * t) := hdiv
    have h_diff := hgrad_bd (y := x + s • u) (by rw [dist_eq_norm]; exact hs_lt)
    have h_neg' : -(moreauEnv H t (x + s • u) - moreauEnv H t x - ⟪g, s • u⟫) ≤
        ε₀ * ‖s • u‖ := by
      have h_abs := Real.norm_eq_abs _ ▸ h_diff
      rw [InnerProductSpace.toDual_apply_apply, add_sub_cancel_left] at h_abs
      exact neg_le.mp (abs_le.1 h_abs).1
    have hnorm : ‖s • u‖ = s * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hin1 : ⟪g, s • u⟫ = s * ⟪g, u⟫ := inner_smul_right _ _ _
    have hin2 : ⟪t⁻¹ • (x - p), s • u⟫ = s * ⟪t⁻¹ • (x - p), u⟫ := inner_smul_right _ _ _
    rw [hin1, hnorm] at h_neg'
    rw [hin2, hnorm] at h_env
    have h_sub_le : s * ⟪u, u⟫ ≤ ε₀ * (s * ‖u‖) + s ^ 2 * ‖u‖ ^ 2 / (2 * t) := by
      have hin_sub : ⟪u, u⟫ = ⟪g, u⟫ - ⟪t⁻¹ • (x - p), u⟫ := inner_sub_left _ _ _
      have h_sum := add_le_add h_neg' (sub_le_iff_le_add'.2 h_env)
      have h_lhs : -(moreauEnv H t (x + s • u) - moreauEnv H t x - s * ⟪g, u⟫) +
          (moreauEnv H t (x + s • u) - moreauEnv H t x - s * ⟪t⁻¹ • (x - p), u⟫) = s * ⟪u, u⟫ := by
        rw [hin_sub]; ring
      have h_rhs : ε₀ * (s * ‖u‖) + (s * ‖u‖) ^ 2 / (2 * t) =
          ε₀ * (s * ‖u‖) + s ^ 2 * ‖u‖ ^ 2 / (2 * t) := by ring
      linarith only [h_sum, h_lhs, h_rhs]
    have h_div_s : ⟪u, u⟫ ≤ ε₀ * ‖u‖ + s * ‖u‖ ^ 2 / (2 * t) := by
      have hmul : s * ⟪u, u⟫ ≤ s * (ε₀ * ‖u‖ + s * ‖u‖ ^ 2 / (2 * t)) := by
        calc s * ⟪u, u⟫ ≤ ε₀ * (s * ‖u‖) + s ^ 2 * ‖u‖ ^ 2 / (2 * t) := h_sub_le
          _ = s * (ε₀ * ‖u‖ + s * ‖u‖ ^ 2 / (2 * t)) := by ring
      exact le_of_mul_le_mul_left hmul hs_pos
    have h_e1 : ε₀ * ‖u‖ ≤ ε / 2 := by
      dsimp [ε₀]
      have hlt : ‖u‖ ≤ ‖u‖ + 1 := by linarith
      calc (ε / (2 * (‖u‖ + 1))) * ‖u‖ ≤ (ε / (2 * (‖u‖ + 1))) * (‖u‖ + 1) := by gcongr
        _ = ε / 2 := by field_simp
    have h_e2 : s * ‖u‖ ^ 2 / (2 * t) ≤ ε / 2 := by
      have h1 : s ≤ t * ε / (‖u‖ ^ 2 + 1) := min_le_right _ _
      have h2 : s * (‖u‖ ^ 2 + 1) ≤ t * ε := (le_div_iff₀ (by positivity)).1 h1
      have h3 : s * ‖u‖ ^ 2 ≤ t * ε := by nlinarith only [h2, hs_pos.le]
      rw [div_le_iff₀ (by positivity)]
      linarith only [h3]
    rw [real_inner_self_eq_norm_sq] at h_div_s
    linarith only [h_div_s, h_e1, h_e2]
  have : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
  linarith only [this, hsq_le]

/-- Containment form of the Moreau gradient-proximal relation (§3, `main.tex:234`):
$\nabla M_H^t(x) \in \frac{1}{t}(x - \mathrm{prox}_{tH}(x))$ whenever $M_H^t$ is differentiable
at $x$ with gradient $g$ and $\mathrm{prox}_{tH}(x)$ is nonempty. -/
theorem gradient_moreauEnv_mem_proxSet {d : ℕ} {H : Euc(d) → ℝ} {c t : ℝ}
    (hc : ∀ y, c ≤ H y) (ht : 0 < t) {x g : Euc(d)}
    (hg : HasGradientAt (moreauEnv H t) g x) (hne : (proxSet H t x).Nonempty) :
    g ∈ (fun p : Euc(d) ↦ t⁻¹ • (x - p)) '' proxSet H t x := by
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, hp, (eq_smul_sub_of_hasGradientAt_moreauEnv hc ht hg hp).symm⟩

end MoreauGradientProxInclusion

/-! ### 2. Gaussian Exponential Moments and Small-Set Doeblin Minorization -/

section GaussianAndDoeblin

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma norm_le_sum_abs_euc {d : ℕ} (z : Euc(d)) : ‖z‖ ≤ ∑ i : Fin d, |z i| := by
  have hsq : ‖z‖ ^ 2 ≤ (∑ i : Fin d, |z i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin d, z i ^ 2 = ∑ i : Fin d, |z i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sq_abs]
      _ ≤ (∑ i : Fin d, |z i|) ^ 2 :=
          sum_sq_le_sq_sum_of_nonneg Finset.univ fun i _ ↦ abs_nonneg _
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) hsq

private lemma toEuclideanLin_one_apply {d : ℕ} (v : Euc(d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]

/-- Integrability of `z ↦ Real.exp (s * ‖z‖)` under `stdGaussian (Euc(d))` for every `s : ℝ`. -/
theorem integrable_exp_mul_norm_stdGaussian {d : ℕ} (s : ℝ) :
    Integrable (fun z : Euc(d) ↦ Real.exp (s * ‖z‖)) (stdGaussian (Euc(d))) := by
  by_cases hs : s ≤ 0
  · refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hs (norm_nonneg z)
  push Not at hs
  let μπ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)
  let f : ℝ → ℝ := fun x ↦ Real.exp (s * x) + Real.exp (-s * x)
  have hf_int : Integrable f (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal s).add (integrable_exp_mul_gaussianReal (-s))
  have hprod_int : Integrable (fun u : Fin d → ℝ ↦ ∏ i : Fin d, f (u i)) μπ :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦ hf_int
  let g : Euc(d) → ℝ := fun z ↦ ∏ i : Fin d, f (z i)
  have hg_cont : Continuous g := by fun_prop
  have hstd_eq : stdGaussian (Euc(d)) = μπ.map (WithLp.toLp 2 : (Fin d → ℝ) → Euc(d)) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin d)).symm
  have hg_int : Integrable g (stdGaussian (Euc(d))) := by
    rw [hstd_eq, integrable_map_measure hg_cont.aestronglyMeasurable (by fun_prop)]
    exact hprod_int
  refine hg_int.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h_le : Real.exp (s * ‖z‖) ≤ Real.exp (∑ i : Fin d, s * |z i|) := by
    refine Real.exp_le_exp.2 ?_
    calc s * ‖z‖ ≤ s * ∑ i : Fin d, |z i| :=
          mul_le_mul_of_nonneg_left (norm_le_sum_abs_euc z) hs.le
      _ = ∑ i : Fin d, s * |z i| := Finset.mul_sum _ _ _
  refine h_le.trans ?_
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
  rcases le_total 0 (z i) with hzi | hzi
  · rw [abs_of_nonneg hzi]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hzi, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Exponential-norm moment bound under `stdGaussian (Euc(d))` for `0 ≤ s`:
$\int \exp(s \|Z\|)\,\mathrm{d}\mathcal{N}(0, I_d) \le (2 \exp(s^2 / 2))^d$. -/
theorem integral_exp_mul_norm_stdGaussian_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∫ z : Euc(d), Real.exp (s * ‖z‖) ∂(stdGaussian (Euc(d))) ≤
      (2 * Real.exp (s ^ 2 / 2)) ^ d := by
  let μπ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)
  let f : ℝ → ℝ := fun x ↦ Real.exp (s * x) + Real.exp (-s * x)
  have hf_int : Integrable f (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal s).add (integrable_exp_mul_gaussianReal (-s))
  have hf_val : ∫ x : ℝ, f x ∂(gaussianReal 0 1) = 2 * Real.exp (s ^ 2 / 2) := by
    rw [integral_add (integrable_exp_mul_gaussianReal s) (integrable_exp_mul_gaussianReal (-s))]
    have h1 : ∫ x : ℝ, Real.exp (s * x) ∂(gaussianReal 0 1) = Real.exp (s ^ 2 / 2) := by
      have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
      simpa [mgf] using hm
    have h2 : ∫ x : ℝ, Real.exp (-s * x) ∂(gaussianReal 0 1) = Real.exp (s ^ 2 / 2) := by
      have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-s)
      simpa [mgf, neg_sq] using hm
    rw [h1, h2]; ring
  let g : Euc(d) → ℝ := fun z ↦ ∏ i : Fin d, f (z i)
  have hg_cont : Continuous g := by fun_prop
  have hstd_eq : stdGaussian (Euc(d)) = μπ.map (WithLp.toLp 2 : (Fin d → ℝ) → Euc(d)) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin d)).symm
  have hg_int : Integrable g (stdGaussian (Euc(d))) := by
    rw [hstd_eq, integrable_map_measure hg_cont.aestronglyMeasurable (by fun_prop)]
    exact MeasureTheory.Integrable.fintype_prod fun _ ↦ hf_int
  have hg_val : ∫ z : Euc(d), g z ∂(stdGaussian (Euc(d))) = (2 * Real.exp (s ^ 2 / 2)) ^ d := by
    rw [hstd_eq, integral_map (by fun_prop) hg_cont.aestronglyMeasurable]
    change ∫ u : Fin d → ℝ, ∏ i : Fin d, f (u i) ∂μπ = _
    rw [MeasureTheory.integral_fintype_prod_eq_pow, Fintype.card_fin, hf_val]
  rw [← hg_val]
  refine integral_mono (integrable_exp_mul_norm_stdGaussian s) hg_int fun z ↦ ?_
  have h_le : Real.exp (s * ‖z‖) ≤ Real.exp (∑ i : Fin d, s * |z i|) := by
    refine Real.exp_le_exp.2 ?_
    calc s * ‖z‖ ≤ s * ∑ i : Fin d, |z i| :=
          mul_le_mul_of_nonneg_left (norm_le_sum_abs_euc z) hs
      _ = ∑ i : Fin d, s * |z i| := Finset.mul_sum _ _ _
  refine h_le.trans ?_
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
  rcases le_total 0 (z i) with hzi | hzi
  · rw [abs_of_nonneg hzi]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hzi, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- One-step exponential-norm integrability and moment estimate for `ulaKernel g τ` at `x`:
$$\int \exp \|y - x^*\|\,\mathrm{d}R_\tau(x) \le
  \exp \|x - \tau g(x) - x^*\| \cdot (2 \exp \tau)^d.$$ -/
theorem integrable_and_integral_exp_norm_ulaKernel_le {d : ℕ} {g : Euc(d) → Euc(d)}
    (hg : Measurable g) {τ : ℝ} (hτ : 0 ≤ τ) (x xStar : Euc(d)) :
    Integrable (fun y : Euc(d) ↦ Real.exp ‖y - xStar‖) (ulaKernel g τ x) ∧
      ∫ y : Euc(d), Real.exp ‖y - xStar‖ ∂(ulaKernel g τ x) ≤
        Real.exp ‖x - τ • g x - xStar‖ * (2 * Real.exp τ) ^ d := by
  rw [ulaKernel_eq_map_stdGaussian hg hτ x]
  let T : Euc(d) → Euc(d) := fun z ↦ (x - τ • g x) + √(2 * τ) • z
  have hT_cont : Continuous T := by fun_prop
  have hV_cont : Continuous fun y : Euc(d) ↦ Real.exp ‖y - xStar‖ :=
    Real.continuous_exp.comp (continuous_id.sub continuous_const).norm
  have hdom : Integrable (fun z : Euc(d) ↦
      Real.exp ‖x - τ • g x - xStar‖ * Real.exp (√(2 * τ) * ‖z‖))
      (stdGaussian (Euc(d))) :=
    (integrable_exp_mul_norm_stdGaussian √(2 * τ)).const_mul _
  have hpt : ∀ z : Euc(d), Real.exp ‖T z - xStar‖ ≤
      Real.exp ‖x - τ • g x - xStar‖ * Real.exp (√(2 * τ) * ‖z‖) := fun z ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    calc ‖T z - xStar‖ = ‖(x - τ • g x - xStar) + √(2 * τ) • z‖ := by dsimp [T]; abel_nf
      _ ≤ ‖x - τ • g x - xStar‖ + ‖√(2 * τ) • z‖ := norm_add_le _ _
      _ = ‖x - τ • g x - xStar‖ + √(2 * τ) * ‖z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hcomp_int : Integrable (fun z : Euc(d) ↦ Real.exp ‖T z - xStar‖)
      (stdGaussian (Euc(d))) :=
    hdom.mono' (hV_cont.comp hT_cont).aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt z)
  have hmap_int : Integrable (fun y : Euc(d) ↦ Real.exp ‖y - xStar‖)
      ((stdGaussian (Euc(d))).map T) :=
    (integrable_map_measure hV_cont.aestronglyMeasurable hT_cont.measurable.aemeasurable).2
      hcomp_int
  refine ⟨hmap_int, ?_⟩
  rw [integral_map hT_cont.measurable.aemeasurable hV_cont.aestronglyMeasurable]
  calc ∫ z : Euc(d), Real.exp ‖T z - xStar‖ ∂(stdGaussian (Euc(d)))
      ≤ ∫ z : Euc(d), Real.exp ‖x - τ • g x - xStar‖ * Real.exp (√(2 * τ) * ‖z‖)
          ∂(stdGaussian (Euc(d))) := integral_mono hcomp_int hdom hpt
    _ = Real.exp ‖x - τ • g x - xStar‖ *
          ∫ z : Euc(d), Real.exp (√(2 * τ) * ‖z‖) ∂(stdGaussian (Euc(d))) :=
        integral_const_mul _ _
    _ ≤ Real.exp ‖x - τ • g x - xStar‖ * (2 * Real.exp (√(2 * τ) ^ 2 / 2)) ^ d := by
        gcongr
        exact integral_exp_mul_norm_stdGaussian_le (Real.sqrt_nonneg _)
    _ = Real.exp ‖x - τ • g x - xStar‖ * (2 * Real.exp τ) ^ d := by
        rw [Real.sq_sqrt (by positivity), show 2 * τ / 2 = τ by ring]

/-- **Gaussian small-set Doeblin minorization** for `ulaKernel g τ`: on any closed ball
`Metric.closedBall xStar R` where measurable `g` satisfies `‖g x‖ ≤ B`, and for any `0 < τ`,
there exist `α > 0` and a probability measure `ν` on `Euc(d)` such that
`IsSmallSetDoeblinMinorized (ulaKernel g τ) (Metric.closedBall xStar R) α ν`. -/
theorem isSmallSetDoeblinMinorized_ulaKernel {d : ℕ} {g : Euc(d) → Euc(d)} (hg : Measurable g)
    {τ : ℝ} (hτ : 0 < τ) (xStar : Euc(d)) {R B : ℝ}
    (hg_bd : ∀ x ∈ Metric.closedBall xStar R, ‖g x‖ ≤ B) :
    ∃ α > (0 : ℝ), ∃ ν : Measure (Euc(d)),
      IsSmallSetDoeblinMinorized (ulaKernel g τ) (Metric.closedBall xStar R) α ν := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1 / 2, by norm_num, Measure.dirac (0 : Euc(0)), ?_⟩
    rw [isSmallSetDoeblinMinorized_iff]
    refine ⟨by norm_num, inferInstance, fun x hx A hA ↦ ?_⟩
    rcases Set.eq_empty_or_nonempty A with rfl | ⟨a, ha⟩
    · simp
    · have hAu : A = Set.univ := Set.eq_univ_of_forall fun z ↦ by rwa [Subsingleton.elim z a]
      rw [hAu]
      simp only [measure_univ, mul_one]
      exact ENNReal.ofReal_le_one.2 (by norm_num)
  let S : Matrix (Fin d) (Fin d) ℝ := (2 * τ) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hS_inv : S⁻¹ = (2 * τ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ (by positivity),
      one_smul]
  have hK₀_pos : 0 < volume (Metric.closedBall xStar 1) :=
    (Metric.measure_ball_pos volume xStar one_pos).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hK₀_lt_top : volume (Metric.closedBall xStar 1) < ∞ := measure_closedBall_lt_top
  let v₀ : ℝ := (volume (Metric.closedBall xStar 1)).toReal
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos hK₀_pos.ne' hK₀_lt_top.ne
  let ν : Measure (Euc(d)) :=
    (volume (Metric.closedBall xStar 1))⁻¹ • volume.restrict (Metric.closedBall xStar 1)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp [ν]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hK₀_pos.ne' hK₀_lt_top.ne]
  let M₁ : ℝ := 1 + R + τ * B
  let c_det : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc_det_pos : 0 < c_det :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS.det_pos _)
  let c_min : ℝ := c_det * Real.exp (-M₁ ^ 2 / (4 * τ))
  have hc_min_pos : 0 < c_min := mul_pos hc_det_pos (Real.exp_pos _)
  let α : ℝ := c_min * v₀
  have hα_pos : 0 < α := mul_pos hc_min_pos hv₀_pos
  refine ⟨α, hα_pos, ν, ?_⟩
  rw [isSmallSetDoeblinMinorized_iff]
  refine ⟨hα_pos.le, hν_prob, fun x hx A hA ↦ ?_⟩
  rw [ulaKernel_apply_of_measurable hg hτ.le x,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS (x - τ • g x),
    withDensity_apply _ hA]
  have hx_norm : ‖x - xStar‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hgx_norm : ‖g x‖ ≤ B := hg_bd x hx
  have hc_min_le : ∀ y ∈ Metric.closedBall xStar 1,
      ENNReal.ofReal c_min ≤
        TauCeti.Probability.multivariateGaussianPDF (x - τ • g x) S y := by
    intro y hy
    have hy_norm : ‖y - xStar‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hdiff_le : ‖y - (x - τ • g x)‖ ≤ M₁ := by
      calc ‖y - (x - τ • g x)‖ = ‖(y - xStar) - (x - xStar) + τ • g x‖ := by abel_nf
        _ ≤ ‖(y - xStar) - (x - xStar)‖ + ‖τ • g x‖ := norm_add_le _ _
        _ ≤ (‖y - xStar‖ + ‖x - xStar‖) + τ * ‖g x‖ := by
            rw [norm_smul, Real.norm_of_nonneg hτ.le]; gcongr; exact norm_sub_le _ _
        _ ≤ 1 + R + τ * B := by gcongr
    have hquad : ⟪y - (x - τ • g x), S⁻¹.toEuclideanLin (y - (x - τ • g x))⟫ / 2 ≤
        M₁ ^ 2 / (4 * τ) := by
      rw [hS_inv, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hsq : ‖y - (x - τ • g x)‖ ^ 2 ≤ M₁ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
      calc (2 * τ)⁻¹ * ‖y - (x - τ • g x)‖ ^ 2 / 2
          = ‖y - (x - τ • g x)‖ ^ 2 / (4 * τ) := by ring
        _ ≤ M₁ ^ 2 / (4 * τ) := by gcongr
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
    dsimp [c_min, c_det]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc_det_pos.le
    rw [neg_div, neg_div]
    exact neg_le_neg hquad
  have hint_mono :
      ENNReal.ofReal c_min * volume (A ∩ Metric.closedBall xStar 1) ≤
        ∫⁻ y in A ∩ Metric.closedBall xStar 1,
          TauCeti.Probability.multivariateGaussianPDF (x - τ • g x) S y ∂volume := by
    have hconst : ENNReal.ofReal c_min * volume (A ∩ Metric.closedBall xStar 1) =
        ∫⁻ _ in A ∩ Metric.closedBall xStar 1, ENNReal.ofReal c_min ∂volume := by
      rw [setLIntegral_const]
    rw [hconst]
    exact setLIntegral_mono_ae' (hA.inter measurableSet_closedBall)
      (.of_forall fun y hy ↦ hc_min_le y hy.2)
  have hlhs_eq : ENNReal.ofReal α * ν A =
      ENNReal.ofReal c_min * volume (A ∩ Metric.closedBall xStar 1) := by
    dsimp [ν]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA,
      show α = c_min * v₀ from rfl, ENNReal.ofReal_mul hc_min_pos.le,
      ENNReal.ofReal_toReal hK₀_lt_top.ne, mul_assoc]
    congr 1
    rw [← mul_assoc, ENNReal.mul_inv_cancel hK₀_pos.ne' hK₀_lt_top.ne, one_mul]
  rw [hlhs_eq]
  exact hint_mono.trans (lintegral_mono_set inter_subset_left)

end GaussianAndDoeblin

/-! ### 3. Geometric Ergodicity for Arbitrary $t > 0$ (`prop:ergodic1`) -/

section ErgodicArbitraryT

/-- **Discrete-time geometric ergodicity for arbitrary $t > 0$** (`prop:ergodic1`,
`main.tex:547-619`): under `StandingPotential F G`, `RegularAssumptions F G ρG M tmax`, and
superexponentiality of either $G$ or $F$, for every $t > 0$ there exists $\tau_{\max} > 0$ such
that for all $\tau \in (0, \tau_{\max})$, the DAZ ULA Markov kernel `dazKernel F G t τ` admits a
unique invariant probability measure $\pi_\tau^t$ with exponential moment
$\int \exp \|y - x^*\| \,\mathrm{d}\pi_\tau^t < \infty$ and converges geometrically in both
`weightedTVDist (fun y ↦ 1 + Real.exp ‖y - xStar‖)` and `tvDist`. -/
theorem prop_ergodic1 {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (ht : 0 < t) (hs : IsSuperexponential G ∨ IsSuperexponential F) :
    ∃ τMax > (0 : ℝ), ∀ τ ∈ Ioo (0 : ℝ) τMax,
      ∃ (piStat : Measure (Euc(d))) (xStar : Euc(d)),
        IsProbabilityMeasure piStat ∧ (dazKernel F G t τ).Invariant piStat ∧
        (∀ pi' : Measure (Euc(d)), IsProbabilityMeasure pi' →
          (dazKernel F G t τ).Invariant pi' → pi' = piStat) ∧
        Integrable (fun y : Euc(d) ↦ Real.exp ‖y - xStar‖) piStat ∧
        ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ M0 > (0 : ℝ), ∀ (x₀ : Euc(d)) (k : ℕ),
          weightedTVDist (fun y ↦ 1 + Real.exp ‖y - xStar‖)
            ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀) piStat ≤
              M0 * (1 + Real.exp ‖x₀ - xStar‖) * lam ^ k ∧
          tvDist ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀)
            piStat ≤ M0 * (1 + Real.exp ‖x₀ - xStar‖) * lam ^ k := by
  have hStand' := hStand
  have hAss' := hAss
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨_, ⟨_, hG_wc⟩, _, _, _⟩
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG_wc
  have hg_meas : Measurable (dazDrift F G t) := measurable_dazDrift F hG_cont hG0 ht
  obtain ⟨xStar, ρU, MρU, Rdiff, _, hρU, hMρU, _, _, _, _, hgrad_drift⟩ :=
    isSuperexponential_dazPotential hStand' hAss' ht hs
  obtain ⟨L, C, hL, hC, hdrift_lin⟩ := norm_dazDrift_le_linear hStand' hAss' ht xStar
  let τMax : ℝ := min (1 / ρU) (ρU / (2 * L ^ 2 + 1))
  have hτMax_pos : 0 < τMax := lt_min (by positivity) (by positivity)
  refine ⟨τMax, hτMax_pos, fun τ ⟨hτ_pos, hτ_lt⟩ ↦ ?_⟩
  have hτρ : τ * ρU < 1 := by
    have h1 : τ < 1 / ρU := hτ_lt.trans_le (min_le_left _ _)
    exact (lt_div_iff₀ hρU).1 h1
  have hτL : 2 * τ * L ^ 2 ≤ ρU := by
    have h1 : τ < ρU / (2 * L ^ 2 + 1) := hτ_lt.trans_le (min_le_right _ _)
    have h2 : τ * (2 * L ^ 2 + 1) < ρU := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [sq_nonneg L]
  let A_d : ℝ := (2 * Real.exp τ) ^ d
  have hA_pos : 0 < A_d := by positivity
  let Mρ_eff : ℝ := max MρU (Rdiff + ‖xStar‖)
  let K₀ : ℝ := max Mρ_eff (√(4 * τ * C ^ 2 / ρU) + 1)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let K₁ : ℝ := max K₀ (4 * Real.log (2 * A_d + 1) / (τ * ρU) + 1)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le hK₀_pos (le_max_left _ _)
  let V : Euc(d) → ℝ := fun y ↦ Real.exp ‖y - xStar‖
  have hV_meas : Measurable V := (Real.continuous_exp.comp
    (continuous_id.sub continuous_const).norm).measurable
  have hV_nonneg : ∀ y, 0 ≤ V y := fun y ↦ (Real.exp_pos _).le
  have hV_one_le : ∀ y, 1 ≤ V y := fun y ↦ Real.one_le_exp (norm_nonneg _)
  let K_drift : ℝ := Real.exp (K₁ + τ * (L * K₁ + C)) * A_d
  have hK_drift_pos : 0 < K_drift := by positivity
  have hdrift_cond : ∀ x : Euc(d),
      Integrable V (dazKernel F G t τ x) ∧ ∫ y, V y ∂(dazKernel F G t τ x) ≤
        (1 / 2 : ℝ) * V x + K_drift := by
    intro x
    have h_base := integrable_and_integral_exp_norm_ulaKernel_le hg_meas hτ_pos.le x xStar
    refine ⟨h_base.1, h_base.2.trans ?_⟩
    change Real.exp ‖x - τ • dazDrift F G t x - xStar‖ * A_d ≤ (1 / 2 : ℝ) * V x + K_drift
    by_cases hx : K₁ < ‖x - xStar‖
    · have hx_K₀ : K₀ < ‖x - xStar‖ := (le_max_left _ _).trans_lt hx
      have hx_eff : Mρ_eff < ‖x - xStar‖ := (le_max_left _ _).trans_lt hx_K₀
      have hx_Mρ : MρU < ‖x - xStar‖ := (le_max_left _ _).trans_lt hx_eff
      have hx_Rdiff : Rdiff < ‖x‖ := by
        have h1 : Rdiff + ‖xStar‖ < ‖x - xStar‖ := (le_max_right _ _).trans_lt hx_eff
        have h2 := norm_sub_le x xStar
        linarith
      have h_inner : ρU * ‖x - xStar‖ ^ 2 ≤ ⟪dazDrift F G t x, x - xStar⟫ :=
        (hgrad_drift x hx_Rdiff).2 hx_Mρ
      have h_lin := hdrift_lin x
      have h_norm_sq : ‖dazDrift F G t x‖ ^ 2 ≤
          2 * L ^ 2 * ‖x - xStar‖ ^ 2 + 2 * C ^ 2 := by
        have h1 : ‖dazDrift F G t x‖ ^ 2 ≤ (L * ‖x - xStar‖ + C) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h_lin 2
        have h2 : (L * ‖x - xStar‖ - C) ^ 2 ≥ 0 := sq_nonneg _
        linarith [show 2 * L ^ 2 * ‖x - xStar‖ ^ 2 + 2 * C ^ 2 - (L * ‖x - xStar‖ + C) ^ 2 =
          (L * ‖x - xStar‖ - C) ^ 2 by ring]
      have h_tail : 2 * τ ^ 2 * C ^ 2 ≤ (τ * ρU / 2) * ‖x - xStar‖ ^ 2 := by
        have hrt : √(4 * τ * C ^ 2 / ρU) < ‖x - xStar‖ := by
          have h1 : √(4 * τ * C ^ 2 / ρU) + 1 ≤ K₀ := le_max_right _ _
          linarith
        have hsq : 4 * τ * C ^ 2 / ρU ≤ ‖x - xStar‖ ^ 2 := by
          have h0 : 0 ≤ 4 * τ * C ^ 2 / ρU := by positivity
          calc 4 * τ * C ^ 2 / ρU = √(4 * τ * C ^ 2 / ρU) ^ 2 := (Real.sq_sqrt h0).symm
            _ ≤ ‖x - xStar‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt.le 2
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ τ * ρU / 2)
        have hlhs : (τ * ρU / 2) * (4 * τ * C ^ 2 / ρU) = 2 * τ ^ 2 * C ^ 2 := by
          field_simp [hρU.ne']; ring
        linarith
      have h_step_sq : ‖x - τ • dazDrift F G t x - xStar‖ ^ 2 ≤
          ((1 - τ * ρU / 4) * ‖x - xStar‖) ^ 2 := by
        have hrew : x - τ • dazDrift F G t x - xStar =
            (x - xStar) - τ • dazDrift F G t x := by abel
        rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ_pos.le,
          real_inner_smul_right, real_inner_comm]
        have h_tauL : τ ^ 2 * (2 * L ^ 2 * ‖x - xStar‖ ^ 2) ≤
            (τ * ρU) * ‖x - xStar‖ ^ 2 := by
          have hmul : 2 * τ * L ^ 2 ≤ ρU := hτL
          have hnn : 0 ≤ τ * ‖x - xStar‖ ^ 2 := by positivity
          nlinarith
        have h_quad_le : ‖x - xStar‖ ^ 2 - 2 * (τ * ⟪dazDrift F G t x, x - xStar⟫) +
            (τ * ‖dazDrift F G t x‖) ^ 2 ≤ (1 - τ * ρU / 2) * ‖x - xStar‖ ^ 2 := by
          have h_in : 2 * τ * ρU * ‖x - xStar‖ ^ 2 ≤ 2 * (τ * ⟪dazDrift F G t x, x - xStar⟫) := by
            nlinarith
          have h_sq_d : (τ * ‖dazDrift F G t x‖) ^ 2 = τ ^ 2 * ‖dazDrift F G t x‖ ^ 2 := by ring
          have h_d2 : τ ^ 2 * ‖dazDrift F G t x‖ ^ 2 ≤
              τ ^ 2 * (2 * L ^ 2 * ‖x - xStar‖ ^ 2 + 2 * C ^ 2) := by gcongr
          linarith
        have h_sq_ge : (1 - τ * ρU / 2) * ‖x - xStar‖ ^ 2 ≤
            ((1 - τ * ρU / 4) * ‖x - xStar‖) ^ 2 := by
          have hdiff : ((1 - τ * ρU / 4) * ‖x - xStar‖) ^ 2 -
              (1 - τ * ρU / 2) * ‖x - xStar‖ ^ 2 =
              (τ * ρU / 4 * ‖x - xStar‖) ^ 2 := by ring
          linarith [sq_nonneg (τ * ρU / 4 * ‖x - xStar‖)]
        exact h_quad_le.trans h_sq_ge
      have h_step_le : ‖x - τ • dazDrift F G t x - xStar‖ ≤
          (1 - τ * ρU / 4) * ‖x - xStar‖ :=
        le_of_pow_le_pow_left₀ (by norm_num)
          (mul_nonneg (by linarith) (norm_nonneg _)) h_step_sq
      have h_sub_le : ‖x - τ • dazDrift F G t x - xStar‖ ≤
          ‖x - xStar‖ - (τ * ρU / 4) * K₁ := by
        have h1 : (τ * ρU / 4) * K₁ ≤ (τ * ρU / 4) * ‖x - xStar‖ :=
          mul_le_mul_of_nonneg_left hx.le (by positivity)
        linarith
      have h_log_le : Real.log (2 * A_d + 1) ≤ (τ * ρU / 4) * K₁ := by
        have h1 : 4 * Real.log (2 * A_d + 1) / (τ * ρU) ≤ K₁ := by
          exact (le_trans (by linarith) (le_max_right K₀ _))
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ τ * ρU / 4)
        have heq : (τ * ρU / 4) * (4 * Real.log (2 * A_d + 1) / (τ * ρU)) =
            Real.log (2 * A_d + 1) := by field_simp [hτ_pos.ne', hρU.ne']
        linarith
      have h_exp_dec : Real.exp (-((τ * ρU / 4) * K₁)) * A_d ≤ 1 / 2 := by
        have h1 : Real.exp (-((τ * ρU / 4) * K₁)) ≤ Real.exp (-Real.log (2 * A_d + 1)) :=
          Real.exp_le_exp.2 (neg_le_neg h_log_le)
        rw [Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity)] at h1
        rw [Real.exp_neg]
        have h2 : (2 * A_d + 1)⁻¹ * A_d ≤ 1 / 2 := by
          rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith
        exact (mul_le_mul_of_nonneg_right h1 hA_pos.le).trans h2
      calc Real.exp ‖x - τ • dazDrift F G t x - xStar‖ * A_d
          ≤ Real.exp (‖x - xStar‖ - (τ * ρU / 4) * K₁) * A_d := by gcongr
        _ = (Real.exp (-((τ * ρU / 4) * K₁)) * A_d) * V x := by
            rw [sub_eq_add_neg, Real.exp_add]; dsimp [V]; ring
        _ ≤ (1 / 2 : ℝ) * V x := by gcongr
        _ ≤ (1 / 2 : ℝ) * V x + K_drift := le_add_of_nonneg_right hK_drift_pos.le
    · push Not at hx
      have hx_bd : ‖x - τ • dazDrift F G t x - xStar‖ ≤ K₁ + τ * (L * K₁ + C) := by
        have h1 := hdrift_lin x
        calc ‖x - τ • dazDrift F G t x - xStar‖
            = ‖(x - xStar) - τ • dazDrift F G t x‖ := by abel_nf
          _ ≤ ‖x - xStar‖ + ‖τ • dazDrift F G t x‖ := norm_sub_le _ _
          _ = ‖x - xStar‖ + τ * ‖dazDrift F G t x‖ := by
              rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
          _ ≤ K₁ + τ * (L * K₁ + C) := by gcongr; exact h1.trans (by gcongr)
      have hK_le : Real.exp ‖x - τ • dazDrift F G t x - xStar‖ * A_d ≤ K_drift := by
        dsimp [K_drift]; gcongr
      exact hK_le.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hV_nonneg x)))
  let R_small : ℝ := 2 * K_drift / (1 - (1 / 2 : ℝ)) + 1
  have hR_small_gt : 2 * K_drift / (1 - (1 / 2 : ℝ)) < R_small := by dsimp [R_small]; linarith
  have hR_small_pos : 0 < R_small := by positivity
  let R_ball : ℝ := max 0 (Real.log R_small)
  let B_ball : ℝ := L * R_ball + C
  have h_ball_bd : ∀ x ∈ Metric.closedBall xStar R_ball, ‖dazDrift F G t x‖ ≤ B_ball := by
    intro x hx
    have hxn : ‖x - xStar‖ ≤ R_ball := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    exact (hdrift_lin x).trans (by dsimp [B_ball]; gcongr)
  obtain ⟨α, hα_pos, ν, hmin_ball⟩ := isSmallSetDoeblinMinorized_ulaKernel
    hg_meas hτ_pos xStar h_ball_bd
  have hmin_sub : {x : Euc(d) | V x ≤ R_small} ⊆ Metric.closedBall xStar R_ball := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖x - xStar‖ ≤ Real.log R_small := by
      rw [← Real.log_exp ‖x - xStar‖]
      exact Real.log_le_log (Real.exp_pos _) hx
    exact h1.trans (le_max_right _ _)
  have hmin : IsSmallSetDoeblinMinorized (dazKernel F G t τ) {x : Euc(d) | V x ≤ R_small} α ν :=
    hmin_ball.mono_set hmin_sub
  obtain ⟨piStat, hpi_prob, hpi_inv, hpi_uniq, hVpi, _, M0, hM0, lam, hlam, hgeom⟩ :=
    existsUnique_invariant_geometric_ergodic_of_drift_minorization hV_meas hV_nonneg
      (by norm_num) (by norm_num) hK_drift_pos.le hR_small_gt hα_pos hdrift_cond hmin
  refine ⟨piStat, xStar, hpi_prob, hpi_inv, hpi_uniq, hVpi, lam, hlam, M0, hM0, fun x₀ k ↦ ?_⟩
  have h_wtd := hgeom x₀ k
  refine ⟨h_wtd, ?_⟩
  have h_bind_eq : (dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀ =
      (dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀ :=
    Measure.dirac_bind (Kernel.measurable _) x₀
  rw [h_bind_eq]
  have hV_pow_int : ∀ m : ℕ,
      Integrable V ((dazKernel F G t τ ^ m : Kernel (Euc(d)) (Euc(d))) x₀) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      exact integrable_dirac' hV_meas.stronglyMeasurable (by simp)
    | succ n ih =>
      have hsucc : (dazKernel F G t τ ^ (n + 1) : Kernel (Euc(d)) (Euc(d))) x₀ =
          dazKernel F G t τ ∘ₘ ((dazKernel F G t τ ^ n : Kernel (Euc(d)) (Euc(d))) x₀) := by
        rw [pow_succ']
        exact Kernel.comp_apply _ _ _
      rw [hsucc, Measure.integrable_comp_iff hV_meas.aestronglyMeasurable]
      refine ⟨.of_forall fun y ↦ (hdrift_cond y).1, ?_⟩
      have hsm : AEStronglyMeasurable (fun y ↦ ∫ z, ‖V z‖ ∂(dazKernel F G t τ y))
          ((dazKernel F G t τ ^ n : Kernel (Euc(d)) (Euc(d))) x₀) :=
        hV_meas.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      have hdom : Integrable (fun y ↦ (1 / 2 : ℝ) * V y + K_drift)
          ((dazKernel F G t τ ^ n : Kernel (Euc(d)) (Euc(d))) x₀) :=
        (ih.const_mul _).add (integrable_const _)
      refine hdom.mono' hsm (.of_forall fun y ↦ ?_)
      have hnorm_eq : (∫ z, ‖V z‖ ∂(dazKernel F G t τ y)) = ∫ z, V z ∂(dazKernel F G t τ y) :=
        integral_congr_ae (.of_forall fun z ↦ by
          dsimp only
          rw [Real.norm_of_nonneg (hV_nonneg z)])
      rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ by positivity), hnorm_eq]
      exact (hdrift_cond y).2
  have h1V_pow : Integrable (fun y ↦ 1 + V y)
      ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀) :=
    (integrable_const 1).add (hV_pow_int k)
  have h1V_pi : Integrable (fun y ↦ 1 + V y) piStat := (integrable_const 1).add hVpi
  exact (tvDist_le_weightedTVDist (fun y ↦ by linarith [hV_nonneg y]) h1V_pow h1V_pi).trans
    h_wtd

end ErgodicArbitraryT

end Papers.arxiv_2503_22258
