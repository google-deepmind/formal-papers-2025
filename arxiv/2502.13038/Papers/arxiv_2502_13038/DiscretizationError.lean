module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13038.DiscretizationCea

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.L2Space

/-!
# hp-FEM Discretization Error Estimates for MPT Tensors and Commutators

This module formalizes Lemma 5.4, Theorem 5.5, and the discrete commutator error bounds of
Section 5.3 of P. D. Ledger, W. R. B. Lionheart, and J. Elgy, *"How far are two symmetric matrices
from commuting? With an application to object characterisation and identification in metal
detection"* (`arXiv:2502.13038v1`), under standard Lean axioms on genuine three-dimensional
$\mathbf{H}_0(\mathrm{curl}, \Omega)$ spaces, building on
`Papers.arxiv_2502_13038.DiscretizationCea`.

## Main declarations

* **Lemma 5.4 (Eqs. (65), (66a)–(66b))**:
  - `Papers.arxiv_2502_13038.abs_mptI_full_sub_le`,
    `Papers.arxiv_2502_13038.lemma_5_4_mptN0_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_4_mptR_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_4_mptI_shared_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_4_mptI_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_4_mptN0_hp_le`,
    `Papers.arxiv_2502_13038.lemma_5_4_mptR_hp_le`,
    `Papers.arxiv_2502_13038.lemma_5_4_mptI_shared_hp_le`,
    `Papers.arxiv_2502_13038.lemma_5_4_mptI_hp_le`,
    `Papers.arxiv_2502_13038.lemma_5_4_mptN0_alg_le`: discretization tensor error bounds for
    general convergence rates, exponential $hp$-refinement, and algebraic $h$-refinement.
* **Theorem 5.5 (Eqs. (68a), (69a)–(69b) & erratum counterexample)**:
  - `Papers.arxiv_2502_13038.thm_5_5_mptN0_full_error_le` (repaired Eq. (68a) without spurious
    $\nu$ factors), `Papers.arxiv_2502_13038.thm_5_5_mptR_full_error_le` (Eq. (69a)),
    `Papers.arxiv_2502_13038.thm_5_5_mptI_full_error_le` (Eq. (69b)).
  - `Papers.arxiv_2502_13038.thm_5_5_eq_36a_spurious_nu_counterexample`: genuine 3D Sobolev
    counterexample with $\tilde{\boldsymbol{\theta}}^{(0)} \in X$ showing the printed $\nu$
    factors in Eq. (68a) fail for small $\nu > 0$.
* **Discrete commutator error estimates (lines 1132–1140)**:
  - `Papers.arxiv_2502_13038.mptCommZ_full_error_le`,
    `Papers.arxiv_2502_13038.mptCommZ0_full_error_le`,
    `Papers.arxiv_2502_13038.mptCommZtilde_full_error_le`, and
    `Papers.arxiv_2502_13038.mptCommZ_line_1135_typo_counterexample`.

## Source correspondence

Corresponds to `arXiv:2502.13038v1` (`mptnumanalpaperv8.tex`),
Section 5.3 (lines 1043–1142): Lemma 5.4 (Eqs. (65), (66a)–(66b)), Theorem 5.5
(Eqs. (68a), (69a)–(69b)), and discrete commutator bounds.

## Formalization Notes

* Theorem 5.5 Eq. (68a) (line 1098) prints spurious factors of $\nu$
  in the regularization term $C_1 \varepsilon \nu \alpha^3 (\varepsilon \nu + \cdots)$, which
  fails as $\nu \to 0^+$ since $\mathcal{N}^{(0)}$ and $\mathcal{N}^{(0),hp}$ are independent of
  $\nu$ (`thm_5_5_eq_36a_spurious_nu_counterexample`).
* Line 1135 prints $\mathcal{Z}^{hp}(\nu) := [\mathcal{N}^{(0),hp}, \mathcal{I}^{hp}(\nu)]$,
  accidentally duplicating $\mathcal{Z}^{(0),hp}(\nu)$; the intended commutator is
  $[\mathcal{R}^{hp}(\nu), \mathcal{I}^{hp}(\nu)]$ (`mptCommZ_line_1135_typo_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13038

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Lemma 5.4: Intermediate Tensor Difference Bounds & Exponential / Algebraic Rates -/

private lemma l2NormOn_sub_theta0Total {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    {θ0Tildeε θ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    (h0ε : ∀ k, MemLp (θ0Tildeε k) 2 (volume.restrict Ω))
    (h0hp : ∀ k, MemLp (θ0Tildehp k) 2 (volume.restrict Ω))
    (curlθ0Tildeε curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C) (k : Fin 3) :
    l2NormOn B (theta0Total θ0Tildeε k - theta0Total θ0Tildehp k) ≤
      hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) := by
  have heq : theta0Total θ0Tildeε k - theta0Total θ0Tildehp k = θ0Tildeε k - θ0Tildehp k := by
    ext ξ; simp [theta0Total_apply]
  rw [heq]
  exact l2NormOn_subset_le_hcurlNormOn hsub ((h0ε k).sub (h0hp k))
    (curlθ0Tildeε k - curlθ0Tildehp k)

/-- General Cauchy–Schwarz entrywise bound for `mptIMatrix` when both the magnetostatic
background $\tilde{\boldsymbol{\theta}}^{(0)}$ and the eddy-current field
$\boldsymbol{\theta}^{(1)}$ are discretized ($\mathcal{I}^\varepsilon - \mathcal{I}^{hp}$). -/
theorem abs_mptI_full_sub_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    {θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k)) (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tildeε θ1ε - mptIMatrix B α ν θ0Tildehp θ1hp) i j| ≤
      (α ^ 3 / 4) * ν *
        ((hcurlNormOn Ω (θ1ε i - θ1hp i) (curlθ1ε i - curlθ1hp i) +
            hcurlNormOn Ω (θ0Tildeε i - θ0Tildehp i) (curlθ0Tildeε i - curlθ0Tildehp i)) *
          (hcurlNormOn Ω (θ1ε j - θ1hp j) (curlθ1ε j - curlθ1hp j) +
            hcurlNormOn Ω (θ0Tildeε j - θ0Tildehp j) (curlθ0Tildeε j - curlθ0Tildehp j)) +
          (hcurlNormOn Ω (θ1ε i - θ1hp i) (curlθ1ε i - curlθ1hp i) +
            hcurlNormOn Ω (θ0Tildeε i - θ0Tildehp i) (curlθ0Tildeε i - curlθ0Tildehp i)) *
            (l2NormOn B (theta0Total θ0Tildehp j) + l2NormOn B (θ1hp j)) +
          (hcurlNormOn Ω (θ1ε j - θ1hp j) (curlθ1ε j - curlθ1hp j) +
            hcurlNormOn Ω (θ0Tildeε j - θ0Tildehp j) (curlθ0Tildeε j - curlθ0Tildehp j)) *
            (l2NormOn B (theta0Total θ0Tildehp i) + l2NormOn B (θ1hp i))) := by
  let uε : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ θ1ε k ξ + theta0Total θ0Tildeε k ξ
  let uhp : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ θ1hp k ξ + theta0Total θ0Tildehp k ξ
  let d : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ uε k ξ - uhp k ξ
  have h1εB (k : Fin 3) : MemLp (θ1ε k) 2 (volume.restrict B) :=
    (hθ1ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1hpB (k : Fin 3) : MemLp (θ1hp k) 2 (volume.restrict B) :=
    (hθ1hp k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h0εB (k : Fin 3) : MemLp (theta0Total θ0Tildeε k) 2 (volume.restrict B) := by
    rw [show theta0Total θ0Tildeε k = θ0Tildeε k + coordCrossField k from
      funext (theta0Total_apply θ0Tildeε k)]
    exact ((hθ0ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
      (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField k).continuous)
  have h0hpB (k : Fin 3) : MemLp (theta0Total θ0Tildehp k) 2 (volume.restrict B) := by
    rw [show theta0Total θ0Tildehp k = θ0Tildehp k + coordCrossField k from
      funext (theta0Total_apply θ0Tildehp k)]
    exact ((hθ0hp k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
      (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField k).continuous)
  have huεB (k : Fin 3) : MemLp (uε k) 2 (volume.restrict B) := (h1εB k).add (h0εB k)
  have huhpB (k : Fin 3) : MemLp (uhp k) 2 (volume.restrict B) := (h1hpB k).add (h0hpB k)
  have hdB (k : Fin 3) : MemLp (d k) 2 (volume.restrict B) := (huεB k).sub (huhpB k)
  have hint (f g : Euclid3 → Vec3C) (hf : MemLp f 2 (volume.restrict B))
      (hg : MemLp g 2 (volume.restrict B)) :
      Integrable (fun ξ ↦ ν * RCLike.re ⟪f ξ, g ξ⟫_ℂ) (volume.restrict B) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hf.integrable_inner hg)).const_mul ν
  have h3_eq : (∫ ξ in B, ν * RCLike.re ⟪uε i ξ, uε j ξ⟫_ℂ) -
      (∫ ξ in B, ν * RCLike.re ⟪uhp i ξ, uhp j ξ⟫_ℂ) =
      (∫ ξ in B, ν * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪d i ξ, uhp j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪uhp i ξ, d j ξ⟫_ℂ) := by
    let f1 : Euclid3 → ℝ := fun ξ ↦ ν * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ
    let f2 : Euclid3 → ℝ := fun ξ ↦ ν * RCLike.re ⟪d i ξ, uhp j ξ⟫_ℂ
    let f3 : Euclid3 → ℝ := fun ξ ↦ ν * RCLike.re ⟪uhp i ξ, d j ξ⟫_ℂ
    have hi1 : Integrable f1 (volume.restrict B) := hint (d i) (d j) (hdB i) (hdB j)
    have hi2 : Integrable f2 (volume.restrict B) := hint (d i) (uhp j) (hdB i) (huhpB j)
    have hi3 : Integrable f3 (volume.restrict B) := hint (uhp i) (d j) (huhpB i) (hdB j)
    have hpt : (∫ ξ in B, (ν * RCLike.re ⟪uε i ξ, uε j ξ⟫_ℂ -
        ν * RCLike.re ⟪uhp i ξ, uhp j ξ⟫_ℂ)) =
        ∫ ξ in B, ((f1 + f2) + f3) ξ := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [f1, f2, f3, Pi.add_apply]
      have hsi : uε i ξ = d i ξ + uhp i ξ := by simp [d]
      have hsj : uε j ξ = d j ξ + uhp j ξ := by simp [d]
      rw [hsi, hsj]
      simp only [inner_add_left, inner_add_right, map_add (RCLike.re (K := ℂ))]
      ring
    exact (integral_sub (hint (uε i) (uε j) (huεB i) (huεB j))
      (hint (uhp i) (uhp j) (huhpB i) (huhpB j))).symm.trans
      (hpt.trans ((integral_add (hi1.add hi2) hi3).trans
        (congrArg (· + _) (integral_add hi1 hi2))))
  have hdiff : (mptIMatrix B α ν θ0Tildeε θ1ε - mptIMatrix B α ν θ0Tildehp θ1hp) i j =
      (α ^ 3 / 4) * ((∫ ξ in B, ν * RCLike.re ⟪uε i ξ, uε j ξ⟫_ℂ) -
        (∫ ξ in B, ν * RCLike.re ⟪uhp i ξ, uhp j ξ⟫_ℂ)) := by
    simp only [Matrix.sub_apply, mptIMatrix_apply, uε, uhp]; ring
  rw [hdiff, h3_eq, abs_mul, abs_of_pos (by positivity : 0 < α ^ 3 / 4)]
  have hw : ∀ ξ : Euclid3, |ν| ≤ ν := fun _ ↦ (abs_of_pos hν).le
  have hb1 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hdB i) (hdB j)
  have hb2 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hdB i) (huhpB j)
  have hb3 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (huhpB i) (hdB j)
  have hd_le (k : Fin 3) : l2NormOn B (d k) ≤
      hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) +
        hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) := by
    have hdsplit : d k = (θ1ε k - θ1hp k) + (theta0Total θ0Tildeε k - theta0Total θ0Tildehp k) := by
      ext ξ; simp [d, uε, uhp, theta0Total_apply]; abel
    rw [hdsplit]
    have htri := l2NormOn_add_le ((h1εB k).sub (h1hpB k)) ((h0εB k).sub (h0hpB k))
    have h1 := l2NormOn_subset_le_hcurlNormOn hsub ((hθ1ε k).1.sub (hθ1hp k).1)
      (curlθ1ε k - curlθ1hp k)
    have h0 := l2NormOn_sub_theta0Total hsub (fun m ↦ (hθ0ε m).1) (fun m ↦ (hθ0hp m).1)
      curlθ0Tildeε curlθ0Tildehp k
    exact htri.trans (add_le_add h1 h0)
  have huhp_le (k : Fin 3) : l2NormOn B (uhp k) ≤
      l2NormOn B (theta0Total θ0Tildehp k) + l2NormOn B (θ1hp k) := by
    have heq : uhp k = θ1hp k + theta0Total θ0Tildehp k := rfl
    rw [heq]
    exact (l2NormOn_add_le (h1hpB k) (h0hpB k)).trans_eq (add_comm _ _)
  have hp1 : l2NormOn B (d i) * l2NormOn B (d j) ≤
      (hcurlNormOn Ω (θ1ε i - θ1hp i) (curlθ1ε i - curlθ1hp i) +
          hcurlNormOn Ω (θ0Tildeε i - θ0Tildehp i) (curlθ0Tildeε i - curlθ0Tildehp i)) *
        (hcurlNormOn Ω (θ1ε j - θ1hp j) (curlθ1ε j - curlθ1hp j) +
          hcurlNormOn Ω (θ0Tildeε j - θ0Tildehp j) (curlθ0Tildeε j - curlθ0Tildehp j)) :=
    mul_le_mul (hd_le i) (hd_le j) (l2NormOn_nonneg _ _) (add_nonneg
      (hcurlNormOn_nonneg _ _ _) (hcurlNormOn_nonneg _ _ _))
  have hp2 : l2NormOn B (d i) * l2NormOn B (uhp j) ≤
      (hcurlNormOn Ω (θ1ε i - θ1hp i) (curlθ1ε i - curlθ1hp i) +
          hcurlNormOn Ω (θ0Tildeε i - θ0Tildehp i) (curlθ0Tildeε i - curlθ0Tildehp i)) *
        (l2NormOn B (theta0Total θ0Tildehp j) + l2NormOn B (θ1hp j)) :=
    mul_le_mul (hd_le i) (huhp_le j) (l2NormOn_nonneg _ _) (add_nonneg
      (hcurlNormOn_nonneg _ _ _) (hcurlNormOn_nonneg _ _ _))
  have hp3 : l2NormOn B (uhp i) * l2NormOn B (d j) ≤
      (hcurlNormOn Ω (θ1ε j - θ1hp j) (curlθ1ε j - curlθ1hp j) +
          hcurlNormOn Ω (θ0Tildeε j - θ0Tildehp j) (curlθ0Tildeε j - curlθ0Tildehp j)) *
        (l2NormOn B (theta0Total θ0Tildehp i) + l2NormOn B (θ1hp i)) := by
    rw [mul_comm (l2NormOn B (uhp i))]
    exact mul_le_mul (hd_le j) (huhp_le i) (l2NormOn_nonneg _ _) (add_nonneg
      (hcurlNormOn_nonneg _ _ _) (hcurlNormOn_nonneg _ _ _))
  have htri : ∀ a₁ a₂ a₃ : ℝ, |a₁ + a₂ + a₃| ≤ |a₁| + |a₂| + |a₃| := fun a₁ a₂ a₃ ↦
    (abs_add_le (a₁ + a₂) a₃).trans (add_le_add (abs_add_le a₁ a₂) le_rfl)
  refine (mul_le_mul_of_nonneg_left
    ((htri _ _ _).trans (add_le_add (add_le_add hb1 hb2) hb3)) (by positivity)).trans ?_
  calc (α ^ 3 / 4) * (ν * l2NormOn B (d i) * l2NormOn B (d j) +
        ν * l2NormOn B (d i) * l2NormOn B (uhp j) +
        ν * l2NormOn B (uhp i) * l2NormOn B (d j))
      = (α ^ 3 / 4) * ν * (l2NormOn B (d i) * l2NormOn B (d j) +
          l2NormOn B (d i) * l2NormOn B (uhp j) + l2NormOn B (uhp i) * l2NormOn B (d j)) := by
          ring
    _ ≤ (α ^ 3 / 4) * ν * _ :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp1 hp2) hp3) (by positivity)

/-- General convergence-rate bound for $\mathcal{N}^{(0),\varepsilon} - \mathcal{N}^{(0),hp}$
parameterized by an arbitrary scalar rate $r \ge 0$, unifying algebraic $h$-refinement (`lines
1031–1033`) and exponential $hp$-refinement (`Eq. (64)`). -/
theorem lemma_5_4_mptN0_rate_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr k₀ r : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hk₀ : 0 ≤ k₀) (hr : 0 ≤ r)
    {θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      k₀ * r) (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tildeε - mptN0Matrix B Ω α μr curlθ0Tildehp) i j| ≤
      ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₀ ^ 2) k₀) * r *
        (r + l2NormOn Ω (curlθ0Tildehp i) + l2NormOn Ω (curlθ0Tildehp j)) := by
  have hm_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hd_le (k : Fin 3) : l2NormOn Ω (curlθ0Tildeε k - curlθ0Tildehp k) ≤ k₀ * r :=
    (l2NormOn_curl_le_hcurlNormOn Ω _ _).trans (herr₀ k)
  refine (abs_mptN0Matrix_sub_three_term_le hB hα hμr
    (fun k ↦ (hθ0ε k).2.1) (fun k ↦ (hθ0hp k).2.1) i j).trans ?_
  let K := max (k₀ ^ 2) k₀
  have hK1 : k₀ ^ 2 ≤ K := le_max_left _ _
  have hK2 : k₀ ≤ K := le_max_right _ _
  have hq : l2NormOn Ω (curlθ0Tildeε i - curlθ0Tildehp i) *
      l2NormOn Ω (curlθ0Tildeε j - curlθ0Tildehp j) ≤ K * r ^ 2 := by
    calc _ ≤ (k₀ * r) * (k₀ * r) :=
          mul_le_mul (hd_le i) (hd_le j) (l2NormOn_nonneg _ _) (by positivity)
      _ = k₀ ^ 2 * r ^ 2 := by ring
      _ ≤ K * r ^ 2 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg r)
  have hl1 : l2NormOn Ω (curlθ0Tildeε i - curlθ0Tildehp i) * l2NormOn Ω (curlθ0Tildehp j) ≤
      K * r * l2NormOn Ω (curlθ0Tildehp j) :=
    mul_le_mul_of_nonneg_right ((hd_le i).trans (mul_le_mul_of_nonneg_right hK2 hr))
      (l2NormOn_nonneg _ _)
  have hl2 : l2NormOn Ω (curlθ0Tildeε j - curlθ0Tildehp j) * l2NormOn Ω (curlθ0Tildehp i) ≤
      K * r * l2NormOn Ω (curlθ0Tildehp i) :=
    mul_le_mul_of_nonneg_right ((hd_le j).trans (mul_le_mul_of_nonneg_right hK2 hr))
      (l2NormOn_nonneg _ _)
  have hinner : l2NormOn Ω (curlθ0Tildeε i - curlθ0Tildehp i) *
        l2NormOn Ω (curlθ0Tildeε j - curlθ0Tildehp j) +
      l2NormOn Ω (curlθ0Tildeε i - curlθ0Tildehp i) * l2NormOn Ω (curlθ0Tildehp j) +
      l2NormOn Ω (curlθ0Tildeε j - curlθ0Tildehp j) * l2NormOn Ω (curlθ0Tildehp i) ≤
      K * r * (r + l2NormOn Ω (curlθ0Tildehp i) + l2NormOn Ω (curlθ0Tildehp j)) := by
    linarith [hq, hl1, hl2]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by dsimp [K]; ring)

/-- General convergence-rate bound for $\mathcal{R}^\varepsilon - \mathcal{R}^{hp}$. -/
theorem lemma_5_4_mptR_rate_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr k₁ r : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hk₁ : 0 ≤ k₁) (hr : 0 ≤ r)
    {θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤ k₁ * r)
    (i j : Fin 3) :
    |(mptRMatrix B Ω α μr curlθ1ε - mptRMatrix B Ω α μr curlθ1hp) i j| ≤
      ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₁ ^ 2) k₁) * r *
        (r + l2NormOn Ω (curlθ1hp i) + l2NormOn Ω (curlθ1hp j)) := by
  have heq : |(mptRMatrix B Ω α μr curlθ1ε - mptRMatrix B Ω α μr curlθ1hp) i j| =
      |(mptN0Matrix B Ω α μr curlθ1ε - mptN0Matrix B Ω α μr curlθ1hp) i j| := by
    simp only [Matrix.sub_apply, mptRMatrix_apply, mptN0Matrix_apply]
    rw [← abs_neg]; congr 1; ring
  rw [heq]
  exact lemma_5_4_mptN0_rate_le hB hα hμr hk₁ hr hθ1ε hθ1hp herr₁ i j

/-- General convergence-rate bound for $\mathcal{I}^\varepsilon - \mathcal{I}^{hp}$ with shared
background $\tilde{\boldsymbol{\theta}}^{(0),\varepsilon}$ (matching lines 1077–1088). -/
theorem lemma_5_4_mptI_shared_rate_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ν k₁ r : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hk₁ : 0 ≤ k₁) (hr : 0 ≤ r)
    {θ0Tildeε curlθ0Tildeε θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤ k₁ * r)
    (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tildeε θ1ε - mptIMatrix B α ν θ0Tildeε θ1hp) i j| ≤
      ((α ^ 3 / 4) * ν *
        max (k₁ ^ 2) (max (2 * k₁ * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildeε n)) k₁)) * r *
        (1 + r + l2NormOn B (θ1hp i) + l2NormOn B (θ1hp j)) := by
  have h0B (k : Fin 3) : MemLp (θ0Tildeε k) 2 (volume.restrict B) :=
    (hθ0ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1εB (k : Fin 3) : MemLp (θ1ε k) 2 (volume.restrict B) :=
    (hθ1ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1hpB (k : Fin 3) : MemLp (θ1hp k) 2 (volume.restrict B) :=
    (hθ1hp k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hd_le (k : Fin 3) : l2NormOn B (θ1ε k - θ1hp k) ≤ k₁ * r :=
    (l2NormOn_subset_le_hcurlNormOn hsub ((hθ1ε k).1.sub (hθ1hp k).1)
      (curlθ1ε k - curlθ1hp k)).trans (herr₁ k)
  refine (abs_mptIMatrix_sub_five_term_le hbddB hα hν h0B h1εB h1hpB i j).trans ?_
  let M₀ := ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildeε n)
  let K := max (k₁ ^ 2) (max (2 * k₁ * M₀) k₁)
  have hK1 : k₁ ^ 2 ≤ K := le_max_left _ _
  have hK0 : 2 * k₁ * M₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK2 : k₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hq : l2NormOn B (θ1ε i - θ1hp i) * l2NormOn B (θ1ε j - θ1hp j) ≤ K * r ^ 2 := by
    calc _ ≤ (k₁ * r) * (k₁ * r) :=
          mul_le_mul (hd_le i) (hd_le j) (l2NormOn_nonneg _ _) (by positivity)
      _ = k₁ ^ 2 * r ^ 2 := by ring
      _ ≤ K * r ^ 2 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg r)
  have h0_sum : l2NormOn B (theta0Total θ0Tildeε j) + l2NormOn B (theta0Total θ0Tildeε i) ≤
      2 * M₀ := by
    have hi : l2NormOn B (theta0Total θ0Tildeε i) ≤ M₀ :=
      Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ i)
    have hj : l2NormOn B (theta0Total θ0Tildeε j) ≤ M₀ :=
      Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ j)
    linarith
  have h_bg : l2NormOn B (θ1ε i - θ1hp i) * l2NormOn B (theta0Total θ0Tildeε j) +
      l2NormOn B (theta0Total θ0Tildeε i) * l2NormOn B (θ1ε j - θ1hp j) ≤ K * r := by
    have ha := mul_le_mul_of_nonneg_right (hd_le i) (l2NormOn_nonneg B (theta0Total θ0Tildeε j))
    have hb := mul_le_mul_of_nonneg_left (hd_le j) (l2NormOn_nonneg B (theta0Total θ0Tildeε i))
    have hc : k₁ * r * (l2NormOn B (theta0Total θ0Tildeε j) +
        l2NormOn B (theta0Total θ0Tildeε i)) ≤ (2 * k₁ * M₀) * r := by
      calc k₁ * r * _ ≤ k₁ * r * (2 * M₀) := mul_le_mul_of_nonneg_left h0_sum (by positivity)
        _ = (2 * k₁ * M₀) * r := by ring
    have hd : (2 * k₁ * M₀) * r ≤ K * r := mul_le_mul_of_nonneg_right hK0 hr
    linarith
  have h_ed1 : l2NormOn B (θ1ε i - θ1hp i) * l2NormOn B (θ1hp j) ≤ K * r * l2NormOn B (θ1hp j) :=
    mul_le_mul_of_nonneg_right ((hd_le i).trans (mul_le_mul_of_nonneg_right hK2 hr))
      (l2NormOn_nonneg _ _)
  have h_ed2 : l2NormOn B (θ1ε j - θ1hp j) * l2NormOn B (θ1hp i) ≤ K * r * l2NormOn B (θ1hp i) :=
    mul_le_mul_of_nonneg_right ((hd_le j).trans (mul_le_mul_of_nonneg_right hK2 hr))
      (l2NormOn_nonneg _ _)
  have hinner : l2NormOn B (θ1ε i - θ1hp i) * l2NormOn B (θ1ε j - θ1hp j) +
      l2NormOn B (θ1ε i - θ1hp i) * l2NormOn B (theta0Total θ0Tildeε j) +
      l2NormOn B (theta0Total θ0Tildeε i) * l2NormOn B (θ1ε j - θ1hp j) +
      l2NormOn B (θ1ε i - θ1hp i) * l2NormOn B (θ1hp j) +
      l2NormOn B (θ1ε j - θ1hp j) * l2NormOn B (θ1hp i) ≤
      K * r * (1 + r + l2NormOn B (θ1hp i) + l2NormOn B (θ1hp j)) := by
    linarith [hq, h_bg, h_ed1, h_ed2]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by dsimp [K, M₀]; ring)

/-- General convergence-rate bound for the full coupled discretization difference
$\mathcal{I}^\varepsilon(\tilde{\boldsymbol{\theta}}^{(0),\varepsilon},
\boldsymbol{\theta}^{(1),\varepsilon}) -
\mathcal{I}^{hp}(\tilde{\boldsymbol{\theta}}^{(0),hp}, \boldsymbol{\theta}^{(1),hp})$. -/
theorem lemma_5_4_mptI_rate_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ν k₀ k₁ r : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hr : 0 ≤ r)
    {θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    {θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      k₀ * r)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤ k₁ * r)
    (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tildeε θ1ε - mptIMatrix B α ν θ0Tildehp θ1hp) i j| ≤
      ((α ^ 3 / 4) * ν *
        max ((k₁ + k₀) ^ 2)
          (max (2 * (k₁ + k₀) * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildehp n))
            (k₁ + k₀))) * r *
        (1 + r + l2NormOn B (θ1hp i) + l2NormOn B (θ1hp j)) := by
  refine (abs_mptI_full_sub_le hsub hbddB hα hν hθ0ε hθ0hp hθ1ε hθ1hp i j).trans ?_
  let k := k₁ + k₀
  have hk_nn : 0 ≤ k := add_nonneg hk₁ hk₀
  have hsum (m : Fin 3) :
      hcurlNormOn Ω (θ1ε m - θ1hp m) (curlθ1ε m - curlθ1hp m) +
        hcurlNormOn Ω (θ0Tildeε m - θ0Tildehp m) (curlθ0Tildeε m - curlθ0Tildehp m) ≤ k * r :=
    (add_le_add (herr₁ m) (herr₀ m)).trans_eq (by dsimp [k]; ring)
  let M₀ := ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildehp n)
  let K := max (k ^ 2) (max (2 * k * M₀) k)
  have hK1 : k ^ 2 ≤ K := le_max_left _ _
  have hK0 : 2 * k * M₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK2 : k ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hq : (hcurlNormOn Ω (θ1ε i - θ1hp i) (curlθ1ε i - curlθ1hp i) +
        hcurlNormOn Ω (θ0Tildeε i - θ0Tildehp i) (curlθ0Tildeε i - curlθ0Tildehp i)) *
      (hcurlNormOn Ω (θ1ε j - θ1hp j) (curlθ1ε j - curlθ1hp j) +
        hcurlNormOn Ω (θ0Tildeε j - θ0Tildehp j) (curlθ0Tildeε j - curlθ0Tildehp j)) ≤
      K * r ^ 2 := by
    calc _ ≤ (k * r) * (k * r) :=
          mul_le_mul (hsum i) (hsum j)
            (add_nonneg (hcurlNormOn_nonneg _ _ _) (hcurlNormOn_nonneg _ _ _)) (by positivity)
      _ = k ^ 2 * r ^ 2 := by ring
      _ ≤ K * r ^ 2 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg r)
  have h0_sum : l2NormOn B (theta0Total θ0Tildehp j) + l2NormOn B (theta0Total θ0Tildehp i) ≤
      2 * M₀ := by
    have hi : l2NormOn B (theta0Total θ0Tildehp i) ≤ M₀ :=
      Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ i)
    have hj : l2NormOn B (theta0Total θ0Tildehp j) ≤ M₀ :=
      Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ j)
    linarith
  have h_bg1 : (hcurlNormOn Ω (θ1ε i - θ1hp i) (curlθ1ε i - curlθ1hp i) +
        hcurlNormOn Ω (θ0Tildeε i - θ0Tildehp i) (curlθ0Tildeε i - curlθ0Tildehp i)) *
      (l2NormOn B (theta0Total θ0Tildehp j) + l2NormOn B (θ1hp j)) ≤
      k * r * l2NormOn B (theta0Total θ0Tildehp j) + K * r * l2NormOn B (θ1hp j) := by
    have h1 : _ ≤ k * r * (l2NormOn B (theta0Total θ0Tildehp j) + l2NormOn B (θ1hp j)) :=
      mul_le_mul_of_nonneg_right (hsum i)
        (add_nonneg (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _))
    have h2 : k * r * l2NormOn B (θ1hp j) ≤ K * r * l2NormOn B (θ1hp j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hr) (l2NormOn_nonneg _ _)
    linarith
  have h_bg2 : (hcurlNormOn Ω (θ1ε j - θ1hp j) (curlθ1ε j - curlθ1hp j) +
        hcurlNormOn Ω (θ0Tildeε j - θ0Tildehp j) (curlθ0Tildeε j - curlθ0Tildehp j)) *
      (l2NormOn B (theta0Total θ0Tildehp i) + l2NormOn B (θ1hp i)) ≤
      k * r * l2NormOn B (theta0Total θ0Tildehp i) + K * r * l2NormOn B (θ1hp i) := by
    have h1 : _ ≤ k * r * (l2NormOn B (theta0Total θ0Tildehp i) + l2NormOn B (θ1hp i)) :=
      mul_le_mul_of_nonneg_right (hsum j)
        (add_nonneg (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _))
    have h2 : k * r * l2NormOn B (θ1hp i) ≤ K * r * l2NormOn B (θ1hp i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hr) (l2NormOn_nonneg _ _)
    linarith
  have h_bgtot : k * r * l2NormOn B (theta0Total θ0Tildehp j) +
      k * r * l2NormOn B (theta0Total θ0Tildehp i) ≤ K * r := by
    have h1 : k * r * (l2NormOn B (theta0Total θ0Tildehp j) +
        l2NormOn B (theta0Total θ0Tildehp i)) ≤ (2 * k * M₀) * r := by
      calc k * r * _ ≤ k * r * (2 * M₀) := mul_le_mul_of_nonneg_left h0_sum (by positivity)
        _ = (2 * k * M₀) * r := by ring
    have h2 : (2 * k * M₀) * r ≤ K * r := mul_le_mul_of_nonneg_right hK0 hr
    linarith
  have hinner :
      (hcurlNormOn Ω (θ1ε i - θ1hp i) (curlθ1ε i - curlθ1hp i) +
          hcurlNormOn Ω (θ0Tildeε i - θ0Tildehp i) (curlθ0Tildeε i - curlθ0Tildehp i)) *
        (hcurlNormOn Ω (θ1ε j - θ1hp j) (curlθ1ε j - curlθ1hp j) +
          hcurlNormOn Ω (θ0Tildeε j - θ0Tildehp j) (curlθ0Tildeε j - curlθ0Tildehp j)) +
      (hcurlNormOn Ω (θ1ε i - θ1hp i) (curlθ1ε i - curlθ1hp i) +
          hcurlNormOn Ω (θ0Tildeε i - θ0Tildehp i) (curlθ0Tildeε i - curlθ0Tildehp i)) *
        (l2NormOn B (theta0Total θ0Tildehp j) + l2NormOn B (θ1hp j)) +
      (hcurlNormOn Ω (θ1ε j - θ1hp j) (curlθ1ε j - curlθ1hp j) +
          hcurlNormOn Ω (θ0Tildeε j - θ0Tildehp j) (curlθ0Tildeε j - curlθ0Tildehp j)) *
        (l2NormOn B (theta0Total θ0Tildehp i) + l2NormOn B (θ1hp i)) ≤
      K * r * (1 + r + l2NormOn B (θ1hp i) + l2NormOn B (θ1hp j)) := by
    linarith [hq, h_bg1, h_bg2, h_bgtot]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by dsimp [K, k, M₀]; ring)

/-- **Lemma 5.4, Eq. (65)** (`mptnumanalpaperv8.tex`):
exponential $hp$-refinement discretization bound for
$\mathcal{N}^{(0),\varepsilon} - \mathcal{N}^{(0),hp}$ with constant independent of $\nu$. -/
theorem lemma_5_4_mptN0_hp_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr k₀ a ϑ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hk₀ : 0 ≤ k₀) (Ndof : ℕ)
    {θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      expHpRate k₀ a ϑ Ndof) (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tildeε - mptN0Matrix B Ω α μr curlθ0Tildehp) i j| ≤
      ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₀ ^ 2) k₀) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
        (Real.exp (-a * (Ndof : ℝ) ^ ϑ) +
          l2NormOn Ω (curlθ0Tildehp i) + l2NormOn Ω (curlθ0Tildehp j)) :=
  lemma_5_4_mptN0_rate_le hB hα hμr hk₀ (Real.exp_pos _).le hθ0ε hθ0hp
    (fun k ↦ (herr₀ k).trans_eq (expHpRate_def k₀ a ϑ Ndof)) i j

/-- **Lemma 5.4, Eq. (66a)** (`mptnumanalpaperv8.tex`):
exponential $hp$-refinement discretization bound for
$\mathcal{R}^\varepsilon - \mathcal{R}^{hp}$. -/
theorem lemma_5_4_mptR_hp_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr k₁ a ϑ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) (i j : Fin 3) :
    |(mptRMatrix B Ω α μr curlθ1ε - mptRMatrix B Ω α μr curlθ1hp) i j| ≤
      ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₁ ^ 2) k₁) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
        (Real.exp (-a * (Ndof : ℝ) ^ ϑ) +
          l2NormOn Ω (curlθ1hp i) + l2NormOn Ω (curlθ1hp j)) :=
  lemma_5_4_mptR_rate_le hB hα hμr hk₁ (Real.exp_pos _).le hθ1ε hθ1hp
    (fun k ↦ (herr₁ k).trans_eq (expHpRate_def k₁ a ϑ Ndof)) i j

/-- **Lemma 5.4, Eq. (66b)** for shared background $\tilde{\boldsymbol{\theta}}^{(0),\varepsilon}$
(`mptnumanalpaperv8.tex`, lines 1077–1088). -/
theorem lemma_5_4_mptI_shared_hp_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ν k₁ a ϑ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ0Tildeε curlθ0Tildeε θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tildeε θ1ε - mptIMatrix B α ν θ0Tildeε θ1hp) i j| ≤
      ((α ^ 3 / 4) * ν *
        max (k₁ ^ 2) (max (2 * k₁ * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildeε n)) k₁)) *
        Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
        (1 + Real.exp (-a * (Ndof : ℝ) ^ ϑ) + l2NormOn B (θ1hp i) + l2NormOn B (θ1hp j)) :=
  lemma_5_4_mptI_shared_rate_le hsub hbddB hα hν hk₁ (Real.exp_pos _).le hθ0ε hθ1ε hθ1hp
    (fun k ↦ (herr₁ k).trans_eq (expHpRate_def k₁ a ϑ Ndof)) i j

/-- **Lemma 5.4, Eq. (66b)** for full coupled discretization
$\mathcal{I}^\varepsilon(\tilde{\boldsymbol{\theta}}^{(0),\varepsilon},
\boldsymbol{\theta}^{(1),\varepsilon}) -
\mathcal{I}^{hp}(\tilde{\boldsymbol{\theta}}^{(0),hp}, \boldsymbol{\theta}^{(1),hp})$
(`mptnumanalpaperv8.tex`). -/
theorem lemma_5_4_mptI_hp_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ν k₀ k₁ a ϑ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    {θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      expHpRate k₀ a ϑ Ndof)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tildeε θ1ε - mptIMatrix B α ν θ0Tildehp θ1hp) i j| ≤
      ((α ^ 3 / 4) * ν *
        max ((k₁ + k₀) ^ 2)
          (max (2 * (k₁ + k₀) * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildehp n))
            (k₁ + k₀))) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
        (1 + Real.exp (-a * (Ndof : ℝ) ^ ϑ) + l2NormOn B (θ1hp i) + l2NormOn B (θ1hp j)) :=
  lemma_5_4_mptI_rate_le hsub hbddB hα hν hk₀ hk₁ (Real.exp_pos _).le hθ0ε hθ0hp hθ1ε hθ1hp
    (fun k ↦ (herr₀ k).trans_eq (expHpRate_def k₀ a ϑ Ndof))
    (fun k ↦ (herr₁ k).trans_eq (expHpRate_def k₁ a ϑ Ndof)) i j

/-- Algebraic $h$-refinement corollary of `lemma_5_4_mptN0_rate_le` (`algHpRate`, Eq. (63)). -/
theorem lemma_5_4_mptN0_alg_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr k₀ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hk₀ : 0 ≤ k₀) (p Ndof : ℕ)
    {θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      algHpRate k₀ p Ndof) (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tildeε - mptN0Matrix B Ω α μr curlθ0Tildehp) i j| ≤
      ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₀ ^ 2) k₀) * (Ndof : ℝ) ^ (-(p : ℝ) / 3) *
        ((Ndof : ℝ) ^ (-(p : ℝ) / 3) +
          l2NormOn Ω (curlθ0Tildehp i) + l2NormOn Ω (curlθ0Tildehp j)) :=
  lemma_5_4_mptN0_rate_le hB hα hμr hk₀ (Real.rpow_nonneg (Nat.cast_nonneg Ndof) _)
    hθ0ε hθ0hp (fun k ↦ (herr₀ k).trans_eq (algHpRate_def k₀ p Ndof)) i j

/-! ### Theorem 5.5: Combined Regularization + Discretization Bounds & Eq. (68a) Erratum -/

/-- **Theorem 5.5, repaired Eq. (68a)** (`mptnumanalpaperv8.tex`):
combined continuous-to-discrete error bound for $\mathcal{N}^{(0)} - \mathcal{N}^{(0),hp}$ via
Lemma 5.3 Eq. (56a) and Lemma 5.4 Eq. (65), with NO spurious $\nu$ factors. -/
theorem thm_5_5_mptN0_full_error_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr ε C₀ k₀ a ϑ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε)
    (hC₀ : 0 ≤ C₀) (hk₀ : 0 ≤ k₀) (Ndof : ℕ)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hreg₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε)
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      expHpRate k₀ a ϑ Ndof) (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildehp) i j| ≤
      ((1 / 4) * max 1 μr⁻¹ * max (C₀ ^ 2) (2 * C₀)) * ε * α ^ 3 *
        (ε + ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n)) +
      ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₀ ^ 2) k₀) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
        (Real.exp (-a * (Ndof : ℝ) ^ ϑ) +
          l2NormOn Ω (curlθ0Tildehp i) + l2NormOn Ω (curlθ0Tildehp j)) := by
  have hsplit : (mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildehp) i j =
      (mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j +
      (mptN0Matrix B Ω α μr curlθ0Tildeε - mptN0Matrix B Ω α μr curlθ0Tildehp) i j := by
    simp only [Matrix.sub_apply]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (lemma_5_3_mptN0_rate_le hB hα hμr hε hC₀ hθ0 hθ0ε hreg₀ i j)
    (lemma_5_4_mptN0_hp_le hB hα hμr hk₀ Ndof hθ0ε hθ0hp herr₀ i j))

/-- **Theorem 5.5, Eq. (69a)** (`mptnumanalpaperv8.tex`):
combined regularization + discretization error bound for $\mathcal{R} - \mathcal{R}^{hp}$. -/
theorem thm_5_5_mptR_full_error_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr ε ν C₁ k₁ a ϑ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε) (hν : 0 ≤ ν)
    (hC₁ : 0 ≤ C₁) (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ1 curlθ1 θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (hreg₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) (i j : Fin 3) :
    |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1hp) i j| ≤
      ((1 / 4) * max 1 μr⁻¹ * max (C₁ ^ 2) (2 * C₁)) * ε * ν * α ^ 3 *
        (ε * ν + ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n)) +
      ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₁ ^ 2) k₁) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
        (Real.exp (-a * (Ndof : ℝ) ^ ϑ) +
          l2NormOn Ω (curlθ1hp i) + l2NormOn Ω (curlθ1hp j)) := by
  have hsplit : (mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1hp) i j =
      (mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j +
      (mptRMatrix B Ω α μr curlθ1ε - mptRMatrix B Ω α μr curlθ1hp) i j := by
    simp only [Matrix.sub_apply]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (lemma_5_3_mptR_rate_le hB hα hμr hε hν hC₁ hθ1 hθ1ε hreg₁ i j)
    (lemma_5_4_mptR_hp_le hB hα hμr hk₁ Ndof hθ1ε hθ1hp herr₁ i j))

/-- **Theorem 5.5, Eq. (69b)** (`mptnumanalpaperv8.tex`):
combined regularization + discretization error bound for $\mathcal{I} - \mathcal{I}^{hp}$,
accounting for both continuous regularization and discrete background/eddy errors. -/
theorem thm_5_5_mptI_full_error_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ε ν C₀ C₁ k₀ k₁ a ϑ : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hν : 0 < ν) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    {θ1 curlθ1 θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (hreg₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε)
    (hreg₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      expHpRate k₀ a ϑ Ndof)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildehp θ1hp) i j| ≤
      ((1 / 4) * max (2 * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)) 3) *
        (C₁ * ν + C₀) * ε * ν * α ^ 3 *
        (1 + (C₁ * ν + C₀) * ε + ∑ n : Fin 3, l2NormOn B (θ1ε n)) +
      ((α ^ 3 / 4) * ν *
        max ((k₁ + k₀) ^ 2)
          (max (2 * (k₁ + k₀) * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildehp n))
            (k₁ + k₀))) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
        (1 + Real.exp (-a * (Ndof : ℝ) ^ ϑ) + l2NormOn B (θ1hp i) + l2NormOn B (θ1hp j)) := by
  have hsplit : (mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildehp θ1hp) i j =
      (mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε) i j +
      (mptIMatrix B α ν θ0Tildeε θ1ε - mptIMatrix B α ν θ0Tildehp θ1hp) i j := by
    simp only [Matrix.sub_apply]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (lemma_5_3_mptI_reg_rate_le hsub hbddB hα hε hν hC₀ hC₁ hθ0 hθ0ε hθ1 hθ1ε hreg₀ hreg₁ i j)
    (lemma_5_4_mptI_hp_le hsub hbddB hα hν hk₀ hk₁ Ndof hθ0ε hθ0hp hθ1ε hθ1hp herr₀ herr₁ i j))

/-- **Erratum counterexample for Theorem 5.5 Eq. (68a)** (`mptnumanalpaperv8.tex`, line 1098):
printed Eq. (68a) writes $C_1 \varepsilon \nu \alpha^3 (\varepsilon \nu + \|\nabla \times
\tilde{\boldsymbol{\theta}}_i^{(0),\varepsilon}\|_{L^2(\Omega)} + \|\nabla \times
\tilde{\boldsymbol{\theta}}_j^{(0),\varepsilon}\|_{L^2(\Omega)}) +
C_2 \exp(-a N_{\mathrm{dof}}^\vartheta) (\dots)$ with $C_1$ independent of $\nu$ and $C_2, a$
depending only on $\varepsilon, \alpha$. On $B = B(0, 1) \subset \Omega = B(0, 2)$ with
$\alpha = \mu_r = \varepsilon = 1$, a nonzero 3D smooth compactly supported field
$\boldsymbol{\varphi}$ supported inside $B$ satisfies $\tilde{\boldsymbol{\theta}}^{(0)} \in X$
(`MemH0CurlOn Ω` and `HasWeakDivOn (Ω \ closure B) ... 0`), and exact Galerkin inclusion
$\tilde{\boldsymbol{\theta}}^{(0),\varepsilon} = \tilde{\boldsymbol{\theta}}^{(0),hp} =
\frac{1}{2}\boldsymbol{\varphi} \in X^{hp} \cap X^\varepsilon$ gives
$|(\mathcal{N}^{(0)} - \mathcal{N}^{(0),hp})_{00}| > 0$ independent of $\nu$ with zero
discretization error, falsifying printed Eq. (68a) for every $C_1 \ge 0$ once $\nu > 0$ is small. -/
theorem thm_5_5_eq_36a_spurious_nu_counterexample :
    ∃ (B Ω : Set Euclid3) (α μr ε : ℝ)
      (Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C)))
      (θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C),
      MeasurableSet B ∧ B ⊆ Ω ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      0 < α ∧ 0 < μr ∧ 0 < ε ∧ IsConformingCurlSubspace Ω Xhp ∧
      (∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) ∧
      (∀ k, HasWeakDivOn (Ω \ closure B) (θ0Tilde k) 0) ∧
      (∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k)) ∧
      (∀ k, (θ0Tildeε k, curlθ0Tildeε k) ∈ Xhp) ∧
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k,
        hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤ C₀ * ε) ∧
      ∀ C₁ C₂ a ϑ : ℝ, 0 ≤ C₁ → 0 < a → 0 < ϑ → ∃ ν > 0, ∃ Ndof : ℕ,
        let N0 := mptN0Matrix B Ω α μr curlθ0Tilde
        let N0hp := mptN0Matrix B Ω α μr curlθ0Tildeε
        (∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildeε k) (curlθ0Tildeε k - curlθ0Tildeε k) ≤
          expHpRate 0 a ϑ Ndof) ∧
        C₁ * ε * ν * α ^ 3 *
            (ε * ν + l2NormOn Ω (curlθ0Tildeε 0) + l2NormOn Ω (curlθ0Tildeε 0)) +
          C₂ * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
            (Real.exp (-a * (Ndof : ℝ) ^ ϑ) +
              l2NormOn Ω (curlθ0Tildeε 0) + l2NormOn Ω (curlθ0Tildeε 0)) < |(N0 - N0hp) 0 0| := by
  let B : Set Euclid3 := ball (0 : Euclid3) 1
  let Ω : Set Euclid3 := ball (0 : Euclid3) 2
  have hB_open : IsOpen B := isOpen_ball
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hB_sub : B ⊆ Ω := ball_subset_ball (by norm_num)
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball
  have hB_ne : B.Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hB_open hB_ne
  rcases isSmoothCompactSupportedOn_iff.mp hχ with ⟨hχ_cs, hχ_cd, hχ_sub⟩
  let φ : Euclid3 → Vec3C := fun x ↦ (χ x : ℂ) • EuclideanSpace.single 0 1
  let w : Euclid3 → Vec3C := classicalCurlVec3C φ
  have hφ_test : IsSmoothCompactVec3TestOn B φ := isSmoothCompactVec3TestOn_smul_single_zero hχ
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_piLp' 2 fun j ↦
    contDiff_of_isSmoothCompactComplexTestOn ((isSmoothCompactVec3TestOn_iff.mp hφ_test) j)
  have hφ_subB : tsupport φ ⊆ B := by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport χ)).trans hχ_sub
    rw [Function.mem_support] at hx
    exact subset_tsupport χ fun h0 ↦ hx (by simp [φ, h0])
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact
      fun x hx ↦ subset_tsupport χ fun h0 ↦ hx (by simp [φ, h0])
  have hφ : MemH0CurlOn Ω φ w :=
    memH0CurlOn_of_contDiff_hasCompactSupport hφ_cd hφ_cs (hφ_subB.trans hB_sub)
  have hw_1 (x : Euclid3) : (w x 1).re = partialDerivReal 2 χ x := by
    have hd : HasFDerivAt (fun y : Euclid3 ↦ (χ y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hχ_cd.differentiable (by simp) x).hasFDerivAt
    have hu0 : (fun y : Euclid3 ↦ φ y 0) = fun y ↦ (χ y : ℂ) := by ext y; simp [φ]
    have hu2 : (fun y : Euclid3 ↦ φ y 2) = 0 := by ext y; simp [φ]
    simp only [w, classicalCurlVec3C_apply_one, hu0, hu2]
    rw [partialDerivComplex_apply, hd.fderiv, partialDerivComplex_apply]
    simp [partialDerivReal_apply]
  have hw_ne : ¬ (w =ᵐ[volume.restrict Ω] 0) := fun hae ↦
    hd_ne 2 ((ae_restrict_of_ae_restrict_of_subset hB_sub hae).mono fun x hx ↦ by
      have h0 := congrArg (fun v : Vec3C ↦ (v 1).re) hx
      simpa [hw_1 x] using h0)
  let θ0Tilde : Fin 3 → Euclid3 → Vec3C := fun k ↦ if k = 0 then φ else 0
  let curlθ0Tilde : Fin 3 → Euclid3 → Vec3C := fun k ↦ if k = 0 then w else 0
  let θ0Tildeε : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ ((2 : ℂ)⁻¹) • θ0Tilde k ξ
  let curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ ((2 : ℂ)⁻¹) • curlθ0Tilde k ξ
  let p : (Euclid3 → Vec3C) × (Euclid3 → Vec3C) := (φ, w)
  let Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C)) := Submodule.span ℂ {p}
  have hX : IsConformingCurlSubspace Ω Xhp := by
    rw [isConformingCurlSubspace_iff]
    intro q hq
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
    refine ⟨hφ.1.const_smul c, hφ.2.1.const_smul c, fun Φ hΦ ↦ ?_⟩
    have h1 : (fun x ↦ ⟪(c • p).1 x, classicalCurlVec3C Φ x⟫_ℂ) =
        fun x ↦ starRingEnd ℂ c * ⟪p.1 x, classicalCurlVec3C Φ x⟫_ℂ :=
      funext fun x ↦ by simp [inner_smul_left]
    have h2 : (fun x ↦ ⟪(c • p).2 x, Φ x⟫_ℂ) = fun x ↦ starRingEnd ℂ c * ⟪p.2 x, Φ x⟫_ℂ :=
      funext fun x ↦ by simp [inner_smul_left]
    rw [h1, h2, integral_const_mul, integral_const_mul, hφ.2.2 Φ hΦ]
  have hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simpa [θ0Tilde, curlθ0Tilde] using hφ
    · rw [show θ0Tilde k = 0 by simp [θ0Tilde, hk],
        show curlθ0Tilde k = 0 by simp [curlθ0Tilde, hk]]
      exact ⟨MemLp.zero, MemLp.zero, fun _ _ ↦ by simp⟩
  have hθ0_div : ∀ k, HasWeakDivOn (Ω \ closure B) (θ0Tilde k) 0 := fun k ↦ by
    have hzero_ext : ∀ x ∈ Ω \ closure B, θ0Tilde k x = 0 := fun x hx ↦ by
      have hxB : x ∉ B := fun hm ↦ hx.2 (subset_closure hm)
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxB (hχ_sub hm)
      by_cases hk : k = 0 <;> simp [θ0Tilde, hk, φ, hχ0]
    rw [hasWeakDivOn_iff, hasWeakEpsDivOn_iff]
    refine ⟨?_, locallyIntegrableOn_const 0, fun ψ _ ↦ ?_⟩
    · refine (locallyIntegrableOn_const (0 : Vec3C)).congr ?_
      exact ae_restrict_of_forall_mem (hΩ_open.sdiff isClosed_closure).measurableSet
        fun x hx ↦ by simp [hzero_ext x hx]
    · rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hzero_ext x hx]]
      simp
  have hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k) := fun k ↦ by
    have hk := hθ0 k
    refine ⟨(hk.1.const_smul ((2 : ℂ)⁻¹) : MemLp _ 2 _),
      (hk.2.1.const_smul ((2 : ℂ)⁻¹) : MemLp _ 2 _), fun Φ hΦ ↦ ?_⟩
    have h1 : (fun x ↦ ⟪θ0Tildeε k x, classicalCurlVec3C Φ x⟫_ℂ) =
        fun x ↦ starRingEnd ℂ ((2 : ℂ)⁻¹) * ⟪θ0Tilde k x, classicalCurlVec3C Φ x⟫_ℂ :=
      funext fun x ↦ by simp [θ0Tildeε, inner_smul_left]
    have h2 : (fun x ↦ ⟪curlθ0Tildeε k x, Φ x⟫_ℂ) =
        fun x ↦ starRingEnd ℂ ((2 : ℂ)⁻¹) * ⟪curlθ0Tilde k x, Φ x⟫_ℂ :=
      funext fun x ↦ by simp [curlθ0Tildeε, inner_smul_left]
    rw [h1, h2, integral_const_mul, integral_const_mul, hk.2.2 Φ hΦ]
  have hin : ∀ k, (θ0Tildeε k, curlθ0Tildeε k) ∈ Xhp := fun k ↦ by
    by_cases hk : k = 0
    · subst hk
      have heq : (θ0Tildeε 0, curlθ0Tildeε 0) = ((2 : ℂ)⁻¹) • p := by
        ext x <;> simp [θ0Tildeε, curlθ0Tildeε, θ0Tilde, curlθ0Tilde, p]
      rw [heq]; exact Xhp.smul_mem _ (Submodule.subset_span (mem_singleton p))
    · have heq : (θ0Tildeε k, curlθ0Tildeε k) = 0 := by
        ext x <;> simp [θ0Tildeε, curlθ0Tildeε, θ0Tilde, curlθ0Tilde, hk]
      rw [heq]; exact Xhp.zero_mem
  have hw_sq_pos : 0 < ∫ ξ in Ω, ‖w ξ‖ ^ 2 := by
    have hint_w : IntegrableOn (fun ξ ↦ ‖w ξ‖ ^ 2) Ω volume :=
      hφ.2.1.integrable_norm_pow two_ne_zero
    have hne_z : (∫ ξ in Ω, ‖w ξ‖ ^ 2) ≠ 0 := fun h0 ↦ by
      rw [setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint_w] at h0
      exact hw_ne (h0.mono fun x hx ↦ by
        simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx; exact hx)
    exact lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hne_z)
  have hdiff_pos :
      0 < |(mptN0Matrix B Ω 1 1 curlθ0Tilde - mptN0Matrix B Ω 1 1 curlθ0Tildeε) 0 0| := by
    have hperm : ∀ ξ, (piecewisePermeability B 1 ξ)⁻¹ = 1 := fun ξ ↦ by
      by_cases hξ : ξ ∈ B <;> simp [hξ]
    have hrew : (mptN0Matrix B Ω 1 1 curlθ0Tilde - mptN0Matrix B Ω 1 1 curlθ0Tildeε) 0 0 =
        (3 / 16 : ℝ) * ∫ ξ in Ω, ‖w ξ‖ ^ 2 := by
      simp only [Matrix.sub_apply, mptN0Matrix_apply, one_pow, one_mul, hperm]
      have hw0 : curlθ0Tilde 0 = w := by ext ξ; simp [curlθ0Tilde]
      have hwe0 (ξ : Euclid3) : curlθ0Tildeε 0 ξ = ((2 : ℂ)⁻¹) • w ξ := by
        simp [curlθ0Tildeε, curlθ0Tilde]
      have hi1 (ξ : Euclid3) : RCLike.re ⟪w ξ, w ξ⟫_ℂ = ‖w ξ‖ ^ 2 := by
        have h : ((‖w ξ‖ ^ 2 : ℝ) : ℂ) = ⟪w ξ, w ξ⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [← h]; exact Complex.ofReal_re _
      have hi2 (ξ : Euclid3) : RCLike.re ⟪((2 : ℂ)⁻¹) • w ξ, ((2 : ℂ)⁻¹) • w ξ⟫_ℂ =
          (1 / 4 : ℝ) * ‖w ξ‖ ^ 2 := by
        rw [inner_smul_left, inner_smul_right]
        have hc : starRingEnd ℂ ((2 : ℂ)⁻¹) * (2 : ℂ)⁻¹ = ((1 / 4 : ℝ) : ℂ) := by
          rw [map_inv₀, Complex.conj_ofNat]; push_cast; norm_num
        rw [← mul_assoc, hc, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
          ← RCLike.re_eq_complex_re, hi1]
      simp_rw [hw0, hwe0, hi1, hi2, integral_const_mul]
      ring
    rw [hrew, abs_of_pos (mul_pos (by norm_num) hw_sq_pos)]
    exact mul_pos (by norm_num) hw_sq_pos
  refine ⟨B, Ω, 1, 1, 1, Xhp, θ0Tilde, curlθ0Tilde, θ0Tildeε, curlθ0Tildeε,
    hB_meas, hB_sub, hΩ_open, hΩ_bdd, zero_lt_one, zero_lt_one, zero_lt_one, hX, hθ0, hθ0_div,
    hθ0ε, hin, ⟨1 + hcurlNormOn Ω φ w, by linarith [hcurlNormOn_nonneg Ω φ w], fun k ↦ ?_⟩, ?_⟩
  · rw [mul_one]
    by_cases hk : k = 0
    · subst hk
      have heq_u : θ0Tildeε 0 - θ0Tilde 0 = ((-((2 : ℂ)⁻¹)) • φ) := by
        ext ξ; simp [θ0Tildeε, θ0Tilde]; ring
      have heq_c : curlθ0Tildeε 0 - curlθ0Tilde 0 = ((-((2 : ℂ)⁻¹)) • w) := by
        ext ξ; simp [curlθ0Tildeε, curlθ0Tilde]; ring
      rw [heq_u, heq_c]
      have hscale : hcurlNormOn Ω ((-(2 : ℂ)⁻¹) • φ) ((-(2 : ℂ)⁻¹) • w) =
          (1 / 2 : ℝ) * hcurlNormOn Ω φ w := by
        have hsqrt : Real.sqrt (‖(-(2 : ℂ)⁻¹)‖ ^ 2) = 1 / 2 := by
          have hnorm : ‖(-(2 : ℂ)⁻¹)‖ = 1 / 2 := by norm_num
          rw [hnorm, Real.sqrt_sq (by norm_num)]
        simp only [hcurlNormOn_def, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul,
          ← mul_add, Real.sqrt_mul (sq_nonneg _), hsqrt]
      rw [hscale]
      linarith [hcurlNormOn_nonneg Ω φ w]
    · have hz : θ0Tildeε k - θ0Tilde k = 0 := by ext ξ; simp [θ0Tildeε, θ0Tilde, hk]
      have hzc : curlθ0Tildeε k - curlθ0Tilde k = 0 := by
        ext ξ; simp [curlθ0Tildeε, curlθ0Tilde, hk]
      rw [hz, hzc]
      have hz_norm : hcurlNormOn Ω (0 : Euclid3 → Vec3C) 0 = 0 := by simp [hcurlNormOn_def]
      rw [hz_norm]
      linarith [hcurlNormOn_nonneg Ω φ w]
  · intro C₁ C₂ a ϑ hC₁ ha hϑ
    let S := l2NormOn Ω (curlθ0Tildeε 0)
    let gap := |(mptN0Matrix B Ω 1 1 curlθ0Tilde - mptN0Matrix B Ω 1 1 curlθ0Tildeε) 0 0|
    let ν : ℝ := min 1 (gap / (4 * (C₁ + 1) * (1 + 2 * S)))
    have hS_nn : 0 ≤ S := l2NormOn_nonneg Ω _
    have hν_pos : 0 < ν := lt_min zero_lt_one (div_pos hdiff_pos (by positivity))
    have hν_le1 : ν ≤ 1 := min_le_left _ _
    have hreg_lt : C₁ * 1 * ν * 1 ^ 3 * (1 * ν + S + S) < gap / 2 := by
      have h1 : C₁ * 1 * ν * 1 ^ 3 * (1 * ν + S + S) ≤ C₁ * ν * (1 + 2 * S) := by
        have hfac : 1 * ν + S + S ≤ 1 + 2 * S := by linarith
        calc C₁ * 1 * ν * 1 ^ 3 * (1 * ν + S + S) = C₁ * ν * (1 * ν + S + S) := by ring
          _ ≤ C₁ * ν * (1 + 2 * S) := mul_le_mul_of_nonneg_left hfac (by positivity)
      have h2 : ν ≤ gap / (4 * (C₁ + 1) * (1 + 2 * S)) := min_le_right _ _
      have hden_pos : 0 < 4 * (C₁ + 1) * (1 + 2 * S) := by positivity
      have h3 : (C₁ + 1) * ν * (1 + 2 * S) ≤ gap / 4 := by
        calc (C₁ + 1) * ν * (1 + 2 * S)
            ≤ (C₁ + 1) * (gap / (4 * (C₁ + 1) * (1 + 2 * S))) * (1 + 2 * S) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
          _ = gap / 4 := by field_simp
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C₁ + 1) hν_pos.le)
        (by positivity : 0 ≤ 1 + 2 * S)]
    have ht_exp : Tendsto (fun N : ℕ ↦ Real.exp (-a * (N : ℝ) ^ ϑ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
        ((tendsto_rpow_atTop hϑ).comp tendsto_natCast_atTop_atTop))
    have hB_lim : Tendsto (fun N : ℕ ↦
        max C₂ 0 * Real.exp (-a * (N : ℝ) ^ ϑ) *
          (Real.exp (-a * (N : ℝ) ^ ϑ) + 2 * S)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_const_nhds (x := max C₂ 0)).mul ht_exp).mul
          (ht_exp.add (tendsto_const_nhds (x := 2 * S)))
    have hlt_ev : ∀ᶠ N : ℕ in atTop,
        max C₂ 0 * Real.exp (-a * (N : ℝ) ^ ϑ) *
          (Real.exp (-a * (N : ℝ) ^ ϑ) + 2 * S) < gap / 2 :=
      hB_lim.eventually (gt_mem_nhds (by positivity))
    obtain ⟨Ndof, hNdof⟩ := (hlt_ev.and (eventually_ge_atTop (1 : ℕ))).exists
    refine ⟨ν, hν_pos, Ndof, fun k ↦ by simp [hcurlNormOn_def, expHpRate_def], ?_⟩
    have hC2_le : C₂ * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
        (Real.exp (-a * (Ndof : ℝ) ^ ϑ) + S + S) ≤
        max C₂ 0 * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
          (Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * S) := by
      have hexp_pos : 0 ≤ Real.exp (-a * (Ndof : ℝ) ^ ϑ) := (Real.exp_pos _).le
      have hfac_nn : 0 ≤ Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * S := by positivity
      calc C₂ * Real.exp (-a * (Ndof : ℝ) ^ ϑ) * (Real.exp (-a * (Ndof : ℝ) ^ ϑ) + S + S)
          = C₂ * Real.exp (-a * (Ndof : ℝ) ^ ϑ) * (Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * S) := by
            ring
        _ ≤ max C₂ 0 * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
              (Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * S) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hexp_pos) hfac_nn
    dsimp only [S, gap] at hreg_lt hNdof hC2_le
    linarith [hNdof.1]

/-! ### Discrete Commutator Frobenius Error Bounds (Lines 1132–1140) -/

/-- Entrywise combined regularization-plus-discretization error bound expression for
$\mathcal{N}^{(0)} - \mathcal{N}^{(0),hp}$ with index-summed curl norm (used in discrete commutator
bounds, Section 5.3, lines 1132–1139). -/
def mptFullErrN0 (Ω : Set Euclid3) (α μr ε C₀ k₀ a ϑ : ℝ) (Ndof : ℕ)
    (curlθ0Tildeε curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C) : ℝ :=
  ((1 / 4) * max 1 μr⁻¹ * max (C₀ ^ 2) (2 * C₀)) * ε * α ^ 3 *
      (ε + ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n)) +
    ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₀ ^ 2) k₀) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
      (Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildehp n))

/-- Unfolding equation for `mptFullErrN0`. -/
theorem mptFullErrN0_def (Ω : Set Euclid3) (α μr ε C₀ k₀ a ϑ : ℝ) (Ndof : ℕ)
    (curlθ0Tildeε curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C) :
    mptFullErrN0 Ω α μr ε C₀ k₀ a ϑ Ndof curlθ0Tildeε curlθ0Tildehp =
      ((1 / 4) * max 1 μr⁻¹ * max (C₀ ^ 2) (2 * C₀)) * ε * α ^ 3 *
          (ε + ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n)) +
        ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₀ ^ 2) k₀) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
          (Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildehp n)) := by
  rw [mptFullErrN0]

/-- Entrywise combined regularization-plus-discretization error bound expression for
$\mathcal{R} - \mathcal{R}^{hp}$ with index-summed curl norm (Section 5.3, lines 1132–1139). -/
def mptFullErrR (Ω : Set Euclid3) (α μr ε ν C₁ k₁ a ϑ : ℝ) (Ndof : ℕ)
    (curlθ1ε curlθ1hp : Fin 3 → Euclid3 → Vec3C) : ℝ :=
  ((1 / 4) * max 1 μr⁻¹ * max (C₁ ^ 2) (2 * C₁)) * ε * ν * α ^ 3 *
      (ε * ν + ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n)) +
    ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₁ ^ 2) k₁) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
      (Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * ∑ n : Fin 3, l2NormOn Ω (curlθ1hp n))

/-- Unfolding equation for `mptFullErrR`. -/
theorem mptFullErrR_def (Ω : Set Euclid3) (α μr ε ν C₁ k₁ a ϑ : ℝ) (Ndof : ℕ)
    (curlθ1ε curlθ1hp : Fin 3 → Euclid3 → Vec3C) :
    mptFullErrR Ω α μr ε ν C₁ k₁ a ϑ Ndof curlθ1ε curlθ1hp =
      ((1 / 4) * max 1 μr⁻¹ * max (C₁ ^ 2) (2 * C₁)) * ε * ν * α ^ 3 *
          (ε * ν + ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n)) +
        ((α ^ 3 / 4) * max 1 μr⁻¹ * max (k₁ ^ 2) k₁) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
          (Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * ∑ n : Fin 3, l2NormOn Ω (curlθ1hp n)) := by
  rw [mptFullErrR]

/-- Entrywise combined regularization-plus-discretization error bound expression for
$\mathcal{I} - \mathcal{I}^{hp}$ with index-summed $L^2(B)$ norm (Section 5.3, lines 1132–1139). -/
def mptFullErrI (B : Set Euclid3) (α ε ν C₀ C₁ k₀ k₁ a ϑ : ℝ) (Ndof : ℕ)
    (θ0Tilde θ0Tildehp θ1ε θ1hp : Fin 3 → Euclid3 → Vec3C) : ℝ :=
  ((1 / 4) * max (2 * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)) 3) *
      (C₁ * ν + C₀) * ε * ν * α ^ 3 *
      (1 + (C₁ * ν + C₀) * ε + ∑ n : Fin 3, l2NormOn B (θ1ε n)) +
    ((α ^ 3 / 4) * ν *
      max ((k₁ + k₀) ^ 2)
        (max (2 * (k₁ + k₀) * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildehp n))
          (k₁ + k₀))) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
      (1 + Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * ∑ n : Fin 3, l2NormOn B (θ1hp n))

/-- Unfolding equation for `mptFullErrI`. -/
theorem mptFullErrI_def (B : Set Euclid3) (α ε ν C₀ C₁ k₀ k₁ a ϑ : ℝ) (Ndof : ℕ)
    (θ0Tilde θ0Tildehp θ1ε θ1hp : Fin 3 → Euclid3 → Vec3C) :
    mptFullErrI B α ε ν C₀ C₁ k₀ k₁ a ϑ Ndof θ0Tilde θ0Tildehp θ1ε θ1hp =
      ((1 / 4) * max (2 * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)) 3) *
          (C₁ * ν + C₀) * ε * ν * α ^ 3 *
          (1 + (C₁ * ν + C₀) * ε + ∑ n : Fin 3, l2NormOn B (θ1ε n)) +
        ((α ^ 3 / 4) * ν *
          max ((k₁ + k₀) ^ 2)
            (max (2 * (k₁ + k₀) * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildehp n))
              (k₁ + k₀))) * Real.exp (-a * (Ndof : ℝ) ^ ϑ) *
          (1 + Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * ∑ n : Fin 3, l2NormOn B (θ1hp n)) := by
  rw [mptFullErrI]

private lemma frobenius_mptN0_full_error_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr ε C₀ k₀ a ϑ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε)
    (hC₀ : 0 ≤ C₀) (hk₀ : 0 ≤ k₀) (Ndof : ℕ)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hreg₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε)
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      expHpRate k₀ a ϑ Ndof) :
    ‖mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildehp‖ ≤
      3 * mptFullErrN0 Ω α μr ε C₀ k₀ a ϑ Ndof curlθ0Tildeε curlθ0Tildehp := by
  have hm_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hS0 : 0 ≤ ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n) :=
    Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg Ω _
  have hS0hp : 0 ≤ ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildehp n) :=
    Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg Ω _
  have hK0 : 0 ≤ max (C₀ ^ 2) (2 * C₀) := (sq_nonneg C₀).trans (le_max_left _ _)
  have hKk0 : 0 ≤ max (k₀ ^ 2) k₀ := (sq_nonneg k₀).trans (le_max_left _ _)
  have hexp : 0 ≤ Real.exp (-a * (Ndof : ℝ) ^ ϑ) := (Real.exp_pos _).le
  have heN0_nn : 0 ≤ mptFullErrN0 Ω α μr ε C₀ k₀ a ϑ Ndof curlθ0Tildeε curlθ0Tildehp := by
    rw [mptFullErrN0_def]; positivity
  refine frobenius_norm_le_three_mul_of_entry_le heN0_nn fun i j ↦ ?_
  refine (thm_5_5_mptN0_full_error_le hB hα hμr hε hC₀ hk₀ Ndof
    hθ0 hθ0ε hθ0hp hreg₀ herr₀ i j).trans ?_
  rw [mptFullErrN0_def]
  have hi : l2NormOn Ω (curlθ0Tildehp i) ≤ ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildehp n) :=
    Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg Ω _) (Finset.mem_univ i)
  have hj : l2NormOn Ω (curlθ0Tildehp j) ≤ ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildehp n) :=
    Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg Ω _) (Finset.mem_univ j)
  have hsum : Real.exp (-a * (Ndof : ℝ) ^ ϑ) + l2NormOn Ω (curlθ0Tildehp i) +
      l2NormOn Ω (curlθ0Tildehp j) ≤
      Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildehp n) := by
    linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))

private lemma frobenius_mptR_full_error_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr ε ν C₁ k₁ a ϑ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε) (hν : 0 < ν)
    (hC₁ : 0 ≤ C₁) (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ1 curlθ1 θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (hreg₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) :
    ‖mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1hp‖ ≤
      3 * mptFullErrR Ω α μr ε ν C₁ k₁ a ϑ Ndof curlθ1ε curlθ1hp := by
  have hm_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hS1 : 0 ≤ ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n) :=
    Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg Ω _
  have hS1hp : 0 ≤ ∑ n : Fin 3, l2NormOn Ω (curlθ1hp n) :=
    Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg Ω _
  have hK1 : 0 ≤ max (C₁ ^ 2) (2 * C₁) := (sq_nonneg C₁).trans (le_max_left _ _)
  have hKk1 : 0 ≤ max (k₁ ^ 2) k₁ := (sq_nonneg k₁).trans (le_max_left _ _)
  have hexp : 0 ≤ Real.exp (-a * (Ndof : ℝ) ^ ϑ) := (Real.exp_pos _).le
  have heR_nn : 0 ≤ mptFullErrR Ω α μr ε ν C₁ k₁ a ϑ Ndof curlθ1ε curlθ1hp := by
    rw [mptFullErrR_def]; positivity
  refine frobenius_norm_le_three_mul_of_entry_le heR_nn fun i j ↦ ?_
  refine (thm_5_5_mptR_full_error_le hB hα hμr hε hν.le hC₁ hk₁ Ndof
    hθ1 hθ1ε hθ1hp hreg₁ herr₁ i j).trans ?_
  rw [mptFullErrR_def]
  have hi : l2NormOn Ω (curlθ1hp i) ≤ ∑ n : Fin 3, l2NormOn Ω (curlθ1hp n) :=
    Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg Ω _) (Finset.mem_univ i)
  have hj : l2NormOn Ω (curlθ1hp j) ≤ ∑ n : Fin 3, l2NormOn Ω (curlθ1hp n) :=
    Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg Ω _) (Finset.mem_univ j)
  have hsum : Real.exp (-a * (Ndof : ℝ) ^ ϑ) + l2NormOn Ω (curlθ1hp i) +
      l2NormOn Ω (curlθ1hp j) ≤
      Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * ∑ n : Fin 3, l2NormOn Ω (curlθ1hp n) := by
    linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))

private lemma frobenius_mptI_full_error_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ε ν C₀ C₁ k₀ k₁ a ϑ : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hν : 0 < ν)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    {θ1 curlθ1 θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (hreg₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε)
    (hreg₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      expHpRate k₀ a ϑ Ndof)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) :
    ‖mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildehp θ1hp‖ ≤
      3 * mptFullErrI B α ε ν C₀ C₁ k₀ k₁ a ϑ Ndof θ0Tilde θ0Tildehp θ1ε θ1hp := by
  have hS1B : 0 ≤ ∑ n : Fin 3, l2NormOn B (θ1ε n) :=
    Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have hS1Bhp : 0 ≤ ∑ n : Fin 3, l2NormOn B (θ1hp n) :=
    Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have hKM : (0 : ℝ) ≤ max (2 * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)) 3 :=
    (by norm_num : (0 : ℝ) ≤ 3).trans (le_max_right _ _)
  have hKk01 : 0 ≤ max ((k₁ + k₀) ^ 2)
      (max (2 * (k₁ + k₀) * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tildehp n)) (k₁ + k₀)) :=
    (sq_nonneg (k₁ + k₀)).trans (le_max_left _ _)
  have hexp : 0 ≤ Real.exp (-a * (Ndof : ℝ) ^ ϑ) := (Real.exp_pos _).le
  have heI_nn : 0 ≤ mptFullErrI B α ε ν C₀ C₁ k₀ k₁ a ϑ Ndof θ0Tilde θ0Tildehp θ1ε θ1hp := by
    rw [mptFullErrI_def]; positivity
  refine frobenius_norm_le_three_mul_of_entry_le heI_nn fun i j ↦ ?_
  refine (thm_5_5_mptI_full_error_le hsub hbddB hα hε hν hC₀ hC₁ hk₀ hk₁ Ndof
    hθ0 hθ0ε hθ0hp hθ1 hθ1ε hθ1hp hreg₀ hreg₁ herr₀ herr₁ i j).trans ?_
  rw [mptFullErrI_def]
  have hi : l2NormOn B (θ1hp i) ≤ ∑ n : Fin 3, l2NormOn B (θ1hp n) :=
    Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ i)
  have hj : l2NormOn B (θ1hp j) ≤ ∑ n : Fin 3, l2NormOn B (θ1hp n) :=
    Finset.single_le_sum (fun n _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ j)
  have hsum : 1 + Real.exp (-a * (Ndof : ℝ) ^ ϑ) + l2NormOn B (θ1hp i) + l2NormOn B (θ1hp j) ≤
      1 + Real.exp (-a * (Ndof : ℝ) ^ ϑ) + 2 * ∑ n : Fin 3, l2NormOn B (θ1hp n) := by
    linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))

private lemma comm_four_term_linear_le {z m : ℝ} {M Mhp I Ihp : Matrix (Fin 3) (Fin 3) ℝ}
    {eM eI : ℝ}
    (hcomm : z ≤ m * ‖I‖ + ‖Mhp‖ * ‖I - Ihp‖ + ‖I - Ihp‖ * ‖M‖ + ‖Ihp‖ * m)
    (hM : m ≤ eM) (hI : ‖I - Ihp‖ ≤ eI) :
    z ≤ eM * (‖I‖ + ‖Ihp‖) + eI * (‖Mhp‖ + ‖M‖) := by
  have h1 := mul_le_mul_of_nonneg_right hM (norm_nonneg I)
  have h2 := mul_le_mul_of_nonneg_left hI (norm_nonneg Mhp)
  have h3 := mul_le_mul_of_nonneg_right hI (norm_nonneg M)
  have h4 := mul_le_mul_of_nonneg_left hM (norm_nonneg Ihp)
  linarith

/-- A-priori Frobenius error bound for the discrete commutator
$\mathcal{Z} - \mathcal{Z}^{hp}$ (`mptnumanalpaperv8.tex`, lines 1132–1139, where line 1135
prints $[\mathcal{N}^{(0),hp}, \mathcal{I}^{hp}]$ in place of
$[\mathcal{R}^{hp}, \mathcal{I}^{hp}]$), combining Theorem 5.5 (`thm_5_5_mptR_full_error_le`,
`thm_5_5_mptI_full_error_le`) with `frobenius_mptCommZ_sub_four_term_le`. -/
theorem mptCommZ_full_error_le {B Ω : Set Euclid3} (hB : MeasurableSet B) (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α μr ε ν C₀ C₁ k₀ k₁ a ϑ : ℝ}
    (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε) (hν : 0 < ν)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    {θ1 curlθ1 θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (hreg₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε)
    (hreg₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      expHpRate k₀ a ϑ Ndof)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) :
    let R := mptRMatrix B Ω α μr curlθ1
    let Rhp := mptRMatrix B Ω α μr curlθ1hp
    let I := mptIMatrix B α ν θ0Tilde θ1
    let Ihp := mptIMatrix B α ν θ0Tildehp θ1hp
    ‖mptCommZ R I - mptCommZ Rhp Ihp‖ ≤
      (3 * mptFullErrR Ω α μr ε ν C₁ k₁ a ϑ Ndof curlθ1ε curlθ1hp) * (‖I‖ + ‖Ihp‖) +
        (3 * mptFullErrI B α ε ν C₀ C₁ k₀ k₁ a ϑ Ndof θ0Tilde θ0Tildehp θ1ε θ1hp) *
          (‖Rhp‖ + ‖R‖) := by
  intro R Rhp I Ihp
  exact comm_four_term_linear_le (frobenius_mptCommZ_sub_four_term_le R Rhp I Ihp)
    (frobenius_mptR_full_error_le hB hα hμr hε hν hC₁ hk₁ Ndof hθ1 hθ1ε hθ1hp hreg₁ herr₁)
    (frobenius_mptI_full_error_le hsub hbddB hα hε hν hC₀ hC₁ hk₀ hk₁ Ndof
      hθ0 hθ0ε hθ0hp hθ1 hθ1ε hθ1hp hreg₀ hreg₁ herr₀ herr₁)

/-- A-priori Frobenius error bound for the discrete commutator
$\mathcal{Z}^{(0)} - \mathcal{Z}^{(0),hp}$ (`mptnumanalpaperv8.tex`, lines 1132–1139),
combining Theorem 5.5 (`thm_5_5_mptN0_full_error_le`, `thm_5_5_mptI_full_error_le`) with
`frobenius_mptCommZ0_sub_four_term_le`. -/
theorem mptCommZ0_full_error_le {B Ω : Set Euclid3} (hB : MeasurableSet B) (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α μr ε ν C₀ C₁ k₀ k₁ a ϑ : ℝ}
    (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε) (hν : 0 < ν)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    {θ1 curlθ1 θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (hreg₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε)
    (hreg₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      expHpRate k₀ a ϑ Ndof)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) :
    let N0 := mptN0Matrix B Ω α μr curlθ0Tilde
    let N0hp := mptN0Matrix B Ω α μr curlθ0Tildehp
    let I := mptIMatrix B α ν θ0Tilde θ1
    let Ihp := mptIMatrix B α ν θ0Tildehp θ1hp
    ‖mptCommZ0 N0 I - mptCommZ0 N0hp Ihp‖ ≤
      (3 * mptFullErrN0 Ω α μr ε C₀ k₀ a ϑ Ndof curlθ0Tildeε curlθ0Tildehp) * (‖I‖ + ‖Ihp‖) +
        (3 * mptFullErrI B α ε ν C₀ C₁ k₀ k₁ a ϑ Ndof θ0Tilde θ0Tildehp θ1ε θ1hp) *
          (‖N0hp‖ + ‖N0‖) := by
  intro N0 N0hp I Ihp
  exact comm_four_term_linear_le (frobenius_mptCommZ0_sub_four_term_le N0 N0hp I Ihp)
    (frobenius_mptN0_full_error_le hB hα hμr hε hC₀ hk₀ Ndof hθ0 hθ0ε hθ0hp hreg₀ herr₀)
    (frobenius_mptI_full_error_le hsub hbddB hα hε hν hC₀ hC₁ hk₀ hk₁ Ndof
      hθ0 hθ0ε hθ0hp hθ1 hθ1ε hθ1hp hreg₀ hreg₁ herr₀ herr₁)

/-- A-priori Frobenius error bound for the combined discrete commutator
$\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^{hp}$ (`mptnumanalpaperv8.tex`, lines 1132–1139),
combining Theorem 5.5 (`thm_5_5_mptN0_full_error_le`, `thm_5_5_mptR_full_error_le`,
`thm_5_5_mptI_full_error_le`) with `frobenius_mptCommZtilde_sub_four_term_le`. -/
theorem mptCommZtilde_full_error_le {B Ω : Set Euclid3} (hB : MeasurableSet B) (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α μr ε ν C₀ C₁ k₀ k₁ a ϑ : ℝ}
    (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε) (hν : 0 < ν)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (Ndof : ℕ)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    {θ1 curlθ1 θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ0hp : ∀ k, MemH0CurlOn Ω (θ0Tildehp k) (curlθ0Tildehp k))
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (hθ1hp : ∀ k, MemH0CurlOn Ω (θ1hp k) (curlθ1hp k))
    (hreg₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε)
    (hreg₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tildehp k) (curlθ0Tildeε k - curlθ0Tildehp k) ≤
      expHpRate k₀ a ϑ Ndof)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1hp k) (curlθ1ε k - curlθ1hp k) ≤
      expHpRate k₁ a ϑ Ndof) :
    let Rtilde := mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1
    let Rtildehp := mptRtildeMatrix B Ω α μr curlθ0Tildehp curlθ1hp
    let I := mptIMatrix B α ν θ0Tilde θ1
    let Ihp := mptIMatrix B α ν θ0Tildehp θ1hp
    ‖mptCommZtilde Rtilde I - mptCommZtilde Rtildehp Ihp‖ ≤
      (3 * (mptFullErrN0 Ω α μr ε C₀ k₀ a ϑ Ndof curlθ0Tildeε curlθ0Tildehp +
          mptFullErrR Ω α μr ε ν C₁ k₁ a ϑ Ndof curlθ1ε curlθ1hp)) * (‖I‖ + ‖Ihp‖) +
        (3 * mptFullErrI B α ε ν C₀ C₁ k₀ k₁ a ϑ Ndof θ0Tilde θ0Tildehp θ1ε θ1hp) *
          (‖Rtildehp‖ + ‖Rtilde‖) := by
  intro Rtilde Rtildehp I Ihp
  let N0 := mptN0Matrix B Ω α μr curlθ0Tilde
  let N0hp := mptN0Matrix B Ω α μr curlθ0Tildehp
  let R := mptRMatrix B Ω α μr curlθ1
  let Rhp := mptRMatrix B Ω α μr curlθ1hp
  have hN0 :=
    frobenius_mptN0_full_error_le hB hα hμr hε hC₀ hk₀ Ndof hθ0 hθ0ε hθ0hp hreg₀ herr₀
  have hR :=
    frobenius_mptR_full_error_le hB hα hμr hε hν hC₁ hk₁ Ndof hθ1 hθ1ε hθ1hp hreg₁ herr₁
  have hRt : Rtilde = N0 + R := mptRtildeMatrix_def _ _ _ _ _ _
  have hRthp : Rtildehp = N0hp + Rhp := mptRtildeMatrix_def _ _ _ _ _ _
  rw [hRt, hRthp]
  exact comm_four_term_linear_le
    (frobenius_mptCommZtilde_sub_four_term_le N0 N0hp R Rhp I Ihp)
    ((add_le_add hN0 hR).trans_eq (by ring))
    (frobenius_mptI_full_error_le hsub hbddB hα hε hν hC₀ hC₁ hk₀ hk₁ Ndof
      hθ0 hθ0ε hθ0hp hθ1 hθ1ε hθ1hp hreg₀ hreg₁ herr₀ herr₁)

/-- Counterexample for printed line 1135 (`mptnumanalpaperv8.tex`, Section 5.3), which writes
$\mathcal{Z}^{hp}(\nu) := [\mathcal{N}^{(0),hp}, \mathcal{I}^{hp}(\nu)]$ instead of
$[\mathcal{R}^{hp}(\nu), \mathcal{I}^{hp}(\nu)]$: even under exact zero discretization and
regularization error ($\mathcal{N}^{(0),hp} = \mathcal{N}^{(0)}$, $\mathcal{R}^{hp} = \mathcal{R}$,
$\mathcal{I}^{hp} = \mathcal{I}$), the printed formula gives a strictly positive commutator gap
$\|\mathcal{Z} - \mathcal{Z}^{(0),hp}\|_F > 0$, whereas `mptCommZ Rhp Ihp` matches `mptCommZ R I`
identically. -/
theorem mptCommZ_line_1135_typo_counterexample :
    let N0 : Matrix (Fin 3) (Fin 3) ℝ := 0
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    let I : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    N0.IsHermitian ∧ R.IsHermitian ∧ I.IsHermitian ∧
      ‖mptCommZ R I - mptCommZ R I‖ = 0 ∧
      0 < ‖mptCommZ R I - mptCommZ0 N0 I‖ := by
  intro N0 R I
  have hN0 : N0.IsHermitian := Matrix.isHermitian_zero
  have hR : R.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose _
  have hI : I.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [I]
  have hpos : 0 < ‖mptCommZ R I - mptCommZ0 N0 I‖ := by
    rw [norm_pos_iff]
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [mptCommZ_def, mptCommZ0_def, N0, R, I, Matrix.mul_apply] at h01
  exact ⟨hN0, hR, hI, by simp, hpos⟩

end Papers.arxiv_2502_13038
