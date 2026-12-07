module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14736.ModulusOfContinuity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nonlinear Modulus Renormalization for $C^1$ Free Boundary Regularity

This module formalizes the abstract nonlinear modulus renormalization core, the $C^1$
free-boundary renormalization sequence, the uniform-in-normalization potential majorant, and the
Alt--Phillips Hölder specialization from Section 5 of *Borderline regularity in singular free
boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.14736».renormStep`, `Papers.«arxiv-2508.14736».renormProd`,
  `Papers.«arxiv-2508.14736».renormFactors`: unified nonlinear renormalization step, cumulative
  product, and factor sequence, together with invariance (`renorm_step_props`, `renormProd_ind`),
  boundary saturation (`renormProd_eq_delta_of_half_lt`), and convergence to zero
  (`tendsto_renormProd_zero`).
* `Papers.«arxiv-2508.14736».c1RenormProd`, `Papers.«arxiv-2508.14736».c1RenormFactors`,
  `Papers.«arxiv-2508.14736».c1Modulus`: $C^1$ renormalization product and factor sequences,
  induced continuous modulus of continuity (`isModulusOfContinuity_c1Modulus`), and dyadic-to-ball
  $C^1$ bridge (`norm_le_two_mul_norm_mul_c1Modulus_of_dyadic`).
* `Papers.«arxiv-2508.14736».isModulusOfContinuity_uniformWeightSup` and
  `Papers.«arxiv-2508.14736».c1UniformPotential`: general parameter-supremum modulus lemma and
  uniform-in-normalization potential majorant dominating $(2^{-1}/K)^2 \sigma(K t)$ across all
  $K \ge \sqrt{M / \delta}$.
* `Papers.«arxiv-2508.14736».holder_renorm_factor_spec`,
  `Papers.«arxiv-2508.14736».c1RenormFactors_rpow_eq`,
  `Papers.«arxiv-2508.14736».c1RenormProd_rpow_eq`,
  `Papers.«arxiv-2508.14736».c1RenormFactors_rpow_of_one_lt`: Alt--Phillips Hölder specialization
  for $\sigma(t) = \delta t^\gamma$.

## Source correspondence

Corresponds to Section 5 of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
* Theorem 5.1 (`\label{C1 regularity at free boundary}`): `c1RenormFactors`, `c1RenormProd`,
  `c1Modulus`, `c1UniformPotential`, `tendsto_c1RenormProd_zero`, `c1RenormProd_smallness`,
  `norm_le_two_mul_norm_mul_c1Modulus_of_dyadic`.
* Remark 5.1 (`\label{rem}`): `holder_renorm_factor_spec`, `c1RenormFactors_rpow_eq`,
  `c1RenormProd_rpow_eq`, `c1RenormFactors_rpow_of_one_lt`.

## Formalization notes

1. **Theorem 5.1 (`\label{C1 regularity at free boundary}`, `arXiv:2508.14736v1`)**:
   * (a) The proof asserts $\sigma(2^{-1}) < \sigma(1) \le \delta$ and enforces
     $\mu_{k+1} \ge \mu_k$; strict inequality fails for nondecreasing moduli constant near $1$
     (such as $\sigma(t) = \min(4 \delta t, \delta)$). Selecting `renormStep` as the infimum of
     admissible ratios in $[2^{-1}, 1]$ without requiring $\mu_{k+1} \ge \mu_k$ preserves both
     inductive smallness and $a_k \to 0$ unconditionally (`tendsto_c1RenormProd_zero`).
   * (b) After normalizing by $K \ge \sqrt{\|\sigma\|_\infty / \delta}$, the rescaled potential
     $(2^{-1} / K)^2 \sigma(K t)$ depends on $K$; taking the supremum over
     $K \ge \sqrt{M / \delta}$ in `c1UniformPotential` produces a modulus of continuity
     independent of the solution norm.
2. **Remark 5.1 (`\label{rem}`, `arXiv:2508.14736v1`)**: For $\sigma(t) = \delta t^\gamma$ with
   $0 < \gamma < 2$, the algebraic fixed-point ratio $\mu = (2^{-1})^{\gamma / (2 - \gamma)}$
   satisfies $\mu \in [2^{-1}, 1)$ if and only if $0 < \gamma \le 1$ (`c1RenormFactors_rpow_eq`);
   when $1 < \gamma$, $\mu < 2^{-1}$, so the renormalization constrained to $[2^{-1}, 1]$ instead
   selects $\mu_k = 2^{-1}$ at every step (`c1RenormFactors_rpow_of_one_lt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter Metric Set Topology

/-! ### Unified Renormalization Core and $C^1$ Sequence -/

section RenormalizationCore

/-- Single-step nonlinear renormalization ratio in `[1 / 2, 1]` with exponent `p`, dyadic step
multiplier `s`, smallness threshold `δ`, modulus `σ`, step index `k`, and current cumulative
product `a`. -/
def renormStep (p s : ℕ) (δ : ℝ) (σ : ℝ → ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  sInf {t ∈ Icc (1 / 2 : ℝ) 1 | (a * t)⁻¹ ^ p * σ (a * t * (2⁻¹ : ℝ) ^ (s * (k + 1))) ≤ δ}

/-- Definitional unfolding of `renormStep`. -/
theorem renormStep_def (p s : ℕ) (δ : ℝ) (σ : ℝ → ℝ) (k : ℕ) (a : ℝ) :
    renormStep p s δ σ k a =
      sInf {t ∈ Icc (1 / 2 : ℝ) 1 |
        (a * t)⁻¹ ^ p * σ (a * t * (2⁻¹ : ℝ) ^ (s * (k + 1))) ≤ δ} := by rfl

/-- Cumulative nonlinear renormalization product `a_k = ∏_{i < k} μ_i` with parameters `p`, `s`,
threshold `δ`, and modulus `σ`. -/
def renormProd (p s : ℕ) (δ : ℝ) (σ : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => renormProd p s δ σ k * renormStep p s δ σ k (renormProd p s δ σ k)

/-- Initial value `renormProd p s δ σ 0 = 1`. -/
@[simp]
theorem renormProd_zero (p s : ℕ) (δ : ℝ) (σ : ℝ → ℝ) :
    renormProd p s δ σ 0 = 1 := by rfl

/-- Step recursion for `renormProd`. -/
theorem renormProd_succ (p s : ℕ) (δ : ℝ) (σ : ℝ → ℝ) (k : ℕ) :
    renormProd p s δ σ (k + 1) =
      renormProd p s δ σ k * renormStep p s δ σ k (renormProd p s δ σ k) := by rfl

/-- Step-`k` renormalization factor `μ_k = renormStep p s δ σ k (renormProd p s δ σ k)`. -/
def renormFactors (p s : ℕ) (δ : ℝ) (σ : ℝ → ℝ) (k : ℕ) : ℝ :=
  renormStep p s δ σ k (renormProd p s δ σ k)

/-- Definitional unfolding of `renormFactors`. -/
theorem renormFactors_def (p s : ℕ) (δ : ℝ) (σ : ℝ → ℝ) (k : ℕ) :
    renormFactors p s δ σ k = renormStep p s δ σ k (renormProd p s δ σ k) := by rfl

private lemma renormStep_continuousOn (p s : ℕ) {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ)
    (k : ℕ) {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ (a * t)⁻¹ ^ p * σ (a * t * (2⁻¹ : ℝ) ^ (s * (k + 1))))
      (Icc (1 / 2 : ℝ) 1) := by
  have hinv : ContinuousOn (fun t : ℝ ↦ (a * t)⁻¹ ^ p) (Icc (1 / 2 : ℝ) 1) :=
    ((continuousOn_const.mul continuousOn_id).inv₀ fun t ht h0 ↦ by
      have hpos : 0 < a * t := mul_pos ha0 (by linarith [ht.1])
      exact hpos.ne' (by simpa using h0)).pow p
  have harg : ContinuousOn (fun t : ℝ ↦ a * t * (2⁻¹ : ℝ) ^ (s * (k + 1))) (Icc (1 / 2 : ℝ) 1) :=
    (continuousOn_const.mul continuousOn_id).mul continuousOn_const
  have hmap :
      MapsTo (fun t : ℝ ↦ a * t * (2⁻¹ : ℝ) ^ (s * (k + 1))) (Icc (1 / 2 : ℝ) 1) (Ici 0) :=
    fun t ht ↦ mem_Ici.2 (mul_nonneg (mul_nonneg ha0.le (by linarith [ht.1])) (by positivity))
  exact hinv.mul (hσ.continuousOn.comp harg hmap)

/-- Admissibility and range `[1 / 2, 1]` of `renormStep` when the current product `a > 0`
satisfies the step-`k` smallness estimate. -/
theorem renorm_step_props (p s : ℕ) {δ : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModulusOfContinuity σ) (k : ℕ) {a : ℝ} (ha0 : 0 < a)
    (ha_small : a⁻¹ ^ p * σ (a * (2⁻¹ : ℝ) ^ (s * k)) ≤ δ) :
    renormStep p s δ σ k a ∈ Icc (1 / 2 : ℝ) 1 ∧
      (a * renormStep p s δ σ k a)⁻¹ ^ p *
        σ (a * renormStep p s δ σ k a * (2⁻¹ : ℝ) ^ (s * (k + 1))) ≤ δ := by
  let f : ℝ → ℝ := fun t ↦ (a * t)⁻¹ ^ p * σ (a * t * (2⁻¹ : ℝ) ^ (s * (k + 1)))
  have hS_closed : IsClosed {t ∈ Icc (1 / 2 : ℝ) 1 | f t ≤ δ} :=
    (renormStep_continuousOn p s hσ k ha0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h1_mem : (1 : ℝ) ∈ {t ∈ Icc (1 / 2 : ℝ) 1 | f t ≤ δ} := by
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    have hpow : (2⁻¹ : ℝ) ^ (s * (k + 1)) ≤ (2⁻¹ : ℝ) ^ (s * k) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by nlinarith)
    have hσ_le : σ (a * 1 * (2⁻¹ : ℝ) ^ (s * (k + 1))) ≤ σ (a * (2⁻¹ : ℝ) ^ (s * k)) :=
      hσ.le_of_le (by positivity) (by linarith [mul_le_mul_of_nonneg_left hpow ha0.le])
    calc f 1 = a⁻¹ ^ p * σ (a * 1 * (2⁻¹ : ℝ) ^ (s * (k + 1))) := by simp [f]
      _ ≤ a⁻¹ ^ p * σ (a * (2⁻¹ : ℝ) ^ (s * k)) := mul_le_mul_of_nonneg_left hσ_le (by positivity)
      _ ≤ δ := ha_small
  exact hS_closed.csInf_mem ⟨1, h1_mem⟩ (bddBelow_Icc.mono fun _ ht ↦ ht.1)

/-- Inductive positivity, upper bound `≤ 1`, and smallness invariant for `renormProd`. -/
theorem renormProd_ind (p s : ℕ) {δ : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModulusOfContinuity σ) (hσ1 : σ 1 ≤ δ) (k : ℕ) :
    0 < renormProd p s δ σ k ∧ renormProd p s δ σ k ≤ 1 ∧
      (renormProd p s δ σ k)⁻¹ ^ p * σ (renormProd p s δ σ k * (2⁻¹ : ℝ) ^ (s * k)) ≤ δ := by
  induction k with
  | zero =>
    refine ⟨one_pos, le_rfl, ?_⟩
    simpa [renormProd] using hσ1
  | succ k ih =>
    obtain ⟨ha_pos, ha_le, ha_small⟩ := ih
    obtain ⟨hμ_mem, hμ_small⟩ := renorm_step_props p s hσ k ha_pos ha_small
    exact ⟨mul_pos ha_pos (by linarith [hμ_mem.1]),
      (mul_le_of_le_one_right ha_pos.le hμ_mem.2).trans ha_le, hμ_small⟩

/-- Whenever `1 / 2 < renormFactors p s δ σ k`, equality holds in the step-`(k + 1)` smallness
condition. -/
theorem renormProd_eq_delta_of_half_lt (p s : ℕ) {δ : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModulusOfContinuity σ) (hσ1 : σ 1 ≤ δ) {k : ℕ}
    (hk : 1 / 2 < renormFactors p s δ σ k) :
    (renormProd p s δ σ (k + 1))⁻¹ ^ p *
      σ (renormProd p s δ σ (k + 1) * (2⁻¹ : ℝ) ^ (s * (k + 1))) = δ := by
  have ha0 := (renormProd_ind p s hσ hσ1 k).1
  refine le_antisymm (renormProd_ind p s hσ hσ1 (k + 1)).2.2 (le_of_not_gt fun hlt ↦ ?_)
  set a := renormProd p s δ σ k
  set μ := renormFactors p s δ σ k
  let f : ℝ → ℝ := fun t ↦ (a * t)⁻¹ ^ p * σ (a * t * (2⁻¹ : ℝ) ^ (s * (k + 1)))
  have hμ_mem : μ ∈ Icc (1 / 2 : ℝ) 1 :=
    (renorm_step_props p s hσ k ha0 (renormProd_ind p s hσ hσ1 k).2.2).1
  have hev := ((renormStep_continuousOn p s hσ k ha0 μ hμ_mem).eventually
    (gt_mem_nhds (by simpa [f, μ, a, renormProd, renormFactors] using hlt : f μ < δ)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hball⟩ := hev
  let t₀ : ℝ := max (1 / 2 : ℝ) (μ - r / 2)
  have ht₀_mem : t₀ ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hμ_mem.2])⟩
  have hdist : dist t₀ μ < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 (max_lt hk (by linarith))), neg_sub]
    linarith [le_max_right (1 / 2 : ℝ) (μ - r / 2)]
  have hμ_le : μ ≤ t₀ :=
    csInf_le (bddBelow_Icc.mono fun _ ht ↦ ht.1) ⟨ht₀_mem, (hball hdist ht₀_mem).le⟩
  linarith [max_lt hk (show μ - r / 2 < μ by linarith)]

/-- Convergence to zero of `renormProd p s δ σ` as `k → ∞` whenever `1 ≤ s`, `0 < δ`,
`IsModulusOfContinuity σ`, and `σ 1 ≤ δ`. -/
theorem tendsto_renormProd_zero (p s : ℕ) (hs : 1 ≤ s) {δ : ℝ} (hδ : 0 < δ)
    {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ) (hσ1 : σ 1 ≤ δ) :
    Tendsto (renormProd p s δ σ) atTop (𝓝 0) := by
  let a := renormProd p s δ σ
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ mul_le_of_le_one_right
    (renormProd_ind p s hσ hσ1 k).1.le
    (renorm_step_props p s hσ k (renormProd_ind p s hσ hσ1 k).1
      (renormProd_ind p s hσ hσ1 k).2.2).1.2
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ (renormProd_ind p s hσ hσ1 k).1.le
  have ha_bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; exact ha0 k⟩
  set a_lim : ℝ := ⨅ k : ℕ, a k
  have ha_lim_tend : Tendsto a atTop (𝓝 a_lim) := tendsto_atTop_ciInf ha_anti ha_bdd
  have ha_lim_zero : a_lim = 0 := by
    by_contra hne
    have ha_lim_pos : 0 < a_lim := lt_of_le_of_ne (le_ciInf ha0) (Ne.symm hne)
    by_cases hstab : ∃ K : ℕ, ∀ k ≥ K, renormFactors p s δ σ k = 1 / 2
    · obtain ⟨K, hK⟩ := hstab
      have hform : ∀ m : ℕ, a (m + K) = a K * (1 / 2 : ℝ) ^ m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          dsimp only [a] at ihm ⊢
          rw [Nat.add_right_comm, show renormProd p s δ σ (m + K + 1) =
              renormProd p s δ σ (m + K) * renormFactors p s δ σ (m + K) from rfl,
            ihm, hK (m + K) (Nat.le_add_left K m), pow_succ, mul_assoc]
      have hgeom : Tendsto (fun m : ℕ ↦ a (m + K)) atTop (𝓝 0) := by
        simp_rw [hform]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (a K)
      exact ha_lim_pos.ne'
        (tendsto_nhds_unique (ha_lim_tend.comp (tendsto_add_atTop_nat K)) hgeom)
    · push Not at hstab
      have hcont := hσ.continuousOn 0 (mem_Ici.2 le_rfl)
      have hev := hcont.tendsto.eventually
        (gt_mem_nhds (by simpa [hσ.map_zero] using show 0 < δ * a_lim ^ p by positivity))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨η, hη, hη_bound⟩ := hev
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hη (show (2⁻¹ : ℝ) < 1 by norm_num)
      obtain ⟨k, hkK, hk_ne⟩ := hstab K
      have hμ_ge := (renorm_step_props p s hσ k (renormProd_ind p s hσ hσ1 k).1
        (renormProd_ind p s hσ hσ1 k).2.2).1.1
      have heq := renormProd_eq_delta_of_half_lt p s hσ hσ1 (lt_of_le_of_ne hμ_ge (Ne.symm hk_ne))
      have ha_k1_pos : 0 < a (k + 1) := (renormProd_ind p s hσ hσ1 (k + 1)).1
      have harg_mem : a (k + 1) * (2⁻¹ : ℝ) ^ (s * (k + 1)) ∈ Ici 0 :=
        mem_Ici.2 (mul_nonneg ha_k1_pos.le (by positivity))
      have harg_dist : dist (a (k + 1) * (2⁻¹ : ℝ) ^ (s * (k + 1))) 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mem_Ici.1 harg_mem)]
        calc a (k + 1) * (2⁻¹ : ℝ) ^ (s * (k + 1))
            ≤ 1 * (2⁻¹ : ℝ) ^ (s * (k + 1)) :=
              mul_le_mul_of_nonneg_right (renormProd_ind p s hσ hσ1 (k + 1)).2.1 (by positivity)
          _ ≤ (2⁻¹ : ℝ) ^ K := by
            rw [one_mul]; exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by nlinarith)
          _ < η := hK
      have hσ_lt : σ (a (k + 1) * (2⁻¹ : ℝ) ^ (s * (k + 1))) < δ * a_lim ^ p :=
        hη_bound harg_dist harg_mem
      have hσ_eq : σ (a (k + 1) * (2⁻¹ : ℝ) ^ (s * (k + 1))) = δ * a (k + 1) ^ p := by
        have hpos_sq : a (k + 1) ≠ 0 := ha_k1_pos.ne'
        calc σ (a (k + 1) * (2⁻¹ : ℝ) ^ (s * (k + 1)))
            = a (k + 1) ^ p *
                ((a (k + 1))⁻¹ ^ p * σ (a (k + 1) * (2⁻¹ : ℝ) ^ (s * (k + 1)))) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos_sq, one_pow, one_mul]
          _ = δ * a (k + 1) ^ p := by rw [heq, mul_comm]
      have hsq_le : δ * a_lim ^ p ≤ δ * a (k + 1) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_ciInf ha0) (ciInf_le ha_bdd (k + 1)) p)
          hδ.le
      linarith
  simpa [ha_lim_zero] using ha_lim_tend

/-- Cumulative renormalization product `a_k = ∏_{i < k} μ_i` for the $C^1$ free-boundary
iteration with threshold `δ` and potential modulus `σ`. -/
def c1RenormProd (δ : ℝ) (σ : ℝ → ℝ) : ℕ → ℝ := renormProd 2 1 δ σ

/-- Definitional unfolding of `c1RenormProd`. -/
theorem c1RenormProd_def (δ : ℝ) (σ : ℝ → ℝ) : c1RenormProd δ σ = renormProd 2 1 δ σ := by rfl

/-- Step-`k` renormalization factor `μ_k ∈ [1 / 2, 1]` selected as the smallest ratio in
`[1 / 2, 1]` preserving `(a_{k+1})⁻¹ ^ 2 * σ (a_{k+1} * 2⁻¹ ^ (k + 1)) ≤ δ`. -/
def c1RenormFactors (δ : ℝ) (σ : ℝ → ℝ) (k : ℕ) : ℝ := renormFactors 2 1 δ σ k

/-- Definitional unfolding of `c1RenormFactors`. -/
theorem c1RenormFactors_def (δ : ℝ) (σ : ℝ → ℝ) (k : ℕ) :
    c1RenormFactors δ σ k = renormFactors 2 1 δ σ k := by rfl

/-- Initial value `c1RenormProd δ σ 0 = 1`. -/
@[simp]
theorem c1RenormProd_zero (δ : ℝ) (σ : ℝ → ℝ) : c1RenormProd δ σ 0 = 1 := by rfl

/-- Step recursion `c1RenormProd δ σ (k + 1) = c1RenormProd δ σ k * c1RenormFactors δ σ k`. -/
theorem c1RenormProd_succ (δ : ℝ) (σ : ℝ → ℝ) (k : ℕ) :
    c1RenormProd δ σ (k + 1) = c1RenormProd δ σ k * c1RenormFactors δ σ k := by rfl

/-- Finite-product representation `c1RenormProd δ σ k = ∏ i < k, c1RenormFactors δ σ i`. -/
theorem c1RenormProd_eq_prod (δ : ℝ) (σ : ℝ → ℝ) (k : ℕ) :
    c1RenormProd δ σ k = ∏ i ∈ Finset.range k, c1RenormFactors δ σ i := by
  induction k with
  | zero => simp
  | succ k ih => rw [c1RenormProd_succ, Finset.prod_range_succ, ih]

/-- Each $C^1$ renormalization factor lies in `[1 / 2, 1]`. -/
theorem c1RenormFactors_mem_Icc {δ : ℝ} {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ)
    (hσ1 : σ 1 ≤ δ) (k : ℕ) : 1 / 2 ≤ c1RenormFactors δ σ k ∧ c1RenormFactors δ σ k ≤ 1 :=
  (renorm_step_props 2 1 hσ k (renormProd_ind 2 1 hσ hσ1 k).1
    (renormProd_ind 2 1 hσ hσ1 k).2.2).1

/-- Each cumulative product `c1RenormProd δ σ k` is strictly positive. -/
theorem c1RenormProd_pos {δ : ℝ} {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ)
    (hσ1 : σ 1 ≤ δ) (k : ℕ) : 0 < c1RenormProd δ σ k :=
  (renormProd_ind 2 1 hσ hσ1 k).1

/-- Each cumulative product `c1RenormProd δ σ k` is nonnegative. -/
theorem c1RenormProd_nonneg {δ : ℝ} {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ)
    (hσ1 : σ 1 ≤ δ) (k : ℕ) : 0 ≤ c1RenormProd δ σ k :=
  (c1RenormProd_pos hσ hσ1 k).le

/-- Each cumulative product `c1RenormProd δ σ k` is at most `1`. -/
theorem c1RenormProd_le_one {δ : ℝ} {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ)
    (hσ1 : σ 1 ≤ δ) (k : ℕ) : c1RenormProd δ σ k ≤ 1 :=
  (renormProd_ind 2 1 hσ hσ1 k).2.1

/-- The cumulative product sequence `c1RenormProd δ σ` is antitone. -/
theorem antitone_c1RenormProd {δ : ℝ} {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ)
    (hσ1 : σ 1 ≤ δ) : Antitone (c1RenormProd δ σ) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [c1RenormProd_succ]
    exact mul_le_of_le_one_right (c1RenormProd_nonneg hσ hσ1 k)
      (c1RenormFactors_mem_Icc hσ hσ1 k).2

/-- At every step `k`, `(c1RenormProd δ σ k)⁻¹ ^ 2 * σ (c1RenormProd δ σ k * 2⁻¹ ^ k) ≤ δ`. -/
theorem c1RenormProd_smallness {δ : ℝ} {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ)
    (hσ1 : σ 1 ≤ δ) (k : ℕ) :
    (c1RenormProd δ σ k)⁻¹ ^ 2 * σ (c1RenormProd δ σ k * (2⁻¹ : ℝ) ^ k) ≤ δ := by
  simpa [c1RenormProd] using (renormProd_ind 2 1 hσ hσ1 k).2.2

/-- Whenever `μ_k > 1 / 2`, equality holds in the smallness condition at step `k + 1`. -/
theorem c1RenormProd_eq_delta_of_half_lt {δ : ℝ} {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ)
    (hσ1 : σ 1 ≤ δ) {k : ℕ} (hk : 1 / 2 < c1RenormFactors δ σ k) :
    (c1RenormProd δ σ (k + 1))⁻¹ ^ 2 *
      σ (c1RenormProd δ σ (k + 1) * (2⁻¹ : ℝ) ^ (k + 1)) = δ := by
  simpa [c1RenormProd] using renormProd_eq_delta_of_half_lt 2 1 hσ hσ1 hk

/-- Convergence to zero of the $C^1$ renormalization product sequence `c1RenormProd δ σ`. -/
theorem tendsto_c1RenormProd_zero {δ : ℝ} {σ : ℝ → ℝ} (hδ : 0 < δ)
    (hσ : IsModulusOfContinuity σ) (hσ1 : σ 1 ≤ δ) :
    Tendsto (c1RenormProd δ σ) atTop (𝓝 0) :=
  tendsto_renormProd_zero 2 1 le_rfl hδ hσ hσ1

/-- Continuous $C^1$ modulus of continuity associated to `c1RenormProd δ σ`. -/
def c1Modulus (δ : ℝ) (σ : ℝ → ℝ) (ρ : ℝ) : ℝ := dyadicModulus (c1RenormProd δ σ) ρ

/-- Definitional unfolding of `c1Modulus`. -/
theorem c1Modulus_def (δ : ℝ) (σ : ℝ → ℝ) (ρ : ℝ) :
    c1Modulus δ σ ρ = dyadicModulus (c1RenormProd δ σ) ρ := by rfl

/-- `c1Modulus δ σ` is a modulus of continuity whenever `0 < δ`, `IsModulusOfContinuity σ`,
and `σ 1 ≤ δ`. -/
theorem isModulusOfContinuity_c1Modulus {δ : ℝ} {σ : ℝ → ℝ} (hδ : 0 < δ)
    (hσ : IsModulusOfContinuity σ) (hσ1 : σ 1 ≤ δ) :
    IsModulusOfContinuity (c1Modulus δ σ) := by
  rw [show c1Modulus δ σ = dyadicModulus (c1RenormProd δ σ) from funext (c1Modulus_def δ σ)]
  exact isModulusOfContinuity_dyadicModulus (antitone_c1RenormProd hσ hσ1)
    (c1RenormProd_nonneg hσ hσ1) (tendsto_c1RenormProd_zero hδ hσ hσ1)

/-- `c1Modulus δ σ` dominates `c1RenormProd δ σ k` whenever `(2⁻¹ : ℝ) ^ (k + 1) < ρ`. -/
theorem c1RenormProd_le_c1Modulus_of_pow_lt {δ : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModulusOfContinuity σ) (hσ1 : σ 1 ≤ δ) (k : ℕ) {ρ : ℝ}
    (hρ : (2⁻¹ : ℝ) ^ (k + 1) < ρ) :
    c1RenormProd δ σ k ≤ c1Modulus δ σ ρ := by
  rw [c1Modulus_def]
  exact le_dyadicModulus_of_pow_lt (antitone_c1RenormProd hσ hσ1)
    (c1RenormProd_nonneg hσ hσ1) k hρ

/-- Dyadic-to-pointwise $C^1$ bridge: if `|v x| ≤ 2⁻¹ ^ k * c1RenormProd δ σ k` holds on every
ball `‖x‖ ≤ 2⁻¹ ^ k`, then for every `x` with `‖x‖ ≤ 1 / 2`,
`|v x| ≤ 2 * ‖x‖ * c1Modulus δ σ ‖x‖`. -/
theorem norm_le_two_mul_norm_mul_c1Modulus_of_dyadic {E : Type*} [NormedAddCommGroup E]
    {v : E → ℝ} {δ : ℝ} {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ) (hσ1 : σ 1 ≤ δ)
    (hv : ∀ k : ℕ, ∀ x : E, ‖x‖ ≤ (2⁻¹ : ℝ) ^ k → |v x| ≤ (2⁻¹ : ℝ) ^ k * c1RenormProd δ σ k)
    {x : E} (hx : ‖x‖ ≤ 1 / 2) :
    |v x| ≤ 2 * ‖x‖ * c1Modulus δ σ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have h0 : ∀ k : ℕ, |v 0| ≤ (2⁻¹ : ℝ) ^ k := fun k ↦
      (hv k 0 (by simp)).trans <|
        (mul_le_of_le_one_right (by positivity) (c1RenormProd_le_one hσ hσ1 k))
    have hv0 : v 0 = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (abs_pos.2 hne) (show (2⁻¹ : ℝ) < 1 by norm_num)
      linarith [h0 k]
    simp [hv0]
  · obtain ⟨k, hk_lt, hk_le⟩ := exists_dyadic_lt_le (r := (2⁻¹ : ℝ)) (by norm_num)
      (norm_pos_iff.2 hx0) (hx.trans (by norm_num))
    have hpow_le : (2⁻¹ : ℝ) ^ k ≤ 2 * ‖x‖ := by
      have hpow_eq : (2⁻¹ : ℝ) ^ k = 2 * (2⁻¹ : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      linarith
    calc |v x| ≤ (2⁻¹ : ℝ) ^ k * c1RenormProd δ σ k := hv k x hk_le
      _ ≤ (2 * ‖x‖) * c1Modulus δ σ ‖x‖ :=
        mul_le_mul hpow_le (c1RenormProd_le_c1Modulus_of_pow_lt hσ hσ1 k hk_lt)
          (c1RenormProd_nonneg hσ hσ1 k) (by positivity)
      _ = 2 * ‖x‖ * c1Modulus δ σ ‖x‖ := by ring

end RenormalizationCore

/-! ### Uniform-in-Normalization Potential Majorants -/

section UniformMajorant

/-- Taking the supremum over `K ∈ [K₀, ∞)` of `w K * ψ (K * t)` yields a modulus of continuity
whenever `K₀ > 0`, `w` is continuous and nonnegative on `[K₀, ∞)` with `w K * B → 0` as
`K → ∞`, and `ψ` is a modulus of continuity bounded above by `B` on `[0, ∞)`. -/
theorem isModulusOfContinuity_uniformWeightSup {K₀ B : ℝ} (hK₀ : 0 < K₀)
    {w ψ : ℝ → ℝ} (hw_cont : ContinuousOn w (Ici K₀)) (hw_nonneg : ∀ K ≥ K₀, 0 ≤ w K)
    (hw_decay : ∀ ε > 0, ∃ K₁ ≥ K₀, ∀ K ≥ K₁, w K * B < ε)
    (hψ : IsModulusOfContinuity ψ) (hψ_bd : ∀ s ≥ 0, ψ s ≤ B) :
    IsModulusOfContinuity
      (fun t : ℝ ↦ if 0 ≤ t then sSup ((fun K ↦ w K * ψ (K * t)) '' Ici K₀) else 0) := by
  let Φ : ℝ → ℝ := fun t ↦ if 0 ≤ t then sSup ((fun K ↦ w K * ψ (K * t)) '' Ici K₀) else 0
  have hS_ne : ∀ t : ℝ, ((fun K ↦ w K * ψ (K * t)) '' Ici K₀).Nonempty :=
    fun t ↦ ⟨w K₀ * ψ (K₀ * t), K₀, mem_Ici.2 le_rfl, rfl⟩
  have hS_bdd : ∀ t ≥ 0, ∃ U : ℝ, ∀ y ∈ (fun K ↦ w K * ψ (K * t)) '' Ici K₀, y ≤ U := by
    intro t ht
    obtain ⟨K₁, _, hK₁_bd⟩ := hw_decay 1 one_pos
    obtain ⟨M_w, hMw⟩ := ((isCompact_Icc (a := K₀) (b := K₁)).image_of_continuousOn
      (hw_cont.mono Icc_subset_Ici_self)).bddAbove
    refine ⟨max 1 (max 0 M_w * B), ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    rcases le_or_gt K K₁ with hle | hgt
    · exact (mul_le_mul ((hMw ⟨K, ⟨hK, hle⟩, rfl⟩).trans (le_max_right _ _))
        (hψ_bd (K * t) (mul_nonneg (hK₀.trans_le hK).le ht))
        (hψ.nonneg (mul_nonneg (hK₀.trans_le hK).le ht)) (le_max_left _ _)).trans
        (le_max_right _ _)
    · exact ((mul_le_mul_of_nonneg_left (hψ_bd (K * t) (mul_nonneg (hK₀.trans_le hK).le ht))
        (hw_nonneg K hK)).trans (hK₁_bd K hgt.le).le).trans (le_max_left _ _)
  have hΦ_nonneg : ∀ t ≥ 0, 0 ≤ Φ t := fun t ht ↦ by
    rw [show Φ t = sSup ((fun K ↦ w K * ψ (K * t)) '' Ici K₀) from ite_eq_left_iff.mpr fun h ↦
      absurd ht h]
    obtain ⟨U, hU⟩ := hS_bdd t ht
    exact (mul_nonneg (hw_nonneg K₀ le_rfl) (hψ.nonneg (mul_nonneg hK₀.le ht))).trans
      (le_csSup ⟨U, hU⟩ ⟨K₀, mem_Ici.2 le_rfl, rfl⟩)
  rw [isModulusOfContinuity_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
    rintro ⟨t₀, ht₀⟩ ε hε
    change t₀ ∈ Ici 0 at ht₀
    obtain ⟨K₁, _, hK₁_bd⟩ := hw_decay (ε / 2) (half_pos hε)
    let P : Set (ℝ × ℝ) := Icc K₀ K₁ ×ˢ Icc 0 (t₀ + 1)
    let F : ℝ × ℝ → ℝ := fun p ↦ w p.1 * ψ (p.1 * p.2)
    have hF_cont : ContinuousOn F P :=
      (hw_cont.comp continuousOn_fst fun p (hp : p ∈ P) ↦ mem_Ici.2 hp.1.1).mul
        (hψ.continuousOn.comp (continuousOn_fst.mul continuousOn_snd)
          fun p (hp : p ∈ P) ↦ mem_Ici.2 (mul_nonneg (hK₀.trans_le hp.1.1).le hp.2.1))
    obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_cont)
      (ε / 2) (half_pos hε)
    refine ⟨min 1 δ', lt_min one_pos hδ', fun ⟨t, ht⟩ hdist ↦ ?_⟩
    change t ∈ Ici 0 at ht
    have hdt : dist t t₀ < min 1 δ' := by simpa [Subtype.dist_eq] using hdist
    have ht_mem : t ∈ Icc 0 (t₀ + 1) :=
      ⟨ht, by linarith [(abs_lt.1 ((Real.dist_eq t t₀) ▸ hdt.trans_le (min_le_left _ _))).2]⟩
    have hpt_diff : ∀ K ∈ Icc K₀ K₁, |F (K, t) - F (K, t₀)| < ε / 2 := fun K hK ↦ by
      have hpd : dist (K, t) (K, t₀) < δ' := by
        simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
          hdt.trans_le (min_le_right _ _)
      simpa [Real.dist_eq] using huc (K, t) ⟨hK, ht_mem⟩ (K, t₀) ⟨hK, ⟨ht₀, by linarith⟩⟩ hpd
    have h_step : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ →
        (∀ K ∈ Icc K₀ K₁, F (K, s₁) - F (K, s₂) < ε / 2) → Φ s₁ ≤ Φ s₂ + ε / 2 := by
      intro s₁ s₂ hs₁ hs₂ hdiff
      dsimp only [Φ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs₁ h]
      refine csSup_le (hS_ne s₁) ?_
      rintro _ ⟨K, hK, rfl⟩
      rcases le_or_gt K K₁ with hle | hgt
      · obtain ⟨U, hU⟩ := hS_bdd s₂ hs₂
        have hF_le : F (K, s₂) ≤ Φ s₂ := by
          dsimp only [Φ]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs₂ h]
          exact le_csSup ⟨U, hU⟩ ⟨K, hK, rfl⟩
        linarith [hdiff K ⟨hK, hle⟩]
      · have htail : w K * ψ (K * s₁) < ε / 2 :=
          (mul_le_mul_of_nonneg_left (hψ_bd _ (mul_nonneg (hK₀.trans_le hK).le hs₁))
            (hw_nonneg K hK)).trans_lt (hK₁_bd K hgt.le)
        linarith [htail, hΦ_nonneg s₂ hs₂]
    have h12 := h_step t t₀ ht ht₀ fun K hK ↦ (abs_lt.1 (hpt_diff K hK)).2
    have h21 := h_step t₀ t ht₀ ht fun K hK ↦ by linarith [(abs_lt.1 (hpt_diff K hK)).1]
    change dist (Φ t) (Φ t₀) < ε
    rw [Real.dist_eq]; exact abs_lt.2 ⟨by linarith, by linarith⟩
  · intro t₁ ht₁ t₂ ht₂ hle
    change Φ t₁ ≤ Φ t₂
    dsimp only [Φ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ici.1 ht₁) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ici.1 ht₂) h]
    obtain ⟨U, hU⟩ := hS_bdd t₂ ht₂
    refine csSup_le (hS_ne t₁) ?_
    rintro _ ⟨K, hK, rfl⟩
    exact (mul_le_mul_of_nonneg_left
      (hψ.le_of_le (mul_nonneg (hK₀.trans_le hK).le ht₁)
        (mul_le_mul_of_nonneg_left hle (hK₀.trans_le hK).le))
      (hw_nonneg K hK)).trans (le_csSup ⟨U, hU⟩ ⟨K, hK, rfl⟩)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : (0 : ℝ) ≤ 0) h]
    have hzero : (fun K ↦ w K * ψ (K * 0)) '' Ici K₀ = {0} := by
      ext y; simp only [mul_zero, hψ.map_zero, mul_zero, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨K₀, le_rfl, h.symm⟩⟩
    rw [hzero, csSup_singleton]

/-- Uniform-in-normalization potential majorant for the $C^1$ theorem:
`c1UniformPotential δ M σ t = sup_{K ≥ √(M / δ)} (2⁻¹ / K)^2 * σ (K * t)` for `t ≥ 0` (and `0` for
`t < 0`). -/
def c1UniformPotential (δ M : ℝ) (σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then
    sSup ((fun K : ℝ ↦ (2⁻¹ / K) ^ 2 * σ (K * t)) '' Ici √(M / δ))
  else 0

/-- Definitional unfolding of `c1UniformPotential`. -/
theorem c1UniformPotential_def (δ M : ℝ) (σ : ℝ → ℝ) (t : ℝ) :
    c1UniformPotential δ M σ t =
      if 0 ≤ t then
        sSup ((fun K : ℝ ↦ (2⁻¹ / K) ^ 2 * σ (K * t)) '' Ici √(M / δ))
      else 0 := by rfl

/-- `c1UniformPotential δ M σ` is a modulus of continuity whenever `0 < δ`, `0 < M`, and `σ` is
a modulus of continuity bounded above by `M` on `[0, ∞)`. -/
theorem isModulusOfContinuity_c1UniformPotential {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ) (hσ_bd : ∀ t ≥ 0, σ t ≤ M) :
    IsModulusOfContinuity (c1UniformPotential δ M σ) := by
  rw [show c1UniformPotential δ M σ = fun t : ℝ ↦ if 0 ≤ t then
      sSup ((fun K : ℝ ↦ (2⁻¹ / K) ^ 2 * σ (K * t)) '' Ici √(M / δ)) else 0
    from funext (c1UniformPotential_def δ M σ)]
  have hK₀ : 0 < √(M / δ) := Real.sqrt_pos.2 (div_pos hM hδ)
  refine isModulusOfContinuity_uniformWeightSup hK₀ (w := fun K ↦ (2⁻¹ / K) ^ 2)
    ((continuousOn_const.div continuousOn_id fun K hK ↦ (hK₀.trans_le hK).ne').pow 2)
    (fun _ _ ↦ by positivity) ?_ hσ hσ_bd
  intro ε hε
  refine ⟨max √(M / δ) (√(M / ε) + 1), le_max_left _ _, fun K hK ↦ ?_⟩
  have hK_gt : √(M / ε) < K := by linarith [le_max_right √(M / δ) (√(M / ε) + 1)]
  have hsq : M / ε < K ^ 2 :=
    (Real.sq_sqrt (div_pos hM hε).le).symm.trans_lt
      (pow_lt_pow_left₀ hK_gt (Real.sqrt_nonneg _) two_ne_zero)
  calc (2⁻¹ / K) ^ 2 * M = M / (4 * K ^ 2) := by ring
    _ < M / (4 * (M / ε)) := by gcongr
    _ = ε / 4 := by field_simp
    _ < ε := by linarith

/-- `c1UniformPotential δ M σ t ≤ δ / 4` for all `t`. -/
theorem c1UniformPotential_le {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {σ : ℝ → ℝ} (hσ_bd : ∀ t ≥ 0, σ t ≤ M) (t : ℝ) :
    c1UniformPotential δ M σ t ≤ δ / 4 := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [c1UniformPotential_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 ht)]; positivity
  · rw [c1UniformPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    have hK₀ : 0 < √(M / δ) := Real.sqrt_pos.2 (div_pos hM hδ)
    refine csSup_le ⟨(2⁻¹ / √(M / δ)) ^ 2 * σ (√(M / δ) * t), √(M / δ), mem_Ici.2 le_rfl, rfl⟩ ?_
    rintro _ ⟨K, hK, rfl⟩
    have hK_sq : M / δ ≤ K ^ 2 := (Real.sq_sqrt (div_pos hM hδ).le).symm.trans_le
      (pow_le_pow_left₀ hK₀.le hK 2)
    calc (2⁻¹ / K) ^ 2 * σ (K * t)
        ≤ (2⁻¹ / K) ^ 2 * M :=
          mul_le_mul_of_nonneg_left (hσ_bd _ (mul_nonneg (hK₀.trans_le hK).le ht)) (by positivity)
      _ = M / (4 * K ^ 2) := by ring
      _ ≤ M / (4 * (M / δ)) := by gcongr
      _ = δ / 4 := by field_simp

/-- `c1UniformPotential δ M σ 1 ≤ δ`. -/
theorem c1UniformPotential_one_le {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {σ : ℝ → ℝ} (hσ_bd : ∀ t ≥ 0, σ t ≤ M) : c1UniformPotential δ M σ 1 ≤ δ :=
  (c1UniformPotential_le hδ hM hσ_bd 1).trans (by linarith)

/-- Pointwise domination: for every `K ≥ √(M / δ)` and `t ≥ 0`,
`(2⁻¹ / K) ^ 2 * σ (K * t) ≤ c1UniformPotential δ M σ t`. -/
theorem div_sq_mul_le_c1UniformPotential {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {σ : ℝ → ℝ} (hσ_bd : ∀ t ≥ 0, σ t ≤ M) {K t : ℝ} (hK : √(M / δ) ≤ K) (ht : 0 ≤ t) :
    (2⁻¹ / K) ^ 2 * σ (K * t) ≤ c1UniformPotential δ M σ t := by
  have hK₀ : 0 < √(M / δ) := Real.sqrt_pos.2 (div_pos hM hδ)
  rw [c1UniformPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  refine le_csSup ⟨δ / 4, ?_⟩ ⟨K, hK, rfl⟩
  rintro _ ⟨K', hK', rfl⟩
  have hK'_sq : M / δ ≤ K' ^ 2 := (Real.sq_sqrt (div_pos hM hδ).le).symm.trans_le
    (pow_le_pow_left₀ hK₀.le hK' 2)
  calc (2⁻¹ / K') ^ 2 * σ (K' * t)
      ≤ (2⁻¹ / K') ^ 2 * M :=
        mul_le_mul_of_nonneg_left (hσ_bd _ (mul_nonneg (hK₀.trans_le hK').le ht)) (by positivity)
    _ = M / (4 * K' ^ 2) := by ring
    _ ≤ M / (4 * (M / δ)) := by gcongr
    _ = δ / 4 := by field_simp

end UniformMajorant

/-! ### Hölder Specialization -/

section HolderSpecialization

/-- Algebraic fixed-point identity for $\sigma(t) = \delta t^\gamma$: for `0 < γ < 2` and
`δ : ℝ`, setting `μ = (2⁻¹) ^ (γ / (2 - γ))` yields `μ⁻¹ ^ 2 * (δ * (μ * 2⁻¹) ^ γ) = δ` and
`∏_{i < k} μ = (2⁻¹ ^ k) ^ (γ / (2 - γ))`, with `1 / 2 ≤ μ` iff `γ ≤ 1`. -/
theorem holder_renorm_factor_spec {δ γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (k : ℕ) :
    let μ : ℝ := (2⁻¹ : ℝ) ^ (γ / (2 - γ))
    0 < μ ∧ μ < 1 ∧ (γ ≤ 1 → 1 / 2 ≤ μ) ∧ (1 < γ → μ < 1 / 2) ∧
      μ⁻¹ ^ 2 * (δ * (μ * 2⁻¹) ^ γ) = δ ∧
      ∏ _i ∈ Finset.range k, μ = ((2⁻¹ : ℝ) ^ k) ^ (γ / (2 - γ)) := by
  intro μ
  have h2γ : 0 < 2 - γ := sub_pos.2 hγ2
  have hexp : 0 < γ / (2 - γ) := div_pos hγ0 h2γ
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hexp
  have hle1 : γ ≤ 1 → 1 / 2 ≤ μ := fun hγ1 ↦
    calc (1 / 2 : ℝ) = (2⁻¹ : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2⁻¹ : ℝ) ^ (γ / (2 - γ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          ((div_le_one h2γ).2 (by linarith))
  have hgt1 : 1 < γ → μ < 1 / 2 := fun hγ1 ↦
    calc μ = (2⁻¹ : ℝ) ^ (γ / (2 - γ)) := rfl
      _ < (2⁻¹ : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
          ((one_lt_div h2γ).2 (by linarith))
      _ = 1 / 2 := by norm_num
  have heq : μ⁻¹ ^ 2 * (δ * (μ * 2⁻¹) ^ γ) = δ := by
    have hμ_rpow : μ ^ (γ - 2) = (2 : ℝ) ^ γ := by
      have hmul_exp : γ / (2 - γ) * (γ - 2) = -γ := by field_simp; ring
      rw [← Real.rpow_mul (by positivity), hmul_exp, Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv]
    have hpow2 : μ⁻¹ ^ 2 = μ ^ (-2 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast μ 2, Real.rpow_neg hμ0.le]; norm_num
    calc μ⁻¹ ^ 2 * (δ * (μ * 2⁻¹) ^ γ)
        = δ * ((μ ^ (-2 : ℝ) * μ ^ γ) * (2⁻¹ : ℝ) ^ γ) := by
          rw [hpow2, Real.mul_rpow hμ0.le (by positivity)]; ring
      _ = δ * (μ ^ (γ - 2) * (2⁻¹ : ℝ) ^ γ) := by rw [← Real.rpow_add hμ0]; ring_nf
      _ = δ * ((2 : ℝ) ^ γ * (2⁻¹ : ℝ) ^ γ) := by rw [hμ_rpow]
      _ = δ := by rw [← Real.mul_rpow (by positivity) (by positivity)]; norm_num
  have hprod : ∏ _i ∈ Finset.range k, μ = ((2⁻¹ : ℝ) ^ k) ^ (γ / (2 - γ)) := by
    rw [Finset.prod_const, Finset.card_range, ← Real.rpow_natCast μ k,
      ← Real.rpow_natCast (2⁻¹ : ℝ) k, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm (γ / (2 - γ))]
  exact ⟨hμ0, hμ1, hle1, hgt1, heq, hprod⟩

private lemma c1Renorm_rpow_ind {δ γ : ℝ} (hδ : 0 < δ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    c1RenormProd δ (fun t ↦ δ * t ^ γ) k = (2⁻¹ : ℝ) ^ ((k : ℝ) * (γ / (2 - γ))) ∧
      c1RenormFactors δ (fun t ↦ δ * t ^ γ) k = (2⁻¹ : ℝ) ^ (γ / (2 - γ)) := by
  have hγ2 : γ < 2 := hγ1.trans_lt (by norm_num)
  have hspec := holder_renorm_factor_spec (δ := δ) hγ0 hγ2 0
  set μ : ℝ := (2⁻¹ : ℝ) ^ (γ / (2 - γ))
  have hμ0 : 0 < μ := hspec.1
  have hμ_mem : μ ∈ Icc (1 / 2 : ℝ) 1 := ⟨hspec.2.2.1 hγ1, hspec.2.1.le⟩
  have hstep_at : ∀ j : ℕ,
      renormStep 2 1 δ (fun t ↦ δ * t ^ γ) j ((2⁻¹ : ℝ) ^ ((j : ℝ) * (γ / (2 - γ)))) = μ := by
    intro j
    set a : ℝ := (2⁻¹ : ℝ) ^ ((j : ℝ) * (γ / (2 - γ)))
    have ha0 : 0 < a := by positivity
    have ha_pow : a ^ (γ - 2) = (2 : ℝ) ^ ((j : ℝ) * γ) := by
      have hmul : (j : ℝ) * (γ / (2 - γ)) * (γ - 2) = -((j : ℝ) * γ) := by
        have hne : 2 - γ ≠ 0 := (sub_pos.2 hγ2).ne'; field_simp; ring
      rw [← Real.rpow_mul (by positivity), hmul, Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv]
    have hf_eq : ∀ t : ℝ, 0 < t →
        (a * t)⁻¹ ^ 2 * (δ * (a * t * (2⁻¹ : ℝ) ^ (1 * (j + 1))) ^ γ) =
          δ * (t / μ) ^ (γ - 2) := by
      intro t ht
      have h2j : (2 : ℝ) ^ ((j : ℝ) * γ) * ((2⁻¹ : ℝ) ^ j) ^ γ = 1 := by
        rw [← Real.rpow_natCast (2⁻¹ : ℝ) j, ← Real.rpow_mul (by positivity),
          Real.inv_rpow zero_le_two, mul_inv_cancel₀ (by positivity)]
      have ht_pow : t⁻¹ ^ 2 = t ^ (-2 : ℝ) := by
        rw [inv_pow, ← Real.rpow_natCast t 2, Real.rpow_neg ht.le]; norm_num
      have ha_pow2 : a⁻¹ ^ 2 = a ^ (-2 : ℝ) := by
        rw [inv_pow, ← Real.rpow_natCast a 2, Real.rpow_neg ha0.le]; norm_num
      have hμ_pow : μ ^ (-(γ - 2)) = (2⁻¹ : ℝ) ^ γ := by
        have hmul : γ / (2 - γ) * -(γ - 2) = γ := by
          have hne : 2 - γ ≠ 0 := (sub_pos.2 hγ2).ne'; field_simp; ring
        rw [← Real.rpow_mul (by positivity)]; exact congrArg ((2⁻¹ : ℝ) ^ ·) hmul
      calc (a * t)⁻¹ ^ 2 * (δ * (a * t * (2⁻¹ : ℝ) ^ (1 * (j + 1))) ^ γ)
          = δ * ((t ^ (-2 : ℝ) * t ^ γ) * (a ^ (-2 : ℝ) * a ^ γ) *
              ((2⁻¹ : ℝ) ^ j * (2⁻¹ : ℝ)) ^ γ) := by
            rw [one_mul, mul_inv, mul_pow, ht_pow, ha_pow2, pow_succ,
              Real.mul_rpow (mul_nonneg ha0.le ht.le) (by positivity),
              Real.mul_rpow ha0.le ht.le]; ring
        _ = δ * (t ^ (γ - 2) * (a ^ (γ - 2) * ((2⁻¹ : ℝ) ^ j) ^ γ) * (2⁻¹ : ℝ) ^ γ) := by
            rw [← Real.rpow_add ht, ← Real.rpow_add ha0,
              Real.mul_rpow (by positivity) (by positivity)]; ring_nf
        _ = δ * (t ^ (γ - 2) * 1 * μ ^ (-(γ - 2))) := by rw [ha_pow, h2j, hμ_pow]
        _ = δ * (t / μ) ^ (γ - 2) := by
            rw [mul_one, div_eq_mul_inv, Real.mul_rpow ht.le (by positivity),
              Real.inv_rpow hμ0.le, Real.rpow_neg hμ0.le]
    apply le_antisymm
    · refine csInf_le (bddBelow_Icc.mono fun _ ht ↦ ht.1) ⟨hμ_mem, ?_⟩
      rw [hf_eq μ hμ0, div_self hμ0.ne', Real.one_rpow, mul_one]
    · refine le_csInf ⟨μ, ⟨hμ_mem, by rw [hf_eq μ hμ0, div_self hμ0.ne', Real.one_rpow, mul_one]⟩⟩
        fun t ht ↦ ?_
      by_contra hlt; push Not at hlt
      have ht_pos : 0 < t := by linarith [ht.1.1]
      have hpow_gt : 1 < (t / μ) ^ (γ - 2) :=
        Real.one_lt_rpow_of_pos_of_lt_one_of_neg (div_pos ht_pos hμ0)
          ((div_lt_one hμ0).2 hlt) (by linarith)
      linarith [ht.2, (lt_mul_iff_one_lt_right hδ).2 hpow_gt, hf_eq t ht_pos]
  induction k with
  | zero =>
    exact ⟨by simp,
      by simpa [c1RenormFactors, renormFactors, c1RenormProd, renormProd] using hstep_at 0⟩
  | succ k ih =>
    have hprod_k1 : c1RenormProd δ (fun t ↦ δ * t ^ γ) (k + 1) =
        (2⁻¹ : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (γ / (2 - γ))) := by
      rw [c1RenormProd_succ, ih.1, ih.2, ← Real.rpow_add (by positivity)]
      congr 1; push_cast; ring
    refine ⟨hprod_k1, ?_⟩
    change renormStep 2 1 δ (fun t ↦ δ * t ^ γ) (k + 1)
        (c1RenormProd δ (fun t ↦ δ * t ^ γ) (k + 1)) = μ
    rw [hprod_k1]; exact hstep_at (k + 1)

/-- For $\sigma(t) = \delta t^\gamma$ with `0 < γ ≤ 1`, every $C^1$ renormalization factor equals
`(2⁻¹) ^ (γ / (2 - γ))`. -/
theorem c1RenormFactors_rpow_eq {δ γ : ℝ} (hδ : 0 < δ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    c1RenormFactors δ (fun t ↦ δ * t ^ γ) k = (2⁻¹ : ℝ) ^ (γ / (2 - γ)) :=
  (c1Renorm_rpow_ind hδ hγ0 hγ1 k).2

/-- For $\sigma(t) = \delta t^\gamma$ with `0 < γ ≤ 1`, the cumulative renormalization product
equals `((2⁻¹) ^ k) ^ (γ / (2 - γ))`. -/
theorem c1RenormProd_rpow_eq {δ γ : ℝ} (hδ : 0 < δ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    c1RenormProd δ (fun t ↦ δ * t ^ γ) k = ((2⁻¹ : ℝ) ^ k) ^ (γ / (2 - γ)) := by
  rw [(c1Renorm_rpow_ind hδ hγ0 hγ1 k).1, ← Real.rpow_natCast (2⁻¹ : ℝ) k,
    ← Real.rpow_mul (by positivity)]

/-- When `1 < γ`, the $C^1$ renormalization algorithm with factors constrained to `[1 / 2, 1]`
instead selects `1 / 2` at every step, yielding `c1RenormProd = (1 / 2) ^ k`. -/
theorem c1RenormFactors_rpow_of_one_lt {δ γ : ℝ} (hδ : 0 < δ) (hγ1 : 1 < γ) (k : ℕ) :
    c1RenormProd δ (fun t ↦ δ * t ^ γ) k = (1 / 2 : ℝ) ^ k ∧
      c1RenormFactors δ (fun t ↦ δ * t ^ γ) k = 1 / 2 := by
  have hstep : ∀ j : ℕ, renormStep 2 1 δ (fun t ↦ δ * t ^ γ) j ((1 / 2 : ℝ) ^ j) = 1 / 2 := by
    intro j
    set a : ℝ := (1 / 2 : ℝ) ^ j
    have hmem : (1 / 2 : ℝ) ∈ {t ∈ Icc (1 / 2 : ℝ) 1 |
        (a * t)⁻¹ ^ 2 * (δ * (a * t * (2⁻¹ : ℝ) ^ (1 * (j + 1))) ^ γ) ≤ δ} := by
      refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
      have harg : a * (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ (1 * (j + 1)) = (2⁻¹ : ℝ) ^ (2 * (j + 1)) := by
        dsimp [a]; rw [one_mul, one_div, ← pow_succ, ← pow_add, two_mul]
      have hcoef : (a * (1 / 2 : ℝ))⁻¹ ^ 2 = (2 : ℝ) ^ (2 * (j + 1)) := by
        dsimp [a]; rw [one_div, ← pow_succ, ← inv_pow, inv_inv, ← pow_mul, mul_comm]
      have hle1 : ((2 : ℝ) ^ (2 * (j + 1))) ^ (1 - γ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
      have hrpow_inv : ((2⁻¹ : ℝ) ^ (2 * (j + 1))) ^ γ = ((2 : ℝ) ^ (2 * (j + 1))) ^ (-γ) := by
        rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      calc (a * (1 / 2 : ℝ))⁻¹ ^ 2 * (δ * (a * (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ (1 * (j + 1))) ^ γ)
          = δ * ((2 : ℝ) ^ (2 * (j + 1)) * ((2⁻¹ : ℝ) ^ (2 * (j + 1))) ^ γ) := by
            rw [harg, hcoef]; ring
        _ = δ * (((2 : ℝ) ^ (2 * (j + 1))) ^ (1 : ℝ) * ((2 : ℝ) ^ (2 * (j + 1))) ^ (-γ)) := by
            rw [Real.rpow_one, hrpow_inv]
        _ = δ * ((2 : ℝ) ^ (2 * (j + 1))) ^ (1 - γ) := by
            rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hle1 hδ.le
        _ = δ := mul_one δ
    exact le_antisymm (csInf_le (bddBelow_Icc.mono fun _ ht ↦ ht.1) hmem)
      (le_csInf ⟨1 / 2, hmem⟩ fun _ ht ↦ ht.1.1)
  induction k with
  | zero =>
    exact ⟨by simp,
      by simpa [c1RenormFactors, renormFactors, c1RenormProd, renormProd] using hstep 0⟩
  | succ k ih =>
    have hprod : c1RenormProd δ (fun t ↦ δ * t ^ γ) (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [c1RenormProd_succ, ih.1, ih.2, pow_succ]
    refine ⟨hprod, ?_⟩
    change renormStep 2 1 δ (fun t ↦ δ * t ^ γ) (k + 1)
        (c1RenormProd δ (fun t ↦ δ * t ^ γ) (k + 1)) = 1 / 2
    rw [hprod]; exact hstep (k + 1)

end HolderSpecialization

end Papers.arxiv_2508_14736
