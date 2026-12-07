module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Tan, Weizhen Wang, Andrea L.
   Bertozzi, Ernest K. Ryu, "STORK: Faster Diffusion And Flow Matching Sampling By Resolving
   Both Stiffness And Structure-Dependence", arXiv:2505.24210 (v2),
   https://arxiv.org/abs/2505.24210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24210.ROCK4AndErrata
public import Papers.arxiv_2505_24210.AlgorithmsAndTaylor

import Papers.arxiv_2505_24210.ModelsAndStiffness
import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Global Convergence Theorem for STORK-2 and STORK-4

Formalization of the main convergence theorem (`thm:STORK_convergence`, Section 3.2 and Appendix F
`app:proof` of `iclr2026_conference.tex`, `arXiv:2505.24210v2`) on quasi-uniform and arbitrary
variable-step backward grids:
1. Order-`k` (`k = 2, 4`) global convergence of non-Taylor `storkExactRollout` to the ODE solution.
2. Order-`2` global convergence of Taylor-approximated `storkTaylorRollout` (with 2-point, 3-point,
   and 4-point divided-difference Taylor expansions for orders `n ∈ {1, 2, 3}`) to `x(t₀)` and to
   `storkExactRollout`.
3. Specializations to `rkg2Tableau s` (`s ≥ 2`, STORK-2) and `rock4Tableau5` / order-4 ROCK4
   tableaus (STORK-4).

## Main declarations

* `Papers.«arxiv-2505.24210».rkg2Tableau_nodes_mem_Icc`,
  `Papers.«arxiv-2505.24210».rock4Tableau5_nodes_mem_Icc`:
  stage-abscissa containment in `[0, 1]`.
* `Papers.«arxiv-2505.24210».stork_exact_convergence_order`:
  order-`p` (`1 ≤ p`) convergence of `storkExactRollout` on variable backward meshes.
* `Papers.«arxiv-2505.24210».stork_taylor_convergence_order_two`:
  order-`2` convergence of `storkTaylorRollout` (2-, 3-, and 4-point divided differences) to the
  exact solution and to `storkExactRollout`.
* `Papers.«arxiv-2505.24210».stork2_convergence`, `Papers.«arxiv-2505.24210».stork4_convergence`,
  `Papers.«arxiv-2505.24210».stork4_rock4Tableau5_convergence`:
  STORK-2 and STORK-4 specializations of the main convergence theorem.

## Source correspondence (`arXiv:2505.24210v2`, `iclr2026_conference.tex`)

* Section 3.2 (`thm:STORK_convergence`), Appendix E (`alg:SRK_sampling_2` Algorithm 1,
  `alg:SRK_sampling_4` Algorithm 2), and Appendix F (`app:proof`).
-/

public section

namespace Papers.arxiv_2505_24210

open NumericalAnalysis
open scoped NNReal

/-! ### Stage Node Bounds, Non-Autonomous Stability, and Exact Solution Regularity -/

/-- All stage abscissas of `rkg2Tableau s` lie in `[0, 1]` for every `s ≥ 2`. -/
theorem rkg2Tableau_nodes_mem_Icc {s : ℕ} (hs : 2 ≤ s) (j : Fin s) :
    (rkg2Tableau s).nodes j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rkg2Tableau_nodes_apply]
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_den : (0 : ℝ) < ((s : ℝ) - 1) * ((s : ℝ) + 4) := by nlinarith
  rcases Nat.lt_trichotomy j.1 1 with hj0 | hj1 | hj2
  · have hjz : j.1 = 0 := by omega
    rw [hjz, rkg2Node_zero]
    norm_num
  · rw [hj1, rkg2Node_one, rkg2MuTilde_one, rkg2W1_def]
    have h6 : (6 : ℝ) ≤ ((s : ℝ) + 4) * ((s : ℝ) - 1) := by nlinarith
    have hpos : (0 : ℝ) < ((s : ℝ) + 4) * ((s : ℝ) - 1) := by nlinarith
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ 6 / (((s : ℝ) + 4) * ((s : ℝ) - 1)) := div_nonneg (by norm_num) hpos.le
      linarith
    · have hdiv : 6 / (((s : ℝ) + 4) * ((s : ℝ) - 1)) ≤ 1 := (div_le_one hpos).mpr h6
      linarith
  · rw [rkg2Node_of_two_le s (by omega)]
    have hj_le : (j.1 : ℝ) ≤ s := by exact_mod_cast j.2.le
    have hj2r : (2 : ℝ) ≤ j.1 := by exact_mod_cast hj2
    refine ⟨div_nonneg (by nlinarith) hs_den.le, (div_le_one hs_den).mpr ?_⟩
    nlinarith

/-- All stage abscissas of `rock4Tableau5` lie in `[0, 1]`. -/
theorem rock4Tableau5_nodes_mem_Icc (j : Fin 5) :
    rock4Tableau5.nodes j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j <;> simp only [rock4Tableau5_nodes_apply, Set.mem_Icc] <;> norm_num

private lemma spatial_lip_of_uncurry {E : Type*} [NormedAddCommGroup E]
    {v : ℝ → E → E} {K : ℝ≥0} (hv : LipschitzWith K (Function.uncurry v))
    (t : ℝ) (u₁ u₂ : E) :
    ‖v t u₁ - v t u₂‖ ≤ (K : ℝ) * ‖u₁ - u₂‖ := by
  have h := hv.dist_le_mul (t, u₁) (t, u₂)
  simpa [Function.uncurry_apply_pair, Prod.dist_eq, dist_eq_norm] using h

private lemma norm_sub_of_lip_uncurry {E : Type*} [NormedAddCommGroup E]
    {v : ℝ → E → E} {K : ℝ≥0} (hv : LipschitzWith K (Function.uncurry v))
    (t₁ t₂ : ℝ) (u₁ u₂ : E) :
    ‖v t₁ u₁ - v t₂ u₂‖ ≤ (K : ℝ) * (|t₁ - t₂| + ‖u₁ - u₂‖) := by
  have h := hv.dist_le_mul (t₁, u₁) (t₂, u₂)
  simp only [Function.uncurry_apply_pair, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
    K.coe_nonneg)

private lemma norm_explicitStagesNonauto_sub_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ButcherTableau s) {v : ℝ → E → E} {K t₀ h : ℝ} (hK : 0 ≤ K)
    (hv : ∀ t : ℝ, ∀ u₁ u₂ : E, ‖v t u₁ - v t u₂‖ ≤ K * ‖u₁ - u₂‖) (u₁ u₂ : E) (i : Fin s) :
    ‖T.explicitStagesNonauto v t₀ h u₁ i - T.explicitStagesNonauto v t₀ h u₂ i‖ ≤
      (1 + |h| * T.rowSumNorm * K) ^ i.1 * ‖u₁ - u₂‖ := by
  let α : ℝ := |h| * T.rowSumNorm * K
  have hTN := T.rowSumNorm_nonneg
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (abs_nonneg h) hTN) hK
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      ‖T.explicitStagesNonauto v t₀ h u₁ m - T.explicitStagesNonauto v t₀ h u₂ m‖ ≤
        (1 + α) ^ m.1 * ‖u₁ - u₂‖ from hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
    · rw [ButcherTableau.explicitStagesNonauto_apply, ButcherTableau.explicitStagesNonauto_apply,
        hm0, pow_zero, one_mul]
      simp
    · have hsub : T.explicitStagesNonauto v t₀ h u₁ m - T.explicitStagesNonauto v t₀ h u₂ m =
          (u₁ - u₂) + h • ∑ j : Fin s, if j.1 < m.1 then
            T.matrix m j • (v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₁ j) -
              v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₂ j)) else 0 := by
        rw [ButcherTableau.explicitStagesNonauto_apply, ButcherTableau.explicitStagesNonauto_apply,
          add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 < m.1 <;> simp [hj, smul_sub]
      have hterm : ∀ j : Fin s, ‖if j.1 < m.1 then
            T.matrix m j • (v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₁ j) -
              v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₂ j)) else 0‖ ≤
          |T.matrix m j| * (K * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖)) := fun j ↦ by
        by_cases hj : j.1 < m.1
        · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((hv _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hK))
            (abs_nonneg _)
          have hp := pow_le_pow_right₀ (by linarith [hα] : 1 ≤ 1 + α) (Nat.le_pred_of_lt hj)
          exact (ih j.1 (hm ▸ hj) j rfl).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        · rw [ite_eq_right hj, norm_zero]
          exact mul_nonneg (abs_nonneg _)
            (mul_nonneg hK (mul_nonneg (pow_nonneg (by linarith [hα]) _) (norm_nonneg _)))
      have hsum : ‖∑ j : Fin s, if j.1 < m.1 then
            T.matrix m j • (v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₁ j) -
              v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₂ j)) else 0‖ ≤
          T.rowSumNorm * (K * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖)) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm m)
          (mul_nonneg hK (mul_nonneg (pow_nonneg (by linarith [hα]) _) (norm_nonneg _)))
      have htri := hsub ▸ norm_add_le (u₁ - u₂) (h • ∑ j : Fin s, if j.1 < m.1 then
        T.matrix m j • (v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₁ j) -
          v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₂ j)) else 0)
      rw [norm_smul, Real.norm_eq_abs] at htri
      have hm_succ : (1 + α) ^ m.1 = (1 + α) ^ (m.1 - 1) * (1 + α) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have h1 : ‖u₁ - u₂‖ ≤ (1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [hα]))
      have hbd : ‖u₁ - u₂‖ + |h| * (T.rowSumNorm * (K * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖))) ≤
          (1 + α) ^ m.1 * ‖u₁ - u₂‖ := by
        rw [hm_succ]
        have hstep : ‖u₁ - u₂‖ + α * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖) ≤
            (1 + α) ^ (m.1 - 1) * (1 + α) * ‖u₁ - u₂‖ := by linarith
        linarith [show |h| * (T.rowSumNorm * (K * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖))) =
          α * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖) by dsimp only [α]; ring]
      exact htri.trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (abs_nonneg h))).trans hbd)

private lemma norm_explicitStepNonauto_sub_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ButcherTableau s) {v : ℝ → E → E} {K : ℝ} (t₀ : ℝ) {h h₀ : ℝ}
    (hK : 0 ≤ K) (hh : |h| ≤ h₀) (hv : ∀ t : ℝ, ∀ u₁ u₂ : E, ‖v t u₁ - v t u₂‖ ≤ K * ‖u₁ - u₂‖)
    (u₁ u₂ : E) :
    ‖T.explicitStepNonauto v t₀ h u₁ - T.explicitStepNonauto v t₀ h u₂‖ ≤
      (1 + |h| * (T.weightNorm * K * (1 + h₀ * T.rowSumNorm * K) ^ s)) * ‖u₁ - u₂‖ := by
  have hh₀ : 0 ≤ h₀ := (abs_nonneg h).trans hh
  have hTN := T.rowSumNorm_nonneg
  have hα_le : 1 + |h| * T.rowSumNorm * K ≤ 1 + h₀ * T.rowSumNorm * K := by
    have : |h| * T.rowSumNorm * K ≤ h₀ * T.rowSumNorm * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hTN) hK
    linarith
  have hα_nn : 0 ≤ 1 + |h| * T.rowSumNorm * K :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (abs_nonneg h) hTN) hK)
  have hα₀_ge : 1 ≤ 1 + h₀ * T.rowSumNorm * K := by
    linarith [mul_nonneg (mul_nonneg hh₀ hTN) hK]
  have hsub : T.explicitStepNonauto v t₀ h u₁ - T.explicitStepNonauto v t₀ h u₂ =
      (u₁ - u₂) + h • ∑ i : Fin s, T.weights i •
        (v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
          v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i)) := by
    rw [ButcherTableau.explicitStepNonauto_eq_add_smul,
      ButcherTableau.explicitStepNonauto_eq_add_smul, add_sub_add_comm, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  have hsum : ‖∑ i : Fin s, T.weights i •
        (v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
          v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i))‖ ≤
      T.weightNorm * K * (1 + h₀ * T.rowSumNorm * K) ^ s * ‖u₁ - u₂‖ := by
    calc
      ‖∑ i : Fin s, T.weights i •
          (v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
            v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i))‖
          ≤ ∑ i : Fin s, |T.weights i| *
              ‖v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
                v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i)‖ := by
            refine (norm_sum_le _ _).trans_eq ?_
            simp [norm_smul]
      _ ≤ ∑ i : Fin s, |T.weights i| * (K * ((1 + h₀ * T.rowSumNorm * K) ^ s * ‖u₁ - u₂‖)) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (hv _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
            refine (norm_explicitStagesNonauto_sub_le T hK hv u₁ u₂ i).trans
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact (pow_le_pow_left₀ hα_nn hα_le i.1).trans (pow_le_pow_right₀ hα₀_ge i.2.le)
      _ = T.weightNorm * K * (1 + h₀ * T.rowSumNorm * K) ^ s * ‖u₁ - u₂‖ := by
            rw [← Finset.sum_mul, ButcherTableau.weightNorm_def]
            ring
  have htri := hsub ▸ norm_add_le (u₁ - u₂) (h • ∑ i : Fin s, T.weights i •
    (v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
      v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i)))
  rw [norm_smul, Real.norm_eq_abs] at htri
  exact htri.trans (by linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg h)])

private lemma contDiff_integralCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0} {m : ℕ}
    (hv : LipschitzWith K (Function.uncurry v))
    (hv_cd : ContDiff ℝ (m + 1) (Function.uncurry v)) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) :
    ContDiff ℝ (m + 1) x := by
  have haug := lipschitzWith_augmentField hv
  have hflow : ContDiff ℝ (m + 1)
      (Function.uncurry (TauCeti.flowOfLipschitz (augmentField v) haug)) :=
    TauCeti.contDiff_flowOfLipschitz m (augmentField v) haug (contDiff_augmentField hv_cd)
  have hx_eq : x = fun t ↦ (TauCeti.flowOfLipschitz (augmentField v) haug t (x 0, 0)).1 := by
    ext t
    simpa using integralCurve_eq_flowOfLipschitz_augmentField haug hx 0 t
  rw [hx_eq]
  exact contDiff_fst.comp (hflow.comp (contDiff_id.prodMk contDiff_const))

private lemma exists_bound_iteratedDerivWithin_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {n k : ℕ} (hk : k ≤ n)
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g) {a b : ℝ} (hab : a < b) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin k g (Set.Icc a b) t‖ ≤ M := by
  have hcont : ContinuousOn (fun t ↦ ‖iteratedDerivWithin k g (Set.Icc a b) t‖) (Set.Icc a b) :=
    (hg.contDiffOn.continuousOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc hab)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hb := hM t ht
  rw [Real.norm_eq_abs, abs_norm] at hb
  exact hb.trans (le_max_left _ _)

private lemma grid_mono {grid : ℕ → ℝ} {M : ℕ}
    (hgrid : ∀ i < M, 0 < grid (i + 1) - grid i) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) :
    grid i ≤ grid j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => linarith [ih (by omega), hgrid m (by omega)]

private lemma grid_mem_Icc {grid : ℕ → ℝ} {M : ℕ} {a b : ℝ} (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, 0 < grid (i + 1) - grid i) {i : ℕ} (hi : i ≤ M) :
    grid i ∈ Set.Icc a b :=
  ⟨ha.trans (grid_mono hgrid (Nat.zero_le i) hi), (grid_mono hgrid hi le_rfl).trans hb⟩

private lemma grid_sum_sub {grid : ℕ → ℝ} (M : ℕ) :
    ∑ i ∈ Finset.range M, (grid (i + 1) - grid i) = grid M - grid 0 := by
  induction M with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-! ### Non-Taylor STORK-k Global Convergence -/

/-- Non-Taylor backward STORK convergence: for any explicit, node-consistent Butcher tableau `T`
of order `p ≥ 1`, globally Lipschitz `C^{p+1}` field `v`, and exact ODE solution `x` on `[a, b]`,
`storkExactRollout T v grid M (x (grid M)) 0` converges to `x (grid 0)` with order `O(h^p)`
uniformly over arbitrary variable backward meshes with maximum step `h ≤ h₀`. -/
theorem stork_exact_convergence_order {s p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent) (hord : T.IsOrder p)
    {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0} {a b h₀ : ℝ} (hab : a < b) (hh₀ : 0 < h₀)
    (hv : LipschitzWith K (Function.uncurry v)) (hv_cd : ContDiff ℝ (p + 1) (Function.uncurry v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) :
    ∃ C ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ h₀ → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout T v grid M (x (grid M)) 0 - x (grid 0)‖ ≤ C * h ^ p := by
  have haug := lipschitzWith_augmentField hv
  have hx_cd := contDiff_integralCurve hv hv_cd hx
  have hx_cont : ContinuousOn (fun t ↦ ‖x t‖) (Set.Icc a b) := hx_cd.continuous.continuousOn.norm
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let R : ℝ := max (max Mx 0) (max |a| |b|)
  have hR : 0 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨Cloc, hCloc, hloc⟩ :=
    exists_norm_explicitStepNonauto_sub_flow_le hExp hnc hord hv hv_cd 0 0 hR hh₀
  let Λ : ℝ := T.weightNorm * (K : ℝ) * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ s
  have hWN := T.weightNorm_nonneg
  have hTN := T.rowSumNorm_nonneg
  have hΛ : 0 ≤ Λ := mul_nonneg (mul_nonneg hWN K.coe_nonneg)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hh₀.le hTN) K.coe_nonneg)) _)
  refine ⟨Cloc * (b - a) * Real.exp (Λ * (b - a)),
    mul_nonneg (mul_nonneg hCloc (by linarith)) (Real.exp_nonneg _),
    fun M grid h hh hh_h₀ ha hb hgrid ↦ ?_⟩
  let y := storkExactRollout T v grid M (x (grid M))
  let e : ℕ → ℝ := fun i ↦ ‖y i - x (grid i)‖
  let d : ℕ → ℝ := fun m ↦ e (M - m)
  let Δ : ℕ → ℝ := fun i ↦ grid (i + 1) - grid i
  let β : ℕ → ℝ := fun m ↦ Λ * Δ (M - (m + 1))
  let al : ℕ → ℝ := fun m ↦ Cloc * h ^ p * Δ (M - (m + 1))
  have hΔ_pos : ∀ i < M, 0 < Δ i := fun i hi ↦ (hgrid i hi).1
  have hΔ_le : ∀ i < M, Δ i ≤ h := fun i hi ↦ (hgrid i hi).2
  have hd0 : d 0 = 0 := by simp [d, e, y]
  have hstep : ∀ m < M, d (m + 1) ≤ (1 + β m) * d m + al m := fun m hm ↦ by
    let i := M - (m + 1)
    have hi : i < M := by omega
    have hi1 : i + 1 = M - m := by omega
    have hΔi_pos : 0 < Δ i := hΔ_pos i hi
    have hΔi_le : Δ i ≤ h := hΔ_le i hi
    have hgi1 : grid (i + 1) ∈ Set.Icc a b := grid_mem_Icc ha hb hΔ_pos (by omega)
    have hgi1_R : grid (i + 1) ∈ Metric.closedBall (0 : ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have hlo : -max |a| |b| ≤ grid (i + 1) := by
        linarith [hgi1.1, neg_abs_le a, le_max_left |a| |b|]
      have hhi : grid (i + 1) ≤ max |a| |b| := by
        linarith [hgi1.2, le_abs_self b, le_max_right |a| |b|]
      exact (abs_le.mpr ⟨hlo, hhi⟩).trans (le_max_right _ _)
    have hxi1_R : x (grid (i + 1)) ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hbx := hMx (grid (i + 1)) hgi1
      rw [Real.norm_eq_abs, abs_norm] at hbx
      exact hbx.trans ((le_max_left Mx 0).trans (le_max_left _ _))
    have hfl := hloc (x (grid (i + 1))) hxi1_R (grid (i + 1)) hgi1_R (-Δ i)
      (by rw [abs_neg, abs_of_pos hΔi_pos]; exact hΔi_le.trans hh_h₀)
    have hx_fl : x (grid i) =
        (TauCeti.flowOfLipschitz (augmentField v) haug (-Δ i)
          (x (grid (i + 1)), grid (i + 1))).1 := by
      simpa [Δ, neg_sub] using
        integralCurve_eq_flowOfLipschitz_augmentField haug hx (grid (i + 1)) (grid i)
    rw [← hx_fl] at hfl
    have hpow : Δ i ^ (p + 1) ≤ h ^ p * Δ i := by
      calc
        Δ i ^ (p + 1) = Δ i ^ p * Δ i := pow_succ (Δ i) p
        _ ≤ h ^ p * Δ i := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔi_pos.le hΔi_le p)
            hΔi_pos.le
    have hloc_i : ‖T.explicitStepNonauto v (grid (i + 1)) (-Δ i) (x (grid (i + 1))) -
        x (grid i)‖ ≤ al m := by
      rw [abs_neg, abs_of_pos hΔi_pos] at hfl
      exact hfl.trans ((mul_le_mul_of_nonneg_left hpow hCloc).trans_eq (by
        simp [al, i]; ring))
    have hstab_i := norm_explicitStepNonauto_sub_le T (grid (i + 1)) K.coe_nonneg
      (by rw [abs_neg, abs_of_pos hΔi_pos]; exact hΔi_le.trans hh_h₀ : |-Δ i| ≤ h₀)
      (spatial_lip_of_uncurry hv) (y (i + 1)) (x (grid (i + 1)))
    rw [abs_neg, abs_of_pos hΔi_pos] at hstab_i
    have hystep : y i = T.explicitStepNonauto v (grid (i + 1)) (-Δ i) (y (i + 1)) := by
      simpa [y, Δ] using storkExactRollout_step T v grid hi (x (grid M))
    have htri : e i ≤ (1 + Δ i * Λ) * e (i + 1) + al m := by
      dsimp only [e]
      rw [← sub_add_sub_cancel (y i)
        (T.explicitStepNonauto v (grid (i + 1)) (-Δ i) (x (grid (i + 1)))) (x (grid i))]
      refine (norm_add_le _ _).trans ?_
      rw [hystep]
      exact add_le_add hstab_i hloc_i
    simpa [d, β, i, hi1, mul_comm (Δ i) Λ] using htri
  have hβ_nn : ∀ m < M, 0 ≤ β m := fun m hm ↦ mul_nonneg hΛ (hΔ_pos (M - (m + 1)) (by omega)).le
  have hsum_Δ : ∀ n ≤ M, ∑ m ∈ Finset.range n, Δ (M - (m + 1)) ≤ b - a := fun n hn ↦ by
    have him : ∑ m ∈ Finset.range n, Δ (M - (m + 1)) =
        ∑ k ∈ (Finset.range n).image (fun m ↦ M - (m + 1)), Δ k := by
      refine (Finset.sum_image fun m₁ hm₁ m₂ hm₂ heq ↦ ?_).symm
      rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
      omega
    have hsub : ∑ m ∈ Finset.range n, Δ (M - (m + 1)) ≤ ∑ k ∈ Finset.range M, Δ k := by
      rw [him]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
        fun k hk _ ↦ (hΔ_pos k (Finset.mem_range.mp hk)).le
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range] at hm ⊢
      omega
    have htot : ∑ k ∈ Finset.range M, Δ k = grid M - grid 0 := grid_sum_sub M
    linarith
  have htele : ∀ n ≤ M, d n ≤ (∑ m ∈ Finset.range n, al m) + ∑ m ∈ Finset.range n, β m * d m := by
    intro n hn
    induction n with
    | zero => simp [hd0]
    | succ k ihk =>
      have hk1 := ihk (by omega)
      have hs := hstep k (by omega)
      rw [add_mul, one_mul] at hs
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have hu : ∀ n ≤ M, d n ≤ Cloc * h ^ p * (b - a) + ∑ m ∈ Finset.range n, β m * d m := by
    intro n hn
    have hal : ∑ m ∈ Finset.range n, al m ≤ Cloc * h ^ p * (b - a) := by
      simp only [al, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum_Δ n hn) (mul_nonneg hCloc (pow_nonneg hh.le p))
    linarith [htele n hn]
  have hA : 0 ≤ Cloc * h ^ p * (b - a) :=
    mul_nonneg (mul_nonneg hCloc (pow_nonneg hh.le p)) (by linarith)
  have hgron := discrete_gronwall_exp_sum (u := d) (β := β) (A := Cloc * h ^ p * (b - a))
    hA hβ_nn hu
  have hβ_sum : ∑ m ∈ Finset.range M, β m ≤ Λ * (b - a) := by
    simp only [β, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum_Δ M le_rfl) hΛ
  have hexp : Real.exp (∑ m ∈ Finset.range M, β m) ≤ Real.exp (Λ * (b - a)) :=
    Real.exp_le_exp.mpr hβ_sum
  calc
    ‖storkExactRollout T v grid M (x (grid M)) 0 - x (grid 0)‖ = d M := by simp [d, e, y]
    _ ≤ Cloc * h ^ p * (b - a) * Real.exp (∑ m ∈ Finset.range M, β m) := hgron
    _ ≤ Cloc * h ^ p * (b - a) * Real.exp (Λ * (b - a)) :=
      mul_le_mul_of_nonneg_left hexp hA
    _ = Cloc * (b - a) * Real.exp (Λ * (b - a)) * h ^ p := by ring


/-! ### Stage Consistency, Backward Max-Error Grönwall, and Taylor STORK-k Convergence -/

private noncomputable def stageRelBound {s : ℕ} (T : ButcherTableau s) (K M₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => T.rowSumNorm * ((K + M₀) + K * stageRelBound T K M₀ m)

private lemma stageRelBound_nonneg {s : ℕ} (T : ButcherTableau s) {K M₀ : ℝ}
    (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) : ∀ m : ℕ, 0 ≤ stageRelBound T K M₀ m
  | 0 => le_rfl
  | m + 1 => mul_nonneg T.rowSumNorm_nonneg
      (add_nonneg (add_nonneg hK hM₀) (mul_nonneg hK (stageRelBound_nonneg T hK hM₀ m)))

private lemma stageRelBound_mono {s : ℕ} (T : ButcherTableau s) {K M₀ : ℝ}
    (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) : Monotone (stageRelBound T K M₀) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  induction m with
  | zero => exact stageRelBound_nonneg T hK hM₀ 1
  | succ k ih =>
    rw [stageRelBound, stageRelBound]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hK))
      T.rowSumNorm_nonneg

private lemma norm_explicitStagesNonauto_sub_sol_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ButcherTableau s} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1) {v : ℝ → E → E} {x : ℝ → E}
    {K : ℝ≥0} {a b M₀ M₂ : ℝ} (hab : a < b) (hv : LipschitzWith K (Function.uncurry v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) (hx_cd : ContDiff ℝ 2 x)
    (hM₀ : ∀ t ∈ Set.Icc a b, ‖v t (x t)‖ ≤ M₀)
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 x (Set.Icc a b) t‖ ≤ M₂) :
    ∃ Cst ≥ 0, ∀ t₀ ∈ Set.Icc a b, ∀ hstep : ℝ, |hstep| ≤ 1 →
      (∀ j : Fin s, t₀ + hstep * T.nodes j ∈ Set.Icc a b) →
      ∀ j : Fin s,
        ‖T.explicitStagesNonauto v t₀ hstep (x t₀) j - x (t₀ + hstep * T.nodes j)‖ ≤
          Cst * |hstep| ^ 2 := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ a ⟨le_rfl, hab.le⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ a ⟨le_rfl, hab.le⟩)
  let Bst : ℝ := stageRelBound T K M₀ s
  have hBst : 0 ≤ Bst := stageRelBound_nonneg T K.coe_nonneg hM₀_nn s
  refine ⟨M₂ + T.rowSumNorm * (K : ℝ) * (1 + Bst),
    add_nonneg hM₂_nn (mul_nonneg (mul_nonneg T.rowSumNorm_nonneg K.coe_nonneg) (by linarith)),
    fun t₀ ht₀ hstep hh1 htm j ↦ ?_⟩
  have hYrel : ∀ k : ℕ, ∀ i : Fin s, i.1 = k →
      ‖T.explicitStagesNonauto v t₀ hstep (x t₀) i - x t₀‖ ≤ Bst * |hstep| := by
    suffices hrec : ∀ k : ℕ, ∀ i : Fin s, i.1 = k →
        ‖T.explicitStagesNonauto v t₀ hstep (x t₀) i - x t₀‖ ≤
          stageRelBound T K M₀ i.1 * |hstep| by
      intro k i hik
      exact (hrec k i hik).trans (mul_le_mul_of_nonneg_right
        (stageRelBound_mono T K.coe_nonneg hM₀_nn i.2.le) (abs_nonneg hstep))
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
      · rw [ButcherTableau.explicitStagesNonauto_apply, hi0, stageRelBound]
        simp
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
        rw [ButcherTableau.explicitStagesNonauto_apply, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs]
        have hterm : ∀ l : Fin s, ‖if l.1 < i.1 then T.matrix i l •
              v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) else 0‖ ≤
            |T.matrix i l| * ((K : ℝ) + M₀ + (K : ℝ) * stageRelBound T K M₀ m) := fun l ↦ by
          by_cases hl : l.1 < i.1
          · rw [ite_eq_left hl, norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hprev := ih l.1 (hi ▸ hl) l rfl
            have hbm : stageRelBound T K M₀ l.1 ≤ stageRelBound T K M₀ m :=
              stageRelBound_mono T K.coe_nonneg hM₀_nn (by omega)
            have hyl : ‖T.explicitStagesNonauto v t₀ hstep (x t₀) l - x t₀‖ ≤
                stageRelBound T K M₀ m := by
              calc
                ‖T.explicitStagesNonauto v t₀ hstep (x t₀) l - x t₀‖
                    ≤ stageRelBound T K M₀ l.1 * |hstep| := hprev
                _ ≤ stageRelBound T K M₀ m * |hstep| :=
                    mul_le_mul_of_nonneg_right hbm (abs_nonneg _)
                _ ≤ stageRelBound T K M₀ m * 1 :=
                    mul_le_mul_of_nonneg_left hh1 (stageRelBound_nonneg T K.coe_nonneg hM₀_nn m)
                _ = stageRelBound T K M₀ m := mul_one _
            have hnd_abs : |T.nodes l| ≤ 1 :=
              abs_le.mpr ⟨by linarith [(hnodes l).1], (hnodes l).2⟩
            have ht_diff : |t₀ + hstep * T.nodes l - t₀| ≤ 1 := by
              rw [add_sub_cancel_left, abs_mul]
              exact (mul_le_mul hh1 hnd_abs (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
            have hvdiff := norm_sub_of_lip_uncurry hv (t₀ + hstep * T.nodes l) t₀
              (T.explicitStagesNonauto v t₀ hstep (x t₀) l) (x t₀)
            have hvbd := hM₀ t₀ ht₀
            calc
              ‖v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l)‖
                  = ‖(v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
                      v t₀ (x t₀)) + v t₀ (x t₀)‖ := by rw [sub_add_cancel]
              _ ≤ ‖v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
                      v t₀ (x t₀)‖ + ‖v t₀ (x t₀)‖ := norm_add_le _ _
              _ ≤ (K : ℝ) * (|t₀ + hstep * T.nodes l - t₀| +
                    ‖T.explicitStagesNonauto v t₀ hstep (x t₀) l - x t₀‖) + M₀ :=
                  add_le_add hvdiff hvbd
              _ ≤ (K : ℝ) * (1 + stageRelBound T K M₀ m) + M₀ := by
                  gcongr
              _ = (K : ℝ) + M₀ + (K : ℝ) * stageRelBound T K M₀ m := by ring
          · rw [ite_eq_right hl, norm_zero]
            exact mul_nonneg (abs_nonneg _) (add_nonneg (add_nonneg K.coe_nonneg hM₀_nn)
              (mul_nonneg K.coe_nonneg (stageRelBound_nonneg T K.coe_nonneg hM₀_nn m)))
        have hsum : ‖∑ l : Fin s, if l.1 < i.1 then T.matrix i l •
              v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) else 0‖ ≤
            T.rowSumNorm * ((K : ℝ) + M₀ + (K : ℝ) * stageRelBound T K M₀ m) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_)
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i)
            (add_nonneg (add_nonneg K.coe_nonneg hM₀_nn)
              (mul_nonneg K.coe_nonneg (stageRelBound_nonneg T K.coe_nonneg hM₀_nn m)))
        refine (mul_le_mul_of_nonneg_left hsum (abs_nonneg hstep)).trans_eq ?_
        rw [hm, stageRelBound, mul_comm |hstep|]
  have hdv : derivWithin x (Set.Icc a b) t₀ = v t₀ (x t₀) :=
    (hx t₀).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht₀)
  have hrem := norm_sub_taylorSum_one_le hx_cd.contDiffOn ht₀ (htm j) hM₂
  rw [hdv, norm_sub_rev] at hrem
  have hndj_abs : |T.nodes j| ≤ 1 := abs_le.mpr ⟨by linarith [(hnodes j).1], (hnodes j).2⟩
  have hrem' : ‖(x t₀ + (hstep * T.nodes j) • v t₀ (x t₀)) - x (t₀ + hstep * T.nodes j)‖ ≤
      M₂ * |hstep| ^ 2 := by
    refine hrem.trans (mul_le_mul_of_nonneg_left ?_ hM₂_nn)
    rw [abs_mul]
    have hle : |hstep| * |T.nodes j| ≤ |hstep| := by
      simpa using mul_le_mul_of_nonneg_left hndj_abs (abs_nonneg hstep)
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hlin : (hstep * T.nodes j) • v t₀ (x t₀) = hstep • ∑ l : Fin s, if l.1 < j.1 then
      T.matrix j l • v t₀ (x t₀) else 0 := by
    have hsum_eq : ∑ l : Fin s, (if l.1 < j.1 then T.matrix j l else 0) = T.nodes j := by
      rw [ButcherTableau.isNodeConsistent_iff.mp hnc j]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l.1 < j.1
      · simp [hl]
      · simp [hl,
          (ButcherTableau.isExplicit_iff.mp hExp) j l (Fin.le_def.mpr (Nat.le_of_not_lt hl))]
    rw [← hsum_eq, mul_smul, Finset.sum_smul]
    refine congrArg (hstep • ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
    by_cases hl : l.1 < j.1 <;> simp [hl]
  have hstage_diff : T.explicitStagesNonauto v t₀ hstep (x t₀) j -
      (x t₀ + (hstep * T.nodes j) • v t₀ (x t₀)) = hstep • ∑ l : Fin s, if l.1 < j.1 then
        T.matrix j l • (v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
          v t₀ (x t₀)) else 0 := by
    rw [ButcherTableau.explicitStagesNonauto_apply, hlin, add_sub_add_left_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib]
    refine congrArg (hstep • ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
    by_cases hl : l.1 < j.1 <;> simp [hl, smul_sub]
  have hstage_bd : ‖T.explicitStagesNonauto v t₀ hstep (x t₀) j -
      (x t₀ + (hstep * T.nodes j) • v t₀ (x t₀))‖ ≤
      T.rowSumNorm * (K : ℝ) * (1 + Bst) * |hstep| ^ 2 := by
    rw [hstage_diff, norm_smul, Real.norm_eq_abs]
    have hterm : ∀ l : Fin s, ‖if l.1 < j.1 then T.matrix j l •
          (v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
            v t₀ (x t₀)) else 0‖ ≤
        |T.matrix j l| * ((K : ℝ) * (1 + Bst) * |hstep|) := fun l ↦ by
      by_cases hl : l.1 < j.1
      · rw [ite_eq_left hl, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hnd_l : |T.nodes l| ≤ 1 := abs_le.mpr ⟨by linarith [(hnodes l).1], (hnodes l).2⟩
        have htl : |t₀ + hstep * T.nodes l - t₀| ≤ |hstep| := by
          rw [add_sub_cancel_left, abs_mul]
          simpa using mul_le_mul_of_nonneg_left hnd_l (abs_nonneg hstep)
        have hyl := hYrel l.1 l rfl
        have hvdiff := norm_sub_of_lip_uncurry hv (t₀ + hstep * T.nodes l) t₀
          (T.explicitStagesNonauto v t₀ hstep (x t₀) l) (x t₀)
        exact hvdiff.trans ((mul_le_mul_of_nonneg_left (add_le_add htl hyl) K.coe_nonneg).trans_eq
          (by ring))
      · rw [ite_eq_right hl, norm_zero]
        exact mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg K.coe_nonneg (by linarith))
          (abs_nonneg _))
    have hsum : ‖∑ l : Fin s, if l.1 < j.1 then T.matrix j l •
          (v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
            v t₀ (x t₀)) else 0‖ ≤
        T.rowSumNorm * ((K : ℝ) * (1 + Bst) * |hstep|) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm j)
        (mul_nonneg (mul_nonneg K.coe_nonneg (by linarith)) (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)
  rw [← sub_add_sub_cancel _ (x t₀ + (hstep * T.nodes j) • v t₀ (x t₀)) _]
  exact ((norm_add_le _ _).trans (add_le_add hstage_bd hrem')).trans_eq (by ring)

private noncomputable def maxBackErr {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    fun k ↦ ‖y (M - k) - x (grid (M - k))‖

private lemma maxBackErr_nonneg {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M m : ℕ) : 0 ≤ maxBackErr y x grid M m :=
  (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖y (M - k) - x (grid (M - k))‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ m)))

private lemma le_maxBackErr {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M : ℕ) {k m : ℕ} (hk : k ≤ m) :
    ‖y (M - k) - x (grid (M - k))‖ ≤ maxBackErr y x grid M m :=
  Finset.le_sup' (fun j ↦ ‖y (M - j) - x (grid (M - j))‖)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

private lemma maxBackErr_gronwall_le {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) {a b r h C₀ Λ D : ℝ} {n M : ℕ} (hr : 0 < r) (hh : 0 < h)
    (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, r * h ≤ grid (i + 1) - grid i)
    (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hinit : ∀ k ≤ n, ‖y (M - min k M) - x (grid (M - min k M))‖ ≤ C₀ * h ^ 2)
    (hstep : ∀ m, n ≤ m → m < M →
      ‖y (M - (m + 1)) - x (grid (M - (m + 1)))‖ ≤
        (1 + h * Λ) * maxBackErr y x grid M m + D * h ^ 3) :
    ‖y 0 - x (grid 0)‖ ≤ (Real.exp (Λ * (b - a) / r) * (C₀ + (b - a) / r * D)) * h ^ 2 := by
  have hsum_r : (M : ℝ) * (r * h) ≤ b - a := by
    have hle : (M : ℝ) * (r * h) ≤ ∑ i ∈ Finset.range M, (grid (i + 1) - grid i) := by
      calc
        (M : ℝ) * (r * h) = ∑ _i ∈ Finset.range M, r * h := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range M, (grid (i + 1) - grid i) :=
          Finset.sum_le_sum fun i hi ↦ hgrid i (Finset.mem_range.mp hi)
    rw [grid_sum_sub] at hle
    linarith
  have hba_nn : 0 ≤ b - a := (mul_nonneg (Nat.cast_nonneg M) (mul_nonneg hr.le hh.le)).trans hsum_r
  have hEn : maxBackErr y x grid M n ≤ C₀ * h ^ 2 := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmin : M - k = M - min k M := by omega
    rw [hmin]
    exact hinit k hkn
  by_cases hMn : M ≤ n
  · have h0 : ‖y 0 - x (grid 0)‖ ≤ C₀ * h ^ 2 := by
      simpa [Nat.sub_self] using (le_maxBackErr y x grid M hMn).trans hEn
    have hexp1 : 1 ≤ Real.exp (Λ * (b - a) / r) :=
      Real.one_le_exp (div_nonneg (mul_nonneg hΛ hba_nn) hr.le)
    have hD_nn : 0 ≤ (b - a) / r * D := mul_nonneg (div_nonneg hba_nn hr.le) hD
    calc
      ‖y 0 - x (grid 0)‖ ≤ 1 * (C₀ + 0) * h ^ 2 := by simpa using h0
      _ ≤ Real.exp (Λ * (b - a) / r) * (C₀ + (b - a) / r * D) * h ^ 2 := by
          gcongr
  · push Not at hMn
    have hM_h : (M : ℝ) * h ≤ (b - a) / r := by
      rw [le_div_iff₀ hr]
      linarith
    have hMn_h : ((M - n : ℕ) : ℝ) * h ≤ (b - a) / r := by
      have hcast : ((M - n : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M n
      exact (mul_le_mul_of_nonneg_right hcast hh.le).trans hM_h
    let Eseq : ℕ → ℝ := fun k ↦ maxBackErr y x grid M (n + k)
    have hEstep : ∀ k < M - n, Eseq (k + 1) ≤ (1 + h * Λ) * Eseq k + D * h ^ 3 := by
      intro k hk
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hj_le : j ≤ n + (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hj_le with rfl | hj_lt
      · exact hstep (n + k) (Nat.le_add_right n k) (by omega)
      · have hprev : ‖y (M - j) - x (grid (M - j))‖ ≤ maxBackErr y x grid M (n + k) :=
          le_maxBackErr y x grid M (by omega)
        have hEnn := maxBackErr_nonneg y x grid M (n + k)
        have hinc : 0 ≤ h * Λ * maxBackErr y x grid M (n + k) + D * h ^ 3 :=
          add_nonneg (mul_nonneg (mul_nonneg hh.le hΛ) hEnn) (mul_nonneg hD (pow_nonneg hh.le 3))
        change ‖y (M - j) - x (grid (M - j))‖ ≤ (1 + h * Λ) * maxBackErr y x grid M (n + k) +
          D * h ^ 3
        linarith
    have hgron := discrete_gronwall_step_affine_exp (E := Eseq) (a := h * Λ) (b := D * h ^ 3)
      (M := M - n) (maxBackErr_nonneg y x grid M n) (mul_nonneg hh.le hΛ)
      (mul_nonneg hD (pow_nonneg hh.le 3)) hEstep (M - n) le_rfl
    have hEM : ‖y 0 - x (grid 0)‖ ≤ Eseq (M - n) := by
      simpa [Eseq, show n + (M - n) = M by omega, Nat.sub_self] using
        le_maxBackErr y x grid M (m := M) le_rfl
    have hexp_le : Real.exp (((M - n : ℕ) : ℝ) * (h * Λ)) ≤ Real.exp (Λ * (b - a) / r) := by
      refine Real.exp_le_exp.mpr ?_
      calc
        ((M - n : ℕ) : ℝ) * (h * Λ) = (((M - n : ℕ) : ℝ) * h) * Λ := by ring
        _ ≤ ((b - a) / r) * Λ := mul_le_mul_of_nonneg_right hMn_h hΛ
        _ = Λ * (b - a) / r := by ring
    have hadd_le : Eseq 0 + ((M - n : ℕ) : ℝ) * (D * h ^ 3) ≤
        (C₀ + (b - a) / r * D) * h ^ 2 := by
      have h1 : Eseq 0 ≤ C₀ * h ^ 2 := hEn
      have h2 : ((M - n : ℕ) : ℝ) * (D * h ^ 3) ≤ ((b - a) / r * D) * h ^ 2 := by
        calc
          ((M - n : ℕ) : ℝ) * (D * h ^ 3) = (((M - n : ℕ) : ℝ) * h) * D * h ^ 2 := by ring
          _ ≤ ((b - a) / r) * D * h ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMn_h hD) (sq_nonneg h)
          _ = ((b - a) / r * D) * h ^ 2 := by ring
      linarith
    calc
      ‖y 0 - x (grid 0)‖ ≤ Eseq (M - n) := hEM
      _ ≤ Real.exp (((M - n : ℕ) : ℝ) * (h * Λ)) * (Eseq 0 + ((M - n : ℕ) : ℝ) * (D * h ^ 3)) :=
          hgron
      _ ≤ Real.exp (Λ * (b - a) / r) * ((C₀ + (b - a) / r * D) * h ^ 2) :=
          mul_le_mul hexp_le hadd_le (add_nonneg (maxBackErr_nonneg y x grid M n)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hD (pow_nonneg hh.le 3))))
            (Real.exp_nonneg _)
      _ = (Real.exp (Λ * (b - a) / r) * (C₀ + (b - a) / r * D)) * h ^ 2 := by ring

private lemma stork_taylor_stage_err_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ButcherTableau s}
    {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0} {a b t1 hstep_i h Cst Ar Br Mg E_m : ℝ} {y1 vapp : E}
    (hv : LipschitzWith K (Function.uncurry v)) (hCst : 0 ≤ Cst)
    (hstage : ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2)
    (ht1 : t1 ∈ Set.Icc a b) (htm : ∀ q : Fin s, t1 + (-hstep_i) * T.nodes q ∈ Set.Icc a b)
    (hh_i_pos : 0 < hstep_i) (hh_i_le : hstep_i ≤ h) (hh_i_1 : |-hstep_i| ≤ 1)
    (he1 : ‖y1 - x t1‖ ≤ E_m) (q : Fin s)
    (hvapp : ‖vapp - v (t1 + (-hstep_i) * T.nodes q) (x (t1 + (-hstep_i) * T.nodes q))‖ ≤
      Ar * (K : ℝ) * E_m + Br * Mg * h ^ 2) :
    ‖vapp - v (t1 + (-hstep_i) * T.nodes q)
        (T.explicitStagesNonauto v t1 (-hstep_i) y1 q)‖ ≤
      (Ar + (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s) * (K : ℝ) * E_m +
        (Br * Mg + (K : ℝ) * Cst) * h ^ 2 := by
  let Λst : ℝ := (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s
  have hΛst : 0 ≤ Λst := pow_nonneg (add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg zero_le_one T.rowSumNorm_nonneg) K.coe_nonneg)) _
  have hst_lip := norm_explicitStagesNonauto_sub_le T K.coe_nonneg
    (spatial_lip_of_uncurry hv) y1 (x t1) (t₀ := t1) (h := -hstep_i) q
  have hst_pow : (1 + |-hstep_i| * T.rowSumNorm * (K : ℝ)) ^ q.1 ≤ Λst := by
    have hle1 : 1 + |-hstep_i| * T.rowSumNorm * (K : ℝ) ≤ 1 + 1 * T.rowSumNorm * (K : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh_i_1 T.rowSumNorm_nonneg) K.coe_nonneg)
    exact (pow_le_pow_left₀ (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (abs_nonneg _) T.rowSumNorm_nonneg) K.coe_nonneg)) hle1 q.1).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg zero_le_one T.rowSumNorm_nonneg) K.coe_nonneg)) q.2.le)
  have hst1 := hst_lip.trans (mul_le_mul hst_pow he1 (norm_nonneg _) hΛst)
  have hst2 : ‖T.explicitStagesNonauto v t1 (-hstep_i) (x t1) q -
      x (t1 + (-hstep_i) * T.nodes q)‖ ≤ Cst * h ^ 2 :=
    (hstage t1 ht1 (-hstep_i) hh_i_1 htm q).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (by rw [abs_neg, abs_of_pos hh_i_pos]; exact hh_i_le) 2) hCst)
  have hstage_y1 : ‖T.explicitStagesNonauto v t1 (-hstep_i) y1 q -
      x (t1 + (-hstep_i) * T.nodes q)‖ ≤ Λst * E_m + Cst * h ^ 2 := by
    rw [← sub_add_sub_cancel (T.explicitStagesNonauto v t1 (-hstep_i) y1 q)
      (T.explicitStagesNonauto v t1 (-hstep_i) (x t1) q) _]
    exact (norm_add_le _ _).trans (add_le_add hst1 hst2)
  have hlip_q := spatial_lip_of_uncurry hv (t1 + (-hstep_i) * T.nodes q)
    (x (t1 + (-hstep_i) * T.nodes q)) (T.explicitStagesNonauto v t1 (-hstep_i) y1 q)
  have hlip_bd : ‖v (t1 + (-hstep_i) * T.nodes q) (x (t1 + (-hstep_i) * T.nodes q)) -
      v (t1 + (-hstep_i) * T.nodes q) (T.explicitStagesNonauto v t1 (-hstep_i) y1 q)‖ ≤
      (K : ℝ) * (Λst * E_m + Cst * h ^ 2) :=
    hlip_q.trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hstage_y1) K.coe_nonneg)
  rw [← sub_add_sub_cancel vapp
    (v (t1 + (-hstep_i) * T.nodes q) (x (t1 + (-hstep_i) * T.nodes q))) _]
  exact ((norm_add_le _ _).trans (add_le_add hvapp hlip_bd)).trans_eq (by dsimp [Λst]; ring)

private lemma stork_taylor_combine_step_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ButcherTableau s} (hExp : T.IsExplicit)
    (hnc : T.IsNodeConsistent) {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0}
    (hv : LipschitzWith K (Function.uncurry v))
    (haug : LipschitzWith (max K 1) (augmentField v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t)
    {R Cloc t1 t0 h hstep_i E_m Ar Λst Br Mg Cst : ℝ} {yi y1 : E} {vApprox : Fin s → E}
    (hCloc : 0 ≤ Cloc) (hAr : 0 ≤ Ar) (hΛst : Λst = (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s)
    (hBr : 0 ≤ Br) (hMg : 0 ≤ Mg) (hCst : 0 ≤ Cst)
    (hloc : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ t ∈ Metric.closedBall (0 : ℝ) R, ∀ hs : ℝ,
      |hs| ≤ 1 → ‖T.explicitStepNonauto v t hs y -
        (TauCeti.flowOfLipschitz (augmentField v) haug hs (y, t)).1‖ ≤ Cloc * |hs| ^ 3)
    (hy1_R : x t1 ∈ Metric.closedBall (0 : E) R) (ht1_R : t1 ∈ Metric.closedBall (0 : ℝ) R)
    (hh_i_pos : 0 < hstep_i) (hh_i_le : hstep_i ≤ h) (hh_i_1 : |-hstep_i| ≤ 1)
    (ht0_eq : t0 = t1 - hstep_i) (he1 : ‖y1 - x t1‖ ≤ E_m)
    (hyi : yi = ButcherTableau.taylorStepNonauto T v vApprox t1 (-hstep_i) y1)
    (hv_stage : ∀ q : Fin s, ‖vApprox q - v (t1 + (-hstep_i) * T.nodes q)
        (T.explicitStagesNonauto v t1 (-hstep_i) y1 q)‖ ≤
      (Ar + Λst) * (K : ℝ) * E_m + (Br * Mg + (K : ℝ) * Cst) * h ^ 2) :
    ‖yi - x t0‖ ≤
      (1 + h * (T.weightNorm * (K : ℝ) * Λst + T.weightNorm * ((Ar + Λst) * (K : ℝ)))) * E_m +
        (Cloc + T.weightNorm * (Br * Mg + (K : ℝ) * Cst)) * h ^ 3 := by
  have hEm : 0 ≤ E_m := (norm_nonneg _).trans he1
  have hΛst_nn : 0 ≤ Λst := by
    rw [hΛst]
    exact pow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg zero_le_one T.rowSumNorm_nonneg) K.coe_nonneg)) _
  have hWN := T.weightNorm_nonneg
  let Λrk : ℝ := T.weightNorm * (K : ℝ) * Λst
  have hΛrk : 0 ≤ Λrk := mul_nonneg (mul_nonneg hWN K.coe_nonneg) hΛst_nn
  have hfl := hloc (x t1) hy1_R t1 ht1_R (-hstep_i) hh_i_1
  have hx_fl : x t0 =
      (TauCeti.flowOfLipschitz (augmentField v) haug (-hstep_i) (x t1, t1)).1 := by
    simpa [ht0_eq, sub_eq_add_neg] using integralCurve_eq_flowOfLipschitz_augmentField haug hx t1 t0
  rw [← hx_fl, abs_neg, abs_of_pos hh_i_pos] at hfl
  have hloc_exact : ‖T.explicitStepNonauto v t1 (-hstep_i) (x t1) - x t0‖ ≤ Cloc * h ^ 3 :=
    hfl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh_i_pos.le hh_i_le 3) hCloc)
  have hstab_exact := norm_explicitStepNonauto_sub_le T t1 K.coe_nonneg hh_i_1
    (spatial_lip_of_uncurry hv) y1 (x t1)
  rw [abs_neg, abs_of_pos hh_i_pos] at hstab_exact
  have hstab_bd : ‖T.explicitStepNonauto v t1 (-hstep_i) y1 -
      T.explicitStepNonauto v t1 (-hstep_i) (x t1)‖ ≤ (1 + h * Λrk) * E_m := by
    refine hstab_exact.trans (mul_le_mul ?_ he1 (norm_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (hh_i_pos.le.trans hh_i_le) hΛrk)))
    simpa [Λrk, hΛst] using add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_right hh_i_le hΛrk)
  let δ : ℝ := (Ar + Λst) * (K : ℝ) * E_m + (Br * Mg + (K : ℝ) * Cst) * h ^ 2
  have hδ_nn : 0 ≤ δ :=
    add_nonneg (mul_nonneg (mul_nonneg (add_nonneg hAr hΛst_nn) K.coe_nonneg) hEm)
      (mul_nonneg (add_nonneg (mul_nonneg hBr hMg) (mul_nonneg K.coe_nonneg hCst)) (sq_nonneg h))
  have htay_step : ‖yi - T.explicitStepNonauto v t1 (-hstep_i) y1‖ ≤ h * T.weightNorm * δ := by
    rw [hyi]
    exact (ButcherTableau.norm_taylorStepNonauto_sub_explicitStepNonauto_le hExp hnc hδ_nn
      fun q _ ↦ hv_stage q).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by rw [abs_neg, abs_of_pos hh_i_pos]; exact hh_i_le) hWN)
        hδ_nn)
  rw [← sub_add_sub_cancel yi (T.explicitStepNonauto v t1 (-hstep_i) y1) (x t0),
    ← sub_add_sub_cancel (T.explicitStepNonauto v t1 (-hstep_i) y1)
      (T.explicitStepNonauto v t1 (-hstep_i) (x t1)) (x t0)]
  refine ((norm_add_le _ _).trans (add_le_add htay_step ((norm_add_le _ _).trans
    (add_le_add hstab_bd hloc_exact)))).trans_eq ?_
  dsimp only [Λrk, δ]
  ring

private lemma norm_startUpEulerStep_sub_sol_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℝ → E → E} {x : ℝ → E} {a b tM hM h M₂ : ℝ}
    (hhM_pos : 0 < hM) (hhM_le : hM ≤ h) (ha : a ≤ tM - hM) (hb : tM ≤ b)
    (hx_cd : ContDiffOn ℝ 2 x (Set.Icc a b))
    (hx_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (v t (x t)) (Set.Icc a b) t)
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 x (Set.Icc a b) t‖ ≤ M₂) :
    ‖startUpEulerStep v tM hM (x tM) - x (tM - hM)‖ ≤ M₂ * h ^ 2 := by
  have hab : a < b := by linarith
  have htM : tM ∈ Set.Icc a b := ⟨by linarith, hb⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ tM htM)
  have hdv := (hx_ode tM htM).derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt htM)
  have hr := norm_sub_taylorSum_one_le hx_cd htM (dt := -hM) ⟨by linarith, by linarith⟩ hM₂
  rw [norm_sub_rev, hdv, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, abs_neg,
    abs_of_pos hhM_pos] at hr
  rw [startUpEulerStep_apply]
  exact hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhM_pos.le hhM_le 2) hM₂_nn)

private lemma norm_startUpEulerTraj_sub_sol_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℝ → E → E} {x : ℝ → E} {grid : ℕ → ℝ} {M k : ℕ}
    {a b r h K M₂ M₃ : ℝ} (hk : k ≤ 3) (hkM : k ≤ M) (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1)
    (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h)
    (hK : 0 ≤ K) (hv : ∀ t ∈ Set.Icc a b, ∀ u₁ u₂ : E, ‖v t u₁ - v t u₂‖ ≤ K * ‖u₁ - u₂‖)
    (hx_cd : ContDiffOn ℝ 3 x (Set.Icc a b))
    (hx_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (v t (x t)) (Set.Icc a b) t)
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 x (Set.Icc a b) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 x (Set.Icc a b) t‖ ≤ M₃) :
    let c₁ := M₂
    let c₂ := (1 + (1 / (2 * r) + 1) * K) * c₁ + M₃
    let c₃ := (1 + (1 / (2 * r) + 1) * K) * c₂ + (1 / (2 * r)) * K * c₁ + M₃
    ‖startUpEulerTraj v grid M (x (grid M)) (M - k) - x (grid (M - k))‖ ≤ c₃ * h ^ 2 := by
  intro c₁ c₂ c₃
  have hmono : ∀ {i j : ℕ}, i ≤ j → j ≤ M → grid i ≤ grid j := fun {i j} hij hjM ↦ by
    induction hij with | refl => exact le_rfl | @step m _ ih =>
      linarith [ih (by omega), (hgrid m (by omega)).1, mul_pos hr hh]
  have hM_mem : grid M ∈ Set.Icc a b := ⟨ha.trans (hmono (Nat.zero_le M) le_rfl), hb⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ (grid M) hM_mem)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ (grid M) hM_mem)
  have hc₁_nn : 0 ≤ c₁ := hM₂_nn
  have hc₁₂ : c₁ ≤ c₂ := by nlinarith [show 0 ≤ (1 / (2 * r) + 1) * K * c₁ by positivity]
  have hc₂₃ : c₂ ≤ c₃ := by nlinarith [show 0 ≤ (1 / (2 * r) + 1) * K * c₂ +
    (1 / (2 * r)) * K * c₁ by positivity]
  have hk1 : 1 ≤ M → ‖startUpEulerTraj v grid M (x (grid M)) (M - 1) - x (grid (M - 1))‖ ≤
      c₁ * h ^ 2 := fun h1 ↦ by
    rw [startUpEulerTraj_M_sub_one v grid h1]
    have hg := hgrid (M - 1) (by omega); rw [show M - 1 + 1 = M by omega] at hg
    simpa [sub_sub_cancel] using norm_startUpEulerStep_sub_sol_le
      (lt_of_lt_of_le (mul_pos hr hh) hg.1) hg.2
      (by linarith [ha, hmono (Nat.zero_le (M - 1)) (by omega)]) hb
      (hx_cd.of_le (by norm_num)) hx_ode hM₂
  have hab2_step : ∀ {j : ℕ} {d₁ d₂ : ℝ}, j + 2 ≤ M → 0 ≤ d₁ → 0 ≤ d₂ →
      ‖startUpEulerTraj v grid M (x (grid M)) (j + 2) - x (grid (j + 2))‖ ≤ d₂ * h ^ 2 →
      ‖startUpEulerTraj v grid M (x (grid M)) (j + 1) - x (grid (j + 1))‖ ≤ d₁ * h ^ 2 →
      ‖startUpEulerTraj v grid M (x (grid M)) j - x (grid j)‖ ≤
        ((1 + (1 / (2 * r) + 1) * K) * d₁ + (1 / (2 * r)) * K * d₂ + M₃) * h ^ 2 :=
    fun {j d₁ d₂} hj _ _ h2 h1 ↦ by
      rw [startUpEulerTraj_step v grid hj]
      have g1 := hgrid (j + 1) (by omega); have g2 := hgrid j (by omega)
      have ha' : a ≤ grid j := by linarith [ha, hmono (Nat.zero_le j) (by omega)]
      have hab2 := norm_ab2VarStep_sub_sol_le hr hh (t_prev := grid (j + 2))
        (t_curr := grid (j + 1)) (h_prev := grid (j + 2) - grid (j + 1))
        (h_curr := grid (j + 1) - grid j) (by linarith) (hb.trans' (hmono hj le_rfl))
        (by ring) g1.1 g1.2 (lt_of_lt_of_le (mul_pos hr hh) g2.1).le g2.2 hK hv hx_cd
        hx_ode hM₃ h2 h1
      rw [sub_sub_cancel] at hab2; nlinarith [show 0 ≤ ((1 / (2 * r) + 1) * K * d₁ +
        (1 / (2 * r)) * K * d₂ + M₃) * h ^ 2 by positivity]
  have hk2 : 2 ≤ M → ‖startUpEulerTraj v grid M (x (grid M)) (M - 2) - x (grid (M - 2))‖ ≤
      c₂ * h ^ 2 := fun h2 ↦ by
    have h1' := hk1 (by omega); rw [show M - 1 = M - 2 + 1 by omega] at h1'
    simpa [c₂] using hab2_step (j := M - 2) (d₁ := c₁) (d₂ := 0) (by omega) hc₁_nn le_rfl
      (by simp [show M - 2 + 2 = M by omega]) h1'
  interval_cases k
  · rw [Nat.sub_zero, startUpEulerTraj_of_le _ _ _ _ le_rfl, sub_self, norm_zero]; positivity
  · exact (hk1 hkM).trans (mul_le_mul_of_nonneg_right (hc₁₂.trans hc₂₃) (by positivity))
  · exact (hk2 hkM).trans (mul_le_mul_of_nonneg_right hc₂₃ (by positivity))
  · have h1' := hk1 (by omega); have h2' := hk2 (by omega)
    rw [show M - 1 = M - 3 + 2 by omega] at h1'; rw [show M - 2 = M - 3 + 1 by omega] at h2'
    exact hab2_step (j := M - 3) (d₁ := c₂) (d₂ := c₁) (by omega) (hc₁_nn.trans hc₁₂) hc₁_nn h1' h2'

private lemma stork_taylor_one_approx_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0} {a b r h s1 s2 dt E_m Mg : ℝ} {y1 y2 : E}
    (hr : 0 < r) (hh : 0 < h) (hv : LipschitzWith K (Function.uncurry v))
    (ha : a ≤ s1) (hb : s2 ≤ b) (h10 : r * h ≤ s2 - s1) (h10_le : s2 - s1 ≤ h)
    (hdt_mem : s1 + dt ∈ Set.Icc a b) (hdt : |dt| ≤ h)
    (he1 : ‖y1 - x s1‖ ≤ E_m) (he2 : ‖y2 - x s2‖ ≤ E_m)
    (hg_cd : ContDiffOn ℝ 2 (fun t ↦ v t (x t)) (Set.Icc a b))
    (hMg : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 (fun t ↦ v t (x t)) (Set.Icc a b) t‖ ≤ Mg) :
    ‖taylorVelocity1 (v s1 y1) (dd1 s1 s2 (v s1 y1) (v s2 y2)) dt -
        v (s1 + dt) (x (s1 + dt))‖ ≤
      (1 + 2 / r) * (K : ℝ) * E_m + (1 + 1 / r) * Mg * h ^ 2 := by
  have hg1 : ‖v s1 y1 - v s1 (x s1)‖ ≤ (K : ℝ) * E_m :=
    (spatial_lip_of_uncurry hv s1 y1 (x s1)).trans (mul_le_mul_of_nonneg_left he1 K.coe_nonneg)
  have hg2 : ‖v s2 y2 - v s2 (x s2)‖ ≤ (K : ℝ) * E_m :=
    (spatial_lip_of_uncurry hv s2 y2 (x s2)).trans (mul_le_mul_of_nonneg_left he2 K.coe_nonneg)
  exact (norm_taylorVelocity1_dd_sub_le hr hh ha hb h10 h10_le hdt_mem hdt hg1 hg2 hg_cd
    hMg).trans_eq (by ring)

private lemma stork_taylor_two_approx_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0} {a b r h s1 s2 s3 dt E_m Mg : ℝ} {y1 y2 y3 : E}
    (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1) (hv : LipschitzWith K (Function.uncurry v))
    (ha : a ≤ s1) (hb : s3 ≤ b) (h10 : r * h ≤ s2 - s1) (h21 : r * h ≤ s3 - s2)
    (h20 : s3 - s1 ≤ 2 * h) (hdt_mem : s1 + dt ∈ Set.Icc a b) (hdt : |dt| ≤ h)
    (he1 : ‖y1 - x s1‖ ≤ E_m) (he2 : ‖y2 - x s2‖ ≤ E_m) (he3 : ‖y3 - x s3‖ ≤ E_m)
    (hg_cd : ContDiffOn ℝ 3 (fun t ↦ v t (x t)) (Set.Icc a b))
    (hMg : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 (fun t ↦ v t (x t)) (Set.Icc a b) t‖ ≤ Mg) :
    ‖taylorVelocity2 (v s1 y1) (ddDeriv1 s1 s2 s3 (v s1 y1) (v s2 y2) (v s3 y3))
        (ddDeriv2 s1 s2 s3 (v s1 y1) (v s2 y2) (v s3 y3)) dt -
        v (s1 + dt) (x (s1 + dt))‖ ≤
      (1 + 6 / r + 2 / r ^ 2) * (K : ℝ) * E_m + (5 / 2 + 12 / r) * Mg * h ^ 2 := by
  have hg1 : ‖v s1 y1 - v s1 (x s1)‖ ≤ (K : ℝ) * E_m :=
    (spatial_lip_of_uncurry hv s1 y1 (x s1)).trans (mul_le_mul_of_nonneg_left he1 K.coe_nonneg)
  have hg2 : ‖v s2 y2 - v s2 (x s2)‖ ≤ (K : ℝ) * E_m :=
    (spatial_lip_of_uncurry hv s2 y2 (x s2)).trans (mul_le_mul_of_nonneg_left he2 K.coe_nonneg)
  have hg3 : ‖v s3 y3 - v s3 (x s3)‖ ≤ (K : ℝ) * E_m :=
    (spatial_lip_of_uncurry hv s3 y3 (x s3)).trans (mul_le_mul_of_nonneg_left he3 K.coe_nonneg)
  have htv2 := norm_taylorVelocity2_dd_sub_le hr hh ha hb h10 h21 h20 hdt_mem hdt hg1 hg2 hg3
    hg_cd hMg
  have hs1 : s1 ∈ Set.Icc a b := ⟨ha, by linarith [mul_pos hr hh]⟩
  have hMg_nn : 0 ≤ Mg := (norm_nonneg _).trans (hMg s1 hs1)
  have hh3_le : h ^ 3 ≤ h ^ 2 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hh1 (sq_nonneg h)
  have hbr_nn : 0 ≤ (5 / 2 + 12 / r) * Mg := by positivity
  have hbr3 : (5 / 2 + 12 / r) * Mg * h ^ 3 ≤ (5 / 2 + 12 / r) * Mg * h ^ 2 :=
    mul_le_mul_of_nonneg_left hh3_le hbr_nn
  linarith

private lemma stork_taylor_three_approx_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0} {a b r h s1 s2 s3 s4 dt E_m Mg : ℝ}
    {y1 y2 y3 y4 : E} (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1)
    (hv : LipschitzWith K (Function.uncurry v)) (ha : a ≤ s1) (hb : s4 ≤ b)
    (h10 : r * h ≤ s2 - s1) (h21 : r * h ≤ s3 - s2) (h32 : r * h ≤ s4 - s3)
    (h30 : s4 - s1 ≤ 3 * h) (hdt_mem : s1 + dt ∈ Set.Icc a b) (hdt : |dt| ≤ h)
    (he1 : ‖y1 - x s1‖ ≤ E_m) (he2 : ‖y2 - x s2‖ ≤ E_m)
    (he3 : ‖y3 - x s3‖ ≤ E_m) (he4 : ‖y4 - x s4‖ ≤ E_m)
    (hg_cd : ContDiffOn ℝ 4 (fun t ↦ v t (x t)) (Set.Icc a b))
    (hMg : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 4 (fun t ↦ v t (x t)) (Set.Icc a b) t‖ ≤ Mg) :
    ‖taylorVelocity3 (v s1 y1) (ddDeriv1FourPt s1 s2 s3 s4 (v s1 y1) (v s2 y2) (v s3 y3) (v s4 y4))
        (ddDeriv2FourPt s1 s2 s3 s4 (v s1 y1) (v s2 y2) (v s3 y3) (v s4 y4))
        (ddDeriv3FourPt s1 s2 s3 s4 (v s1 y1) (v s2 y2) (v s3 y3) (v s4 y4)) dt -
        v (s1 + dt) (x (s1 + dt))‖ ≤
      (1 + 6 / r + 2 / r ^ 2 + 22 / r ^ 3) * (K : ℝ) * E_m +
        (14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3) * Mg * h ^ 2 := by
  have hg1 : ‖v s1 y1 - v s1 (x s1)‖ ≤ (K : ℝ) * E_m :=
    (spatial_lip_of_uncurry hv s1 y1 (x s1)).trans (mul_le_mul_of_nonneg_left he1 K.coe_nonneg)
  have hg2 : ‖v s2 y2 - v s2 (x s2)‖ ≤ (K : ℝ) * E_m :=
    (spatial_lip_of_uncurry hv s2 y2 (x s2)).trans (mul_le_mul_of_nonneg_left he2 K.coe_nonneg)
  have hg3 : ‖v s3 y3 - v s3 (x s3)‖ ≤ (K : ℝ) * E_m :=
    (spatial_lip_of_uncurry hv s3 y3 (x s3)).trans (mul_le_mul_of_nonneg_left he3 K.coe_nonneg)
  have hg4 : ‖v s4 y4 - v s4 (x s4)‖ ≤ (K : ℝ) * E_m :=
    (spatial_lip_of_uncurry hv s4 y4 (x s4)).trans (mul_le_mul_of_nonneg_left he4 K.coe_nonneg)
  have htv3 := norm_taylorVelocity3_dd_sub_le hr hh ha hb h10 h21 h32 h30 hdt_mem hdt hg1 hg2 hg3
    hg4 hg_cd hMg
  have hs1 : s1 ∈ Set.Icc a b := ⟨ha, by linarith [mul_pos hr hh]⟩
  have hMg_nn : 0 ≤ Mg := (norm_nonneg _).trans (hMg s1 hs1)
  have hh2_le1 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
  have hh4_le : h ^ 4 ≤ h ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    simpa using mul_le_mul_of_nonneg_left hh2_le1 (sq_nonneg h)
  have hbr_nn : 0 ≤ (14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3) * Mg := by positivity
  have hbr4 := mul_le_mul_of_nonneg_left hh4_le hbr_nn
  linarith

/-- Taylor STORK convergence of order `O(h^2)`: for any explicit, node-consistent Butcher tableau
`T` of order at least `2` with nodes in `[0, 1]`, Taylor expansion order `n ∈ {1, 2, 3}`
(`order : TaylorOrder`), globally Lipschitz `C^{order.minContDiff}` field `v` (`3` for `n = 1, 2`,
`4` for `n = 3`), and quasi-uniform backward grid (`r * h ≤ grid (i + 1) - grid i ≤ h`, `h ≤ 1`),
`storkTaylorRollout` converges with order `O(h^2)` both to the exact ODE solution `x (grid 0)` and
to `storkExactRollout`. -/
theorem stork_taylor_convergence_order_two {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1) (hord : T.IsOrder 2) (order : TaylorOrder)
    {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0} {a b r : ℝ}
    (hab : a < b) (hr : 0 < r) (hv : LipschitzWith K (Function.uncurry v))
    (hv_cd : ContDiff ℝ order.minContDiff (Function.uncurry v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) :
    ∃ C ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkTaylorRollout T order v grid M (x (grid M)) 0 - x (grid 0)‖ ≤ C * h ^ 2 ∧
        ‖storkTaylorRollout T order v grid M (x (grid M)) 0 -
            storkExactRollout T v grid M (x (grid M)) 0‖ ≤ C * h ^ 2 := by
  have hcd3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry v) :=
    hv_cd.of_le (by exact_mod_cast order.three_le_minContDiff)
  have haug := lipschitzWith_augmentField hv
  have hx_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) x := contDiff_integralCurve hv hcd3 hx
  have hx_cd2 : ContDiff ℝ 2 x := hx_cd3.of_le (by norm_num)
  let g : ℝ → E := fun t ↦ v t (x t)
  have hg_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) g :=
    hcd3.comp (contDiff_id.prodMk hx_cd3)
  have hg_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) g := hg_cd3.of_le (by norm_num)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_iteratedDerivWithin_Icc (n := 3) (k := 0) (by decide)
    hg_cd3 hab
  have hM₀' : ∀ t ∈ Set.Icc a b, ‖v t (x t)‖ ≤ M₀ := fun t ht ↦ by
    simpa [g, iteratedDerivWithin_zero] using hM₀ t ht
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_iteratedDerivWithin_Icc (n := 3) (k := 2) (by decide)
    hx_cd3 hab
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_bound_iteratedDerivWithin_Icc (n := 3) (k := 3) (by decide)
    hx_cd3 hab
  obtain ⟨Cst, hCst, hstage⟩ :=
    norm_explicitStagesNonauto_sub_sol_le hExp hnc hnodes hab hv hx hx_cd2 hM₀' hM₂
  have hx_cont : ContinuousOn (fun t ↦ ‖x t‖) (Set.Icc a b) := hx_cd3.continuous.continuousOn.norm
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let R : ℝ := max (max Mx 0) (max |a| |b|)
  have hR : 0 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨Cloc, hCloc, hloc⟩ :=
    exists_norm_explicitStepNonauto_sub_flow_le hExp hnc hord hv hcd3 0 0 hR one_pos
  obtain ⟨Cex, hCex, hexact⟩ :=
    stork_exact_convergence_order hExp hnc hord hab one_pos hv hcd3 hx
  have hWN := T.weightNorm_nonneg
  have hTN := T.rowSumNorm_nonneg
  let Λst : ℝ := (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s
  let Λrk : ℝ := T.weightNorm * (K : ℝ) * Λst
  let c₁ : ℝ := M₂
  let c₂ : ℝ := (1 + (1 / (2 * r) + 1) * (K : ℝ)) * c₁ + M₃
  let c₃ : ℝ := (1 + (1 / (2 * r) + 1) * (K : ℝ)) * c₂ + (1 / (2 * r)) * (K : ℝ) * c₁ + M₃
  have hc₃ : 0 ≤ c₃ := by positivity
  have finish : ∀ (ord : TaylorOrder) {n : ℕ} {Ar Br Mg : ℝ}, 0 ≤ Ar → 0 ≤ Br → 0 ≤ Mg →
      (∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
        (∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
        ∀ k ≤ n, ‖storkTaylorRollout T ord v grid M (x (grid M)) (M - min k M) -
          x (grid (M - min k M))‖ ≤ c₃ * h ^ 2) →
      (∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
        (∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
        ∀ m, n ≤ m → m < M →
          let y := storkTaylorRollout T ord v grid M (x (grid M))
          ‖y (M - (m + 1)) - x (grid (M - (m + 1)))‖ ≤
            (1 + h * (Λrk + T.weightNorm * ((Ar + Λst) * (K : ℝ)))) *
              maxBackErr y x grid M m +
              (Cloc + T.weightNorm * (Br * Mg + (K : ℝ) * Cst)) * h ^ 3) →
      ∃ C ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
        (∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
        ‖storkTaylorRollout T ord v grid M (x (grid M)) 0 - x (grid 0)‖ ≤ C * h ^ 2 ∧
          ‖storkTaylorRollout T ord v grid M (x (grid M)) 0 -
              storkExactRollout T v grid M (x (grid M)) 0‖ ≤ C * h ^ 2 := by
    intro ord n Ar Br Mg hAr hBr hMg hinit_all hstep_all
    let Λtot : ℝ := Λrk + T.weightNorm * ((Ar + Λst) * (K : ℝ))
    let Dtot : ℝ := Cloc + T.weightNorm * (Br * Mg + (K : ℝ) * Cst)
    have hΛst_nn : 0 ≤ Λst := pow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg zero_le_one hTN) K.coe_nonneg)) _
    have hΛrk : 0 ≤ Λrk := mul_nonneg (mul_nonneg hWN K.coe_nonneg) hΛst_nn
    have hΛtot : 0 ≤ Λtot := add_nonneg hΛrk
      (mul_nonneg hWN (mul_nonneg (add_nonneg hAr hΛst_nn) K.coe_nonneg))
    have hDtot : 0 ≤ Dtot := add_nonneg hCloc
      (mul_nonneg hWN (add_nonneg (mul_nonneg hBr hMg) (mul_nonneg K.coe_nonneg hCst)))
    let Ctay : ℝ := Real.exp (Λtot * (b - a) / r) * (c₃ + (b - a) / r * Dtot)
    have hCtay : 0 ≤ Ctay := mul_nonneg (Real.exp_nonneg _)
      (add_nonneg hc₃ (mul_nonneg (div_nonneg (by linarith) hr.le) hDtot))
    refine ⟨Ctay + Cex, add_nonneg hCtay hCex, fun M grid h hh hh1 ha hb hgrid ↦ ?_⟩
    have hglobal := maxBackErr_gronwall_le (storkTaylorRollout T ord v grid M (x (grid M)))
      x grid hr hh ha hb (fun i hi ↦ (hgrid i hi).1) hc₃ hΛtot hDtot
      (hinit_all M grid h hh hh1 ha hb hgrid) (hstep_all M grid h hh hh1 ha hb hgrid)
    have hex := hexact M grid h hh hh1 ha hb fun i hi ↦
      ⟨lt_of_lt_of_le (mul_pos hr hh) (hgrid i hi).1, (hgrid i hi).2⟩
    refine ⟨hglobal.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCex) (sq_nonneg h)), ?_⟩
    rw [← sub_add_sub_cancel (storkTaylorRollout T ord v grid M (x (grid M)) 0)
      (x (grid 0)) (storkExactRollout T v grid M (x (grid M)) 0)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (x (grid 0)) _]
    exact (add_le_add hglobal hex).trans_eq (by ring)
  cases hord_t : order
  · obtain ⟨Mg2, hMg2_nn, hMg2⟩ := exists_bound_iteratedDerivWithin_Icc (n := 2) (k := 2)
      (by decide) hg_cd2 hab
    refine finish .one (n := 1) (Ar := 1 + 2 / r) (Br := 1 + 1 / r)
      (Mg := Mg2) (by positivity) (by positivity) hMg2_nn ?_ ?_
    · intro M grid h hh hh1 ha hb hgrid k hk
      set j := min k M
      have hj3 : j ≤ 3 := by omega
      have hjM : j ≤ M := min_le_right k M
      rw [storkTaylorRollout_startUp T .one v grid (by simp only [TaylorOrder.toNat_one]; omega)
        (x (grid M))]
      exact norm_startUpEulerTraj_sub_sol_le hj3 hjM hr hh hh1 ha hb hgrid K.coe_nonneg
        (fun t _ u₁ u₂ ↦ spatial_lip_of_uncurry hv t u₁ u₂) hx_cd3.contDiffOn
        (fun t _ ↦ (hx t).hasDerivWithinAt) hM₂ hM₃
    · intro M grid h hh hh1 ha hb hgrid m hm hmM
      dsimp only
      let y := storkTaylorRollout T .one v grid M (x (grid M))
      let i := M - (m + 1)
      have hΔ_pos : ∀ k < M, 0 < grid (k + 1) - grid k := fun k hk ↦
        lt_of_lt_of_le (mul_pos hr hh) (hgrid k hk).1
      have hgi1 : grid (i + 1) ∈ Set.Icc a b := grid_mem_Icc ha hb hΔ_pos (by omega)
      have hgi_mem : grid i ∈ Set.Icc a b := grid_mem_Icc ha hb hΔ_pos (by omega)
      let hstep_i := grid (i + 1) - grid i
      have hh_i_pos : 0 < hstep_i := hΔ_pos i (by omega)
      have hh_i_le : hstep_i ≤ h := (hgrid i (by omega)).2
      have hh_i_1 : |-hstep_i| ≤ 1 := by
        rw [abs_neg, abs_of_pos hh_i_pos]; exact hh_i_le.trans hh1
      have htm : ∀ q : Fin s, grid (i + 1) + (-hstep_i) * T.nodes q ∈ Set.Icc a b := fun q ↦
        ⟨by have : -hstep_i * T.nodes q ≥ -hstep_i := by nlinarith [(hnodes q).1, (hnodes q).2]
            linarith [hgi_mem.1],
         by have : -hstep_i * T.nodes q ≤ 0 := by nlinarith [(hnodes q).1, (hnodes q).2]
            linarith [hgi1.2]⟩
      have hgi1_R : grid (i + 1) ∈ Metric.closedBall (0 : ℝ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact (abs_le.mpr ⟨by linarith [hgi1.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hgi1.2, le_abs_self b, le_max_right |a| |b|]⟩).trans (le_max_right _ _)
      have hxi1_R : x (grid (i + 1)) ∈ Metric.closedBall (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hbx := hMx (grid (i + 1)) hgi1
        rw [Real.norm_eq_abs, abs_norm] at hbx
        exact hbx.trans ((le_max_left Mx 0).trans (le_max_left _ _))
      have he1 : ‖y (i + 1) - x (grid (i + 1))‖ ≤ maxBackErr y x grid M m := by
        simpa [i, show M - m = i + 1 by omega] using le_maxBackErr y x grid M (k := m) le_rfl
      have he2 : ‖y (i + 2) - x (grid (i + 2))‖ ≤ maxBackErr y x grid M m := by
        simpa [i, show M - (m - 1) = i + 2 by omega] using
          le_maxBackErr y x grid M (k := m - 1) (Nat.sub_le m 1)
      let vApprox : Fin s → E := fun q ↦ taylorVelocity1 (v (grid (i + 1)) (y (i + 1)))
        (dd1 (grid (i + 1)) (grid (i + 2))
          (v (grid (i + 1)) (y (i + 1))) (v (grid (i + 2)) (y (i + 2))))
        ((-hstep_i) * T.nodes q)
      have hyi : y i = ButcherTableau.taylorStepNonauto T v vApprox (grid (i + 1)) (-hstep_i)
          (y (i + 1)) := by
        simpa [vApprox, hstep_i] using storkTaylorRollout_step_one T v grid (by omega) (x (grid M))
      refine stork_taylor_combine_step_le hExp hnc hv haug hx hCloc (by positivity) rfl
        (by positivity) hMg2_nn hCst hloc hxi1_R hgi1_R hh_i_pos hh_i_le hh_i_1
        (by ring : grid i = grid (i + 1) - hstep_i) he1 hyi fun q ↦ ?_
      refine stork_taylor_stage_err_le hv hCst hstage hgi1 htm hh_i_pos hh_i_le hh_i_1 he1 q ?_
      have hdt_abs : |-hstep_i * T.nodes q| ≤ h := by
        rw [abs_mul, abs_neg, abs_of_pos hh_i_pos]
        exact (mul_le_mul hh_i_le (abs_le.mpr ⟨by linarith [(hnodes q).1], (hnodes q).2⟩)
          (abs_nonneg _) hh.le).trans_eq (mul_one h)
      exact stork_taylor_one_approx_le hr hh hv hgi1.1
        (grid_mem_Icc ha hb hΔ_pos (by omega)).2 (hgrid (i + 1) (by omega)).1
        (hgrid (i + 1) (by omega)).2 (htm q) hdt_abs he1 he2 hg_cd2.contDiffOn hMg2
  · obtain ⟨Mg3, hMg3_nn, hMg3⟩ := exists_bound_iteratedDerivWithin_Icc (n := 3) (k := 3)
      (by decide) hg_cd3 hab
    refine finish .two (n := 2) (Ar := 1 + 6 / r + 2 / r ^ 2) (Br := 5 / 2 + 12 / r)
      (Mg := Mg3) (by positivity) (by positivity) hMg3_nn ?_ ?_
    · intro M grid h hh hh1 ha hb hgrid k hk
      set j := min k M
      have hj3 : j ≤ 3 := by omega
      have hjM : j ≤ M := min_le_right k M
      rw [storkTaylorRollout_startUp T .two v grid (by simp only [TaylorOrder.toNat_two]; omega)
        (x (grid M))]
      exact norm_startUpEulerTraj_sub_sol_le hj3 hjM hr hh hh1 ha hb hgrid K.coe_nonneg
        (fun t _ u₁ u₂ ↦ spatial_lip_of_uncurry hv t u₁ u₂) hx_cd3.contDiffOn
        (fun t _ ↦ (hx t).hasDerivWithinAt) hM₂ hM₃
    · intro M grid h hh hh1 ha hb hgrid m hm hmM
      dsimp only
      let y := storkTaylorRollout T .two v grid M (x (grid M))
      let i := M - (m + 1)
      have hΔ_pos : ∀ k < M, 0 < grid (k + 1) - grid k := fun k hk ↦
        lt_of_lt_of_le (mul_pos hr hh) (hgrid k hk).1
      have hgi1 : grid (i + 1) ∈ Set.Icc a b := grid_mem_Icc ha hb hΔ_pos (by omega)
      have hgi_mem : grid i ∈ Set.Icc a b := grid_mem_Icc ha hb hΔ_pos (by omega)
      let hstep_i := grid (i + 1) - grid i
      have hh_i_pos : 0 < hstep_i := hΔ_pos i (by omega)
      have hh_i_le : hstep_i ≤ h := (hgrid i (by omega)).2
      have hh_i_1 : |-hstep_i| ≤ 1 := by
        rw [abs_neg, abs_of_pos hh_i_pos]; exact hh_i_le.trans hh1
      have htm : ∀ q : Fin s, grid (i + 1) + (-hstep_i) * T.nodes q ∈ Set.Icc a b := fun q ↦
        ⟨by have : -hstep_i * T.nodes q ≥ -hstep_i := by nlinarith [(hnodes q).1, (hnodes q).2]
            linarith [hgi_mem.1],
         by have : -hstep_i * T.nodes q ≤ 0 := by nlinarith [(hnodes q).1, (hnodes q).2]
            linarith [hgi1.2]⟩
      have hgi1_R : grid (i + 1) ∈ Metric.closedBall (0 : ℝ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact (abs_le.mpr ⟨by linarith [hgi1.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hgi1.2, le_abs_self b, le_max_right |a| |b|]⟩).trans (le_max_right _ _)
      have hxi1_R : x (grid (i + 1)) ∈ Metric.closedBall (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hbx := hMx (grid (i + 1)) hgi1
        rw [Real.norm_eq_abs, abs_norm] at hbx
        exact hbx.trans ((le_max_left Mx 0).trans (le_max_left _ _))
      have he1 : ‖y (i + 1) - x (grid (i + 1))‖ ≤ maxBackErr y x grid M m := by
        simpa [i, show M - m = i + 1 by omega] using le_maxBackErr y x grid M (k := m) le_rfl
      have he2 : ‖y (i + 2) - x (grid (i + 2))‖ ≤ maxBackErr y x grid M m := by
        simpa [i, show M - (m - 1) = i + 2 by omega] using
          le_maxBackErr y x grid M (k := m - 1) (Nat.sub_le m 1)
      have he3 : ‖y (i + 3) - x (grid (i + 3))‖ ≤ maxBackErr y x grid M m := by
        simpa [i, show M - (m - 2) = i + 3 by omega] using
          le_maxBackErr y x grid M (k := m - 2) (Nat.sub_le m 2)
      let vApprox : Fin s → E := fun q ↦ taylorVelocity2 (v (grid (i + 1)) (y (i + 1)))
        (ddDeriv1 (grid (i + 1)) (grid (i + 2)) (grid (i + 3))
          (v (grid (i + 1)) (y (i + 1))) (v (grid (i + 2)) (y (i + 2)))
          (v (grid (i + 3)) (y (i + 3))))
        (ddDeriv2 (grid (i + 1)) (grid (i + 2)) (grid (i + 3))
          (v (grid (i + 1)) (y (i + 1))) (v (grid (i + 2)) (y (i + 2)))
          (v (grid (i + 3)) (y (i + 3))))
        ((-hstep_i) * T.nodes q)
      have hyi : y i = ButcherTableau.taylorStepNonauto T v vApprox (grid (i + 1)) (-hstep_i)
          (y (i + 1)) := by
        simpa [vApprox, hstep_i] using storkTaylorRollout_step_two T v grid (by omega) (x (grid M))
      refine stork_taylor_combine_step_le hExp hnc hv haug hx hCloc (by positivity) rfl
        (by positivity) hMg3_nn hCst hloc hxi1_R hgi1_R hh_i_pos hh_i_le hh_i_1
        (by ring : grid i = grid (i + 1) - hstep_i) he1 hyi fun q ↦ ?_
      refine stork_taylor_stage_err_le hv hCst hstage hgi1 htm hh_i_pos hh_i_le hh_i_1 he1 q ?_
      have hdt_abs : |-hstep_i * T.nodes q| ≤ h := by
        rw [abs_mul, abs_neg, abs_of_pos hh_i_pos]
        exact (mul_le_mul hh_i_le (abs_le.mpr ⟨by linarith [(hnodes q).1], (hnodes q).2⟩)
          (abs_nonneg _) hh.le).trans_eq (mul_one h)
      exact stork_taylor_two_approx_le hr hh hh1 hv hgi1.1
        (grid_mem_Icc ha hb hΔ_pos (by omega)).2 (hgrid (i + 1) (by omega)).1
        (hgrid (i + 2) (by omega)).1
        (by linarith [(hgrid (i + 1) (by omega)).2, (hgrid (i + 2) (by omega)).2])
        (htm q) hdt_abs he1 he2 he3 hg_cd3.contDiffOn hMg3
  · have hcd4 : ContDiff ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry v) :=
      hv_cd.of_le (by rw [hord_t, TaylorOrder.minContDiff_three])
    have hx_cd4 : ContDiff ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) x := contDiff_integralCurve hv hcd4 hx
    have hg_cd4 : ContDiff ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) g :=
      hcd4.comp (contDiff_id.prodMk hx_cd4)
    obtain ⟨Mg4, hMg4_nn, hMg4⟩ := exists_bound_iteratedDerivWithin_Icc (n := 4) (k := 4)
      (by decide) hg_cd4 hab
    refine finish .three (n := 3) (Ar := 1 + 6 / r + 2 / r ^ 2 + 22 / r ^ 3)
      (Br := 14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3) (Mg := Mg4)
      (by positivity) (by positivity) hMg4_nn ?_ ?_
    · intro M grid h hh hh1 ha hb hgrid k hk
      set j := min k M
      have hj3 : j ≤ 3 := by omega
      have hjM : j ≤ M := min_le_right k M
      rw [storkTaylorRollout_startUp T .three v grid (by simp only [TaylorOrder.toNat_three]; omega)
        (x (grid M))]
      exact norm_startUpEulerTraj_sub_sol_le hj3 hjM hr hh hh1 ha hb hgrid K.coe_nonneg
        (fun t _ u₁ u₂ ↦ spatial_lip_of_uncurry hv t u₁ u₂) hx_cd3.contDiffOn
        (fun t _ ↦ (hx t).hasDerivWithinAt) hM₂ hM₃
    · intro M grid h hh hh1 ha hb hgrid m hm hmM
      dsimp only
      let y := storkTaylorRollout T .three v grid M (x (grid M))
      let i := M - (m + 1)
      have hΔ_pos : ∀ k < M, 0 < grid (k + 1) - grid k := fun k hk ↦
        lt_of_lt_of_le (mul_pos hr hh) (hgrid k hk).1
      have hgi1 : grid (i + 1) ∈ Set.Icc a b := grid_mem_Icc ha hb hΔ_pos (by omega)
      have hgi_mem : grid i ∈ Set.Icc a b := grid_mem_Icc ha hb hΔ_pos (by omega)
      let hstep_i := grid (i + 1) - grid i
      have hh_i_pos : 0 < hstep_i := hΔ_pos i (by omega)
      have hh_i_le : hstep_i ≤ h := (hgrid i (by omega)).2
      have hh_i_1 : |-hstep_i| ≤ 1 := by
        rw [abs_neg, abs_of_pos hh_i_pos]; exact hh_i_le.trans hh1
      have htm : ∀ q : Fin s, grid (i + 1) + (-hstep_i) * T.nodes q ∈ Set.Icc a b := fun q ↦
        ⟨by have : -hstep_i * T.nodes q ≥ -hstep_i := by nlinarith [(hnodes q).1, (hnodes q).2]
            linarith [hgi_mem.1],
         by have : -hstep_i * T.nodes q ≤ 0 := by nlinarith [(hnodes q).1, (hnodes q).2]
            linarith [hgi1.2]⟩
      have hgi1_R : grid (i + 1) ∈ Metric.closedBall (0 : ℝ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact (abs_le.mpr ⟨by linarith [hgi1.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hgi1.2, le_abs_self b, le_max_right |a| |b|]⟩).trans (le_max_right _ _)
      have hxi1_R : x (grid (i + 1)) ∈ Metric.closedBall (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hbx := hMx (grid (i + 1)) hgi1
        rw [Real.norm_eq_abs, abs_norm] at hbx
        exact hbx.trans ((le_max_left Mx 0).trans (le_max_left _ _))
      have he1 : ‖y (i + 1) - x (grid (i + 1))‖ ≤ maxBackErr y x grid M m := by
        simpa [i, show M - m = i + 1 by omega] using le_maxBackErr y x grid M (k := m) le_rfl
      have he2 : ‖y (i + 2) - x (grid (i + 2))‖ ≤ maxBackErr y x grid M m := by
        simpa [i, show M - (m - 1) = i + 2 by omega] using
          le_maxBackErr y x grid M (k := m - 1) (Nat.sub_le m 1)
      have he3 : ‖y (i + 3) - x (grid (i + 3))‖ ≤ maxBackErr y x grid M m := by
        simpa [i, show M - (m - 2) = i + 3 by omega] using
          le_maxBackErr y x grid M (k := m - 2) (Nat.sub_le m 2)
      have he4 : ‖y (i + 4) - x (grid (i + 4))‖ ≤ maxBackErr y x grid M m := by
        simpa [i, show M - (m - 3) = i + 4 by omega] using
          le_maxBackErr y x grid M (k := m - 3) (Nat.sub_le m 3)
      let vApprox : Fin s → E := fun q ↦ taylorVelocity3 (v (grid (i + 1)) (y (i + 1)))
        (ddDeriv1FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4))
          (v (grid (i + 1)) (y (i + 1))) (v (grid (i + 2)) (y (i + 2)))
          (v (grid (i + 3)) (y (i + 3))) (v (grid (i + 4)) (y (i + 4))))
        (ddDeriv2FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4))
          (v (grid (i + 1)) (y (i + 1))) (v (grid (i + 2)) (y (i + 2)))
          (v (grid (i + 3)) (y (i + 3))) (v (grid (i + 4)) (y (i + 4))))
        (ddDeriv3FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4))
          (v (grid (i + 1)) (y (i + 1))) (v (grid (i + 2)) (y (i + 2)))
          (v (grid (i + 3)) (y (i + 3))) (v (grid (i + 4)) (y (i + 4))))
        ((-hstep_i) * T.nodes q)
      have hyi : y i = ButcherTableau.taylorStepNonauto T v vApprox (grid (i + 1)) (-hstep_i)
          (y (i + 1)) := by
        simpa [vApprox, hstep_i] using
          storkTaylorRollout_step_three T v grid (by omega) (x (grid M))
      refine stork_taylor_combine_step_le hExp hnc hv haug hx hCloc (by positivity) rfl
        (by positivity) hMg4_nn hCst hloc hxi1_R hgi1_R hh_i_pos hh_i_le hh_i_1
        (by ring : grid i = grid (i + 1) - hstep_i) he1 hyi fun q ↦ ?_
      refine stork_taylor_stage_err_le hv hCst hstage hgi1 htm hh_i_pos hh_i_le hh_i_1 he1 q ?_
      have hdt_abs : |-hstep_i * T.nodes q| ≤ h := by
        rw [abs_mul, abs_neg, abs_of_pos hh_i_pos]
        exact (mul_le_mul hh_i_le (abs_le.mpr ⟨by linarith [(hnodes q).1], (hnodes q).2⟩)
          (abs_nonneg _) hh.le).trans_eq (mul_one h)
      exact stork_taylor_three_approx_le hr hh hh1 hv hgi1.1
        (grid_mem_Icc ha hb hΔ_pos (by omega)).2 (hgrid (i + 1) (by omega)).1
        (hgrid (i + 2) (by omega)).1 (hgrid (i + 3) (by omega)).1
        (by linarith [(hgrid (i + 1) (by omega)).2, (hgrid (i + 2) (by omega)).2,
          (hgrid (i + 3) (by omega)).2])
        (htm q) hdt_abs he1 he2 he3 he4 hg_cd4.contDiffOn hMg4

/-- **Theorem 1 (`thm:STORK_convergence`, `k = 2`)**: for every `s ≥ 2`, non-Taylor `STORK-2`
(`storkExactRollout (rkg2Tableau s)`) converges globally with order `O(h^2)` on arbitrary variable
backward meshes (`0 < grid (i + 1) - grid i ≤ h`), while Taylor `STORK-2`
(`storkTaylorRollout (rkg2Tableau s) order`, supporting Taylor orders `n ∈ {1, 2, 3}`) converges
with order `O(h^2)` both to `x (grid 0)` and to non-Taylor `STORK-2` on quasi-uniform backward
meshes (`r * h ≤ grid (i + 1) - grid i ≤ h`, `h ≤ 1`). -/
theorem stork2_convergence {s : ℕ} (hs : 2 ≤ s) (order : TaylorOrder) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0} {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (hv : LipschitzWith K (Function.uncurry v))
    (hv_cd : ContDiff ℝ order.minContDiff (Function.uncurry v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) :
    (∃ Cex ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout (rkg2Tableau s) v grid M (x (grid M)) 0 - x (grid 0)‖ ≤
        Cex * h ^ 2) ∧
    (∃ Ctay ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkTaylorRollout (rkg2Tableau s) order v grid M (x (grid M)) 0 - x (grid 0)‖ ≤
          Ctay * h ^ 2 ∧
        ‖storkTaylorRollout (rkg2Tableau s) order v grid M (x (grid M)) 0 -
            storkExactRollout (rkg2Tableau s) v grid M (x (grid M)) 0‖ ≤ Ctay * h ^ 2) := by
  have hExp := rkg2Tableau_isExplicit s
  have hnc := rkg2Tableau_isNodeConsistent hs
  have hord := rkg2Tableau_isOrder_two hs
  have hcd3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry v) :=
    hv_cd.of_le (by exact_mod_cast order.three_le_minContDiff)
  exact ⟨stork_exact_convergence_order hExp hnc hord hab one_pos hv hcd3 hx,
    stork_taylor_convergence_order_two hExp hnc (rkg2Tableau_nodes_mem_Icc hs) hord order
      hab hr hv hv_cd hx⟩

/-- **Theorem 1 (`thm:STORK_convergence`, `k = 4`, general order-4 tableau)**: for any explicit,
node-consistent order-`4` Butcher tableau `T` with nodes in `[0, 1]` and globally Lipschitz `C^5`
field `v`, non-Taylor `STORK-4` (`storkExactRollout T`) converges with order `O(h^4)` on arbitrary
variable backward meshes (`0 < grid (i + 1) - grid i ≤ h`), while Taylor `STORK-4`
(`storkTaylorRollout T order`, supporting Taylor orders `n ∈ {1, 2, 3}`) converges with order
`O(h^2)` both to `x (grid 0)` and to non-Taylor `STORK-4` on quasi-uniform backward meshes
(`r * h ≤ grid (i + 1) - grid i ≤ h`). -/
theorem stork4_convergence {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit)
    (hnc : T.IsNodeConsistent) (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    (hord : T.IsOrder 4) (order : TaylorOrder) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {v : ℝ → E → E} {x : ℝ → E}
    {K : ℝ≥0} {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (hv : LipschitzWith K (Function.uncurry v)) (hv_cd : ContDiff ℝ 5 (Function.uncurry v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) :
    (∃ Cex ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout T v grid M (x (grid M)) 0 - x (grid 0)‖ ≤ Cex * h ^ 4) ∧
    (∃ Ctay ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkTaylorRollout T order v grid M (x (grid M)) 0 - x (grid 0)‖ ≤
          Ctay * h ^ 2 ∧
        ‖storkTaylorRollout T order v grid M (x (grid M)) 0 -
            storkExactRollout T v grid M (x (grid M)) 0‖ ≤ Ctay * h ^ 2) := by
  have hcd_tay : ContDiff ℝ order.minContDiff (Function.uncurry v) :=
    hv_cd.of_le (by exact_mod_cast order.minContDiff_le_five)
  exact ⟨stork_exact_convergence_order hExp hnc hord hab one_pos hv (hv_cd.of_le (by norm_num)) hx,
    stork_taylor_convergence_order_two hExp hnc hnodes (hord.mono (by decide)) order
      hab hr hv hcd_tay hx⟩

/-- Concrete **Theorem 1 (`thm:STORK_convergence`, `k = 4`)** instantiation for the rational
5-stage fourth-order ROCK4 tableau `rock4Tableau5` (`iclr2026_conference.tex:939-945`). -/
theorem stork4_rock4Tableau5_convergence (order : TaylorOrder) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {v : ℝ → E → E} {x : ℝ → E}
    {K : ℝ≥0} {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (hv : LipschitzWith K (Function.uncurry v)) (hv_cd : ContDiff ℝ 5 (Function.uncurry v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) :
    (∃ Cex ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout rock4Tableau5 v grid M (x (grid M)) 0 - x (grid 0)‖ ≤ Cex * h ^ 4) ∧
    (∃ Ctay ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkTaylorRollout rock4Tableau5 order v grid M (x (grid M)) 0 - x (grid 0)‖ ≤
          Ctay * h ^ 2 ∧
        ‖storkTaylorRollout rock4Tableau5 order v grid M (x (grid M)) 0 -
            storkExactRollout rock4Tableau5 v grid M (x (grid M)) 0‖ ≤ Ctay * h ^ 2) :=
  stork4_convergence rock4Tableau5_isExplicit rock4Tableau5_isNodeConsistent
    rock4Tableau5_nodes_mem_Icc rock4Tableau5_isOrder_four order hab hr hv hv_cd hx

end Papers.arxiv_2505_24210

