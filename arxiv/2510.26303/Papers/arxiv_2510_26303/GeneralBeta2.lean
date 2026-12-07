module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beomhan Baek, Minhak Song, Chulhee Yun,
   "Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime",
   arXiv:2510.26303 (v3), https://arxiv.org/abs/2510.26303. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26303.ApproxAdam
public import Papers.arxiv_2510_26303.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2510_26303.TechnicalLemmas

/-!
# General-$\beta_2$ Directional Characterization for Incremental Per-Sample Adam

Formalization of the general-$\beta_2$ directional analysis for `Inc-Adam` with $\beta_1 = 0$
from `arXiv:2510.26303v3` (`1_appendix.tex:38-58, 1113-1135`, Appendix A.2 & Appendix G.1,
`lemma:direction_newproxy`).

All results are proved under standard Lean axioms. Both exponential and logistic surrogate
losses are handled directly.

## Main declarations

- **Proxy update and limit vector**: `generalBeta2Update`, `generalBeta2LimitVec`,
  `generalBeta2LimitVec_pos_smul`, `incAdamEpochTerm_zero_eq_smul_generalBeta2Update`.
- **Core limit calculation**: `tendsto_neg_generalBeta2Update` shows that along any iterate
  sequence with vanishing empirical loss and radial-plus-convergent decomposition
  $w_r = \|w_r\|_2 \hat{w} + \rho(r)$, the negated general-$\beta_2$ update converges to
  `generalBeta2LimitVec x β₂ c` for an explicit simplex weight vector `c` supported on the
  minimum-margin active set of $\hat{w}$.
- **Epoch-recurrence characterizations**: `lemma_direction_newproxy_epoch_dichotomy`
  (unconditional Stolz–Cesàro limit) and `lemma_direction_newproxy_epoch` (repaired positive
  proportionality under a non-vanishing limit update).
- **Actual `Inc-Adam` ($\beta_1 = 0$) characterizations**:
  `lemma_direction_newproxy_incAdam_dichotomy` and `lemma_direction_newproxy`.

## Source correspondence & statement discrepancies

- Anchored to `1_appendix.tex:38-58, 1113-1135` (`lemma:direction_newproxy`).
- Vanishing empirical loss automatically implies `IsLinearlySeparable x` (recorded in
  `isLinearlySeparable_of_tendsto_empLoss_zero`), so linear separability is not required as an
  additional hypothesis on the limit theorems.
- As documented in `Papers/arxiv_2510_26303/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2510_26303/Errata.lean`, the proportionality conclusion requires $0 < \beta_2$ (to
  keep the limiting cyclic second-moment denominators strictly positive for non-support indices) and
  a non-vanishing limiting epoch update (otherwise the dichotomy limit can equal $0$);
  `IsAdmissibleLR η` alone suffices without `HasAsymptoticLRRatio η`.
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

/-! ### Definitions and Basic Identities -/

/-- General-$\beta_2$ epoch update vector for per-sample Adam with $\beta_1 = 0$: coordinate $k$
equals $\sum_{i \in [N]} \nabla \mathcal{L}_i(w)[k] /
\sqrt{\sum_{j \in [N]} \beta_2^{(i - j) \bmod N} \nabla \mathcal{L}_j(w)[k]^2}$. -/
noncomputable def generalBeta2Update {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦
    ∑ i : Fin N, sampleGrad ℓ x i w k /
      Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j w k) ^ 2))

/-- Definitional expansion of `generalBeta2Update`. -/
theorem generalBeta2Update_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    generalBeta2Update ℓ x β₂ w =
      WithLp.toLp 2 (fun k ↦
        ∑ i : Fin N, sampleGrad ℓ x i w k /
          Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j w k) ^ 2)) := by
  rfl

/-- Coordinatewise evaluation of `generalBeta2Update`. -/
@[simp]
theorem generalBeta2Update_apply {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (w : EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    generalBeta2Update ℓ x β₂ w k =
      ∑ i : Fin N, sampleGrad ℓ x i w k /
        Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j w k) ^ 2) := by
  rfl

/-- Limiting general-$\beta_2$ direction vector associated with sample weights `c`: coordinate $k$
equals $\sum_{i \in [N]} c_i x_i[k] /
\sqrt{\sum_{j \in [N]} \beta_2^{(i - j) \bmod N} c_j^2 x_j[k]^2}$. -/
noncomputable def generalBeta2LimitVec {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (c : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦
    ∑ i : Fin N, (c i * x i k) /
      Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (c j) ^ 2 * (x j k) ^ 2))

/-- Definitional expansion of `generalBeta2LimitVec`. -/
theorem generalBeta2LimitVec_def {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (c : Fin N → ℝ) :
    generalBeta2LimitVec x β₂ c =
      WithLp.toLp 2 (fun k ↦
        ∑ i : Fin N, (c i * x i k) /
          Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (c j) ^ 2 * (x j k) ^ 2)) := by
  rfl

/-- Coordinatewise evaluation of `generalBeta2LimitVec`. -/
@[simp]
theorem generalBeta2LimitVec_apply {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (c : Fin N → ℝ) (k : Fin d) :
    generalBeta2LimitVec x β₂ c k =
      ∑ i : Fin N, (c i * x i k) /
        Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (c j) ^ 2 * (x j k) ^ 2) := by
  rfl

/-- Positive scale invariance of `generalBeta2LimitVec` in the weight vector `c`. -/
theorem generalBeta2LimitVec_pos_smul {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) {α : ℝ} (hα : 0 < α) (c : Fin N → ℝ) :
    generalBeta2LimitVec x β₂ (fun i ↦ α * c i) = generalBeta2LimitVec x β₂ c := by
  ext k
  simp only [generalBeta2LimitVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnum : (α * c i) * x i k = α * (c i * x i k) := by ring
  have hden :
      Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (α * c j) ^ 2 * (x j k) ^ 2) =
        α * Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (c j) ^ 2 * (x j k) ^ 2) := by
    have hsum :
        ∑ j : Fin N, β₂ ^ cyclicDiff i j * (α * c j) ^ 2 * (x j k) ^ 2 =
          α ^ 2 * ∑ j : Fin N, β₂ ^ cyclicDiff i j * (c j) ^ 2 * (x j k) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  rw [hnum, hden, mul_div_mul_left _ _ hα.ne']

private theorem cyclicDiff_eq_zero_iff_eq {N : ℕ} (i j : Fin N) :
    cyclicDiff i j = 0 ↔ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · intro h
    rw [cyclicDiff_def] at h
    by_cases hle : j.val ≤ i.val
    · have hmod : (i.val + N - j.val) % N = i.val - j.val := by
        rw [show i.val + N - j.val = (i.val - j.val) + N * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at h
      exact Fin.ext (by omega)
    · have hmod : (i.val + N - j.val) % N = i.val + N - j.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at h
      omega
  · rintro rfl
    exact cyclicDiff_self i

/-- Strict positivity of the incremental scaling constant $C_{\mathrm{inc}}(0, \beta_2)$ for
$0 \le \beta_2 < 1$ and $N > 0$. -/
theorem incAdamConst_zero_pos {N : ℕ} [NeZero N] {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    0 < incAdamConst N 0 β₂ := by
  rw [incAdamConst_def, zero_pow (NeZero.ne N), sub_zero, div_one, one_mul]
  exact Real.sqrt_pos.mpr
    (div_pos (sub_pos.mpr (pow_lt_one₀ hβ₂0 hβ₂1 (NeZero.ne N))) (sub_pos.mpr hβ₂1))

/-- At $\beta_1 = 0$, the cyclic epoch update `incAdamEpochTerm` equals `incAdamConst N 0 β₂`
times `generalBeta2Update`. -/
theorem incAdamEpochTerm_zero_eq_smul_generalBeta2Update {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    incAdamEpochTerm ℓ x 0 β₂ w = incAdamConst N 0 β₂ • generalBeta2Update ℓ x β₂ w := by
  ext k
  rw [PiLp.smul_apply, smul_eq_mul, incAdamEpochTerm_apply, generalBeta2Update_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by
      rw [zero_pow (mt (cyclicDiff_eq_zero_iff_eq i j).mp hji.symm), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ i) h),
    cyclicDiff_self, pow_zero, one_mul]

/-- Any sequence of classifiers with vanishing empirical loss witnesses linear separability of
the dataset. -/
theorem isLinearlySeparable_of_tendsto_empLoss_zero {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {w : ℕ → EuclideanSpace ℝ (Fin d)}
    (hloss : Tendsto (fun r ↦ empLoss ℓ x (w r)) atTop (𝓝 0)) :
    IsLinearlySeparable x := by
  have hpos : 0 < Real.log 2 / (N : ℝ) :=
    div_pos (Real.log_pos (by norm_num)) (Nat.cast_pos.mpr (NeZero.pos N))
  obtain ⟨r, hr⟩ := (hloss.eventually (Iio_mem_nhds hpos)).exists
  exact (isLinearlySeparable_iff x).mpr ⟨w r, lemma_small_loss_linsep ℓ x (w r) (Or.inr hr)⟩

/-- For any admissible (antitone, divergent) learning rate schedule, the epoch-start step sizes
$\eta_{s N}$ also have divergent partial sums. -/
theorem tendsto_sum_epoch_lr_atTop {N : ℕ} [NeZero N] {η : ℕ → ℝ} (hη : IsAdmissibleLR η) :
    Tendsto (fun R : ℕ ↦ ∑ s ∈ Finset.range R, η (s * N)) atTop atTop := by
  rw [isAdmissibleLR_def] at hη
  obtain ⟨_, hη_anti, hη_sum, _, _⟩ := hη
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hblock : ∀ R : ℕ,
      ∑ t ∈ Finset.range (R * N), η t =
        ∑ s ∈ Finset.range R, ∑ j ∈ Finset.range N, η (s * N + j) := fun R ↦ by
    induction R with
    | zero => simp
    | succ R ih =>
      rw [add_mul, one_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
  have hle : ∀ R : ℕ,
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range (R * N), η t ≤ ∑ s ∈ Finset.range R, η (s * N) := fun R ↦ by
    have hsum_le :
        ∑ t ∈ Finset.range (R * N), η t ≤ (N : ℝ) * ∑ s ∈ Finset.range R, η (s * N) := by
      rw [hblock R, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hj_le : ∑ j ∈ Finset.range N, η (s * N + j) ≤ ∑ _j ∈ Finset.range N, η (s * N) :=
        Finset.sum_le_sum fun j _ ↦ hη_anti (Nat.le_add_right (s * N) j)
      simpa [Finset.sum_const, nsmul_eq_mul] using hj_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hN_pos).le
    rwa [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul
  have hmul_top : Tendsto (fun R : ℕ ↦ R * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun R hR ↦ by have := NeZero.pos N; nlinarith⟩
  exact tendsto_atTop_mono hle ((hη_sum.comp hmul_top).const_mul_atTop (inv_pos.mpr hN_pos))

/-! ### Core Limit Calculation -/

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem neg_generalBeta2Update_eq_limitVec {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    -generalBeta2Update ℓ x β₂ w =
      generalBeta2LimitVec x β₂ (fun j ↦ -ℓ.deriv ⟪w, x j⟫_ℝ) := by
  ext k
  rw [PiLp.neg_apply, generalBeta2Update_apply, generalBeta2LimitVec_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_div, sampleGrad_apply, neg_mul]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sampleGrad_apply]
  ring

/-- Core limit calculation for the general-$\beta_2$ epoch update: along any sequence with
vanishing empirical loss and decomposition $w_r = \|w_r\|_2 \hat{w} + \rho(r)$ with
$\rho(r) \to \hat{\rho}$, the negated update `-generalBeta2Update ℓ x β₂ (w r)` converges to
`generalBeta2LimitVec x β₂ (fun i ↦ c i)` for a simplex weight vector `c` supported on the
minimum-margin active set of $\hat{w}$, for both exponential and logistic losses. -/
theorem tendsto_neg_generalBeta2Update {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {β₂ : ℝ} (hβ₂0 : 0 < β₂)
    {w ρ : ℕ → EuclideanSpace ℝ (Fin d)} {wHat ρHat : EuclideanSpace ℝ (Fin d)}
    (hloss : Tendsto (fun r ↦ empLoss ℓ x (w r)) atTop (𝓝 0))
    (hdecomp : ∀ r, w r = ‖w r‖ • wHat + ρ r)
    (hρ : Tendsto ρ atTop (𝓝 ρHat)) :
    ∃ c ∈ Convex.probSimplex (Fin N),
      (∀ i : Fin N, ⟪wHat, x i⟫_ℝ ≠ minMargin x wHat → c i = 0) ∧
      Tendsto (fun r ↦ -generalBeta2Update ℓ x β₂ (w r)) atTop
        (𝓝 (generalBeta2LimitVec x β₂ (fun i ↦ c i))) := by
  have hmargin_top := tendsto_minMargin_atTop_of_tendsto_empLoss_zero ℓ x hloss
  have hnorm_top := tendsto_norm_atTop_of_tendsto_empLoss_zero ℓ x hloss
  set γ : ℝ := minMargin x wHat
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin N ↦ ⟪wHat, x i⟫_ℝ)
  have hi₀_eq : ⟪wHat, x i₀⟫_ℝ = γ := hi₀.symm.trans (minMargin_def x wHat).symm
  let u : Fin N → ℝ := fun j ↦ if ⟪wHat, x j⟫_ℝ = γ then Real.exp (-⟪ρHat, x j⟫_ℝ) else 0
  have hu_nn : ∀ j : Fin N, 0 ≤ u j := fun j ↦ by
    dsimp only [u]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hu_i₀ : 0 < u i₀ := by
    dsimp only [u]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi₀_eq h)]
    exact Real.exp_pos _
  set Z : ℝ := ∑ j : Fin N, u j
  have hZ_pos : 0 < Z :=
    Finset.sum_pos' (fun j _ ↦ hu_nn j) ⟨i₀, Finset.mem_univ i₀, hu_i₀⟩
  let c : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j ↦ Z⁻¹ * u j)
  have hc_mem : c ∈ Convex.probSimplex (Fin N) := by
    rw [Convex.mem_probSimplex_iff]
    refine ⟨fun j ↦ mul_nonneg (inv_pos.mpr hZ_pos).le (hu_nn j), ?_⟩
    change ∑ j : Fin N, Z⁻¹ * u j = 1
    rw [← Finset.mul_sum, inv_mul_cancel₀ hZ_pos.ne']
  have hc_supp : ∀ i : Fin N, ⟪wHat, x i⟫_ℝ ≠ γ → c i = 0 := fun i hi ↦ by
    change Z⁻¹ * u i = 0
    dsimp only [u]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), mul_zero]
  let a : ℕ → Fin N → ℝ := fun r j ↦ Real.exp (γ * ‖w r‖) * (-ℓ.deriv ⟪w r, x j⟫_ℝ)
  have ha_lim : ∀ j : Fin N, Tendsto (fun r ↦ a r j) atTop (𝓝 (u j)) := fun j ↦ by
    have hE_eq : ∀ r : ℕ,
        Real.exp (γ * ‖w r‖ - ⟪w r, x j⟫_ℝ) =
          Real.exp (-(⟪wHat, x j⟫_ℝ - γ) * ‖w r‖) * Real.exp (-⟪ρ r, x j⟫_ℝ) := fun r ↦ by
      have hinner_w : ⟪w r, x j⟫_ℝ = ‖w r‖ * ⟪wHat, x j⟫_ℝ + ⟪ρ r, x j⟫_ℝ := by
        conv_lhs => rw [hdecomp r]
        rw [inner_add_left, real_inner_smul_left]
      rw [← Real.exp_add, hinner_w]
      congr 1; ring
    have hρ_exp :
        Tendsto (fun r ↦ Real.exp (-⟪ρ r, x j⟫_ℝ)) atTop (𝓝 (Real.exp (-⟪ρHat, x j⟫_ℝ))) := by
      have hinner : Tendsto (fun r ↦ -⟪ρ r, x j⟫_ℝ) atTop (𝓝 (-⟪ρHat, x j⟫_ℝ)) :=
        (Filter.Tendsto.inner (𝕜 := ℝ) hρ tendsto_const_nhds).neg
      exact (Real.continuous_exp.tendsto _).comp hinner
    have hE_lim : Tendsto (fun r ↦ Real.exp (γ * ‖w r‖ - ⟪w r, x j⟫_ℝ)) atTop (𝓝 (u j)) := by
      simp_rw [hE_eq]
      by_cases hj : ⟪wHat, x j⟫_ℝ = γ
      · have huj : u j = Real.exp (-⟪ρHat, x j⟫_ℝ) := by
          dsimp only [u]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hj h)
        rw [huj]
        simpa [hj] using hρ_exp
      · have huj : u j = 0 := by
          dsimp only [u]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hj)
        have hgap : 0 < ⟪wHat, x j⟫_ℝ - γ :=
          sub_pos.mpr (lt_of_le_of_ne (minMargin_le x wHat j) (Ne.symm hj))
        have harg : Tendsto (fun r ↦ -(⟪wHat, x j⟫_ℝ - γ) * ‖w r‖) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (hnorm_top.const_mul_atTop hgap)).congr fun r ↦
            (neg_mul _ _).symm
        rw [huj]
        simpa using (Real.tendsto_exp_atBot.comp harg).mul hρ_exp
    cases ℓ with
    | exp =>
      refine hE_lim.congr fun r ↦ ?_
      dsimp only [a]
      rw [SurrogateLoss.deriv_exp, neg_neg, ← Real.exp_add, sub_eq_add_neg]
    | log =>
      have hinner_top : Tendsto (fun r ↦ ⟪w r, x j⟫_ℝ) atTop atTop :=
        tendsto_atTop_mono (fun r ↦ minMargin_le x (w r) j) hmargin_top
      have hden_lim : Tendsto (fun r ↦ 1 + Real.exp (-⟪w r, x j⟫_ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hinner_top))
      have hdiv := hE_lim.div hden_lim one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr fun r ↦ ?_
      dsimp only [a, Pi.div_apply]
      rw [SurrogateLoss.deriv_log, neg_div, neg_neg, ← mul_div_assoc, ← Real.exp_add,
        sub_eq_add_neg]
  have hden_pos : ∀ (i : Fin N) (k : Fin d),
      0 < ∑ j : Fin N, β₂ ^ cyclicDiff i j * (u j) ^ 2 * (x j k) ^ 2 := fun i k ↦
    Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hβ₂0.le _) (sq_nonneg _)) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (mul_pos (pow_pos hβ₂0 _) (sq_pos_of_pos hu_i₀))
          (sq_pos_of_ne_zero ((hasNonzeroCoords_iff x).mp hnz i₀ k))⟩
  have hcoord : ∀ k : Fin d,
      Tendsto (fun r ↦ generalBeta2LimitVec x β₂ (a r) k) atTop
        (𝓝 (generalBeta2LimitVec x β₂ u k)) := fun k ↦ by
    simp only [generalBeta2LimitVec_apply]
    refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
    have hnum_lim : Tendsto (fun r ↦ a r i * x i k) atTop (𝓝 (u i * x i k)) :=
      (ha_lim i).mul_const (x i k)
    have hsum_lim :
        Tendsto (fun r ↦ ∑ j : Fin N, β₂ ^ cyclicDiff i j * (a r j) ^ 2 * (x j k) ^ 2) atTop
          (𝓝 (∑ j : Fin N, β₂ ^ cyclicDiff i j * (u j) ^ 2 * (x j k) ^ 2)) :=
      tendsto_finset_sum_real Finset.univ fun j _ ↦
        (((ha_lim j).pow 2).const_mul (β₂ ^ cyclicDiff i j)).mul_const ((x j k) ^ 2)
    have hsqrt_lim := (Real.continuous_sqrt.tendsto _).comp hsum_lim
    exact hnum_lim.div hsqrt_lim (Real.sqrt_pos.mpr (hden_pos i k)).ne'
  have hvec_lim :
      Tendsto (fun r ↦ generalBeta2LimitVec x β₂ (a r)) atTop
        (𝓝 (generalBeta2LimitVec x β₂ u)) := by
    have hpi :
        Tendsto (fun r ↦ WithLp.ofLp (generalBeta2LimitVec x β₂ (a r))) atTop
          (𝓝 (WithLp.ofLp (generalBeta2LimitVec x β₂ u))) :=
      tendsto_pi_nhds.mpr hcoord
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto _).comp hpi
  have hlim_eq : generalBeta2LimitVec x β₂ (fun i ↦ c i) = generalBeta2LimitVec x β₂ u :=
    generalBeta2LimitVec_pos_smul x β₂ (inv_pos.mpr hZ_pos) u
  refine ⟨c, hc_mem, hc_supp, ?_⟩
  rw [hlim_eq]
  refine hvec_lim.congr fun r ↦ ?_
  rw [neg_generalBeta2Update_eq_limitVec]
  exact generalBeta2LimitVec_pos_smul x β₂ (Real.exp_pos (γ * ‖w r‖))
    (fun j ↦ -ℓ.deriv ⟪w r, x j⟫_ℝ)

/-! ### Epoch-Recurrence Theorems -/

private theorem epoch_dichotomy_aux {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {β₂ : ℝ} (hβ₂0 : 0 < β₂)
    {η : ℕ → ℝ} (hη_pos : ∀ r, 0 < η r)
    (hη_sum : Tendsto (fun R ↦ ∑ r ∈ Finset.range R, η r) atTop atTop)
    {w ε e ρ : ℕ → EuclideanSpace ℝ (Fin d)} {wHat ρHat : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hE_bd : ∀ R, ‖∑ r ∈ Finset.range R, e r‖ ≤ M)
    (hstep : ∀ r, w (r + 1) - w r = -η r • (generalBeta2Update ℓ x β₂ (w r) + ε r) + e r)
    (hloss : Tendsto (fun r ↦ empLoss ℓ x (w r)) atTop (𝓝 0))
    (hdecomp : ∀ r, w r = ‖w r‖ • wHat + ρ r)
    (hρ : Tendsto ρ atTop (𝓝 ρHat)) :
    ∃ c ∈ Convex.probSimplex (Fin N),
      (∀ i : Fin N, ⟪wHat, x i⟫_ℝ ≠ minMargin x wHat → c i = 0) ∧
      Tendsto (fun r ↦ -(generalBeta2Update ℓ x β₂ (w r) + ε r)) atTop
        (𝓝 (generalBeta2LimitVec x β₂ (fun i ↦ c i))) ∧
      Tendsto (fun r ↦ (‖w r‖ / ∑ s ∈ Finset.range r, η s) • wHat) atTop
        (𝓝 (generalBeta2LimitVec x β₂ (fun i ↦ c i))) := by
  obtain ⟨c, hc_mem, hc_supp, hupd_lim⟩ :=
    tendsto_neg_generalBeta2Update ℓ hnz hβ₂0 hloss hdecomp hρ
  let L := generalBeta2LimitVec x β₂ (fun i ↦ c i)
  have hneg_lim : Tendsto (fun r ↦ -(generalBeta2Update ℓ x β₂ (w r) + ε r)) atTop (𝓝 L) := by
    have hsub := hupd_lim.sub hε
    rw [sub_zero] at hsub
    exact hsub.congr fun r ↦ by abel
  let b : ℕ → ℝ := fun r ↦ ∑ s ∈ Finset.range r, η s
  let E : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦ ∑ s ∈ Finset.range r, e s
  let A : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦ w r - E r
  have hb_step : ∀ r : ℕ, b (r + 1) - b r = η r := fun r ↦ by
    dsimp only [b]; rw [Finset.sum_range_succ]; ring
  have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun r ↦ by
    linarith [hb_step r, hη_pos r]
  have hA_step : ∀ r : ℕ, A (r + 1) - A r = -η r • (generalBeta2Update ℓ x β₂ (w r) + ε r) :=
    fun r ↦ by
      dsimp only [A, E]
      rw [Finset.sum_range_succ,
        show w (r + 1) - (∑ s ∈ Finset.range r, e s + e r) - (w r - ∑ s ∈ Finset.range r, e s) =
          (w (r + 1) - w r) - e r by abel,
        hstep r, add_sub_cancel_right]
  have hquot : Tendsto (fun r ↦ (b (r + 1) - b r)⁻¹ • (A (r + 1) - A r)) atTop (𝓝 L) := by
    refine hneg_lim.congr fun r ↦ ?_
    rw [hb_step r, hA_step r, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ (hη_pos r).ne',
      one_smul]
  have hbA : Tendsto (fun r ↦ (b r)⁻¹ • A r) atTop (𝓝 L) :=
    stolz_cesaro_vec hb_mono hη_sum hquot
  have hbE : Tendsto (fun r ↦ (b r)⁻¹ • E r) atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun r ↦ (b r)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hη_sum
    refine squeeze_zero_norm (fun r ↦ ?_) (by simpa using hinv0.abs.mul_const M)
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    exact mul_le_mul_of_nonneg_left (hE_bd r) (inv_nonneg.mpr (abs_nonneg _))
  have hbw : Tendsto (fun r ↦ (b r)⁻¹ • w r) atTop (𝓝 L) := by
    have hadd := hbA.add hbE
    rw [add_zero] at hadd
    refine hadd.congr fun r ↦ ?_
    dsimp only [A]
    rw [← smul_add, sub_add_cancel]
  have hbρ : Tendsto (fun r ↦ (b r)⁻¹ • ρ r) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hη_sum).smul hρ
  have hmain : Tendsto (fun r ↦ (‖w r‖ / b r) • wHat) atTop (𝓝 L) := by
    have hsub := hbw.sub hbρ
    rw [sub_zero] at hsub
    refine hsub.congr fun r ↦ ?_
    conv_lhs => rw [hdecomp r]
    rw [smul_add, add_sub_cancel_right, smul_smul, div_eq_inv_mul]
  exact ⟨c, hc_mem, hc_supp, hneg_lim, hmain⟩

private theorem posProp_of_dichotomy {d : ℕ} {η : ℕ → ℝ} (hη_pos : ∀ r, 0 < η r)
    {w : ℕ → EuclideanSpace ℝ (Fin d)} {wHat L : EuclideanSpace ℝ (Fin d)} (hL_ne : L ≠ 0)
    (hmain : Tendsto (fun r ↦ (‖w r‖ / ∑ s ∈ Finset.range r, η s) • wHat) atTop (𝓝 L)) :
    PosProp wHat L := by
  have hL_norm_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  have hwHat_ne : wHat ≠ 0 := fun h0 ↦ by
    have hzero : Tendsto (fun r ↦ (‖w r‖ / ∑ s ∈ Finset.range r, η s) • wHat) atTop (𝓝 0) := by
      simp [h0]
    exact hL_ne (tendsto_nhds_unique hmain hzero)
  have hwHat_norm_pos : 0 < ‖wHat‖ := norm_pos_iff.mpr hwHat_ne
  have hb_pos : ∀ {r : ℕ}, 1 ≤ r → 0 < ∑ s ∈ Finset.range r, η s := fun hr ↦
    Finset.sum_pos (fun s _ ↦ hη_pos s) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hnorm_lim :
      Tendsto (fun r ↦ (‖w r‖ / ∑ s ∈ Finset.range r, η s) * ‖wHat‖) atTop (𝓝 ‖L‖) := by
    have hcomp := (continuous_norm.tendsto L).comp hmain
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    dsimp only [Function.comp_def]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg (w r)) (hb_pos hr).le)]
  have hscalar_lim :
      Tendsto (fun r ↦ ‖w r‖ / ∑ s ∈ Finset.range r, η s) atTop (𝓝 (‖L‖ / ‖wHat‖)) := by
    simpa [mul_div_cancel_right₀ _ hwHat_norm_pos.ne'] using hnorm_lim.div_const ‖wHat‖
  have hL_smul : L = (‖L‖ / ‖wHat‖) • wHat :=
    tendsto_nhds_unique hmain (hscalar_lim.smul_const wHat)
  rw [posProp_iff]
  refine ⟨‖wHat‖ / ‖L‖, div_pos hwHat_norm_pos hL_norm_pos, ?_⟩
  have hmul : (‖wHat‖ / ‖L‖) * (‖L‖ / ‖wHat‖) = 1 := by
    field_simp [hwHat_norm_pos.ne', hL_norm_pos.ne']
  calc wHat = (1 : ℝ) • wHat := (one_smul ℝ wHat).symm
    _ = ((‖wHat‖ / ‖L‖) * (‖L‖ / ‖wHat‖)) • wHat := by rw [hmul]
    _ = (‖wHat‖ / ‖L‖) • ((‖L‖ / ‖wHat‖) • wHat) := mul_smul _ _ _
    _ = (‖wHat‖ / ‖L‖) • L := by rw [← hL_smul]

/-- Unconditional Stolz–Cesàro dichotomy for the general-$\beta_2$ epoch recurrence:
`(‖w r‖ / ∑ s ∈ Finset.range r, η s) • wHat` converges to `generalBeta2LimitVec x β₂ c` for a
simplex vector `c` supported on the minimum-margin active set of `wHat`. -/
theorem lemma_direction_newproxy_epoch_dichotomy {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {β₂ : ℝ} (hβ₂0 : 0 < β₂)
    {η : ℕ → ℝ} (hη_pos : ∀ r, 0 < η r)
    (hη_sum : Tendsto (fun R ↦ ∑ r ∈ Finset.range R, η r) atTop atTop)
    {w ε ρ : ℕ → EuclideanSpace ℝ (Fin d)} {wHat ρHat : EuclideanSpace ℝ (Fin d)}
    (hε : Tendsto ε atTop (𝓝 0))
    (hstep : ∀ r, w (r + 1) - w r = -η r • (generalBeta2Update ℓ x β₂ (w r) + ε r))
    (hloss : Tendsto (fun r ↦ empLoss ℓ x (w r)) atTop (𝓝 0))
    (hdecomp : ∀ r, w r = ‖w r‖ • wHat + ρ r)
    (hρ : Tendsto ρ atTop (𝓝 ρHat)) :
    ∃ c ∈ Convex.probSimplex (Fin N),
      (∀ i : Fin N, ⟪wHat, x i⟫_ℝ ≠ minMargin x wHat → c i = 0) ∧
      Tendsto (fun r ↦ (‖w r‖ / ∑ s ∈ Finset.range r, η s) • wHat) atTop
        (𝓝 (generalBeta2LimitVec x β₂ (fun i ↦ c i))) := by
  obtain ⟨c, hc_mem, hc_supp, _, hmain⟩ :=
    epoch_dichotomy_aux ℓ hnz hβ₂0 hη_pos hη_sum (e := fun _ ↦ 0) (M := 0) hε
      (fun _ ↦ by simp) (fun r ↦ by simpa using hstep r) hloss hdecomp hρ
  exact ⟨c, hc_mem, hc_supp, hmain⟩

/-- Repaired directional characterization for the general-$\beta_2$ epoch recurrence: when the
limiting epoch update is nonzero, `wHat` is positively proportional to
`generalBeta2LimitVec x β₂ c` for a simplex vector `c` supported on the minimum-margin active
set of `wHat`. -/
theorem lemma_direction_newproxy_epoch {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {β₂ : ℝ} (hβ₂0 : 0 < β₂)
    {η : ℕ → ℝ} (hη_pos : ∀ r, 0 < η r)
    (hη_sum : Tendsto (fun R ↦ ∑ r ∈ Finset.range R, η r) atTop atTop)
    {w ε ρ : ℕ → EuclideanSpace ℝ (Fin d)} {wHat ρHat : EuclideanSpace ℝ (Fin d)}
    (hε : Tendsto ε atTop (𝓝 0))
    (hstep : ∀ r, w (r + 1) - w r = -η r • (generalBeta2Update ℓ x β₂ (w r) + ε r))
    (hloss : Tendsto (fun r ↦ empLoss ℓ x (w r)) atTop (𝓝 0))
    (hdecomp : ∀ r, w r = ‖w r‖ • wHat + ρ r)
    (hρ : Tendsto ρ atTop (𝓝 ρHat))
    (hlim_ne : ∃ δLim, δLim ≠ 0 ∧
      Tendsto (fun r ↦ generalBeta2Update ℓ x β₂ (w r) + ε r) atTop (𝓝 δLim)) :
    ∃ c ∈ Convex.probSimplex (Fin N),
      PosProp wHat (generalBeta2LimitVec x β₂ (fun i ↦ c i)) ∧
      ∀ i : Fin N, ⟪wHat, x i⟫_ℝ ≠ minMargin x wHat → c i = 0 := by
  obtain ⟨c, hc_mem, hc_supp, hneg_lim, hmain⟩ :=
    epoch_dichotomy_aux ℓ hnz hβ₂0 hη_pos hη_sum (e := fun _ ↦ 0) (M := 0) hε
      (fun _ ↦ by simp) (fun r ↦ by simpa using hstep r) hloss hdecomp hρ
  obtain ⟨δLim, hδ_ne, hδ_lim⟩ := hlim_ne
  have hL_eq : generalBeta2LimitVec x β₂ (fun i ↦ c i) = -δLim :=
    tendsto_nhds_unique hneg_lim hδ_lim.neg
  have hL_ne : generalBeta2LimitVec x β₂ (fun i ↦ c i) ≠ 0 := by
    rw [hL_eq]; exact neg_ne_zero.mpr hδ_ne
  exact ⟨c, hc_mem, posProp_of_dichotomy hη_pos hL_ne hmain, hc_supp⟩

/-! ### Actual `Inc-Adam` ($\beta_1 = 0$) Characterizations -/

private theorem euclid_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have h1 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b :=
    abs_sub_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg b], by linarith [Real.sqrt_nonneg a]⟩
  have h2 : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)), ← abs_mul,
      show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
        Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [← Real.sqrt_sq (abs_nonneg _)]
  exact Real.sqrt_le_sqrt
    (by rw [sq]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq h2)

private theorem abs_div_sub_div_le_of_half {a b a' b' : ℝ} (hb : 0 < b)
    (hdiff : |b' - b| ≤ b / 2) :
    |a' / b' - a / b| ≤ 2 * (|a' - a| / b + |a / b| * (|b' - b| / b)) := by
  have hb'_ge : b / 2 ≤ b' := by linarith [(abs_le.mp hdiff).1]
  have hb'_pos : 0 < b' := by linarith
  rw [show a' / b' - a / b = ((a' - a) - (a / b) * (b' - b)) / b' by
    field_simp [hb.ne', hb'_pos.ne']; ring, abs_div, abs_of_pos hb'_pos]
  exact ((div_le_div_of_nonneg_right ((abs_sub _ _).trans (by rw [abs_mul])) hb'_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) hb'_ge)).trans_eq (by ring)

private theorem incAdam_epoch_telescope {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    incAdamW ℓ x η 0 β₂ w₀ ((r + 1) * N) - incAdamW ℓ x η 0 β₂ w₀ (r * N) =
      -∑ s : Fin N, η (r * N + s.val) •
        entryDivSqrt (incAdamM ℓ x η 0 β₂ w₀ (r * N + s.val))
          (incAdamV ℓ x η 0 β₂ w₀ (r * N + s.val)) := by
  have h : ∀ n : ℕ, incAdamW ℓ x η 0 β₂ w₀ (r * N + n) - incAdamW ℓ x η 0 β₂ w₀ (r * N) =
      -∑ s ∈ Finset.range n, η (r * N + s) •
        entryDivSqrt (incAdamM ℓ x η 0 β₂ w₀ (r * N + s))
          (incAdamV ℓ x η 0 β₂ w₀ (r * N + s)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, incAdamW_succ, Finset.sum_range_succ, neg_add, sub_right_comm, ih,
        sub_eq_add_neg]
  rw [add_mul, one_mul, h N]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun s ↦ η (r * N + s) •
    entryDivSqrt (incAdamM ℓ x η 0 β₂ w₀ (r * N + s))
      (incAdamV ℓ x η 0 β₂ w₀ (r * N + s))) N).symm

private theorem incAdam_zero_epoch_reduction {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η)
    {β₂ : ℝ} (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (ε e : ℕ → EuclideanSpace ℝ (Fin d)) (M : ℝ),
      (∀ r : ℕ, 0 < incAdamConst N 0 β₂ * η (r * N)) ∧
      Tendsto (fun R : ℕ ↦ ∑ r ∈ Finset.range R, incAdamConst N 0 β₂ * η (r * N)) atTop atTop ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ R : ℕ, ‖∑ r ∈ Finset.range R, e r‖ ≤ M) ∧
      ∀ r : ℕ,
        incAdamW ℓ x η 0 β₂ w₀ ((r + 1) * N) - incAdamW ℓ x η 0 β₂ w₀ (r * N) =
          -(incAdamConst N 0 β₂ * η (r * N)) •
            (generalBeta2Update ℓ x β₂ (incAdamW ℓ x η 0 β₂ w₀ (r * N)) + ε r) + e r := by
  have hC_pos : 0 < incAdamConst N 0 β₂ := incAdamConst_zero_pos hβ₂0.le hβ₂1
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₂N : 0 < 1 - β₂ ^ N := sub_pos.mpr (pow_lt_one₀ hβ₂0.le hβ₂1 (NeZero.ne N))
  obtain ⟨t₁, c₂, c₂', hc₂, hc₂', hmom⟩ :=
    lemma_approx_momentums ℓ hnz hη le_rfl hβ₂0.le hβ₂0 hβ₂1
  have hη' := hη
  rw [isAdmissibleLR_def] at hη'
  obtain ⟨hη_pos, hη_anti, _, hη_zero, _⟩ := hη'
  set C := incAdamConst N 0 β₂
  set w := incAdamW ℓ x η 0 β₂ w₀
  set m := incAdamM ℓ x η 0 β₂ w₀
  set v := incAdamV ℓ x η 0 β₂ w₀
  let p : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun s u ↦ entryDivSqrt (incAdamApproxM ℓ x 0 s u) (incAdamApproxV ℓ x β₂ s u)
  have hM_eq : ∀ (s : Fin N) (u : EuclideanSpace ℝ (Fin d)) (k : Fin d),
      incAdamApproxM ℓ x 0 s u k = sampleGrad ℓ x s u k := fun s u k ↦ by
    rw [incAdamApproxM_apply, zero_pow (NeZero.ne N), sub_zero, div_one, one_mul,
      Finset.sum_eq_single s
        (fun j _ hjs ↦ by
          rw [zero_pow (mt (cyclicDiff_eq_zero_iff_eq s j).mp hjs.symm), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ s) h),
      cyclicDiff_self, pow_zero, one_mul]
  have hp_coord : ∀ (s : Fin N) (u : EuclideanSpace ℝ (Fin d)) (k : Fin d),
      p s u k = C * (sampleGrad ℓ x s u k /
        Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff s j * (sampleGrad ℓ x j u k) ^ 2)) :=
    fun s u k ↦ by
      dsimp only [p, C]
      rw [entryDivSqrt_apply, hM_eq s u k, incAdamApproxV_apply, incAdamConst_def,
        zero_pow (NeZero.ne N), sub_zero, div_one, one_mul,
        Real.sqrt_mul (div_pos h1β₂ h1β₂N).le, Real.sqrt_div h1β₂.le, Real.sqrt_div h1β₂N.le]
      field_simp [(Real.sqrt_pos.mpr h1β₂).ne', (Real.sqrt_pos.mpr h1β₂N).ne']
  have hp_abs : ∀ (s : Fin N) (u : EuclideanSpace ℝ (Fin d)) (k : Fin d), |p s u k| ≤ C :=
    fun s u k ↦ by
      rw [hp_coord s u k, abs_mul, abs_of_pos hC_pos]
      have hden_ge : |sampleGrad ℓ x s u k| ≤
          Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff s j * (sampleGrad ℓ x j u k) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        simpa [cyclicDiff_self] using Finset.single_le_sum
          (f := fun j : Fin N ↦ β₂ ^ cyclicDiff s j * (sampleGrad ℓ x j u k) ^ 2)
          (fun j _ ↦ mul_nonneg (pow_nonneg hβ₂0.le _) (sq_nonneg _)) (Finset.mem_univ s)
      have hsg_pos : 0 < |sampleGrad ℓ x s u k| := by
        rw [abs_pos, sampleGrad_apply]
        exact mul_ne_zero (ℓ.deriv_neg _).ne ((hasNonzeroCoords_iff x).mp hnz s k)
      have hden_pos := hsg_pos.trans_le hden_ge
      have hdiv_le : |sampleGrad ℓ x s u k /
          Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff s j * (sampleGrad ℓ x j u k) ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
        exact hden_ge
      exact (mul_le_mul_of_nonneg_left hdiv_le hC_pos.le).trans_eq (mul_one _)
  have hp_norm : ∀ (s : Fin N) (u : EuclideanSpace ℝ (Fin d)), ‖p s u‖ ≤ Real.sqrt d * C :=
    fun s u ↦ (norm_le_sqrt_mul_lInfNorm (p s u)).trans <|
      mul_le_mul_of_nonneg_left ((lInfNorm_le_iff hC_pos.le).mpr (hp_abs s u))
        (Real.sqrt_nonneg _)
  let δ : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun r s ↦
    entryDivSqrt (m (r * N + s.val)) (v (r * N + s.val)) - p s (w (r * N))
  let ε : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦
    C⁻¹ • ∑ s : Fin N, (η (r * N + s.val) / η (r * N)) • δ r s
  let e : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦
    ∑ s : Fin N, (η (r * N) - η (r * N + s.val)) • p s (w (r * N))
  let M : ℝ := Real.sqrt d * C * (N : ℝ) * η 0
  refine ⟨ε, e, M, fun r ↦ mul_pos hC_pos (hη_pos (r * N)), ?_, ?_, ?_, ?_⟩
  · exact ((tendsto_sum_epoch_lr_atTop (N := N) hη).const_mul_atTop hC_pos).congr fun R ↦ by
      rw [Finset.mul_sum]
  · set α := adamUpdateBoundConst 0 β₂
    set D := l1DataRadius x
    set K := α * (N : ℝ) * D
    set c_b := Real.sqrt (((1 - β₂) / (1 - β₂ ^ N)) * β₂ ^ N)
    have hα_pos : 0 < α := adamUpdateBoundConst_pos le_rfl (by simpa using hβ₂0) hβ₂1
    have hD_nn : 0 ≤ D := (lOneNorm_nonneg _).trans (lOneNorm_le_l1DataRadius x ⟨0, NeZero.pos N⟩)
    have hK_nn : 0 ≤ K := by positivity
    have hcb_pos : 0 < c_b := Real.sqrt_pos.mpr (mul_pos (div_pos h1β₂ h1β₂N) (pow_pos hβ₂0 N))
    let Em : ℕ → ℝ := fun r ↦
      Real.exp (K * η (r * N)) * c₂ * η (r * N) + (Real.exp (K * η (r * N)) - 1)
    let Ev : ℕ → ℝ := fun r ↦
      3 * (1 - β₂) * Real.exp (2 * K * η (r * N)) * c₂' * η (r * N) +
        3 * (Real.exp (2 * K * η (r * N)) - 1) + β₂ ^ (r * N + 1)
    let B : ℕ → ℝ := fun r ↦ 2 * (Em r / c_b + C * (Real.sqrt (Ev r) / c_b))
    have hmul_top : Tendsto (fun r : ℕ ↦ r * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by have := NeZero.pos N; nlinarith⟩
    have hηr_lim : Tendsto (fun r : ℕ ↦ η (r * N)) atTop (𝓝 0) := hη_zero.comp hmul_top
    have hexpK : Tendsto (fun r : ℕ ↦ Real.exp (K * η (r * N))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
        (by simpa using hηr_lim.const_mul K : Tendsto (fun r ↦ K * η (r * N)) atTop (𝓝 0))
    have hexp2K : Tendsto (fun r : ℕ ↦ Real.exp (2 * K * η (r * N))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
        (by simpa using hηr_lim.const_mul (2 * K) :
          Tendsto (fun r ↦ 2 * K * η (r * N)) atTop (𝓝 0))
    have hEm_lim : Tendsto Em atTop (𝓝 0) := by
      dsimp only [Em]
      simpa using ((hexpK.mul_const c₂).mul hηr_lim).add
        (hexpK.sub (tendsto_const_nhds (x := (1 : ℝ))))
    have hEv_lim : Tendsto Ev atTop (𝓝 0) := by
      dsimp only [Ev]
      simpa using ((((hexp2K.const_mul (3 * (1 - β₂))).mul_const c₂').mul hηr_lim).add
        ((hexp2K.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 3)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ₂0.le hβ₂1).comp
          ((tendsto_add_atTop_nat 1).comp hmul_top))
    have hsqEv_lim : Tendsto (fun r ↦ Real.sqrt (Ev r) / c_b) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hEv_lim).div_const c_b
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      dsimp only [B]
      simpa using ((hEm_lim.div_const c_b).add (hsqEv_lim.const_mul C)).const_mul 2
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
      (hsqEv_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine squeeze_zero_norm' ?_
      (by simpa using hB_lim.const_mul (Real.sqrt d * (C⁻¹ * (N : ℝ))))
    filter_upwards [eventually_ge_atTop (max (t₁ + 1) R₂)] with r hr
    have hηr0 : 0 < η (r * N) := hη_pos (r * N)
    have hEm_nn : 0 ≤ Em r := by
      have h1 : 0 ≤ Real.exp (K * η (r * N)) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by positivity))
      dsimp only [Em]; positivity
    have hEv_nn : 0 ≤ Ev r := by
      have h1 : 0 ≤ Real.exp (2 * K * η (r * N)) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by positivity))
      dsimp only [Ev]; positivity
    have hB_nn : 0 ≤ B r := by dsimp only [B]; positivity
    refine (norm_le_sqrt_mul_lInfNorm (ε r)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [lInfNorm_le_iff (by positivity)]
    intro k
    have hδ_le : ∀ s : Fin N, |δ r s k| ≤ B r := fun s ↦ by
      set t := r * N + s.val
      set w_r := w (r * N)
      obtain ⟨hm_b, hv_b⟩ := hmom w₀ r s k (by
        have := le_trans (le_max_left _ _) hr
        have := NeZero.pos N
        nlinarith)
      set M_0 := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ |sampleGrad ℓ x j w_r k|)
      have hsg_ne : sampleGrad ℓ x s w_r k ≠ 0 := by
        rw [sampleGrad_apply]
        exact mul_ne_zero (ℓ.deriv_neg _).ne ((hasNonzeroCoords_iff x).mp hnz s k)
      have hM0_pos : 0 < M_0 :=
        lt_of_lt_of_le (abs_pos.mpr hsg_ne)
          (Finset.le_sup' (f := fun j : Fin N ↦ |sampleGrad ℓ x j w_r k|) (Finset.mem_univ s))
      set a := incAdamApproxM ℓ x 0 s w_r k
      set b := Real.sqrt (incAdamApproxV ℓ x β₂ s w_r k)
      have hcbM : c_b * M_0 ≤ b := by
        rw [← le_div_iff₀' hcb_pos]
        refine Finset.sup'_le _ _ fun j _ ↦ (le_div_iff₀' hcb_pos).mpr ?_
        rw [show c_b * |sampleGrad ℓ x j w_r k| =
          Real.sqrt (((1 - β₂) / (1 - β₂ ^ N)) * β₂ ^ N * (sampleGrad ℓ x j w_r k) ^ 2) by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]]
        refine Real.sqrt_le_sqrt ?_
        rw [incAdamApproxV_apply, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hβ₂0.le hβ₂1.le (cyclicDiff_lt s j).le) (sq_nonneg _)).trans
          (Finset.single_le_sum (f := fun i : Fin N ↦ β₂ ^ cyclicDiff s i *
            (sampleGrad ℓ x i w_r k) ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j)))
          (div_pos h1β₂ h1β₂N).le
      have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos hcb_pos hM0_pos) hcbM
      have hη_le : η t ≤ η (r * N) := hη_anti (Nat.le_add_right _ _)
      have hεm_le : (1 - (0 : ℝ)) * Real.exp (K * η (r * N)) * c₂ * η t +
          (Real.exp (K * η (r * N)) - 1) + (0 : ℝ) ^ (t + 1) ≤ Em r := by
        rw [sub_zero, one_mul, zero_pow (Nat.succ_ne_zero t), add_zero]
        have h1 := mul_le_mul_of_nonneg_left hη_le (by positivity :
          0 ≤ Real.exp (K * η (r * N)) * c₂)
        dsimp only [Em]; linarith
      have hεv_le : 3 * (1 - β₂) * Real.exp (2 * K * η (r * N)) * c₂' * η t +
          3 * (Real.exp (2 * K * η (r * N)) - 1) + β₂ ^ (t + 1) ≤ Ev r := by
        have h1 := mul_le_mul_of_nonneg_left hη_le (by positivity :
          0 ≤ 3 * (1 - β₂) * Real.exp (2 * K * η (r * N)) * c₂')
        have h2 : β₂ ^ (t + 1) ≤ β₂ ^ (r * N + 1) :=
          pow_le_pow_of_le_one hβ₂0.le hβ₂1.le (by dsimp only [t]; omega)
        dsimp only [Ev]; linarith
      have hm_div : |m t k - a| / b ≤ Em r / c_b := by
        dsimp only at hm_b
        exact (div_le_div₀ (mul_nonneg hEm_nn hM0_pos.le)
          (hm_b.trans (mul_le_mul_of_nonneg_right hεm_le hM0_pos.le))
          (mul_pos hcb_pos hM0_pos) hcbM).trans_eq (mul_div_mul_right _ _ hM0_pos.ne')
      have hv_div : |Real.sqrt (v t k) - b| / b ≤ Real.sqrt (Ev r) / c_b := by
        dsimp only at hv_b
        rw [show 2 * α * (N : ℝ) * D * η (r * N) = 2 * K * η (r * N) by dsimp only [K]; ring]
          at hv_b
        have hM20_le : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦
            |sampleGrad ℓ x j w_r k| ^ 2) ≤ M_0 ^ 2 := Finset.sup'_le _ _ fun j _ ↦
          pow_le_pow_left₀ (abs_nonneg _)
            (Finset.le_sup' (f := fun i : Fin N ↦ |sampleGrad ℓ x i w_r k|) (Finset.mem_univ j)) 2
        have h1 : |Real.sqrt (v t k) - b| ≤ Real.sqrt (Ev r) * M_0 :=
          (abs_sqrt_sub_sqrt_le (incAdamV_pos ℓ hnz η hβ₂0.le hβ₂1 w₀ t k).le (by
            rw [incAdamApproxV_apply]
            exact mul_nonneg (div_pos h1β₂ h1β₂N).le
              (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans <|
            (Real.sqrt_le_sqrt (hv_b.trans (mul_le_mul hεv_le hM20_le
              ((sq_nonneg _).trans (Finset.le_sup' (f := fun j : Fin N ↦
                |sampleGrad ℓ x j w_r k| ^ 2) (Finset.mem_univ s))) hEv_nn))).trans_eq
              (by rw [Real.sqrt_mul hEv_nn, Real.sqrt_sq hM0_pos.le])
        exact (div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) hM0_pos.le) h1
          (mul_pos hcb_pos hM0_pos) hcbM).trans_eq (mul_div_mul_right _ _ hM0_pos.ne')
      have hδ_eq : δ r s k = m t k / Real.sqrt (v t k) - a / b := by
        dsimp only [δ, p, a, b, t, w_r]
        rw [PiLp.sub_apply, entryDivSqrt_apply, entryDivSqrt_apply]
      rw [hδ_eq]
      have h1 := abs_div_sub_div_le_of_half (a := a) (a' := m t k) hb_pos
        (((div_le_iff₀ hb_pos).mp hv_div).trans
          ((mul_le_mul_of_nonneg_right
            (hR₂ r (le_trans (le_max_right _ _) hr)) hb_pos.le).trans_eq (by ring)))
      have hab_le : |a / b| ≤ C := by
        simpa only [p, entryDivSqrt_apply, a, b] using hp_abs s w_r k
      have h2 : |a / b| * (|Real.sqrt (v t k) - b| / b) ≤ C * (Real.sqrt (Ev r) / c_b) :=
        mul_le_mul hab_le hv_div (by positivity) hC_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hm_div h2) zero_le_two)
    dsimp only [ε]
    rw [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, abs_mul,
      abs_of_pos (inv_pos.mpr hC_pos), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hC_pos).le
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
    have hlr1 : |η (r * N + s.val) / η (r * N)| ≤ 1 := by
      rw [abs_of_pos (div_pos (hη_pos _) hηr0)]
      exact (div_le_one hηr0).mpr (hη_anti (Nat.le_add_right _ _))
    exact (mul_le_mul hlr1 (hδ_le s) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro R
    have he_norm : ∀ r : ℕ,
        ‖e r‖ ≤ (Real.sqrt d * C * (N : ℝ)) * (η (r * N) - η ((r + 1) * N)) := fun r ↦ by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ s : Fin N,
          ‖(η (r * N) - η (r * N + s.val)) • p s (w (r * N))‖ ≤
            (Real.sqrt d * C) * (η (r * N) - η ((r + 1) * N)) := fun s ↦ by
        have hsub_nn : 0 ≤ η (r * N) - η (r * N + s.val) :=
          sub_nonneg.mpr (hη_anti (Nat.le_add_right (r * N) s.val))
        have hsub_le : η (r * N) - η (r * N + s.val) ≤ η (r * N) - η ((r + 1) * N) :=
          sub_le_sub_left (hη_anti (by rw [add_mul, one_mul]; omega)) _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsub_nn]
        exact (mul_le_mul hsub_le (hp_norm s (w (r * N))) (norm_nonneg _)
          (hsub_nn.trans hsub_le)).trans_eq (mul_comm _ _)
      refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have htelescope : ∀ n : ℕ,
        ∑ r ∈ Finset.range n, (η (r * N) - η ((r + 1) * N)) = η 0 - η (n * N) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun r _ ↦ he_norm r).trans ?_
    rw [← Finset.mul_sum, htelescope R]
    have hη_le : η 0 - η (R * N) ≤ η 0 := by linarith [hη_pos (R * N)]
    have hfac_nn : 0 ≤ Real.sqrt d * C * (N : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hη_le hfac_nn
  · intro r
    ext k
    rw [incAdam_epoch_telescope, PiLp.neg_apply, euclid_sum_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, generalBeta2Update_apply]
    dsimp only [ε, e, δ, w, m, v]
    rw [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, euclid_sum_apply, neg_mul, mul_add,
      neg_add, ← neg_mul, ← neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, entryDivSqrt_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.sub_apply, entryDivSqrt_apply, PiLp.smul_apply, smul_eq_mul,
      hp_coord s (incAdamW ℓ x η 0 β₂ w₀ (r * N)) k]
    field_simp [hC_pos.ne', (hη_pos (r * N)).ne']
    ring

/-- Unconditional Stolz–Cesàro dichotomy for actual `Inc-Adam` with $\beta_1 = 0$ and
$0 < \beta_2 < 1$ under an admissible learning rate `IsAdmissibleLR η`. -/
theorem lemma_direction_newproxy_incAdam_dichotomy {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η)
    {β₂ : ℝ} (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    {w₀ wHat ρHat : EuclideanSpace ℝ (Fin d)} {ρ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hloss : Tendsto (fun r ↦ empLoss ℓ x (incAdamW ℓ x η 0 β₂ w₀ (r * N))) atTop (𝓝 0))
    (hdecomp : ∀ r,
      incAdamW ℓ x η 0 β₂ w₀ (r * N) = ‖incAdamW ℓ x η 0 β₂ w₀ (r * N)‖ • wHat + ρ r)
    (hρ : Tendsto ρ atTop (𝓝 ρHat)) :
    ∃ c ∈ Convex.probSimplex (Fin N),
      (∀ i : Fin N, ⟪wHat, x i⟫_ℝ ≠ minMargin x wHat → c i = 0) ∧
      Tendsto
        (fun r ↦ (‖incAdamW ℓ x η 0 β₂ w₀ (r * N)‖ /
          (incAdamConst N 0 β₂ * ∑ s ∈ Finset.range r, η (s * N))) • wHat)
        atTop (𝓝 (generalBeta2LimitVec x β₂ (fun i ↦ c i))) := by
  obtain ⟨ε, e, M, hη'_pos, hη'_sum, hε_lim, hE_bd, hstep⟩ :=
    incAdam_zero_epoch_reduction ℓ hnz hη hβ₂0 hβ₂1 w₀
  obtain ⟨c, hc_mem, hc_supp, _, hlim⟩ :=
    epoch_dichotomy_aux ℓ hnz hβ₂0 hη'_pos hη'_sum hε_lim hE_bd hstep hloss hdecomp hρ
  refine ⟨c, hc_mem, hc_supp, hlim.congr fun r ↦ ?_⟩
  rw [Finset.mul_sum]

/-- Directional characterization of actual `Inc-Adam` with $\beta_1 = 0$ and $0 < \beta_2 < 1$:
under an admissible learning rate, nonzero data coordinates, vanishing epoch loss,
radial-plus-convergent iterate decomposition, and a non-vanishing limiting epoch update, the
limit direction `wHat` is positively proportional to `generalBeta2LimitVec x β₂ c` for a
simplex weight vector `c` supported on the minimum-margin active set of `wHat`. -/
theorem lemma_direction_newproxy {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η)
    {β₂ : ℝ} (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    {w₀ wHat ρHat : EuclideanSpace ℝ (Fin d)} {ρ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hloss : Tendsto (fun r ↦ empLoss ℓ x (incAdamW ℓ x η 0 β₂ w₀ (r * N))) atTop (𝓝 0))
    (hdecomp : ∀ r,
      incAdamW ℓ x η 0 β₂ w₀ (r * N) = ‖incAdamW ℓ x η 0 β₂ w₀ (r * N)‖ • wHat + ρ r)
    (hρ : Tendsto ρ atTop (𝓝 ρHat))
    (hlim_ne : ∃ δLim, δLim ≠ 0 ∧
      Tendsto (fun r ↦ generalBeta2Update ℓ x β₂ (incAdamW ℓ x η 0 β₂ w₀ (r * N))) atTop
        (𝓝 δLim)) :
    ∃ c ∈ Convex.probSimplex (Fin N),
      PosProp wHat (generalBeta2LimitVec x β₂ (fun i ↦ c i)) ∧
      ∀ i : Fin N, ⟪wHat, x i⟫_ℝ ≠ minMargin x wHat → c i = 0 := by
  obtain ⟨ε, e, M, hη'_pos, hη'_sum, hε_lim, hE_bd, hstep⟩ :=
    incAdam_zero_epoch_reduction ℓ hnz hη hβ₂0 hβ₂1 w₀
  obtain ⟨c, hc_mem, hc_supp, hneg_lim, hmain⟩ :=
    epoch_dichotomy_aux ℓ hnz hβ₂0 hη'_pos hη'_sum hε_lim hE_bd hstep hloss hdecomp hρ
  obtain ⟨δLim, hδ_ne, hδ_lim⟩ := hlim_ne
  have hL_eq : generalBeta2LimitVec x β₂ (fun i ↦ c i) = -δLim :=
    tendsto_nhds_unique hneg_lim (by simpa using (hδ_lim.add hε_lim).neg)
  have hL_ne : generalBeta2LimitVec x β₂ (fun i ↦ c i) ≠ 0 := by
    rw [hL_eq]; exact neg_ne_zero.mpr hδ_ne
  exact ⟨c, hc_mem, posProp_of_dichotomy hη'_pos hL_ne hmain, hc_supp⟩

end Papers.arxiv_2510_26303
