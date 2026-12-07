module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fischer, Jobst Ziebell, "Tikhonov
   Well-Posedness and Differentiability on Asymmetrically Normed Spaces", arXiv:2504.00675 (v2),
   https://arxiv.org/abs/2504.00675v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00675.CumulantProperties
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.Basic

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Section 5, Example 2: Counterexamples ($\mathcal{K}(\mu)$ Reduction and Non-$T_1$ Topology)

Formalizes a complete counterexample to the unguarded claim at `document.tex:979` of Jan Fischer
and Jobst Ziebell, *Tikhonov Well-Posedness and Differentiability on Asymmetrically Normed Spaces*,
`arXiv:2504.00675v2`, together with a proof that $(\mathcal{L}(\mu), p_\mu)$ is not $T_1$ in
general (`document.tex:1114`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_00675.cumulantW_fenchelConj_ne_iSup_cumulantK_counterexample`: exhibits a
  real Hilbert (hence locally convex) space $X = \ell^2(\mathbb{N}, \mathbb{R})$, a Borel
  probability measure $\mu$ on $X$ that is scalarly of first order and mean zero, and a functional
  $y \in \overline{\mathcal{L}(\mu)}^*$ such that
  $\sup_{U \in \mathcal{K}(\mu)} [y(U) - V_\mu(U)] = 0$ whereas $W_\mu^*(y) = +\infty$.
- `Papers.arxiv_2504_00675.not_forall_fenchelConj_cumulantW_eq_iSup_cumulantK`: direct negation
  of the unguarded universal equality $W_\mu^*(y) = \sup_{U \in \mathcal{K}(\mu)} [y(U) - V_\mu(U)]$
  from `document.tex:979`.
- `Papers.arxiv_2504_00675.cumulantL_not_t1Space_counterexample`: proof that the asymmetric
  topology on $\mathcal{L}(\mu)$ induced by $p_\mu$ is not $T_1$ in general (`document.tex:1114`).

## Source correspondence

Corresponds to the statement discrepancy at `document.tex:979` (cf. `document.tex:953`) and the
non-$T_1$ remark at `document.tex:1114` of `arXiv:2504.00675v2`:

- When $\mu$ is supported on $v_0 = e_0$, $v_{j+1} = e_{j+1} - 2 e_j$ with weights
  $2^{-(j+1)}$ in $\ell^2(\mathbb{N}, \mathbb{R})$, the measure $\mu$ is scalarly first-order
  and mean zero by telescoping partial sums, yet the constant class $\mathbf{1}$ lies in
  $\mathcal{M}(\mu) \cap L^1(\mu) = \mathcal{L}(\mu)$ with $W_\mu(c\mathbf{1}) \le c$ for
  $c \ge 0$ (approximated in $\mu$-measure by $\phi_n(x) = \sum_{m < n} (2^{m+1}-1) x_m$). The
  functional $y(T) = 2 \int_X T\,d\mu$ belongs to $\overline{\mathcal{L}(\mu)}^*$ and vanishes
  on $\mathcal{K}(\mu)$, yielding $\sup_{U \in \mathcal{K}(\mu)} [y(U) - V_\mu(U)] = 0$ while
  $W_\mu^*(y) = +\infty$. See also
  `Papers.arxiv_2504_00675.fenchelConj_cumulantW_eq_iSup_cumulantK`
  for the sharp repair requiring $\bar{p}_\mu$-lower semicontinuity of $y$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Metric Set Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2504_00675

section Counterexample

private abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

private def ceBasis (k : ℕ) : L2Seq := lp.single 2 k (1 : ℝ)

private lemma norm_ceBasis (k : ℕ) : ‖ceBasis k‖ = 1 := by
  simp [ceBasis]

private def ceVec : ℕ → L2Seq
  | 0 => ceBasis 0
  | j + 1 => (-2 : ℝ) • ceBasis j + ceBasis (j + 1)

private lemma norm_ceVec_le (j : ℕ) : ‖ceVec j‖ ≤ 3 := by
  cases j with
  | zero =>
    rw [ceVec, norm_ceBasis]
    norm_num
  | succ j =>
    calc ‖ceVec (j + 1)‖
        = ‖(-2 : ℝ) • ceBasis j + ceBasis (j + 1)‖ := rfl
      _ ≤ ‖(-2 : ℝ) • ceBasis j‖ + ‖ceBasis (j + 1)‖ := norm_add_le _ _
      _ = ‖(-2 : ℝ)‖ * ‖ceBasis j‖ + ‖ceBasis (j + 1)‖ := by rw [norm_smul]
      _ = 3 := by rw [norm_ceBasis, norm_ceBasis, Real.norm_eq_abs]; norm_num

private def ceWeight (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

private lemma ceWeight_nonneg (j : ℕ) : 0 ≤ ceWeight j := by
  dsimp [ceWeight]; positivity

private lemma ceWeight_succ (j : ℕ) : ceWeight (j + 1) = (1 / 2 : ℝ) * ceWeight j := by
  dsimp [ceWeight]; ring

private lemma hasSum_ceWeight : HasSum ceWeight 1 := by
  have h : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) ((1 / 2 : ℝ) * 2) :=
    hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) = ceWeight := by
    ext j; dsimp [ceWeight]; ring
  rw [heq] at h
  simpa using h

private def ceMeasure {mX : MeasurableSpace L2Seq} : Measure L2Seq :=
  Measure.sum fun j : ℕ ↦ ENNReal.ofReal (ceWeight j) • Measure.dirac (ceVec j)

private lemma isProbabilityMeasure_ceMeasure {mX : MeasurableSpace L2Seq} :
    IsProbabilityMeasure (ceMeasure (mX := mX)) :=
  hasSum_ceWeight.isProbabilityMeasure_sum_dirac ceWeight_nonneg

private lemma ae_ceMeasure_iff {mX : MeasurableSpace L2Seq} [BorelSpace L2Seq]
    {p : L2Seq → Prop} :
    (∀ᵐ x ∂(ceMeasure (mX := mX)), p x) ↔ ∀ j : ℕ, p (ceVec j) := by
  simp only [ceMeasure, Measure.ae_sum_iff]
  refine forall_congr' fun j ↦ ?_
  have hne : ENNReal.ofReal (ceWeight j) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by dsimp [ceWeight]; positivity)
  rw [Measure.ae_ennreal_smul_measure_iff hne, ae_dirac_eq]
  simp

private lemma ceMeasure_integrable_strongDual {mX : MeasurableSpace L2Seq} [BorelSpace L2Seq]
    (φ : StrongDual ℝ L2Seq) : Integrable φ (ceMeasure (mX := mX)) := by
  refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    (hasSum_ceWeight.summable.mul_right (‖φ‖ * 3))
  rw [ENNReal.toReal_ofReal (ceWeight_nonneg j)]
  have hle : ‖φ (ceVec j)‖ ≤ ‖φ‖ * 3 :=
    (φ.le_opNorm (ceVec j)).trans (mul_le_mul_of_nonneg_left (norm_ceVec_le j) (norm_nonneg φ))
  exact mul_le_mul_of_nonneg_left hle (ceWeight_nonneg j)

private lemma ceMeasure_partial_sum_strongDual (φ : StrongDual ℝ L2Seq) :
    ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), ceWeight j * φ (ceVec j) =
      ceWeight N * φ (ceBasis N)
  | 0 => by simp [ceVec]
  | N + 1 => by
    rw [Finset.sum_range_succ, ceMeasure_partial_sum_strongDual φ N]
    have hmap : φ (ceVec (N + 1)) = (-2 : ℝ) * φ (ceBasis N) + φ (ceBasis (N + 1)) := by
      change φ ((-2 : ℝ) • ceBasis N + ceBasis (N + 1)) = _
      rw [φ.map_add, φ.map_smul, smul_eq_mul]
    rw [hmap, ceWeight_succ N]
    ring

private lemma ceMeasure_integral_strongDual_zero {mX : MeasurableSpace L2Seq} [BorelSpace L2Seq]
    (φ : StrongDual ℝ L2Seq) : ∫ x, φ x ∂(ceMeasure (mX := mX)) = 0 := by
  have hsumm_norm : Summable fun j : ℕ ↦ (ENNReal.ofReal (ceWeight j)).toReal * ‖φ (ceVec j)‖ := by
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
      (hasSum_ceWeight.summable.mul_right (‖φ‖ * 3))
    rw [ENNReal.toReal_ofReal (ceWeight_nonneg j)]
    exact mul_le_mul_of_nonneg_left
      ((φ.le_opNorm (ceVec j)).trans (mul_le_mul_of_nonneg_left (norm_ceVec_le j) (norm_nonneg φ)))
      (ceWeight_nonneg j)
  have hint_eq := integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top) hsumm_norm
  have hsumm : Summable fun j : ℕ ↦ ceWeight j * φ (ceVec j) := by
    refine Summable.of_norm_bounded (hasSum_ceWeight.summable.mul_right (‖φ‖ * 3)) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ceWeight_nonneg j)]
    exact mul_le_mul_of_nonneg_left
      ((φ.le_opNorm (ceVec j)).trans (mul_le_mul_of_nonneg_left (norm_ceVec_le j) (norm_nonneg φ)))
      (ceWeight_nonneg j)
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), ceWeight j * φ (ceVec j))
      atTop (𝓝 (∑' j : ℕ, ceWeight j * φ (ceVec j))) :=
    hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht_tail : Tendsto (fun N : ℕ ↦ ceWeight N * φ (ceBasis N)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ht_w : Tendsto (fun N : ℕ ↦ ceWeight N * ‖φ‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa [ceWeight] using h0.mul_const ‖φ‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_w
      (fun _ ↦ abs_nonneg _) (fun N ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [abs_mul, abs_of_nonneg (ceWeight_nonneg N), ← Real.norm_eq_abs]
    have hle : ‖φ (ceBasis N)‖ ≤ ‖φ‖ := by
      simpa [norm_ceBasis] using φ.le_opNorm (ceBasis N)
    exact mul_le_mul_of_nonneg_left hle (ceWeight_nonneg N)
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), ceWeight j * φ (ceVec j))
      atTop (𝓝 0) :=
    ht_tail.congr fun N ↦ (ceMeasure_partial_sum_strongDual φ N).symm
  have htsum_zero : ∑' j : ℕ, ceWeight j * φ (ceVec j) = 0 := tendsto_nhds_unique ht1 ht2
  rw [← htsum_zero, ceMeasure]
  refine hint_eq.trans (tsum_congr fun j ↦ ?_)
  rw [ENNReal.toReal_ofReal (ceWeight_nonneg j), smul_eq_mul]

private def cePhi (n : ℕ) : StrongDual ℝ L2Seq :=
  ∑ m ∈ Finset.range n, ((2 : ℝ) ^ (m + 1) - 1) • innerSL ℝ (ceBasis m)

private lemma cePhi_apply_ceBasis (n k : ℕ) :
    cePhi n (ceBasis k) = if k < n then (2 : ℝ) ^ (k + 1) - 1 else 0 := by
  dsimp [cePhi]
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hterm : ∀ m : ℕ, ⟪ceBasis m, ceBasis k⟫_ℝ = if k = m then (1 : ℝ) else 0 := by
    intro m
    dsimp [ceBasis]
    rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one, lp.single_apply,
      Pi.single_apply]
    by_cases h : m = k
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]

private lemma cePhi_ceVec_eq_one {n j : ℕ} (hjn : j < n) : cePhi n (ceVec j) = 1 := by
  cases j with
  | zero =>
    rw [ceVec, cePhi_apply_ceBasis]
    simp only [hjn, ↓reduceIte]
    norm_num
  | succ j =>
    change cePhi n ((-2 : ℝ) • ceBasis j + ceBasis (j + 1)) = 1
    rw [(cePhi n).map_add, (cePhi n).map_smul, smul_eq_mul, cePhi_apply_ceBasis,
      cePhi_apply_ceBasis]
    simp only [Nat.lt_of_succ_lt hjn, hjn, ↓reduceIte]
    ring

private lemma cePhi_ceVec_le_one (n j : ℕ) : cePhi n (ceVec j) ≤ 1 := by
  rcases lt_or_ge j n with hlt | hge
  · exact (cePhi_ceVec_eq_one hlt).le
  · cases j with
    | zero =>
      have hn : ¬ (0 < n) := not_lt.mpr hge
      rw [ceVec, cePhi_apply_ceBasis]
      simp only [hn, ↓reduceIte]
      norm_num
    | succ j =>
      change cePhi n ((-2 : ℝ) • ceBasis j + ceBasis (j + 1)) ≤ 1
      rw [(cePhi n).map_add, (cePhi n).map_smul, smul_eq_mul, cePhi_apply_ceBasis,
        cePhi_apply_ceBasis]
      simp only [not_lt.mpr hge, ↓reduceIte, add_zero]
      split_ifs with hj
      · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        linarith
      · norm_num

private lemma ceOne_mem_cumulantL {mX : MeasurableSpace L2Seq} [BorelSpace L2Seq]
    [IsProbabilityMeasure (ceMeasure (mX := mX))] :
    AEEqFun.const L2Seq (1 : ℝ) ∈ cumulantL (ceMeasure (mX := mX)) := by
  let U : ℕ → L2Seq →ₘ[ceMeasure (mX := mX)] ℝ :=
    fun n ↦ AEEqFun.mk (cePhi n) (cePhi n).continuous.measurable.aestronglyMeasurable
  have hU_K : ∀ n : ℕ, U n ∈ cumulantK (ceMeasure (mX := mX)) := fun n ↦ ⟨cePhi n, rfl⟩
  have hae : ∀ᵐ x ∂(ceMeasure (mX := mX)),
      Tendsto (fun n : ℕ ↦ (U n : L2Seq → ℝ) x) atTop (𝓝 ((1 : ℝ))) := by
    have hae_phi : ∀ᵐ x ∂(ceMeasure (mX := mX)),
        Tendsto (fun n : ℕ ↦ cePhi n x) atTop (𝓝 (1 : ℝ)) := by
      rw [ae_ceMeasure_iff]
      intro j
      exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun n hn ↦
        cePhi_ceVec_eq_one (Nat.lt_of_succ_le hn)
    have hall : ∀ᵐ x ∂(ceMeasure (mX := mX)),
        ∀ n : ℕ, (U n : L2Seq → ℝ) x = cePhi n x :=
      ae_all_iff.mpr fun n ↦
        AEEqFun.coeFn_mk (cePhi n) (cePhi n).continuous.measurable.aestronglyMeasurable
    filter_upwards [hae_phi, hall] with x hphi hx
    exact hphi.congr fun n ↦ (hx n).symm
  have hinm : TendstoInMeasure (ceMeasure (mX := mX)) (fun n x ↦ (U n : L2Seq → ℝ) x) atTop
      (AEEqFun.const L2Seq (1 : ℝ) : L2Seq → ℝ) :=
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (U n).aestronglyMeasurable) hae).congr'
      (Eventually.of_forall fun _ ↦ Filter.EventuallyEq.rfl)
      (AEEqFun.coeFn_const L2Seq (1 : ℝ)).symm
  have hky : Tendsto (fun n : ℕ ↦ KyFanInMeasure.ofAEEqFun (U n)) atTop
      (𝓝 (KyFanInMeasure.ofAEEqFun (AEEqFun.const L2Seq (1 : ℝ)))) :=
    KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mpr hinm
  have hM : AEEqFun.const L2Seq (1 : ℝ) ∈ cumulantM (ceMeasure (mX := mX)) :=
    isClosed_closure.mem_of_tendsto hky (Eventually.of_forall fun n ↦
      cumulantK_le_cumulantM (ceMeasure (mX := mX)) (hU_K n))
  have hint : Integrable ((AEEqFun.const L2Seq (1 : ℝ) : L2Seq →ₘ[ceMeasure (mX := mX)] ℝ) :
      L2Seq → ℝ) (ceMeasure (mX := mX)) :=
    (integrable_const (1 : ℝ)).congr (AEEqFun.coeFn_const L2Seq (1 : ℝ)).symm
  exact ⟨hM, hint⟩

private lemma cumulantW_smul_ceOne_le {mX : MeasurableSpace L2Seq} [BorelSpace L2Seq]
    [IsProbabilityMeasure (ceMeasure (mX := mX))]
    (oneL : cumulantL (ceMeasure (mX := mX)))
    (hone : oneL = ⟨AEEqFun.const L2Seq (1 : ℝ), ceOne_mem_cumulantL⟩)
    {c : ℝ} (hc : 0 ≤ c) :
    cumulantW (ceMeasure (mX := mX)) (c • oneL) ≤ (c : EReal) := by
  subst hone
  let _ : TopologicalSpace (cumulantM (ceMeasure (mX := mX))) :=
    cumulantMTopology (ceMeasure (mX := mX))
  let Un : ℕ → cumulantK (ceMeasure (mX := mX)) := fun n ↦
    ⟨c • AEEqFun.mk (cePhi n) (cePhi n).continuous.measurable.aestronglyMeasurable,
      (cumulantK (ceMeasure (mX := mX))).smul_mem c ⟨cePhi n, rfl⟩⟩
  have hUn_ae : ∀ n : ℕ,
      ((Un n : L2Seq →ₘ[ceMeasure (mX := mX)] ℝ) : L2Seq → ℝ) =ᵐ[ceMeasure (mX := mX)]
        fun x ↦ c * cePhi n x := by
    intro n
    filter_upwards [AEEqFun.coeFn_smul c (AEEqFun.mk (cePhi n)
        (cePhi n).continuous.measurable.aestronglyMeasurable),
      AEEqFun.coeFn_mk (cePhi n) (cePhi n).continuous.measurable.aestronglyMeasurable]
      with x hsmul hmk
    simp only [Un, hsmul, Pi.smul_apply, smul_eq_mul, hmk]
  have hV_le : ∀ n : ℕ, cumulantV (ceMeasure (mX := mX)) (Un n) ≤ (c : EReal) := by
    intro n
    rw [cumulantV_apply, expCumulant_congr_ae (hUn_ae n)]
    have hexp_ae_le : ∀ᵐ x ∂(ceMeasure (mX := mX)),
        Real.exp (c * cePhi n x) ≤ Real.exp c := by
      rw [ae_ceMeasure_iff]
      intro j
      exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hc (cePhi_ceVec_le_one n j))
    have hexp_int : Integrable (fun x ↦ Real.exp (c * cePhi n x)) (ceMeasure (mX := mX)) := by
      refine (integrable_const (Real.exp c)).mono'
        (Real.continuous_exp.comp
          (continuous_const.mul (cePhi n).continuous)).measurable.aestronglyMeasurable ?_
      filter_upwards [hexp_ae_le] with x hx
      rwa [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hint_le : ∫ x, Real.exp (c * cePhi n x) ∂(ceMeasure (mX := mX)) ≤ Real.exp c := by
      calc ∫ x, Real.exp (c * cePhi n x) ∂(ceMeasure (mX := mX))
          ≤ ∫ _x, Real.exp c ∂(ceMeasure (mX := mX)) :=
            integral_mono_ae hexp_int (integrable_const (Real.exp c)) hexp_ae_le
        _ = Real.exp c := by simp
    rw [expCumulant_eq_of_integrable hexp_int, EReal.coe_le_coe_iff]
    exact (Real.log_le_iff_le_exp (integral_exp_pos _ hexp_int)).mpr hint_le
  let oneL : cumulantL (ceMeasure (mX := mX)) :=
    ⟨AEEqFun.const L2Seq (1 : ℝ), ceOne_mem_cumulantL⟩
  have hUn_tend_ae : ∀ᵐ x ∂(ceMeasure (mX := mX)),
      Tendsto (fun n : ℕ ↦ ((Un n : L2Seq →ₘ[ceMeasure (mX := mX)] ℝ) : L2Seq → ℝ) x) atTop
        (𝓝 (((c • oneL : cumulantL (ceMeasure (mX := mX))) : L2Seq → ℝ) x)) := by
    have hae_phi : ∀ᵐ x ∂(ceMeasure (mX := mX)),
        Tendsto (fun n : ℕ ↦ c * cePhi n x) atTop (𝓝 (c * 1)) := by
      rw [ae_ceMeasure_iff]
      intro j
      exact tendsto_const_nhds.mul
        (tendsto_atTop_of_eventually_const (i₀ := j + 1) fun n hn ↦
          cePhi_ceVec_eq_one (Nat.lt_of_succ_le hn))
    have hall : ∀ᵐ x ∂(ceMeasure (mX := mX)),
        ∀ n : ℕ, ((Un n : L2Seq →ₘ[ceMeasure (mX := mX)] ℝ) : L2Seq → ℝ) x = c * cePhi n x :=
      ae_all_iff.mpr hUn_ae
    filter_upwards [hae_phi, hall, AEEqFun.coeFn_smul c (AEEqFun.const L2Seq (1 : ℝ)),
      AEEqFun.coeFn_const L2Seq (1 : ℝ)] with x hphi hx hsmul hconst
    have hrhs : ((c • oneL : cumulantL (ceMeasure (mX := mX))) : L2Seq → ℝ) x = c * 1 := by
      change ((c • AEEqFun.const L2Seq (1 : ℝ) :
        L2Seq →ₘ[ceMeasure (mX := mX)] ℝ) : L2Seq → ℝ) x = c * 1
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hconst, Function.const_apply]
    rw [hrhs]
    exact hphi.congr fun n ↦ (hx n).symm
  have hUn_inm : TendstoInMeasure (ceMeasure (mX := mX))
      (fun n x ↦ ((Un n : L2Seq →ₘ[ceMeasure (mX := mX)] ℝ) : L2Seq → ℝ) x) atTop
      ((c • oneL : cumulantL (ceMeasure (mX := mX))) : L2Seq → ℝ) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (Un n).1.aestronglyMeasurable) hUn_tend_ae
  have hUn_M_tend : Tendsto (fun n : ℕ ↦ toCumulantM (ceMeasure (mX := mX)) (Un n)) atTop
      (𝓝 (cumulantLToM (ceMeasure (mX := mX)) (c • oneL))) :=
    (Topology.IsInducing.induced _).tendsto_nhds_iff.mpr
      (KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mpr hUn_inm)
  have hpair_tend : Tendsto (fun n : ℕ ↦ (toCumulantM (ceMeasure (mX := mX)) (Un n), c)) atTop
      (𝓝 (cumulantLToM (ceMeasure (mX := mX)) (c • oneL), c)) :=
    hUn_M_tend.prodMk_nhds tendsto_const_nhds
  have hcl : (cumulantLToM (ceMeasure (mX := mX)) (c • oneL), c) ∈
      cumulantVEpiClosure (ceMeasure (mX := mX)) :=
    isClosed_closure.mem_of_tendsto hpair_tend
      (Eventually.of_forall fun n ↦ subset_closure ⟨(Un n).2, by
        have hsub : (⟨(toCumulantM (ceMeasure (mX := mX)) (Un n)).1, (Un n).2⟩ :
            cumulantK (ceMeasure (mX := mX))) = Un n := Subtype.ext rfl
        rw [hsub]
        exact hV_le n⟩)
  rw [cumulantW_apply]
  exact iInf₂_le c hcl

/-- **Counterexample to the unguarded reduction at `document.tex:979`**: on the real Hilbert
(hence locally convex) space $X = \ell^2(\mathbb{N}, \mathbb{R})$ with Borel probability measure
$\mu = \sum_{j=0}^\infty 2^{-(j+1)} \delta_{v_j}$ ($v_0 = e_0$, $v_{j+1} = e_{j+1} - 2e_j$),
$\mu$ is scalarly of first order and mean zero, yet for the conjugate dual functional
$y(T) = 2 \int_X T\,d\mu \in \overline{\mathcal{L}(\mu)}^*$ we have
$\sup_{U \in \mathcal{K}(\mu)} [y(U) - V_\mu(U)] = 0$ while $W_\mu^*(y) = +\infty$. -/
theorem cumulantW_fenchelConj_ne_iSup_cumulantK_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : LocallyConvexSpace ℝ X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ),
      (∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0) ∧
      ∃ y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj,
        (⨆ U : cumulantK μ, ((y (toCumulantL μ hμ_int U) : EReal) - cumulantV μ U)) = 0 ∧
        fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) y = ⊤ := by
  let mX : MeasurableSpace L2Seq := borel L2Seq
  have hmX : BorelSpace L2Seq := ⟨rfl⟩
  have hprob : IsProbabilityMeasure (ceMeasure (mX := mX)) := isProbabilityMeasure_ceMeasure
  let hμ_int : ∀ φ : StrongDual ℝ L2Seq, Integrable φ (ceMeasure (mX := mX)) :=
    ceMeasure_integrable_strongDual
  let hμ_zero : ∀ φ : StrongDual ℝ L2Seq, ∫ x, φ x ∂(ceMeasure (mX := mX)) = 0 :=
    ceMeasure_integral_strongDual_zero
  let y : AsymmetricNorm.DualCone (cumulantAsymmNorm (ceMeasure (mX := mX))).conj :=
    { toLinearMap :=
        { toFun := fun T ↦ 2 * ∫ x, (T : L2Seq → ℝ) x ∂(ceMeasure (mX := mX))
          map_add' := fun S T ↦ by
            have hae := AEEqFun.coeFn_add S.1 T.1
            have heq : (fun x ↦ ((S + T : cumulantL (ceMeasure (mX := mX))) : L2Seq → ℝ) x) =ᵐ[
                ceMeasure (mX := mX)]
                fun x ↦ (S : L2Seq → ℝ) x + (T : L2Seq → ℝ) x := hae
            rw [integral_congr_ae heq, integral_add S.2.2 T.2.2]
            ring
          map_smul' := fun c T ↦ by
            have hae := AEEqFun.coeFn_smul c T.1
            have heq : (fun x ↦ ((c • T : cumulantL (ceMeasure (mX := mX))) : L2Seq → ℝ) x) =ᵐ[
                ceMeasure (mX := mX)]
                fun x ↦ c * (T : L2Seq → ℝ) x := hae
            rw [integral_congr_ae heq, integral_const_mul, smul_eq_mul]
            simp only [RingHom.id_apply]
            ring }
      bounded' := ⟨2, by norm_num, fun T ↦ by
        rw [cumulantAsymmNorm_conj_apply]
        exact mul_le_mul_of_nonneg_left
          (integral_mono T.2.2 T.2.2.pos_part fun x ↦ le_max_left _ _) (by norm_num)⟩ }
  refine ⟨L2Seq, inferInstance, inferInstance, inferInstance, mX, hmX,
    ceMeasure (mX := mX), hprob, hμ_int, hμ_zero, y, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun U ↦ ?_
      obtain ⟨φ, hφ⟩ := U.2
      have hae : ((toCumulantL (ceMeasure (mX := mX)) hμ_int U : L2Seq →ₘ[ceMeasure] ℝ) :
          L2Seq → ℝ) =ᵐ[ceMeasure (mX := mX)] φ :=
        hφ ▸ AEEqFun.coeFn_mk φ φ.continuous.measurable.aestronglyMeasurable
      have hyU : y (toCumulantL (ceMeasure (mX := mX)) hμ_int U) = 0 := by
        change 2 * ∫ x, ((toCumulantL (ceMeasure (mX := mX)) hμ_int U :
          L2Seq →ₘ[ceMeasure] ℝ) : L2Seq → ℝ) x ∂(ceMeasure (mX := mX)) = 0
        rw [integral_congr_ae hae, hμ_zero φ, mul_zero]
      rw [hyU, EReal.coe_zero, zero_sub]
      have hV0 : (0 : EReal) ≤ cumulantV (ceMeasure (mX := mX)) U :=
        cumulantV_nonneg hμ_int hμ_zero U
      simpa using EReal.neg_le_neg_iff.mpr hV0
    · have h0 := le_iSup
        (fun U : cumulantK (ceMeasure (mX := mX)) ↦
          ((y (toCumulantL (ceMeasure (mX := mX)) hμ_int U) : EReal) -
            cumulantV (ceMeasure (mX := mX)) U)) 0
      have hy0 : y (toCumulantL (ceMeasure (mX := mX)) hμ_int 0) = 0 := by
        change y (0 : cumulantL (ceMeasure (mX := mX))) = 0
        exact y.map_zero
      rw [hy0, EReal.coe_zero, cumulantV_zero, sub_zero] at h0
      exact h0
  · rw [eq_top_iff]
    refine le_of_forall_lt fun b hb ↦ ?_
    cases b using EReal.rec with
    | bot =>
      have h0 : (0 : EReal) ≤ (y 0 : EReal) - cumulantW (ceMeasure (mX := mX)) 0 := by
        rw [y.map_zero, EReal.coe_zero, cumulantW_zero hμ_int hμ_zero, sub_zero]
      rw [fenchelConj_apply]
      exact lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (le_trans h0 (le_iSup (fun T : cumulantL (ceMeasure (mX := mX)) ↦
          ((y T : EReal) - cumulantW (ceMeasure (mX := mX)) T)) 0))
    | top => exact absurd hb (not_lt_of_ge le_top)
    | coe r =>
      let c : ℝ := max r 0 + 1
      have hc : 0 ≤ c := by dsimp [c]; linarith [le_max_right r 0]
      let oneL : cumulantL (ceMeasure (mX := mX)) :=
        ⟨AEEqFun.const L2Seq (1 : ℝ), ceOne_mem_cumulantL⟩
      have hW_le : cumulantW (ceMeasure (mX := mX)) (c • oneL) ≤ (c : EReal) :=
        cumulantW_smul_ceOne_le oneL rfl hc
      have hy_val : y (c • oneL) = 2 * c := by
        change 2 * ∫ x, ((c • oneL : cumulantL (ceMeasure (mX := mX))) : L2Seq → ℝ) x
          ∂(ceMeasure (mX := mX)) = 2 * c
        have hae : ((c • oneL : cumulantL (ceMeasure (mX := mX))) : L2Seq → ℝ) =ᵐ[
            ceMeasure (mX := mX)] fun _ ↦ c := by
          filter_upwards [AEEqFun.coeFn_smul c (AEEqFun.const L2Seq (1 : ℝ)),
            AEEqFun.coeFn_const L2Seq (1 : ℝ)] with x hsmul hconst
          change ((c • AEEqFun.const L2Seq (1 : ℝ) : L2Seq →ₘ[ceMeasure] ℝ) :
            L2Seq → ℝ) x = c
          rw [hsmul, Pi.smul_apply, smul_eq_mul, hconst, Function.const_apply, mul_one]
        rw [integral_congr_ae hae]
        simp
      have hsub_ge : (c : EReal) ≤
          ((y (c • oneL) : EReal) - cumulantW (ceMeasure (mX := mX)) (c • oneL)) := by
        have heq : (c : EReal) = ((2 * c : ℝ) : EReal) - (c : EReal) := by
          rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
        rw [heq, hy_val]
        exact EReal.sub_le_sub le_rfl hW_le
      have hlt : (r : EReal) < (c : EReal) := by
        rw [EReal.coe_lt_coe_iff]; dsimp [c]; linarith [le_max_left r 0]
      rw [fenchelConj_apply]
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt hsub_ge)
        (le_iSup (fun T : cumulantL (ceMeasure (mX := mX)) ↦
          ((y T : EReal) - cumulantW (ceMeasure (mX := mX)) T)) (c • oneL))

/-- **Refutation of the unguarded reduction at `document.tex:979`**: it does not hold in general
that $W_\mu^*(y) = \sup_{U \in \mathcal{K}(\mu)} [y(U) - V_\mu(U)]$ for all locally convex
spaces $X$, scalarly first-order mean-zero Borel probability measures $\mu$, and conjugate dual
functionals $y \in \overline{\mathcal{L}(\mu)}^*$ without an additional lower semicontinuity
hypothesis on $y$ with respect to $\bar{p}_\mu$. -/
theorem not_forall_fenchelConj_cumulantW_eq_iSup_cumulantK :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
        [ContinuousAdd X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
        [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ]
        (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ),
        (∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0) →
        ∀ y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj,
          fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) y =
            ⨆ U : cumulantK μ,
              ((y (toCumulantL μ hμ_int U) : EReal) - cumulantV μ U)) := by
  intro hall
  obtain ⟨X, _, _, _, _, _, μ, _, hμ_int, hμ_zero, y, hsup, htop⟩ :=
    cumulantW_fenchelConj_ne_iSup_cumulantK_counterexample
  have heq := hall X μ hμ_int hμ_zero y
  rw [hsup, htop] at heq
  exact EReal.top_ne_zero heq

/-- **Non-$T_1$ counterexample (`document.tex:1114`)**: the asymmetric topology on
$\mathcal{L}(\mu)$ induced by $p_\mu$ need not satisfy the $T_1$ separation axiom in general.
In the counterexample measure space above, the constant class $\mathbf{1} \in \mathcal{L}(\mu)$
is nonzero yet satisfies $p_\mu(\mathbf{1}) = 0$, so every $p_\mu$-open neighborhood of $0$
contains $\mathbf{1}$. -/
theorem cumulantL_not_t1Space_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : LocallyConvexSpace ℝ X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ),
      (∀ φ : StrongDual ℝ X, Integrable φ μ) ∧
      (∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0) ∧
      ¬ @T1Space (cumulantL μ) (cumulantAsymmNorm μ).toTopologicalSpace := by
  let mX : MeasurableSpace L2Seq := borel L2Seq
  have hmX : BorelSpace L2Seq := ⟨rfl⟩
  let _ : IsProbabilityMeasure (ceMeasure (mX := mX)) := isProbabilityMeasure_ceMeasure
  refine ⟨L2Seq, inferInstance, inferInstance, inferInstance, mX, hmX,
    ceMeasure (mX := mX), isProbabilityMeasure_ceMeasure, ceMeasure_integrable_strongDual,
    ceMeasure_integral_strongDual_zero, fun ht1 ↦ ?_⟩
  let _ : TopologicalSpace (cumulantL (ceMeasure (mX := mX))) :=
    (cumulantAsymmNorm (ceMeasure (mX := mX))).toTopologicalSpace
  let oneL : cumulantL (ceMeasure (mX := mX)) :=
    ⟨AEEqFun.const L2Seq (1 : ℝ), ceOne_mem_cumulantL⟩
  have hone_ne_zero : oneL ≠ 0 := by
    intro hzero
    have hfn : (oneL : L2Seq → ℝ) =ᵐ[ceMeasure (mX := mX)] (0 : L2Seq → ℝ) := by
      have h1 : oneL.1 = (0 : L2Seq →ₘ[ceMeasure (mX := mX)] ℝ) := congrArg Subtype.val hzero
      exact h1 ▸ AEEqFun.coeFn_zero
    have hcontra : ∀ᵐ _x ∂(ceMeasure (mX := mX)), (1 : ℝ) = 0 := by
      filter_upwards [AEEqFun.coeFn_const L2Seq (1 : ℝ), hfn,
        AEEqFun.coeFn_zero (α := L2Seq) (β := ℝ) (μ := ceMeasure (mX := mX))] with x hc hz h0
      have h1x : (oneL : L2Seq → ℝ) x = 1 := hc
      have h0x : ((0 : L2Seq →ₘ[ceMeasure (mX := mX)] ℝ) : L2Seq → ℝ) x = 0 := h0
      linarith
    have hnull : ({_x : L2Seq | ¬ ((1 : ℝ) = 0)} : Set L2Seq) = Set.univ := by
      ext _; simp
    have hmeas0 : (ceMeasure (mX := mX)) Set.univ = 0 := hnull ▸ ae_iff.mp hcontra
    simp [measure_univ] at hmeas0
  have hp_zero : cumulantAsymmNorm (ceMeasure (mX := mX)) oneL = 0 := by
    rw [cumulantAsymmNorm_apply]
    have hae : (fun x ↦ max (-(oneL : L2Seq → ℝ) x) 0) =ᵐ[ceMeasure (mX := mX)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [AEEqFun.coeFn_const L2Seq (1 : ℝ)] with x hx
      have h1x : (oneL : L2Seq → ℝ) x = 1 := hx
      rw [h1x]
      norm_num
    rw [integral_congr_ae hae, integral_zero]
  have hopen : IsOpen ({oneL}ᶜ : Set (cumulantL (ceMeasure (mX := mX)))) :=
    @isOpen_compl_singleton _ _ ht1 oneL
  have h0_mem : (0 : cumulantL (ceMeasure (mX := mX))) ∈ ({oneL}ᶜ : Set _) :=
    Set.mem_compl_singleton_iff.mpr hone_ne_zero.symm
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    ((cumulantAsymmNorm (ceMeasure (mX := mX))).isOpen_iff.mp hopen) 0 h0_mem
  have hone_ball : oneL ∈ (cumulantAsymmNorm (ceMeasure (mX := mX))).ball 0 r := by
    rw [AsymmetricNorm.mem_ball_iff, sub_zero, hp_zero]
    exact hr_pos
  exact hr_sub hone_ball rfl

end Counterexample

end Papers.arxiv_2504_00675
