module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Fredes, Jean-François Marckert, "A
   combinatorial perspective on the Kemeny constant and more", arXiv:2510.26207,
   https://arxiv.org/abs/2510.26207. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2510_26207.Defs

/-!
# Analyticity Radius, Matrix Neumann Series, and First-Passage Decomposition (`arXiv:2510.26207`)

This module develops the analyticity and resolvent machinery for finite irreducible Markov chains
from Luis Fredes and Jean-François Marckert, *A combinatorial perspective on the Kemeny constant
and more* (`Main.tex`, Sections 1.2–1.3):

1. **Markov shift for hitting laws**: expresses the shifted hitting-time probability
   $\mathbb{P}_u(\tau_v^{\ge t} = t + k)$ for arbitrary $t, k \in \mathbb{N}$ via the $t$-step
   transition matrix $\mathsf{M}^t$ and the $t = 0$ hitting distribution
   (`hittingLaw_add_apply_singleton`).
2. **Exponential tail decay and analyticity radius `> 1`**: combines uniform finite-state hitting
   contraction with submultiplicativity of survival tails to establish geometric tail bounds on
   `hittingLaw hM 0 u v`, the common convergence radius `hittingOpenRadius hM hIrr > 1` (and
   closed sub-radius `hittingClosedRadius hM hIrr ∈ (1, hittingOpenRadius hM hIrr)`), formal
   power series and complex analyticity of `hittingPgf` and `kemenySeries`, expectation integral
   representation $\mathsf{G}_{u,v}^{\ge t}(x) = \mathbb{E}_u[x^{\tau_v^{\ge t}}]$, and the
   Markov shift identity for `hittingPgf`.
3. **Neumann series on $B(0, 1)$, first-passage path decomposition, and Lemma `lem:essential`**:
   establishes invertibility and the geometric Neumann series for
   $(\mathrm{Id}_d - x\mathsf{M})^{-1}$ on $B(0, 1)$, proves the first-passage convolution
   identity for $(\mathsf{M}^k)_{u,v}$, derives
   $[(\mathrm{Id}_d - x \mathsf{M})^{-1}]_{u,v} = \mathsf{G}_{u,v}^{\ge 0}(x)
   [(\mathrm{Id}_d - x \mathsf{M})^{-1}]_{v,v}$, proves the diagonal adjugate/determinant
   quotient formula, and concludes `\label{eq:dqfd}`.
4. **Geometric stopping law $C_{\mathrm{Geo}(x)}$ on $[0, 1)$**: identifies
   $(1 - x) \mathsf{G}_{u,v}^{\ge 0}(x) \pi_v(x) / \det(\mathrm{Id}_d - x\mathsf{M})$ with the
   singleton probabilities of the chain observed at an independent geometric random time
   `geometricChainAtLaw`, proving normalization to `1` on $[0, 1)$.

## Main declarations

* `hittingLaw_add_apply_singleton`
* `exists_hittingLaw_le_pow_div`,
  `exists_radius_gt_one_hittingPgf`,
  `hittingOpenRadius`, `hittingClosedRadius`,
  `one_lt_hittingOpenRadius`, `one_lt_hittingClosedRadius`,
  `hittingClosedRadius_lt_hittingOpenRadius`,
  `summable_hittingLaw_mul_pow_hittingOpenRadius`,
  `summable_hittingLaw_mul_pow_of_abs_le_hittingOpenRadius`,
  `summable_hittingLaw_mul_pow_of_lt_hittingOpenRadius`,
  `summable_hittingLaw_mul_pow_hittingClosedRadius`
* `hasFPowerSeriesOnBall_hittingPgf`,
  `hasFPowerSeriesOnBall_hittingPgf_hittingOpenRadius`,
  `analyticOnNhd_hittingPgf`,
  `analyticOnNhd_hittingPgf_hittingOpenRadius`,
  `analyticOnNhd_hittingPgf_hittingClosedRadius`,
  `analyticOnNhd_kemenySeries`,
  `analyticOnNhd_kemenySeries_hittingOpenRadius`,
  `analyticOnNhd_kemenySeries_hittingClosedRadius`,
  `hittingPgf_eq_integral`,
  `hittingPgf_eq_integral_hittingOpenRadius`,
  `hittingPgf_shift_eq`,
  `hittingPgf_shift_eq_hittingOpenRadius`
* `summable_pow_smul_pow_complex`,
  `isUnit_one_sub_smul_complex`,
  `det_one_sub_smul_ne_zero_of_norm_lt_one`,
  `hasSum_inv_one_sub_smul_complex`,
  `inv_one_sub_smul_apply_eq_tsum`,
  `pow_apply_eq_sum_hittingLaw_mul_pow`,
  `inv_one_sub_smul_eq_hittingPgf_mul_diag`,
  `inv_one_sub_smul_diag_eq_div`,
  `hittingPgf_mul_minorDetC_div_det_eq_inv`
* `one_sub_mul_inv_one_sub_eq_geometric_sum`,
  `geometricChainAtLaw`,
  `isProbabilityMeasure_geometricChainAtLaw`,
  `geometricChainAtLaw_real_singleton`,
  `sum_one_sub_mul_hittingPgf_minorDetC_div_det_eq_one`

## Source correspondence

Corresponds to `Main.tex`, Sections 1.2–1.3 (lines 354–438):
* Expectation representation `\label{eq:qsqdd}` and analyticity radius `> 1` (Footnote 1):
  `exists_hittingLaw_le_pow_div`, `exists_radius_gt_one_hittingPgf`, `hittingOpenRadius`,
  `hittingClosedRadius`, `hasFPowerSeriesOnBall_hittingPgf`, `analyticOnNhd_hittingPgf`,
  `analyticOnNhd_kemenySeries`, `hittingPgf_eq_integral`.
* Strong Markov shift for `\label{eq:Kut}` / `\label{cor:gen}`:
  `hittingLaw_add_apply_singleton`, `hittingPgf_shift_eq`.
* Lemma `\label{lem:essential}`, and `\label{eq:dqfd}`:
  `summable_pow_smul_pow_complex`, `isUnit_one_sub_smul_complex`,
  `det_one_sub_smul_ne_zero_of_norm_lt_one`, `hasSum_inv_one_sub_smul_complex`,
  `inv_one_sub_smul_apply_eq_tsum`, `pow_apply_eq_sum_hittingLaw_mul_pow`,
  `inv_one_sub_smul_eq_hittingPgf_mul_diag`, `inv_one_sub_smul_diag_eq_div`,
  `hittingPgf_mul_minorDetC_div_det_eq_inv`.
* Section 1.3 geometric random variable identity ($C_{\mathrm{Geo}(x)}$):
  `one_sub_mul_inv_one_sub_eq_geometric_sum`, `geometricChainAtLaw`,
  `isProbabilityMeasure_geometricChainAtLaw`, `geometricChainAtLaw_real_singleton`,
  `sum_one_sub_mul_hittingPgf_minorDetC_div_det_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2510_26207

private lemma isStochasticMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (n : ℕ) :
    IsStochasticMatrix (M ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isStochasticMatrix_one
  | succ n ih => rw [pow_succ]; exact ih.mul hM

private lemma pow_apply_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (n : ℕ) (u v : V) :
    (M ^ n) u v ≤ 1 := by
  have hn := isStochasticMatrix_pow hM n
  rw [← hn.row_sum u]
  exact Finset.single_le_sum (fun w _ ↦ hn.nonneg u w) (Finset.mem_univ v)

/-! ### 1. Markov shift for hitting law -/

section HittingShift

private lemma hittingAfter_coord_eq_add_shift {V : Type*} (v : V) (t : ℕ) (ω : ℕ → V) :
    hittingAfter (fun k ω ↦ ω k) {v} t ω =
      (t : WithTop ℕ) + hittingAfter (fun k ω ↦ ω k) {v} 0 ((shift V)^[t] ω) := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rcases lt_or_ge m t with hmt | htm
  · have hL : ¬ hittingAfter (fun k ω ↦ ω k) {v} t ω ≤ WithTop.some m := by
      rw [hittingAfter_le_iff]
      rintro ⟨j, ⟨hj1, hj2⟩, -⟩
      omega
    have hR : ¬ ((t : WithTop ℕ) +
        hittingAfter (fun k ω ↦ ω k) {v} 0 ((shift V)^[t] ω) ≤ WithTop.some m) := by
      induction hittingAfter (fun k ω ↦ ω k) {v} 0 ((shift V)^[t] ω) using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        intro hk
        have hk' : t + k ≤ m := WithTop.coe_le_coe.mp hk
        omega
    exact iff_of_false hL hR
  · have hR : ((t : WithTop ℕ) +
        hittingAfter (fun k ω ↦ ω k) {v} 0 ((shift V)^[t] ω) ≤ WithTop.some m) ↔
        hittingAfter (fun k ω ↦ ω k) {v} 0 ((shift V)^[t] ω) ≤ WithTop.some (m - t) := by
      induction hittingAfter (fun k ω ↦ ω k) {v} 0 ((shift V)^[t] ω) using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        exact WithTop.coe_le_coe.trans
          ((show t + k ≤ m ↔ k ≤ m - t by omega).trans WithTop.coe_le_coe.symm)
    refine Iff.trans ?_ hR.symm
    rw [hittingAfter_le_iff, hittingAfter_le_iff]
    refine ⟨fun ⟨j, ⟨hjt, hjm⟩, hjv⟩ ↦ ⟨j - t, ⟨Nat.zero_le _, by omega⟩, ?_⟩,
      fun ⟨i, ⟨_, him⟩, hiv⟩ ↦ ⟨i + t, ⟨by omega, by omega⟩, ?_⟩⟩
    · simpa [shift_iterate_apply, Nat.sub_add_cancel hjt] using hjv
    · simpa [shift_iterate_apply] using hiv

private lemma hittingTimeGe_eq_add_shift {V : Type*} (t : ℕ) (v : V) (ω : ℕ → V) :
    hittingTimeGe t v ω = (t : WithTop ℕ) + hittingTimeGe 0 v ((shift V)^[t] ω) := by
  rw [hittingTimeGe_def, hittingTimeGe_def]
  exact hittingAfter_coord_eq_add_shift v t ω

private lemma setOf_hittingTimeGe_add_eq {V : Type*} (t k : ℕ) (v : V) :
    {ω : ℕ → V | hittingTimeGe t v ω = ((t + k : ℕ) : WithTop ℕ)} =
      (shift V)^[t] ⁻¹' {ω : ℕ → V | hittingTimeGe 0 v ω = (k : WithTop ℕ)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [hittingTimeGe_eq_add_shift]
  induction hittingTimeGe 0 v ((shift V)^[t] ω) using WithTop.recTopCoe with
  | top =>
    simp only [WithTop.add_top, Nat.cast_withTop]
    exact iff_of_false WithTop.top_ne_coe WithTop.top_ne_coe
  | coe j =>
    simp only [Nat.cast_withTop]
    rw [← WithTop.coe_add, WithTop.coe_eq_coe, WithTop.coe_eq_coe, Nat.add_left_cancel_iff]

/-- For an irreducible finite Markov chain with transition matrix `M`, shifting the hitting
threshold from `0` to `t` decomposes the hitting-time law at `t + k` over the `t`-step state
distribution `(M ^ t) u`. -/
theorem hittingLaw_add_apply_singleton {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (t k : ℕ) (u v : V) :
    (hittingLaw hM t u v).real {t + k} =
      ∑ w : V, (M ^ t) u w * (hittingLaw hM 0 w v).real {k} := by
  let κ := transitionKernel hM
  let E : Set (ℕ → V) := {ω : ℕ → V | hittingTimeGe 0 v ω = (k : WithTop ℕ)}
  have hE : MeasurableSet E :=
    (measurableSet_singleton (k : WithTop ℕ)).preimage (measurable_hittingTimeGe 0 v)
  have hpow := isStochasticMatrix_pow hM t
  have hmeas : hittingLaw hM t u v {t + k} =
      ∑ w : V, ENNReal.ofReal ((M ^ t) u w) * hittingLaw hM 0 w v {k} := by
    calc hittingLaw hM t u v {t + k}
        = markovChainLaw (Measure.dirac u) κ
            {ω : ℕ → V | hittingTimeGe t v ω = ((t + k : ℕ) : WithTop ℕ)} :=
          hittingLaw_apply_singleton hM hIrr t u v (t + k)
      _ = ((markovChainLaw (Measure.dirac u) κ).map (shift V)^[t]) E := by
          rw [Measure.map_apply (measurable_shift_iterate t) hE, setOf_hittingTimeGe_add_eq]
      _ = markovChainLaw ((κ ^ t) u) κ E := by
          rw [Measure.markovChainLaw_map_shift_iterate, Measure.dirac_bind (κ ^ t).measurable]
      _ = ∫⁻ w, κ.markovChainKernel w E ∂((κ ^ t) u) := by
          rw [Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hE κ.markovChainKernel.measurable.aemeasurable]
      _ = ∑ w : V, ((κ ^ t) u) {w} * κ.markovChainKernel w E := by
          rw [lintegral_fintype]
          exact Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
      _ = ∑ w : V, ENNReal.ofReal ((M ^ t) u w) * hittingLaw hM 0 w v {k} := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [transitionKernel_pow_apply_singleton, Kernel.markovChainKernel_apply,
            hittingLaw_apply_singleton hM hIrr 0 w v k]
  rw [measureReal_def, hmeas, ENNReal.toReal_sum fun w _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpow.nonneg u w), measureReal_def]

end HittingShift

/-! ### 2. Exponential tail decay and analyticity radius > 1 -/

section BlockDecayAux

private lemma sum_range_mul_pow_div_eq {r : ℝ} {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∑ k ∈ Finset.range (N * m), r ^ (k / m) = (m : ℝ) * ∑ j ∈ Finset.range N, r ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hconst : ∀ i ∈ Finset.range m, r ^ ((N * m + i) / m) = r ^ N := fun i hi ↦ by
      have him : i < m := Finset.mem_range.mp hi
      rw [show (N * m + i) / m = N by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left i N hm, Nat.div_eq_of_lt him,
          Nat.zero_add]]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma exists_radius_gt_one_of_block_decay {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ R : ℝ, 1 < R ∧ Summable (fun k : ℕ ↦ q ^ (k / m) * R ^ k) := by
  have htend : Tendsto (fun r : ℝ ↦ q * r ^ m) (𝓝 1) (𝓝 (q * (1 : ℝ) ^ m)) :=
    (continuous_const.mul (continuous_pow m)).continuousAt.tendsto
  have hev : ∀ᶠ r : ℝ in 𝓝 1, q * r ^ m < 1 :=
    htend.eventually (gt_mem_nhds (by simpa using hq1))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set R : ℝ := 1 + ε / 2
  have hR1 : 1 < R := by dsimp [R]; linarith
  have hR_dist : dist R 1 < ε := by
    rw [Real.dist_eq, show R - 1 = ε / 2 from by dsimp [R]; ring, abs_of_pos (half_pos hε)]
    linarith
  have hr_lt : q * R ^ m < 1 := hball hR_dist
  have hr0 : 0 ≤ q * R ^ m := mul_nonneg hq0 (pow_nonneg (by linarith) m)
  have hle_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, q ^ (k / m) * R ^ k ≤
      R ^ m * ((m : ℝ) * (1 - q * R ^ m)⁻¹) := fun N ↦ by
    have hterm_le : ∀ k : ℕ, q ^ (k / m) * R ^ k ≤ R ^ m * (q * R ^ m) ^ (k / m) := fun k ↦ by
      have hsplit : R ^ k = (R ^ m) ^ (k / m) * R ^ (k % m) := by
        conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul]
      have hmod_le : R ^ (k % m) ≤ R ^ m :=
        pow_le_pow_right₀ hR1.le (Nat.mod_lt k hm).le
      calc q ^ (k / m) * R ^ k
          = (q * R ^ m) ^ (k / m) * R ^ (k % m) := by rw [hsplit, mul_pow]; ring
        _ ≤ (q * R ^ m) ^ (k / m) * R ^ m :=
            mul_le_mul_of_nonneg_left hmod_le (pow_nonneg hr0 _)
        _ = R ^ m * (q * R ^ m) ^ (k / m) := mul_comm _ _
    have hrange_le : ∑ k ∈ Finset.range N, (q * R ^ m) ^ (k / m) ≤
        ∑ k ∈ Finset.range (N * m), (q * R ^ m) ^ (k / m) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_mul_of_pos_right N hm))
        fun _ _ _ ↦ pow_nonneg hr0 _
    have hgeom : ∑ j ∈ Finset.range N, (q * R ^ m) ^ j ≤ (1 - q * R ^ m)⁻¹ := by
      simpa only [(hasSum_geometric_of_lt_one hr0 hr_lt).tsum_eq] using
        (summable_geometric_of_lt_one hr0 hr_lt).sum_le_tsum (Finset.range N)
          fun j _ ↦ pow_nonneg hr0 j
    calc ∑ k ∈ Finset.range N, q ^ (k / m) * R ^ k
        ≤ ∑ k ∈ Finset.range N, R ^ m * (q * R ^ m) ^ (k / m) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = R ^ m * ∑ k ∈ Finset.range N, (q * R ^ m) ^ (k / m) := (Finset.mul_sum _ _ _).symm
      _ ≤ R ^ m * ∑ k ∈ Finset.range (N * m), (q * R ^ m) ^ (k / m) :=
          mul_le_mul_of_nonneg_left hrange_le (pow_nonneg (by linarith) m)
      _ = R ^ m * ((m : ℝ) * ∑ j ∈ Finset.range N, (q * R ^ m) ^ j) := by
          rw [sum_range_mul_pow_div_eq hm N]
      _ ≤ R ^ m * ((m : ℝ) * (1 - q * R ^ m)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg m))
            (pow_nonneg (by linarith) m)
  exact ⟨R, hR1, summable_of_sum_range_le
    (fun k ↦ mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)) hle_sum⟩

end BlockDecayAux

section TailAndAnalyticRadius

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- For an irreducible finite Markov chain with transition matrix `M` and any target state `v`,
there exist a positive block length `m > 0` and contraction rate `q ∈ [0, 1)` such that
`(hittingLaw hM 0 u v).real {k} ≤ q ^ (k / m)` for all starting states `u` and times `k`. -/
theorem exists_hittingLaw_le_pow_div {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (v : V) :
    ∃ m : ℕ, 0 < m ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ (u : V) (k : ℕ), (hittingLaw hM 0 u v).real {k} ≤ q ^ (k / m) := by
  let κ := transitionKernel hM
  have hirrK : κ.IsIrreducible Measure.count :=
    (isIrreducible_transitionKernel_iff hM).mpr hIrr
  have hreach : ∀ u : V, ∃ n : ℕ, 0 < (κ ^ n) u {v} := fun u ↦
    (Kernel.reaches_def u v).mp ((Kernel.isIrreducible_count_iff_forall_reaches.mp hirrK) u v)
  obtain ⟨m, hm, htail_lt⟩ :=
    κ.exists_maxHittingTail_lt_one_of_finite (measurableSet_singleton v) hreach
  have htail_ne_top : κ.maxHittingTail {v} m ≠ ⊤ := (htail_lt.trans ENNReal.one_lt_top).ne
  let q : ℝ := (κ.maxHittingTail {v} m).toReal
  have hq_nonneg : 0 ≤ q := ENNReal.toReal_nonneg
  have hq_lt : q < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal htail_ne_top ENNReal.one_ne_top).mpr htail_lt
  refine ⟨m, hm, q, hq_nonneg, hq_lt, fun u k ↦ ?_⟩
  have hsub : {ω : ℕ → V | hittingTimeGe 0 v ω = (k : WithTop ℕ)} ⊆
      {ω : ℕ → V | (((k / m) * m : ℕ) : WithTop ℕ) ≤ hittingAfter (fun j ω ↦ ω j) {v} 0 ω} := by
    intro ω hω
    change (((k / m) * m : ℕ) : WithTop ℕ) ≤ hittingAfter (fun j ω ↦ ω j) {v} 0 ω
    rw [← hittingTimeGe_def, hω]
    exact WithTop.coe_le_coe.mpr (Nat.div_mul_le_self k m)
  have hmeas_le : hittingLaw hM 0 u v {k} ≤ κ.maxHittingTail {v} m ^ (k / m) := by
    calc hittingLaw hM 0 u v {k}
        = markovChainLaw (Measure.dirac u) κ {ω | hittingTimeGe 0 v ω = (k : WithTop ℕ)} :=
          hittingLaw_apply_singleton hM hIrr 0 u v k
      _ ≤ markovChainLaw (Measure.dirac u) κ
            {ω | (((k / m) * m : ℕ) : WithTop ℕ) ≤ hittingAfter (fun j ω ↦ ω j) {v} 0 ω} :=
          measure_mono hsub
      _ ≤ κ.maxHittingTail {v} ((k / m) * m) := κ.le_maxHittingTail {v} ((k / m) * m) u
      _ ≤ κ.maxHittingTail {v} m ^ (k / m) :=
          κ.maxHittingTail_mul_le (measurableSet_singleton v) (k / m) m
  have hpow_ne_top : κ.maxHittingTail {v} m ^ (k / m) ≠ ⊤ :=
    ENNReal.pow_ne_top htail_ne_top
  rw [measureReal_def]
  calc (hittingLaw hM 0 u v {k}).toReal
      ≤ (κ.maxHittingTail {v} m ^ (k / m)).toReal := ENNReal.toReal_mono hpow_ne_top hmeas_le
    _ = q ^ (k / m) := ENNReal.toReal_pow _ _

/-- For any nonempty finite irreducible Markov chain, there exists a common radius `R > 1` such
that `∑ k, (hittingLaw hM t u v).real {k} * R ^ k` converges for all `t : ℕ` and `u v : V`. -/
theorem exists_radius_gt_one_hittingPgf [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) :
    ∃ R : ℝ, 1 < R ∧ ∀ (t : ℕ) (u v : V),
      Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * R ^ k) := by
  have hv_rad : ∀ v : V, ∃ R : ℝ, 1 < R ∧ ∀ u : V,
      Summable (fun k : ℕ ↦ (hittingLaw hM 0 u v).real {k} * R ^ k) := fun v ↦ by
    obtain ⟨m, hm, q, hq0, hq1, hbound⟩ := exists_hittingLaw_le_pow_div hM hIrr v
    obtain ⟨R, hR1, hsum⟩ := exists_radius_gt_one_of_block_decay hm hq0 hq1
    refine ⟨R, hR1, fun u ↦ hsum.of_nonneg_of_le
      (fun k ↦ mul_nonneg measureReal_nonneg (pow_nonneg (by linarith) k))
      (fun k ↦ mul_le_mul_of_nonneg_right (hbound u k) (pow_nonneg (by linarith) k))⟩
  choose Rv hRv1 hRv_sum using hv_rad
  let R : ℝ := Finset.univ.inf' Finset.univ_nonempty Rv
  have hR1 : 1 < R := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦ hRv1 v
  refine ⟨R, hR1, fun t u v ↦ ?_⟩
  have h0 : ∀ w : V, Summable (fun k : ℕ ↦ (hittingLaw hM 0 w v).real {k} * R ^ k) := fun w ↦ by
    have hle : R ≤ Rv v := Finset.inf'_le Rv (Finset.mem_univ v)
    exact (hRv_sum v w).of_nonneg_of_le
      (fun k ↦ mul_nonneg measureReal_nonneg (pow_nonneg (by linarith) k))
      (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) hle k) measureReal_nonneg)
  have hshift : Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {t + k} * R ^ (t + k)) := by
    have heq : (fun k : ℕ ↦ (hittingLaw hM t u v).real {t + k} * R ^ (t + k)) =
        fun k : ℕ ↦ R ^ t * ∑ w : V, (M ^ t) u w * ((hittingLaw hM 0 w v).real {k} * R ^ k) := by
      ext k
      rw [hittingLaw_add_apply_singleton hM hIrr t k u v, pow_add, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [heq]
    exact (summable_sum fun w _ ↦ (h0 w).mul_left ((M ^ t) u w)).mul_left (R ^ t)
  exact (summable_nat_add_iff t).mp (by simpa only [Nat.add_comm] using hshift)

/-- A common convergence radius `R > 1` for all hitting-time probability generating functions of a
finite irreducible Markov chain. -/
noncomputable def hittingOpenRadius {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] : ℝ :=
  Classical.choose (exists_radius_gt_one_hittingPgf hM hIrr)

/-- Unfolding formula for `hittingOpenRadius`. -/
theorem hittingOpenRadius_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] :
    hittingOpenRadius hM hIrr = Classical.choose (exists_radius_gt_one_hittingPgf hM hIrr) := rfl

/-- The convergence radius `hittingOpenRadius hM hIrr` is strictly greater than `1`. -/
theorem one_lt_hittingOpenRadius {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] :
    1 < hittingOpenRadius hM hIrr :=
  (Classical.choose_spec (exists_radius_gt_one_hittingPgf hM hIrr)).1

/-- At `R = hittingOpenRadius hM hIrr`, every series
`∑ k, (hittingLaw hM t u v).real {k} * R ^ k` is summable. -/
theorem summable_hittingLaw_mul_pow_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V) :
    Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * (hittingOpenRadius hM hIrr) ^ k) :=
  (Classical.choose_spec (exists_radius_gt_one_hittingPgf hM hIrr)).2 t u v

/-- A closed sub-radius `R_t = (1 + hittingOpenRadius hM hIrr) / 2` strictly between `1` and
`hittingOpenRadius hM hIrr`. -/
noncomputable def hittingClosedRadius {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] : ℝ :=
  (1 + hittingOpenRadius hM hIrr) / 2

/-- Unfolding formula for `hittingClosedRadius`. -/
theorem hittingClosedRadius_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] :
    hittingClosedRadius hM hIrr = (1 + hittingOpenRadius hM hIrr) / 2 := rfl

/-- The closed sub-radius `hittingClosedRadius hM hIrr` is strictly greater than `1`. -/
theorem one_lt_hittingClosedRadius {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] :
    1 < hittingClosedRadius hM hIrr := by
  rw [hittingClosedRadius_def]
  linarith [one_lt_hittingOpenRadius hM hIrr]

/-- The closed sub-radius `hittingClosedRadius hM hIrr` is strictly smaller than
`hittingOpenRadius hM hIrr`. -/
theorem hittingClosedRadius_lt_hittingOpenRadius {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] :
    hittingClosedRadius hM hIrr < hittingOpenRadius hM hIrr := by
  rw [hittingClosedRadius_def]
  linarith [one_lt_hittingOpenRadius hM hIrr]

/-- For every `R : ℝ` with `|R| ≤ hittingOpenRadius hM hIrr`, the weighted hitting-time series
`∑ k, (hittingLaw hM t u v).real {k} * R ^ k` is summable. -/
theorem summable_hittingLaw_mul_pow_of_abs_le_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V)
    {R : ℝ} (hR : |R| ≤ hittingOpenRadius hM hIrr) :
    Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * R ^ k) := by
  refine (summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr t u v).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg R) hR k) measureReal_nonneg

/-- For every `R : ℝ` with `0 ≤ R` and `R < hittingOpenRadius hM hIrr`, the weighted hitting-time
series `∑ k, (hittingLaw hM t u v).real {k} * R ^ k` is summable. -/
theorem summable_hittingLaw_mul_pow_of_lt_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < hittingOpenRadius hM hIrr) :
    Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * R ^ k) :=
  summable_hittingLaw_mul_pow_of_abs_le_hittingOpenRadius hM hIrr t u v
    (by rw [abs_of_nonneg hR0]; exact hR.le)

/-- At `R = hittingClosedRadius hM hIrr`, every weighted hitting-time series
`∑ k, (hittingLaw hM t u v).real {k} * R ^ k` is summable. -/
theorem summable_hittingLaw_mul_pow_hittingClosedRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V) :
    Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * (hittingClosedRadius hM hIrr) ^ k) :=
  summable_hittingLaw_mul_pow_of_lt_hittingOpenRadius hM hIrr t u v
    (zero_lt_one.trans (one_lt_hittingClosedRadius hM hIrr)).le
    (hittingClosedRadius_lt_hittingOpenRadius hM hIrr)

/-- Whenever `∑ k, (hittingLaw hM t u v).real {k} * R ^ k` converges for `R > 0`, `hittingPgf`
has its defining formal power series on the open disc of radius `R` around `0`. -/
theorem hasFPowerSeriesOnBall_hittingPgf {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {t : ℕ} {u v : V} {R : ℝ} (hR : 0 < R)
    (hsum : Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * R ^ k)) :
    HasFPowerSeriesOnBall (hittingPgf hM t u v)
      (.ofScalars ℂ fun k ↦ ((hittingLaw hM t u v).real {k} : ℂ)) 0 (ENNReal.ofReal R) := by
  rw [show hittingPgf hM t u v = Combinatorics.Analytic.complexPgf (hittingLaw hM t u v) from
    funext (hittingPgf_def hM t u v)]
  exact Combinatorics.Analytic.hasFPowerSeriesOnBall_complexPgf_of_summable hR hsum

/-- For an irreducible chain, `hittingPgf hM t u v` has its defining formal power series on the
open disc of radius `hittingOpenRadius hM hIrr` around `0`. -/
theorem hasFPowerSeriesOnBall_hittingPgf_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V) :
    HasFPowerSeriesOnBall (hittingPgf hM t u v)
      (.ofScalars ℂ fun k ↦ ((hittingLaw hM t u v).real {k} : ℂ)) 0
      (ENNReal.ofReal (hittingOpenRadius hM hIrr)) :=
  hasFPowerSeriesOnBall_hittingPgf hM (zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr))
    (summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr t u v)

/-- Whenever `∑ k, (hittingLaw hM t u v).real {k} * R ^ k` converges for `R > 0`, `hittingPgf`
is complex-analytic on `Metric.ball 0 R`. -/
theorem analyticOnNhd_hittingPgf {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {t : ℕ} {u v : V} {R : ℝ} (hR : 0 < R)
    (hsum : Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * R ^ k)) :
    AnalyticOnNhd ℂ (hittingPgf hM t u v) (Metric.ball 0 R) := by
  rw [show hittingPgf hM t u v = Combinatorics.Analytic.complexPgf (hittingLaw hM t u v) from
    funext (hittingPgf_def hM t u v)]
  exact Combinatorics.Analytic.analyticOnNhd_complexPgf_of_summable hR hsum

/-- For an irreducible chain, `hittingPgf hM t u v` is complex-analytic on
`Metric.ball 0 (hittingOpenRadius hM hIrr)`. -/
theorem analyticOnNhd_hittingPgf_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V) :
    AnalyticOnNhd ℂ (hittingPgf hM t u v) (Metric.ball 0 (hittingOpenRadius hM hIrr)) :=
  analyticOnNhd_hittingPgf hM (zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr))
    (summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr t u v)

/-- For an irreducible chain, `hittingPgf hM t u v` is complex-analytic on the closed disc
`Metric.closedBall 0 (hittingClosedRadius hM hIrr)`. -/
theorem analyticOnNhd_hittingPgf_hittingClosedRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V) :
    AnalyticOnNhd ℂ (hittingPgf hM t u v) (Metric.closedBall 0 (hittingClosedRadius hM hIrr)) :=
  (analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr t u v).mono
    (Metric.closedBall_subset_ball (hittingClosedRadius_lt_hittingOpenRadius hM hIrr))

/-- Whenever `∑ k, (hittingLaw hM t u v).real {k} * R ^ k` converges for all `v : V` and `R > 0`,
`kemenySeries hM t u` is complex-analytic on `Metric.ball 0 R`. -/
theorem analyticOnNhd_kemenySeries {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {t : ℕ} {u : V} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ v : V, Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * R ^ k)) :
    AnalyticOnNhd ℂ (kemenySeries hM t u) (Metric.ball 0 R) := by
  rw [show kemenySeries hM t u = fun x ↦ ∑ v : V, hittingPgf hM t u v x * minorDetC M v x from
    funext (kemenySeries_def hM t u)]
  exact Finset.analyticOnNhd_fun_sum Finset.univ fun v _ ↦
    (analyticOnNhd_hittingPgf hM hR (hsum v)).mul
      ((analyticOnNhd_minorDetC M v).mono (Set.subset_univ _))

/-- For an irreducible chain, `kemenySeries hM t u` is complex-analytic on
`Metric.ball 0 (hittingOpenRadius hM hIrr)`. -/
theorem analyticOnNhd_kemenySeries_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) :
    AnalyticOnNhd ℂ (kemenySeries hM t u) (Metric.ball 0 (hittingOpenRadius hM hIrr)) :=
  analyticOnNhd_kemenySeries hM (zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr))
    fun v ↦ summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr t u v

/-- For an irreducible chain, `kemenySeries hM t u` is complex-analytic on the closed disc
`Metric.closedBall 0 (hittingClosedRadius hM hIrr)`. -/
theorem analyticOnNhd_kemenySeries_hittingClosedRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) :
    AnalyticOnNhd ℂ (kemenySeries hM t u) (Metric.closedBall 0 (hittingClosedRadius hM hIrr)) :=
  (analyticOnNhd_kemenySeries_hittingOpenRadius hM hIrr t u).mono
    (Metric.closedBall_subset_ball (hittingClosedRadius_lt_hittingOpenRadius hM hIrr))

/-- Inside a disc of convergence `‖x‖ < R`, `hittingPgf hM t u v x` equals the expectation
$\mathbb{E}_u[x^{\tau_v^{\ge t}}]$ with respect to the Markov chain path law. -/
theorem hittingPgf_eq_integral {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {t : ℕ} {u v : V} {R : ℝ}
    (hsum : Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * R ^ k))
    {x : ℂ} (hx : ‖x‖ < R) :
    hittingPgf hM t u v x =
      ∫ ω, x ^ (hittingTimeGeNat t v ω)
        ∂(markovChainLaw (Measure.dirac u) (transitionKernel hM)) := by
  have hnorm_sum : Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * ‖x ^ k‖) := by
    refine hsum.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_norm, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx.le k) measureReal_nonneg
  have hint : Integrable (fun k : ℕ ↦ x ^ k) (hittingLaw hM t u v) := by
    rw [← Measure.sum_smul_dirac (hittingLaw hM t u v)]
    refine integrable_sum_dirac (fun k ↦ measure_ne_top _ {k}) ?_
    simpa only [measureReal_def] using hnorm_sum
  have hmap : (∫ ω, x ^ (hittingTimeGeNat t v ω)
      ∂(markovChainLaw (Measure.dirac u) (transitionKernel hM))) =
      ∫ k : ℕ, x ^ k ∂(hittingLaw hM t u v) := by
    rw [hittingLaw_def, integral_map (measurable_hittingTimeGeNat t v).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [hmap, integral_countable hint, hittingPgf_def, Combinatorics.Analytic.complexPgf_def]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.real_smul]

/-- For an irreducible chain and `‖x‖ < hittingOpenRadius hM hIrr`, `hittingPgf hM t u v x` equals
the expectation $\mathbb{E}_u[x^{\tau_v^{\ge t}}]$. -/
theorem hittingPgf_eq_integral_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V)
    {x : ℂ} (hx : ‖x‖ < hittingOpenRadius hM hIrr) :
    hittingPgf hM t u v x =
      ∫ ω, x ^ (hittingTimeGeNat t v ω)
        ∂(markovChainLaw (Measure.dirac u) (transitionKernel hM)) :=
  hittingPgf_eq_integral hM (summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr t u v) hx

/-- Strong Markov shift identity for `hittingPgf`: for `x ∈ Metric.ball 0 R` inside a disc of
convergence of `hittingPgf hM 0 w v`,
`hittingPgf hM t u v x = x ^ t * ∑ w : V, ((M ^ t) u w : ℂ) * hittingPgf hM 0 w v x`. -/
theorem hittingPgf_shift_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) {R : ℝ}
    (hsum : ∀ w : V, Summable (fun k : ℕ ↦ (hittingLaw hM 0 w v).real {k} * R ^ k))
    {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) R) :
    hittingPgf hM t u v x = x ^ t * ∑ w : V, ((M ^ t) u w : ℂ) * hittingPgf hM 0 w v x := by
  have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hsum0 : ∀ w : V,
      Summable (fun k : ℕ ↦ (((hittingLaw hM 0 w v).real {k} : ℝ) : ℂ) * x ^ k) := fun w ↦ by
    refine (hsum w).of_norm_bounded fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx_lt.le k) measureReal_nonneg
  have hterm : (fun k : ℕ ↦ (((hittingLaw hM t u v).real {t + k} : ℝ) : ℂ) * x ^ (t + k)) =
      fun k : ℕ ↦ ∑ w : V, (x ^ t * ((M ^ t) u w : ℂ)) *
        ((((hittingLaw hM 0 w v).real {k} : ℝ) : ℂ) * x ^ k) := by
    ext k
    rw [hittingLaw_add_apply_singleton hM hIrr t k u v]
    push_cast
    rw [pow_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  have hshift_sum : Summable (fun k : ℕ ↦
      (((hittingLaw hM t u v).real {t + k} : ℝ) : ℂ) * x ^ (t + k)) := by
    rw [hterm]
    exact summable_sum fun w _ ↦ (hsum0 w).mul_left (x ^ t * ((M ^ t) u w : ℂ))
  have hfull_sum : Summable (fun n : ℕ ↦
      (((hittingLaw hM t u v).real {n} : ℝ) : ℂ) * x ^ n) :=
    (summable_nat_add_iff t).mp (by simpa only [Nat.add_comm] using hshift_sum)
  have hsplit := hfull_sum.sum_add_tsum_nat_add t
  have hinit : ∑ i ∈ Finset.range t, (((hittingLaw hM t u v).real {i} : ℝ) : ℂ) * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [measureReal_def, hittingLaw_apply_eq_zero_of_lt hM hIrr (Finset.mem_range.mp hi) u v]
    simp
  rw [hittingPgf_def, Combinatorics.Analytic.complexPgf_def, ← hsplit, hinit, zero_add]
  simp_rw [Nat.add_comm _ t]
  rw [hterm, Summable.tsum_finsetSum fun w _ ↦ (hsum0 w).mul_left _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [tsum_mul_left, hittingPgf_def, Combinatorics.Analytic.complexPgf_def]
  ring

/-- For an irreducible chain and `x ∈ Metric.ball 0 (hittingOpenRadius hM hIrr)`,
`hittingPgf hM t u v x = x ^ t * ∑ w : V, ((M ^ t) u w : ℂ) * hittingPgf hM 0 w v x`. -/
theorem hittingPgf_shift_eq_hittingOpenRadius {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    hittingPgf hM t u v x = x ^ t * ∑ w : V, ((M ^ t) u w : ℂ) * hittingPgf hM 0 w v x :=
  hittingPgf_shift_eq hM hIrr t u v
    (fun w ↦ summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr 0 w v) hx

end TailAndAnalyticRadius

/-! ### 3. Neumann series on `B(0, 1)`, first-passage decomposition, and Lemma `lem:essential` -/

section NeumannAndFirstPassage

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma map_ofReal_pow (M : Matrix V V ℝ) (k : ℕ) :
    (M.map Complex.ofReal) ^ k = (M ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

/-- For a row-stochastic matrix `M` and `x ∈ Metric.ball (0 : ℂ) 1`, the Neumann series terms
`x ^ k • ((M.map Complex.ofReal) ^ k)` are summable in `Matrix V V ℂ`. -/
theorem summable_pow_smul_pow_complex {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun k : ℕ ↦ x ^ k • ((M.map Complex.ofReal) ^ k)) := by
  have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  refine Pi.summable.mpr fun u ↦ Pi.summable.mpr fun v ↦ ?_
  refine (summable_geometric_of_lt_one (norm_nonneg x) hx_lt).of_norm_bounded fun k ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_ofReal_pow, Matrix.map_apply, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg ((isStochasticMatrix_pow hM k).nonneg u v)]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg x) k) (pow_apply_le_one hM k u v)

/-- For a row-stochastic matrix `M` and `x ∈ Metric.ball (0 : ℂ) 1`, the resolvent matrix
`1 - x • M.map Complex.ofReal` is a unit in `Matrix V V ℂ`. -/
theorem isUnit_one_sub_smul_complex {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    IsUnit (1 - x • M.map Complex.ofReal) := by
  have hsum : Summable ((x • M.map Complex.ofReal) ^ ·) := by
    simpa only [smul_pow] using summable_pow_smul_pow_complex hM hx
  exact ⟨⟨1 - x • M.map Complex.ofReal, ∑' k : ℕ, (x • M.map Complex.ofReal) ^ k,
    hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

/-- For a row-stochastic matrix `M` and `x ∈ Metric.ball (0 : ℂ) 1`,
`(1 - x • M.map Complex.ofReal).det ≠ 0`. -/
theorem det_one_sub_smul_ne_zero_of_norm_lt_one {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    (1 - x • M.map Complex.ofReal).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_complex hM hx)).ne_zero

/-- For a row-stochastic matrix `M` and `x ∈ Metric.ball (0 : ℂ) 1`, the Neumann series
`∑' k, x ^ k • ((M.map Complex.ofReal) ^ k)` converges to `(1 - x • M.map Complex.ofReal)⁻¹`. -/
theorem hasSum_inv_one_sub_smul_complex {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ x ^ k • ((M.map Complex.ofReal) ^ k))
      (1 - x • M.map Complex.ofReal)⁻¹ := by
  have hsum : Summable ((x • M.map Complex.ofReal) ^ ·) := by
    simpa only [smul_pow] using summable_pow_smul_pow_complex hM hx
  have hinv : (1 - x • M.map Complex.ofReal)⁻¹ = ∑' k : ℕ, (x • M.map Complex.ofReal) ^ k :=
    Matrix.inv_eq_right_inv hsum.one_sub_mul_tsum_pow
  rw [hinv]
  simpa only [smul_pow] using hsum.hasSum

/-- Entrywise geometric expansion of `(1 - x • M.map Complex.ofReal)⁻¹` on
`Metric.ball (0 : ℂ) 1`. -/
theorem inv_one_sub_smul_apply_eq_tsum {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) (u v : V) :
    ((1 - x • M.map Complex.ofReal)⁻¹) u v = ∑' k : ℕ, x ^ k * ((M ^ k) u v : ℂ) := by
  have h := Pi.hasSum.mp (Pi.hasSum.mp (hasSum_inv_one_sub_smul_complex hM hx) u) v
  simpa only [Matrix.smul_apply, smul_eq_mul, map_ofReal_pow, Matrix.map_apply] using
    h.tsum_eq.symm

/-- Cramer/adjugate diagonal formula: whenever `(1 - z • M.map Complex.ofReal).det ≠ 0`,
`((1 - z • M.map Complex.ofReal)⁻¹) v v = minorDetC M v z /
(1 - z • M.map Complex.ofReal).det`. -/
theorem inv_one_sub_smul_diag_eq_div (M : Matrix V V ℝ) (v : V) {z : ℂ}
    (hz : (1 - z • M.map Complex.ofReal).det ≠ 0) :
    ((1 - z • M.map Complex.ofReal)⁻¹) v v =
      minorDetC M v z / (1 - z • M.map Complex.ofReal).det := by
  rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hz), Matrix.smul_apply, smul_eq_mul,
    adjugate_one_sub_smul_diag_complex M z v, Units.val_inv_eq_inv_val, IsUnit.unit_spec,
    div_eq_inv_mul]

section MeasurableBridge

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **First-passage path decomposition.** For an irreducible finite Markov chain with transition
matrix `M`, `(M ^ k) u v = ∑ t ∈ Finset.range (k + 1), (hittingLaw hM 0 u v).real {t} *
(M ^ (k - t)) v v`. -/
theorem pow_apply_eq_sum_hittingLaw_mul_pow {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (k : ℕ) (u v : V) :
    (M ^ k) u v = ∑ t ∈ Finset.range (k + 1),
      (hittingLaw hM 0 u v).real {t} * (M ^ (k - t)) v v := by
  let κ := transitionKernel hM
  let P := markovChainLaw (Measure.dirac u) κ
  let H : ℕ → Set (ℕ → V) := fun t ↦ {ω : ℕ → V | hittingTimeGe 0 v ω = (t : WithTop ℕ)}
  let E : ℕ → Set (ℕ → V) := fun t ↦ H t ∩ {ω : ℕ → V | ω k = v}
  have hH_meas : ∀ t : ℕ, MeasurableSet (H t) := fun t ↦
    (measurableSet_singleton (t : WithTop ℕ)).preimage (measurable_hittingTimeGe 0 v)
  have hVk_meas : MeasurableSet {ω : ℕ → V | ω k = v} :=
    (measurableSet_singleton v).preimage (measurable_pi_apply k)
  have hE_meas : ∀ t : ℕ, MeasurableSet (E t) := fun t ↦ (hH_meas t).inter hVk_meas
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) E := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    have ht1 : hittingTimeGe 0 v ω = (t₁ : WithTop ℕ) := h₁.1
    have ht2 : hittingTimeGe 0 v ω = (t₂ : WithTop ℕ) := h₂.1
    exact hne (WithTop.coe_injective (ht1.symm.trans ht2))
  have hunion : (⋃ t ∈ Finset.range (k + 1), E t) = {ω : ℕ → V | ω k = v} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, E, H]
    constructor
    · rintro ⟨_, _, _, hωk⟩; exact hωk
    · intro hωk
      have hle : hittingTimeGe 0 v ω ≤ (k : WithTop ℕ) := by
        rw [hittingTimeGe_def]
        exact hittingAfter_le_of_mem (Nat.zero_le k) (Set.mem_singleton_iff.mpr hωk)
      have hne_top : hittingTimeGe 0 v ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne_top
      exact ⟨t, Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (ht.symm ▸ hle)), ht.symm, hωk⟩
  have hstep : ∀ t ∈ Finset.range (k + 1),
      P (E t) = hittingLaw hM 0 u v {t} * ENNReal.ofReal ((M ^ (k - t)) v v) := fun t ht ↦ by
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    let A : Set (Fin (t + 1) → V) :=
      {w | (∀ i : Fin t, w i.castSucc ≠ v) ∧ w (Fin.last t) = v}
    have hA_eq : A = (⋂ i : Fin t, (fun w : Fin (t + 1) → V ↦ w i.castSucc) ⁻¹' {v}ᶜ) ∩
        ((fun w : Fin (t + 1) → V ↦ w (Fin.last t)) ⁻¹' {v}) := by ext w; simp [A]
    have hA_meas : MeasurableSet A := by
      rw [hA_eq]
      exact (MeasurableSet.iInter fun i : Fin t ↦
          (measurableSet_singleton v).compl.preimage (measurable_pi_apply i.castSucc)).inter
        ((measurableSet_singleton v).preimage (measurable_pi_apply (Fin.last t)))
    have hHA : H t = (fun (ω : ℕ → V) (i : Fin (t + 1)) ↦ ω i.1) ⁻¹' A := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, H, Fin.val_last]
      constructor
      · intro hhit
        have htop : hittingAfter (fun j ω ↦ ω j) {v} 0 ω ≠ ⊤ := by
          rw [← hittingTimeGe_def, hhit]; simp
        have hmem := hittingAfter_mem_set_of_ne_top htop
        have huntop : (hittingAfter (fun j ω ↦ ω j) {v} 0 ω).untopA = t := by
          rw [← hittingTimeGe_def, hhit]; rfl
        rw [huntop, Set.mem_singleton_iff] at hmem
        refine ⟨fun i ↦ ?_, hmem⟩
        have hlt : (i.1 : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {v} 0 ω := by
          rw [← hittingTimeGe_def, hhit]
          exact Nat.cast_lt.mpr i.isLt
        exact Set.mem_singleton_iff.not.mp (notMem_of_lt_hittingAfter hlt (Nat.zero_le _))
      · rintro ⟨havoid, hlast⟩
        refine le_antisymm ?_ ?_
        · rw [hittingTimeGe_def]
          exact hittingAfter_le_of_mem (Nat.zero_le t) (Set.mem_singleton_iff.mpr hlast)
        · by_contra! hlt
          rw [hittingTimeGe_def, Nat.cast_withTop, hittingAfter_lt_iff] at hlt
          obtain ⟨j, ⟨_, hjt⟩, hjv⟩ := hlt
          exact havoid ⟨j, hjt⟩ (Set.mem_singleton_iff.mp hjv)
    let B : Set (ℕ → V) := {z : ℕ → V | z (k - t) = v}
    have hB_meas : MeasurableSet B :=
      (measurableSet_singleton v).preimage (measurable_pi_apply (k - t))
    have hEB : E t = (shift V)^[t] ⁻¹' B ∩ H t := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply,
        Nat.sub_add_cancel htk, E, B]
      exact and_comm
    have hmap_eval : (P.restrict (H t)).map (fun ω : ℕ → V ↦ ω t) =
        P (H t) • Measure.dirac v := by
      have hae : (fun ω : ℕ → V ↦ ω t) =ᵐ[P.restrict (H t)] fun _ ↦ v :=
        ae_restrict_of_forall_mem (hH_meas t) fun ω hω ↦ by rw [hHA] at hω; exact hω.2
      rw [Measure.map_congr hae, Measure.map_const, Measure.restrict_apply_univ]
    calc P (E t)
        = (P.restrict (H t)) ((shift V)^[t] ⁻¹' B) := by
          rw [hEB, ← Measure.restrict_apply (hB_meas.preimage (measurable_shift_iterate t))]
      _ = ((P.restrict (H t)).map (shift V)^[t]) B :=
          (Measure.map_apply (measurable_shift_iterate t) hB_meas).symm
      _ = markovChainLaw ((P.restrict (H t)).map fun ω ↦ ω t) κ B := by
          rw [hHA, Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac u) κ t hA_meas]
      _ = (κ.markovChainKernel ∘ₘ (P (H t) • Measure.dirac v)) B := by
          rw [hmap_eval, Measure.markovChainLaw_eq_comp]
      _ = P (H t) * markovChainLaw (Measure.dirac v) κ B := by
          rw [Measure.bind_apply hB_meas κ.markovChainKernel.measurable.aemeasurable,
            lintegral_smul_measure, lintegral_dirac, Kernel.markovChainKernel_apply, smul_eq_mul]
      _ = hittingLaw hM 0 u v {t} * ENNReal.ofReal ((M ^ (k - t)) v v) := by
          rw [hittingLaw_apply_singleton hM hIrr 0 u v t,
            Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ (k - t)).measurable,
            transitionKernel_pow_apply_singleton]
  have hsum_enn : ENNReal.ofReal ((M ^ k) u v) =
      ∑ t ∈ Finset.range (k + 1), hittingLaw hM 0 u v {t} * ENNReal.ofReal ((M ^ (k - t)) v v) := by
    calc ENNReal.ofReal ((M ^ k) u v)
        = ((κ ^ k) u) {v} := (transitionKernel_pow_apply_singleton hM k u v).symm
      _ = P {ω : ℕ → V | ω k = v} := by
          rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ k).measurable]
      _ = P (⋃ t ∈ Finset.range (k + 1), E t) := by rw [hunion]
      _ = ∑ t ∈ Finset.range (k + 1), P (E t) :=
          measure_biUnion_finset hdisj (fun t _ ↦ hE_meas t)
      _ = ∑ t ∈ Finset.range (k + 1),
            hittingLaw hM 0 u v {t} * ENNReal.ofReal ((M ^ (k - t)) v v) :=
          Finset.sum_congr rfl hstep
  have htoReal := congrArg ENNReal.toReal hsum_enn
  rw [ENNReal.toReal_ofReal ((isStochasticMatrix_pow hM k).nonneg u v),
    ENNReal.toReal_sum fun t _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top]
    at htoReal
  refine htoReal.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [ENNReal.toReal_mul, measureReal_def,
    ENNReal.toReal_ofReal ((isStochasticMatrix_pow hM (k - t)).nonneg v v)]

/-- First-passage factorization `\label{eq:decMm1}` on `Metric.ball (0 : ℂ) 1`:
`((1 - x • M.map Complex.ofReal)⁻¹) u v = hittingPgf hM 0 u v x *
((1 - x • M.map Complex.ofReal)⁻¹) v v`. -/
theorem inv_one_sub_smul_eq_hittingPgf_mul_diag {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u v : V) {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    ((1 - x • M.map Complex.ofReal)⁻¹) u v =
      hittingPgf hM 0 u v x * ((1 - x • M.map Complex.ofReal)⁻¹) v v := by
  have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  let a : ℕ → ℂ := fun t ↦ (((hittingLaw hM 0 u v).real {t} : ℝ) : ℂ) * x ^ t
  let b : ℕ → ℂ := fun s ↦ x ^ s * ((M ^ s) v v : ℂ)
  have ha_norm : Summable (fun t : ℕ ↦ ‖a t‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg x) hx_lt).of_nonneg_of_le
      (fun t ↦ norm_nonneg (a t)) (fun t ↦ ?_)
    have hle1 : (hittingLaw hM 0 u v).real {t} ≤ 1 := by
      rw [measureReal_def]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : hittingLaw hM 0 u v {t} ≤ 1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) t) hle1
  have hb_norm : Summable (fun s : ℕ ↦ ‖b s‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg x) hx_lt).of_nonneg_of_le
      (fun s ↦ norm_nonneg (b s)) (fun s ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ((isStochasticMatrix_pow hM s).nonneg v v)]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg x) s) (pow_apply_le_one hM s v v)
  rw [inv_one_sub_smul_apply_eq_tsum hM hx u v, inv_one_sub_smul_apply_eq_tsum hM hx v v,
    hittingPgf_def, Combinatorics.Analytic.complexPgf_def]
  change (∑' k : ℕ, x ^ k * ((M ^ k) u v : ℂ)) = (∑' t : ℕ, a t) * (∑' s : ℕ, b s)
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hb_norm]
  refine tsum_congr fun k ↦ ?_
  rw [pow_apply_eq_sum_hittingLaw_mul_pow hM hIrr k u v]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hx_pow : x ^ k = x ^ t * x ^ (k - t) := by
    rw [← pow_add, Nat.add_sub_cancel' htk]
  simp only [a, b]
  rw [hx_pow]
  ring

/-- **Lemma `lem:essential`.** For every irreducible finite Markov chain with
transition matrix `M`, all `u v : V`, and `x ∈ Metric.ball (0 : ℂ) 1`,
`hittingPgf hM 0 u v x * (minorDetC M v x / (1 - x • M.map Complex.ofReal).det) =
((1 - x • M.map Complex.ofReal)⁻¹) u v`. -/
theorem hittingPgf_mul_minorDetC_div_det_eq_inv {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u v : V) {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    hittingPgf hM 0 u v x * (minorDetC M v x / (1 - x • M.map Complex.ofReal).det) =
      ((1 - x • M.map Complex.ofReal)⁻¹) u v := by
  rw [← inv_one_sub_smul_diag_eq_div M v (det_one_sub_smul_ne_zero_of_norm_lt_one hM hx),
    ← inv_one_sub_smul_eq_hittingPgf_mul_diag hM hIrr u v hx]

end MeasurableBridge

end NeumannAndFirstPassage

/-! ### 4. Geometric stopping law on `[0, 1)` -/

section GeometricStopping

private lemma measurable_eval_prod {V : Type*} [MeasurableSpace V] :
    Measurable (fun p : (ℕ → V) × ℕ ↦ p.1 p.2) := by
  intro s hs
  have heq : (fun p : (ℕ → V) × ℕ ↦ p.1 p.2) ⁻¹' s =
      ⋃ k : ℕ, ((fun ω : ℕ → V ↦ ω k) ⁻¹' s) ×ˢ {k} := by
    ext ⟨ω, k⟩
    simp [Set.mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (hs.preimage (measurable_pi_apply k)).prod (measurableSet_singleton k)

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- For `x ∈ [0, 1)`, multiplying the essential identity by `(1 - x)` yields the geometric-time
series `∑' k, ((1 - x) * x ^ k * (M ^ k) u v : ℂ)`. -/
theorem one_sub_mul_inv_one_sub_eq_geometric_sum {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u v : V) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1 - (x : ℂ)) * (hittingPgf hM 0 u v (x : ℂ) * minorDetC M v (x : ℂ) /
        (1 - (x : ℂ) • M.map Complex.ofReal).det) =
      ∑' k : ℕ, ((1 - x) * x ^ k * (M ^ k) u v : ℂ) := by
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2
  rw [← mul_div_assoc' (hittingPgf hM 0 u v (x : ℂ)),
    hittingPgf_mul_minorDetC_div_det_eq_inv hM hIrr u v hx_ball,
    inv_one_sub_smul_apply_eq_tsum hM hx_ball u v, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  ring

/-- The law of the Markov chain started at `u` and observed at an independent geometric random
time with distribution `Geo(x)` on `ℕ` (having success probability `1 - x` for `x ∈ [0, 1)`). -/
noncomputable def geometricChainAtLaw {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (u : V)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : Measure V :=
  ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
    (geometricMeasure ⟨1 - x, sub_nonneg.mpr hx.2.le, sub_le_self 1 hx.1⟩)).map
    fun p ↦ p.1 p.2

/-- Unfolding formula for `geometricChainAtLaw`. -/
theorem geometricChainAtLaw_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (u : V)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    geometricChainAtLaw hM u hx =
      ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
        (geometricMeasure ⟨1 - x, sub_nonneg.mpr hx.2.le, sub_le_self 1 hx.1⟩)).map
        fun p ↦ p.1 p.2 := rfl

/-- `geometricChainAtLaw hM u hx` is a probability measure on `V`. -/
instance isProbabilityMeasure_geometricChainAtLaw {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (u : V) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    IsProbabilityMeasure (geometricChainAtLaw hM u hx) := by
  rw [geometricChainAtLaw_def]
  infer_instance

/-- Real singleton probabilities of `geometricChainAtLaw hM u hx` equal
`∑' k, (1 - x) * x ^ k * (M ^ k) u v`. -/
theorem geometricChainAtLaw_real_singleton {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (u : V)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (v : V) :
    (geometricChainAtLaw hM u hx).real {v} = ∑' k : ℕ, (1 - x) * x ^ k * (M ^ k) u v := by
  let p : unitInterval := ⟨1 - x, sub_nonneg.mpr hx.2.le, sub_le_self 1 hx.1⟩
  have hp_ne : p ≠ 0 := fun h ↦ by
    have h0 : (p : ℝ) = 0 := congrArg Subtype.val h
    change 1 - x = 0 at h0; linarith [hx.2]
  let P := markovChainLaw (Measure.dirac u) (transitionKernel hM)
  let G := geometricMeasure p
  have hnonneg : ∀ k : ℕ, 0 ≤ (1 - x) * x ^ k * (M ^ k) u v := fun k ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) (pow_nonneg hx.1 k))
      ((isStochasticMatrix_pow hM k).nonneg u v)
  have hsum_real : Summable (fun k : ℕ ↦ (1 - x) * x ^ k * (M ^ k) u v) :=
    ((summable_geometric_of_lt_one hx.1 hx.2).mul_left (1 - x)).of_nonneg_of_le hnonneg
      fun k ↦ mul_le_of_le_one_right
        (mul_nonneg (sub_nonneg.mpr hx.2.le) (pow_nonneg hx.1 k)) (pow_apply_le_one hM k u v)
  have hmeas : geometricChainAtLaw hM u hx {v} =
      ENNReal.ofReal (∑' k : ℕ, (1 - x) * x ^ k * (M ^ k) u v) := by
    calc geometricChainAtLaw hM u hx {v}
        = (P.prod G) ((fun q : (ℕ → V) × ℕ ↦ q.1 q.2) ⁻¹' {v}) := by
          rw [geometricChainAtLaw_def,
            Measure.map_apply measurable_eval_prod (measurableSet_singleton v)]
      _ = ∫⁻ k : ℕ, P {ω : ℕ → V | ω k = v} ∂G := by
          rw [Measure.prod_apply_symm (measurable_eval_prod (measurableSet_singleton v))]
          rfl
      _ = ∑' k : ℕ, G {k} * P {ω : ℕ → V | ω k = v} := by
          rw [lintegral_countable']; refine tsum_congr fun k ↦ mul_comm _ _
      _ = ∑' k : ℕ, ENNReal.ofReal ((1 - x) * x ^ k * (M ^ k) u v) := by
          refine tsum_congr fun k ↦ ?_
          rw [geometricMeasure_singleton hp_ne k, Measure.markovChainLaw_setOf_apply_eq_comp,
            Measure.dirac_bind ((transitionKernel hM) ^ k).measurable,
            transitionKernel_pow_apply_singleton,
            ← ENNReal.ofReal_mul (geometricMeasure_nonneg p k)]
          congr 1; change ((1 - (1 - x)) ^ k * (1 - x)) * (M ^ k) u v = _; ring
      _ = ENNReal.ofReal (∑' k : ℕ, (1 - x) * x ^ k * (M ^ k) u v) :=
          (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_real).symm
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (tsum_nonneg hnonneg)]

/-- On `[0, 1)`, summing `(1 - x) * G_{u,v}^{≥ 0}(x) * π_v(x) / det(I - xM)` over `v ∈ V` equals
`1` (independent of `u`), matching `∑ v, ℙ_u(C_{Geo(x)} = v) = 1`. -/
theorem sum_one_sub_mul_hittingPgf_minorDetC_div_det_eq_one {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∑ v : V, (1 - (x : ℂ)) * (hittingPgf hM 0 u v (x : ℂ) * minorDetC M v (x : ℂ) /
        (1 - (x : ℂ) • M.map Complex.ofReal).det) = 1 := by
  have hterm : ∀ v : V, (1 - (x : ℂ)) * (hittingPgf hM 0 u v (x : ℂ) * minorDetC M v (x : ℂ) /
        (1 - (x : ℂ) • M.map Complex.ofReal).det) =
      ((geometricChainAtLaw hM u hx).real {v} : ℂ) := fun v ↦ by
    rw [one_sub_mul_inv_one_sub_eq_geometric_sum hM hIrr u v hx,
      geometricChainAtLaw_real_singleton hM u hx v, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, ← Complex.ofReal_sum]
  have huniv : ∑ v : V, (geometricChainAtLaw hM u hx).real {v} = 1 := by
    have h1 : (∑ v : V, (geometricChainAtLaw hM u hx).real {v}) =
        (geometricChainAtLaw hM u hx).real (Finset.univ : Finset V) :=
      sum_measureReal_singleton Finset.univ
    simpa only [Finset.coe_univ, probReal_univ] using h1
  rw [huniv, Complex.ofReal_one]

end GeometricStopping

end Papers.arxiv_2510_26207
