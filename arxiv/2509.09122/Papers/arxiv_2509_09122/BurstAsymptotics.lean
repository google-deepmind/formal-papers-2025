module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09122.BurstApproximation

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Burst Approximation Asymptotics, Figure 4 Divergence, and Figure 1 Witness

Formalization of the asymptotic analysis and parameter families in Section 4 (`\label{sec7}`,
Figure `\label{bound}`) of Yuntao Lu and Yunxin Zhang, *Approximation Error of the Burst
Approximation for a Stochastic Gene Expression Model* (`arXiv:2509.09122v3`), proved under
standard Lean axioms:

1. **Large-`u` convergence (`GeneExpressionRates.withMRNADecay`,
   `burst_second_moment_error_isBigO`, `tendsto_burst_second_moment_error_atTop`,
   `tendsto_burst_variance_error_atTop`)**: `O(u⁻²)` convergence rate and vanishing of the
   second-moment and protein-variance errors as `u → ∞` with all other parameters fixed.
2. **Figure 4 right-panel divergence (`figFourRightRates`,
   `figFourRightStationaryDist_isStationaryDist`, `linfty_opNorm_figFourRightRates_D₁`,
   `figFourRight_second_moment_gap_eq`, `figFourRight_variance_gap_ge`,
   `tendsto_figFourRight_variance_gap_atTop`)**: exact closed form, explicit `Ω(√N)` lower
   bound, and divergence to `+∞` of the protein variance gap as `N → ∞` despite `u / δ = 10`.
3. **Figure 1 joint non-vacuity witness (`figOneRates_isIrreducibleGenerator_D`,
   `figOneRates_burst_witness`)**: irreducibility, unique stationary distribution, error bounds,
   and strict positivity `0 < B_{0,1}` on the 3-state Figure 1 model.

## Main declarations

* `Papers.arxiv_2509_09122.GeneExpressionRates.withMRNADecay`,
  `Papers.arxiv_2509_09122.burst_second_moment_error_isBigO`,
  `Papers.arxiv_2509_09122.tendsto_burst_second_moment_error_atTop`,
  `Papers.arxiv_2509_09122.tendsto_burst_variance_error_atTop`
* `Papers.arxiv_2509_09122.figFourRightRates`,
  `Papers.arxiv_2509_09122.figFourRightStationaryDist`,
  `Papers.arxiv_2509_09122.figFourRight_second_moment_gap_eq`,
  `Papers.arxiv_2509_09122.figFourRight_variance_gap_ge`,
  `Papers.arxiv_2509_09122.tendsto_figFourRight_variance_gap_atTop`
* `Papers.arxiv_2509_09122.figOneRates_isIrreducibleGenerator_D`,
  `Papers.arxiv_2509_09122.figOneRates_burst_witness`
-/

@[expose] public section

open Asymptotics Filter Finset Topology
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2509_09122

section BurstApproximationAsymptotics

variable {S : Type*}

/-! ### Section 4: `O(u⁻²)` convergence rate as `u → ∞` -/

/-- Parameter set obtained from `R` by varying the mRNA decay rate to `u' > 0` while keeping
`a`, `b`, `v`, and `δ` fixed. -/
def GeneExpressionRates.withMRNADecay (R : GeneExpressionRates S) (u' : ℝ) (hu' : 0 < u') :
    GeneExpressionRates S where
  a := R.a
  b := R.b
  u := u'
  v := R.v
  δ := R.δ
  a_diag := R.a_diag
  a_nonneg := R.a_nonneg
  b_nonneg := R.b_nonneg
  u_pos := hu'
  v_nonneg := R.v_nonneg
  δ_pos := R.δ_pos

@[simp] lemma GeneExpressionRates.withMRNADecay_a (R : GeneExpressionRates S) (u' : ℝ)
  (hu' : 0 < u') :
    (R.withMRNADecay u' hu').a = R.a := rfl
@[simp] lemma GeneExpressionRates.withMRNADecay_b (R : GeneExpressionRates S) (u' : ℝ)
  (hu' : 0 < u') :
    (R.withMRNADecay u' hu').b = R.b := rfl
@[simp] lemma GeneExpressionRates.withMRNADecay_u (R : GeneExpressionRates S) (u' : ℝ)
  (hu' : 0 < u') :
    (R.withMRNADecay u' hu').u = u' := rfl
@[simp] lemma GeneExpressionRates.withMRNADecay_v (R : GeneExpressionRates S) (u' : ℝ)
  (hu' : 0 < u') :
    (R.withMRNADecay u' hu').v = R.v := rfl
@[simp] lemma GeneExpressionRates.withMRNADecay_δ (R : GeneExpressionRates S) (u' : ℝ)
  (hu' : 0 < u') :
    (R.withMRNADecay u' hu').δ = R.δ := rfl
@[simp] lemma GeneExpressionRates.withMRNADecay_D₁ (R : GeneExpressionRates S) (u' : ℝ)
    (hu' : 0 < u') : (R.withMRNADecay u' hu').D₁ = R.D₁ := rfl

variable [Fintype S]

private lemma norm_ones_vec_le_one : ‖(fun _ : S ↦ (1 : ℝ))‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro _; norm_num

variable [DecidableEq S]

@[simp] lemma GeneExpressionRates.withMRNADecay_D₀ (R : GeneExpressionRates S) (u' : ℝ)
    (hu' : 0 < u') : (R.withMRNADecay u' hu').D₀ = R.D₀ := rfl
@[simp] lemma GeneExpressionRates.withMRNADecay_D (R : GeneExpressionRates S) (u' : ℝ)
    (hu' : 0 < u') : (R.withMRNADecay u' hu').D = R.D := rfl
theorem isStationaryDist_withMRNADecay_iff (R : GeneExpressionRates S) (u' : ℝ)
    (hu' : 0 < u') (π : S → ℝ) :
    IsStationaryDist (R.withMRNADecay u' hu') π ↔ IsStationaryDist R π := by
  simp only [isStationaryDist_iff, GeneExpressionRates.withMRNADecay_D]

/-- **`O(u⁻²)` Convergence Rate (`main.tex`, Section 4)**: with `a, b, v, δ` fixed,
`B_{0,2}(u') - B̃₂(u') = O(u'⁻²)` as `u' → ∞`. -/
theorem burst_second_moment_error_isBigO (R : GeneExpressionRates S) {π : S → ℝ}
    (hπ : IsStationaryDist R π) :
    (fun u' : ℝ ↦ if hu' : 0 < u' then
        coarseBinomialMoment (R.withMRNADecay u' hu') π 0 2 -
          burstCoarseBinomialMoment₂ (R.withMRNADecay u' hu') π
      else 0) =O[atTop] (fun u' : ℝ ↦ u' ^ (-2 : ℤ)) := by
  set C : ℝ := R.v ^ 2 / 2 * ‖R.D₁‖ + R.v ^ 2 / R.δ * ‖R.D₁‖ ^ 2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u' hu1
  have hu' : 0 < u' := lt_of_lt_of_le zero_lt_one hu1
  have hδ : 0 < R.δ := R.δ_pos
  have huδ : 1 ≤ u' + R.δ := by linarith
  have hpow : |u' ^ (-2 : ℤ)| = (u' ^ 2)⁻¹ := by
    rw [zpow_neg, abs_of_pos (by positivity)]; norm_cast
  simp only [hu', ↓reduceDIte, Real.norm_eq_abs]
  have hb := burst_second_moment_error_bound_unconditional (R.withMRNADecay u' hu')
    ((isStationaryDist_withMRNADecay_iff R u' hu' π).mpr hπ)
  simp only [GeneExpressionRates.withMRNADecay_u, GeneExpressionRates.withMRNADecay_v,
    GeneExpressionRates.withMRNADecay_δ, GeneExpressionRates.withMRNADecay_D₁] at hb
  have hd1 : R.v ^ 2 / (2 * u' ^ 2 * (u' + R.δ)) ≤ R.v ^ 2 / (2 * u' ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg R.v) (by positivity)
      ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left huδ (by positivity)))
  have hd2 : R.v ^ 2 / (u' ^ 2 * R.δ * (u' + R.δ)) ≤ R.v ^ 2 / (u' ^ 2 * R.δ) :=
    div_le_div_of_nonneg_left (sq_nonneg R.v) (by positivity)
      ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left huδ (by positivity)))
  calc |coarseBinomialMoment (R.withMRNADecay u' hu') π 0 2 -
        burstCoarseBinomialMoment₂ (R.withMRNADecay u' hu') π|
      ≤ R.v ^ 2 / (2 * u' ^ 2 * (u' + R.δ)) * ‖R.D₁‖ +
          R.v ^ 2 / (u' ^ 2 * R.δ * (u' + R.δ)) * ‖R.D₁‖ ^ 2 := hb
    _ ≤ (R.v ^ 2 / (2 * u' ^ 2)) * ‖R.D₁‖ + (R.v ^ 2 / (u' ^ 2 * R.δ)) * ‖R.D₁‖ ^ 2 := by
        gcongr
    _ = C * |u' ^ (-2 : ℤ)| := by rw [hpow]; simp only [C]; ring

/-- Convergence `|B_{0,2}(u') - B̃₂(u')| → 0` as `u' → ∞` (`main.tex`, Section 4). -/
theorem tendsto_burst_second_moment_error_atTop (R : GeneExpressionRates S) {π : S → ℝ}
    (hπ : IsStationaryDist R π) :
    Tendsto
      (fun u' : ℝ ↦ if hu' : 0 < u' then
          |coarseBinomialMoment (R.withMRNADecay u' hu') π 0 2 -
            burstCoarseBinomialMoment₂ (R.withMRNADecay u' hu') π|
        else 0)
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun u' : ℝ ↦ u' ^ (-2 : ℤ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (by decide : 2 ≠ 0))).congr fun u' ↦ ?_
    rw [zpow_neg]; rfl
  refine (tendsto_zero_iff_norm_tendsto_zero.mp
    ((burst_second_moment_error_isBigO R hπ).trans_tendsto hzero)).congr fun u' ↦ ?_
  split_ifs <;> simp

/-- Convergence `|Var_full(u') - Var_burst(u')| → 0` as `u' → ∞` (`main.tex`, Section 4). -/
theorem tendsto_burst_variance_error_atTop (R : GeneExpressionRates S) {π : S → ℝ}
    (hπ : IsStationaryDist R π) :
    Tendsto
      (fun u' : ℝ ↦ if hu' : 0 < u' then
          |(2 * coarseBinomialMoment (R.withMRNADecay u' hu') π 0 2 +
              coarseBinomialMoment (R.withMRNADecay u' hu') π 0 1 -
              coarseBinomialMoment (R.withMRNADecay u' hu') π 0 1 ^ 2) -
            (2 * burstCoarseBinomialMoment₂ (R.withMRNADecay u' hu') π +
              burstCoarseBinomialMoment₁ (R.withMRNADecay u' hu') π -
              burstCoarseBinomialMoment₁ (R.withMRNADecay u' hu') π ^ 2)|
        else 0)
      atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun u' : ℝ ↦ 2 * if hu' : 0 < u' then
          |coarseBinomialMoment (R.withMRNADecay u' hu') π 0 2 -
            burstCoarseBinomialMoment₂ (R.withMRNADecay u' hu') π|
        else 0)
      atTop (𝓝 0) := by
    simpa using (tendsto_burst_second_moment_error_atTop R hπ).const_mul 2
  refine hlim.congr fun u' ↦ ?_
  split_ifs with hu'
  · rw [proteinVariance_sub_burst_eq_two_mul, abs_mul, abs_two]
  · simp

end BurstApproximationAsymptotics

/-! ### Figure 4 right-panel family: unbounded state-space scaling and variance-gap divergence -/

/-- Parameter family from the right panel of Figure 4 (`u = 10`, `v = 2`, `δ = 1`,
`a_{i,j} = 0` for `i ≠ j`, and `b_{i,j} = i + 1` on `Fin N` for `N ≥ 1`). -/
def figFourRightRates (N : ℕ) : GeneExpressionRates (Fin N) :=
  ⟨fun _ _ ↦ 0, fun i _ ↦ (i : ℝ) + 1, 10, 2, 1,
    fun _ ↦ rfl, fun _ _ _ ↦ le_rfl, fun i _ ↦ by positivity,
    by norm_num, by norm_num, by norm_num⟩

/-- Exact stationary distribution `π_i = (i + 1)⁻¹ / ∑_{k : Fin N} (k + 1)⁻¹` for
`figFourRightRates N` (`N ≥ 1`). -/
noncomputable def figFourRightStationaryDist (N : ℕ) (i : Fin N) : ℝ :=
  (((i : ℝ) + 1)⁻¹) / ∑ k : Fin N, ((k : ℝ) + 1)⁻¹

/-- `figFourRightStationaryDist N` is a genuine stationary distribution of `figFourRightRates N`
for every `N ≥ 1` (`[NeZero N]`). -/
theorem figFourRightStationaryDist_isStationaryDist (N : ℕ) [NeZero N] :
    IsStationaryDist (figFourRightRates N) (figFourRightStationaryDist N) := by
  set Z : ℝ := ∑ k : Fin N, ((k : ℝ) + 1)⁻¹
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (by positivity)) Finset.univ_nonempty
  refine ⟨⟨fun i ↦ div_nonneg (inv_nonneg.mpr (by positivity)) hZpos.le, ?_⟩, ?_⟩
  · simp only [figFourRightStationaryDist, ← Finset.sum_div]; exact div_self hZpos.ne'
  · ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, figFourRightStationaryDist,
      GeneExpressionRates.D_apply, GeneExpressionRates.D₁_apply]
    have hsum_congr :
        (∑ i : Fin N, ((i : ℝ) + 1)⁻¹ / Z *
          ((figFourRightRates N).D₀ i j + (figFourRightRates N).b i j)) =
        ∑ i : Fin N, ((if i = j then -(N : ℝ) else 0) + 1) / Z := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
      by_cases hij : i = j
      · subst hij; rw [GeneExpressionRates.D₀_apply_self]
        simp only [figFourRightRates, Finset.sum_const_zero, neg_zero, zero_sub,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ↓reduceIte]
        field_simp [hZpos.ne', hi1]
      · rw [GeneExpressionRates.D₀_apply_ne _ hij]
        simp only [hij, ↓reduceIte, figFourRightRates, zero_add]; field_simp [hZpos.ne', hi1]
    rw [hsum_congr, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, neg_add_cancel, zero_div]

/-- The `ℓ_∞` operator norm of `(figFourRightRates N).D₁` equals `N²` (`N ≥ 1`). -/
theorem linfty_opNorm_figFourRightRates_D₁ (N : ℕ) [NeZero N] :
    ‖(figFourRightRates N).D₁‖ = (N : ℝ) ^ 2 := by
  have hNpos : 0 < N := NeZero.pos N
  refine le_antisymm ?_ ?_
  · rw [Matrix.linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    simp only [figFourRightRates, Real.norm_eq_abs]
    have hi : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
    calc |∑ j : Fin N, ((i : ℝ) + 1) * x j|
        ≤ ∑ j : Fin N, ((i : ℝ) + 1) * |x j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_pos (by positivity)])
      _ ≤ ∑ _j : Fin N, (N : ℝ) * ‖x‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul hi (Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j) (abs_nonneg _)
            (Nat.cast_nonneg N)
      _ = (N : ℝ) ^ 2 * ‖x‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · let ones : Fin N → ℝ := fun _ ↦ (1 : ℝ)
    let imax : Fin N := ⟨N - 1, Nat.sub_lt hNpos zero_lt_one⟩
    have hle : |((figFourRightRates N).D₁ *ᵥ ones) imax| ≤ ‖(figFourRightRates N).D₁‖ :=
      (Real.norm_eq_abs (((figFourRightRates N).D₁ *ᵥ ones) imax) ▸
        norm_le_pi_norm ((figFourRightRates N).D₁ *ᵥ ones) imax).trans
        ((Matrix.linfty_opNorm_mulVec _ ones).trans
          ((mul_le_mul_of_nonneg_left norm_ones_vec_le_one (norm_nonneg _)).trans_eq (mul_one _)))
    have himax : |((figFourRightRates N).D₁ *ᵥ ones) imax| = (N : ℝ) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, GeneExpressionRates.D₁_apply, figFourRightRates,
        ones, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, imax]
      have hN1 : 1 ≤ N := hNpos
      rw [Nat.cast_sub hN1, Nat.cast_one, sub_add_cancel, abs_of_pos (by positivity)]
      ring
    rwa [himax] at hle

/-- The `N`-th harmonic sum `H_N = ∑_{i : Fin N} (i + 1)⁻¹`. -/
noncomputable def figFourHarmonic (N : ℕ) : ℝ := ∑ i : Fin N, ((i : ℝ) + 1)⁻¹

/-- The shifted harmonic sum `S_N(k) = ∑_{i : Fin N} (k + N (i + 1))⁻¹`. -/
noncomputable def figFourShiftedHarmonic (N : ℕ) (k : ℝ) : ℝ :=
  ∑ i : Fin N, (k + (N : ℝ) * ((i : ℝ) + 1))⁻¹

private lemma figFourHarmonic_pos (N : ℕ) [NeZero N] : 0 < figFourHarmonic N :=
  Finset.sum_pos (fun _ _ ↦ inv_pos.mpr (by positivity)) Finset.univ_nonempty

private lemma figFourShiftedHarmonic_pos (N : ℕ) [NeZero N] {k : ℝ} (hk : 0 < k) :
    0 < figFourShiftedHarmonic N k :=
  Finset.sum_pos (fun _ _ ↦ inv_pos.mpr (by positivity)) Finset.univ_nonempty

private lemma figFourRight_D_apply (N : ℕ) (i j : Fin N) :
    (figFourRightRates N).D i j = ((i : ℝ) + 1) * (if i = j then 1 - (N : ℝ) else 1) := by
  by_cases hij : i = j
  · subst hij; rw [GeneExpressionRates.D_apply_self]
    simp only [figFourRightRates, Finset.sum_const_zero, neg_zero, zero_sub,
      Finset.sum_const, Finset.mem_univ, Finset.card_erase_of_mem, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ↓reduceIte]
    rw [Nat.cast_sub (Nat.succ_le_of_lt i.pos)]; push_cast; ring
  · rw [GeneExpressionRates.D_apply_ne _ hij]; simp [figFourRightRates, hij]

private lemma figFourRight_sum_ratio (N : ℕ) [NeZero N] {k : ℝ} (hk : 0 < k) :
    ∑ j : Fin N, ((j : ℝ) + 1) / (k + (N : ℝ) * ((j : ℝ) + 1)) =
      1 - (k / (N : ℝ)) * figFourShiftedHarmonic N k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hterm : ∀ j : Fin N,
      ((j : ℝ) + 1) / (k + (N : ℝ) * ((j : ℝ) + 1)) =
        (1 / (N : ℝ)) * (1 - k * (k + (N : ℝ) * ((j : ℝ) + 1))⁻¹) := fun j ↦ by
    have hden : k + (N : ℝ) * ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hNpos.ne', hden]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, figFourShiftedHarmonic]
  field_simp [hNpos.ne']

private lemma figFourRight_resolvent_mulVec_d (N : ℕ) [NeZero N] {k : ℝ} (hk : 0 < k) :
    ((k • (1 : Matrix (Fin N) (Fin N) ℝ) - (figFourRightRates N).D)⁻¹ *ᵥ
      fun i : Fin N ↦ (i : ℝ) + 1) =
      fun i : Fin N ↦
        (N : ℝ) * ((i : ℝ) + 1) /
          (k * figFourShiftedHarmonic N k * (k + (N : ℝ) * ((i : ℝ) + 1))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hSpos : 0 < figFourShiftedHarmonic N k := figFourShiftedHarmonic_pos N hk
  set M : Matrix (Fin N) (Fin N) ℝ := k • (1 : Matrix (Fin N) (Fin N) ℝ) - (figFourRightRates N).D
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_smul_one_sub_generator (figFourRightRates N) hk)
  let x : Fin N → ℝ := fun i ↦
    (N : ℝ) * ((i : ℝ) + 1) / (k * figFourShiftedHarmonic N k * (k + (N : ℝ) * ((i : ℝ) + 1)))
  have hsum_x : ∑ j : Fin N, x j = (N : ℝ) / (k * figFourShiftedHarmonic N k) - 1 := by
    calc ∑ j : Fin N, x j
        = ((N : ℝ) / (k * figFourShiftedHarmonic N k)) *
            ∑ j : Fin N, ((j : ℝ) + 1) / (k + (N : ℝ) * ((j : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [x]
          exact mul_div_mul_comm (N : ℝ) ((j : ℝ) + 1)
            (k * figFourShiftedHarmonic N k) (k + (N : ℝ) * ((j : ℝ) + 1))
      _ = ((N : ℝ) / (k * figFourShiftedHarmonic N k)) *
            (1 - (k / (N : ℝ)) * figFourShiftedHarmonic N k) := by rw [figFourRight_sum_ratio N hk]
      _ = (N : ℝ) / (k * figFourShiftedHarmonic N k) - 1 := by
          field_simp [hNpos.ne', hk.ne', hSpos.ne']
  have hMx : M *ᵥ x = fun i : Fin N ↦ (i : ℝ) + 1 := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, figFourRight_D_apply]
    have hsplit : ∀ j : Fin N,
        (k * (if i = j then 1 else 0) -
          ((i : ℝ) + 1) * (if i = j then 1 - (N : ℝ) else 1)) * x j =
        (if i = j then (k + (N : ℝ) * ((i : ℝ) + 1)) * x j else 0) -
          ((i : ℝ) + 1) * x j := fun j ↦ by by_cases hij : i = j <;> simp [hij] <;> ring
    simp_rw [hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
    rw [hsum_x]
    have hden : k + (N : ℝ) * ((i : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [x]; field_simp [hk.ne', hSpos.ne', hden]; ring
  calc M⁻¹ *ᵥ (fun i : Fin N ↦ (i : ℝ) + 1) = M⁻¹ *ᵥ (M *ᵥ x) := by rw [hMx]
    _ = (M⁻¹ * M) *ᵥ x := Matrix.mulVec_mulVec x M⁻¹ M
    _ = x := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

private lemma figFourRight_sum_resolvent_mulVec_d (N : ℕ) [NeZero N] {k : ℝ} (hk : 0 < k) :
    (∑ i : Fin N,
      ((k • (1 : Matrix (Fin N) (Fin N) ℝ) - (figFourRightRates N).D)⁻¹ *ᵥ
        fun i : Fin N ↦ (i : ℝ) + 1) i) =
      (N : ℝ) / (k * figFourShiftedHarmonic N k) - 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hSpos : 0 < figFourShiftedHarmonic N k := figFourShiftedHarmonic_pos N hk
  rw [figFourRight_resolvent_mulVec_d N hk]
  calc ∑ i : Fin N,
        (N : ℝ) * ((i : ℝ) + 1) /
          (k * figFourShiftedHarmonic N k * (k + (N : ℝ) * ((i : ℝ) + 1)))
      = ((N : ℝ) / (k * figFourShiftedHarmonic N k)) *
          ∑ j : Fin N, ((j : ℝ) + 1) / (k + (N : ℝ) * ((j : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦
          mul_div_mul_comm (N : ℝ) ((j : ℝ) + 1)
            (k * figFourShiftedHarmonic N k) (k + (N : ℝ) * ((j : ℝ) + 1))
    _ = (N : ℝ) / (k * figFourShiftedHarmonic N k) - 1 := by
        rw [figFourRight_sum_ratio N hk]; field_simp [hNpos.ne', hk.ne', hSpos.ne']

/-- **Exact Closed-Form Second-Moment Gap for Figure 4 Right Panel (`N ≥ 1`)**:
`B_{0,2}(N) - B̃₂(N) =
  -(N³ / (550 H_N S_N(10) S_N(1))) ∑_{i : Fin N} ((10 + N(i + 1))(1 + N(i + 1)))⁻¹`. -/
theorem figFourRight_second_moment_gap_eq (N : ℕ) [NeZero N] :
    coarseBinomialMoment (figFourRightRates N) (figFourRightStationaryDist N) 0 2 -
      burstCoarseBinomialMoment₂ (figFourRightRates N) (figFourRightStationaryDist N) =
      -((N : ℝ) ^ 3 /
        (550 * figFourHarmonic N * figFourShiftedHarmonic N 10 * figFourShiftedHarmonic N 1)) *
        ∑ i : Fin N, ((10 + (N : ℝ) * ((i : ℝ) + 1)) * (1 + (N : ℝ) * ((i : ℝ) + 1)))⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hHpos : 0 < figFourHarmonic N := figFourHarmonic_pos N
  have hS10pos : 0 < figFourShiftedHarmonic N 10 := figFourShiftedHarmonic_pos N (by norm_num)
  have hS1pos : 0 < figFourShiftedHarmonic N 1 := figFourShiftedHarmonic_pos N zero_lt_one
  set d : Fin N → ℝ := fun i ↦ (i : ℝ) + 1
  set ones : Fin N → ℝ := fun _ ↦ (1 : ℝ)
  set U := ((10 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - (figFourRightRates N).D)⁻¹
  set Δ := ((1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - (figFourRightRates N).D)⁻¹
  have hD1_ones : (figFourRightRates N).D₁ *ᵥ ones = (N : ℝ) • d := by
    ext i
    simp only [Matrix.mulVec, dotProduct, GeneExpressionRates.D₁_apply, figFourRightRates,
      d, ones, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hpi_D1 : ∀ y : Fin N → ℝ,
      figFourRightStationaryDist N ⬝ᵥ ((figFourRightRates N).D₁ *ᵥ y) =
        ((N : ℝ) / figFourHarmonic N) * ∑ j : Fin N, y j := by
    intro y
    simp only [dotProduct, Matrix.mulVec, GeneExpressionRates.D₁_apply, figFourRightRates,
      figFourRightStationaryDist]
    have hterm : ∀ i : Fin N,
        (((i : ℝ) + 1)⁻¹ / ∑ k : Fin N, ((k : ℝ) + 1)⁻¹) * ∑ j : Fin N, ((i : ℝ) + 1) * y j =
        (figFourHarmonic N)⁻¹ * ∑ j : Fin N, y j := fun i ↦ by
      have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
      rw [← Finset.mul_sum]
      change (((i : ℝ) + 1)⁻¹ / figFourHarmonic N) * (((i : ℝ) + 1) * ∑ j : Fin N, y j) = _
      field_simp [hHpos.ne', hi1]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h9UDΔ : (9 : ℝ) • (U * (figFourRightRates N).D * Δ) = Δ - (10 : ℝ) • U := by
    have hUD : U * (figFourRightRates N).D = (10 : ℝ) • U - (1 : Matrix (Fin N) (Fin N) ℝ) := by
      have h1 := congr_arg (fun M ↦ (10 : ℝ) • M)
        (inv_smul_one_sub_generator_sub_inv_smul_one (figFourRightRates N))
      change (10 : ℝ) • (U - (10 : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) =
        (10 : ℝ) • ((10 : ℝ)⁻¹ • (U * (figFourRightRates N).D)) at h1
      rw [smul_sub, smul_smul, smul_smul] at h1; norm_num at h1
      exact h1.symm
    have h9 := resolvent_sub_resolvent_eq (figFourRightRates N)
    change Δ - U = ((10 : ℝ) - 1) • (U * Δ) at h9
    rw [show (10 : ℝ) - 1 = 9 by norm_num] at h9
    rw [hUD, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul]
    norm_num
    rw [show (90 : ℝ) = 10 * 9 by norm_num, mul_smul, ← h9]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsum_UDΔ : ∑ i : Fin N, ((U * (figFourRightRates N).D * Δ) *ᵥ d) i =
      1 + ((N : ℝ) / 9) * ((figFourShiftedHarmonic N 1)⁻¹ - (figFourShiftedHarmonic N 10)⁻¹) := by
    have h1 := congr_arg (fun M ↦ ∑ i : Fin N, (M *ᵥ d) i) h9UDΔ
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec] at h1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at h1
    change 9 * ∑ i : Fin N, ((U * (figFourRightRates N).D * Δ) *ᵥ d) i =
      (∑ i : Fin N, (Δ *ᵥ d) i) - 10 * ∑ i : Fin N, (U *ᵥ d) i at h1
    rw [figFourRight_sum_resolvent_mulVec_d N zero_lt_one,
      figFourRight_sum_resolvent_mulVec_d N (by norm_num)] at h1
    field_simp [hS1pos.ne', hS10pos.ne'] at h1 ⊢
    linarith
  have hSdiff : (figFourShiftedHarmonic N 1)⁻¹ - (figFourShiftedHarmonic N 10)⁻¹ =
      -(9 * (∑ i : Fin N, ((10 + (N : ℝ) * ((i : ℝ) + 1)) * (1 + (N : ℝ) * ((i : ℝ) + 1)))⁻¹) /
        (figFourShiftedHarmonic N 10 * figFourShiftedHarmonic N 1)) := by
    have hsub : figFourShiftedHarmonic N 1 - figFourShiftedHarmonic N 10 =
        9 * ∑ i : Fin N, ((10 + (N : ℝ) * ((i : ℝ) + 1)) * (1 + (N : ℝ) * ((i : ℝ) + 1)))⁻¹ := by
      simp only [figFourShiftedHarmonic, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h10 : 10 + (N : ℝ) * ((i : ℝ) + 1) ≠ 0 := by positivity
      have h1 : 1 + (N : ℝ) * ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h10, h1]; ring
    rw [← hsub]
    field_simp [hS1pos.ne', hS10pos.ne']; ring
  rw [coarseBinomialMoment_zero_two_sub_burst_eq]
  change -(2 ^ 2 / (2 * 10 ^ 2 * (10 + 1))) *
      (figFourRightStationaryDist N ⬝ᵥ ((figFourRightRates N).D₁ *ᵥ ones)) +
    (2 ^ 2 / (2 * 10 ^ 2 * (10 + 1))) *
      (figFourRightStationaryDist N ⬝ᵥ
        (((figFourRightRates N).D₁ * U * (figFourRightRates N).D * Δ *
          (figFourRightRates N).D₁) *ᵥ ones)) = _
  have hassoc : (figFourRightRates N).D₁ * U * (figFourRightRates N).D * Δ *
      (figFourRightRates N).D₁ =
      (figFourRightRates N).D₁ * ((U * (figFourRightRates N).D * Δ) * (figFourRightRates N).D₁)
        := by simp only [Matrix.mul_assoc]
  rw [hassoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hpi_D1, hpi_D1, hD1_ones,
    Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hsum_UDΔ, hSdiff]
  simp only [ones, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hNpos.ne', hHpos.ne', hS10pos.ne', hS1pos.ne']; ring

private lemma figFourHarmonic_le_two_mul_sqrt (N : ℕ) :
    figFourHarmonic N ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp [figFourHarmonic]
  | succ N ih =>
    simp only [figFourHarmonic, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [Nat.cast_add, Nat.cast_one]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hsum_pos : 0 < Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ) :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg (N : ℝ))
    have hprod : (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) *
        (Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ)) = 1 := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hN0]; ring
    have hsq1 : Real.sqrt ((N : ℝ) + 1) ≤ (N : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hsq2 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hstep : ((N : ℝ) + 1)⁻¹ ≤ 2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) := by
      calc ((N : ℝ) + 1)⁻¹ = 2 * (2 * ((N : ℝ) + 1))⁻¹ := by
            field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
        _ ≤ 2 * (Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hsum_pos (by linarith)) zero_le_two
        _ = 2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) := by
            rw [inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right hprod)]
    linarith

private lemma figFourShiftedHarmonic_le (N : ℕ) [NeZero N] {k : ℝ} (hk : 0 < k) :
    figFourShiftedHarmonic N k ≤ figFourHarmonic N / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  simp only [figFourShiftedHarmonic, figFourHarmonic, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc (k + (N : ℝ) * ((i : ℝ) + 1))⁻¹
      ≤ ((N : ℝ) * ((i : ℝ) + 1))⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = ((i : ℝ) + 1)⁻¹ / (N : ℝ) := by rw [mul_inv, mul_comm, div_eq_mul_inv]

private lemma figFourRight_sum_inv_prod_ge (N : ℕ) :
    (N : ℝ) / ((10 + (N : ℝ) ^ 2) * (1 + (N : ℝ) ^ 2)) ≤
      ∑ i : Fin N, ((10 + (N : ℝ) * ((i : ℝ) + 1)) * (1 + (N : ℝ) * ((i : ℝ) + 1)))⁻¹ := by
  calc (N : ℝ) / ((10 + (N : ℝ) ^ 2) * (1 + (N : ℝ) ^ 2))
      = ∑ _i : Fin N, ((10 + (N : ℝ) ^ 2) * (1 + (N : ℝ) ^ 2))⁻¹ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ i : Fin N, ((10 + (N : ℝ) * ((i : ℝ) + 1)) * (1 + (N : ℝ) * ((i : ℝ) + 1)))⁻¹ := by
        refine Finset.sum_le_sum fun i _ ↦ inv_anti₀ (by positivity) ?_
        have hi : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
        exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)

/-- **Lower Bound on the Figure 4 Right-Panel Variance Gap (`N ≥ 1`)**:
`|Var_full(N) - Var_burst(N)| ≥ N⁵ / (2200 √N (10 + N²) (1 + N²))`. -/
theorem figFourRight_variance_gap_ge (N : ℕ) [NeZero N] :
    (N : ℝ) ^ 5 / (2200 * Real.sqrt (N : ℝ) * (10 + (N : ℝ) ^ 2) * (1 + (N : ℝ) ^ 2)) ≤
      |(2 * coarseBinomialMoment (figFourRightRates N) (figFourRightStationaryDist N) 0 2 +
          coarseBinomialMoment (figFourRightRates N) (figFourRightStationaryDist N) 0 1 -
          coarseBinomialMoment (figFourRightRates N) (figFourRightStationaryDist N) 0 1 ^ 2) -
        (2 * burstCoarseBinomialMoment₂ (figFourRightRates N) (figFourRightStationaryDist N) +
          burstCoarseBinomialMoment₁ (figFourRightRates N) (figFourRightStationaryDist N) -
          burstCoarseBinomialMoment₁ (figFourRightRates N)
            (figFourRightStationaryDist N) ^ 2)| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hHpos : 0 < figFourHarmonic N := figFourHarmonic_pos N
  have hS10pos : 0 < figFourShiftedHarmonic N 10 := figFourShiftedHarmonic_pos N (by norm_num)
  have hS1pos : 0 < figFourShiftedHarmonic N 1 := figFourShiftedHarmonic_pos N zero_lt_one
  have hprod_le :
      550 * figFourHarmonic N * figFourShiftedHarmonic N 10 * figFourShiftedHarmonic N 1 ≤
        4400 * Real.sqrt (N : ℝ) / (N : ℝ) := by
    have hH3 : figFourHarmonic N ^ 3 ≤ 8 * (N : ℝ) * Real.sqrt (N : ℝ) := by
      calc figFourHarmonic N ^ 3 ≤ (2 * Real.sqrt (N : ℝ)) ^ 3 :=
            pow_le_pow_left₀ hHpos.le (figFourHarmonic_le_two_mul_sqrt N) 3
        _ = 8 * (Real.sqrt (N : ℝ) ^ 2) * Real.sqrt (N : ℝ) := by ring
        _ = 8 * (N : ℝ) * Real.sqrt (N : ℝ) := by rw [Real.sq_sqrt hNpos.le]
    have hS10 := figFourShiftedHarmonic_le N (by norm_num : (0 : ℝ) < 10)
    have hS1 := figFourShiftedHarmonic_le N zero_lt_one
    rw [le_div_iff₀ hNpos]
    calc 550 * figFourHarmonic N * figFourShiftedHarmonic N 10 * figFourShiftedHarmonic N 1 *
          (N : ℝ)
        ≤ 550 * figFourHarmonic N * (figFourHarmonic N / (N : ℝ)) *
            (figFourHarmonic N / (N : ℝ)) * (N : ℝ) := by gcongr
      _ = 550 * (figFourHarmonic N ^ 3 / (N : ℝ)) := by field_simp [hNpos.ne']
      _ ≤ 550 * ((8 * (N : ℝ) * Real.sqrt (N : ℝ)) / (N : ℝ)) := by gcongr
      _ = 4400 * Real.sqrt (N : ℝ) := by field_simp [hNpos.ne']; ring
  have hsum_nn :
      0 ≤ ∑ i : Fin N, ((10 + (N : ℝ) * ((i : ℝ) + 1)) * (1 + (N : ℝ) * ((i : ℝ) + 1)))⁻¹ :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  rw [proteinVariance_sub_burst_eq_two_mul, abs_mul, abs_of_pos two_pos,
    figFourRight_second_moment_gap_eq, neg_mul, abs_neg,
    abs_of_nonneg (mul_nonneg (by positivity) hsum_nn)]
  have hquot : (N : ℝ) ^ 4 / (4400 * Real.sqrt (N : ℝ)) ≤
      (N : ℝ) ^ 3 /
        (550 * figFourHarmonic N * figFourShiftedHarmonic N 10 * figFourShiftedHarmonic N 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (N : ℝ) ^ 4 *
          (550 * figFourHarmonic N * figFourShiftedHarmonic N 10 * figFourShiftedHarmonic N 1)
        ≤ (N : ℝ) ^ 4 * (4400 * Real.sqrt (N : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (N : ℝ) ^ 3 * (4400 * Real.sqrt (N : ℝ)) := by field_simp [hNpos.ne']
  have hsum_ge := figFourRight_sum_inv_prod_ge N
  calc (N : ℝ) ^ 5 / (2200 * Real.sqrt (N : ℝ) * (10 + (N : ℝ) ^ 2) * (1 + (N : ℝ) ^ 2))
      = 2 * ((N : ℝ) ^ 4 / (4400 * Real.sqrt (N : ℝ)) *
          ((N : ℝ) / ((10 + (N : ℝ) ^ 2) * (1 + (N : ℝ) ^ 2)))) := by
        field_simp [hNpos.ne', hsqrt_pos.ne']; ring
    _ ≤ 2 * ((N : ℝ) ^ 3 /
          (550 * figFourHarmonic N * figFourShiftedHarmonic N 10 * figFourShiftedHarmonic N 1) *
          ∑ i : Fin N, ((10 + (N : ℝ) * ((i : ℝ) + 1)) * (1 + (N : ℝ) * ((i : ℝ) + 1)))⁻¹) := by
        gcongr

/-- **Figure 4 Right-Panel Variance-Gap Divergence (`main.tex`, Section 4)**:
with `u / δ = 10 ≫ 1` fixed, the protein variance gap between the full model and the burst
approximation diverges to `+∞` as the number of gene states `N → ∞`. -/
theorem tendsto_figFourRight_variance_gap_atTop :
    Tendsto
      (fun N : ℕ ↦ if hN : 0 < N then
          let _ : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
          |(2 * coarseBinomialMoment (figFourRightRates N) (figFourRightStationaryDist N) 0 2 +
              coarseBinomialMoment (figFourRightRates N) (figFourRightStationaryDist N) 0 1 -
              coarseBinomialMoment (figFourRightRates N) (figFourRightStationaryDist N) 0 1 ^ 2) -
            (2 * burstCoarseBinomialMoment₂ (figFourRightRates N) (figFourRightStationaryDist N) +
              burstCoarseBinomialMoment₁ (figFourRightRates N) (figFourRightStationaryDist N) -
              burstCoarseBinomialMoment₁ (figFourRightRates N) (figFourRightStationaryDist N) ^ 2)|
        else 0)
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0 : ℝ) < 48400))
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hNpos_nat : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  simp only [hNpos_nat, ↓reduceDIte]
  let _ : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hNpos_nat⟩
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have h10 : 10 + (N : ℝ) ^ 2 ≤ 11 * (N : ℝ) ^ 2 := by nlinarith
  have h1 : 1 + (N : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
  have hfrac : Real.sqrt (N : ℝ) / 48400 ≤
      (N : ℝ) ^ 5 / (2200 * Real.sqrt (N : ℝ) * (10 + (N : ℝ) ^ 2) * (1 + (N : ℝ) ^ 2)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    calc Real.sqrt (N : ℝ) * (2200 * Real.sqrt (N : ℝ) * (10 + (N : ℝ) ^ 2) * (1 + (N : ℝ) ^ 2))
        = (2200 * Real.sqrt (N : ℝ) ^ 2) * ((10 + (N : ℝ) ^ 2) * (1 + (N : ℝ) ^ 2)) := by ring
      _ ≤ (2200 * (N : ℝ)) * ((11 * (N : ℝ) ^ 2) * (2 * (N : ℝ) ^ 2)) := by
          rw [Real.sq_sqrt hNpos.le]; gcongr
      _ = (N : ℝ) ^ 5 * 48400 := by ring
  exact hfrac.trans (figFourRight_variance_gap_ge N)

/-! ### Joint non-vacuity witness on Figure 1 (`figOneRates`) -/

/-- The 3-state Figure 1 rate matrix `figOneRates.D` is an irreducible Markov generator. -/
theorem figOneRates_isIrreducibleGenerator_D : figOneRates.D.IsIrreducibleGenerator := by
  refine ⟨figOneRates.isMarkovGenerator_D, fun u v ↦ ?_⟩
  have hedge : ∀ i j : Fin 3, i ≠ j → 0 < figOneRates.a i j →
      (i ≠ j ∧ 0 < figOneRates.D i j) := fun i j hij ha ↦
    ⟨hij, by rw [figOneRates.D_apply_ne hij]; linarith [figOneRates.b_nonneg i j]⟩
  have h01 := hedge 0 1 (by decide) (by change (0 : ℝ) < 0.01; norm_num)
  have h10 := hedge 1 0 (by decide) (by change (0 : ℝ) < 0.1; norm_num)
  have h12 := hedge 1 2 (by decide) (by change (0 : ℝ) < 0.1; norm_num)
  have h21 := hedge 2 1 (by decide) (by change (0 : ℝ) < 0.01; norm_num)
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.head h01 (Relation.ReflTransGen.single h12)
  · exact Relation.ReflTransGen.single h10
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.head h21 (Relation.ReflTransGen.single h10)
  · exact Relation.ReflTransGen.single h21
  · exact Relation.ReflTransGen.refl

/-- **Joint Non-Vacuity Witness on Figure 1 (`figOneRates`)**: `figOneRates` possesses a unique
stationary distribution `π`, satisfies both `burst_second_moment_error_bound` and
`burst_variance_error_bound`, and has strictly positive mean protein copy number
`0 < B_{0,1}`. -/
theorem figOneRates_burst_witness :
    ∃! π : Fin 3 → ℝ, IsStationaryDist figOneRates π ∧
      |coarseBinomialMoment figOneRates π 0 2 - burstCoarseBinomialMoment₂ figOneRates π| ≤
        figOneRates.v ^ 2 / (2 * figOneRates.u ^ 2 * (figOneRates.u + figOneRates.δ)) *
          ‖figOneRates.D₁‖ +
        figOneRates.v ^ 2 / (figOneRates.u ^ 2 * figOneRates.δ *
          (figOneRates.u + figOneRates.δ)) * ‖figOneRates.D₁‖ ^ 2 +
        figOneRates.v ^ 2 / (2 * figOneRates.u ^ 2 * figOneRates.δ ^ 2) *
          ‖figOneRates.D₁‖ ^ 2 * ‖figOneRates.D‖ ∧
      |(2 * coarseBinomialMoment figOneRates π 0 2 +
          coarseBinomialMoment figOneRates π 0 1 -
          coarseBinomialMoment figOneRates π 0 1 ^ 2) -
        (2 * burstCoarseBinomialMoment₂ figOneRates π +
          burstCoarseBinomialMoment₁ figOneRates π -
          burstCoarseBinomialMoment₁ figOneRates π ^ 2)| ≤
        2 * (figOneRates.v ^ 2 / (2 * figOneRates.u ^ 2 * (figOneRates.u + figOneRates.δ)) *
          ‖figOneRates.D₁‖ +
          figOneRates.v ^ 2 / (figOneRates.u ^ 2 * figOneRates.δ *
            (figOneRates.u + figOneRates.δ)) * ‖figOneRates.D₁‖ ^ 2 +
          figOneRates.v ^ 2 / (2 * figOneRates.u ^ 2 * figOneRates.δ ^ 2) *
            ‖figOneRates.D₁‖ ^ 2 * ‖figOneRates.D‖) ∧
      0 < coarseBinomialMoment figOneRates π 0 1 := by
  let hIrr := figOneRates_isIrreducibleGenerator_D
  refine ⟨hIrr.ctmcStationary, ?_, fun π hπ ↦ ?_⟩
  · have hstat := ctmcStationary_isStationaryDist figOneRates hIrr
    refine ⟨hstat, burst_second_moment_error_bound figOneRates hstat,
      burst_variance_error_bound figOneRates hstat, ?_⟩
    rw [coarseBinomialMoment_zero_one, figOneRates_u, figOneRates_v, figOneRates_δ]
    have hb00 : figOneRates.b 0 0 = 1 := rfl
    have hdot : 0 < hIrr.ctmcStationary ⬝ᵥ (figOneRates.D₁ *ᵥ fun _ ↦ (1 : ℝ)) := by
      simp only [dotProduct, Matrix.mulVec, GeneExpressionRates.D₁_apply, Fin.sum_univ_three,
        mul_one]
      have hp0 : 0 < hIrr.ctmcStationary 0 := hIrr.ctmcStationary_pos 0
      have hnn1 : 0 ≤ hIrr.ctmcStationary 1 *
          (figOneRates.b 1 0 + figOneRates.b 1 1 + figOneRates.b 1 2) :=
        mul_nonneg (hIrr.ctmcStationary_pos 1).le
          (add_nonneg (add_nonneg (figOneRates.b_nonneg 1 0) (figOneRates.b_nonneg 1 1))
            (figOneRates.b_nonneg 1 2))
      have hnn2 : 0 ≤ hIrr.ctmcStationary 2 *
          (figOneRates.b 2 0 + figOneRates.b 2 1 + figOneRates.b 2 2) :=
        mul_nonneg (hIrr.ctmcStationary_pos 2).le
          (add_nonneg (add_nonneg (figOneRates.b_nonneg 2 0) (figOneRates.b_nonneg 2 1))
            (figOneRates.b_nonneg 2 2))
      have hrow0 : 1 ≤ figOneRates.b 0 0 + figOneRates.b 0 1 + figOneRates.b 0 2 := by
        rw [hb00]; linarith [figOneRates.b_nonneg 0 1, figOneRates.b_nonneg 0 2]
      nlinarith
    positivity
  · exact hIrr.eq_ctmcStationary
      (ProbabilityTheory.isProbDist_iff.mpr ⟨hπ.1.1.1, hπ.1.1.2⟩) hπ.1.2

end Papers.arxiv_2509_09122
