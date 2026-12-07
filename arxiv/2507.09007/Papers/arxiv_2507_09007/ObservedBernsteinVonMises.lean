module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09007.PossibilisticBvM

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Observed Fisher Information Consistency and Possibilistic Bernstein-von Mises (Display 2)

This module proves observed Fisher information consistency under `IsRegularIIDModel` and
`HasTwiceDiffLikelihood`, together with Display 2 of the possibilistic Bernstein-von Mises theorem
in `arXiv:2507.09007v2`:

1. **Observed Fisher consistency and positive definiteness**:
   `tendsto_prob_observedFisher_div`, `tendsto_prob_observedFisher_posDef`,
   `tendsto_prob_cfc_sqrt_mul_inv_cfc_sqrt_observedFisher`, and
   `tendsto_prob_observed_shift_notMem_paramSet`.
2. **Possibilistic Bernstein-von Mises (Display 2)**:
   `possibilistic_bernstein_von_mises_observed` and
   `possibilistic_bernstein_von_mises_observed_sSup`, proving uniform convergence in
   `iidLaw P (n + 1) θ₀`-probability over any compact `𝒰 ⊆ ℝ^d` of
   `possibilisticIMContourOnTT TT P p (n + 1) z (θ̂_{z^{n+1}} + J_{z^{n+1}}^{-1/2} u)` to
   `stdGaussianIMContour u`.

## Main declarations

- `Papers.arxiv_2507_09007.tendsto_prob_observedFisher_div`
- `Papers.arxiv_2507_09007.tendsto_prob_observedFisher_posDef`
- `Papers.arxiv_2507_09007.tendsto_prob_cfc_sqrt_mul_inv_cfc_sqrt_observedFisher`
- `Papers.arxiv_2507_09007.tendsto_prob_cfc_sqrt_observedFisher_mul_inv_cfc_sqrt`
- `Papers.arxiv_2507_09007.tendsto_prob_observed_shift_notMem_paramSet`
- `Papers.arxiv_2507_09007.possibilistic_bernstein_von_mises_observed`
- `Papers.arxiv_2507_09007.possibilistic_bernstein_von_mises_observed_sSup`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Theorem 3 Display 2 (`imreview.tex:530-532`):
  `tendsto_prob_observedFisher_div`, `tendsto_prob_observedFisher_posDef`,
  `possibilistic_bernstein_von_mises_observed`,
  `possibilistic_bernstein_von_mises_observed_sSup`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix.Norms.Elementwise MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Matrix Square-Root Scaling and Observed Fisher Information Consistency -/

section ObservedFisherConsistency

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private lemma cfc_sqrt_smul {c : ℝ} (hc : 0 < c) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  open scoped Matrix.Norms.L2Operator in
  have hsqrt_psd : (CFC.sqrt A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hb_psd : (Real.sqrt c • CFC.sqrt A).PosSemidef :=
    hsqrt_psd.smul (Real.sqrt_nonneg c)
  have hb_nn : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Real.sqrt c • CFC.sqrt A :=
    Matrix.nonneg_iff_posSemidef.mpr hb_psd
  have hmul : (Real.sqrt c • CFC.sqrt A) * (Real.sqrt c • CFC.sqrt A) = c • A := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le,
      CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]
  exact CFC.sqrt_unique hmul hb_nn

private lemma inv_cfc_sqrt_smul {c : ℝ} (hc : 0 < c) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    (CFC.sqrt (c • A))⁻¹ = (Real.sqrt c)⁻¹ • (CFC.sqrt A)⁻¹ := by
  rw [cfc_sqrt_smul hc hA.posSemidef]
  have hu : IsUnit (CFC.sqrt A).det := isUnit_iff_ne_zero.mpr hA.posDef_cfc_sqrt.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne',
    one_smul, Matrix.mul_nonsing_inv _ hu]

private lemma isSymm_sum {ι κ : Type*} (s : Finset ι) (f : ι → Matrix κ κ ℝ)
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ Matrix.IsSymm.apply (hf i hi) a b

private lemma norm_sq_cfc_sqrt_toEuclideanLin {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(CFC.sqrt A).toEuclideanLin x‖ ^ 2 = ⟪x, A.toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ)
    (CFC.sqrt A) (1 : Matrix (Fin d) (Fin d) ℝ) x
  have h1 (y : EuclideanSpace ℝ (Fin d)) :
      (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin y = y := by simp
  have hsymm : (CFC.sqrt A)ᴴ = CFC.sqrt A := hA.posDef_cfc_sqrt.isHermitian.eq
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm
  have hsq : (CFC.sqrt A)ᴴ * 1 * CFC.sqrt A = A := by
    rw [hsymm, Matrix.mul_one]
    conv_rhs => rw [← hA.posSemidef.sqrt_mul_transpose_sqrt]
    rw [htr]
  simpa only [h1, hsq] using h

private lemma cfc_sqrt_isHermitian_nhds [NeZero d] {I₀ : Matrix (Fin d) (Fin d) ℝ}
    (hI₀ : I₀.PosDef) :
    ∀ δ : ℝ, 0 < δ → ∃ η > 0, ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsHermitian → ‖M - I₀‖ < η →
      M.PosDef ∧
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀ * (CFC.sqrt M)⁻¹ - 1)‖ < δ ∧
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt M * (CFC.sqrt I₀)⁻¹ - 1)‖ < δ ∧
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt M)⁻¹‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀)⁻¹‖ + 1 := by
  intro δ hδ
  have hwithin : Tendsto (id : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
      (𝓝[{M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian}] I₀) (𝓝 I₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos_ev := hI₀.eventually_posDef_of_isHermitian
    (l := 𝓝[{M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian}] I₀)
    hwithin (eventually_nhdsWithin_of_forall fun _ hM ↦ hM)
  have hsqrt_lim : Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦ CFC.sqrt M)
      (𝓝[{M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian}] I₀) (𝓝 (CFC.sqrt I₀)) :=
    hI₀.tendsto_cfc_sqrt_of_isHermitian hwithin (eventually_nhdsWithin_of_forall fun _ hM ↦ hM)
  have hinv_lim : Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (CFC.sqrt M)⁻¹)
      (𝓝[{M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian}] I₀) (𝓝 ((CFC.sqrt I₀)⁻¹)) :=
    hI₀.tendsto_inv_cfc_sqrt_of_isHermitian hwithin
      (eventually_nhdsWithin_of_forall fun _ hM ↦ hM)
  have hcont_left : Continuous (fun B : Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀ * B - 1)) :=
    (Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).comp
      ((continuous_const.mul continuous_id).sub continuous_const)
  have hcont_right : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A * (CFC.sqrt I₀)⁻¹ - 1)) :=
    (Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).comp
      ((continuous_id.mul continuous_const).sub continuous_const)
  have hleft_lim : Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀ * (CFC.sqrt M)⁻¹ - 1))
      (𝓝[{M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian}] I₀) (𝓝 0) := by
    have h0 :
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀ * (CFC.sqrt I₀)⁻¹ - 1) = 0 := by
      rw [hI₀.cfc_sqrt_mul_inv_cfc_sqrt, sub_self, map_zero]
    rw [← h0]
    exact hcont_left.continuousAt.tendsto.comp hinv_lim
  have hright_lim : Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt M * (CFC.sqrt I₀)⁻¹ - 1))
      (𝓝[{M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian}] I₀) (𝓝 0) := by
    have h0 :
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀ * (CFC.sqrt I₀)⁻¹ - 1) = 0 := by
      rw [hI₀.cfc_sqrt_mul_inv_cfc_sqrt, sub_self, map_zero]
    rw [← h0]
    exact hcont_right.continuousAt.tendsto.comp hsqrt_lim
  have hop_lim : Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt M)⁻¹‖)
      (𝓝[{M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian}] I₀)
      (𝓝 ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀)⁻¹‖) :=
    (continuous_norm.comp
      (Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ))).continuousAt.tendsto.comp
      hinv_lim
  have hev_all : ∀ᶠ M in 𝓝[{M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian}] I₀,
      M.PosDef ∧
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀ * (CFC.sqrt M)⁻¹ - 1)‖ < δ ∧
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt M * (CFC.sqrt I₀)⁻¹ - 1)‖ < δ ∧
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt M)⁻¹‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀)⁻¹‖ + 1 := by
    filter_upwards [hpos_ev,
      hleft_lim.eventually (Metric.ball_mem_nhds 0 hδ),
      hright_lim.eventually (Metric.ball_mem_nhds 0 hδ),
      hop_lim.eventually (gt_mem_nhds
        (lt_add_one ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀)⁻¹‖))] with
      M hM hL hR hOp
    refine ⟨hM, ?_, ?_, hOp.le⟩
    · simpa [Metric.mem_ball, dist_zero_right] using hL
    · simpa [Metric.mem_ball, dist_zero_right] using hR
  let S : Set (Matrix (Fin d) (Fin d) ℝ) := {M | M.IsHermitian →
    M.PosDef ∧
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀ * (CFC.sqrt M)⁻¹ - 1)‖ < δ ∧
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt M * (CFC.sqrt I₀)⁻¹ - 1)‖ < δ ∧
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt M)⁻¹‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt I₀)⁻¹‖ + 1}
  have hS_nhds : S ∈ 𝓝 I₀ := eventually_nhdsWithin_iff.mp hev_all
  have hcont_of : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_matrix fun a b ↦ (continuous_apply b).comp (continuous_apply a)
  have hpi : (Matrix.of ⁻¹' S) ∈ 𝓝 (fun a b ↦ I₀ a b) :=
    hcont_of.continuousAt.tendsto hS_nhds
  rw [nhds_pi, Filter.mem_pi] at hpi
  obtain ⟨I, _, t, ht, ht_sub⟩ := hpi
  have hpi2 (a : Fin d) : ∃ r : Fin d → ℝ, (∀ b, 0 < r b) ∧
      ∀ g : Fin d → ℝ, (∀ b, |g b - I₀ a b| < r b) → g ∈ t a := by
    have hta := ht a
    rw [nhds_pi, Filter.mem_pi] at hta
    obtain ⟨J, _, u, hu, hu_sub⟩ := hta
    choose r hr_pos hr_sub using fun b ↦ Metric.mem_nhds_iff.mp (hu b)
    refine ⟨r, hr_pos, fun g hg ↦ hu_sub fun b _ ↦ hr_sub b ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hg b
  choose r hr_pos hr_sub using hpi2
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : Fin d × Fin d ↦ r p.1 p.2)
  have hη_pos : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hr_pos p.1 p.2
  refine ⟨η, hη_pos, fun M hMh hnorm ↦ ?_⟩
  have hM_mem : (fun a b ↦ M a b) ∈ Set.pi I t := fun a _ ↦
    hr_sub a (fun b ↦ M a b) fun b ↦ by
      have hlt := (Matrix.norm_lt_iff hη_pos).mp hnorm a b
      rw [Matrix.sub_apply, Real.norm_eq_abs] at hlt
      exact hlt.trans_le
        (Finset.inf'_le (fun p : Fin d × Fin d ↦ r p.1 p.2) (Finset.mem_univ (a, b)))
  exact ht_sub hM_mem hMh

/-- **Consistency of the normalized observed Fisher information**: under `IsRegularIIDModel` and
`HasTwiceDiffLikelihood` at `θ₀ ∈ TT`,
`((n + 1)⁻¹) • observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z` converges in
`iidLaw P (n + 1) θ₀`-probability to `fisherInfo θ₀`. -/
theorem tendsto_prob_observedFisher_div
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z |
        ε ≤ ‖((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
          (mleSeq TT p (n + 1)) z - fisherInfo θ₀‖}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  obtain ⟨r₀, hr₀_pos, _, _, _, hobs_meas, hobs_sq, M₂, hM₂_meas, hM₂_nn, hM₂_int, hlip_obs⟩ :=
    htwice.exists_nhds_twiceDiff
  rw [Metric.tendsto_atTop]; intro δ_prob hδ_prob
  let L_M : ℝ := (∫ z, M₂ z ∂(P θ₀) + 1) * 3 / δ_prob + 1
  have hM₂_int_nn : 0 ≤ ∫ z, M₂ z ∂(P θ₀) := integral_nonneg hM₂_nn
  have hL_M_pos : 0 < L_M := by positivity
  have hmarkov_lt : (∫ z, M₂ z ∂(P θ₀)) / L_M < δ_prob / 3 := by
    have hlt1 : (∫ z, M₂ z ∂(P θ₀)) / L_M ≤
        (∫ z, M₂ z ∂(P θ₀) + 1) / ((∫ z, M₂ z ∂(P θ₀) + 1) * 3 / δ_prob + 1) :=
      div_le_div_of_nonneg_right (by linarith only) hL_M_pos.le
    have hlt2 : (∫ z, M₂ z ∂(P θ₀) + 1) / ((∫ z, M₂ z ∂(P θ₀) + 1) * 3 / δ_prob + 1) <
        (∫ z, M₂ z ∂(P θ₀) + 1) / ((∫ z, M₂ z ∂(P θ₀) + 1) * 3 / δ_prob) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith only)
    have heq : (∫ z, M₂ z ∂(P θ₀) + 1) / ((∫ z, M₂ z ∂(P θ₀) + 1) * 3 / δ_prob) =
        δ_prob / 3 := by
      have hne : ∫ z, M₂ z ∂(P θ₀) + 1 ≠ 0 := by positivity
      field_simp [hne, hδ_prob.ne']
    linarith only [hlt1, hlt2, heq]
  let δ_mle : ℝ := min r₀ ((ε / 2) / L_M)
  have hδ_mle_pos : 0 < δ_mle := lt_min hr₀_pos (by positivity)
  have hmle_ev := (tendsto_unif_mle_exists_and_close_compact hreg
    isCompact_singleton (singleton_subset_iff.mpr hθ₀) hδ_mle_pos).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 3))
  let N_card : ℝ := (d * d : ℕ)
  have hN_card_pos : 0 < N_card := by
    dsimp only [N_card]
    exact_mod_cast Nat.mul_pos (NeZero.pos d) (NeZero.pos d)
  let δ_entry : ℝ := δ_prob / (3 * N_card)
  have hδ_entry_pos : 0 < δ_entry := by positivity
  have hcheb_entry (pab : Fin d × Fin d) : ∀ᶠ n : ℕ in atTop,
      (iidLaw P (n + 1) θ₀).real
        {z : Fin (n + 1) → Z | ε / 2 ≤ |((n + 1 : ℝ)⁻¹) *
          (∑ i : Fin (n + 1), obsInfoOne θ₀ (z i) pab.1 pab.2) -
          fisherInfo θ₀ pab.1 pab.2|} < δ_entry := by
    let C_ab : ℝ := ∫ x, (obsInfoOne θ₀ x pab.1 pab.2) ^ 2 ∂(P θ₀)
    have hlim : Tendsto (fun n : ℕ ↦ max C_ab 0 / ((n + 1 : ℝ) * (ε / 2) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have h1 : (fun n : ℕ ↦ max C_ab 0 / ((n + 1 : ℝ) * (ε / 2) ^ 2)) =
          fun n : ℕ ↦ (max C_ab 0 * ((ε / 2) ^ 2)⁻¹) * (n + 1 : ℝ)⁻¹ := by
        ext n; rw [div_eq_mul_inv, mul_inv]; ring
      rw [h1]
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := max C_ab 0 * ((ε / 2) ^ 2)⁻¹)).mul h0
    refine (hlim.eventually (gt_mem_nhds hδ_entry_pos)).mono fun n hn ↦ ?_
    rw [iidLaw_def, ← integral_obsInfoOne_eq_fisherInfo hreg hθ₀ htwice pab.1 pab.2]
    exact (measureReal_iid_avg_sub_integral_ge_le (hobs_meas pab.1 pab.2)
      (hobs_sq pab.1 pab.2) le_rfl n (half_pos hε)).trans_lt hn
  have hcheb_all : ∀ᶠ n : ℕ in atTop, ∀ pab : Fin d × Fin d,
      (iidLaw P (n + 1) θ₀).real
        {z : Fin (n + 1) → Z | ε / 2 ≤ |((n + 1 : ℝ)⁻¹) *
          (∑ i : Fin (n + 1), obsInfoOne θ₀ (z i) pab.1 pab.2) -
          fisherInfo θ₀ pab.1 pab.2|} < δ_entry :=
    eventually_all.mpr hcheb_entry
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmle_ev.and hcheb_all)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hmle_n, hcheb_n⟩ := hN n hn
  simp only [image_singleton, csSup_singleton] at hmle_n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let E_mle : Set (Fin (n + 1) → Z) :=
    {z | ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' z ≤ sampleDensity p (n + 1) ϑ z) ∧
      ‖mleSeq TT p (n + 1) z - θ₀‖ < δ_mle)}
  let E_M : Set (Fin (n + 1) → Z) :=
    {z | L_M ≤ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), M₂ (z i)}
  let E_obs : Set (Fin (n + 1) → Z) :=
    ⋃ pab : Fin d × Fin d,
      {z | ε / 2 ≤ |((n + 1 : ℝ)⁻¹) * (∑ i : Fin (n + 1), obsInfoOne θ₀ (z i) pab.1 pab.2) -
        fisherInfo θ₀ pab.1 pab.2|}
  have hsub : {z : Fin (n + 1) → Z |
      ε ≤ ‖((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
        (mleSeq TT p (n + 1)) z - fisherInfo θ₀‖} ⊆
      E_mle ∪ E_M ∪ E_obs := by
    intro z hz; by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨hz_mle, hz_M⟩, hz_obs⟩ := hnot
    dsimp only [E_mle, E_M, Set.mem_ofPred_eq] at hz_mle hz_M
    simp only [E_obs, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hz_obs
    push Not at hz_mle hz_M
    have hθ_cb : mleSeq TT p (n + 1) z ∈ Metric.closedBall θ₀ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hz_mle.2.le.trans (min_le_left _ _)
    have hθ_lt : ‖mleSeq TT p (n + 1) z - θ₀‖ < (ε / 2) / L_M :=
      hz_mle.2.trans_le (min_le_right _ _)
    have hentry (a b : Fin d) :
        |(((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z -
          fisherInfo θ₀) a b| < ε := by
      have hab0 := hz_obs (a, b)
      have hdiff_eq :
          (((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z -
            fisherInfo θ₀) a b =
          ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            (obsInfoOne (mleSeq TT p (n + 1) z) (z i) a b - obsInfoOne θ₀ (z i) a b)) +
          (((n + 1 : ℝ)⁻¹) * (∑ i : Fin (n + 1), obsInfoOne θ₀ (z i) a b) -
            fisherInfo θ₀ a b) := by
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, observedFisherMatrix_def,
          Matrix.sum_apply, Finset.sum_sub_distrib, mul_sub]
        ring
      have h1 : |(n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (obsInfoOne (mleSeq TT p (n + 1) z) (z i) a b - obsInfoOne θ₀ (z i) a b)| < ε / 2 := by
        have hn_nn : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
        have hsum_le : |∑ i : Fin (n + 1),
            (obsInfoOne (mleSeq TT p (n + 1) z) (z i) a b - obsInfoOne θ₀ (z i) a b)| ≤
            (∑ i : Fin (n + 1), M₂ (z i)) * ‖mleSeq TT p (n + 1) z - θ₀‖ := by
          calc |∑ i : Fin (n + 1),
                (obsInfoOne (mleSeq TT p (n + 1) z) (z i) a b - obsInfoOne θ₀ (z i) a b)|
              ≤ ∑ i : Fin (n + 1),
                  |obsInfoOne (mleSeq TT p (n + 1) z) (z i) a b - obsInfoOne θ₀ (z i) a b| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin (n + 1), M₂ (z i) * ‖mleSeq TT p (n + 1) z - θ₀‖ :=
                Finset.sum_le_sum fun i _ ↦ hlip_obs (z i) (mleSeq TT p (n + 1) z) hθ_cb a b
            _ = (∑ i : Fin (n + 1), M₂ (z i)) * ‖mleSeq TT p (n + 1) z - θ₀‖ := by
                rw [Finset.sum_mul]
        calc |(n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
              (obsInfoOne (mleSeq TT p (n + 1) z) (z i) a b - obsInfoOne θ₀ (z i) a b)|
            = (n + 1 : ℝ)⁻¹ * |∑ i : Fin (n + 1),
                (obsInfoOne (mleSeq TT p (n + 1) z) (z i) a b - obsInfoOne θ₀ (z i) a b)| := by
              rw [abs_mul, abs_of_nonneg hn_nn]
          _ ≤ (n + 1 : ℝ)⁻¹ * ((∑ i : Fin (n + 1), M₂ (z i)) *
                ‖mleSeq TT p (n + 1) z - θ₀‖) :=
              mul_le_mul_of_nonneg_left hsum_le hn_nn
          _ = ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), M₂ (z i)) * ‖mleSeq TT p (n + 1) z - θ₀‖ := by
              ring
          _ ≤ L_M * ‖mleSeq TT p (n + 1) z - θ₀‖ :=
              mul_le_mul_of_nonneg_right hz_M.le (norm_nonneg _)
          _ < L_M * ((ε / 2) / L_M) := mul_lt_mul_of_pos_left hθ_lt hL_M_pos
          _ = ε / 2 := by field_simp [hL_M_pos.ne']
      rw [hdiff_eq]
      exact lt_of_lt_of_eq ((abs_add_le _ _).trans_lt (add_lt_add h1 hab0)) (add_halves ε)
    have hnorm_lt : ‖((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
        (mleSeq TT p (n + 1)) z - fisherInfo θ₀‖ < ε :=
      (Matrix.norm_lt_iff hε).mpr fun a b ↦ by
        simpa only [Real.norm_eq_abs] using hentry a b
    exact not_lt_of_ge (Set.mem_ofPred.mp hz) hnorm_lt
  have hp_M : (iidLaw P (n + 1) θ₀).real E_M < δ_prob / 3 := by
    let f_M : (Fin (n + 1) → Z) → ℝ := fun z ↦ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), M₂ (z i)
    have hf_M_nn : ∀ z, 0 ≤ f_M z := fun z ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hM₂_nn (z i))
    have hf_M_int : Integrable f_M (iidLaw P (n + 1) θ₀) := by
      refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ ?_) _
      rw [iidLaw_def]
      exact ((memLp_one_iff_integrable.mpr hM₂_int).comp_measurePreserving
        (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P θ₀) i)).integrable le_rfl
    have hf_M_exp : ∫ z, f_M z ∂(iidLaw P (n + 1) θ₀) = ∫ x, M₂ x ∂(P θ₀) := by
      have hterm (i : Fin (n + 1)) :
          ∫ z, M₂ (z i) ∂(iidLaw P (n + 1) θ₀) = ∫ x, M₂ x ∂(P θ₀) :=
        integral_iidLaw_eval i hM₂_meas
      have hint_term (i : Fin (n + 1)) :
          Integrable (fun z ↦ M₂ (z i)) (iidLaw P (n + 1) θ₀) := by
        rw [iidLaw_def]
        exact ((memLp_one_iff_integrable.mpr hM₂_int).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P θ₀) i)).integrable le_rfl
      dsimp only [f_M]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hn_pos : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hn_pos]
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf_M_nn) hf_M_int L_M
    have hmark_real : (iidLaw P (n + 1) θ₀).real E_M ≤ (∫ x, M₂ x ∂(P θ₀)) / L_M := by
      have h1 : L_M * (iidLaw P (n + 1) θ₀).real E_M ≤ ∫ x, M₂ x ∂(P θ₀) := by
        simpa only [E_M, f_M, Set.mem_ofPred_eq, Measure.real, hf_M_exp] using hmark
      exact (le_div_iff₀' hL_M_pos).mpr h1
    exact hmark_real.trans_lt hmarkov_lt
  have hp_obs : (iidLaw P (n + 1) θ₀).real E_obs < δ_prob / 3 := by
    have hle : (iidLaw P (n + 1) θ₀).real E_obs ≤ ∑ pab : Fin d × Fin d,
        (iidLaw P (n + 1) θ₀).real {z | ε / 2 ≤ |((n + 1 : ℝ)⁻¹) *
          (∑ i : Fin (n + 1), obsInfoOne θ₀ (z i) pab.1 pab.2) -
          fisherInfo θ₀ pab.1 pab.2|} :=
      measureReal_iUnion_fintype_le _
    have hlt : ∑ pab : Fin d × Fin d, (iidLaw P (n + 1) θ₀).real
        {z | ε / 2 ≤ |((n + 1 : ℝ)⁻¹) *
          (∑ i : Fin (n + 1), obsInfoOne θ₀ (z i) pab.1 pab.2) -
          fisherInfo θ₀ pab.1 pab.2|} < ∑ _ : Fin d × Fin d, δ_entry :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun pab _ ↦ hcheb_n pab
    have hsum_eq : ∑ _ : Fin d × Fin d, δ_entry = δ_prob / 3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [δ_entry, N_card]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      push_cast
      field_simp [hd_ne]
    linarith only [hle, hlt, hsum_eq]
  refine (measureReal_mono hsub).trans_lt ?_
  have hun : (iidLaw P (n + 1) θ₀).real (E_mle ∪ E_M ∪ E_obs) ≤
      (iidLaw P (n + 1) θ₀).real E_mle + (iidLaw P (n + 1) θ₀).real E_M +
        (iidLaw P (n + 1) θ₀).real E_obs := by
    linarith only [
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E_mle ∪ E_M) E_obs,
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) E_mle E_M]
  linarith only [hun, hmle_n, hp_M, hp_obs]

omit [MeasurableSpace Z] in
private lemma isHermitian_observedFisher_div
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hsymm_obs : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ z, (obsInfoOne θ z).IsSymm)
    {n : ℕ} {z : Fin (n + 1) → Z} (hcb : mleSeq TT p (n + 1) z ∈ Metric.closedBall θ₀ r₀) :
    (((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
      (mleSeq TT p (n + 1)) z).IsHermitian := by
  have hsym : (((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
      (mleSeq TT p (n + 1)) z).IsSymm := by
    rw [observedFisherMatrix_def]
    exact (isSymm_sum Finset.univ _ fun i _ ↦ hsymm_obs _ hcb (z i)).smul _
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hsym.eq

private lemma tendsto_prob_of_observedFisher_good
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    (obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ)
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (P_bad : (n : ℕ) → Set (Fin (n + 1) → Z))
    (hgood : ∀ᶠ n : ℕ in atTop, ∀ z : Fin (n + 1) → Z,
      (∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' z ≤ sampleDensity p (n + 1) ϑ z) →
      ‖mleSeq TT p (n + 1) z - θ₀‖ < ρ →
      ‖((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
        (mleSeq TT p (n + 1)) z - fisherInfo θ₀‖ < η →
      z ∉ P_bad n) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real (P_bad n)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  rw [Metric.tendsto_atTop]; intro δ_prob hδ_prob
  have hmle_ev := (tendsto_unif_mle_exists_and_close_compact hreg
    isCompact_singleton (singleton_subset_iff.mpr hθ₀) hρ).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 2))
  have hj_ev := (tendsto_prob_observedFisher_div hreg hθ₀ htwice hη).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmle_ev.and (hj_ev.and hgood))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hmle_n, hj_n, hgood_n⟩ := hN n hn
  simp only [image_singleton, csSup_singleton] at hmle_n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let E₁ : Set (Fin (n + 1) → Z) :=
    {z | ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' z ≤ sampleDensity p (n + 1) ϑ z) ∧
      ‖mleSeq TT p (n + 1) z - θ₀‖ < ρ)}
  let E₂ : Set (Fin (n + 1) → Z) :=
    {z | η ≤ ‖((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
      (mleSeq TT p (n + 1)) z - fisherInfo θ₀‖}
  have hsub : P_bad n ⊆ E₁ ∪ E₂ := by
    intro z hz; by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨hz1, hz2⟩ := hnot
    dsimp only [E₁, E₂, Set.mem_ofPred_eq] at hz1 hz2
    push Not at hz1 hz2
    exact hgood_n z hz1.1 hz1.2 hz2 hz
  refine (measureReal_mono hsub).trans_lt ?_
  have hun : (iidLaw P (n + 1) θ₀).real (E₁ ∪ E₂) ≤
      (iidLaw P (n + 1) θ₀).real E₁ + (iidLaw P (n + 1) θ₀).real E₂ :=
    measureReal_union_le (μ := iidLaw P (n + 1) θ₀) E₁ E₂
  linarith only [hun, hmle_n, hj_n]

private lemma tendsto_prob_of_observedFisher_nhds
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    (obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ)
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {δ : ℝ} (hδ : 0 < δ)
    (P_bad : (n : ℕ) → Set (Fin (n + 1) → Z))
    (hgood : ∀ (n : ℕ) (z : Fin (n + 1) → Z),
      let JBar := ((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
        (mleSeq TT p (n + 1)) z
      JBar.PosDef →
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (CFC.sqrt (fisherInfo θ₀) * (CFC.sqrt JBar)⁻¹ - 1)‖ < δ →
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (CFC.sqrt JBar * (CFC.sqrt (fisherInfo θ₀))⁻¹ - 1)‖ < δ →
      z ∉ P_bad n) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real (P_bad n)) atTop (𝓝 0) := by
  have hI₀ : (fisherInfo θ₀).PosDef := hreg.posDef_fisherInfo θ₀ hθ₀
  obtain ⟨r₀, hr₀_pos, _, _, hsymm_obs, _⟩ := htwice.exists_nhds_twiceDiff
  obtain ⟨η, hη_pos, hη⟩ := cfc_sqrt_isHermitian_nhds hI₀ δ hδ
  refine tendsto_prob_of_observedFisher_good hreg hθ₀ obsInfoOne htwice hr₀_pos hη_pos _
    (Eventually.of_forall fun n z _ hdist hJ ↦ ?_)
  have hθ_cb : mleSeq TT p (n + 1) z ∈ Metric.closedBall θ₀ r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist.le
  have hJBar_herm := isHermitian_observedFisher_div (TT := TT) (p := p) hsymm_obs hθ_cb
  obtain ⟨hpd, hL, hR, _⟩ := hη _ hJBar_herm hJ
  exact hgood n z hpd hL hR

/-- **Asymptotic positive definiteness of the observed Fisher information**: under
`IsRegularIIDModel` and `HasTwiceDiffLikelihood` at `θ₀ ∈ TT`,
`(observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z).PosDef` holds with
`iidLaw P (n + 1) θ₀`-probability tending to `1`. -/
theorem tendsto_prob_observedFisher_posDef
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z |
        ¬ (observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z).PosDef})
      atTop (𝓝 0) := by
  refine tendsto_prob_of_observedFisher_nhds hreg hθ₀ obsInfoOne htwice zero_lt_one _
    fun n z hpd _ _ hnot ↦ ?_
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hJ_eq : observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z =
      (n + 1 : ℝ) • (((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
        (mleSeq TT p (n + 1)) z) := by
    rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  exact hnot (hJ_eq ▸ hpd.smul hn_pos)

/-- Convergence in probability of `CFC.sqrt (fisherInfo θ₀) * (CFC.sqrt JBar)⁻¹` to `1` in
operator norm, where `JBar = (n + 1)⁻¹ • J_{z^{n+1}}`. -/
theorem tendsto_prob_cfc_sqrt_mul_inv_cfc_sqrt_observedFisher
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z |
        ε ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (CFC.sqrt (fisherInfo θ₀) *
            (CFC.sqrt (((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
              (mleSeq TT p (n + 1)) z))⁻¹ - 1)‖}) atTop (𝓝 0) :=
  tendsto_prob_of_observedFisher_nhds hreg hθ₀ obsInfoOne htwice hε _
    fun _ _ _ hL _ ↦ not_le_of_gt hL

/-- Convergence in probability of `CFC.sqrt JBar * (CFC.sqrt (fisherInfo θ₀))⁻¹` to `1` in
operator norm, where `JBar = (n + 1)⁻¹ • J_{z^{n+1}}`. -/
theorem tendsto_prob_cfc_sqrt_observedFisher_mul_inv_cfc_sqrt
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z |
        ε ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (CFC.sqrt (((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
            (mleSeq TT p (n + 1)) z) * (CFC.sqrt (fisherInfo θ₀))⁻¹ - 1)‖}) atTop (𝓝 0) :=
  tendsto_prob_of_observedFisher_nhds hreg hθ₀ obsInfoOne htwice hε _
    fun _ _ _ _ hR ↦ not_le_of_gt hR

/-- Eventually with `iidLaw P (n + 1) θ₀`-probability tending to `1`, the observed-information
local perturbation `mleSeq + (CFC.sqrt J)⁻¹ u` lies inside `TT` uniformly over any compact
`𝒰 ⊆ ℝ^d`. -/
theorem tendsto_prob_observed_shift_notMem_paramSet
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {𝒰 : Set (EuclideanSpace ℝ (Fin d))} (h𝒰_comp : IsCompact 𝒰) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z | ∃ u ∈ 𝒰,
        mleSeq TT p (n + 1) z +
          ((CFC.sqrt (observedFisherMatrix obsInfoOne (n + 1)
            (mleSeq TT p (n + 1)) z))⁻¹).toEuclideanLin u ∉ TT}) atTop (𝓝 0) := by
  have hI₀ : (fisherInfo θ₀).PosDef := hreg.posDef_fisherInfo θ₀ hθ₀
  obtain ⟨r₀, hr₀_pos, hball₀, _, hsymm_obs, _⟩ := htwice.exists_nhds_twiceDiff
  obtain ⟨η, hη_pos, hη⟩ := cfc_sqrt_isHermitian_nhds hI₀ 1 zero_lt_one
  obtain ⟨R_𝒰, _, hR_𝒰⟩ := h𝒰_comp.isBounded.exists_pos_norm_le
  let C_op : ℝ := ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))⁻¹‖ + 1
  have hC_op_pos : 0 < C_op := by positivity
  have hrad_ev : ∀ᶠ n : ℕ in atTop, C_op * R_𝒰 / (n + 1 : ℝ).sqrt ≤ r₀ / 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ C_op * R_𝒰 / (n + 1 : ℝ).sqrt) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
    exact hlim.eventually (Iic_mem_nhds (half_pos hr₀_pos))
  refine tendsto_prob_of_observedFisher_good hreg hθ₀ obsInfoOne htwice
    (half_pos hr₀_pos) hη_pos _ ?_
  refine hrad_ev.mono fun n hrad_n z _ hdist hJ ↦ ?_
  rintro ⟨u, hu, hnot_mem⟩
  have hθ_cb : mleSeq TT p (n + 1) z ∈ Metric.closedBall θ₀ r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hdist.le.trans (half_lt_self hr₀_pos).le
  let J := observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z
  let JBar := ((n + 1 : ℝ)⁻¹) • J
  have hJBar_herm : JBar.IsHermitian := isHermitian_observedFisher_div hsymm_obs hθ_cb
  obtain ⟨hJBar_pd, _, _, hJBar_op⟩ := hη JBar hJBar_herm hJ
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hJ_eq : J = (n + 1 : ℝ) • JBar := by
    dsimp only [JBar]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hinv_eq : (CFC.sqrt J)⁻¹ = ((n + 1 : ℝ).sqrt)⁻¹ • (CFC.sqrt JBar)⁻¹ := by
    rw [hJ_eq]; exact inv_cfc_sqrt_smul hn_pos hJBar_pd
  have hlin_eq : ((CFC.sqrt J)⁻¹).toEuclideanLin u =
      ((n + 1 : ℝ).sqrt)⁻¹ • ((CFC.sqrt JBar)⁻¹).toEuclideanLin u := by
    rw [hinv_eq]
    exact PiLp.ext fun a ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hn_sqrt_pos : 0 < (n + 1 : ℝ).sqrt := by positivity
  have hshift_norm : ‖((CFC.sqrt J)⁻¹).toEuclideanLin u‖ ≤ r₀ / 2 := by
    rw [hlin_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_sqrt_pos]
    have h1 : ‖((CFC.sqrt JBar)⁻¹).toEuclideanLin u‖ ≤ C_op * R_𝒰 := by
      have hle := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt JBar)⁻¹) u
      rw [Matrix.toEuclideanCLM_apply] at hle
      exact hle.trans (mul_le_mul hJBar_op (hR_𝒰 u hu) (norm_nonneg u) hC_op_pos.le)
    calc ((n + 1 : ℝ).sqrt)⁻¹ * ‖((CFC.sqrt JBar)⁻¹).toEuclideanLin u‖
        ≤ ((n + 1 : ℝ).sqrt)⁻¹ * (C_op * R_𝒰) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_sqrt_pos.le)
      _ = C_op * R_𝒰 / (n + 1 : ℝ).sqrt := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ r₀ / 2 := hrad_n
  have hmem_ball : mleSeq TT p (n + 1) z + ((CFC.sqrt J)⁻¹).toEuclideanLin u ∈
      Metric.closedBall θ₀ r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖mleSeq TT p (n + 1) z + ((CFC.sqrt J)⁻¹).toEuclideanLin u - θ₀‖ ≤
        ‖mleSeq TT p (n + 1) z - θ₀‖ + ‖((CFC.sqrt J)⁻¹).toEuclideanLin u‖ := by
      simpa [sub_add_eq_add_sub] using
        norm_add_le (mleSeq TT p (n + 1) z - θ₀) (((CFC.sqrt J)⁻¹).toEuclideanLin u)
    exact htri.trans (by linarith only [hdist, hshift_norm])
  exact hnot_mem (hball₀ hmem_ball)

end ObservedFisherConsistency

/-! ### 2. Possibilistic Bernstein-von Mises Theorem (Display 2) -/

section PossibilisticBvMDisplay2

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- **Possibilistic Bernstein-von Mises Theorem (Display 2 of Theorem 3, `arXiv:2507.09007v2`)**:
under `IsRegularIIDModel` and `HasTwiceDiffLikelihood` at `θ₀ ∈ TT`, for any compact set
`𝒰 ⊆ ℝ^d`, `possibilisticIMContourOnTT TT P p (n + 1) z (θ̂_{z^{n+1}} + J_{z^{n+1}}^{-1/2} u)`
converges in `iidLaw P (n + 1) θ₀`-probability uniformly over `u ∈ 𝒰` to
`stdGaussianIMContour u`. -/
theorem possibilistic_bernstein_von_mises_observed
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {𝒰 : Set (EuclideanSpace ℝ (Fin d))} (h𝒰_comp : IsCompact 𝒰)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z | ∃ u ∈ 𝒰,
        ε ≤ |possibilisticIMContourOnTT TT P p (n + 1) z
          (mleSeq TT p (n + 1) z +
            ((CFC.sqrt (observedFisherMatrix obsInfoOne (n + 1)
              (mleSeq TT p (n + 1)) z))⁻¹).toEuclideanLin u) -
          stdGaussianIMContour u|}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  have hI₀ : (fisherInfo θ₀).PosDef := hreg.posDef_fisherInfo θ₀ hθ₀
  obtain ⟨r₀, hr₀_pos, hball₀, _, hsymm_obs, _⟩ := htwice.exists_nhds_twiceDiff
  obtain ⟨R_𝒰, hR_𝒰_pos, hR_𝒰⟩ := h𝒰_comp.isBounded.exists_pos_norm_le
  obtain ⟨δ_cdf, hδ_cdf_pos, hδ_cdf⟩ :=
    Metric.uniformContinuous_iff.mp (uniformContinuous_one_sub_cdf_chiSquared d)
      (ε / 2) (half_pos hε)
  let K_loc : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall θ₀ (r₀ / 2)
  have hK_loc_comp : IsCompact K_loc := isCompact_closedBall _ _
  have hK_loc_sub : K_loc ⊆ TT :=
    (Metric.closedBall_subset_closedBall (half_lt_self hr₀_pos).le).trans hball₀
  obtain ⟨C_eff, _, heff⟩ := measureReal_iid_norm_efficientScoreSeq_ge_le hreg
    (singleton_subset_iff.mpr hθ₀) isCompact_singleton
  let C_sqrtI₀ : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))‖ + 1
  have hC_sqrtI₀_pos : 0 < C_sqrtI₀ := by positivity
  let C_op : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))⁻¹‖ + 1
  have hC_op_pos : 0 < C_op := by positivity
  let η_mat : ℝ := min (1 / (4 * R_𝒰)) ((δ_cdf / 4) / (2 * R_𝒰 * (2 * R_𝒰 + 2)))
  have hη_mat_pos : 0 < η_mat := lt_min (by positivity) (by positivity)
  obtain ⟨η_J, hη_J_pos, hη_J⟩ := cfc_sqrt_isHermitian_nhds hI₀ η_mat hη_mat_pos
  let η_lin : ℝ := min (1 / (4 * C_sqrtI₀)) ((δ_cdf / 4) / (2 * C_sqrtI₀ * (2 * R_𝒰 + 2)))
  have hη_lin_pos : 0 < η_lin := lt_min (by positivity) (by positivity)
  rw [Metric.tendsto_atTop]; intro δ_prob hδ_prob
  let M_Δ : ℝ := Real.sqrt (7 * C_eff / δ_prob) + 1
  have hMΔ_pos : 0 < M_Δ := by positivity
  have hΔ_lt : C_eff / M_Δ ^ 2 < δ_prob / 6 := by
    have hsq : 7 * C_eff / δ_prob < M_Δ ^ 2 := by
      have hs0 : Real.sqrt (7 * C_eff / δ_prob) ^ 2 = 7 * C_eff / δ_prob :=
        Real.sq_sqrt (by positivity)
      dsimp [M_Δ]; nlinarith [Real.sqrt_nonneg (7 * C_eff / δ_prob)]
    rcases eq_or_lt_of_le (show 0 ≤ C_eff by positivity) with h0 | hpos
    · rw [← h0, zero_div]; positivity
    · calc C_eff / M_Δ ^ 2 ≤ C_eff / (7 * C_eff / δ_prob) :=
            div_le_div_of_nonneg_left hpos.le (by positivity) hsq.le
        _ < δ_prob / 6 := by
            rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hpos hδ_prob]
  let R_w : ℝ := M_Δ + 1 + C_op * R_𝒰
  have hR_w_pos : 0 < R_w := by positivity
  have hwilks_ev := tendsto_unif_possibilisticIMContour_sub_chiSquared hreg
    hK_loc_comp hK_loc_sub (ε := ε / 2) (half_pos hε)
  have hmle_ev := (tendsto_unif_mle_exists_and_close_compact hreg
    isCompact_singleton (singleton_subset_iff.mpr hθ₀) (half_pos hr₀_pos)).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 6))
  have hj_ev := (tendsto_prob_observedFisher_div hreg hθ₀ htwice hη_J_pos).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 6))
  have hlin_ev := (tendsto_prob_sqrt_mle_sub_efficientScoreSeq hreg hθ₀ hη_lin_pos).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 6))
  have hshift_ev := (tendsto_prob_sampleDeviance_local_shift hreg
    hθ₀ (R := R_w) (half_pos hδ_cdf_pos)).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 6))
  have hrad_ev : ∀ᶠ n : ℕ in atTop, R_w / (n + 1 : ℝ).sqrt ≤ r₀ / 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ R_w / (n + 1 : ℝ).sqrt) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
    exact hlim.eventually (Iic_mem_nhds (half_pos hr₀_pos))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hwilks_ev.and (hmle_ev.and (hj_ev.and (hlin_ev.and (hshift_ev.and hrad_ev)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hwilks_n, hmle_n, hj_n, hlin_n, hshift_n, hrad_n⟩ := hN n hn
  simp only [image_singleton, csSup_singleton] at hmle_n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let E_mle : Set (Fin (n + 1) → Z) :=
    {z | ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' z ≤ sampleDensity p (n + 1) ϑ z) ∧
      ‖mleSeq TT p (n + 1) z - θ₀‖ < r₀ / 2)}
  let E_J : Set (Fin (n + 1) → Z) :=
    {z | η_J ≤ ‖((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
      (mleSeq TT p (n + 1)) z - fisherInfo θ₀‖}
  let E_lin : Set (Fin (n + 1) → Z) :=
    {z | η_lin ≤ ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) -
      efficientScoreSeq score fisherInfo (n + 1) θ₀ z‖}
  let E_Δ : Set (Fin (n + 1) → Z) :=
    {z | M_Δ ≤ ‖efficientScoreSeq score fisherInfo (n + 1) θ₀ z‖}
  let E_shift : Set (Fin (n + 1) → Z) :=
    {z | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_w,
      δ_cdf / 2 ≤ |sampleDeviance TT p (n + 1) z (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • w) -
        ⟪w - efficientScoreSeq score fisherInfo (n + 1) θ₀ z,
          (fisherInfo θ₀).toEuclideanLin
            (w - efficientScoreSeq score fisherInfo (n + 1) θ₀ z)⟫|}
  have hsub : {z : Fin (n + 1) → Z | ∃ u ∈ 𝒰,
      ε ≤ |possibilisticIMContourOnTT TT P p (n + 1) z
        (mleSeq TT p (n + 1) z +
          ((CFC.sqrt (observedFisherMatrix obsInfoOne (n + 1)
            (mleSeq TT p (n + 1)) z))⁻¹).toEuclideanLin u) -
        stdGaussianIMContour u|} ⊆ E_mle ∪ E_J ∪ E_lin ∪ E_Δ ∪ E_shift := by
    rintro z ⟨u, hu, hge⟩
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨hz_mle, hz_J⟩, hz_lin⟩, hz_Δ⟩, hz_shift⟩ := hnot
    dsimp only [E_mle, E_J, E_lin, E_Δ, Set.mem_ofPred_eq] at hz_mle hz_J hz_lin hz_Δ
    dsimp only [E_shift, Set.mem_ofPred_eq] at hz_shift
    push Not at hz_mle hz_J hz_lin hz_Δ hz_shift
    have hθ_cb : mleSeq TT p (n + 1) z ∈ Metric.closedBall θ₀ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hz_mle.2.le.trans (half_lt_self hr₀_pos).le
    let J := observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z
    let JBar := ((n + 1 : ℝ)⁻¹) • J
    have hJBar_herm : JBar.IsHermitian := isHermitian_observedFisher_div hsymm_obs hθ_cb
    obtain ⟨hJBar_pd, hJBar_mat, _, hJBar_op⟩ := hη_J JBar hJBar_herm hz_J
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hn_sqrt_pos : 0 < (n + 1 : ℝ).sqrt := by positivity
    have hJ_eq : J = (n + 1 : ℝ) • JBar := by
      dsimp only [JBar]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    have hinv_eq : (CFC.sqrt J)⁻¹ = ((n + 1 : ℝ).sqrt)⁻¹ • (CFC.sqrt JBar)⁻¹ := by
      rw [hJ_eq]; exact inv_cfc_sqrt_smul hn_pos hJBar_pd
    have hlin_eq : ((CFC.sqrt J)⁻¹).toEuclideanLin u =
        ((n + 1 : ℝ).sqrt)⁻¹ • ((CFC.sqrt JBar)⁻¹).toEuclideanLin u := by
      rw [hinv_eq]
      exact PiLp.ext fun a ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    let Δ := efficientScoreSeq score fisherInfo (n + 1) θ₀ z
    let w : EuclideanSpace ℝ (Fin d) :=
      (n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) + ((CFC.sqrt JBar)⁻¹).toEuclideanLin u
    let ϑ : EuclideanSpace ℝ (Fin d) := θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • w
    have hϑ_eq : ϑ = mleSeq TT p (n + 1) z + ((CFC.sqrt J)⁻¹).toEuclideanLin u := by
      dsimp only [ϑ, w]
      rw [smul_add, smul_smul, inv_mul_cancel₀ hn_sqrt_pos.ne', one_smul, ← hlin_eq]
      abel
    have hw_norm : ‖w‖ ≤ R_w := by
      have h1 : ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀)‖ ≤ M_Δ + 1 := by
        have htri : ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀)‖ ≤
            ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) - Δ‖ + ‖Δ‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le ((n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) - Δ) Δ
        have hlin_le1 : ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) - Δ‖ ≤ 1 := by
          have h1' : C_sqrtI₀ * η_lin ≤ 1 / 4 := by
            calc C_sqrtI₀ * η_lin ≤ C_sqrtI₀ * (1 / (4 * C_sqrtI₀)) :=
                  mul_le_mul_of_nonneg_left (min_le_left _ _) hC_sqrtI₀_pos.le
              _ = 1 / 4 := by field_simp [hC_sqrtI₀_pos.ne']
          have h2' : 1 ≤ C_sqrtI₀ := by
            dsimp [C_sqrtI₀]
            linarith only [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀)))]
          have h3' : η_lin ≤ 1 / 4 := by nlinarith only [h1', h2', hη_lin_pos]
          linarith only [hz_lin, h3']
        linarith only [htri, hlin_le1, hz_Δ]
      have h2 : ‖((CFC.sqrt JBar)⁻¹).toEuclideanLin u‖ ≤ C_op * R_𝒰 := by
        have hle := ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt JBar)⁻¹) u
        rw [Matrix.toEuclideanCLM_apply] at hle
        exact hle.trans (mul_le_mul hJBar_op (hR_𝒰 u hu) (norm_nonneg u) hC_op_pos.le)
      exact (norm_add_le _ _).trans (by dsimp only [R_w]; linarith only [h1, h2])
    have hw_mem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_w := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hw_norm
    have hϑ_mem : ϑ ∈ K_loc := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hstep : ‖((n + 1 : ℝ).sqrt)⁻¹ • w‖ ≤ r₀ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_sqrt_pos]
        calc ((n + 1 : ℝ).sqrt)⁻¹ * ‖w‖ ≤ ((n + 1 : ℝ).sqrt)⁻¹ * R_w :=
              mul_le_mul_of_nonneg_left hw_norm (inv_nonneg.mpr hn_sqrt_pos.le)
          _ = R_w / (n + 1 : ℝ).sqrt := by rw [div_eq_mul_inv, mul_comm]
          _ ≤ r₀ / 2 := hrad_n
      simpa only [ϑ, add_sub_cancel_left] using hstep
    have hwilks := hwilks_n z ϑ hϑ_mem
    have hdev_err := hz_shift w hw_mem
    let a : EuclideanSpace ℝ (Fin d) := (CFC.sqrt (fisherInfo θ₀)).toEuclideanLin (w - Δ)
    have ha_sq : ‖a‖ ^ 2 = ⟪w - Δ, (fisherInfo θ₀).toEuclideanLin (w - Δ)⟫ :=
      norm_sq_cfc_sqrt_toEuclideanLin hI₀ (w - Δ)
    have ha_sub_u_eq : a - u =
        (CFC.sqrt (fisherInfo θ₀)).toEuclideanLin
          ((n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) - Δ) +
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt (fisherInfo θ₀) * (CFC.sqrt JBar)⁻¹ - 1)) u := by
      have hsplit : w - Δ = ((n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) - Δ) +
          ((CFC.sqrt JBar)⁻¹).toEuclideanLin u := by
        dsimp only [w]; abel
      have hmat : (CFC.sqrt (fisherInfo θ₀)).toEuclideanLin (((CFC.sqrt JBar)⁻¹).toEuclideanLin u) -
          u = (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (fisherInfo θ₀) * (CFC.sqrt JBar)⁻¹ - 1)) u :=
        PiLp.ext fun i ↦ by
          simp [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec_mulVec]
      dsimp only [a]
      rw [hsplit, map_add, add_sub_assoc, hmat]
    have ha_sub_u_norm : ‖a - u‖ ≤ C_sqrtI₀ * η_lin + η_mat * R_𝒰 := by
      have h1 : ‖(CFC.sqrt (fisherInfo θ₀)).toEuclideanLin
          ((n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) - Δ)‖ ≤ C_sqrtI₀ * η_lin := by
        have hle := ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀)))
          ((n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) - Δ)
        rw [Matrix.toEuclideanCLM_apply] at hle
        exact hle.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hz_lin.le
          (norm_nonneg _) hC_sqrtI₀_pos.le)
      have h2 : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt (fisherInfo θ₀) * (CFC.sqrt JBar)⁻¹ - 1)) u‖ ≤ η_mat * R_𝒰 := by
        have hle := ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀) * (CFC.sqrt JBar)⁻¹ - 1)) u
        exact hle.trans (mul_le_mul hJBar_mat.le (hR_𝒰 u hu) (norm_nonneg u) hη_mat_pos.le)
      rw [ha_sub_u_eq]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hau_half : ‖a - u‖ ≤ 1 / 2 := by
      have h1 : C_sqrtI₀ * η_lin ≤ 1 / 4 := by
        calc C_sqrtI₀ * η_lin ≤ C_sqrtI₀ * (1 / (4 * C_sqrtI₀)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hC_sqrtI₀_pos.le
          _ = 1 / 4 := by field_simp [hC_sqrtI₀_pos.ne']
      have h2 : η_mat * R_𝒰 ≤ 1 / 4 := by
        calc η_mat * R_𝒰 ≤ (1 / (4 * R_𝒰)) * R_𝒰 :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hR_𝒰_pos.le
          _ = 1 / 4 := by field_simp [hR_𝒰_pos.ne']
      linarith only [ha_sub_u_norm, h1, h2]
    have hau_delta : ‖a - u‖ ≤ (δ_cdf / 4) / (2 * R_𝒰 + 2) := by
      have h1 : C_sqrtI₀ * η_lin ≤ (δ_cdf / 4) / (2 * (2 * R_𝒰 + 2)) := by
        calc C_sqrtI₀ * η_lin ≤ C_sqrtI₀ * ((δ_cdf / 4) / (2 * C_sqrtI₀ * (2 * R_𝒰 + 2))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hC_sqrtI₀_pos.le
          _ = (δ_cdf / 4) / (2 * (2 * R_𝒰 + 2)) := by field_simp [hC_sqrtI₀_pos.ne']
      have h2 : η_mat * R_𝒰 ≤ (δ_cdf / 4) / (2 * (2 * R_𝒰 + 2)) := by
        calc η_mat * R_𝒰 ≤ ((δ_cdf / 4) / (2 * R_𝒰 * (2 * R_𝒰 + 2))) * R_𝒰 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hR_𝒰_pos.le
          _ = (δ_cdf / 4) / (2 * (2 * R_𝒰 + 2)) := by field_simp [hR_𝒰_pos.ne']
      have h3 : (δ_cdf / 4) / (2 * (2 * R_𝒰 + 2)) + (δ_cdf / 4) / (2 * (2 * R_𝒰 + 2)) =
          (δ_cdf / 4) / (2 * R_𝒰 + 2) := by
        have hne : 2 * R_𝒰 + 2 ≠ 0 := by positivity
        field_simp [hne]; ring
      linarith only [ha_sub_u_norm, h1, h2, h3]
    have ha_sub_sq : |‖a‖ ^ 2 - ‖u‖ ^ 2| < δ_cdf / 2 := by
      have hnorm_a : ‖a‖ ≤ ‖a - u‖ + ‖u‖ := by
        simpa only [sub_add_cancel] using norm_add_le (a - u) u
      have hsum_bd : ‖a‖ + ‖u‖ ≤ 2 * R_𝒰 + 2 := by
        linarith only [hnorm_a, hau_half, hR_𝒰 u hu]
      have hprod : |‖a‖ ^ 2 - ‖u‖ ^ 2| = (‖a‖ + ‖u‖) * |‖a‖ - ‖u‖| := by
        rw [show ‖a‖ ^ 2 - ‖u‖ ^ 2 = (‖a‖ + ‖u‖) * (‖a‖ - ‖u‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg u))]
      have hle_prod : |‖a‖ ^ 2 - ‖u‖ ^ 2| ≤ (2 * R_𝒰 + 2) * ((δ_cdf / 4) / (2 * R_𝒰 + 2)) := by
        rw [hprod]
        exact mul_le_mul hsum_bd ((abs_norm_sub_norm_le a u).trans hau_delta)
          (abs_nonneg _) (by positivity)
      have h_eq : (2 * R_𝒰 + 2) * ((δ_cdf / 4) / (2 * R_𝒰 + 2)) = δ_cdf / 4 := by
        have hne : 2 * R_𝒰 + 2 ≠ 0 := by positivity
        field_simp [hne]
      linarith only [hle_prod, h_eq, hδ_cdf_pos]
    have hdev_u_err : |sampleDeviance TT p (n + 1) z ϑ - ‖u‖ ^ 2| < δ_cdf := by
      have htri : |sampleDeviance TT p (n + 1) z ϑ - ‖u‖ ^ 2| ≤
          |sampleDeviance TT p (n + 1) z ϑ - ‖a‖ ^ 2| + |‖a‖ ^ 2 - ‖u‖ ^ 2| :=
        abs_sub_le _ _ _
      rw [ha_sq] at htri ha_sub_sq
      have hdev1 : |sampleDeviance TT p (n + 1) z ϑ -
          ⟪w - Δ, (fisherInfo θ₀).toEuclideanLin (w - Δ)⟫| < δ_cdf / 2 := hdev_err
      linarith only [htri, hdev1, ha_sub_sq]
    have hcdf_err :
        |(1 - cdf (chiSquaredMeasure d) (sampleDeviance TT p (n + 1) z ϑ)) -
          stdGaussianIMContour u| < ε / 2 := by
      rw [stdGaussianIMContour_eq_one_sub_cdf_chiSquared u]
      simpa only [Real.dist_eq] using hδ_cdf (by simpa only [Real.dist_eq] using hdev_u_err)
    rw [← hϑ_eq] at hge
    have htri := (abs_sub_le (possibilisticIMContourOnTT TT P p (n + 1) z ϑ)
      (1 - cdf (chiSquaredMeasure d) (sampleDeviance TT p (n + 1) z ϑ))
      (stdGaussianIMContour u)).trans_lt (add_lt_add hwilks hcdf_err)
    exact not_lt_of_ge hge (lt_of_lt_of_eq htri (add_halves ε))
  have hp_Δ : (iidLaw P (n + 1) θ₀).real E_Δ < δ_prob / 6 :=
    (heff θ₀ (mem_singleton θ₀) n hMΔ_pos).trans_lt hΔ_lt
  refine (measureReal_mono hsub).trans_lt ?_
  have hun : (iidLaw P (n + 1) θ₀).real (E_mle ∪ E_J ∪ E_lin ∪ E_Δ ∪ E_shift) ≤
      (iidLaw P (n + 1) θ₀).real E_mle + (iidLaw P (n + 1) θ₀).real E_J +
        (iidLaw P (n + 1) θ₀).real E_lin + (iidLaw P (n + 1) θ₀).real E_Δ +
        (iidLaw P (n + 1) θ₀).real E_shift := by
    linarith only [
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E_mle ∪ E_J ∪ E_lin ∪ E_Δ) E_shift,
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E_mle ∪ E_J ∪ E_lin) E_Δ,
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E_mle ∪ E_J) E_lin,
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) E_mle E_J]
  linarith only [hun, hmle_n, hj_n, hlin_n, hp_Δ, hshift_n, hδ_prob]

/-- **`sSup` formulation of Display 2 (`possibilistic_bernstein_von_mises_observed_sSup`)**:
for any compact `𝒰 ⊆ ℝ^d`, the uniform distance
`sup_{u ∈ 𝒰} |π_{Z^{n+1}}(θ̂_{Z^{n+1}} + J_{Z^{n+1}}^{-1/2} u) - γ(u)|` converges to `0` in
`iidLaw P (n + 1) θ₀`-probability. -/
theorem possibilistic_bernstein_von_mises_observed_sSup
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {𝒰 : Set (EuclideanSpace ℝ (Fin d))} (h𝒰_comp : IsCompact 𝒰)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z | ε ≤ sSup ((fun u ↦
        |possibilisticIMContourOnTT TT P p (n + 1) z
          (mleSeq TT p (n + 1) z +
            ((CFC.sqrt (observedFisherMatrix obsInfoOne (n + 1)
              (mleSeq TT p (n + 1)) z))⁻¹).toEuclideanLin u) -
          stdGaussianIMContour u|) '' 𝒰)}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  rcases 𝒰.eq_empty_or_nonempty with rfl | h𝒰_ne
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    symm; rw [measureReal_eq_zero_iff]
    have hemp : {z : Fin (n + 1) → Z | ε ≤ sSup ((fun u ↦
        |possibilisticIMContourOnTT TT P p (n + 1) z
          (mleSeq TT p (n + 1) z +
            ((CFC.sqrt (observedFisherMatrix obsInfoOne (n + 1)
              (mleSeq TT p (n + 1)) z))⁻¹).toEuclideanLin u) -
          stdGaussianIMContour u|) '' ∅)} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.image_empty, Real.sSup_empty,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    rw [hemp, measure_empty]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
    (possibilistic_bernstein_von_mises_observed hreg hθ₀ htwice h𝒰_comp (half_pos hε))
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz ⊢
  have hlt : ε / 2 < sSup ((fun u ↦ |possibilisticIMContourOnTT TT P p (n + 1) z
      (mleSeq TT p (n + 1) z +
        ((CFC.sqrt (observedFisherMatrix obsInfoOne (n + 1)
          (mleSeq TT p (n + 1)) z))⁻¹).toEuclideanLin u) -
      stdGaussianIMContour u|) '' 𝒰) :=
    (half_lt_self hε).trans_le hz
  obtain ⟨_, ⟨u, hu𝒰, rfl⟩, hu_gt⟩ := exists_lt_of_lt_csSup (h𝒰_ne.image _) hlt
  exact ⟨u, hu𝒰, hu_gt.le⟩

end PossibilisticBvMDisplay2

end Papers.arxiv_2507_09007
