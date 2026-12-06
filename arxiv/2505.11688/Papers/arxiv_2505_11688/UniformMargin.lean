module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11688.PointwiseMargin
public import Papers.arxiv_2505_11688.ResidualBounds

/-!
# Uniform Frobenius-Sphere Signed Margin Concentration and Exact Recovery

This module establishes the uniform high-probability signed margin lower bound across the unit
Frobenius sphere `frobeniusSphere r M`, the exact recovery corollary under zero past-state and
approximation residuals, the directional sub-Gaussian specialization, and a uniform attack-rate
counterexample for `arXiv:2505.11688v3`:
- **Measurable-event uniform signed margin bound**:
  `exists_measurableSet_signedMarginSum_ge_uniform` and `prob_signedMarginSum_ge_uniform`,
  covering `frobeniusSphere r M` at resolution `ε = q / (69408 * √τ * ν ^ 4)`, union-bounding
  `prob_attackFree_signedMarginSum_ge_fixed_of_lt` over the net with `δ / (2 * N.card)`, and
  intersecting with `prob_sum_norm_inputs_le` via
  `forall_frobeniusSphere_signedMarginSum_ge_of_isCover`.
- **Asymptotic and unshifted `log (1 / δ)` forms**:
  `exists_prob_signedMarginSum_ge_uniform` and `exists_prob_signedMarginSum_ge_uniform_of_half`,
  providing `Ω(T)` recovery-time thresholds matching `Eq. (56)` and `Eq. (57)`.
- **Directional input corollary and exact recovery**:
  `prob_signedMarginSum_ge_uniform_directional` and `prob_isL2Estimator_unique_of_zero_residuals`.
- **Uniform attack-probability counterexample**:
  `exists_neg_signedMarginSum_forall_without_attackProb`.

## Main declarations

- `exists_measurableSet_signedMarginSum_ge_uniform`, `prob_signedMarginSum_ge_uniform`,
  `exists_prob_signedMarginSum_ge_uniform`, `exists_prob_signedMarginSum_ge_uniform_of_half`,
  `exists_prob_signedMarginSum_ge_uniform_unshifted`,
  `prob_signedMarginSum_ge_uniform_directional`, `prob_isL2Estimator_unique_of_zero_residuals`,
  `exists_neg_signedMarginSum_forall_without_attackProb`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- `Theorem D.8`, `Eq. (56)`, `Eq. (57)`, `Eq. (60)`, and covering/margin steps in Appendix D:
  `exists_measurableSet_signedMarginSum_ge_uniform`, `prob_signedMarginSum_ge_uniform`,
  `exists_prob_signedMarginSum_ge_uniform`, `exists_prob_signedMarginSum_ge_uniform_of_half`,
  `exists_prob_signedMarginSum_ge_uniform_unshifted`,
  `prob_signedMarginSum_ge_uniform_directional`.
- `Theorem 3.3`, `Theorem D.1`, and Appendix D remark after `Theorem D.8`:
  `prob_isL2Estimator_unique_of_zero_residuals`.

## Formalization notes

- Omitted hypothesis in `Theorem D.8` (lines 1157–1167): `Assumption 2.8`
  (`HasBoundedAttackProb`) is omitted from the theorem statement even though `p` appears in
  `Eq. (56)` and `Eq. (57)`;
  `exists_neg_signedMarginSum_forall_without_attackProb` shows that without `HasBoundedAttackProb`
  the uniform positive-margin event is empty (`μ.real = 0`).
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### 1. Measurable-Event Uniform Signed Margin Concentration over the Frobenius Sphere -/

section UniformMarginConcentration

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by ext x; simp
    rw [hunion, Finset.sum_insert ha]
    exact (measureReal_union_le (f a) (⋃ i ∈ s, f i)).trans (add_le_add le_rfl ih)

private lemma exists_unit_frobeniusSphere {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) :
    ∃ Z₀ : Matrix (Fin r) (Fin M) ℝ, Z₀ ∈ frobeniusSphere r M := by
  let Z₀ : Matrix (Fin r) (Fin M) ℝ :=
    Matrix.of (fun i j ↦ if i.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0)
  have hsq : ‖Z₀‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum]
    have hi0 : (⟨0, hr⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
    have hj0 : (⟨0, hM⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hr⟩
      (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [Z₀, hne])
      (fun h ↦ absurd hi0 h),
      Finset.sum_eq_single ⟨0, hM⟩
        (fun j _ hj ↦ by
          have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [Z₀, hne])
        (fun h ↦ absurd hj0 h)]
    simp [Z₀]
  exact ⟨Z₀, mem_frobeniusSphere_iff.mpr (by nlinarith [norm_nonneg Z₀])⟩

private lemma covering_base_bounds {τ : ℕ} {ν q : ℝ} (hτ : 1 ≤ τ) (hq_pos : 0 < q) (hq_le1 : q ≤ 1)
    (hν_inv : 1 / Real.sqrt 2 ≤ ν) :
    let B := 4 * (τ : ℝ) * ν / q
    2 < B ∧ 1 + 2 / (q / (69408 * Real.sqrt τ * ν ^ 4)) ≤ B ^ 11 := by
  intro B
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hsqrt_τ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_τ_le : Real.sqrt τ ≤ (τ : ℝ) := by
    nlinarith only [hτ1, Real.sqrt_nonneg τ, Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) τ)]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hν_pos : 0 < ν := lt_of_lt_of_le (by positivity) hν_inv
  have hdiv_ge : 1 / Real.sqrt 2 ≤ ν / q := by
    rw [div_le_div_iff₀ hs2_pos hq_pos]
    calc 1 * q = q := one_mul q
      _ ≤ 1 := hq_le1
      _ ≤ ν * Real.sqrt 2 := (div_le_iff₀ hs2_pos).mp hν_inv
  have hB_ge : 2 * Real.sqrt 2 ≤ B := by
    have hmul := mul_le_mul hτ1 hdiv_ge (by positivity) (by positivity)
    have h2s2 : 4 * (1 * (1 / Real.sqrt 2)) = 2 * Real.sqrt 2 := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [hs2_pos.ne']; linarith
    calc 2 * Real.sqrt 2 = 4 * (1 * (1 / Real.sqrt 2)) := h2s2.symm
      _ ≤ 4 * ((τ : ℝ) * (ν / q)) := by linarith only [hmul]
      _ = B := by dsimp [B]; ring
  have hB_gt2 : 2 < B := by
    have hs : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith only [hB_ge, hs]
  have hB_sq : 8 ≤ B ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2) hB_ge 2
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt zero_le_two] at h
    linarith only [h]
  have hB_nn : 0 ≤ B := by linarith only [hB_gt2]
  have hB4 : 64 ≤ B ^ 4 := by nlinarith only [hB_sq]
  have hB6 : 512 ≤ B ^ 6 := by nlinarith only [hB_sq, hB4]
  have hB7 : 1024 ≤ B ^ 7 := by nlinarith only [hB6, hB_gt2]
  have h2eps_eq : 2 / (q / (69408 * Real.sqrt τ * ν ^ 4)) =
      138816 * Real.sqrt τ * ν ^ 4 / q := by
    field_simp [hq_pos.ne', hν_pos.ne', hsqrt_τ_pos.ne']; ring
  have hq3_le1 : q ^ 3 ≤ 1 := pow_le_one₀ hq_pos.le hq_le1
  have hq_inv : 1 / q ≤ 1 / q ^ 4 := by
    rw [div_le_div_iff₀ hq_pos (pow_pos hq_pos 4)]
    calc 1 * q ^ 4 = q * q ^ 3 := by ring
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left hq3_le1 hq_pos.le
      _ = 1 * q := by ring
  have hτ4 : Real.sqrt τ ≤ (τ : ℝ) ^ 4 :=
    hsqrt_τ_le.trans (le_self_pow₀ hτ1 (by norm_num))
  have hnum : 138816 * Real.sqrt τ * ν ^ 4 / q ≤ (138816 / 256) * B ^ 4 := by
    have hB4_eq : B ^ 4 = 256 * (τ : ℝ) ^ 4 * ν ^ 4 / q ^ 4 := by dsimp [B]; ring
    rw [hB4_eq, show 138816 * Real.sqrt τ * ν ^ 4 / q =
        (138816 * Real.sqrt τ * ν ^ 4) * (1 / q) by ring,
      show (138816 / 256) * (256 * (τ : ℝ) ^ 4 * ν ^ 4 / q ^ 4) =
        (138816 * (τ : ℝ) ^ 4 * ν ^ 4) * (1 / q ^ 4) by ring]
    refine mul_le_mul ?_ hq_inv (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτ4 (by norm_num)) (pow_nonneg hν_pos.le 4)
  refine ⟨hB_gt2, ?_⟩
  rw [h2eps_eq]
  have h1_le : (1 : ℝ) ≤ (1 / 64) * B ^ 4 := by linarith only [hB4]
  have hsum_le : 1 + 138816 * Real.sqrt τ * ν ^ 4 / q ≤ 1024 * B ^ 4 := by
    linarith only [h1_le, hnum, hB4]
  exact hsum_le.trans ((mul_le_mul_of_nonneg_right hB7 (by positivity)).trans_eq (by ring))

/-- Measurable-event witness for the uniform high-probability signed margin lower bound across
`frobeniusSphere r M` under `0 ∈ U`, `τ < T`, `IsExcitingBasis`, `HasNormSubgaussianInputs`,
`HasBoundedAttackProb`, and `δ ∈ Set.Ioc 0 1`. -/
theorem exists_measurableSet_signedMarginSum_ge_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m d r M τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p δ : ℝ}
    (h0 : 0 ∈ U) (hT : τ < T) (hBasis : IsExcitingBasis μ U φ u T Lφ lam)
    (hInputs : HasNormSubgaussianInputs μ U u T σu) (hAtt : HasBoundedAttackProb μ x₀ u w τ T p)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
          (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤ (T : ℝ)) :
    ∃ S : Set Ω, MeasurableSet S ∧ 1 - δ ≤ μ.real S ∧
      S ⊆ {ω | ∀ Z ∈ frobeniusSphere r M,
        (2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
            (144 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
          signedMarginSum
            (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} := by
  have := hInputs.isProbabilityMeasure
  by_cases hrM : r = 0 ∨ M = 0
  · refine ⟨Set.univ, MeasurableSet.univ, by rw [probReal_univ]; linarith [hδ.1], fun _ _ Z hZ ↦ ?_⟩
    obtain ⟨hr1, hM1⟩ := pos_of_mem_frobeniusSphere hZ
    omega
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero fun h ↦ hrM (Or.inl h)
    have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h ↦ hrM (Or.inr h)
    have hτ : 1 ≤ τ := hAtt.τ_pos
    have hlam := hBasis.lam_pos; have hLφ := hBasis.Lφ_pos; have hσu := hInputs.σu_pos
    let q : ℝ := 2 * (1 - p) ^ τ - 1
    let ν : ℝ := conditionRatio M τ Lφ σu lam
    obtain ⟨hq_pos, hq_le1⟩ := hAtt.two_mul_one_sub_pow_sub_one_bounds
    have hν_pos : 0 < ν := conditionRatio_pos hM hτ hLφ hσu hlam
    have hν_sq : (1 / 2 : ℝ) ≤ ν ^ 2 := half_le_conditionRatio_sq h0 hM hτ hT hBasis hInputs
    have hν8 : (1 / 16 : ℝ) ≤ ν ^ 8 := by
      have h4 : (1 / 4 : ℝ) ≤ ν ^ 4 := by nlinarith only [hν_sq]
      nlinarith only [h4]
    have hν_inv_sqrt2 : 1 / Real.sqrt 2 ≤ ν :=
      inv_sqrt_two_le_conditionRatio h0 hM hτ hT hBasis hInputs
    let ε : ℝ := q / (69408 * Real.sqrt τ * ν ^ 4)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_finset_isCover_frobeniusSphere r M hε_pos
    obtain ⟨Z₀, hZ₀⟩ := exists_unit_frobeniusSphere hr hM
    obtain ⟨Z₀', hZ₀'N, _⟩ := hN_cov Z₀ hZ₀
    have hN_pos : 1 ≤ N.card := Finset.card_pos.mpr ⟨Z₀', hZ₀'N⟩
    have hN_card_pos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN_pos
    let B : ℝ := 4 * (τ : ℝ) * ν / q
    obtain ⟨hB_gt2, h1_2eps⟩ := covering_base_bounds hτ hq_pos hq_le1 hν_inv_sqrt2
    have hδ_pos : 0 < δ := hδ.1
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
    have hrM_pos : 1 ≤ r * M := Nat.mul_pos hr hM
    have h2N_le : 2 * (N.card : ℝ) ≤ B ^ (12 * (r * M)) := by
      have hN11 : (N.card : ℝ) ≤ B ^ (11 * (r * M)) := hN_card.trans <|
        (pow_le_pow_left₀ (by positivity) h1_2eps (r * M)).trans_eq (by rw [← pow_mul])
      have h2_le : (2 : ℝ) ≤ B ^ (r * M) :=
        le_trans (le_of_lt hB_gt2) (le_self_pow₀ (by linarith only [hB_gt2]) (Nat.ne_of_gt hrM_pos))
      calc 2 * (N.card : ℝ) ≤ B ^ (r * M) * B ^ (11 * (r * M)) :=
            mul_le_mul h2_le hN11 (Nat.cast_nonneg _) (by positivity)
        _ = B ^ (12 * (r * M)) := by rw [← pow_add]; ring_nf
    let δ' : ℝ := δ / (2 * (N.card : ℝ))
    have hN_card_ge1 : (1 : ℝ) ≤ (N.card : ℝ) := Nat.one_le_cast.mpr hN_pos
    have hδ' : δ' ∈ Set.Ioc 0 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith only [hδ.2, hN_card_ge1])⟩
    have hlog2δ' : Real.log (2 / δ') ≤
        12 * ((r * M : ℝ) * Real.log B + Real.log (2 / δ)) := by
      have harg_le : 2 / δ' ≤ B ^ (12 * (r * M)) * (2 / δ) := by
        rw [show 2 / δ' = (2 * (N.card : ℝ)) * (2 / δ) by
          dsimp [δ']; field_simp [hδ_pos.ne', hN_card_pos.ne']]
        exact mul_le_mul_of_nonneg_right h2N_le (by positivity)
      have hlog_sub := Real.log_le_log (by positivity : 0 < 2 / δ') harg_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_ofNat] at hlog_sub
      have hlogδ_nn : 0 ≤ Real.log (2 / δ) :=
        Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith only [hδ.2]))
      linarith only [hlog_sub, hlogδ_nn]
    have htime' : 2293235712 * ((τ : ℝ) * ν ^ 8 / q ^ 2 * Real.log (2 / δ')) ≤ (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog2δ'
        (by positivity : 0 ≤ 2293235712 * ((τ : ℝ) * ν ^ 8 / q ^ 2))
      rw [mul_assoc] at hmul
      refine hmul.trans <| le_trans (le_of_eq ?_) htime
      dsimp [B, q, ν]; ring
    have hlog_input : Real.log (2 / δ) ≤ (T : ℝ) := by
      have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith only [hB_gt2])
      have hq_sq : q ^ 2 ≤ 1 := pow_le_one₀ hq_pos.le hq_le1
      have hq_inv2 : 1 ≤ (q ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hq_pos 2)).mpr hq_sq
      have hlogδ_nn : 0 ≤ Real.log (2 / δ) :=
        Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith only [hδ.2]))
      have hcoeff : 1 ≤ 27518828544 * ((τ : ℝ) * ν ^ 8 / q ^ 2) := by
        have hprod : 1 / 16 ≤ (τ : ℝ) * ν ^ 8 / q ^ 2 := by
          rw [mul_div_assoc]
          exact (show (1 / 16 : ℝ) = 1 * ((1 / 16) * 1) by norm_num).symm ▸
            mul_le_mul hτ1 (mul_le_mul hν8 hq_inv2 (by norm_num) (by positivity))
              (by norm_num) (by positivity)
        linarith only [hprod]
      have hrM_nn : 0 ≤ (r * M : ℝ) := by positivity
      calc Real.log (2 / δ) = 1 * Real.log (2 / δ) := (one_mul _).symm
        _ ≤ 27518828544 * ((τ : ℝ) * ν ^ 8 / q ^ 2) * Real.log (2 / δ) :=
            mul_le_mul_of_nonneg_right hcoeff hlogδ_nn
        _ ≤ 27518828544 * ((τ : ℝ) * ν ^ 8 / q ^ 2 *
              ((r * M : ℝ) * Real.log B + Real.log (2 / δ))) := by
            have hadd : Real.log (2 / δ) ≤ (r * M : ℝ) * Real.log B + Real.log (2 / δ) :=
              le_add_of_nonneg_left (mul_nonneg hrM_nn hlogB_nn)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hadd (by positivity)) (by norm_num)
        _ ≤ (T : ℝ) := htime
    obtain ⟨ξ, hξ_meas, hξ_bern, hξ_indep, hξu, _, hξw⟩ := hAtt.exists_bernoulli
    let E_net : Matrix (Fin r) (Fin M) ℝ → Set Ω := fun Z' ↦
      {ω | q * lam * (T : ℝ) / (72 * ν ^ 3) ≤ ∑ t ∈ Finset.Ico τ T,
        signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) *
          ‖Z'.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖}
    have hE_meas : ∀ Z' ∈ N, MeasurableSet (E_net Z') := fun Z' _ ↦
      measurableSet_le measurable_const
        (measurable_attackFree_signedMarginSum hBasis hInputs hξ_meas Z')
    have hE_compl : ∀ Z' ∈ N, μ.real (E_net Z')ᶜ ≤ δ' := fun Z' hZ'N ↦ by
      have hprob := prob_attackFree_signedMarginSum_ge_fixed_of_lt h0 hT hτ hBasis hInputs
        hAtt.p_nonneg hAtt.p_lt hξ_meas hξ_bern hξ_indep hξu hδ' (hN_sub hZ'N) htime'
      rw [probReal_compl_eq_one_sub (hE_meas Z' hZ'N)]
      linarith only [hprob]
    let G_net : Set Ω := ⋂ Z' ∈ N, E_net Z'
    have hG_net_meas : MeasurableSet G_net := Finset.measurableSet_biInter N hE_meas
    have hG_net_compl : μ.real G_netᶜ ≤ δ / 2 := by
      have hcompl_eq : G_netᶜ = ⋃ Z' ∈ N, (E_net Z')ᶜ := by ext ω; simp [G_net]
      rw [hcompl_eq]
      refine (measureReal_biUnion_finset_le N fun Z' ↦ (E_net Z')ᶜ).trans ?_
      refine (Finset.sum_le_sum fun Z' hZ'N ↦ hE_compl Z' hZ'N).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp [δ']; field_simp [hN_card_pos.ne']
    let G_in : Set Ω := {ω | ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu}
    have hG_in_meas : MeasurableSet G_in := measurableSet_le
      (Finset.measurable_sum _ fun s hs ↦
        continuous_norm.measurable.comp (hInputs.measurable_u s (Finset.mem_range.mp hs)))
      measurable_const
    have hG_in_compl : μ.real G_inᶜ ≤ δ / 2 := by
      rw [probReal_compl_eq_one_sub hG_in_meas]
      linarith only [prob_sum_norm_inputs_le hInputs hδ hlog_input]
    refine ⟨G_net ∩ G_in, hG_net_meas.inter hG_in_meas, ?_, ?_⟩
    · have hcompl : μ.real (G_net ∩ G_in)ᶜ ≤ δ := by
        rw [Set.compl_inter]
        exact (measureReal_union_le _ _).trans (by linarith only [hG_net_compl, hG_in_compl])
      rw [probReal_compl_eq_one_sub (hG_net_meas.inter hG_in_meas)] at hcompl
      linarith only [hcompl]
    · rintro ω ⟨hω_net, hω_in⟩
      let W_res : ℕ → EuclideanSpace ℝ (Fin r) :=
        fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s
      let ψ : ℕ → EuclideanSpace ℝ (Fin M) :=
        fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)
      have hnet_res :
          ∀ Z' ∈ N, q * lam * (T : ℝ) / (72 * ν ^ 3) ≤ signedMarginSum W_res ψ τ T Z' :=
        fun Z' hZ'N ↦ by
          have hmem : ω ∈ E_net Z' := (Set.mem_iInter₂.mp hω_net) Z' hZ'N
          refine (show q * lam * (T : ℝ) / (72 * ν ^ 3) ≤ _ from hmem).trans ?_
          rw [signedMarginSum_def]
          exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (signedIndicator_mono
            fun hξ0 ↦ disturbanceResidual_eq_zero_of_window_zero f g ρ (x₀ ω)
              (fun k ↦ u k ω) (fun k ↦ w k ω) fun k hk ↦ by
                have := Finset.mem_Icc.mp hk; have := (Finset.mem_Ico.mp ht).2
                exact hξw (t - k) (by omega) ω (hξ0 k hk)) (norm_nonneg _)
      have hψ_sum : ∑ t ∈ Finset.Ico τ T, ‖ψ t‖ ≤
          482 * (T : ℝ) * Lφ * Real.sqrt M * (τ : ℝ) * σu := by
        have hτ_le : (τ : ℝ) + 1 ≤ 2 * (τ : ℝ) := by linarith only [hτ1]
        have hwin := sum_norm_basisMap_inputWindow_le h0 hBasis (fun s hs ↦ hInputs.u_mem s hs ω)
        have hpref_nn : 0 ≤ Real.sqrt M * Lφ := mul_nonneg (Real.sqrt_nonneg _) hLφ.le
        have hsum_nn : 0 ≤ ∑ s ∈ Finset.range T, ‖u s ω‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have h1 : Real.sqrt M * Lφ * ((τ : ℝ) + 1) * ∑ s ∈ Finset.range T, ‖u s ω‖ ≤
            Real.sqrt M * Lφ * (2 * (τ : ℝ)) * (241 * (T : ℝ) * σu) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hτ_le hpref_nn)
            (show ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu from hω_in)
            hsum_nn (mul_nonneg hpref_nn (by positivity))
        exact hwin.trans (h1.trans_eq (by ring))
      have hcov_norm : ∀ Z ∈ frobeniusSphere r M, ∃ Z' ∈ N, ‖Z - Z'‖ ≤ ε := fun Z hZ ↦
        let ⟨Z', hZ'N, hZZ', _⟩ := hN_cov Z hZ; ⟨Z', hZ'N, hZZ'⟩
      have hfin := forall_frobeniusSphere_signedMarginSum_ge_of_isCover hcov_norm hnet_res hψ_sum
      have hν_eq : Real.sqrt M * Real.sqrt τ * Lφ * σu = lam * ν := by
        dsimp [ν]; rw [conditionRatio_def, Real.sqrt_mul (Nat.cast_nonneg M)]
        field_simp [hlam.ne']
      have hpert_eq : ε * (482 * (T : ℝ) * Lφ * Real.sqrt M * (τ : ℝ) * σu) =
          q * lam * (T : ℝ) / (144 * ν ^ 3) := by
        have hτ_sq : Real.sqrt τ * Real.sqrt τ = (τ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg τ)
        have hsqrt_τ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (by positivity)
        calc ε * (482 * (T : ℝ) * Lφ * Real.sqrt M * (τ : ℝ) * σu)
            = (q / (69408 * Real.sqrt τ * ν ^ 4)) *
                (482 * (T : ℝ) * (Real.sqrt M * Real.sqrt τ * Lφ * σu) * Real.sqrt τ) := by
              linear_combination
                -(ε * 482 * (T : ℝ) * Lφ * Real.sqrt M * σu) * hτ_sq
          _ = (q / (69408 * Real.sqrt τ * ν ^ 4)) * (482 * (T : ℝ) * (lam * ν) * Real.sqrt τ) := by
              rw [hν_eq]
          _ = q * lam * (T : ℝ) / (144 * ν ^ 3) := by
              field_simp [hν_pos.ne', hsqrt_τ_pos.ne']; ring
      intro Z hZ
      have hZ_bd := hfin Z hZ
      rw [hpert_eq] at hZ_bd
      exact (show q * lam * (T : ℝ) / (144 * ν ^ 3) =
        q * lam * (T : ℝ) / (72 * ν ^ 3) - q * lam * (T : ℝ) / (144 * ν ^ 3) by ring).le.trans hZ_bd

/-- Uniform high-probability signed margin lower bound across all `Z ∈ frobeniusSphere r M` under
`0 ∈ U`, `τ < T`, `IsExcitingBasis`, `HasNormSubgaussianInputs`, `HasBoundedAttackProb`, and
`δ ∈ Set.Ioc 0 1`. -/
theorem prob_signedMarginSum_ge_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r M τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p δ : ℝ}
    (h0 : 0 ∈ U) (hT : τ < T) (hBasis : IsExcitingBasis μ U φ u T Lφ lam)
    (hInputs : HasNormSubgaussianInputs μ U u T σu) (hAtt : HasBoundedAttackProb μ x₀ u w τ T p)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
          (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ Z ∈ frobeniusSphere r M,
      (2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
          (144 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
        signedMarginSum
          (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
          (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨S, _, hprob, hsub⟩ := exists_measurableSet_signedMarginSum_ge_uniform f g ρ h0 hT hBasis
    hInputs hAtt hδ htime
  exact hprob.trans (measureReal_mono hsub (measure_ne_top μ _))

/-- Existential `Ω(...)` formulation of `prob_signedMarginSum_ge_uniform` for `δ ∈ Set.Ioc 0 1`. -/
theorem exists_prob_signedMarginSum_ge_uniform :
    ∃ C_time > 0, ∃ c_margin > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
        (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
        {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p δ : ℝ},
        0 ∈ U → τ < T → IsExcitingBasis μ U φ u T Lφ lam →
        HasNormSubgaussianInputs μ U u T σu → HasBoundedAttackProb μ x₀ u w τ T p →
        δ ∈ Set.Ioc 0 1 →
        C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 *
            ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
              (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | ∀ Z ∈ frobeniusSphere r M,
          c_margin * ((2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
              (conditionRatio M τ Lφ σu lam) ^ 3) ≤
            signedMarginSum
              (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
              (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} := by
  refine ⟨27518828544, by norm_num, 1 / 144, by norm_num, ?_⟩
  intro Ω _ μ n m d r M τ T U f g ρ φ x₀ u w Lφ lam σu p δ h0 hT hB hI hA hδ ht
  simpa only [show ∀ a b : ℝ, (1 / 144 : ℝ) * (a / b) = a / (144 * b) from fun _ _ ↦ by ring] using
    prob_signedMarginSum_ge_uniform f g ρ h0 hT hB hI hA hδ ht

/-- Unshifted `Eq. (56)` / `Eq. (57)` formulation of `Theorem D.8`
for `δ ∈ Set.Ioc 0 (1 / 2)` whenever `2 ≤ τ * ν / (2 * (1 - p) ^ τ - 1)`. -/
theorem exists_prob_signedMarginSum_ge_uniform_of_half :
    ∃ C_time > 0, ∃ c_margin > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
        (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
        {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p δ : ℝ},
        0 ∈ U → τ < T → IsExcitingBasis μ U φ u T Lφ lam →
        HasNormSubgaussianInputs μ U u T σu → HasBoundedAttackProb μ x₀ u w τ T p →
        δ ∈ Set.Ioc 0 (1 / 2) →
        2 ≤ (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1) →
        C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 *
            ((r * M : ℝ) * Real.log ((τ : ℝ) * conditionRatio M τ Lφ σu lam /
              (2 * (1 - p) ^ τ - 1)) + Real.log (1 / δ))) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | ∀ Z ∈ frobeniusSphere r M,
          c_margin * ((2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
              (conditionRatio M τ Lφ σu lam) ^ 3) ≤
            signedMarginSum
              (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
              (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} := by
  refine ⟨82556485632, by norm_num, 1 / 144, by norm_num, ?_⟩
  intro Ω _ μ n m d r M τ T U f g ρ φ x₀ u w Lφ lam σu p δ h0 hT hB hI hA hδ hbase ht
  let A : ℝ := (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1)
  have hlogA : Real.log (4 * A) ≤ 3 * Real.log A := by
    have hA2 : 4 ≤ A ^ 2 := by nlinarith only [hbase]
    have h4le : 4 * A ≤ A ^ 3 := by nlinarith only [hbase, hA2]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith only [hbase]) h4le
  have hlogδ : Real.log (2 / δ) ≤ 3 * Real.log (1 / δ) := by
    have h2le : 2 / δ ≤ (1 / δ) ^ 3 := by
      have h1 : (2 : ℝ) * δ ^ 2 ≤ 1 := by nlinarith only [hδ.1, hδ.2]
      have hpos : 0 < δ ^ 3 := pow_pos hδ.1 3
      rw [div_pow, one_pow, div_le_div_iff₀ hδ.1 hpos]
      nlinarith only [mul_le_mul_of_nonneg_right h1 hδ.1.le]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (div_pos two_pos hδ.1) h2le
  have hcomb : (r * M : ℝ) * Real.log (4 * A) + Real.log (2 / δ) ≤
      3 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlogA (by positivity : (0 : ℝ) ≤ (r * M : ℝ))
    linarith only [h1, hlogδ]
  have htime_shift : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
          (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤ (T : ℝ) := by
    have hq_pos := hA.two_mul_one_sub_pow_sub_one_bounds.1
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (by positivity : 0 ≤ 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
        (2 * (1 - p) ^ τ - 1) ^ 2))
    have hmul' : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
        (2 * (1 - p) ^ τ - 1) ^ 2 *
          ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
            (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤
        82556485632 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ))) := by
      rw [show 4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1) = 4 * A by
        dsimp [A]; ring]
      linarith only [hmul]
    exact hmul'.trans ht
  simpa only [show ∀ a b : ℝ, (1 / 144 : ℝ) * (a / b) = a / (144 * b) from fun _ _ ↦ by ring] using
    prob_signedMarginSum_ge_uniform f g ρ h0 hT hB hI hA ⟨hδ.1, by linarith only [hδ.2]⟩
      htime_shift

/-- Full `(0, 1]` unshifted `Eq. (56)` / `Eq. (57)` formulation of `Theorem D.8` for all
`δ ∈ Set.Ioc 0 1` whenever `2 ≤ τ * ν / (2 * (1 - p) ^ τ - 1)`. -/
theorem exists_prob_signedMarginSum_ge_uniform_unshifted :
    ∃ C_time > 0, ∃ c_margin > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
        (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
        {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p δ : ℝ},
        0 ∈ U → τ < T → IsExcitingBasis μ U φ u T Lφ lam →
        HasNormSubgaussianInputs μ U u T σu → HasBoundedAttackProb μ x₀ u w τ T p →
        δ ∈ Set.Ioc 0 1 →
        2 ≤ (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1) →
        C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 *
            ((r * M : ℝ) * Real.log ((τ : ℝ) * conditionRatio M τ Lφ σu lam /
              (2 * (1 - p) ^ τ - 1)) + Real.log (1 / δ))) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | ∀ Z ∈ frobeniusSphere r M,
          c_margin * ((2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
              (conditionRatio M τ Lφ σu lam) ^ 3) ≤
            signedMarginSum
              (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
              (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} := by
  refine ⟨110075314176, by norm_num, 1 / 144, by norm_num, ?_⟩
  intro Ω _ μ n m d r M τ T U f g ρ φ x₀ u w Lφ lam σu p δ h0 hT hB hI hA hδ hbase ht
  by_cases hrM : r = 0 ∨ M = 0
  · have := hI.isProbabilityMeasure
    have hsphere : frobeniusSphere r M = ∅ := by
      ext Z; simp only [Set.mem_empty_iff_false, iff_false]
      intro hZ
      have hnorm := mem_frobeniusSphere_iff.mp hZ
      have hZ0 : Z = 0 := by
        rcases hrM with rfl | rfl <;> ext i j
        · exact Fin.elim0 i
        · exact Fin.elim0 j
      rw [hZ0, norm_zero] at hnorm; norm_num at hnorm
    have huniv : {ω : Ω | ∀ Z ∈ frobeniusSphere r M,
        (1 / 144 : ℝ) * ((2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
            (conditionRatio M τ Lφ σu lam) ^ 3) ≤
          signedMarginSum
            (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} = Set.univ := by
      ext ω; simp [hsphere]
    rw [huniv, probReal_univ]; linarith [hδ.1]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h ↦ hrM (Or.inl h))
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (fun h ↦ hrM (Or.inr h))
    have hrM1 : (1 : ℝ) ≤ (r * M : ℝ) := by
      exact_mod_cast Nat.mul_pos hr1 hM1
    let A : ℝ := (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1)
    have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg (by linarith only [hbase])
    have hlog2_le_logA : Real.log 2 ≤ Real.log A := Real.log_le_log two_pos hbase
    have hlogA : Real.log (4 * A) ≤ 3 * Real.log A := by
      have hA2 : 4 ≤ A ^ 2 := by nlinarith only [hbase]
      have h4le : 4 * A ≤ A ^ 3 := by nlinarith only [hbase, hA2]
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (by linarith only [hbase]) h4le
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ.1).mpr hδ.2)
    have hlogδ : Real.log (2 / δ) ≤ (r * M : ℝ) * Real.log A + Real.log (1 / δ) := by
      rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring,
        Real.log_mul two_ne_zero (div_ne_zero one_ne_zero hδ.1.ne')]
      have h1 : Real.log 2 ≤ (r * M : ℝ) * Real.log A :=
        hlog2_le_logA.trans (le_mul_of_one_le_left hlogA_nn hrM1)
      linarith only [h1]
    have hcomb : (r * M : ℝ) * Real.log (4 * A) + Real.log (2 / δ) ≤
        4 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlogA (by positivity : (0 : ℝ) ≤ (r * M : ℝ))
      linarith only [h1, hlogδ, hlogδ_nn]
    have hLφ := hB.Lφ_pos; have hσu := hI.σu_pos; have hlam := hB.lam_pos
    have hν_nn : 0 ≤ conditionRatio M τ Lφ σu lam := by rw [conditionRatio_def]; positivity
    have hfac_nn : 0 ≤ 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
        (2 * (1 - p) ^ τ - 1) ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb hfac_nn
    have htime_shift : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
        (2 * (1 - p) ^ τ - 1) ^ 2 *
          ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
            (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤ (T : ℝ) := by
      have hmul' : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 *
            ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
              (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤
          110075314176 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
            (2 * (1 - p) ^ τ - 1) ^ 2 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ))) := by
        rw [show 4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1) = 4 * A by
          dsimp [A]; ring]
        linarith only [hmul]
      exact hmul'.trans ht
    simpa only [show ∀ a b : ℝ, (1 / 144 : ℝ) * (a / b) = a / (144 * b) from fun _ _ ↦ by ring]
      using prob_signedMarginSum_ge_uniform f g ρ h0 hT hB hI hA hδ htime_shift

/-- Directional sub-Gaussian specialization of `prob_signedMarginSum_ge_uniform` under
`HasDirSubgaussianInputs` in dimension `1 ≤ m`, replacing `σu` by `√m * σu` and `ν` by `√m * ν`. -/
theorem prob_signedMarginSum_ge_uniform_directional {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r M τ T : ℕ} (hm : 1 ≤ m) {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p δ : ℝ}
    (h0 : 0 ∈ U) (hT : τ < T) (hBasis : IsExcitingBasis μ U φ u T Lφ lam)
    (hInputs : HasDirSubgaussianInputs μ U u T σu) (hAtt : HasBoundedAttackProb μ x₀ u w τ T p)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((τ : ℝ) * (Real.sqrt m * conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt m * conditionRatio M τ Lφ σu lam) /
          (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ Z ∈ frobeniusSphere r M,
      (2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
          (144 * (Real.sqrt m * conditionRatio M τ Lφ σu lam) ^ 3) ≤
        signedMarginSum
          (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
          (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} := by
  have hν_eq : conditionRatio M τ Lφ (Real.sqrt m * σu) lam =
      Real.sqrt m * conditionRatio M τ Lφ σu lam := by
    rw [conditionRatio_def, conditionRatio_def]; ring
  have hres := prob_signedMarginSum_ge_uniform f g ρ h0 hT hBasis
    (hInputs.to_hasNormSubgaussianInputs hm) hAtt hδ (by simpa only [hν_eq] using htime)
  simpa only [hν_eq] using hres

end UniformMarginConcentration

/-! ### 2. Exact Recovery under Zero Past-State and Approximation Residuals and Counterexample -/

section ExactRecoveryAndCounterexample

/-- Exact recovery corollary of `Theorem D.8` (`Theorem 3.3` / `Theorem D.1`): when
both `pastStateResidual` and `approxError` vanish along `Finset.Ico τ T`, `GStar` is the unique
global minimizer of `l2EstimatorObj` with probability at least `1 - δ`. -/
theorem prob_isL2Estimator_unique_of_zero_residuals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r M τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {C L : ℝ} (hM : IsContractiveIOModel U f g C L ρ) (hT : τ < T)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p δ : ℝ}
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) (GStar : Matrix (Fin r) (Fin M) ℝ)
    (h_past : ∀ t ∈ Finset.Ico τ T, ∀ ω,
      pastStateResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t = 0)
    (h_approx : ∀ t ∈ Finset.Ico τ T, ∀ ω,
      approxError f g φ GStar (fun s ↦ u s ω) t = 0)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
          (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
      IsL2Estimator
        (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat ↔ G_hat = GStar} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨S, _, hprob, hsub⟩ := exists_measurableSet_signedMarginSum_ge_uniform f g ρ hM.zero_mem
    hT hBasis hInputs hAtt hδ htime
  refine hprob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  have hy : ∀ t ∈ Finset.Ico τ T,
      disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) t =
        GStar.toEuclideanLin (basisMap φ (inputWindow (fun k ↦ u k ω) τ t)) +
          disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ t := fun t ht ↦ by
    have hsep := disturbedOutput_eq_linear_basisMap_add_residuals hM φ GStar (x₀ ω)
      (fun k ↦ u k ω) (fun k ↦ w k ω) hAtt.τ_pos (Finset.mem_Ico.mp ht).1
      fun s _ hst ↦ hInputs.u_mem s (lt_of_le_of_lt hst (Finset.mem_Ico.mp ht).2) ω
    rw [hsep, h_past t ht ω, h_approx t ht ω, add_zero, add_zero]
  refine isL2Estimator_unique_of_signedMarginSum_pos hy fun Z hZ ↦ ?_
  obtain ⟨_, hM1⟩ := pos_of_mem_frobeniusSphere hZ
  have hτ := hAtt.τ_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos := hAtt.two_mul_one_sub_pow_sub_one_bounds.1
  have hν_pos := conditionRatio_pos hM1 hτ hBasis.Lφ_pos hInputs.σu_pos hBasis.lam_pos
  have hγ_pos : 0 < (2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
      (144 * (conditionRatio M τ Lφ σu lam) ^ 3) := by
    have hlam := hBasis.lam_pos; positivity
  exact hγ_pos.trans_le (hsub hω Z hZ)

/-- Uniform counterexample when `HasBoundedAttackProb` is omitted from `Theorem D.8`: for
`T ≥ 2`, there is a contractive linear model, exciting basis (`τ = 1`), i.i.d. Rademacher `u`, and
adversarial `w = 1` satisfying all other assumptions (`p = 0 < 1 / 2`), yet for every `γ ≥ 0` the
uniform positive-margin event `{ω | ∀ Z ∈ frobeniusSphere 1 1, γ ≤ signedMarginSum ... Z}` is empty
and has probability `0`. -/
theorem exists_neg_signedMarginSum_forall_without_attackProb (T : ℕ) (hT : 2 ≤ T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : Fin 1 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (C L p : ℝ),
      0 ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsContractiveIOModel Set.univ f g C L (1 / 2) ∧
      IsExcitingBasis μ Set.univ φ u T 1 1 ∧
      HasDirSubgaussianInputs μ Set.univ u T 2 ∧
      HasNormSubgaussianInputs μ Set.univ u T 2 ∧
      HasDirSubgaussianDisturbances μ x₀ u w T 2 ∧
      HasNormSubgaussianDisturbances μ x₀ u w T 2 ∧
      0 ≤ p ∧ p < 1 / (2 * (1 : ℝ)) ∧
      (∀ t ω, w t ω = WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) ∧
      ∀ γ : ℝ, 0 ≤ γ →
        μ.real {ω | ∀ Z ∈ frobeniusSphere 1 1,
          γ ≤ signedMarginSum
            (fun s ↦ disturbanceResidual f g (1 / 2) (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) 1 s)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) 1 s)) 1 T Z} = 0 := by
  obtain ⟨Ω, mΩ, μ, hμ, f, g, φ, x₀, u, w, C, L, p, Z₀, h0, hM, hB, hID, hIN, hDD, hDN, hp0, hplt,
    hw1, hZ₀, hneg⟩ := exists_neg_signedMarginSum_without_attackProb T hT
  refine ⟨Ω, mΩ, μ, hμ, f, g, φ, x₀, u, w, C, L, p, h0, hM, hB, hID, hIN, hDD, hDN, hp0, hplt,
    hw1, fun γ hγ ↦ ?_⟩
  have hempty : {ω | ∀ Z ∈ frobeniusSphere 1 1,
      γ ≤ signedMarginSum
        (fun s ↦ disturbanceResidual f g (1 / 2) (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) 1 s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) 1 s)) 1 T Z} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hforall; linarith [hforall Z₀ hZ₀, hneg ω]
  rw [hempty, measureReal_empty]

end ExactRecoveryAndCounterexample

end Papers.arxiv_2505_11688

end
