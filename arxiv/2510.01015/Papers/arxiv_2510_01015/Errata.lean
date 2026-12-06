module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01015.Defs
public import Papers.arxiv_2510_01015.TorusGrid
public import Papers.arxiv_2510_01015.SingleImageLowerBounds
public import Papers.arxiv_2510_01015.UnbalancedKR

/-!
# Source Discrepancy Witnesses for `arXiv:2510.01015v3`

Provides compiling Lean counterexamples on canonical carriers for the statement refinements
against `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`)
documented in `Papers/arxiv_2510_01015/README.md` (`## Formalization Notes`):

1. **Unscaled cell-diameter condition in the dyadic multiscale bound (Proposition 2.1)**
   (`Papers.arxiv_2510_01015.erratum_prop_multiscale_unscaled_diam`, corresponding to
   Proposition 2.1 in `ICML_camera_ready_for_arxiv.tex:215-240`):
   on the 2-point metric subspace `S = {0, 1 / 4} ⊂ ℝ` (`diam(S) = 1 / 4 < 1`) with `δ = 1 / 2`,
   `k* = 3`, and Dirac probability measures `μ = δ_0`, `ν = δ_{1 / 4}`, the nested partition
   `Q^1 = Q^2 = {S}`, `Q^3 = {{0}, {1 / 4}}` satisfies the literal unscaled condition
   `diam(Q) ≤ δ ^ k` for all `1 ≤ k ≤ 3`, yet `W_1(μ, ν) = 1 / 4 > 5 / 32` strictly exceeds the
   `diam(S)`-multiplied right-hand side.
2. **Missing `p`-th power on the left-hand side in unbalanced Kantorovich–Rubinstein bounds
   (Proposition B.1 & Theorem B.2 `p = 2` branch)**
   (`Papers.arxiv_2510_01015.erratum_prop_kr_missing_rpow` and
   `Papers.arxiv_2510_01015.erratum_thm_kr_p2_missing_rpow`, corresponding to Proposition B.1
   at `ICML_camera_ready_for_arxiv.tex:1416-1437` and Theorem B.2 at
   `ICML_camera_ready_for_arxiv.tex:1449-1460`):
   for `p = 2`, the right-hand sides scale linearly in total mass / noise amplitude `σ`, whereas
   `KR_{2, C}` scales like the square root of mass / `√σ`, so both printed inequalities fail
   without raising `KR_{2, C}` to the second power (or taking the square root of the right-hand
   side).

## Main declarations

- `Papers.arxiv_2510_01015.erratum_prop_multiscale_unscaled_diam`.
- `Papers.arxiv_2510_01015.erratum_prop_kr_missing_rpow`.
- `Papers.arxiv_2510_01015.erratum_thm_kr_p2_missing_rpow`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 2 (Proposition 2.1, L215–240):
    `erratum_prop_multiscale_unscaled_diam` (repaired statement:
    `Papers.arxiv_2510_01015.prop_multiscale` in
    `Papers/arxiv_2510_01015/WassersteinDecomp.lean`).
  - Appendix B (Proposition B.1, L1416–1437; Theorem B.2, L1449–1460):
    `erratum_prop_kr_missing_rpow` and `erratum_thm_kr_p2_missing_rpow` (repaired statements:
    `Papers.arxiv_2510_01015.prop_kr_rpow` in `Papers/arxiv_2510_01015/UnbalancedKRProp.lean`,
    and `Papers.arxiv_2510_01015.thm_kr_between_measure_and_noisy_counterpart_p2_sq` /
    `thm_kr_between_measure_and_noisy_counterpart_p2` in
    `Papers/arxiv_2510_01015/UnbalancedKR.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Discrepancy 1: unscaled cell-diameter condition in Proposition 2.1 -/

section ErratumMultiscale

/-- Counterexample to the unscaled cell-diameter condition `diam(Q) ≤ δ ^ k` in Proposition 2.1
(`ICML_camera_ready_for_arxiv.tex:215-240`) on domains of diameter
strictly less than `1`: on the 2-point subspace `S = {0, 1 / 4} ⊂ ℝ` (`diam(S) = 1 / 4`) with
`δ = 1 / 2`, `k* = 3`, and probability measures `μ = δ_0`, `ν = δ_{1 / 4}`, all partition axioms
with unscaled `ediam(Q) ≤ (1 / 2) ^ k` hold, yet
`diam(S) * ((1 / 2) ^ 3 + ∑_{k=1}^3 (1 / 2) ^ (k - 1) ∑_Q |μ(Q) - ν(Q)|) = 5 / 32 < 1 / 4`
strictly falls below `W_1(μ, ν) = 1 / 4`. -/
theorem erratum_prop_multiscale_unscaled_diam :
    ∃ (ι : ℕ → Type) (_ : ∀ k, Fintype (ι k))
      (Q : ∀ k, ι k → Set ({(0 : ℝ), 1 / 4} : Set ℝ))
      (μ ν : Measure ({(0 : ℝ), 1 / 4} : Set ℝ)),
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ i, MeasurableSet (Q k i)) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → Pairwise (Disjoint on Q k)) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → (⋃ i, Q k i) = Set.univ) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ i, Metric.ediam (Q k i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) ∧
      (∀ k, 1 ≤ k → k < 3 → ∀ (i : ι (k + 1)) (j : ι k),
        Q (k + 1) i ⊆ Q k j ∨ Disjoint (Q (k + 1) i) (Q k j)) ∧
      ¬ MeasureTheory.IsDyadicPartition 3 ι Q (1 / 2) ∧
      Metric.diam (Set.univ : Set ({(0 : ℝ), 1 / 4} : Set ℝ)) *
        ((1 / 2 : ℝ) ^ 3 + ∑ k ∈ Finset.Icc 1 3, (1 / 2 : ℝ) ^ (k - 1 : ℕ) *
          ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) = 5 / 32 ∧
      (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 / 4 ∧
      Metric.diam (Set.univ : Set ({(0 : ℝ), 1 / 4} : Set ℝ)) *
        ((1 / 2 : ℝ) ^ 3 + ∑ k ∈ Finset.Icc 1 3, (1 / 2 : ℝ) ^ (k - 1 : ℕ) *
          ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) <
        (TauCeti.wassersteinEDist 1 μ ν).toReal :=
  MeasureTheory.exists_counterexample_unscaled_dyadic_diam

end ErratumMultiscale

/-! ### 2. Discrepancy 2: missing `p`-th power in Appendix B (`p > 1`) -/

section ErratumUnbalancedKR

/-- Counterexample to the literal exponent-omitted inequality in Proposition B.1
(`ICML_camera_ready_for_arxiv.tex:1416-1437`) for `p = 2`: on the `2 × 2`
torus grid (`η = 1`) with `C = 1`, `μ = (1 / 100) • δ_{x₀}`, and `ν = 0`, the unbalanced
Kantorovich–Rubinstein distance satisfies `KR_{2, 1}(μ, ν) = (1 / 200) ^ (1 / 2)`, whereas the
printed right-hand side equals `9 / 200 < (1 / 200) ^ (1 / 2)`. -/
theorem erratum_prop_kr_missing_rpow :
    let x₀ : TorusGrid (2 ^ 1) := torusGridEquiv (2 ^ 1) (⟨0, by decide⟩, ⟨0, by decide⟩)
    let μ : Measure (TorusGrid (2 ^ 1)) := ENNReal.ofReal (1 / 100 : ℝ) • Measure.dirac x₀
    let ν : Measure (TorusGrid (2 ^ 1)) := 0
    let D : ℝ := Metric.diam (Set.univ : Set (TorusGrid (2 ^ 1)))
    let lStar : ℕ := krCutoffLevel 1 D 1
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      (1 : ℝ) ^ (2 : ℝ) / 2 * |(μ Set.univ).toReal - (ν Set.univ).toReal| +
        D ^ (2 : ℝ) * (2 : ℝ) ^ (3 * (2 : ℝ) - 1) *
          ∑ k ∈ Finset.Icc lStar 1, (2 : ℝ) ^ (-(2 * (k : ℝ))) *
            ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
              |(μ (torusDyadicCell (2 ^ 1) k q)).toReal -
                (ν (torusDyadicCell (2 ^ 1) k q)).toReal| <
        krUnbalancedDist 2 1 μ ν := by
  intro x₀ μ ν D lStar
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top
  have hν_fin : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (0 : Measure _))
  refine ⟨hμ_fin, hν_fin, ?_⟩
  have hμ_univ : μ Set.univ = ENNReal.ofReal (1 / 100 : ℝ) := by
    simp [μ, smul_apply]
  have hcost_ge : ENNReal.ofReal (1 / 200 : ℝ) ≤ krUnbalancedCost 2 1 μ ν := by
    rw [krUnbalancedCost_def]
    refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
    have hπ0 : π Set.univ = 0 := by
      have hsnd := hπ.snd_le Set.univ
      rw [Measure.snd_apply MeasurableSet.univ] at hsnd
      have hpre :
          ((Prod.snd : TorusGrid (2 ^ 1) × TorusGrid (2 ^ 1) → TorusGrid (2 ^ 1)) ⁻¹'
            Set.univ) = Set.univ := rfl
      rw [hpre] at hsnd
      exact le_antisymm (hsnd.trans_eq rfl) bot_le
    have hpen : ENNReal.ofReal ((1 : ℝ) ^ (2 : ℝ) / 2) *
        ((μ Set.univ - π Set.univ) + (ν Set.univ - π Set.univ)) =
        ENNReal.ofReal (1 / 200 : ℝ) := by
      rw [hπ0, hμ_univ]
      simp only [ν, FunLike.coe_zero, Pi.zero_apply, tsub_zero, add_zero, Real.one_rpow]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    exact hpen.symm.le.trans le_add_self
  have hdist_ge : (1 / 200 : ℝ) ^ (1 / 2 : ℝ) ≤ krUnbalancedDist 2 1 μ ν := by
    rw [krUnbalancedDist_def, krUnbalancedEDist_def]
    have hrpow : ENNReal.ofReal ((1 / 200 : ℝ) ^ (1 / 2 : ℝ)) ≤
        krUnbalancedCost 2 1 μ ν ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
      exact ENNReal.rpow_le_rpow hcost_ge (by norm_num)
    have hfin : krUnbalancedCost 2 1 μ ν ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (krUnbalancedCost_ne_top 2 1 μ ν)
    have hmono := ENNReal.toReal_mono hfin hrpow
    rwa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 200 : ℝ) ^ (1 / 2 : ℝ))] at hmono
  have hD : D = √2 / 2 := torusGrid_diam_eq_of_pow_two (η := 1) le_rfl
  have hlStar : lStar = 1 := by simp [lStar, krCutoffLevel_def]
  have hcell_sum : ∑ q : Fin (2 ^ 1) × Fin (2 ^ 1),
      |(μ (torusDyadicCell (2 ^ 1) 1 q)).toReal - (ν (torusDyadicCell (2 ^ 1) 1 q)).toReal| =
      1 / 100 := by
    let q₀ : Fin (2 ^ 1) × Fin (2 ^ 1) := (⟨0, by decide⟩, ⟨0, by decide⟩)
    have hx₀_in : x₀ ∈ torusDyadicCell (2 ^ 1) 1 q₀ := by
      simp [x₀, q₀, mem_torusDyadicCell, dyadicCell1D_def]
    have hsum_single : ∑ q : Fin (2 ^ 1) × Fin (2 ^ 1),
        |(μ (torusDyadicCell (2 ^ 1) 1 q)).toReal - 0| =
        |(μ (torusDyadicCell (2 ^ 1) 1 q₀)).toReal - 0| := by
      refine Finset.sum_eq_single q₀ (fun q _ hq ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
      have hx₀_not : x₀ ∉ torusDyadicCell (2 ^ 1) 1 q := by
        have hdisj :=
          (isMultiscalePartition_torusDyadicCell (n := 2 ^ 1) (by norm_num)).pairwise_disjoint
            1 (by rw [Nat.clog_pow 2 1 (by norm_num)]) hq
        exact Set.disjoint_left.1 hdisj.symm hx₀_in
      have hm0 : μ (torusDyadicCell (2 ^ 1) 1 q) = 0 := by
        simp only [μ, smul_apply,
          Measure.dirac_apply' _ (torusDyadicCell (2 ^ 1) 1 q).toFinite.measurableSet,
          Set.indicator_of_notMem hx₀_not, smul_eq_mul, mul_zero]
      rw [hm0]; simp
    have hm₀ : μ (torusDyadicCell (2 ^ 1) 1 q₀) = ENNReal.ofReal (1 / 100 : ℝ) := by
      simp only [μ, smul_apply,
        Measure.dirac_apply' _ (torusDyadicCell (2 ^ 1) 1 q₀).toFinite.measurableSet,
        Set.indicator_of_mem hx₀_in, Pi.one_apply, smul_eq_mul, mul_one]
    simp only [ν, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
    rw [hsum_single, hm₀, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hrhs_eq :
      (1 : ℝ) ^ (2 : ℝ) / 2 * |(μ Set.univ).toReal - (ν Set.univ).toReal| +
        D ^ (2 : ℝ) * (2 : ℝ) ^ (3 * (2 : ℝ) - 1) *
          ∑ k ∈ Finset.Icc lStar 1, (2 : ℝ) ^ (-(2 * (k : ℝ))) *
            ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
              |(μ (torusDyadicCell (2 ^ 1) k q)).toReal -
                (ν (torusDyadicCell (2 ^ 1) k q)).toReal| =
      9 / 200 := by
    rw [hlStar, Finset.Icc_self, Finset.sum_singleton, hcell_sum, hD, hμ_univ]
    simp only [ν, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    have hDsq : (√2 / 2 : ℝ) ^ (2 : ℝ) = 1 / 2 := by
      have hnat : (√2 / 2 : ℝ) ^ (2 : ℝ) = (√2 / 2 : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [hnat, div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have h25 : (2 : ℝ) ^ (3 * (2 : ℝ) - 1) = 32 := by
      rw [show 3 * (2 : ℝ) - 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h2m2 : (2 : ℝ) ^ (-(2 * ((1 : ℕ) : ℝ))) = 1 / 4 := by
      rw [show -(2 * ((1 : ℕ) : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]
      norm_num
    rw [hDsq, h25, h2m2]
    norm_num
  have hlt : (9 / 200 : ℝ) < (1 / 200 : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((9 / 200 : ℝ)) ^ (2 : ℝ) < ((1 / 200 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num), show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    by_contra hge
    push Not at hge
    have hle := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  linarith

/-- Counterexample to the literal exponent-omitted `p = 2` branch of Theorem B.2
(`ICML_camera_ready_for_arxiv.tex:1449-1460`): on `TorusGrid 2` (`η = 1`) with clean probability
image `μ = δ_{x₀}` and `C = 1 > 0`, there exists `σ > 0` such that under zero-sum Gaussian noise
`ε ~ zeroSumGaussian (TorusGrid 2) σ`, the expected unbalanced distance
`𝔼[KR_{2, 1}^±(μ + ε, μ)]` strictly exceeds the printed linear-in-`σ` right-hand side. -/
theorem erratum_thm_kr_p2_missing_rpow :
    let x₀ : TorusGrid (2 ^ 1) := torusGridEquiv (2 ^ 1) (⟨0, by decide⟩, ⟨0, by decide⟩)
    let μ : TorusGrid (2 ^ 1) → ℝ := fun x ↦ if x = x₀ then 1 else 0
    let D : ℝ := Metric.diam (Set.univ : Set (TorusGrid (2 ^ 1)))
    let lStar : ℕ := krCutoffLevel 1 D 1
    (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧
    ∃ σ > (0 : ℝ),
      let P := zeroSumGaussian (TorusGrid (2 ^ 1)) σ
      D ^ (2 : ℝ) * (2 : ℝ) ^ (3 * (2 : ℝ) - 1) * (σ / √(2 * Real.pi)) *
          ((2 ^ 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 - (lStar : ℝ)) - (2 : ℝ) ^ (1 - (1 : ℝ))) <
        ∫ ω, signedKrUnbalancedDist 2 1
          (discreteSignedMeasure (fun x ↦ μ x + ω x)) (discreteSignedMeasure μ) ∂P := by
  intro x₀ μ D lStar
  have hμ_nn : ∀ x, 0 ≤ μ x := fun x ↦ by dsimp only [μ]; split_ifs <;> norm_num
  have hμ_sum : ∑ x : TorusGrid (2 ^ 1), μ x = 1 := by simp [μ]
  refine ⟨hμ_nn, hμ_sum, ?_⟩
  have hD : D = √2 / 2 := torusGrid_diam_eq_of_pow_two (η := 1) le_rfl
  have hlStar : lStar = 1 := by simp [lStar, krCutoffLevel_def]
  let K_lo : ℝ := (1 / 2 : ℝ) *
    ((2 : ℝ) ^ ((1 / 2 : ℝ) / 2) * Real.Gamma (((1 / 2 : ℝ) + 1) / 2) / (2 * √Real.pi))
  have hGamma_pos : 0 < Real.Gamma (((1 / 2 : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by norm_num)
  have hK_lo_pos : 0 < K_lo := by positivity
  let K_hi : ℝ := D ^ (2 : ℝ) * (2 : ℝ) ^ (3 * (2 : ℝ) - 1) * (1 / √(2 * Real.pi)) *
    ((2 ^ 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 - (lStar : ℝ)) - (2 : ℝ) ^ (1 - (1 : ℝ)))
  have hK_hi_pos : 0 < K_hi := by
    dsimp only [K_hi]
    rw [hD, hlStar]
    have hdiff : (0 : ℝ) < (2 : ℝ) ^ (2 - ((1 : ℕ) : ℝ)) - (2 : ℝ) ^ (1 - (1 : ℝ)) := by
      rw [show 2 - ((1 : ℕ) : ℝ) = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
        Real.rpow_one, Real.rpow_zero]
      norm_num
    positivity
  let σ : ℝ := (K_lo / (2 * K_hi)) ^ 2
  have hσ_pos : 0 < σ := by positivity
  refine ⟨σ, hσ_pos, ?_⟩
  let P := zeroSumGaussian (TorusGrid (2 ^ 1)) σ
  have hid : HasLaw (id : EuclideanSpace ℝ (TorusGrid (2 ^ 1)) →
    EuclideanSpace ℝ (TorusGrid (2 ^ 1)))
      (zeroSumGaussian (TorusGrid (2 ^ 1)) σ) P := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have heval : HasLaw (fun ω : EuclideanSpace ℝ (TorusGrid (2 ^ 1)) ↦ ω x₀)
      (gaussianReal 0 (σ ^ 2).toNNReal) P := hid.eval_zeroSumGaussian x₀
  have hhint_low : Integrable (fun ω : EuclideanSpace ℝ (TorusGrid (2 ^ 1)) ↦
      (1 / 2 : ℝ) * (max (ω x₀) 0) ^ (1 / 2 : ℝ)) P := by
    have hmeas : AEStronglyMeasurable (fun ω : EuclideanSpace ℝ (TorusGrid (2 ^ 1)) ↦
        (1 / 2 : ℝ) * (max (ω x₀) 0) ^ (1 / 2 : ℝ)) P :=
      ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) x₀).max continuous_const).rpow_const
        (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤
          1 / 2))).const_mul (1 / 2 : ℝ)).measurable.aestronglyMeasurable
    have hdom : Integrable (fun ω : EuclideanSpace ℝ (TorusGrid (2 ^ 1)) ↦
        (1 / 2 : ℝ) * (1 + ∑ x : TorusGrid (2 ^ 1), |ω x|)) P :=
      ((integrable_const (1 : ℝ)).add (integrable_sum_abs_hasLaw hid)).const_mul (1 / 2 : ℝ)
    refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    have hm_nn : 0 ≤ max (ω x₀) 0 := le_max_right _ _
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hm_nn _))]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hm_le_sum : max (ω x₀) 0 ≤ ∑ x : TorusGrid (2 ^ 1), |ω x| :=
      (max_le (le_abs_self _) (abs_nonneg _)).trans
        (Finset.single_le_sum (fun x _ ↦ abs_nonneg (ω x)) (Finset.mem_univ x₀))
    rcases le_total (max (ω x₀) 0) 1 with h1 | h1
    · have := Real.rpow_le_one hm_nn h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [Finset.sum_nonneg (s := Finset.univ) fun x _ ↦ abs_nonneg (ω x)]
    · have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rw [Real.rpow_one] at this
      linarith
  have hae_ge : ∀ᵐ ω ∂P,
      (1 / 2 : ℝ) * (max (ω x₀) 0) ^ (1 / 2 : ℝ) ≤
        signedKrUnbalancedDist 2 1
          (discreteSignedMeasure (fun x ↦ μ x + ω x)) (discreteSignedMeasure μ) := by
    filter_upwards [prop_noise_model_properties_sum_zero (n := 2 ^ 1) (by norm_num) hid] with ω hω
    have hlow := krUnbalancedDist_ge_min_inv_n_mul_posPart_rpow (n := 2 ^ 1) (p := 2) (C := 1)
      (by norm_num) zero_le_one μ ω.ofLp hω
    have hmin : min (1 / ((2 ^ 1 : ℕ) : ℝ)) (1 : ℝ) = 1 / 2 := by norm_num
    rw [hmin] at hlow
    have hsingle : max (ω x₀) 0 ≤ ∑ x : TorusGrid (2 ^ 1), max (ω x) 0 :=
      Finset.single_le_sum (fun x _ ↦ le_max_right _ _) (Finset.mem_univ x₀)
    have hrpow : (max (ω x₀) 0) ^ (1 / 2 : ℝ) ≤
        (∑ x : TorusGrid (2 ^ 1), max (ω x) 0) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (le_max_right _ _) hsingle (by norm_num)
    exact (mul_le_mul_of_nonneg_left hrpow (by norm_num)).trans hlow
  have hint_kr : Integrable (fun ω : EuclideanSpace ℝ (TorusGrid (2 ^ 1)) ↦
      signedKrUnbalancedDist 2 1
        (discreteSignedMeasure (fun x ↦ μ x + ω x)) (discreteSignedMeasure μ)) P :=
    integrable_signedKrUnbalancedDist_noise (p := 2) (by norm_num) zero_le_one μ hid
  have hint_eval : ∫ ω, (1 / 2 : ℝ) * (max (ω x₀) 0) ^ (1 / 2 : ℝ) ∂P =
      K_lo * σ ^ (1 / 2 : ℝ) := by
    rw [integral_const_mul]
    have hcomp : ∫ ω, (max (ω x₀) 0) ^ (1 / 2 : ℝ) ∂P =
        ∫ x : ℝ, (max x 0) ^ (1 / 2 : ℝ) ∂gaussianReal 0 (σ ^ 2).toNNReal :=
      heval.integral_comp (f := fun x : ℝ ↦ (max x 0) ^ (1 / 2 : ℝ))
        ((continuous_id.max continuous_const).rpow_const
          (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).aestronglyMeasurable
    rw [hcomp, integral_max_zero_rpow_gaussianReal _ (by norm_num),
      Real.coe_toNNReal _ (sq_nonneg σ), Real.mul_rpow zero_le_two (sq_nonneg σ),
      ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ_pos.le,
      show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) / 2) = 1 / 2 by norm_num]
    dsimp only [K_lo]; ring
  have hlow_int : K_lo * σ ^ (1 / 2 : ℝ) ≤
      ∫ ω, signedKrUnbalancedDist 2 1
        (discreteSignedMeasure (fun x ↦ μ x + ω x)) (discreteSignedMeasure μ) ∂P := by
    rw [← hint_eval]
    exact integral_mono_ae hhint_low hint_kr hae_ge
  have hσ_sqrt : σ ^ (1 / 2 : ℝ) = K_lo / (2 * K_hi) := by
    dsimp only [σ]
    rw [← Real.rpow_natCast (K_lo / (2 * K_hi)) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hrhs_eq :
      D ^ (2 : ℝ) * (2 : ℝ) ^ (3 * (2 : ℝ) - 1) * (σ / √(2 * Real.pi)) *
          ((2 ^ 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 - (lStar : ℝ)) - (2 : ℝ) ^ (1 - (1 : ℝ))) =
      K_hi * σ := by
    dsimp only [K_hi]; ring
  have hstrict : K_hi * σ < K_lo * σ ^ (1 / 2 : ℝ) := by
    rw [hσ_sqrt]
    dsimp only [σ]
    have h1 : K_hi * (K_lo / (2 * K_hi)) ^ 2 = K_lo ^ 2 / (4 * K_hi) := by
      field_simp [hK_hi_pos.ne']; ring
    have h2 : K_lo * (K_lo / (2 * K_hi)) = K_lo ^ 2 / (2 * K_hi) := by ring
    rw [h1, h2]
    have hpos : 0 < K_lo ^ 2 / (4 * K_hi) := by positivity
    have hdouble : K_lo ^ 2 / (2 * K_hi) = 2 * (K_lo ^ 2 / (4 * K_hi)) := by
      field_simp [hK_hi_pos.ne']; ring
    linarith
  linarith

end ErratumUnbalancedKR

end Papers.arxiv_2510_01015
