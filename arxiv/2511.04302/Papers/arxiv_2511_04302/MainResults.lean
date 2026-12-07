module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Angelini, Ursula Molter, "Two-Scale
   Frostman Measures", arXiv:2511.04302, https://arxiv.org/abs/2511.04302. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04302.Defs
public import Papers.arxiv_2511_04302.Preliminaries
public import Papers.arxiv_2511_04302.DyadicConstruction

/-!
# Main Results for Two-Scale Frostman Measures (`arXiv:2511.04302`)

This module formalizes the main theorems of Nicolás Angelini and Úrsula Molter,
*Two-Scale Frostman Measures* (`arXiv:2511.04302v2`), inside
`namespace Papers.arxiv_2511_04302`:

1. **Positivity and Scale Extraction Bridges**:
   - `nonempty_and_dim_pos_of_dyadicDim_pos`,
     `nonempty_and_dim_pos_of_lowerIntermediateDim_pos`, and
     `nonempty_and_dim_pos_of_upperIntermediateDim_pos`.
   - `exists_branching_threshold_of_lt_dyadicDim`,
     `exists_eps_cover_lower_bound_of_lt_upperIntermediateDim`, and
     `exists_eps_delta_cover_lower_bound_of_lt_lowerIntermediateDim`.
2. **Proposition 1.1 (Section 1, Eq. (2), lines 93–107)**:
   - `proposition_1_1_lower`, `proposition_1_1_upper`, and `proposition_1_1`: single-scale
     intermediate Frostman measures on `[δ^{1/θ}, δ]` for compact subsets of `ℝ^d`.
3. **Theorem 3.2 (Section 3, Eq. (4), lines 208–214) and
   the Unnumbered Introduction Theorem (Section 1, Eq. (3), lines 113–126)**:
   - `twoScaleFrostmanMeasure_of_classicalFrostmanMeasure`: the `s = t` reduction to classical
     Frostman measures (line 219).
   - `theorem_3_2_upper`, `theorem_3_2_lower`, `theorem_3_2`, and `intro_main_theorem`: existence
     of two-scale `(δ, s, t)`-Frostman measures on compact sets `E ⊆ ℝ^d` with `\mathcal{D}(E) > 0`.
4. **Question 3.1 Hierarchy (lines 404–407)**:
   - `twoScaleLowerDimQuestion_of_twoScaleHausdorffDimQuestion`: an affirmative answer to the
     Hausdorff-dimension formulation of Question 3.1 implies the lower-dimension formulation.
5. **Concrete Joint Non-Vacuity Witness (`alternatingDyadicCantorSet ⊆ EuclideanSpace ℝ (Fin 2)`)**:
   - `alternatingDyadicMap`, `alternatingDyadicCantorSet`,
     `isCompact_alternatingDyadicCantorSet`,
     `dyadicMinBranching_alternatingDyadicCantorSet`,
     `dyadicDim_alternatingDyadicCantorSet`,
     `one_le_lowerIntermediateDim_alternatingDyadicCantorSet`, and
     `theorem_3_2_nonvacuous_on_alternatingDyadicCantorSet`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04302

/-! ### Section 1: Positivity and Scale Extraction Bridges -/

/-- If a bounded set `E ⊆ ℝ^d` has positive dyadic dimension `0 < \mathcal{D}(E)`, then `E` is
nonempty and the ambient dimension satisfies `0 < d`. -/
theorem nonempty_and_dim_pos_of_dyadicDim_pos {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    (hpos : 0 < dyadicDim E) :
    E.Nonempty ∧ 0 < d := by
  have hne : E.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    subst hem
    have h0 : ∀ n : ℕ, dyadicMinBranching (∅ : Set (EuclideanSpace ℝ (Fin d))) n = 0 := fun n ↦ by
      have hact : activeDyadicCubes (∅ : Set (EuclideanSpace ℝ (Fin d))) n = ∅ := by
        ext m; simp [mem_activeDyadicCubes_iff Bornology.isBounded_empty]
      simp [dyadicMinBranching_def, hact]
    simp [dyadicDim_def, h0, liminf_const] at hpos
  refine ⟨hne, ?_⟩
  by_contra hd0
  have hd : d = 0 := Nat.eq_zero_of_not_pos hd0
  subst hd
  have h1 : ∀ n : ℕ, dyadicMinBranching E n = 1 := fun n ↦ by
    have hbounds := dyadicMinBranching_pos_and_le hE hne n
    omega
  simp [dyadicDim_def, h1, liminf_const] at hpos

/-- If a set `E ⊆ ℝ^d` has positive upper `θ`-intermediate dimension
`0 < \overline{\dim}_\theta E`, then `E` is nonempty and `0 < d`. -/
theorem nonempty_and_dim_pos_of_upperIntermediateDim_pos {d : ℕ} {θ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < Metric.upperIntermediateDim θ E) :
    E.Nonempty ∧ 0 < d := by
  refine ⟨?_, ?_⟩
  · by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    subst hem
    simp at hpos
  · by_contra hd0
    have hd : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd
    have hsub : E.Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
    rw [hsub.finite.upperIntermediateDim_eq_zero] at hpos
    exact lt_irrefl 0 hpos

/-- If a set `E ⊆ ℝ^d` has positive lower `θ`-intermediate dimension
`0 < \underline{\dim}_\theta E`, then `E` is nonempty and `0 < d`. -/
theorem nonempty_and_dim_pos_of_lowerIntermediateDim_pos {d : ℕ} {θ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < Metric.lowerIntermediateDim θ E) :
    E.Nonempty ∧ 0 < d := by
  refine ⟨?_, ?_⟩
  · by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    subst hem
    simp at hpos
  · by_contra hd0
    have hd : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd
    have hsub : E.Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
    rw [hsub.finite.lowerIntermediateDim_eq_zero] at hpos
    exact lt_irrefl 0 hpos

/-- If `E ⊆ ℝ^d` is bounded and `0 < s < \mathcal{D}(E)`, then there exists a threshold `N : ℕ`
such that `2^s \le \mathcal{N}_n(E)` for all `n ≥ N` (Section 3, line 220). -/
theorem exists_branching_threshold_of_lt_dyadicDim {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    {s : ℝ} (hs0 : 0 < s) (hs : s < dyadicDim E) :
    ∃ N : ℕ, ∀ n ≥ N, (2 : ℝ) ^ s ≤ (dyadicMinBranching E n : ℝ) := by
  obtain ⟨hne, _⟩ := nonempty_and_dim_pos_of_dyadicDim_pos hE (hs0.trans hs)
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ Real.log (dyadicMinBranching E n : ℝ) / Real.log 2) := by
    refine isBoundedUnder_of ⟨0, fun n ↦ ?_⟩
    have h1 := (dyadicMinBranching_pos_and_le hE hne n).1
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast h1)) (Real.log_nonneg (by norm_num))
  rw [dyadicDim_def] at hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hs hbdd_below)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : s < Real.log (dyadicMinBranching E n : ℝ) / Real.log 2 := hN n hn
  have hpos_n := (dyadicMinBranching_pos_and_le hE hne n).1
  rw [lt_div_iff₀ (Real.log_pos (by norm_num))] at hlt
  rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  exact (Real.exp_lt_exp.mpr hlt).le.trans_eq (Real.exp_log (by exact_mod_cast hpos_n))

/-- If `0 < θ ≤ 1`, `E ⊆ ℝ^d` is bounded, and `0 ≤ t < \overline{\dim}_\theta E`, then there
exists `ε > 0` such that for every `δ₀ > 0` there is a scale `δ ∈ (0, δ₀)` at which every
admissible `(δ, θ)`-intermediate cover `U` of `E` with summable `t`-diameter series satisfies
`ε < \sum_i |U_i|^t` (Section 3, Eq. (5), lines 229–233). -/
theorem exists_eps_cover_lower_bound_of_lt_upperIntermediateDim {d : ℕ} {θ t : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ht0 : 0 ≤ t) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) (ht : ENNReal.ofReal t < Metric.upperIntermediateDim θ E) :
    ∃ ε > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
      ∀ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
        IsIntermediateCover E θ δ U →
        Summable (fun i : I ↦ Metric.diam (U i) ^ t) →
        ε < coverDiamSum t U := by
  have hd : 1 ≤ d :=
    (nonempty_and_dim_pos_of_upperIntermediateDim_pos (zero_le.trans_lt ht)).2
  let t_nn : ℝ≥0 := ⟨t, ht0⟩
  have ht_nn : (t_nn : ℝ≥0∞) < Metric.upperIntermediateDim θ E :=
    (ENNReal.ofReal_eq_coe_nnreal ht0) ▸ ht
  rw [Metric.upperIntermediateDim_euclidean_eq_iInf_indexed_diam hd hE ⟨hθ0, hθ1⟩] at ht_nn
  have hnot :
      ¬ (∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
          E ⊆ ⋃ i, U i ∧ (∀ i, δ ^ (1 / θ) ≤ Metric.diam (U i) ∧ Metric.diam (U i) ≤ δ) ∧
          Summable (fun i ↦ Metric.diam (U i) ^ (t_nn : ℝ)) ∧
          (∑' i, Metric.diam (U i) ^ (t_nn : ℝ)) ≤ ε) := by
    intro h
    exact not_le_of_gt ht_nn (iInf₂_le t_nn h)
  push Not at hnot
  rcases hnot with ⟨ε, hε, hδ_ex⟩
  refine ⟨ε, hε, fun δ₀ hδ₀ ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_le, hcov⟩ := hδ_ex (δ₀ / 2) (half_pos hδ₀)
  refine ⟨δ, ⟨hδ_pos, hδ_le.trans_lt (half_lt_self hδ₀)⟩, fun I U hU hU_summ ↦ ?_⟩
  rw [isIntermediateCover_iff] at hU
  rw [coverDiamSum_def]
  exact hcov I U hU.2.1 (fun i ↦ by
    have hi := (hU.2.2 i).2
    rwa [lowerDiamBound_of_pos hθ0] at hi) hU_summ

/-- If `0 < θ ≤ 1`, `E ⊆ ℝ^d` is bounded, and `0 ≤ t < \underline{\dim}_\theta E`, then there
exist `ε > 0` and `δ₀ > 0` such that for every scale `δ ∈ (0, δ₀]`, every admissible
`(δ, θ)`-intermediate cover `U` of `E` with summable `t`-diameter series satisfies
`ε < \sum_i |U_i|^t` (Section 3, lines 229–233 and 392). -/
theorem exists_eps_delta_cover_lower_bound_of_lt_lowerIntermediateDim {d : ℕ} {θ t : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ht0 : 0 ≤ t) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) (ht : ENNReal.ofReal t < Metric.lowerIntermediateDim θ E) :
    ∃ ε > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∀ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
        IsIntermediateCover E θ δ U →
        Summable (fun i : I ↦ Metric.diam (U i) ^ t) →
        ε < coverDiamSum t U := by
  have hd : 1 ≤ d :=
    (nonempty_and_dim_pos_of_lowerIntermediateDim_pos (zero_le.trans_lt ht)).2
  let t_nn : ℝ≥0 := ⟨t, ht0⟩
  have ht_nn : (t_nn : ℝ≥0∞) < Metric.lowerIntermediateDim θ E :=
    (ENNReal.ofReal_eq_coe_nnreal ht0) ▸ ht
  rw [Metric.lowerIntermediateDim_euclidean_eq_iInf_indexed_diam hd hE ⟨hθ0, hθ1⟩] at ht_nn
  have hnot :
      ¬ (∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
          E ⊆ ⋃ i, U i ∧ (∀ i, δ ^ (1 / θ) ≤ Metric.diam (U i) ∧ Metric.diam (U i) ≤ δ) ∧
          Summable (fun i ↦ Metric.diam (U i) ^ (t_nn : ℝ)) ∧
          (∑' i, Metric.diam (U i) ^ (t_nn : ℝ)) ≤ ε) := by
    intro h
    exact not_le_of_gt ht_nn (iInf₂_le t_nn h)
  push Not at hnot
  rcases hnot with ⟨ε, δ₀, hε, hδ₀, hcov⟩
  refine ⟨ε, hε, δ₀, hδ₀, fun δ hδ I U hU hU_summ ↦ ?_⟩
  rw [isIntermediateCover_iff] at hU
  rw [coverDiamSum_def]
  exact hcov δ hδ.1 hδ.2 I U hU.2.1 (fun i ↦ by
    have hi := (hU.2.2 i).2
    rwa [lowerDiamBound_of_pos hθ0] at hi) hU_summ

/-! ### Section 2: Proposition 1.1 (Intermediate Frostman Measures) -/

/-- **Proposition 1.1, Part 1 (Lower intermediate Frostman measures)** (Section 1, lines 96–100):
if `E ⊆ ℝ^d` is compact, `θ ∈ (0, 1]`, and `0 < \underline{\dim}_\theta E`, then
for every `s ∈ (0, \underline{\dim}_\theta E)` there exists `c > 0` such that for every
`δ ∈ (0, 1)` there is a Radon Borel probability measure `μ_δ` supported on `E` satisfying
`μ_δ(B(x, r)) ≤ c r^s` for all `x ∈ E` and `δ^{1/θ} ≤ r ≤ δ`. -/
theorem proposition_1_1_lower {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsCompact E) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hdim : 0 < Metric.lowerIntermediateDim θ E)
    {s : ℝ} (hs0 : 0 < s) (hs : ENNReal.ofReal s < Metric.lowerIntermediateDim θ E) :
    ∃ c > 0, ∀ δ ∈ Ioo (0 : ℝ) 1,
      ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsIntermediateFrostmanMeasure E θ δ s c μ := by
  obtain ⟨_, hd⟩ := nonempty_and_dim_pos_of_lowerIntermediateDim_pos hdim
  obtain ⟨ε, hε, δ₀, hδ₀, hcov⟩ :=
    exists_eps_delta_cover_lower_bound_of_lt_lowerIntermediateDim hθ0 hθ1 hs0.le hE.isBounded hs
  let δ₁ : ℝ := min δ₀ (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀ (by norm_num)
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := min_le_left _ _
  have hδ₁_le_one : δ₁ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let c₀ : ℝ := (5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * s) / ε
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let c₁ : ℝ := (δ₁ ^ (1 / θ)) ^ (-s)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  let c : ℝ := max c₀ c₁
  have hc_pos : 0 < c := lt_max_of_lt_left hc₀_pos
  obtain ⟨μ₁, hμ₁⟩ := exists_intermediateFrostmanMeasure_of_cover_lower_bound hd hE hθ0 hθ1
    hs0 hε hδ₁_pos hδ₁_le_one (hcov δ₁ ⟨hδ₁_pos, hδ₁_le_δ₀⟩)
  refine ⟨c, hc_pos, fun δ hδ ↦ ?_⟩
  by_cases hle : δ ≤ δ₁
  · obtain ⟨μ, hμ⟩ := exists_intermediateFrostmanMeasure_of_cover_lower_bound hd hE hθ0 hθ1
      hs0 hε hδ.1 hδ.2.le (hcov δ ⟨hδ.1, hle.trans hδ₁_le_δ₀⟩)
    rw [isIntermediateFrostmanMeasure_iff] at hμ
    refine ⟨μ, isIntermediateFrostmanMeasure_iff.mpr ⟨hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2.1,
      fun x hx r hr1 hr2 ↦ (hμ.2.2.2.2 x hx r hr1 hr2).trans ?_⟩⟩
    have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hδ.1 _) hr1
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left c₀ c₁) (Real.rpow_nonneg hr_pos.le s))
  · push Not at hle
    rw [isIntermediateFrostmanMeasure_iff] at hμ₁
    have hprob := hμ₁.1
    refine ⟨μ₁, isIntermediateFrostmanMeasure_iff.mpr ⟨hprob, hμ₁.2.1, hμ₁.2.2.1, hμ₁.2.2.2.1,
      fun x _ r hr1 _ ↦ ?_⟩⟩
    have hpow_pos : 0 < δ₁ ^ (1 / θ) := Real.rpow_pos_of_pos hδ₁_pos _
    have hpow_le : δ₁ ^ (1 / θ) ≤ r :=
      (Real.rpow_le_rpow hδ₁_pos.le hle.le (one_div_nonneg.mpr hθ0.le)).trans hr1
    have hr_pos : 0 < r := lt_of_lt_of_le hpow_pos hpow_le
    have h1_le : (1 : ℝ) ≤ c * r ^ s := by
      calc (1 : ℝ) = c₁ * (δ₁ ^ (1 / θ)) ^ s := by
            dsimp only [c₁]
            rw [← Real.rpow_add hpow_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ c * r ^ s :=
            mul_le_mul (le_max_right c₀ c₁) (Real.rpow_le_rpow hpow_pos.le hpow_le hs0.le)
              (by positivity) hc_pos.le
    calc μ₁ (Metric.ball x r) ≤ μ₁ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by simp [measure_univ]
      _ ≤ ENNReal.ofReal (c * r ^ s) := ENNReal.ofReal_le_ofReal h1_le

/-- **Proposition 1.1, Part 2 (Upper intermediate Frostman measures)** (Section 1, Eq. (2),
lines 101–106): if `E ⊆ ℝ^d` is compact, `θ ∈ (0, 1]`, and `0 < \overline{\dim}_\theta E`,
then for every `s ∈ (0, \overline{\dim}_\theta E)` there exists `c > 0` such that for every
`δ₀ > 0` there exist `δ ∈ (0, δ₀)` and a Radon Borel probability measure `μ_δ` supported on `E`
satisfying `μ_δ(B(x, r)) ≤ c r^s` for all `x ∈ E` and `δ^{1/θ} ≤ r ≤ δ`. -/
theorem proposition_1_1_upper {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsCompact E) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hdim : 0 < Metric.upperIntermediateDim θ E)
    {s : ℝ} (hs0 : 0 < s) (hs : ENNReal.ofReal s < Metric.upperIntermediateDim θ E) :
    ∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
      ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsIntermediateFrostmanMeasure E θ δ s c μ := by
  obtain ⟨_, hd⟩ := nonempty_and_dim_pos_of_upperIntermediateDim_pos hdim
  obtain ⟨ε, hε, hcov⟩ :=
    exists_eps_cover_lower_bound_of_lt_upperIntermediateDim hθ0 hθ1 hs0.le hE.isBounded hs
  let c : ℝ := (5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * s) / ε
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, fun δ₀ hδ₀ ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_cov⟩ := hcov (min δ₀ 1) (lt_min hδ₀ zero_lt_one)
  have hδ_lt_δ₀ : δ < δ₀ := hδ.2.trans_le (min_le_left _ _)
  have hδ_le_one : δ ≤ 1 := hδ.2.le.trans (min_le_right _ _)
  obtain ⟨μ, hμ⟩ := exists_intermediateFrostmanMeasure_of_cover_lower_bound hd hE hθ0 hθ1
    hs0 hε hδ.1 hδ_le_one hδ_cov
  exact ⟨δ, ⟨hδ.1, hδ_lt_δ₀⟩, μ, hμ⟩

/-- **Proposition 1.1 (Combined lower and upper intermediate Frostman theorem)**
(Section 1, lines 93–107). -/
theorem proposition_1_1 {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsCompact E) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (0 < Metric.lowerIntermediateDim θ E →
      ∀ s : ℝ, 0 < s → ENNReal.ofReal s < Metric.lowerIntermediateDim θ E →
        ∃ c > 0, ∀ δ ∈ Ioo (0 : ℝ) 1,
          ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
            IsIntermediateFrostmanMeasure E θ δ s c μ) ∧
    (0 < Metric.upperIntermediateDim θ E →
      ∀ s : ℝ, 0 < s → ENNReal.ofReal s < Metric.upperIntermediateDim θ E →
        ∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
          ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
            IsIntermediateFrostmanMeasure E θ δ s c μ) :=
  ⟨fun hdim _ hs0 hs ↦ proposition_1_1_lower hE hθ0 hθ1 hdim hs0 hs,
   fun hdim _ hs0 hs ↦ proposition_1_1_upper hE hθ0 hθ1 hdim hs0 hs⟩

/-! ### Section 3: Theorem 3.2 and the Unnumbered Introduction Theorem -/

/-- When `s = t`, any classical Frostman measure `μ` on `E` with exponent `s` and constant `c`
is automatically a two-scale `(δ, s, s)`-Frostman measure for any `θ` and `δ` (Section 3, proof
of Theorem 3.2, line 219). -/
theorem twoScaleFrostmanMeasure_of_classicalFrostmanMeasure {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {θ δ s c : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsClassicalFrostmanMeasure E s c μ) :
    IsTwoScaleFrostmanMeasure E θ δ s s c μ := by
  rw [isClassicalFrostmanMeasure_iff] at hμ
  rw [isTwoScaleFrostmanMeasure_iff]
  refine ⟨hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2.1, ?_, ?_⟩
  · intro x _ r hr
    simpa [sub_self, Real.rpow_zero, mul_one] using hμ.2.2.2.2 x r hr.1
  · intro x _ r _
    by_cases hr0 : 0 < r
    · exact hμ.2.2.2.2 x r hr0
    · simp [Metric.ball_eq_empty.mpr (not_lt.mp hr0)]

/-- **Theorem 3.2 (Upper intermediate dimension regime)** (Section 3, Eq. (4), lines 208–211):
if `0 < θ ≤ 1`, `E ⊆ ℝ^d` is compact with `0 < \mathcal{D}(E)`,
`0 < t < \overline{\dim}_\theta E`, and `0 < s < \mathcal{D}(E)` with `s ≤ t`, then there exists
`c > 0` such that for all `δ₀ > 0` there exist `δ ∈ (0, δ₀)` and a Radon Borel probability
measure `μ_δ` supported on `E` satisfying `IsTwoScaleFrostmanMeasure E θ δ s t c μ_δ`. -/
theorem theorem_3_2_upper {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) (hD : 0 < dyadicDim E)
    {t s : ℝ} (ht0 : 0 < t) (ht : ENNReal.ofReal t < Metric.upperIntermediateDim θ E)
    (hs0 : 0 < s) (hs : s < dyadicDim E) (hst : s ≤ t) :
    ∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
      ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsTwoScaleFrostmanMeasure E θ δ s t c μ := by
  obtain ⟨_, hd⟩ := nonempty_and_dim_pos_of_dyadicDim_pos hE.isBounded hD
  obtain ⟨N, hN⟩ := exists_branching_threshold_of_lt_dyadicDim hE.isBounded hs0 hs
  obtain ⟨ε, hε, hcov⟩ :=
    exists_eps_cover_lower_bound_of_lt_upperIntermediateDim hθ0 hθ1 ht0.le hE.isBounded ht
  let c : ℝ := (5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (4 : ℝ) ^ t / ε
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, fun δ₀ hδ₀ ↦ ?_⟩
  let δ_N : ℝ := ((2 : ℝ) ^ (-(N : ℤ))) ^ θ
  have hδ_N_pos : 0 < δ_N := by dsimp only [δ_N]; positivity
  obtain ⟨δ, hδ, hδ_cov⟩ := hcov (min δ₀ (min 1 δ_N)) (lt_min hδ₀ (lt_min zero_lt_one hδ_N_pos))
  have hδ_lt_δ₀ : δ < δ₀ := hδ.2.trans_le (min_le_left _ _)
  have hδ_le_one : δ ≤ 1 := hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_N : δ ≤ δ_N := hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδN : δ ^ (1 / θ) ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
    calc δ ^ (1 / θ) ≤ δ_N ^ (1 / θ) :=
          Real.rpow_le_rpow hδ.1.le hδ_le_N (one_div_nonneg.mpr hθ0.le)
      _ = (2 : ℝ) ^ (-(N : ℤ)) := by
          dsimp only [δ_N]
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hθ0.ne', Real.rpow_one]
  obtain ⟨μ, hμ⟩ := exists_twoScaleFrostmanMeasure_of_cover_lower_bound hd hE hθ0 hθ1
    hs0 hst hε hN hδ.1 hδ_le_one hδN hδ_cov
  exact ⟨δ, ⟨hδ.1, hδ_lt_δ₀⟩, μ, hμ⟩

/-- **Theorem 3.2 (Lower intermediate dimension regime)** (Section 3, Eq. (4), line 213):
if `0 < θ ≤ 1`, `E ⊆ ℝ^d` is compact with `0 < \mathcal{D}(E)`, `0 < t < \underline{\dim}_\theta E`,
and `0 < s < \mathcal{D}(E)` with `s ≤ t`, then there exist `c > 0` and `δ₀ > 0` such that for
all `δ ∈ (0, δ₀]` there exists a Radon Borel probability measure `μ_δ` supported on `E`
satisfying `IsTwoScaleFrostmanMeasure E θ δ s t c μ_δ`. -/
theorem theorem_3_2_lower {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) (hD : 0 < dyadicDim E)
    {t s : ℝ} (ht0 : 0 < t) (ht : ENNReal.ofReal t < Metric.lowerIntermediateDim θ E)
    (hs0 : 0 < s) (hs : s < dyadicDim E) (hst : s ≤ t) :
    ∃ c > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsTwoScaleFrostmanMeasure E θ δ s t c μ := by
  obtain ⟨_, hd⟩ := nonempty_and_dim_pos_of_dyadicDim_pos hE.isBounded hD
  obtain ⟨N, hN⟩ := exists_branching_threshold_of_lt_dyadicDim hE.isBounded hs0 hs
  obtain ⟨ε, hε, δ₁, hδ₁, hcov⟩ :=
    exists_eps_delta_cover_lower_bound_of_lt_lowerIntermediateDim hθ0 hθ1 ht0.le hE.isBounded ht
  let c : ℝ := (5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (4 : ℝ) ^ t / ε
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let δ_N : ℝ := ((2 : ℝ) ^ (-(N : ℤ))) ^ θ
  have hδ_N_pos : 0 < δ_N := by dsimp only [δ_N]; positivity
  let δ₀ : ℝ := min δ₁ (min 1 δ_N)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (lt_min zero_lt_one hδ_N_pos)
  refine ⟨c, hc_pos, δ₀, hδ₀_pos, fun δ hδ ↦ ?_⟩
  have hδ_le_δ₁ : δ ≤ δ₁ := hδ.2.trans (min_le_left _ _)
  have hδ_le_one : δ ≤ 1 := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_N : δ ≤ δ_N := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδN : δ ^ (1 / θ) ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
    calc δ ^ (1 / θ) ≤ δ_N ^ (1 / θ) :=
          Real.rpow_le_rpow hδ.1.le hδ_le_N (one_div_nonneg.mpr hθ0.le)
      _ = (2 : ℝ) ^ (-(N : ℤ)) := by
          dsimp only [δ_N]
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hθ0.ne', Real.rpow_one]
  exact exists_twoScaleFrostmanMeasure_of_cover_lower_bound hd hE hθ0 hθ1
    hs0 hst hε hN hδ.1 hδ_le_one hδN (hcov δ ⟨hδ.1, hδ_le_δ₁⟩)

/-- **Theorem 3.2 (Combined Two-Scale Frostman Theorem)** (Section 3, Eq. (4),
lines 208–214). -/
theorem theorem_3_2 {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) (hD : 0 < dyadicDim E) :
    (∀ s t : ℝ, 0 < t → ENNReal.ofReal t < Metric.upperIntermediateDim θ E →
      0 < s → s < dyadicDim E → s ≤ t →
      ∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
        ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsTwoScaleFrostmanMeasure E θ δ s t c μ) ∧
    (∀ s t : ℝ, 0 < t → ENNReal.ofReal t < Metric.lowerIntermediateDim θ E →
      0 < s → s < dyadicDim E → s ≤ t →
      ∃ c > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsTwoScaleFrostmanMeasure E θ δ s t c μ) :=
  ⟨fun _ _ ht0 ht hs0 hs hst ↦ theorem_3_2_upper hθ0 hθ1 hE hD ht0 ht hs0 hs hst,
   fun _ _ ht0 ht hs0 hs hst ↦ theorem_3_2_lower hθ0 hθ1 hE hD ht0 ht hs0 hs hst⟩

/-- **Unnumbered Introduction Theorem** (Section 1, lines 113–126):
restatement of Theorem 3.2 in the introduction. -/
theorem intro_main_theorem {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) (hD : 0 < dyadicDim E) :
    (∀ s t : ℝ, 0 < t → ENNReal.ofReal t < Metric.upperIntermediateDim θ E →
      0 < s → s < dyadicDim E → s ≤ t →
      ∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
        ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsTwoScaleFrostmanMeasure E θ δ s t c μ) ∧
    (∀ s t : ℝ, 0 < t → ENNReal.ofReal t < Metric.lowerIntermediateDim θ E →
      0 < s → s < dyadicDim E → s ≤ t →
      ∃ c > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsTwoScaleFrostmanMeasure E θ δ s t c μ) :=
  theorem_3_2 hθ0 hθ1 hE hD

/-! ### Section 4: Question 3.1 Hierarchy -/

/-- **Question 3.1 Hierarchy** (Section 3, lines 404–407): since `\dim_L E \le \dim_H E` for every
compact set `E ⊆ ℝ^d`, an affirmative answer to the optimal Hausdorff-dimension formulation
`TwoScaleHausdorffDimQuestion d` implies an affirmative answer to the lower-dimension formulation
`TwoScaleLowerDimQuestion d`. -/
theorem twoScaleLowerDimQuestion_of_twoScaleHausdorffDimQuestion (d : ℕ)
    (h : TwoScaleHausdorffDimQuestion d) :
    TwoScaleLowerDimQuestion d := by
  rw [twoScaleLowerDimQuestion_def]
  rw [twoScaleHausdorffDimQuestion_def] at h
  intro θ hθ0 hθ1 E hE hL_pos
  have hle : Metric.lowerDim E ≤ dimH E := (dimension_chain_of_isCompact hθ1 hE).2.1
  obtain ⟨hup, hlo⟩ := h θ hθ0 hθ1 E hE (hL_pos.trans_le hle)
  refine ⟨fun s t hs0 hsL ht0 ht hst ↦ hup s t hs0 (hsL.trans_le hle) ht0 ht hst,
    fun s t hs0 hsL ht0 ht hst ↦ hlo s t hs0 (hsL.trans_le hle) ht0 ht hst⟩

/-! ### Section 5: Concrete Joint Non-Vacuity Witness (`alternatingDyadicCantorSet`) -/

/-- Alternating dyadic Cantor coding `ω ↦ (x₀(ω), x₁(ω)) ∈ EuclideanSpace ℝ (Fin 2)` where even bits
`k % 2 = 0` refine coordinate `0` and odd bits `k % 2 = 1` refine coordinate `1` at scale
`2^{-(k+1)}`. Because each coordinate skips every other dyadic bit, no point lies on a dyadic cube
boundary from below, and every active level-`n` dyadic cube splits into exactly `2` active
level-`(n+1)` dyadic subcubes. -/
noncomputable def alternatingDyadicMap (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    ∑' k : ℕ,
      (if k % 2 = i.val ∧ ω k = true then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))

/-- Unfolding lemma for `alternatingDyadicMap`. -/
theorem alternatingDyadicMap_def (ω : ℕ → Bool) :
    alternatingDyadicMap ω =
      WithLp.toLp 2 fun i : Fin 2 ↦
        ∑' k : ℕ,
          (if k % 2 = i.val ∧ ω k = true then (1 : ℝ) else 0) *
            (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  rfl

/-- Evaluation of `alternatingDyadicMap ω` at coordinate `i : Fin 2`. -/
@[simp]
theorem alternatingDyadicMap_apply (ω : ℕ → Bool) (i : Fin 2) :
    alternatingDyadicMap ω i =
      ∑' k : ℕ,
        (if k % 2 = i.val ∧ ω k = true then (1 : ℝ) else 0) *
          (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  rfl

/-- Evaluation of `alternatingDyadicMap ω` at coordinate `0`. -/
theorem alternatingDyadicMap_apply_zero (ω : ℕ → Bool) :
    alternatingDyadicMap ω 0 =
      ∑' k : ℕ,
        (if k % 2 = 0 ∧ ω k = true then (1 : ℝ) else 0) *
          (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  rfl

/-- Evaluation of `alternatingDyadicMap ω` at coordinate `1`. -/
theorem alternatingDyadicMap_apply_one (ω : ℕ → Bool) :
    alternatingDyadicMap ω 1 =
      ∑' k : ℕ,
        (if k % 2 = 1 ∧ ω k = true then (1 : ℝ) else 0) *
          (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  rfl

/-- The alternating dyadic Cantor subset `alternatingDyadicCantorSet ⊆ EuclideanSpace ℝ (Fin 2)`,
defined as the range of `alternatingDyadicMap`. -/
noncomputable def alternatingDyadicCantorSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  range alternatingDyadicMap

/-- Unfolding lemma for `alternatingDyadicCantorSet`. -/
theorem alternatingDyadicCantorSet_def :
    alternatingDyadicCantorSet = range alternatingDyadicMap := by
  rfl

private noncomputable def alternatingDyadicTerm (ω : ℕ → Bool) (i : Fin 2) (k : ℕ) : ℝ :=
  (if k % 2 = i.val ∧ ω k = true then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))

private lemma alternatingDyadicTerm_nonneg (ω : ℕ → Bool) (i : Fin 2) (k : ℕ) :
    0 ≤ alternatingDyadicTerm ω i k := by
  dsimp only [alternatingDyadicTerm]
  split_ifs <;> positivity

private lemma alternatingDyadicTerm_le (ω : ℕ → Bool) (i : Fin 2) (k : ℕ) :
    alternatingDyadicTerm ω i k ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  dsimp only [alternatingDyadicTerm]
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by positivity
  split_ifs <;> linarith

private lemma zpow_neg_succ_eq_inv_pow (k : ℕ) :
    (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
  rw [zpow_neg, zpow_natCast, pow_succ', mul_inv, inv_pow]

private lemma summable_zpow_neg_succ :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
  have heq : (fun k : ℕ ↦ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) =
      fun k : ℕ ↦ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
    ext k; exact zpow_neg_succ_eq_inv_pow k
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma summable_alternatingDyadicTerm (ω : ℕ → Bool) (i : Fin 2) :
    Summable (alternatingDyadicTerm ω i) :=
  Summable.of_nonneg_of_le (alternatingDyadicTerm_nonneg ω i)
    (alternatingDyadicTerm_le ω i) summable_zpow_neg_succ

private lemma continuous_alternatingDyadicMap : Continuous alternatingDyadicMap := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  refine continuous_tsum (u := fun k : ℕ ↦ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
    (fun k ↦ ?_) summable_zpow_neg_succ (fun k ω ↦ ?_)
  · have hproj : Continuous (fun ω : ℕ → Bool ↦ ω k) := continuous_apply k
    have hstep : Continuous (fun b : Bool ↦
        (if k % 2 = i.val ∧ b = true then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) :=
      continuous_of_discreteTopology
    exact hstep.comp hproj
  · change ‖alternatingDyadicTerm ω i k‖ ≤ _
    rw [Real.norm_of_nonneg (alternatingDyadicTerm_nonneg ω i k)]
    exact alternatingDyadicTerm_le ω i k

/-- `alternatingDyadicCantorSet` is a compact subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_alternatingDyadicCantorSet : IsCompact alternatingDyadicCantorSet :=
  isCompact_range continuous_alternatingDyadicMap

private def alternatingPrefixCoord : ℕ → (ℕ → Bool) → Fin 2 → ℤ
  | 0, _, _ => 0
  | n + 1, ω, i =>
    2 * alternatingPrefixCoord n ω i +
      if n % 2 = i.val ∧ ω n = true then 1 else 0

private lemma alternatingPrefixCoord_congr (n : ℕ) {ω₁ ω₂ : ℕ → Bool}
    (h : ∀ k < n, ω₁ k = ω₂ k) :
    alternatingPrefixCoord n ω₁ = alternatingPrefixCoord n ω₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext i
    simp only [alternatingPrefixCoord, ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)),
      h n (Nat.lt_succ_self n)]

private lemma dyadicAncestor_one_alternatingPrefixCoord_succ (n : ℕ) (ω : ℕ → Bool) :
    dyadicAncestor 1 (alternatingPrefixCoord (n + 1) ω) = alternatingPrefixCoord n ω := by
  ext i
  rw [dyadicAncestor_apply, pow_one]
  dsimp only [alternatingPrefixCoord]
  split_ifs <;> omega

private lemma sum_range_alternatingDyadicTerm (n : ℕ) (ω : ℕ → Bool) (i : Fin 2) :
    ∑ k ∈ Finset.range n, alternatingDyadicTerm ω i k =
      (alternatingPrefixCoord n ω i : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp [alternatingPrefixCoord]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    dsimp only [alternatingPrefixCoord, alternatingDyadicTerm]
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [show (-(n : ℤ)) = 1 + (-((n + 1 : ℕ) : ℤ)) by omega, zpow_add₀ two_ne_zero, zpow_one]
    rw [hpow]
    split_ifs <;> push_cast <;> ring

private lemma tsum_zpow_neg_add_succ (n : ℕ) :
    (∑' j : ℕ, (2 : ℝ) ^ (-((j + n + 1 : ℕ) : ℤ))) = (2 : ℝ) ^ (-(n : ℤ)) := by
  have heq : (fun j : ℕ ↦ (2 : ℝ) ^ (-((j + n + 1 : ℕ) : ℤ))) =
      fun j : ℕ ↦ ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) ^ j := by
    ext j
    have hexp : (-((j + n + 1 : ℕ) : ℤ)) = (-(n : ℤ)) + (-((j + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_add₀ two_ne_zero, zpow_neg_succ_eq_inv_pow, mul_assoc]
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private lemma dyadicCoord_alternatingDyadicMap (n : ℕ) (ω : ℕ → Bool) :
    dyadicCoord n (alternatingDyadicMap ω) = alternatingPrefixCoord n ω := by
  rw [← mem_dyadicCubeSet_iff, mem_dyadicCubeSet_iff_Ico]
  intro i
  have hsplit : alternatingDyadicMap ω i =
      (∑ k ∈ Finset.range n, alternatingDyadicTerm ω i k) +
        ∑' j : ℕ, alternatingDyadicTerm ω i (j + n) := by
    rw [alternatingDyadicMap_apply]
    exact (Summable.sum_add_tsum_nat_add n (summable_alternatingDyadicTerm ω i)).symm
  rw [hsplit, sum_range_alternatingDyadicTerm]
  have htail_nonneg : 0 ≤ ∑' j : ℕ, alternatingDyadicTerm ω i (j + n) :=
    tsum_nonneg fun j ↦ alternatingDyadicTerm_nonneg ω i (j + n)
  let j₀ : ℕ := if n % 2 = i.val then 1 else 0
  have hj₀_lt : alternatingDyadicTerm ω i (j₀ + n) < (2 : ℝ) ^ (-((j₀ + n + 1 : ℕ) : ℤ)) := by
    have hmod : (j₀ + n) % 2 ≠ i.val := by
      fin_cases i <;> dsimp only [j₀] <;> split_ifs <;> omega
    have hzero : alternatingDyadicTerm ω i (j₀ + n) = 0 := by
      simp [alternatingDyadicTerm, hmod]
    rw [hzero]
    positivity
  have htail_lt :
      (∑' j : ℕ, alternatingDyadicTerm ω i (j + n)) < (2 : ℝ) ^ (-(n : ℤ)) := by
    calc (∑' j : ℕ, alternatingDyadicTerm ω i (j + n))
        < ∑' j : ℕ, (2 : ℝ) ^ (-((j + n + 1 : ℕ) : ℤ)) :=
          Summable.tsum_lt_tsum (i := j₀)
            (fun j ↦ alternatingDyadicTerm_le ω i (j + n)) hj₀_lt
            ((summable_alternatingDyadicTerm ω i).comp_injective (add_left_injective n))
            (summable_zpow_neg_succ.comp_injective (add_left_injective n))
      _ = (2 : ℝ) ^ (-(n : ℤ)) := tsum_zpow_neg_add_succ n
  exact ⟨by linarith, by linarith⟩

private def alternatingChildIndex (n : ℕ) (m : Fin 2 → ℤ) (b : Bool) : Fin 2 → ℤ :=
  fun i ↦ 2 * m i + if n % 2 = i.val ∧ b = true then 1 else 0

private lemma alternatingChildIndex_false_ne_true (n : ℕ) (m : Fin 2 → ℤ) :
    alternatingChildIndex n m false ≠ alternatingChildIndex n m true := by
  intro h
  let i₀ : Fin 2 := ⟨n % 2, Nat.mod_lt n two_pos⟩
  have hi₀ := congrFun h i₀
  dsimp only [alternatingChildIndex, i₀] at hi₀
  simp at hi₀

private lemma activeChildrenFinset_alternatingDyadicCantorSet (n : ℕ)
    {m : Fin 2 → ℤ} (hm : m ∈ activeDyadicCubes alternatingDyadicCantorSet n) :
    activeChildrenFinset alternatingDyadicCantorSet n m =
      {alternatingChildIndex n m false, alternatingChildIndex n m true} := by
  have hbdd := isCompact_alternatingDyadicCantorSet.isBounded
  rw [mem_activeDyadicCubes_iff hbdd] at hm
  rcases hm with ⟨_, ⟨ω₀, rfl⟩, hω₀⟩
  rw [mem_dyadicCubeSet_iff, dyadicCoord_alternatingDyadicMap] at hω₀
  ext m'
  rw [mem_activeChildrenFinset_iff_activeDyadicCubes hbdd, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hanc, hm'_act⟩
    rw [mem_activeDyadicCubes_iff hbdd] at hm'_act
    rcases hm'_act with ⟨_, ⟨ω, rfl⟩, hω⟩
    rw [mem_dyadicCubeSet_iff, dyadicCoord_alternatingDyadicMap] at hω
    subst hω
    rw [dyadicAncestor_one_alternatingPrefixCoord_succ] at hanc
    have hchild : alternatingPrefixCoord (n + 1) ω = alternatingChildIndex n m (ω n) := by
      ext i
      simp only [alternatingPrefixCoord, alternatingChildIndex, hanc]
    rw [hchild]
    cases ω n <;> simp
  · rintro (rfl | rfl)
    · let ω_f : ℕ → Bool := Function.update ω₀ n false
      have hpre : alternatingPrefixCoord n ω_f = m := by
        rw [← hω₀]
        exact alternatingPrefixCoord_congr n fun k hk ↦ Function.update_of_ne hk.ne false ω₀
      have hω_fn : ω_f n = false := Function.update_self n false ω₀
      have hsucc : alternatingPrefixCoord (n + 1) ω_f = alternatingChildIndex n m false := by
        change alternatingChildIndex n (alternatingPrefixCoord n ω_f) (ω_f n) = _
        rw [hpre, hω_fn]
      rw [← hsucc]
      refine ⟨(dyadicAncestor_one_alternatingPrefixCoord_succ n ω_f).trans hpre, ?_⟩
      rw [mem_activeDyadicCubes_iff hbdd]
      refine ⟨alternatingDyadicMap ω_f, ⟨ω_f, rfl⟩, ?_⟩
      rw [mem_dyadicCubeSet_iff, dyadicCoord_alternatingDyadicMap]
    · let ω_t : ℕ → Bool := Function.update ω₀ n true
      have hpre : alternatingPrefixCoord n ω_t = m := by
        rw [← hω₀]
        exact alternatingPrefixCoord_congr n fun k hk ↦ Function.update_of_ne hk.ne true ω₀
      have hω_tn : ω_t n = true := Function.update_self n true ω₀
      have hsucc : alternatingPrefixCoord (n + 1) ω_t = alternatingChildIndex n m true := by
        change alternatingChildIndex n (alternatingPrefixCoord n ω_t) (ω_t n) = _
        rw [hpre, hω_tn]
      rw [← hsucc]
      refine ⟨(dyadicAncestor_one_alternatingPrefixCoord_succ n ω_t).trans hpre, ?_⟩
      rw [mem_activeDyadicCubes_iff hbdd]
      refine ⟨alternatingDyadicMap ω_t, ⟨ω_t, rfl⟩, ?_⟩
      rw [mem_dyadicCubeSet_iff, dyadicCoord_alternatingDyadicMap]

/-- At every level `n : ℕ`, the minimum dyadic branching number
`\mathcal{N}_n(\text{alternatingDyadicCantorSet})` is equal to `2`. -/
theorem dyadicMinBranching_alternatingDyadicCantorSet (n : ℕ) :
    dyadicMinBranching alternatingDyadicCantorSet n = 2 := by
  have hbdd := isCompact_alternatingDyadicCantorSet.isBounded
  have hne : alternatingDyadicCantorSet.Nonempty :=
    ⟨alternatingDyadicMap (fun _ ↦ false), ⟨fun _ ↦ false, rfl⟩⟩
  have hact_ne : (activeDyadicCubes alternatingDyadicCantorSet n).Nonempty :=
    (activeDyadicCubes_nonempty_iff hbdd n).mpr hne
  have hcount : ∀ m ∈ activeDyadicCubes alternatingDyadicCantorSet n,
      activeChildCount alternatingDyadicCantorSet n m = 2 := fun m hm ↦ by
    rw [activeChildCount_def, activeChildrenFinset_alternatingDyadicCantorSet n hm,
      Finset.card_pair (alternatingChildIndex_false_ne_true n m)]
  simp only [dyadicMinBranching_def, hact_ne, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := hact_ne
    exact (Finset.inf'_le _ hm).trans_eq (hcount m hm)
  · rw [Finset.le_inf'_iff]
    intro m hm
    exact (hcount m hm).ge

/-- The dyadic dimension `\mathcal{D}(\text{alternatingDyadicCantorSet})` is equal to `1`. -/
theorem dyadicDim_alternatingDyadicCantorSet :
    dyadicDim alternatingDyadicCantorSet = 1 := by
  rw [dyadicDim_def]
  have hconst :
      (fun n : ℕ ↦ Real.log (dyadicMinBranching alternatingDyadicCantorSet n : ℝ) / Real.log 2) =
        fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    rw [dyadicMinBranching_alternatingDyadicCantorSet, Nat.cast_ofNat,
      div_self (Real.log_pos one_lt_two).ne']
  rw [hconst, liminf_const]

/-- For every `θ ≤ 1`, the lower `θ`-intermediate dimension of `alternatingDyadicCantorSet`
is at least `1` (`1 ≤ \underline{\dim}_\theta(\text{alternatingDyadicCantorSet})`). -/
theorem one_le_lowerIntermediateDim_alternatingDyadicCantorSet {θ : ℝ} (hθ1 : θ ≤ 1) :
    (1 : ℝ≥0∞) ≤ Metric.lowerIntermediateDim θ alternatingDyadicCantorSet := by
  have hchain := dimension_chain_of_isCompact hθ1 isCompact_alternatingDyadicCantorSet
  have hD_le := dyadicDim_le_lowerDim isCompact_alternatingDyadicCantorSet
  rw [dyadicDim_alternatingDyadicCantorSet, ENNReal.ofReal_one] at hD_le
  exact hD_le.trans (hchain.2.1.trans hchain.2.2.1)

/-- **Joint Non-Vacuity of Theorem 3.2 on `alternatingDyadicCantorSet`**:
`alternatingDyadicCantorSet ⊆ EuclideanSpace ℝ (Fin 2)` jointly satisfies all hypotheses of
`theorem_3_2_lower` and `theorem_3_2_upper` for `θ = 1 / 2`, `s = 1 / 3`, and `t = 1 / 2`, and
carries two-scale `(δ, 1/3, 1/2)`-Frostman probability measures across all sufficiently small
scales `δ ∈ (0, δ₀]`. -/
theorem theorem_3_2_nonvacuous_on_alternatingDyadicCantorSet :
    IsCompact alternatingDyadicCantorSet ∧
      0 < dyadicDim alternatingDyadicCantorSet ∧
      ENNReal.ofReal (1 / 2) < Metric.lowerIntermediateDim (1 / 2) alternatingDyadicCantorSet ∧
      ENNReal.ofReal (1 / 2) < Metric.upperIntermediateDim (1 / 2) alternatingDyadicCantorSet ∧
      (1 / 3 : ℝ) < dyadicDim alternatingDyadicCantorSet ∧
      (∃ c > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
          IsTwoScaleFrostmanMeasure alternatingDyadicCantorSet (1 / 2) δ (1 / 3) (1 / 2) c μ) ∧
      (∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
        ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
          IsTwoScaleFrostmanMeasure alternatingDyadicCantorSet (1 / 2) δ (1 / 3) (1 / 2) c μ) := by
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hD : 0 < dyadicDim alternatingDyadicCantorSet := by
    rw [dyadicDim_alternatingDyadicCantorSet]; norm_num
  have hs : (1 / 3 : ℝ) < dyadicDim alternatingDyadicCantorSet := by
    rw [dyadicDim_alternatingDyadicCantorSet]; norm_num
  have hlo_ge1 : (1 : ℝ≥0∞) ≤ Metric.lowerIntermediateDim (1 / 2) alternatingDyadicCantorSet :=
    one_le_lowerIntermediateDim_alternatingDyadicCantorSet hθ1
  have ht_lo :
      ENNReal.ofReal (1 / 2) < Metric.lowerIntermediateDim (1 / 2) alternatingDyadicCantorSet := by
    have hlt : ENNReal.ofReal (1 / 2) < (1 : ℝ≥0∞) := by simp
    exact hlt.trans_le hlo_ge1
  have hlo_le_up :
      Metric.lowerIntermediateDim (1 / 2) alternatingDyadicCantorSet ≤
        Metric.upperIntermediateDim (1 / 2) alternatingDyadicCantorSet :=
    (dimension_chain_of_isCompact hθ1 isCompact_alternatingDyadicCantorSet).2.2.2.1
  have ht_up :
      ENNReal.ofReal (1 / 2) < Metric.upperIntermediateDim (1 / 2) alternatingDyadicCantorSet :=
    ht_lo.trans_le hlo_le_up
  refine ⟨isCompact_alternatingDyadicCantorSet, hD, ht_lo, ht_up, hs,
    theorem_3_2_lower hθ0 hθ1 isCompact_alternatingDyadicCantorSet hD
      (by norm_num) ht_lo (by norm_num) hs (by norm_num),
    theorem_3_2_upper hθ0 hθ1 isCompact_alternatingDyadicCantorSet hD
      (by norm_num) ht_up (by norm_num) hs (by norm_num)⟩

end Papers.arxiv_2511_04302
