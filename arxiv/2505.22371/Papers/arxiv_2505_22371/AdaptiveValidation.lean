module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Lederer, Anne Sabourin, Mahsa
   Taheri, "Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees",
   arXiv:2505.22371 (v2), https://arxiv.org/abs/2505.22371. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Adaptive Validation for Tail Index Estimation

Formalizes the Extreme Adaptive Validation (EAV) framework for tuning extreme sample sizes `k` in
tail-index estimation under standard Lean axioms. For an estimator `est : ℕ → Ω → ℝ` of `γ > 0` on
`(Ω, P)` with variance profile `V` and bias profile `B`, we define the grid oracle `oracleK`, prove
its error and optimality bounds, formalize the EAV stopping rule and selector `eavK`, and establish
uniform and high-probability adaptive error guarantees.

## Main declarations

* `IsVarianceProfile`, `IsBiasProfile`, `HasBiasVarianceBound`, `HasBiasVarianceDecompOn`,
  `HasBiasVarianceDecomp`, `supBias`, `isBiasProfile_supBias`.
* `gridTol`, `IsWideGrid`, `eventually_isWideGrid_Icc`, `oracleAdmissibleSet`, `oracleK`,
  `oracle_error_bound_on`, `oracle_error_bound`, `errorUpperE`, `errorUpperE_le_inf'_add_variance`,
  `oracleK_minimizes_explicit_bound`.
* `minExtremeKInf`, `minSampleN`, `le_oracleK_gridTol_iff`, `minSampleN_const_eq`,
  `exists_sampleN_bias_le`, `eavPairwiseCond`, `stoppingIndicator`, `eavAdmissibleSet`, `eavK`,
  `measurable_eavK`, `measurable_est_eavK`.
* `unifDevEvent`, `lemma_unifDev_eventE`, `prop_hatk_on_event`, `prop_hatk_prob`,
  `av_error_bound_on_event`, `av_error_bound_prob`, `av_error_bound_simplified_on_event`,
  `av_error_bound_simplified_prob`, `counterexample_prop_hatk_nonGrid`.

## Source correspondence

Formalizes `Contents2/SectionAV.tex` (`arXiv:2505.22371v2`):
`\label{cond:genericErrorDecomp}`, `\eqref{eq:assumptionGamma}`, `\label{cond:wideGrid}`,
`\eqref{eq:kstar}`, `\label{prop:errorOracle}`, `\label{prop:optimality_kS}`,
`\label{rem:interpretation_optimality}`, `\eqref{eq:defk0}`, `\eqref{eq:defn0}`,
`\eqref{eq:khat-gamma}`, `\eqref{eq:criterion}`, `\label{lem:UnifDev-eventE}`,
`\label{prop:hatk}`, and `\label{theo:AVguarantee}`.

In `arXiv:2505.22371v2`, `\label{prop:hatk}` (`SectionAV.tex`, lines 412–418) quantifies
`(j, k) ∈ {1, ..., k*(δ_G, n)}` instead of `j, k ∈ grid`. `counterexample_prop_hatk_nonGrid`
refutes the non-grid quantification on `TauCeti.Probability.uniformMeasure 0 1`, while
`prop_hatk_on_event` proves the repaired `grid`-restricted statement matching the paper's proof.
-/

public section
namespace Papers.arxiv_2505_22371
open MeasureTheory Set Filter
section ProfilesAndOracle
variable {Ω : Type*} {est : ℕ → Ω → ℝ} {γ δ : ℝ} {V : ℕ → ℝ → ℝ} {B : ℕ → ℕ → ℝ → ℝ}
  {n m k₀ : ℕ} {grid : Finset ℕ}

/-- Variance profile `V`: non-negative, non-increasing in `k ≥ 1`, and tending to `0` as `k → ∞`. -/
def IsVarianceProfile (V : ℕ → ℝ → ℝ) : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) 1, (∀ k, 1 ≤ k → 0 ≤ V k δ) ∧
    (∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ k₂ → V k₂ δ ≤ V k₁ δ) ∧ Tendsto (fun k ↦ V k δ) atTop (nhds 0)
@[simp, grind =] lemma isVarianceProfile_iff : IsVarianceProfile V ↔
    ∀ δ ∈ Ioo (0 : ℝ) 1, (∀ k, 1 ≤ k → 0 ≤ V k δ) ∧
      (∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ k₂ → V k₂ δ ≤ V k₁ δ) ∧
      Tendsto (fun k ↦ V k δ) atTop (nhds 0) := by rfl
/-- Bias profile `B`: non-negative, non-decreasing in `k ≥ 1`, and vanishing as `k / n → 0`. -/
def IsBiasProfile (B : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) 1, (∀ k n : ℕ, 0 ≤ B k n δ) ∧
    (∀ n : ℕ, ∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ k₂ → B k₁ n δ ≤ B k₂ n δ) ∧
    (∀ ε > 0, ∃ η > 0, ∀ k n : ℕ, 1 ≤ k → 0 < n → (k : ℝ) / (n : ℝ) < η → B k n δ < ε)
@[simp, grind =] lemma isBiasProfile_iff : IsBiasProfile B ↔
    ∀ δ ∈ Ioo (0 : ℝ) 1, (∀ k n : ℕ, 0 ≤ B k n δ) ∧
      (∀ n : ℕ, ∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ k₂ → B k₁ n δ ≤ B k₂ n δ) ∧
      (∀ ε > 0, ∃ η > 0, ∀ k n : ℕ, 1 ≤ k → 0 < n → (k : ℝ) / (n : ℝ) < η → B k n δ < ε) := by rfl
/-- Pointwise non-asymptotic bias-variance error bound on `k ∈ {1, ..., m}` at sample size `n`. -/
def HasBiasVarianceBound [MeasurableSpace Ω] (P : Measure Ω)
    (est : ℕ → Ω → ℝ) (γ : ℝ) (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ) (n m : ℕ) : Prop :=
  0 < γ ∧ (∀ k ∈ Finset.Icc 1 m, Measurable (est k)) ∧ ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Finset.Icc 1 m,
    P.real {ω | |est k ω - γ| ≤ γ * V k δ + B k n δ} ≥ 1 - δ
@[simp, grind =] lemma hasBiasVarianceBound_iff [MeasurableSpace Ω] {P : Measure Ω} :
    HasBiasVarianceBound P est γ V B n m ↔ 0 < γ ∧ (∀ k ∈ Finset.Icc 1 m, Measurable (est k)) ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Finset.Icc 1 m,
        P.real {ω | |est k ω - γ| ≤ γ * V k δ + B k n δ} ≥ 1 - δ := by rfl
/-- Bias-variance decomposition on index range `{1, ..., m}` at sample size `n`. -/
def HasBiasVarianceDecompOn [MeasurableSpace Ω] (P : Measure Ω)
    (est : ℕ → Ω → ℝ) (γ : ℝ) (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ) (n m : ℕ) : Prop :=
  IsVarianceProfile V ∧ IsBiasProfile B ∧ HasBiasVarianceBound P est γ V B n m
@[simp, grind =] lemma hasBiasVarianceDecompOn_iff [MeasurableSpace Ω] {P : Measure Ω} :
    HasBiasVarianceDecompOn P est γ V B n m ↔
      IsVarianceProfile V ∧ IsBiasProfile B ∧ HasBiasVarianceBound P est γ V B n m := by rfl
/-- Bias-variance decomposition on `{1, ..., n}` at sample size `n`. -/
def HasBiasVarianceDecomp [MeasurableSpace Ω] (P : Measure Ω)
    (est : ℕ → Ω → ℝ) (γ : ℝ) (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ) (n : ℕ) : Prop :=
  IsVarianceProfile V ∧ IsBiasProfile B ∧ HasBiasVarianceBound P est γ V B n n
@[simp, grind =] lemma hasBiasVarianceDecomp_iff [MeasurableSpace Ω] {P : Measure Ω} :
    HasBiasVarianceDecomp P est γ V B n ↔ HasBiasVarianceDecompOn P est γ V B n n := by rfl
/-- Running-maximum envelope `max_{1 ≤ j ≤ k} B(j, n, δ)` monotonicizing a bias term in `k`. -/
noncomputable def supBias (B : ℕ → ℕ → ℝ → ℝ) (k n : ℕ) (δ : ℝ) : ℝ :=
  if hk : 1 ≤ k then (Finset.Icc 1 k).sup' (Finset.nonempty_Icc.mpr hk) (fun j ↦ B j n δ) else 0
lemma le_supBias {k : ℕ} (hk : 1 ≤ k) : B k n δ ≤ supBias B k n δ := by
  unfold supBias; split_ifs; exact Finset.le_sup' (fun j ↦ B j n δ) (Finset.right_mem_Icc.mpr hk)
/-- Replacing a non-negative vanishing bias term `B` with `supBias B` yields `IsBiasProfile`. -/
theorem isBiasProfile_supBias (hnn : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ k n : ℕ, 1 ≤ k → 0 ≤ B k n δ)
    (hlim : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ η > 0,
      ∀ k n : ℕ, 1 ≤ k → 0 < n → (k : ℝ) / (n : ℝ) < η → B k n δ < ε) :
    IsBiasProfile (supBias B) := by
  refine fun δ hδ ↦ ⟨fun k n ↦ ?_, fun n k₁ k₂ hk₁ hle ↦ ?_, fun ε hε ↦ ?_⟩
  · by_cases hk : 1 ≤ k
    · exact (hnn δ hδ k n hk).trans (le_supBias hk)
    · unfold supBias; split_ifs; exact le_rfl
  · have := hk₁.trans hle; unfold supBias; split_ifs
    exact Finset.sup'_mono _ (Finset.Icc_subset_Icc_right hle) (Finset.nonempty_Icc.mpr hk₁)
  · obtain ⟨η, hη, hB⟩ := hlim δ hδ ε hε
    refine ⟨η, hη, fun k n hk hn hkn ↦ ?_⟩
    unfold supBias; split_ifs; rw [Finset.sup'_lt_iff]; intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj₁, hjk⟩
    exact hB j n hj₁ hn
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) (Nat.cast_nonneg n)).trans_lt hkn)

/-- Union-bound confidence tolerance `δ / |grid|` associated with a candidate grid. -/
noncomputable def gridTol (δ : ℝ) (grid : Finset ℕ) : ℝ := δ / (grid.card : ℝ)
@[simp, grind =] lemma gridTol_eq (δ : ℝ) (grid : Finset ℕ) :
    gridTol δ grid = δ / (grid.card : ℝ) := by rfl
lemma gridTol_mem_Ioo (hδ : δ ∈ Ioo (0 : ℝ) 1) (hne : grid.Nonempty) :
    gridTol δ grid ∈ Ioo (0 : ℝ) 1 := by
  have hc : (1 : ℝ) ≤ grid.card := by exact_mod_cast Finset.one_le_card.mpr hne
  exact ⟨div_pos hδ.1 (by linarith), (div_le_self hδ.1.le hc).trans_lt hδ.2⟩
lemma gridTol_lt_half (hδ : δ ∈ Ioo (0 : ℝ) 1) (hcard : 2 ≤ grid.card) :
    gridTol δ grid < 1 / 2 := by
  have hc : (2 : ℝ) ≤ grid.card := by exact_mod_cast hcard
  rw [gridTol_eq, div_lt_div_iff₀ (by linarith) two_pos]; linarith [hδ.1, hδ.2]

/-- Wide-grid condition: bias is `≤ γ * V` at `min grid` and `> γ * V` at `max grid`. -/
def IsWideGrid (γ : ℝ) (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ)
    (δ : ℝ) (n : ℕ) (grid : Finset ℕ) : Prop :=
  ∃ hne : grid.Nonempty, (∀ k ∈ grid, 1 ≤ k) ∧ B (grid.min' hne) n δ ≤ γ * V (grid.min' hne) δ ∧
    γ * V (grid.max' hne) δ < B (grid.max' hne) n δ
@[simp, grind =] lemma isWideGrid_iff : IsWideGrid γ V B δ n grid ↔
    ∃ hne : grid.Nonempty, (∀ k ∈ grid, 1 ≤ k) ∧ B (grid.min' hne) n δ ≤ γ * V (grid.min' hne) δ ∧
      γ * V (grid.max' hne) δ < B (grid.max' hne) n δ := by rfl
lemma IsWideGrid.nonempty (hw : IsWideGrid γ V B δ n grid) : grid.Nonempty := hw.choose
lemma IsWideGrid.one_le (hw : IsWideGrid γ V B δ n grid) : ∀ k ∈ grid, 1 ≤ k := hw.choose_spec.1

/-- Every wide grid contains at least two distinct elements since `min' ≠ max'`. -/
theorem IsWideGrid.two_le_card (hw : IsWideGrid γ V B δ n grid) : 2 ≤ grid.card := by
  rcases hw with ⟨hne, _, hmin, hmax⟩
  refine Finset.one_lt_card.mpr ⟨grid.min' hne, Finset.min'_mem _ hne,
    grid.max' hne, Finset.max'_mem _ hne, fun h ↦ by rw [h] at hmin; linarith⟩

/-- Under `IsBiasProfile B`, `V 1 δ > 0`, and `γ * V n δ < B n n δ` eventually, `Finset.Icc 1 n`
eventually satisfies `IsWideGrid`. -/
theorem eventually_isWideGrid_Icc_of_lt (hB : IsBiasProfile B) (hγ : 0 < γ)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hV1 : 0 < V 1 δ) (hmax : ∀ᶠ n in atTop, γ * V n δ < B n n δ) :
    ∀ᶠ n in atTop, IsWideGrid γ V B δ n (Finset.Icc 1 n) := by
  obtain ⟨η, hη, hsmall⟩ := (hB δ hδ).2.2 (γ * V 1 δ) (mul_pos hγ hV1)
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℝ) / η)
  have hNη : (1 : ℝ) < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
  filter_upwards [eventually_ge_atTop (max 1 N), hmax] with n hn hmx
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn; have hne := Finset.nonempty_Icc.mpr hn1
  have hmin_eq : (Finset.Icc 1 n).min' hne = 1 := le_antisymm
    (Finset.min'_le _ 1 (Finset.left_mem_Icc.mpr hn1)) (Finset.mem_Icc.mp (Finset.min'_mem _ _)).1
  have hmax_eq : (Finset.Icc 1 n).max' hne = n := le_antisymm
    (Finset.mem_Icc.mp (Finset.max'_mem _ _)).2 (Finset.le_max' _ n (Finset.right_mem_Icc.mpr hn1))
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right 1 N).trans hn)
  exact ⟨hne, fun k hk ↦ (Finset.mem_Icc.mp hk).1, hmin_eq.symm ▸ (hsmall 1 n le_rfl hn1
    ((div_lt_iff₀ (Nat.cast_pos.mpr hn1)).mpr (by norm_num; nlinarith))).le, hmax_eq.symm ▸ hmx⟩

/-- Under `IsVarianceProfile V` and `IsBiasProfile B`, if `V 1 δ > 0` and `B n n δ` stays bounded
away from zero, then `Finset.Icc 1 n` eventually satisfies `IsWideGrid`. -/
theorem eventually_isWideGrid_Icc (hV : IsVarianceProfile V) (hB : IsBiasProfile B) (hγ : 0 < γ)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hV1 : 0 < V 1 δ) (hBn : ∃ c > 0, ∀ᶠ n in atTop, c ≤ B n n δ) :
    ∀ᶠ n in atTop, IsWideGrid γ V B δ n (Finset.Icc 1 n) := by
  rcases hBn with ⟨c, hc, hBc⟩; refine eventually_isWideGrid_Icc_of_lt hB hγ hδ hV1 ?_
  filter_upwards [((hV δ hδ).2.2).eventually (Iio_mem_nhds (div_pos hc hγ)), hBc] with n hVn hB_ge
  exact (by simpa [mul_div_cancel₀ c hγ.ne'] using mul_lt_mul_of_pos_left hVn hγ : γ * V n δ < c
    ).trans_le hB_ge

/-- Subset of grid indices where bias does not exceed `γ * V`. -/
noncomputable def oracleAdmissibleSet (γ : ℝ) (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ)
    (δ : ℝ) (n : ℕ) (grid : Finset ℕ) : Finset ℕ := by
  classical exact grid.filter (fun k ↦ B k n δ ≤ γ * V k δ)
@[simp, grind =] lemma mem_oracleAdmissibleSet {k : ℕ} :
    k ∈ oracleAdmissibleSet γ V B δ n grid ↔ k ∈ grid ∧ B k n δ ≤ γ * V k δ := by
  classical simp [oracleAdmissibleSet]

/-- Bias-variance balancing oracle `k*(δ, n) = max {k ∈ grid : B(k, n, δ) ≤ γ V(k, δ)}`. -/
noncomputable def oracleK (γ : ℝ) (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ)
    (δ : ℝ) (n : ℕ) (grid : Finset ℕ) : ℕ := (oracleAdmissibleSet γ V B δ n grid).sup id
lemma oracleK_def : oracleK γ V B δ n grid = (oracleAdmissibleSet γ V B δ n grid).sup id := by rfl
private lemma finset_sup_id_mem {s : Finset ℕ} (hs : s.Nonempty) : s.sup id ∈ s :=
  (le_antisymm (Finset.sup_le fun _ hx ↦ Finset.le_max' s _ hx)
    (Finset.le_sup (f := id) (Finset.max'_mem s hs))) ▸ Finset.max'_mem s hs
private lemma oracleK_mem_adm (hw : IsWideGrid γ V B δ n grid) :
    oracleK γ V B δ n grid ∈ oracleAdmissibleSet γ V B δ n grid :=
  finset_sup_id_mem ⟨grid.min' hw.nonempty,
    mem_oracleAdmissibleSet.mpr ⟨Finset.min'_mem _ _, hw.choose_spec.2.1⟩⟩
lemma oracleK_mem_grid (hw : IsWideGrid γ V B δ n grid) : oracleK γ V B δ n grid ∈ grid :=
  (mem_oracleAdmissibleSet.mp (oracleK_mem_adm hw)).1
lemma bias_oracleK_le (hw : IsWideGrid γ V B δ n grid) :
    B (oracleK γ V B δ n grid) n δ ≤ γ * V (oracleK γ V B δ n grid) δ :=
  (mem_oracleAdmissibleSet.mp (oracleK_mem_adm hw)).2
lemma le_oracleK_of_mem_grid {k : ℕ} (hk : k ∈ grid) (hB : B k n δ ≤ γ * V k δ) :
    k ≤ oracleK γ V B δ n grid := Finset.le_sup (f := id) (mem_oracleAdmissibleSet.mpr ⟨hk, hB⟩)
lemma min'_le_oracleK (hw : IsWideGrid γ V B δ n grid) :
    grid.min' hw.nonempty ≤ oracleK γ V B δ n grid :=
  le_oracleK_of_mem_grid (Finset.min'_mem _ _) hw.choose_spec.2.1
lemma oracleK_lt_max' (hw : IsWideGrid γ V B δ n grid) :
    oracleK γ V B δ n grid < grid.max' hw.nonempty :=
  lt_of_le_of_ne (Finset.le_max' grid _ (oracleK_mem_grid hw)) fun heq ↦ by
    have hle := bias_oracleK_le hw; rw [heq] at hle; linarith [hw.choose_spec.2.2]
private lemma bias_le_of_le_oracleK (hγ : 0 ≤ γ) (hV : IsVarianceProfile V) (hB : IsBiasProfile B)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : IsWideGrid γ V B δ n grid)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ oracleK γ V B δ n grid) : B k n δ ≤ γ * V k δ :=
  ((hB δ hδ).2.1 n hk1 hk).trans
    ((bias_oracleK_le hw).trans (mul_le_mul_of_nonneg_left ((hV δ hδ).2.1 hk1 hk) hγ))
lemma le_oracleK_iff (hγ : 0 ≤ γ) (hV : IsVarianceProfile V) (hB : IsBiasProfile B)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : IsWideGrid γ V B δ n grid) {k : ℕ} (hk : k ∈ grid) :
    k ≤ oracleK γ V B δ n grid ↔ B k n δ ≤ γ * V k δ :=
  ⟨bias_le_of_le_oracleK hγ hV hB hδ hw (hw.one_le k hk), le_oracleK_of_mem_grid hk⟩
/-- On a wide grid, `k ∈ grid` satisfies `oracleK < k` iff `γ * V k δ < B k n δ`. -/
theorem gt_oracleK_iff (hγ : 0 ≤ γ) (hV : IsVarianceProfile V) (hB : IsBiasProfile B)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : IsWideGrid γ V B δ n grid) {k : ℕ} (hk : k ∈ grid) :
    oracleK γ V B δ n grid < k ↔ γ * V k δ < B k n δ := by
  rw [← not_le, le_oracleK_iff hγ hV hB hδ hw hk, not_le]

/-- Bias-free error bound for fixed `1 ≤ k ≤ oracleK` under `HasBiasVarianceDecompOn`. -/
theorem oracle_error_bound_on [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (hDecomp : HasBiasVarianceDecompOn P est γ V B n m) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hgrid : grid ⊆ Finset.Icc 1 m) (hw : IsWideGrid γ V B δ n grid)
    (hk1 : 1 ≤ k) (hk : k ≤ oracleK γ V B δ n grid) :
    P.real {ω | |γ - est k ω| ≤ 2 * γ * V k δ} ≥ 1 - δ := by
  rcases hDecomp with ⟨hV, hB, hγ, _, hprob⟩
  have hk_mem := Finset.mem_Icc.mpr
    ⟨hk1, hk.trans (Finset.mem_Icc.mp (hgrid (oracleK_mem_grid hw))).2⟩
  have hbias := bias_le_of_le_oracleK hγ.le hV hB hδ hw hk1 hk
  refine (hprob δ hδ k hk_mem).trans (measureReal_mono fun ω hω ↦ ?_)
  change |γ - est k ω| ≤ 2 * γ * V k δ
  rw [abs_sub_comm]; linarith [show |est k ω - γ| ≤ γ * V k δ + B k n δ from hω]

/-- Bias-free error bound for fixed `1 ≤ k ≤ oracleK` under `HasBiasVarianceDecomp`. -/
theorem oracle_error_bound [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (hDecomp : HasBiasVarianceDecomp P est γ V B n) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hgrid : grid ⊆ Finset.Icc 1 n) (hw : IsWideGrid γ V B δ n grid)
    (hk1 : 1 ≤ k) (hk : k ≤ oracleK γ V B δ n grid) :
    P.real {ω | |γ - est k ω| ≤ 2 * γ * V k δ} ≥ 1 - δ :=
  oracle_error_bound_on hDecomp hδ hgrid hw hk1 hk

/-- Combined bias-variance upper bound `E(k) = γ V(k, δ) + B(k, n, δ)` on estimation error. -/
def errorUpperE (γ : ℝ) (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ) (δ : ℝ) (n k : ℕ) : ℝ :=
  γ * V k δ + B k n δ
@[simp, grind =] lemma errorUpperE_eq {k : ℕ} :
    errorUpperE γ V B δ n k = γ * V k δ + B k n δ := by rfl

/-- Pointwise regret optimality: for `1 ≤ k ≤ oracleK` and `1 ≤ j`, `E(k) ≤ E(j) + γ V(k, δ)`. -/
theorem errorUpperE_le_add_variance (hγ : 0 ≤ γ) (hV : IsVarianceProfile V)
    (hB : IsBiasProfile B) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : IsWideGrid γ V B δ n grid)
    {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ oracleK γ V B δ n grid) (hj : 1 ≤ j) :
    errorUpperE γ V B δ n k ≤ errorUpperE γ V B δ n j + γ * V k δ := by
  simp only [errorUpperE_eq]; rcases le_or_gt k j with hkj | hjk
  · linarith [(hB δ hδ).2.1 n hk1 hkj, mul_nonneg hγ ((hV δ hδ).1 j hj)]
  · linarith [bias_le_of_le_oracleK hγ hV hB hδ hw hk1 hk,
      mul_le_mul_of_nonneg_left ((hV δ hδ).2.1 hj hjk.le) hγ, (hB δ hδ).1 j n]

/-- Approximate optimality of `oracleK` against `min_{1 ≤ j ≤ n} E(j)` up to regret `γ V(k, δ)`. -/
theorem errorUpperE_le_inf'_add_variance (hγ : 0 ≤ γ) (hV : IsVarianceProfile V)
    (hB : IsBiasProfile B) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hn : 1 ≤ n)
    (hw : IsWideGrid γ V B δ n grid) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ oracleK γ V B δ n grid) :
    errorUpperE γ V B δ n k ≤
      (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (errorUpperE γ V B δ n) + γ * V k δ := by
  obtain ⟨j, hj, hjeq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hn) (errorUpperE γ V B δ n)
  exact hjeq ▸ errorUpperE_le_add_variance hγ hV hB hδ hw hk1 hk (Finset.mem_Icc.mp hj).1

/-- `oracleK` minimizes `2 γ V(k, δ)` over `{k ∈ grid : E(k) ≤ 2 γ V(k, δ)}`. -/
theorem oracleK_minimizes_explicit_bound (hγ : 0 ≤ γ) (hV : IsVarianceProfile V)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : IsWideGrid γ V B δ n grid) :
    oracleK γ V B δ n grid ∈ grid ∧
      errorUpperE γ V B δ n (oracleK γ V B δ n grid) ≤ 2 * γ * V (oracleK γ V B δ n grid) δ ∧
      ∀ k ∈ grid, errorUpperE γ V B δ n k ≤ 2 * γ * V k δ →
        2 * γ * V (oracleK γ V B δ n grid) δ ≤ 2 * γ * V k δ := by
  refine ⟨oracleK_mem_grid hw, by simp only [errorUpperE_eq]; linarith [bias_oracleK_le hw], ?_⟩
  intro k hk hEk; simp only [errorUpperE_eq] at hEk
  have hBk : B k n δ ≤ γ * V k δ := by linarith
  nlinarith [(hV δ hδ).2.1 (hw.one_le k hk) (le_oracleK_of_mem_grid hk hBk)]

/-- Smallest `k ≥ 1` satisfying `V(k, gridTol δ grid) < 1 / 2`. -/
noncomputable def minExtremeKInf (V : ℕ → ℝ → ℝ) (δ : ℝ) (grid : Finset ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ V k (gridTol δ grid) < 1 / 2}
/-- Under `IsVarianceProfile V`, `{k ≥ 1 : V(k, δ_G) < 1 / 2}` is nonempty. -/
theorem exists_variance_lt_half (hV : IsVarianceProfile V) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hne : grid.Nonempty) : {k : ℕ | 1 ≤ k ∧ V k (gridTol δ grid) < 1 / 2}.Nonempty :=
  ((eventually_ge_atTop 1).and
    (((hV _ (gridTol_mem_Ioo hδ hne)).2.2).eventually (Iio_mem_nhds (by norm_num)))).exists
lemma one_le_minExtremeKInf (hV : IsVarianceProfile V) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hne : grid.Nonempty) : 1 ≤ minExtremeKInf V δ grid :=
  (Nat.sInf_mem (exists_variance_lt_half hV hδ hne)).1
lemma minExtremeKInf_le_of_lt_half {k : ℕ} (hk1 : 1 ≤ k) (hVk : V k (gridTol δ grid) < 1 / 2) :
    minExtremeKInf V δ grid ≤ k := Nat.sInf_le ⟨hk1, hVk⟩
/-- For every `k₀ ≥ minExtremeKInf V δ grid` and `k ≥ k₀`, `V(k, δ_G) < 1 / 2`. -/
theorem variance_lt_half_of_minExtremeKInf_le (hV : IsVarianceProfile V)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hne : grid.Nonempty) {k : ℕ}
    (hk₀ : minExtremeKInf V δ grid ≤ k₀) (hk : k₀ ≤ k) : V k (gridTol δ grid) < 1 / 2 := by
  obtain ⟨h1, hlt⟩ := Nat.sInf_mem (exists_variance_lt_half hV hδ hne)
  exact ((hV _ (gridTol_mem_Ioo hδ hne)).2.1 h1 (hk₀.trans hk)).trans_lt hlt

/-- Minimum full sample size `n₀(δ) = inf {n ≥ 1 : k₀ ≤ k*(δ_G(n), n)}`. -/
noncomputable def minSampleN (γ : ℝ) (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ)
    (δ : ℝ) (k₀ : ℕ) (gridFn : ℕ → Finset ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ k₀ ≤ oracleK γ V B (gridTol δ (gridFn n)) n (gridFn n)}
lemma minSampleN_def {gridFn : ℕ → Finset ℕ} : minSampleN γ V B δ k₀ gridFn =
    sInf {n : ℕ | 1 ≤ n ∧ k₀ ≤ oracleK γ V B (gridTol δ (gridFn n)) n (gridFn n)} := by rfl
/-- Under `k₀ ∈ grid` and `IsWideGrid` at `gridTol δ grid`, `k₀ ≤ oracleK` iff
`B(k₀, n, δ_G) ≤ γ V(k₀, δ_G)`. -/
theorem le_oracleK_gridTol_iff (hγ : 0 ≤ γ) (hV : IsVarianceProfile V) (hB : IsBiasProfile B)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hk₀ : k₀ ∈ grid) (hw : IsWideGrid γ V B (gridTol δ grid) n grid) :
    k₀ ≤ oracleK γ V B (gridTol δ grid) n grid ↔
      B k₀ n (gridTol δ grid) ≤ γ * V k₀ (gridTol δ grid) :=
  le_oracleK_iff hγ hV hB (gridTol_mem_Ioo hδ hw.nonempty) hw hk₀
/-- Constant-grid characterization `n₀(δ) = inf {n ≥ 1 : B(k₀, n, δ_G) ≤ γ V(k₀, δ_G)}`. -/
theorem minSampleN_const_eq (hγ : 0 ≤ γ) (hV : IsVarianceProfile V) (hB : IsBiasProfile B)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hk₀ : k₀ ∈ grid)
    (hw : ∀ n, 1 ≤ n → IsWideGrid γ V B (gridTol δ grid) n grid) :
    minSampleN γ V B δ k₀ (fun _ ↦ grid) =
      sInf {n : ℕ | 1 ≤ n ∧ B k₀ n (gridTol δ grid) ≤ γ * V k₀ (gridTol δ grid)} := by
  rw [minSampleN_def]; congr 1; ext n
  exact and_congr_right fun hn ↦ le_oracleK_gridTol_iff hγ hV hB hδ hk₀ (hw n hn)
/-- Since `B(k₀, n, δ_G) → 0` as `n → ∞`, `{n ≥ 1 : B(k₀, n, δ_G) ≤ γ V(k₀, δ_G)}` is nonempty
whenever `1 ≤ k₀` and `0 < γ * V(k₀, δ_G)`. -/
theorem exists_sampleN_bias_le (hB : IsBiasProfile B) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hne : grid.Nonempty) (hk₀ : 1 ≤ k₀) (hpos : 0 < γ * V k₀ (gridTol δ grid)) :
    {n : ℕ | 1 ≤ n ∧ B k₀ n (gridTol δ grid) ≤ γ * V k₀ (gridTol δ grid)}.Nonempty := by
  obtain ⟨η, hη, hsmall⟩ := (hB _ (gridTol_mem_Ioo hδ hne)).2.2 _ hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((k₀ : ℝ) / η))
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr <| by
    rintro rfl; linarith [le_max_left 0 ((k₀ : ℝ) / η)]
  refine ⟨n, hn1, (hsmall k₀ n hk₀ hn1 ?_).le⟩
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hn1)]
  nlinarith [(div_lt_iff₀ hη).mp ((le_max_right 0 ((k₀ : ℝ) / η)).trans_lt hn)]

/-- Pairwise EAV compatibility condition between grid candidates `k` and `j ≤ k`. -/
def eavPairwiseCond (est : ℕ → Ω → ℝ) (V : ℕ → ℝ → ℝ)
    (δ : ℝ) (grid : Finset ℕ) (k j : ℕ) (ω : Ω) : Prop :=
  |est k ω - est j ω| ≤
    (est k ω / (1 - 2 * V k (gridTol δ grid))) * (V j (gridTol δ grid) + 3 * V k (gridTol δ grid))
@[simp, grind =] lemma eavPairwiseCond_iff {k j : ℕ} {ω : Ω} :
    eavPairwiseCond est V δ grid k j ω ↔ |est k ω - est j ω| ≤
      (est k ω / (1 - 2 * V k (gridTol δ grid))) *
        (V j (gridTol δ grid) + 3 * V k (gridTol δ grid)) := by rfl

/-- Binary stopping indicator `S(k)` equal to `1` iff some `j ∈ grid`, `j ≤ k` violates
`eavPairwiseCond`. -/
noncomputable def stoppingIndicator (est : ℕ → Ω → ℝ) (V : ℕ → ℝ → ℝ)
    (δ : ℝ) (grid : Finset ℕ) (k : ℕ) (ω : Ω) : ℕ := by
  classical exact if ∃ j ∈ grid, j ≤ k ∧ ¬ eavPairwiseCond est V δ grid k j ω then 1 else 0
lemma stoppingIndicator_eq_one_iff {k} {ω : Ω} : stoppingIndicator est V δ grid k ω = 1 ↔
    ∃ j ∈ grid, j ≤ k ∧ ¬ eavPairwiseCond est V δ grid k j ω := by
  classical simp [stoppingIndicator]
lemma stoppingIndicator_eq_zero_iff {k} {ω : Ω} : stoppingIndicator est V δ grid k ω = 0 ↔
    ∀ j ∈ grid, j ≤ k → eavPairwiseCond est V δ grid k j ω := by classical simp [stoppingIndicator]

/-- Admissible EAV candidates `k ∈ grid` with `k₀ ≤ k` compatible with all `j ∈ grid`, `j ≤ k`. -/
noncomputable def eavAdmissibleSet (est : ℕ → Ω → ℝ) (V : ℕ → ℝ → ℝ)
    (δ : ℝ) (k₀ : ℕ) (grid : Finset ℕ) (ω : Ω) : Finset ℕ := by
  classical
  exact grid.filter (fun k ↦ k₀ ≤ k ∧ ∀ j ∈ grid, j ≤ k → eavPairwiseCond est V δ grid k j ω)
@[simp, grind =] lemma mem_eavAdmissibleSet {ω : Ω} {k : ℕ} :
    k ∈ eavAdmissibleSet est V δ k₀ grid ω ↔
      k ∈ grid ∧ k₀ ≤ k ∧ ∀ j ∈ grid, j ≤ k → eavPairwiseCond est V δ grid k j ω := by
  classical simp [eavAdmissibleSet]

/-- Data-driven Extreme Adaptive Validation (EAV) index selector. -/
noncomputable def eavK (est : ℕ → Ω → ℝ) (V : ℕ → ℝ → ℝ)
    (δ : ℝ) (k₀ : ℕ) (grid : Finset ℕ) (ω : Ω) : ℕ := (eavAdmissibleSet est V δ k₀ grid ω).sup id
lemma eavK_def {ω : Ω} :
    eavK est V δ k₀ grid ω = (eavAdmissibleSet est V δ k₀ grid ω).sup id := by rfl
lemma eavK_mem_eavAdmissibleSet {ω : Ω} (hne : (eavAdmissibleSet est V δ k₀ grid ω).Nonempty) :
    eavK est V δ k₀ grid ω ∈ eavAdmissibleSet est V δ k₀ grid ω := finset_sup_id_mem hne
lemma eavK_mem_grid {ω : Ω} (hne : (eavAdmissibleSet est V δ k₀ grid ω).Nonempty) :
    eavK est V δ k₀ grid ω ∈ grid := (mem_eavAdmissibleSet.mp (eavK_mem_eavAdmissibleSet hne)).1
lemma le_eavK_of_nonempty {ω : Ω} (hne : (eavAdmissibleSet est V δ k₀ grid ω).Nonempty) :
    k₀ ≤ eavK est V δ k₀ grid ω := (mem_eavAdmissibleSet.mp (eavK_mem_eavAdmissibleSet hne)).2.1

/-- Whenever `eavAdmissibleSet` is nonempty, `stoppingIndicator` is `0` at `eavK` and `1` at every
strictly larger candidate `k' ∈ grid`. -/
theorem stoppingIndicator_eavK_spec {ω : Ω} (hne : (eavAdmissibleSet est V δ k₀ grid ω).Nonempty) :
    stoppingIndicator est V δ grid (eavK est V δ k₀ grid ω) ω = 0 ∧
      ∀ k' ∈ grid, eavK est V δ k₀ grid ω < k' → stoppingIndicator est V δ grid k' ω = 1 := by
  have hmem := mem_eavAdmissibleSet.mp (eavK_mem_eavAdmissibleSet hne)
  refine ⟨stoppingIndicator_eq_zero_iff.mpr hmem.2.2, fun k' hk' hlt ↦ ?_⟩
  rw [stoppingIndicator_eq_one_iff]; by_contra hnot; push Not at hnot
  exact hlt.not_ge (Finset.le_sup (f := id)
    (mem_eavAdmissibleSet.mpr ⟨hk', hmem.2.1.trans hlt.le, hnot⟩))

/-- `eavK` is measurable whenever `est k` is measurable for every `k ∈ grid`. -/
theorem measurable_eavK [MeasurableSpace Ω] (hm : ∀ k ∈ grid, Measurable (est k)) :
    Measurable (eavK est V δ k₀ grid) := by
  let A : ℕ → Set Ω := fun k ↦ {ω | k ∈ eavAdmissibleSet est V δ k₀ grid ω}
  have hAm : ∀ k ∈ grid, MeasurableSet (A k) := fun k hk ↦ by
    have heq : A k = {ω : Ω | k₀ ≤ k} ∩
        ⋂ j ∈ grid, {ω | j ≤ k → eavPairwiseCond est V δ grid k j ω} := by ext ω; simp [A, hk]
    rw [heq]; refine (MeasurableSet.const _).inter (Finset.measurableSet_biInter grid fun j hj ↦ ?_)
    by_cases hjk : j ≤ k
    · have := hm k hk; have := hm j hj
      simpa [hjk, eavPairwiseCond_iff] using measurableSet_le (by fun_prop) (by fun_prop)
    · simp [hjk]
  have hfun : eavK est V δ k₀ grid = fun ω ↦ grid.sup (fun k ↦ (A k).indicator (fun _ ↦ k) ω) := by
    ext ω; refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) (Finset.sup_le fun k _ ↦ ?_)
    · exact (Set.indicator_of_mem (a := ω) hk (fun _ ↦ k)).symm.trans_le
        (Finset.le_sup (f := fun j ↦ (A j).indicator (fun _ ↦ j) ω) (mem_eavAdmissibleSet.mp hk).1)
    · by_cases hk : ω ∈ A k
      · rw [Set.indicator_of_mem hk, eavK_def]; exact Finset.le_sup (f := id) hk
      · rw [Set.indicator_of_notMem hk]; exact Nat.zero_le _
  rw [hfun]
  have haux : ∀ s ⊆ grid, Measurable (fun ω ↦ s.sup (fun k ↦ (A k).indicator (fun _ ↦ k) ω)) := by
    intro s hs; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      simpa [Finset.sup_insert] using
        (measurable_const.indicator (hAm a (hs (Finset.mem_insert_self a s)))).max
          (ih fun k hk ↦ hs (Finset.mem_insert_of_mem hk))
  exact haux grid Subset.rfl

/-- `ω ↦ est (eavK ... ω) ω` is measurable when `est k` is measurable on `grid` and at `0`. -/
theorem measurable_est_eavK [MeasurableSpace Ω]
    (hm : ∀ k ∈ grid, Measurable (est k)) (hm0 : Measurable (est 0)) :
    Measurable (fun ω ↦ est (eavK est V δ k₀ grid ω) ω) := by
  have hmem : ∀ ω, eavK est V δ k₀ grid ω ∈ insert 0 grid := fun ω ↦ by
    by_cases hne : (eavAdmissibleSet est V δ k₀ grid ω).Nonempty
    · exact Finset.mem_insert_of_mem (eavK_mem_grid hne)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [eavK, hne]
  have hsum : (fun ω ↦ est (eavK est V δ k₀ grid ω) ω) = fun ω ↦
      ∑ k ∈ insert 0 grid, {ω' | eavK est V δ k₀ grid ω' = k}.indicator (est k) ω := by
    ext ω; rw [Finset.sum_eq_single (eavK est V δ k₀ grid ω)]
    exacts [(Set.indicator_of_mem rfl _).symm, fun _ _ hne ↦ Set.indicator_of_notMem hne.symm _,
      fun hnot ↦ absurd (hmem ω) hnot]
  rw [hsum]; refine Finset.measurable_sum (insert 0 grid) fun k hk ↦
    ((Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ hm0) (hm k)).indicator
      (measurableSet_eq_fun (measurable_eavK hm) measurable_const)

/-- Favorable uniform-deviation event across all candidates `k ∈ grid`. -/
def unifDevEvent (est : ℕ → Ω → ℝ) (γ : ℝ)
    (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ) (δ : ℝ) (n : ℕ) (grid : Finset ℕ) : Set Ω :=
  ⋂ k ∈ grid, {ω | |est k ω - γ| ≤ γ * V k (gridTol δ grid) + B k n (gridTol δ grid)}
@[simp, grind =] lemma mem_unifDevEvent {ω : Ω} : ω ∈ unifDevEvent est γ V B δ n grid ↔
    ∀ k ∈ grid, |est k ω - γ| ≤ γ * V k (gridTol δ grid) + B k n (gridTol δ grid) := by
  simp [unifDevEvent]
lemma measurableSet_unifDevEvent [MeasurableSpace Ω] (hm : ∀ k ∈ grid, Measurable (est k)) :
    MeasurableSet (unifDevEvent est γ V B δ n grid) :=
  Finset.measurableSet_biInter grid fun k hk ↦ by
    have := hm k hk; exact measurableSet_le (by fun_prop) measurable_const

/-- Union-bound probability lower bound `P.real (unifDevEvent ...) ≥ 1 - δ`. -/
theorem prob_unifDevEvent_ge [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hBound : HasBiasVarianceBound P est γ V B n m)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hgrid : grid ⊆ Finset.Icc 1 m) :
    P.real (unifDevEvent est γ V B δ n grid) ≥ 1 - δ := by
  rcases hBound with ⟨_, hm, hprob⟩
  by_cases hne : grid.Nonempty
  · have hδG := gridTol_mem_Ioo hδ hne
    have hmeasE := measurableSet_unifDevEvent (γ := γ) (V := V) (B := B) (δ := δ) (n := n)
      fun k hk ↦ hm k (hgrid hk)
    have hcompl : P.real (unifDevEvent est γ V B δ n grid)ᶜ ≤ δ := by
      rw [unifDevEvent, Set.compl_iInter₂]
      refine (measureReal_biUnion_finset_le grid _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ gridTol δ grid) fun k hk ↦ ?_).trans_eq
        (by simp [gridTol, mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr hne.card_pos.ne')]))
      have := hm k (hgrid hk)
      rw [probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) measurable_const)]
      linarith [hprob (gridTol δ grid) hδG k (hgrid hk)]
    linarith [probReal_compl_eq_one_sub (μ := P) hmeasE]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [unifDevEvent, hne, Finset.notMem_empty, iInter_of_empty, iInter_univ, probReal_univ]
    linarith [hδ.1]

private lemma gamma_le_est_div_on_event (hγ : 0 < γ) (hV : IsVarianceProfile V)
    (hB : IsBiasProfile B) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hw : IsWideGrid γ V B (gridTol δ grid) n grid) (hk₀ : minExtremeKInf V δ grid ≤ k₀)
    {ω : Ω} (hω : ω ∈ unifDevEvent est γ V B δ n grid) {k : ℕ} (hk : k ∈ grid)
    (hk₀_le : k₀ ≤ k) (hk_le : k ≤ oracleK γ V B (gridTol δ grid) n grid) :
    0 < est k ω ∧ γ ≤ est k ω / (1 - 2 * V k (gridTol δ grid)) := by
  have hdenom : 0 < 1 - 2 * V k (gridTol δ grid) := by
    linarith [variance_lt_half_of_minExtremeKInf_le hV hδ hw.nonempty hk₀ hk₀_le]
  have hlow : γ * (1 - 2 * V k (gridTol δ grid)) ≤ est k ω := by
    linarith [mem_unifDevEvent.mp hω k hk,
      bias_le_of_le_oracleK hγ.le hV hB (gridTol_mem_Ioo hδ hw.nonempty) hw (hw.one_le k hk) hk_le,
      abs_sub_comm (est k ω) γ ▸ le_abs_self (γ - est k ω)]
  exact ⟨(mul_pos hγ hdenom).trans_le hlow, (le_div_iff₀ hdenom).mpr hlow⟩

/-- Uniform error bounds and empirical upper bound on `γ` across `grid` on `unifDevEvent`. -/
theorem lemma_unifDev_eventE [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hDecomp : HasBiasVarianceDecompOn P est γ V B n m) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hgrid : grid ⊆ Finset.Icc 1 m) (hw : IsWideGrid γ V B (gridTol δ grid) n grid)
    (hk₀ : minExtremeKInf V δ grid ≤ k₀) :
    MeasurableSet (unifDevEvent est γ V B δ n grid) ∧
      P.real (unifDevEvent est γ V B δ n grid) ≥ 1 - δ ∧
      (∀ ω ∈ unifDevEvent est γ V B δ n grid, ∀ k ∈ grid,
        k ≤ oracleK γ V B (gridTol δ grid) n grid →
          |est k ω - γ| ≤ γ * V k (gridTol δ grid) + B k n (gridTol δ grid) ∧
          γ * V k (gridTol δ grid) + B k n (gridTol δ grid) ≤ 2 * γ * V k (gridTol δ grid)) ∧
      (∀ ω ∈ unifDevEvent est γ V B δ n grid, ∀ k ∈ grid,
        k₀ ≤ k → k ≤ oracleK γ V B (gridTol δ grid) n grid →
          0 < est k ω ∧ γ ≤ est k ω / (1 - 2 * V k (gridTol δ grid))) := by
  rcases hDecomp with ⟨hV, hB, hBound⟩
  refine ⟨measurableSet_unifDevEvent fun k hk ↦ hBound.2.1 k (hgrid hk),
    prob_unifDevEvent_ge hBound hδ hgrid, fun ω hω k hk hk_le ↦ ?_,
    fun _ hω _ hk hk₀_le hk_le ↦
      gamma_le_est_div_on_event hBound.1 hV hB hδ hw hk₀ hω hk hk₀_le hk_le⟩
  have hbias := bias_le_of_le_oracleK hBound.1.le hV hB (gridTol_mem_Ioo hδ hw.nonempty) hw
    (hw.one_le k hk) hk_le
  exact ⟨mem_unifDevEvent.mp hω k hk, by linarith⟩

/-- On `unifDevEvent`, all `j, k ∈ grid` with `j ≤ k` and `k₀ ≤ k ≤ oracleK` satisfy the pairwise
deviation bound, implying `oracleK ∈ eavAdmissibleSet` and `oracleK ≤ eavK`. -/
theorem prop_hatk_on_event (hγ : 0 < γ) (hV : IsVarianceProfile V) (hB : IsBiasProfile B)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : IsWideGrid γ V B (gridTol δ grid) n grid)
    (hk₀ : minExtremeKInf V δ grid ≤ k₀) (hn₀ : k₀ ≤ oracleK γ V B (gridTol δ grid) n grid)
    {ω : Ω} (hω : ω ∈ unifDevEvent est γ V B δ n grid) :
    (∀ j ∈ grid, ∀ k ∈ grid, j ≤ k → k₀ ≤ k → k ≤ oracleK γ V B (gridTol δ grid) n grid →
      |est k ω - est j ω| ≤ (est k ω / (1 - 2 * V k (gridTol δ grid))) *
        (3 * V k (gridTol δ grid) + V j (gridTol δ grid))) ∧
      oracleK γ V B (gridTol δ grid) n grid ∈ eavAdmissibleSet est V δ k₀ grid ω ∧
      oracleK γ V B (gridTol δ grid) n grid ≤ eavK est V δ k₀ grid ω := by
  have hδG := gridTol_mem_Ioo hδ hw.nonempty
  have hpair : ∀ j ∈ grid, ∀ k ∈ grid, j ≤ k → k₀ ≤ k →
      k ≤ oracleK γ V B (gridTol δ grid) n grid →
        |est k ω - est j ω| ≤ (est k ω / (1 - 2 * V k (gridTol δ grid))) *
          (3 * V k (gridTol δ grid) + V j (gridTol δ grid)) := by
    intro j hj k hk hjk hk₀_le hk_le
    have htri : |est k ω - est j ω| ≤ |est k ω - γ| + |est j ω - γ| := by
      simpa [sub_sub_sub_cancel_right] using abs_sub (est k ω - γ) (est j ω - γ)
    have hdiff : |est k ω - est j ω| ≤ γ * (3 * V k (gridTol δ grid) + V j (gridTol δ grid)) := by
      linarith [mem_unifDevEvent.mp hω k hk, mem_unifDevEvent.mp hω j hj,
        (hB _ hδG).2.1 n (hw.one_le j hj) hjk,
        bias_le_of_le_oracleK hγ.le hV hB hδG hw (hw.one_le k hk) hk_le]
    exact hdiff.trans (mul_le_mul_of_nonneg_right
      (gamma_le_est_div_on_event hγ hV hB hδ hw hk₀ hω hk hk₀_le hk_le).2
      (by linarith [(hV _ hδG).1 k (hw.one_le k hk), (hV _ hδG).1 j (hw.one_le j hj)]))
  have hadm : oracleK γ V B (gridTol δ grid) n grid ∈ eavAdmissibleSet est V δ k₀ grid ω :=
    mem_eavAdmissibleSet.mpr ⟨oracleK_mem_grid hw, hn₀, fun j hj hjk ↦ by
      rw [eavPairwiseCond_iff, add_comm (V j _)]
      exact hpair j hj _ (oracleK_mem_grid hw) hjk hn₀ le_rfl⟩
  exact ⟨hpair, hadm, Finset.le_sup (f := id) hadm⟩

/-- With probability at least `1 - δ`, `oracleK ≤ eavK`. -/
theorem prop_hatk_prob [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hDecomp : HasBiasVarianceDecompOn P est γ V B n m) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hgrid : grid ⊆ Finset.Icc 1 m) (hw : IsWideGrid γ V B (gridTol δ grid) n grid)
    (hk₀ : minExtremeKInf V δ grid ≤ k₀) (hn₀ : k₀ ≤ oracleK γ V B (gridTol δ grid) n grid) :
    P.real {ω | oracleK γ V B (gridTol δ grid) n grid ≤ eavK est V δ k₀ grid ω} ≥ 1 - δ := by
  rcases hDecomp with ⟨hV, hB, hBound⟩
  exact (prob_unifDevEvent_ge hBound hδ hgrid).trans
    (measureReal_mono fun _ hω ↦ (prop_hatk_on_event hBound.1 hV hB hδ hw hk₀ hn₀ hω).2.2)

private lemma av_event_core (hγ : 0 < γ) (hV : IsVarianceProfile V) (hB : IsBiasProfile B)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : IsWideGrid γ V B (gridTol δ grid) n grid)
    (hk₀ : minExtremeKInf V δ grid ≤ k₀) (hn₀ : k₀ ≤ oracleK γ V B (gridTol δ grid) n grid)
    {ω : Ω} (hω : ω ∈ unifDevEvent est γ V B δ n grid) :
    let δG := gridTol δ grid; let kStar := oracleK γ V B δG n grid
    let kHat := eavK est V δ k₀ grid ω
    0 ≤ V kHat δG ∧ 0 ≤ V kStar δG ∧ V kHat δG ≤ V kStar δG ∧
      (0 < V kStar δG → 0 ≤ est kHat ω / (1 - 2 * V kHat δG)) ∧
      |est kHat ω - γ| ≤ (4 * est kHat ω / (1 - 2 * V kHat δG) + 2 * γ) * V kStar δG := by
  let δG := gridTol δ grid; let kStar := oracleK γ V B δG n grid; let kHat := eavK est V δ k₀ grid ω
  change 0 ≤ V kHat δG ∧ 0 ≤ V kStar δG ∧ V kHat δG ≤ V kStar δG ∧
    (0 < V kStar δG → 0 ≤ est kHat ω / (1 - 2 * V kHat δG)) ∧
    |est kHat ω - γ| ≤ (4 * est kHat ω / (1 - 2 * V kHat δG) + 2 * γ) * V kStar δG
  have hδG := gridTol_mem_Ioo hδ hw.nonempty
  obtain ⟨_, hadm_star, hkStar_le⟩ := prop_hatk_on_event hγ hV hB hδ hw hk₀ hn₀ hω
  have hmem_hat := mem_eavAdmissibleSet.mp (eavK_mem_eavAdmissibleSet ⟨kStar, hadm_star⟩)
  have hpair : |est kHat ω - est kStar ω| ≤
      (est kHat ω / (1 - 2 * V kHat δG)) * (V kStar δG + 3 * V kHat δG) :=
    eavPairwiseCond_iff.mp (hmem_hat.2.2 kStar (oracleK_mem_grid hw) hkStar_le)
  have hstar_err : |est kStar ω - γ| ≤ 2 * γ * V kStar δG := by
    linarith [mem_unifDevEvent.mp hω kStar (oracleK_mem_grid hw), bias_oracleK_le hw]
  have htri : |est kHat ω - γ| ≤ |est kHat ω - est kStar ω| + |est kStar ω - γ| := by
    simpa [sub_add_sub_cancel] using abs_add_le (est kHat ω - est kStar ω) (est kStar ω - γ)
  have hkStar1 := hw.one_le kStar (oracleK_mem_grid hw)
  have hVhat_nn := (hV δG hδG).1 kHat (hkStar1.trans hkStar_le)
  have hVstar_nn := (hV δG hδG).1 kStar hkStar1
  have hV_anti : V kHat δG ≤ V kStar δG := (hV δG hδG).2.1 hkStar1 hkStar_le
  have hq : 0 < V kStar δG → 0 ≤ est kHat ω / (1 - 2 * V kHat δG) := fun _ ↦
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hpair) (by linarith)
  refine ⟨hVhat_nn, hVstar_nn, hV_anti, hq, ?_⟩
  rcases eq_or_lt_of_le hVstar_nn with hV0 | hVpos
  · have hVhat0 : V kHat δG = 0 := le_antisymm (hV_anti.trans_eq hV0.symm) hVhat_nn
    rw [← hV0, hVhat0] at hpair; rw [← hV0] at hstar_err ⊢; linarith
  · have h4 : V kStar δG + 3 * V kHat δG ≤ 4 * V kStar δG := by linarith
    have hfirst : |est kHat ω - est kStar ω| ≤
        (4 * est kHat ω / (1 - 2 * V kHat δG)) * V kStar δG :=
      hpair.trans ((mul_le_mul_of_nonneg_left h4 (hq hVpos)).trans_eq (by ring))
    linarith

/-- Event-wise non-asymptotic error bound for `est (eavK ...)` on `unifDevEvent`. -/
theorem av_error_bound_on_event (hγ : 0 < γ) (hV : IsVarianceProfile V) (hB : IsBiasProfile B)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : IsWideGrid γ V B (gridTol δ grid) n grid)
    (hk₀ : minExtremeKInf V δ grid ≤ k₀) (hn₀ : k₀ ≤ oracleK γ V B (gridTol δ grid) n grid)
    {ω : Ω} (hω : ω ∈ unifDevEvent est γ V B δ n grid) :
    |est (eavK est V δ k₀ grid ω) ω - γ| ≤
      (4 * est (eavK est V δ k₀ grid ω) ω /
          (1 - 2 * V (eavK est V δ k₀ grid ω) (gridTol δ grid)) + 2 * γ) *
        V (oracleK γ V B (gridTol δ grid) n grid) (gridTol δ grid) :=
  (av_event_core hγ hV hB hδ hw hk₀ hn₀ hω).2.2.2.2

/-- High-probability non-asymptotic error bound for `est (eavK ...)`. -/
theorem av_error_bound_prob [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hDecomp : HasBiasVarianceDecompOn P est γ V B n m) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hgrid : grid ⊆ Finset.Icc 1 m) (hw : IsWideGrid γ V B (gridTol δ grid) n grid)
    (hk₀ : minExtremeKInf V δ grid ≤ k₀) (hn₀ : k₀ ≤ oracleK γ V B (gridTol δ grid) n grid) :
    P.real {ω | |est (eavK est V δ k₀ grid ω) ω - γ| ≤
      (4 * est (eavK est V δ k₀ grid ω) ω /
          (1 - 2 * V (eavK est V δ k₀ grid ω) (gridTol δ grid)) + 2 * γ) *
        V (oracleK γ V B (gridTol δ grid) n grid) (gridTol δ grid)} ≥ 1 - δ := by
  rcases hDecomp with ⟨hV, hB, hBound⟩
  exact (prob_unifDevEvent_ge hBound hδ hgrid).trans
    (measureReal_mono fun _ hω ↦ av_error_bound_on_event hBound.1 hV hB hδ hw hk₀ hn₀ hω)

/-- Simplified event-wise error bound for `est (eavK ...)` when `V(k*, δ_G) < 1 / 6`. -/
theorem av_error_bound_simplified_on_event (hγ : 0 < γ) (hV : IsVarianceProfile V)
    (hB : IsBiasProfile B) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hw : IsWideGrid γ V B (gridTol δ grid) n grid) (hk₀ : minExtremeKInf V δ grid ≤ k₀)
    (hn₀ : k₀ ≤ oracleK γ V B (gridTol δ grid) n grid)
    (hV6 : V (oracleK γ V B (gridTol δ grid) n grid) (gridTol δ grid) < 1 / 6)
    {ω : Ω} (hω : ω ∈ unifDevEvent est γ V B δ n grid) :
    |est (eavK est V δ k₀ grid ω) ω - γ| ≤
      (6 * γ / (1 - 6 * V (oracleK γ V B (gridTol δ grid) n grid) (gridTol δ grid))) *
        V (oracleK γ V B (gridTol δ grid) n grid) (gridTol δ grid) := by
  let δG := gridTol δ grid; let kStar := oracleK γ V B δG n grid; let kHat := eavK est V δ k₀ grid ω
  change |est kHat ω - γ| ≤ (6 * γ / (1 - 6 * V kStar δG)) * V kStar δG
  obtain ⟨_, hVstar_nn, hV_anti, hq, hgen⟩ := av_event_core hγ hV hB hδ hw hk₀ hn₀ hω
  rcases eq_or_lt_of_le hVstar_nn with hV0 | hVpos
  · rw [← hV0] at hgen ⊢; linarith
  · have hdenom_hat : 0 < 1 - 2 * V kHat δG := by linarith
    have hdenom_star : 0 < 1 - 2 * V kStar δG := by linarith
    have hest_nn : 0 ≤ est kHat ω := by
      have hm := mul_nonneg (hq hVpos) hdenom_hat.le; rwa [div_mul_cancel₀ _ hdenom_hat.ne'] at hm
    have hdiv_le : 4 * est kHat ω / (1 - 2 * V kHat δG) ≤
        (4 * |est kHat ω - γ| + 4 * γ) / (1 - 2 * V kStar δG) :=
      (div_le_div_of_nonneg_left (by linarith) hdenom_star (by linarith)).trans
        (div_le_div_of_nonneg_right (by linarith [le_abs_self (est kHat ω - γ)]) hdenom_star.le)
    have hclear := mul_le_mul_of_nonneg_right
      (hgen.trans (mul_le_mul_of_nonneg_right (add_le_add hdiv_le le_rfl) hVstar_nn)) hdenom_star.le
    have hrhs : ((4 * |est kHat ω - γ| + 4 * γ) / (1 - 2 * V kStar δG) + 2 * γ) *
          V kStar δG * (1 - 2 * V kStar δG) = (4 * |est kHat ω - γ| + 4 * γ) * V kStar δG +
          2 * γ * V kStar δG * (1 - 2 * V kStar δG) := by
      linear_combination V kStar δG * div_mul_cancel₀ (4 * |est kHat ω - γ| + 4 * γ) hdenom_star.ne'
    rw [hrhs] at hclear
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - 6 * V kStar δG)]
    linarith [mul_nonneg hγ.le (sq_nonneg (V kStar δG))]

/-- High-probability simplified error bound for `est (eavK ...)` when `V(k*, δ_G) < 1 / 6`. -/
theorem av_error_bound_simplified_prob [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hDecomp : HasBiasVarianceDecompOn P est γ V B n m)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hgrid : grid ⊆ Finset.Icc 1 m)
    (hw : IsWideGrid γ V B (gridTol δ grid) n grid) (hk₀ : minExtremeKInf V δ grid ≤ k₀)
    (hn₀ : k₀ ≤ oracleK γ V B (gridTol δ grid) n grid)
    (hV6 : V (oracleK γ V B (gridTol δ grid) n grid) (gridTol δ grid) < 1 / 6) :
    P.real {ω | |est (eavK est V δ k₀ grid ω) ω - γ| ≤
      (6 * γ / (1 - 6 * V (oracleK γ V B (gridTol δ grid) n grid) (gridTol δ grid))) *
        V (oracleK γ V B (gridTol δ grid) n grid) (gridTol δ grid)} ≥ 1 - δ := by
  rcases hDecomp with ⟨hV, hB, hBound⟩
  exact (prob_unifDevEvent_ge hBound hδ hgrid).trans
    (measureReal_mono fun _ hω ↦ av_error_bound_simplified_on_event hBound.1 hV hB hδ hw hk₀ hn₀
      hV6 hω)

end ProfilesAndOracle

private noncomputable def ceV (k : ℕ) (δ' : ℝ) : ℝ :=
  (if δ' < 1 / 4 then (5 : ℝ) else 1 / 10) / (k : ℝ)
private noncomputable def ceB (k n : ℕ) (_ : ℝ) : ℝ :=
  if 11 * k ≤ 10 * n then 0 else (k : ℝ) / (n : ℝ)
private noncomputable def ceQuarter (j : ℕ) : Set ℝ :=
  Ioc (((j - 2 : ℕ) : ℝ) / 4) (((j - 1 : ℕ) : ℝ) / 4)
private noncomputable def ceEst (k : ℕ) (ω : ℝ) : ℝ :=
  if k ∈ ({2, 3, 4, 5} : Finset ℕ) then 1 + (ceQuarter k).indicator (fun _ ↦ (1 : ℝ)) ω else 1

/-- Counterexample on `(ℝ, uniformMeasure 0 1)` with `n = 11`, `grid = {1, 10, 11}`, and `δ = 3 / 4`
(`gridTol = 1 / 4`) satisfying `HasBiasVarianceDecomp`, `IsWideGrid`, `minExtremeKInf = 1`, and
`oracleK = 10`, where the pairwise deviation inequality fails at every `ω ∈ (0, 1)` for some
`j ∈ {2, 3, 4, 5}` and hence on every event of probability `≥ 1 - δ`. -/
theorem counterexample_prop_hatk_nonGrid :
    ∃ (V : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ → ℝ) (est : ℕ → ℝ → ℝ),
      let P := TauCeti.Probability.uniformMeasure 0 1
      let grid : Finset ℕ := {1, 10, 11}; let δ : ℝ := 3 / 4
      let kStar := oracleK 1 V B (gridTol δ grid) 11 grid
      HasBiasVarianceDecomp P est 1 V B 11 ∧ IsWideGrid 1 V B (gridTol δ grid) 11 grid ∧
        minExtremeKInf V δ grid = 1 ∧ kStar = 10 ∧
        (∀ ω ∈ Ioo (0 : ℝ) 1, ∃ j ∈ ({2, 3, 4, 5} : Finset ℕ),
          |est 10 ω - est j ω| > (est 10 ω / (1 - 2 * V 10 (gridTol δ grid))) *
            (3 * V 10 (gridTol δ grid) + V j (gridTol δ grid))) ∧
        ¬ ∃ E : Set ℝ, P.real E ≥ 1 - δ ∧ ∀ ω ∈ E, ∀ j ∈ Finset.Icc 1 kStar,
          |est kStar ω - est j ω| ≤ (est kStar ω / (1 - 2 * V kStar (gridTol δ grid))) *
            (3 * V kStar (gridTol δ grid) + V j (gridTol δ grid)) := by
  refine ⟨ceV, ceB, ceEst, ?_⟩; dsimp only
  set P := TauCeti.Probability.uniformMeasure 0 1
  set grid : Finset ℕ := {1, 10, 11}; set δ : ℝ := 3 / 4
  have hδG : gridTol δ grid = 1 / 4 := by
    rw [gridTol_eq, show grid.card = 3 by decide]; norm_num [δ]
  have hV : IsVarianceProfile ceV := fun δ' _ ↦ by
    have hc : (0 : ℝ) < if δ' < 1 / 4 then 5 else 1 / 10 := by split_ifs <;> norm_num
    exact ⟨fun k _ ↦ div_nonneg hc.le (Nat.cast_nonneg k), fun _ _ hk₁ hle ↦
      div_le_div_of_nonneg_left hc.le (Nat.cast_pos.mpr hk₁) (Nat.cast_le.mpr hle),
      by simpa [ceV] using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop⟩
  have hB : IsBiasProfile ceB := fun δ' _ ↦
    ⟨fun k n ↦ by dsimp [ceB]; split_ifs <;> positivity, fun n k₁ k₂ _ hle ↦ by
      dsimp [ceB]; split_ifs with h1 h2 h2
      exacts [le_rfl, by positivity, by omega,
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg n)],
     fun ε hε ↦ ⟨1 / 2, by norm_num, fun k n _ hn hrat ↦ by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)] at hrat
      have hnat : 11 * k ≤ 10 * n := by exact_mod_cast (by linarith : (11 * k : ℝ) ≤ 10 * n)
      simpa [ceB, hnat] using hε⟩⟩
  have hqprob : ∀ j ∈ ({2, 3, 4, 5} : Finset ℕ), P.real (ceQuarter j) = 1 / 4 := fun j hj ↦ by
    rw [Measure.real, TauCeti.Probability.uniformMeasure_apply]
    rcases (by simpa using hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl <;>
      (rw [ceQuarter, inter_eq_left.mpr (Ioc_subset_Ioc (by norm_num) (by norm_num)),
        Real.volume_Ioc]; norm_num)
  have hDecomp : HasBiasVarianceDecomp P ceEst 1 ceV ceB 11 :=
    ⟨hV, hB, zero_lt_one, fun k _ ↦ by
      unfold ceEst; split_ifs
      exacts [measurable_const.add (measurable_const.indicator measurableSet_Ioc),
        measurable_const], fun δ' hδ' k _ ↦ by
      have hBnn : 0 ≤ ceB k 11 δ' := (hB δ' hδ').1 k 11
      have hVnn : 0 ≤ ceV k δ' := by unfold ceV; split_ifs <;> positivity
      by_cases hcase : k ∈ ({2, 3, 4, 5} : Finset ℕ) ∧ ¬ δ' < 1 / 4
      · rcases hcase with ⟨hk, hge⟩
        have hsub : (ceQuarter k)ᶜ ⊆ {ω | |ceEst k ω - 1| ≤ 1 * ceV k δ' + ceB k 11 δ'} :=
          fun ω hω ↦ by
            simp only [mem_ofPred_eq, ceEst, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
              indicator_of_notMem hω]; norm_num; linarith
        have hms : MeasurableSet (ceQuarter k) := measurableSet_Ioc
        have hc : P.real (ceQuarter k)ᶜ = 3 / 4 := by
          rw [probReal_compl_eq_one_sub hms, hqprob k hk]; norm_num
        exact (by linarith : 1 - δ' ≤ P.real (ceQuarter k)ᶜ).trans (measureReal_mono hsub)
      · have huniv : {ω | |ceEst k ω - 1| ≤ 1 * ceV k δ' + ceB k 11 δ'} = univ :=
          eq_univ_of_forall fun ω ↦ by
            by_cases hk : k ∈ ({2, 3, 4, 5} : Finset ℕ)
            · have hlt : δ' < 1 / 4 := by grind
              have hV1 : 1 ≤ ceV k δ' := by
                rw [ceV, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
                rcases (by simpa using hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
                  rfl | rfl | rfl | rfl <;> norm_num
              simp only [mem_ofPred_eq, ceEst, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
              by_cases hω : ω ∈ ceQuarter k <;> simp [hω] <;> linarith
            · simp only [mem_ofPred_eq, ceEst, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
              norm_num; linarith
        rw [huniv, probReal_univ]; linarith [hδ'.1]⟩
  have hne : grid.Nonempty := ⟨1, by decide⟩
  have hmin : grid.min' hne = 1 := le_antisymm (Finset.min'_le _ 1 (by decide))
    (Finset.le_min' _ _ _ fun k hk ↦ by simp [grid] at hk; omega)
  have hmax : grid.max' hne = 11 := le_antisymm
    (Finset.max'_le _ _ _ fun k hk ↦ by simp [grid] at hk; omega) (Finset.le_max' _ 11 (by decide))
  have hw : IsWideGrid 1 ceV ceB (gridTol δ grid) 11 grid :=
    ⟨hne, fun k hk ↦ by simp [grid] at hk; omega,
      by rw [hmin, hδG]; norm_num [ceB, ceV], by rw [hmax, hδG]; norm_num [ceB, ceV]⟩
  have hk₀_eq : minExtremeKInf ceV δ grid = 1 := le_antisymm
    (minExtremeKInf_le_of_lt_half le_rfl (by rw [hδG]; norm_num [ceV]))
    (one_le_minExtremeKInf hV ⟨by norm_num [δ], by norm_num [δ]⟩ hne)
  have horacle_eq : oracleK 1 ceV ceB (gridTol δ grid) 11 grid = 10 := le_antisymm
    (Finset.sup_le fun k hk ↦ by
      rcases mem_oracleAdmissibleSet.mp hk with ⟨hkg, hBk⟩; rw [hδG] at hBk
      rcases (by simpa [grid] using hkg : k = 1 ∨ k = 10 ∨ k = 11) with rfl | rfl | rfl
      exacts [by decide, by decide, absurd hBk (by norm_num [ceB, ceV])])
    (le_oracleK_of_mem_grid (by decide) (by rw [hδG]; norm_num [ceB, ceV]))
  have hfail_Ioc : ∀ ω ∈ Ioc (0 : ℝ) 1, ∃ j ∈ ({2, 3, 4, 5} : Finset ℕ),
      |ceEst 10 ω - ceEst j ω| > (ceEst 10 ω / (1 - 2 * ceV 10 (gridTol δ grid))) *
        (3 * ceV 10 (gridTol δ grid) + ceV j (gridTol δ grid)) := by
    rintro ω ⟨hω0, hω1⟩
    obtain ⟨j, hj, hωj⟩ : ∃ j ∈ ({2, 3, 4, 5} : Finset ℕ), ω ∈ ceQuarter j := by
      rcases le_or_gt ω (1 / 4) with h1 | h1
      · exact ⟨2, by decide, by rw [ceQuarter]; exact ⟨by linarith, by linarith⟩⟩
      rcases le_or_gt ω (1 / 2) with h2 | h2
      · exact ⟨3, by decide, by rw [ceQuarter]; exact ⟨by linarith, by linarith⟩⟩
      rcases le_or_gt ω (3 / 4) with h3 | h3
      · exact ⟨4, by decide, by rw [ceQuarter]; exact ⟨by linarith, by linarith⟩⟩
      · exact ⟨5, by decide, by rw [ceQuarter]; exact ⟨by linarith, by linarith⟩⟩
    refine ⟨j, hj, ?_⟩
    rw [hδG, show ceEst 10 ω = 1 by simp [ceEst], show ceEst j ω = 2 by
      rw [ceEst, ite_eq_left_iff.mpr fun h ↦ absurd hj h, indicator_of_mem hωj]; norm_num]
    rcases (by simpa using hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl <;>
      norm_num [ceV]
  refine ⟨hDecomp, hw, hk₀_eq, horacle_eq, fun ω hω ↦ hfail_Ioc ω (Ioo_subset_Ioc_self hω), ?_⟩
  rintro ⟨E, hEprob, hEbound⟩
  have hdisj : E ∩ Ioc 0 1 = ∅ := eq_empty_iff_forall_notMem.mpr fun ω ⟨hωE, hωIoc⟩ ↦ by
    obtain ⟨j, hj, hgt⟩ := hfail_Ioc ω hωIoc
    have hj_Icc : j ∈ Finset.Icc 1 (oracleK 1 ceV ceB (gridTol δ grid) 11 grid) := by
      rw [horacle_eq]; rcases (by simpa using hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl <;> decide
    have hb := hEbound ω hωE j hj_Icc; rw [horacle_eq] at hb; exact hb.not_gt hgt
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hdisj, measure_empty, mul_zero,
    ENNReal.toReal_zero] at hEprob; norm_num [δ] at hEprob
end Papers.arxiv_2505_22371
