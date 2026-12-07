module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lóránt Nagy, Miklós Rásonyi, "On the
   utility problem in a market where price impact is transient", arXiv:2511.12093 (v2),
   https://arxiv.org/abs/2511.12093v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12093.MarketModel
public import PaperLib.MeasureTheory.Function.ContinuousCondExp

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Substitution of Random Arguments into Continuous Conditional Expectation Versions

Provides cube-truncated conditional expectation substitution (`condExp_indicator_piReal_eq`),
extended-real utility preservation (`integrable_and_expectedUtility_piReal_eq`), and integrable
conditional expectation substitution (`condExp_piReal_comp_of_integrable`) for jointly
$(\mathcal{H} \otimes \mathcal{B}(\mathbb{R}^n))$-measurable, pathwise continuous versions of
conditional expectations on $\mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2511_12093.condExp_indicator_piReal_eq`: cube-truncated conditional expectation
  identity $P[\mathbf{1}_{\{\|W\|_\infty \le m\}} Z(W) \mid \mathcal{H}] =
  \mathbf{1}_{\{\|W\|_\infty \le m\}} g(W)$ almost surely.
* `Papers.arxiv_2511_12093.integrable_and_expectedUtility_piReal_eq`: equivalence of
  $P$-integrability and equality of `expectedUtility P` for $Z(W)$ and $g(W)$ at arbitrary
  $\mathcal{H}$-measurable $W : \Omega \to \mathbb{R}^n$.
* `Papers.arxiv_2511_12093.condExp_piReal_comp_of_integrable`: unconditional conditional
  expectation identity $P[Z(W) \mid \mathcal{H}] = g(W)$ almost surely whenever $Z(W)$ is
  $P$-integrable.

## Source correspondence

Supports Section 5 (`\label{dyna}`, lines 1348–1416 and 1536–1572) of
`impfin.tex` (`arXiv:2511.12093v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12093

open Bornology Filter MeasureTheory Set
open scoped ENNReal Topology

section ContinuousVersionSubstitution

variable {Ω : Type*}

/-- Cube-truncated substitution along a jointly measurable, pathwise continuous conditional
expectation version `g` on `Fin n → ℝ`. -/
theorem condExp_indicator_piReal_eq {ℋ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hℋm : ℋ ≤ mΩ) {n : ℕ}
    {Z g : Ω → (Fin n → ℝ) → ℝ} {C : ℝ}
    (hZ_meas : Measurable (Function.uncurry Z))
    (hZ_cont : ∀ ω : Ω, Continuous (Z ω))
    (hg_meas : Measurable[ℋ.prod inferInstance] (Function.uncurry g))
    (hg_cont : ∀ ω : Ω, Continuous (g ω))
    (hZ_le_C : ∀ ω z, Z ω z ≤ C)
    (hZ_loc : ∀ m : ℕ, ∃ L_m : Ω → ℝ, Integrable L_m P ∧
      ∀ᵐ ω ∂P, ∀ z : Fin n → ℝ, (∀ i, |z i| ≤ (m : ℝ)) → L_m ω ≤ Z ω z)
    (h_cond : ∀ z : Fin n → ℝ, P[fun ω ↦ Z ω z | ℋ] =ᵐ[P] fun ω ↦ g ω z)
    {W : Ω → Fin n → ℝ} (hW : Measurable[ℋ] W) (m : ℕ) :
    P[{ω : Ω | ∀ i : Fin n, |W ω i| ≤ (m : ℝ)}.indicator (fun ω ↦ Z ω (W ω)) | ℋ] =ᵐ[P]
      {ω : Ω | ∀ i : Fin n, |W ω i| ≤ (m : ℝ)}.indicator (fun ω ↦ g ω (W ω)) := by
  let A_m : Set Ω := {ω : Ω | ∀ i : Fin n, |W ω i| ≤ (m : ℝ)}
  have hAm_ℋ : MeasurableSet[ℋ] A_m := by
    have h_eq : A_m = ⋂ i : Fin n, {ω : Ω | |W ω i| ≤ (m : ℝ)} := by
      ext ω
      simp [A_m]
    rw [h_eq]
    exact MeasurableSet.iInter fun i ↦
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hW)) measurableSet_Iic
  let W_m : Ω → Fin n → ℝ := A_m.indicator W
  have hWm_meas : Measurable[ℋ] W_m := hW.indicator hAm_ℋ
  have hWm_sm : StronglyMeasurable[ℋ] W_m := hWm_meas.stronglyMeasurable
  have hWm_bound : ∀ ω : Ω, ‖W_m ω‖ ≤ (m : ℝ) := by
    intro ω
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg m)]
    intro i
    by_cases hωA : ω ∈ A_m
    · simp only [W_m, Set.indicator_of_mem hωA, Real.norm_eq_abs]
      exact hωA i
    · simp [W_m, Set.indicator_of_notMem hωA]
  let W_k := hWm_sm.approxBounded (m : ℝ)
  have hWk_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ W_k k ω) atTop (𝓝 (W_m ω)) :=
    hWm_sm.tendsto_approxBounded_ae (Eventually.of_forall hWm_bound)
  have hWk_bound : ∀ k ω, ‖W_k k ω‖ ≤ (m : ℝ) :=
    hWm_sm.norm_approxBounded_le (Nat.cast_nonneg m)
  obtain ⟨L_m, hLm_int, hLm_ae⟩ := hZ_loc m
  have hZ_int : ∀ z : Fin n → ℝ, Integrable (fun ω ↦ Z ω z) P := by
    intro z
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ i : Fin n, |z i|)
    obtain ⟨L_N, hLN_int, hLN_ae⟩ := hZ_loc N
    refine integrable_of_le_of_le
      (hZ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (hLN_ae.mono fun ω hω ↦ hω z fun i ↦
        (Finset.single_le_sum (fun r _ ↦ abs_nonneg (z r)) (Finset.mem_univ i)).trans hN)
      (Eventually.of_forall fun ω ↦ hZ_le_C ω z) hLN_int (integrable_const C)
  let K_m : Set (Fin n → ℝ) := {z : Fin n → ℝ | ∀ i : Fin n, |z i| ≤ (m : ℝ)}
  have h_env_g : ∀ᵐ ω ∂P, ∀ z : Fin n → ℝ, (∀ i, |z i| ≤ (m : ℝ)) →
      |g ω z| ≤ P[fun ω' ↦ |L_m ω'| + |C| | ℋ] ω := by
    have h_sub : ∀ᵐ ω ∂P, ∀ z : K_m, |g ω z.1| ≤ P[fun ω' ↦ |L_m ω'| + |C| | ℋ] ω := by
      refine ae_forall_abs_le_condExp_of_continuous (m := ℋ)
        (ae_of_all P fun ω ↦ (hg_cont ω).comp continuous_subtype_val)
        (fun z ↦ hZ_int z.1) (hLm_int.abs.add (integrable_const |C|))
        (fun z ↦ ?_) (fun z ↦ h_cond z.1)
      filter_upwards [hLm_ae] with ω hω_lo
      have h1 := hω_lo z.1 z.2
      have h2 := hZ_le_C ω z.1
      rw [abs_le]
      exact ⟨by linarith [abs_nonneg C, neg_abs_le (L_m ω)],
        h2.trans ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg (L_m ω))))⟩
    filter_upwards [h_sub] with ω hω z hz
    exact hω ⟨z, hz⟩
  let B_g : Ω → ℝ := P[fun ω' ↦ |L_m ω'| + |C| | ℋ]
  have hBg_int : Integrable B_g P := integrable_condExp
  have h_cube_Z : ∀ {U : Ω → Fin n → ℝ}, (∀ ω, ‖U ω‖ ≤ (m : ℝ)) →
      ∀ᵐ ω ∂P, ‖Z ω (U ω)‖ ≤ |L_m ω| + |C| := by
    intro U hU
    filter_upwards [hLm_ae] with ω hω_lo
    have hz : ∀ i : Fin n, |U ω i| ≤ (m : ℝ) := fun i ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (U ω) i).trans (hU ω)
    have h1 := hω_lo (U ω) hz
    have h2 := hZ_le_C ω (U ω)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [abs_nonneg C, neg_abs_le (L_m ω)],
      h2.trans ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg (L_m ω))))⟩
  have h_cube_g : ∀ {U : Ω → Fin n → ℝ}, (∀ ω, ‖U ω‖ ≤ (m : ℝ)) →
      ∀ᵐ ω ∂P, ‖g ω (U ω)‖ ≤ B_g ω := by
    intro U hU
    filter_upwards [h_env_g] with ω hω
    have hz : ∀ i : Fin n, |U ω i| ≤ (m : ℝ) := fun i ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (U ω) i).trans (hU ω)
    simpa [Real.norm_eq_abs, B_g] using hω (U ω) hz
  have hWk_meas : ∀ k : ℕ, Measurable[ℋ] (W_k k) := fun k ↦
    @SimpleFunc.measurable Ω (Fin n → ℝ) ℋ _ (W_k k)
  let fs : ℕ → Ω → ℝ := fun k ω ↦ Z ω (W_k k ω)
  let gs : ℕ → Ω → ℝ := fun k ω ↦ g ω (W_k k ω)
  let f : Ω → ℝ := fun ω ↦ Z ω (W_m ω)
  let g_lim : Ω → ℝ := fun ω ↦ g ω (W_m ω)
  have hfs_int : ∀ k : ℕ, Integrable (fs k) P := fun k ↦
    Integrable.mono' (hLm_int.abs.add (integrable_const |C|))
      (hZ_meas.comp (measurable_id.prodMk ((hWk_meas k).mono hℋm le_rfl))).aestronglyMeasurable
      (h_cube_Z (hWk_bound k))
  have hgs_meas_ℋ : ∀ k : ℕ, Measurable[ℋ] (gs k) := fun k ↦
    hg_meas.comp (measurable_id.prodMk (hWk_meas k))
  have hgs_int : ∀ k : ℕ, Integrable (gs k) P := fun k ↦
    Integrable.mono' hBg_int ((hgs_meas_ℋ k).mono hℋm le_rfl).aestronglyMeasurable
      (h_cube_g (hWk_bound k))
  have hf_int : Integrable f P :=
    Integrable.mono' (hLm_int.abs.add (integrable_const |C|))
      (hZ_meas.comp (measurable_id.prodMk (hWm_meas.mono hℋm le_rfl))).aestronglyMeasurable
      (h_cube_Z hWm_bound)
  have hg_meas_ℋ : Measurable[ℋ] g_lim :=
    hg_meas.comp (measurable_id.prodMk hWm_meas)
  have hg_int : Integrable g_lim P :=
    Integrable.mono' hBg_int (hg_meas_ℋ.mono hℋm le_rfl).aestronglyMeasurable
      (h_cube_g hWm_bound)
  have h_sf_eq : ∀ k : ℕ, P[fs k | ℋ] =ᵐ[P] gs k := by
    intro k
    let R : Finset (Fin n → ℝ) := @SimpleFunc.range Ω (Fin n → ℝ) ℋ (W_k k)
    let f_at : (Fin n → ℝ) → Ω → ℝ := fun c ω ↦ (W_k k ⁻¹' {c}).indicator (fun ω' ↦ Z ω' c) ω
    let g_at : (Fin n → ℝ) → Ω → ℝ := fun c ω ↦ (W_k k ⁻¹' {c}).indicator (fun ω' ↦ g ω' c) ω
    have h_sf : fs k = ∑ c ∈ R, f_at c := by
      ext ω
      simp only [Finset.sum_apply, f_at, fs]
      rw [Finset.sum_eq_single (W_k k ω)]
      · simp
      · intro c _ hne
        simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (@SimpleFunc.mem_range_self Ω (Fin n → ℝ) ℋ (W_k k) ω))
    have h_sg : gs k = ∑ c ∈ R, g_at c := by
      ext ω
      simp only [Finset.sum_apply, g_at, gs]
      rw [Finset.sum_eq_single (W_k k ω)]
      · simp
      · intro c _ hne
        simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (@SimpleFunc.mem_range_self Ω (Fin n → ℝ) ℋ (W_k k) ω))
    rw [h_sf, h_sg]
    have h_fib : ∀ c : Fin n → ℝ, MeasurableSet[ℋ] (W_k k ⁻¹' {c}) := fun c ↦
      @SimpleFunc.measurableSet_fiber Ω (Fin n → ℝ) ℋ (W_k k) c
    have h_at_int : ∀ c ∈ R, Integrable (f_at c) P := fun c _ ↦
      (hZ_int c).indicator (hℋm _ (h_fib c))
    have h_each : ∀ c ∈ R, P[f_at c | ℋ] =ᵐ[P] g_at c := fun c _ ↦ by
      refine (condExp_indicator (hZ_int c) (h_fib c)).trans ?_
      filter_upwards [h_cond c] with ω hω
      by_cases hmem : ω ∈ W_k k ⁻¹' {c}
      · simp only [g_at, Set.indicator_of_mem hmem, hω]
      · simp only [g_at, Set.indicator_of_notMem hmem]
    have h_sum_ae : ∀ S : Finset (Fin n → ℝ),
        (∀ c ∈ S, P[f_at c | ℋ] =ᵐ[P] g_at c) →
        (∑ c ∈ S, P[f_at c | ℋ]) =ᵐ[P] ∑ c ∈ S, g_at c := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert c S hc ih =>
        intro hS
        simp only [Finset.sum_insert hc]
        exact (hS c (Finset.mem_insert_self c S)).add
          (ih fun c' hc' ↦ hS c' (Finset.mem_insert_of_mem hc'))
    exact (condExp_finsetSum h_at_int ℋ).trans (h_sum_ae R h_each)
  have h_lim_eq : P[f | ℋ] =ᵐ[P] P[g_lim | ℋ] :=
    tendsto_condExp_unique fs gs f g_lim hfs_int hgs_int
      (by
        filter_upwards [hWk_tendsto] with ω hω_lim
        exact ((hZ_cont ω).tendsto (W_m ω)).comp hω_lim)
      (by
        filter_upwards [hWk_tendsto] with ω hω_lim
        exact ((hg_cont ω).tendsto (W_m ω)).comp hω_lim)
      (fun ω ↦ |L_m ω| + |C|) (hLm_int.abs.add (integrable_const |C|)) B_g hBg_int
      (fun k ↦ h_cube_Z (hWk_bound k)) (fun k ↦ h_cube_g (hWk_bound k))
      (fun k ↦ by
        have h2 : P[gs k | ℋ] = gs k :=
          condExp_of_stronglyMeasurable hℋm (hgs_meas_ℋ k).stronglyMeasurable (hgs_int k)
        rw [h2]
        exact h_sf_eq k)
  have h_ind_f : A_m.indicator (fun ω ↦ Z ω (W ω)) = A_m.indicator f := by
    ext ω
    by_cases hωA : ω ∈ A_m
    · simp [A_m, f, W_m, Set.indicator_of_mem hωA]
    · simp [Set.indicator_of_notMem hωA]
  have h_ind_g : A_m.indicator (fun ω ↦ g ω (W ω)) = A_m.indicator g_lim := by
    ext ω
    by_cases hωA : ω ∈ A_m
    · simp [A_m, g_lim, W_m, Set.indicator_of_mem hωA]
    · simp [Set.indicator_of_notMem hωA]
  change P[A_m.indicator (fun ω ↦ Z ω (W ω)) | ℋ] =ᵐ[P] A_m.indicator (fun ω ↦ g ω (W ω))
  rw [h_ind_f, h_ind_g]
  refine (condExp_indicator hf_int hAm_ℋ).trans ?_
  refine (EventuallyEq.indicator h_lim_eq).trans ?_
  rw [condExp_of_stronglyMeasurable hℋm hg_meas_ℋ.stronglyMeasurable hg_int]

/-- Equivalence of `P`-integrability and equality of `expectedUtility P` when substituting an
arbitrary `ℋ`-measurable `W : Ω → Fin n → ℝ` into `Z` and its continuous version `g`. -/
theorem integrable_and_expectedUtility_piReal_eq {ℋ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hℋm : ℋ ≤ mΩ) {n : ℕ}
    {Z g : Ω → (Fin n → ℝ) → ℝ} {C : ℝ}
    (hZ_meas : Measurable (Function.uncurry Z))
    (hZ_cont : ∀ ω : Ω, Continuous (Z ω))
    (hg_meas : Measurable[ℋ.prod inferInstance] (Function.uncurry g))
    (hg_cont : ∀ ω : Ω, Continuous (g ω))
    (hZ_le_C : ∀ ω z, Z ω z ≤ C)
    (hg_le_C : ∀ ω z, g ω z ≤ C)
    (hZ_loc : ∀ m : ℕ, ∃ L_m : Ω → ℝ, Integrable L_m P ∧
      ∀ᵐ ω ∂P, ∀ z : Fin n → ℝ, (∀ i, |z i| ≤ (m : ℝ)) → L_m ω ≤ Z ω z)
    (h_cond : ∀ z : Fin n → ℝ, P[fun ω ↦ Z ω z | ℋ] =ᵐ[P] fun ω ↦ g ω z)
    {W : Ω → Fin n → ℝ} (hW : Measurable[ℋ] W) :
    (Integrable (fun ω ↦ Z ω (W ω)) P ↔ Integrable (fun ω ↦ g ω (W ω)) P) ∧
      expectedUtility P (fun ω ↦ Z ω (W ω)) = expectedUtility P (fun ω ↦ g ω (W ω)) := by
  let Z_w : Ω → ℝ := fun ω ↦ Z ω (W ω)
  let g_w : Ω → ℝ := fun ω ↦ g ω (W ω)
  have hZw_meas : Measurable Z_w := hZ_meas.comp (measurable_id.prodMk (hW.mono hℋm le_rfl))
  have hgw_meas : Measurable g_w :=
    (hg_meas.comp (measurable_id.prodMk hW)).mono hℋm le_rfl
  let A : ℕ → Set Ω := fun m ↦ {ω : Ω | ∀ i : Fin n, |W ω i| ≤ (m : ℝ)}
  have hA_ℋ : ∀ m : ℕ, MeasurableSet[ℋ] (A m) := fun m ↦ by
    have h_eq : A m = ⋂ i : Fin n, {ω : Ω | |W ω i| ≤ (m : ℝ)} := by
      ext ω
      simp [A]
    rw [h_eq]
    exact MeasurableSet.iInter fun i ↦
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hW)) measurableSet_Iic
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦ hℋm _ (hA_ℋ m)
  have hA_mono : Monotone A := fun m₁ m₂ hmn ω hω i ↦
    (hω i).trans (Nat.cast_le.mpr hmn)
  have hA_univ : (⋃ m : ℕ, A m) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A]
    obtain ⟨m, hm⟩ := exists_nat_ge (∑ i : Fin n, |W ω i|)
    exact ⟨m, fun i ↦
      (Finset.single_le_sum (fun r _ ↦ abs_nonneg (W ω r)) (Finset.mem_univ i)).trans hm⟩
  have hZw_on : ∀ m : ℕ, Integrable ((A m).indicator Z_w) P := by
    intro m
    obtain ⟨L_m, hLm_int, hLm_ae⟩ := hZ_loc m
    refine integrable_of_le_of_le (hZw_meas.indicator (hA_meas m)).aestronglyMeasurable
      ?_ ?_ hLm_int.abs.neg (integrable_const (max C 0))
    · filter_upwards [hLm_ae] with ω hω
      by_cases hωA : ω ∈ A m
      · simp only [Set.indicator_of_mem hωA, Z_w]
        exact (neg_abs_le (L_m ω)).trans (hω (W ω) hωA)
      · rw [Set.indicator_of_notMem hωA]
        exact neg_nonpos.mpr (abs_nonneg _)
    · refine Eventually.of_forall fun ω ↦ ?_
      by_cases hωA : ω ∈ A m
      · simp only [Set.indicator_of_mem hωA, Z_w]
        exact (hZ_le_C ω (W ω)).trans (le_max_left C 0)
      · rw [Set.indicator_of_notMem hωA]
        exact le_max_right C 0
  have h_set_int_eq : ∀ m : ℕ, ∫ ω in A m, Z_w ω ∂P = ∫ ω in A m, g_w ω ∂P := by
    intro m
    have h_ce := condExp_indicator_piReal_eq hℋm hZ_meas hZ_cont hg_meas hg_cont hZ_le_C
      hZ_loc h_cond hW m
    have h_int_eq : ∫ ω, P[(A m).indicator Z_w | ℋ] ω ∂P = ∫ ω, (A m).indicator g_w ω ∂P :=
      integral_congr_ae h_ce
    rw [integral_condExp hℋm, integral_indicator (hA_meas m),
      integral_indicator (hA_meas m)] at h_int_eq
    exact h_int_eq
  have h_gap_lint_eq :
      ∫⁻ ω, ENNReal.ofReal (C - Z_w ω) ∂P = ∫⁻ ω, ENNReal.ofReal (C - g_w ω) ∂P := by
    have h_m_eq : ∀ m : ℕ,
        ∫⁻ ω, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - Z_w ω')) ω ∂P =
          ∫⁻ ω, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - g_w ω')) ω ∂P := by
      intro m
      rw [lintegral_indicator (hA_meas m), lintegral_indicator (hA_meas m)]
      have hZ_in : IntegrableOn Z_w (A m) P :=
        (integrable_indicator_iff (hA_meas m)).mp (hZw_on m)
      have hg_in : IntegrableOn g_w (A m) P := by
        have h_ce := condExp_indicator_piReal_eq hℋm hZ_meas hZ_cont hg_meas hg_cont hZ_le_C
          hZ_loc h_cond hW m
        exact (integrable_indicator_iff (hA_meas m)).mp (integrable_condExp.congr h_ce)
      have hCZ_in : IntegrableOn (fun ω ↦ C - Z_w ω) (A m) P :=
        (integrable_const C).integrableOn.sub hZ_in
      have hCg_in : IntegrableOn (fun ω ↦ C - g_w ω) (A m) P :=
        (integrable_const C).integrableOn.sub hg_in
      have h_real_eq : ∫ ω in A m, (C - Z_w ω) ∂P = ∫ ω in A m, (C - g_w ω) ∂P := by
        rw [integral_sub (integrable_const C).integrableOn hZ_in,
          integral_sub (integrable_const C).integrableOn hg_in, h_set_int_eq m]
      rw [← ofReal_integral_eq_lintegral_ofReal hCZ_in
            (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hZ_le_C ω (W ω))),
          ← ofReal_integral_eq_lintegral_ofReal hCg_in
            (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hg_le_C ω (W ω))), h_real_eq]
    have h_sup_eq : ∀ f : Ω → ℝ≥0∞, (⨆ m : ℕ, (A m).indicator f) = f := by
      intro f
      ext ω
      simp only [iSup_apply]
      have h_mem : ω ∈ ⋃ m : ℕ, A m := by rw [hA_univ]; exact Set.mem_univ ω
      obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp h_mem
      refine le_antisymm
        (iSup_le fun m ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ bot_le)) ?_
      exact le_iSup_of_le m₀ (by simp [Set.indicator_of_mem hm₀])
    have hZ_gap_meas : Measurable (fun ω' ↦ ENNReal.ofReal (C - Z_w ω')) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hZw_meas)
    have hg_gap_meas : Measurable (fun ω' ↦ ENNReal.ofReal (C - g_w ω')) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hgw_meas)
    calc ∫⁻ ω, ENNReal.ofReal (C - Z_w ω) ∂P
      _ = ∫⁻ ω, (⨆ m : ℕ, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - Z_w ω'))) ω ∂P := by
        rw [h_sup_eq]
      _ = ⨆ m : ℕ, ∫⁻ ω, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - Z_w ω')) ω ∂P := by
        simpa only [iSup_apply] using
          lintegral_iSup (μ := P) (m := mΩ) (fun m ↦ hZ_gap_meas.indicator (hA_meas m))
            (fun m k hmk ω ↦ Set.indicator_le_indicator_of_subset (hA_mono hmk) zero_le ω)
      _ = ⨆ m : ℕ, ∫⁻ ω, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - g_w ω')) ω ∂P := by
        simp_rw [h_m_eq]
      _ = ∫⁻ ω, (⨆ m : ℕ, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - g_w ω'))) ω ∂P := by
        simpa only [iSup_apply] using
          (lintegral_iSup (μ := P) (m := mΩ) (fun m ↦ hg_gap_meas.indicator (hA_meas m))
            (fun m k hmk ω ↦ Set.indicator_le_indicator_of_subset (hA_mono hmk) zero_le ω)).symm
      _ = ∫⁻ ω, ENNReal.ofReal (C - g_w ω) ∂P := by rw [h_sup_eq]
  have hCZ_meas : Measurable (fun ω ↦ C - Z_w ω) := measurable_const.sub hZw_meas
  have hCg_meas : Measurable (fun ω ↦ C - g_w ω) := measurable_const.sub hgw_meas
  have h_gap_int_iff :
      Integrable (fun ω ↦ C - Z_w ω) P ↔ Integrable (fun ω ↦ C - g_w ω) P := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hCZ_meas.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hZ_le_C ω (W ω))),
        ← lintegral_ofReal_ne_top_iff_integrable hCg_meas.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hg_le_C ω (W ω))),
        h_gap_lint_eq]
  have h_int_iff : Integrable Z_w P ↔ Integrable g_w P := by
    constructor
    · intro hZ
      have hCg := h_gap_int_iff.mp ((integrable_const C).sub hZ)
      have h_eq : g_w = fun ω ↦ C - (C - g_w ω) := by ext ω; ring
      rw [h_eq]; exact (integrable_const C).sub hCg
    · intro hg
      have hCZ := h_gap_int_iff.mpr ((integrable_const C).sub hg)
      have h_eq : Z_w = fun ω ↦ C - (C - Z_w ω) := by ext ω; ring
      rw [h_eq]; exact (integrable_const C).sub hCZ
  refine ⟨h_int_iff, ?_⟩
  change expectedUtility P Z_w = expectedUtility P g_w
  by_cases hZ_int : Integrable Z_w P
  · have hg_int : Integrable g_w P := h_int_iff.mp hZ_int
    rw [expectedUtility_eq_integral hZ_int, expectedUtility_eq_integral hg_int,
      EReal.coe_eq_coe_iff]
    have hCZ : Integrable (fun ω ↦ C - Z_w ω) P := (integrable_const C).sub hZ_int
    have hCg : Integrable (fun ω ↦ C - g_w ω) P := (integrable_const C).sub hg_int
    have h_gap_real_eq : ∫ ω, (C - Z_w ω) ∂P = ∫ ω, (C - g_w ω) ∂P := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hCZ
        (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hZ_le_C ω (W ω)))
      have h2 := ofReal_integral_eq_lintegral_ofReal hCg
        (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hg_le_C ω (W ω)))
      rw [h_gap_lint_eq, ← h2] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg_of_ae (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hZ_le_C ω (W ω))))
        (integral_nonneg_of_ae
          (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hg_le_C ω (W ω))))).mp h1
    rw [integral_sub (integrable_const C) hZ_int,
        integral_sub (integrable_const C) hg_int] at h_gap_real_eq
    linarith
  · have hg_nint : ¬Integrable g_w P := fun hg' ↦ hZ_int (h_int_iff.mpr hg')
    rw [expectedUtility_eq_bot hZw_meas (Eventually.of_forall fun ω ↦ hZ_le_C ω (W ω)) hZ_int,
        expectedUtility_eq_bot hgw_meas (Eventually.of_forall fun ω ↦ hg_le_C ω (W ω)) hg_nint]

/-- Unconditional substitution `P[fun ω ↦ Z ω (W ω) | ℋ] =ᵐ[P] fun ω ↦ g ω (W ω)` whenever
`W` is `ℋ`-measurable and `Z(W)` is `P`-integrable. -/
theorem condExp_piReal_comp_of_integrable {ℋ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hℋm : ℋ ≤ mΩ) {n : ℕ}
    {Z g : Ω → (Fin n → ℝ) → ℝ} {C : ℝ}
    (hZ_meas : Measurable (Function.uncurry Z))
    (hZ_cont : ∀ ω : Ω, Continuous (Z ω))
    (hg_meas : Measurable[ℋ.prod inferInstance] (Function.uncurry g))
    (hg_cont : ∀ ω : Ω, Continuous (g ω))
    (hZ_le_C : ∀ ω z, Z ω z ≤ C)
    (hg_le_C : ∀ ω z, g ω z ≤ C)
    (hZ_loc : ∀ m : ℕ, ∃ L_m : Ω → ℝ, Integrable L_m P ∧
      ∀ᵐ ω ∂P, ∀ z : Fin n → ℝ, (∀ i, |z i| ≤ (m : ℝ)) → L_m ω ≤ Z ω z)
    (h_cond : ∀ z : Fin n → ℝ, P[fun ω ↦ Z ω z | ℋ] =ᵐ[P] fun ω ↦ g ω z)
    {W : Ω → Fin n → ℝ} (hW : Measurable[ℋ] W)
    (hZw_int : Integrable (fun ω ↦ Z ω (W ω)) P) :
    P[fun ω ↦ Z ω (W ω) | ℋ] =ᵐ[P] fun ω ↦ g ω (W ω) := by
  let Z_w : Ω → ℝ := fun ω ↦ Z ω (W ω)
  let g_w : Ω → ℝ := fun ω ↦ g ω (W ω)
  have hgw_int : Integrable g_w P :=
    (integrable_and_expectedUtility_piReal_eq hℋm hZ_meas hZ_cont hg_meas hg_cont
      hZ_le_C hg_le_C hZ_loc h_cond hW).1.mp hZw_int
  let A : ℕ → Set Ω := fun m ↦ {ω : Ω | ∀ i : Fin n, |W ω i| ≤ (m : ℝ)}
  have hA_ℋ : ∀ m : ℕ, MeasurableSet[ℋ] (A m) := fun m ↦ by
    have h_eq : A m = ⋂ i : Fin n, {ω : Ω | |W ω i| ≤ (m : ℝ)} := by
      ext ω
      simp [A]
    rw [h_eq]
    exact MeasurableSet.iInter fun i ↦
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hW)) measurableSet_Iic
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦ hℋm _ (hA_ℋ m)
  have hA_mono : Monotone A := fun m₁ m₂ hmn ω hω i ↦
    (hω i).trans (Nat.cast_le.mpr hmn)
  have hA_univ : (⋃ m : ℕ, A m) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A]
    obtain ⟨m, hm⟩ := exists_nat_ge (∑ i : Fin n, |W ω i|)
    exact ⟨m, fun i ↦
      (Finset.single_le_sum (fun r _ ↦ abs_nonneg (W ω r)) (Finset.mem_univ i)).trans hm⟩
  have hA_ev : ∀ ω : Ω, ∀ᶠ m : ℕ in atTop, ω ∈ A m := by
    intro ω
    have h_mem : ω ∈ ⋃ m : ℕ, A m := by rw [hA_univ]; exact Set.mem_univ ω
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp h_mem
    exact Filter.eventually_atTop.mpr ⟨m₀, fun m hm ↦ hA_mono hm hm₀⟩
  have hPg : P[g_w | ℋ] = g_w :=
    condExp_of_stronglyMeasurable hℋm
      (hg_meas.comp (measurable_id.prodMk hW)).stronglyMeasurable hgw_int
  have h_ind_lim : ∀ (f : Ω → ℝ) (ω : Ω),
      Tendsto (fun m : ℕ ↦ (A m).indicator f ω) atTop (𝓝 (f ω)) := fun f ω ↦
    tendsto_const_nhds.congr' ((hA_ev ω).mono fun _ hm ↦ (Set.indicator_of_mem hm _).symm)
  change P[Z_w | ℋ] =ᵐ[P] g_w
  rw [← hPg]
  refine tendsto_condExp_unique (fun m ↦ (A m).indicator Z_w) (fun m ↦ (A m).indicator g_w)
    Z_w g_w (fun m ↦ hZw_int.indicator (hA_meas m)) (fun m ↦ hgw_int.indicator (hA_meas m))
    (Eventually.of_forall (h_ind_lim Z_w)) (Eventually.of_forall (h_ind_lim g_w))
    (fun ω ↦ ‖Z_w ω‖) hZw_int.norm (fun ω ↦ ‖g_w ω‖) hgw_int.norm
    (fun _ ↦ Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self Z_w ω)
    (fun _ ↦ Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self g_w ω)
    (fun m ↦ ?_)
  have h1 := condExp_indicator_piReal_eq hℋm hZ_meas hZ_cont hg_meas hg_cont hZ_le_C
    hZ_loc h_cond hW m
  have h2 : P[(A m).indicator g_w | ℋ] =ᵐ[P] (A m).indicator (P[g_w | ℋ]) :=
    condExp_indicator hgw_int (hA_ℋ m)
  rw [hPg] at h2
  exact h1.trans h2.symm

end ContinuousVersionSubstitution

end Papers.arxiv_2511_12093
