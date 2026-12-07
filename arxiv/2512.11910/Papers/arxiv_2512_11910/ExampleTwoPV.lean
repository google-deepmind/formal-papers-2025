module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import PaperLib.MeasureTheory.Integral.CauchyPrincipalValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs
public import Papers.arxiv_2512_11910.ExampleTwoPVHelpers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Papers.arxiv_2512_11910.AlgebraicIdentities
import Papers.arxiv_2512_11910.ExampleTwo
import Papers.arxiv_2512_11910.ExampleTwoPVBranchLimit
import Papers.arxiv_2512_11910.ExampleTwoPVReduction
import Papers.arxiv_2512_11910.ExampleTwoPVSeries

/-!
# Cauchy Principal Value Reduction for Example 2

Formalizes the Cauchy principal value evaluation of Example 2 (`EIMT.tex:16, 33, 89–94`,
Equation (19)):

- `example2_period_hasIntervalCauchyPV`: on each period `(k, k + 1)` (`k : ℕ`), the bounded-interval
  Cauchy principal value around the unique interior zero `r_k = example2Zero k` of
  `x - π / tan(π x)` equals `∫ u in Ioi 0, (x_k u * x_k' u - x_k (-u) * x_k' (-u)) * csch u`.
- `example2_pv_hasSum` & `example2_pv_tendsto_nat`: summing the periodwise Cauchy principal values
  over `k : ℕ` yields `π^2 / 4` (`HasSum` and partial-sum `Tendsto`).
- `example2_truncated_pv_csch_eq`: for every finite truncation level `N : ℕ`, the excised
  Cauchy principal value on `(0, ∞)` around the `N + 1` positive zeros `r_{N, j}` of `u_N`
  equals `π^2 / 4` for all `N`.

## Main declarations

- `Papers.«arxiv-2512.11910».example2_period_hasIntervalCauchyPV`
- `Papers.«arxiv-2512.11910».example2_pv_hasSum`
- `Papers.«arxiv-2512.11910».example2_pv_tendsto_nat`
- `Papers.«arxiv-2512.11910».example2_truncated_pv_csch_eq`

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 1 and Section 3,
  Example 2 (`EIMT.tex:16, 33, 89–94`, Equations (19)–(20)).
-/

namespace Papers.arxiv_2512_11910

open MeasureTheory Set Filter Topology Real

public section

/-! ### Periodwise Cauchy principal value and infinite series evaluation (`I_2 = π^2 / 4`) -/

/-- Existence and uniqueness of the zero of `x - π / tan(π x)` on `(k, k + 1)` (`k : ℕ`). -/
theorem example2_period_existsUnique_zero (k : ℕ) :
    ∃! x ∈ Ioo (k : ℝ) ((k : ℝ) + 1), x - Real.pi / Real.tan (Real.pi * x) = 0 :=
  existsUnique_example2Zero k

/-- **Periodwise Cauchy principal value for Example 2 (`EIMT.tex:89–94`)**:
for every `k : ℕ`, the principal value around the unique interior zero `r_k = example2Zero k`
of `x * Real.csch (x - π / tan(π x))` on `(k, k + 1)` exists and equals the nonnegative
branch-difference integral
`∫ u in Ioi 0, (example2Branch k u * deriv (example2Branch k) u -
  example2Branch k (-u) * deriv (example2Branch k) (-u)) * Real.csch u`. -/
theorem example2_period_hasIntervalCauchyPV (k : ℕ) :
    MeasureTheory.HasIntervalCauchyPV
      (fun x : ℝ => (x - example2Zero k) *
        (x * Real.csch (x - Real.pi / Real.tan (Real.pi * x))))
      (example2Zero k) (k : ℝ) ((k : ℝ) + 1)
      (∫ u : ℝ in Ioi 0,
        (example2Branch k u * deriv (example2Branch k) u -
          example2Branch k (-u) * deriv (example2Branch k) (-u)) * Real.csch u) := by
  let r : ℝ := example2Zero k
  have hr_mem : r ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := example2Zero_mem_Ioo k
  have hp_bound : ∃ C : ℝ, ∀ u : ℝ,
      |example2Branch k u * deriv (example2Branch k) u| ≤ C * (|u| + 1) := by
    refine ⟨(k : ℝ) + 1, fun u => ?_⟩
    have hm := example2Branch_mem_Ioo k u
    have hd0 := deriv_example2Branch_pos k u
    have hd1 := deriv_example2Branch_le_one k u
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hnn : 0 ≤ example2Branch k u * deriv (example2Branch k) u :=
      mul_nonneg (by linarith [hm.1]) hd0.le
    rw [abs_of_nonneg hnn]
    calc example2Branch k u * deriv (example2Branch k) u
        ≤ ((k : ℝ) + 1) * 1 := mul_le_mul hm.2.le hd1 hd0.le (by linarith)
      _ = (k : ℝ) + 1 := mul_one _
      _ ≤ ((k : ℝ) + 1) * (|u| + 1) := by nlinarith [abs_nonneg u]
  have hu_deriv : ∃ u' > 0, HasDerivAt example2InfMap u' (example2Branch k 0) := by
    have hd_r := hasDerivAt_example2InfMap k hr_mem
    dsimp [r] at hd_r
    rw [example2Zero_def] at hd_r
    exact ⟨_, by positivity, hd_r⟩
  obtain ⟨hint_ev, htend⟩ := tendsto_branch_pv_uSpace isOpen_Ioo
    (example2Branch_mem_Ioo k) (example2InfMap_example2Branch k)
    (fun _ hx => example2Branch_example2InfMap hx) (strictMono_example2Branch k)
    (fun u => (hasDerivAt_example2Branch k u).differentiableAt) hu_deriv
    (measurable_example2Branch_mul_deriv k) (hasDerivAt_example2Branch_mul_deriv_zero k)
    hp_bound
  have hr0 : example2Branch k 0 = r := (example2Zero_def k).symm
  rw [hr0] at hint_ev htend
  rw [MeasureTheory.hasIntervalCauchyPV_iff_tendsto]
  refine htend.congr' ?_
  have hδ : 0 < min (r - k) ((k : ℝ) + 1 - r) :=
    lt_min (sub_pos.mpr hr_mem.1) (sub_pos.mpr hr_mem.2)
  filter_upwards [Ioo_mem_nhdsGT hδ, hint_ev] with ε hε hintS
  have hεL : (k : ℝ) < r - ε := by linarith [(lt_min_iff.mp hε.2).1]
  have hεR : r + ε < (k : ℝ) + 1 := by linarith [(lt_min_iff.mp hε.2).2]
  let g : ℝ → ℝ := fun x => x * Real.csch (example2InfMap x)
  have hL_eq : ∫ x in (k : ℝ)..(r - ε),
      ((x - r) * (x * Real.csch (x - Real.pi / Real.tan (Real.pi * x)))) / (x - r) =
      ∫ x in Ioo (k : ℝ) (r - ε), g x := by
    rw [intervalIntegral.integral_of_le hεL.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hne : x - r ≠ 0 := sub_ne_zero.mpr (by linarith [hx.2, hε.1])
    simp only [g, example2InfMap_apply]
    field_simp [hne]
  have hR_eq : ∫ x in (r + ε)..((k : ℝ) + 1),
      ((x - r) * (x * Real.csch (x - Real.pi / Real.tan (Real.pi * x)))) / (x - r) =
      ∫ x in Ioo (r + ε) ((k : ℝ) + 1), g x := by
    rw [intervalIntegral.integral_of_le hεR.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hne : x - r ≠ 0 := sub_ne_zero.mpr (by linarith [hx.1, hε.1])
    simp only [g, example2InfMap_apply]
    field_simp [hne]
  have hsubL : Ioo (k : ℝ) (r - ε) ⊆ Ioo (k : ℝ) ((k : ℝ) + 1) \ Ioo (r - ε) (r + ε) :=
    fun x hx => ⟨⟨hx.1, by linarith [hx.2, hεR, hε.1]⟩, fun h => by linarith [hx.2, h.1]⟩
  have hsubR : Ioo (r + ε) ((k : ℝ) + 1) ⊆ Ioo (k : ℝ) ((k : ℝ) + 1) \ Ioo (r - ε) (r + ε) :=
    fun x hx => ⟨⟨by linarith [hx.1, hεL, hε.1], hx.2⟩, fun h => by linarith [hx.1, h.2]⟩
  have hae : (Ioo (k : ℝ) (r - ε) ∪ Ioo (r + ε) ((k : ℝ) + 1)) =ᵐ[volume]
      (Ioo (k : ℝ) ((k : ℝ) + 1) \ Ioo (r - ε) (r + ε)) := by
    have heq : (Ioc (k : ℝ) (r - ε) ∪ Ico (r + ε) ((k : ℝ) + 1)) =
        Ioo (k : ℝ) ((k : ℝ) + 1) \ Ioo (r - ε) (r + ε) := by
      ext x
      simp only [mem_union, mem_Ioc, mem_Ico, Set.mem_sdiff, mem_Ioo]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith [hεR, hε.1]⟩, fun h => by linarith [h.1]⟩
        · exact ⟨⟨by linarith [hεL, hε.1], h2⟩, fun h => by linarith [h.2]⟩
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        by_cases hlt : r - ε < x
        · exact .inr ⟨by linarith [not_and.mp hnot hlt], h2⟩
        · exact .inl ⟨h1, not_lt.mp hlt⟩
    rw [← heq]
    have h1 : Ioo (k : ℝ) (r - ε) =ᵐ[volume] Ioc (k : ℝ) (r - ε) := Ioo_ae_eq_Ioc
    have h2 : Ioo (r + ε) ((k : ℝ) + 1) =ᵐ[volume] Ico (r + ε) ((k : ℝ) + 1) := Ioo_ae_eq_Ico
    exact h1.union h2
  have hdisj : Disjoint (Ioo (k : ℝ) (r - ε)) (Ioo (r + ε) ((k : ℝ) + 1)) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1, hε.1]
  rw [setIntegral_congr_set hae.symm,
    setIntegral_union hdisj measurableSet_Ioo (hintS.mono_set hsubL) (hintS.mono_set hsubR),
    ← hL_eq, ← hR_eq]

/-- Periodwise value of `intervalCauchyPV` on `(k, k + 1)`. -/
theorem example2_period_intervalCauchyPV_eq (k : ℕ) :
    MeasureTheory.intervalCauchyPV
        (fun x : ℝ => (x - example2Zero k) *
          (x * Real.csch (x - Real.pi / Real.tan (Real.pi * x))))
        (example2Zero k) (k : ℝ) ((k : ℝ) + 1) =
      ∫ u : ℝ in Ioi 0,
        (example2Branch k u * deriv (example2Branch k) u -
          example2Branch k (-u) * deriv (example2Branch k) (-u)) * Real.csch u :=
  (example2_period_hasIntervalCauchyPV k).intervalCauchyPV_eq

/-- **Series evaluation of the Cauchy principal value for Example 2 (`EIMT.tex:16, 33, 89–94`)**:
`HasSum (fun k : ℕ => intervalCauchyPV (...) (example2Zero k) k (k + 1)) (π^2 / 4)`. -/
theorem example2_pv_hasSum :
    HasSum (fun k : ℕ =>
      MeasureTheory.intervalCauchyPV
        (fun x : ℝ => (x - example2Zero k) *
          (x * Real.csch (x - Real.pi / Real.tan (Real.pi * x))))
        (example2Zero k) (k : ℝ) ((k : ℝ) + 1)) (Real.pi ^ 2 / 4) := by
  let g : ℕ → ℝ → ℝ := fun k u =>
    (example2Branch k u * deriv (example2Branch k) u -
      example2Branch k (-u) * deriv (example2Branch k) (-u)) * Real.csch u
  let J : ℕ → ℝ := fun k => ∫ u in Ioi 0, g k u
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hg_pos : ∀ (k : ℕ) {u : ℝ}, 0 < u → 0 < g k u := fun k {u} hu =>
    mul_pos (example2Branch_mul_deriv_sub_pos k hu) (csch_le_inv_of_pos hu).1
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k =>
    ((measurable_example2Branch_mul_deriv k).sub
      ((measurable_example2Branch_mul_deriv k).comp measurable_neg)).mul
      Real.continuous_sinh.measurable.inv
  have hJ_nn : ∀ k : ℕ, 0 ≤ J k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun u hu => (hg_pos k hu).le
  have hofReal_J : ∀ k : ℕ, ENNReal.ofReal (J k) = ∫⁻ u, ENNReal.ofReal (g k u) ∂μ := fun k => by
    refine ofReal_integral_eq_lintegral_ofReal (integrableOn_example2Period_integrand k) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hg_pos k hu).le
  have htsum_lint : ∑' k : ℕ, ENNReal.ofReal (J k) =
      ∫⁻ u, ∑' k : ℕ, ENNReal.ofReal (g k u) ∂μ := by
    simp_rw [hofReal_J]
    rw [lintegral_tsum fun k => (hg_meas k).ennreal_ofReal.aemeasurable]
  have hpoint : ∀ᵐ u ∂μ, ∑' k : ℕ, ENNReal.ofReal (g k u) = ENNReal.ofReal (u * Real.csch u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hsum_u := example2_branch_sum_eq hu_pos
    have hsum_g : HasSum (fun k => g k u) (u * Real.csch u) := hsum_u.mul_right (Real.csch u)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hg_pos k hu_pos).le) hsum_g.summable,
      hsum_g.tsum_eq]
  have hlim_eq : ∫⁻ u, ∑' k : ℕ, ENNReal.ofReal (g k u) ∂μ = ENNReal.ofReal (Real.pi ^ 2 / 4) := by
    rw [lintegral_congr_ae hpoint]
    have h_int_u : IntegrableOn (fun u : ℝ => u * Real.csch u) (Ioi 0) :=
      integrableOn_mul_csch_Ioi le_rfl
    have h_nn_u : ∀ᵐ u ∂μ, 0 ≤ u * Real.csch u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (le_of_lt hu) (csch_le_inv_of_pos hu).1.le
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_u h_nn_u, example2_csch_integral_eq]
  have htsum_enn : ∑' k : ℕ, ENNReal.ofReal (J k) = ENNReal.ofReal (Real.pi ^ 2 / 4) :=
    htsum_lint.trans hlim_eq
  have hne_top : ∑' k : ℕ, ENNReal.ofReal (J k) ≠ ⊤ := by
    rw [htsum_enn]; exact ENNReal.ofReal_ne_top
  have hsum_nn : Summable (fun k : ℕ => (ENNReal.ofReal (J k)).toNNReal) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hne_top
  have hsum_J : Summable J := by
    have h := NNReal.summable_coe.mpr hsum_nn
    refine h.congr fun k => ?_
    change (ENNReal.ofReal (J k)).toReal = J k
    exact ENNReal.toReal_ofReal (hJ_nn k)
  have hJ_tsum : (∑' k : ℕ, J k) = Real.pi ^ 2 / 4 := by
    have hof := (ENNReal.ofReal_tsum_of_nonneg hJ_nn hsum_J).trans htsum_enn
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hJ_nn) (by positivity)).mp hof
  have hHasSum_J : HasSum J (Real.pi ^ 2 / 4) := hJ_tsum ▸ hsum_J.hasSum
  exact hHasSum_J.congr_fun fun k =>
    (by dsimp [J, g]; exact example2_period_intervalCauchyPV_eq k)

/-- Partial-sum convergence of the periodwise Cauchy principal values to `π^2 / 4`. -/
theorem example2_pv_tendsto_nat :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      MeasureTheory.intervalCauchyPV
        (fun x : ℝ => (x - example2Zero k) *
          (x * Real.csch (x - Real.pi / Real.tan (Real.pi * x))))
        (example2Zero k) (k : ℝ) ((k : ℝ) + 1)) atTop (𝓝 (Real.pi ^ 2 / 4)) :=
  example2_pv_hasSum.tendsto_sum_nat

/-! ### Finite-truncation Cauchy principal value evaluation (`example2_truncated_pv_csch_eq`) -/

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x : ℝ => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum' {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∫ x in S, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x : ℝ => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := funext fun x => Finset.sum_insert ha
    have hrest := integrableOn_finset_sum' s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s)) hrest,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma truncBranch_mul_deriv_meas_and_deriv (N : ℕ) (j : Fin (2 * N + 2)) :
    Measurable (fun u : ℝ => truncBranch N j u * deriv (truncBranch N j) u) ∧
      ∃ p', HasDerivAt (fun u : ℝ => truncBranch N j u * deriv (truncBranch N j) u) p' 0 := by
  let Φ : ℝ → ℝ := fun x =>
    (1 + ∑ k : Fin (2 * N + 1), truncWeights N k / (x - truncPoles N k) ^ 2)⁻¹
  have hfn : (fun u : ℝ => truncBranch N j u * deriv (truncBranch N j) u) =
      fun u => truncBranch N j u * Φ (truncBranch N j u) := funext fun u => by
    rw [truncBranch_fn, (hasDerivAt_glasserBranch (truncWeights_pos N)
      (truncPoles_strictMono N) j u).deriv]
  have hcont_b : Continuous (truncBranch N j) := by
    rw [truncBranch_fn]; exact continuous_glasserBranch (truncWeights_pos N)
      (truncPoles_strictMono N) j
  have hne : ∀ (u : ℝ) (k : Fin (2 * N + 1)), truncBranch N j u - truncPoles N k ≠ 0 :=
    fun u k => by
    have hmem := glasserBranch_mem_interval (truncWeights_pos N) (truncPoles_strictMono N) j u
    rw [← truncBranch_def] at hmem
    exact sub_ne_zero.mpr (notMem_range_of_mem_glasserInterval (truncPoles_strictMono N) hmem k)
  have hΦ_meas : Measurable (fun u : ℝ => Φ (truncBranch N j u)) := by
    dsimp [Φ]
    refine (Measurable.add measurable_const (Finset.measurable_sum Finset.univ fun k _ => ?_)).inv
    exact measurable_const.div ((hcont_b.measurable.sub measurable_const).pow_const 2)
  rw [hfn]
  refine ⟨hcont_b.measurable.mul hΦ_meas, ?_⟩
  let r : ℝ := truncBranch N j 0
  have hsum_d : HasDerivAt
      (fun x : ℝ => ∑ k : Fin (2 * N + 1), truncWeights N k / (x - truncPoles N k) ^ 2)
      (∑ k : Fin (2 * N + 1), -(2 * truncWeights N k / (r - truncPoles N k) ^ 3)) r := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hpow := ((hasDerivAt_id r).sub_const (truncPoles N k)).fun_pow 2
    have hdiv := (hasDerivAt_const r (truncWeights N k)).div hpow (pow_ne_zero 2 (hne 0 k))
    refine hdiv.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]
    field_simp [hne 0 k]
    ring
  have hpos_den : 0 < 1 + ∑ k : Fin (2 * N + 1),
      truncWeights N k / (r - truncPoles N k) ^ 2 := by
    have hnn : 0 ≤ ∑ k : Fin (2 * N + 1), truncWeights N k / (r - truncPoles N k) ^ 2 :=
      Finset.sum_nonneg fun k _ => div_nonneg (truncWeights_pos N k).le (sq_nonneg _)
    linarith
  have hΦ_diff : DifferentiableAt ℝ Φ r :=
    (((hasDerivAt_const r (1 : ℝ)).add hsum_d).inv hpos_den.ne').differentiableAt
  have hb_diff : DifferentiableAt ℝ (truncBranch N j) 0 := by
    rw [truncBranch_fn]
    exact (hasDerivAt_glasserBranch (truncWeights_pos N)
      (truncPoles_strictMono N) j 0).differentiableAt
  exact ⟨_, (hb_diff.fun_mul (hΦ_diff.comp 0 hb_diff)).hasDerivAt⟩

private lemma truncBranch_mul_deriv_bound {N : ℕ} {j : Fin (2 * N + 2)} (hj : N + 1 ≤ j.val) :
    ∃ C : ℝ, ∀ u : ℝ,
      |truncBranch N j u * deriv (truncBranch N j) u| ≤ C * (|u| + 1) := by
  have hd_bounds : ∀ u : ℝ, 0 < deriv (truncBranch N j) u ∧ deriv (truncBranch N j) u ≤ 1 := by
    intro u
    rw [truncBranch_fn, (hasDerivAt_glasserBranch (truncWeights_pos N)
      (truncPoles_strictMono N) j u).deriv]
    have hnn : 0 ≤ ∑ k : Fin (2 * N + 1),
        truncWeights N k / (glasserBranch (truncWeights N) (truncPoles N)
          (truncWeights_pos N) (truncPoles_strictMono N) j u - truncPoles N k) ^ 2 :=
      Finset.sum_nonneg fun k _ => div_nonneg (truncWeights_pos N k).le (sq_nonneg _)
    exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hmem_pos : ∀ u : ℝ, 0 < truncBranch N j u := fun u => by
    have hm := glasserBranch_mem_interval (truncWeights_pos N) (truncPoles_strictMono N) j u
    rw [← truncBranch_def] at hm
    by_cases hjn : j.val = 2 * N + 1
    · have hlast : j = Fin.last (2 * N + 1) := Fin.ext (by simp [Fin.val_last, hjn])
      have hm1 : truncBranch N (Fin.last (2 * N + 1)) u ∈
          Ioi (truncPoles N ⟨2 * N + 1 - 1, by omega⟩) := by
        rw [hlast] at hm
        rwa [glasserInterval_last_of_pos (by omega)] at hm
      have hcon : truncBranch N j u = truncBranch N (Fin.last (2 * N + 1)) u := by rw [hlast]
      have hbL : truncPoles N ⟨2 * N + 1 - 1, by omega⟩ = (N : ℝ) := by
        simp only [truncPoles_apply]
        have hcast : ((2 * N + 1 - 1 : ℕ) : ℝ) = 2 * (N : ℝ) := by
          have : 2 * N + 1 - 1 = 2 * N := by omega
          rw [this]; push_cast; ring
        rw [hcast]; ring
      rw [hbL] at hm1
      rw [hcon]
      linarith [mem_Ioi.mp hm1, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · have hj_lt : j.val < 2 * N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
      have hm' : truncBranch N j u ∈ Ioo (((j.val - 1 : ℕ) : ℝ) - N) ((j.val : ℝ) - N) := by
        have hcongr : j = ⟨j.val, j.isLt⟩ := rfl
        rw [hcongr, glasserInterval_inner _ (by omega) hj_lt, truncPoles_apply,
          truncPoles_apply] at hm
        exact hm
      have hge : (0 : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) - N := by
        have : N ≤ j.val - 1 := by omega
        exact sub_nonneg.mpr (by exact_mod_cast this)
      linarith [hm'.1]
  by_cases hjn : j.val = 2 * N + 1
  · refine ⟨2 * (N : ℝ) + 1, fun u => ?_⟩
    set x := truncBranch N j u
    have hx_pos : 0 < x := hmem_pos u
    have hd := hd_bounds u
    rw [abs_of_nonneg (mul_nonneg hx_pos.le hd.1.le)]
    have hx_le : x ≤ |u| + (2 * (N : ℝ) + 1) := by
      by_cases hxN : x ≤ (N : ℝ) + 1
      · linarith [abs_nonneg u, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      · push Not at hxN
        have hmap : x - ∑ k : Fin (2 * N + 1), 1 / (x - truncPoles N k) = u := by
          have h := glasserMap_glasserBranch (truncWeights_pos N) (truncPoles_strictMono N) j u
          rw [← truncBranch_def, glasserMap_apply] at h
          simpa only [truncWeights_apply] using h
        have hsum_le : ∑ k : Fin (2 * N + 1), 1 / (x - truncPoles N k) ≤ 2 * (N : ℝ) + 1 := by
          have h1 : ∀ k : Fin (2 * N + 1), 1 / (x - truncPoles N k) ≤ (1 : ℝ) := fun k => by
            rw [truncPoles_apply]
            have hk : (k.val : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
            exact div_le_one_of_le₀ (by linarith) (by linarith)
          calc ∑ k : Fin (2 * N + 1), 1 / (x - truncPoles N k)
              ≤ ∑ _ : Fin (2 * N + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ => h1 k
            _ = 2 * (N : ℝ) + 1 := by simp
        linarith [le_abs_self u]
    calc x * deriv (truncBranch N j) u ≤ x * 1 := mul_le_mul_of_nonneg_left hd.2 hx_pos.le
      _ = x := mul_one _
      _ ≤ (2 * (N : ℝ) + 1) * (|u| + 1) := by
          nlinarith [abs_nonneg u, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · have hj_lt : j.val < 2 * N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
    refine ⟨(N : ℝ) + 1, fun u => ?_⟩
    have hm := glasserBranch_mem_interval (truncWeights_pos N) (truncPoles_strictMono N) j u
    rw [← truncBranch_def] at hm
    have hcongr : j = ⟨j.val, j.isLt⟩ := rfl
    rw [hcongr, glasserInterval_inner _ (by omega) hj_lt, truncPoles_apply, truncPoles_apply] at hm
    have hx_pos := hmem_pos u
    have hx_le : truncBranch N j u ≤ (N : ℝ) + 1 := by
      have hju : (j.val : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hj_lt
      linarith [hm.2]
    have hd := hd_bounds u
    rw [abs_of_nonneg (mul_nonneg hx_pos.le hd.1.le)]
    calc truncBranch N j u * deriv (truncBranch N j) u
        ≤ ((N : ℝ) + 1) * 1 := mul_le_mul hx_le hd.2 hd.1.le (by positivity)
      _ = (N : ℝ) + 1 := mul_one _
      _ ≤ ((N : ℝ) + 1) * (|u| + 1) := by nlinarith [abs_nonneg u]

/-- **Finite-truncation Cauchy principal value evaluation for Example 2 (`EIMT.tex:89–94`)**:
for every `N : ℕ`, the excised Cauchy principal value of `x * Real.csch (u_N x)` on `(0, ∞)`
around the `N + 1` simple positive zeros `r_{N, j} = glasserBranch ... j 0` (`N + 1 ≤ j.val`)
converges to `π^2 / 4` as `ε → 0⁺`. -/
theorem example2_truncated_pv_csch_eq (N : ℕ) :
    Tendsto (fun ε : ℝ =>
      ∫ x in (Ioi (0 : ℝ) \
          ⋃ j ∈ (Finset.univ : Finset (Fin (2 * N + 2))).filter (fun j => N + 1 ≤ j.val),
            Ioo (glasserBranch (fun _ : Fin (2 * N + 1) => (1 : ℝ))
                (fun k : Fin (2 * N + 1) => (k : ℝ) - N)
                (fun _ => zero_lt_one)
                (fun _ _ h => sub_lt_sub_right (Nat.cast_lt.mpr h) (N : ℝ)) j 0 - ε)
              (glasserBranch (fun _ : Fin (2 * N + 1) => (1 : ℝ))
                (fun k : Fin (2 * N + 1) => (k : ℝ) - N)
                (fun _ => zero_lt_one)
                (fun _ _ h => sub_lt_sub_right (Nat.cast_lt.mpr h) (N : ℝ)) j 0 + ε)),
        x * Real.csch
          (glasserMap (2 * N + 1) (fun _ => 1) (fun k : Fin (2 * N + 1) => (k : ℝ) - N) x))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 4)) := by
  have ha_eq : truncWeights N = fun _ : Fin (2 * N + 1) => (1 : ℝ) := funext (truncWeights_apply N)
  have hb_eq : truncPoles N = fun k : Fin (2 * N + 1) => (k : ℝ) - N := funext (truncPoles_apply N)
  let r : Fin (2 * N + 2) → ℝ := fun j => truncBranch N j 0
  have hr_eq : ∀ j : Fin (2 * N + 2),
      glasserBranch (fun _ : Fin (2 * N + 1) => (1 : ℝ))
        (fun k : Fin (2 * N + 1) => (k : ℝ) - N)
        (fun _ => zero_lt_one)
        (fun _ _ h => sub_lt_sub_right (Nat.cast_lt.mpr h) (N : ℝ)) j 0 = r j := fun j => by
    dsimp [r]; rw [truncBranch_def]
    congr 1
    · exact ha_eq.symm
    · exact hb_eq.symm
  have hu_eq : ∀ x : ℝ,
      glasserMap (2 * N + 1) (fun _ => 1) (fun k : Fin (2 * N + 1) => (k : ℝ) - N) x =
        truncMap N x := fun x => by
    rw [truncMap_def]
    congr 1
    · exact ha_eq.symm
    · exact hb_eq.symm
  simp_rw [hr_eq, hu_eq]
  let S_hi : Finset (Fin (2 * N + 2)) := Finset.univ.filter (fun j => N + 1 ≤ j.val)
  let G : Fin (2 * N + 2) → Set ℝ := fun j => glasserInterval (2 * N + 1) (truncPoles N) j
  let p : Fin (2 * N + 2) → ℝ → ℝ := fun j u => truncBranch N j u * deriv (truncBranch N j) u
  have hpv_j : ∀ j ∈ S_hi,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun x : ℝ => x * Real.csch (truncMap N x)) (G j \ Ioo (r j - ε) (r j + ε))) ∧
        Tendsto (fun ε : ℝ =>
          ∫ x in (G j \ Ioo (r j - ε) (r j + ε)), x * Real.csch (truncMap N x))
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in Ioi 0, (p j u - p j (-u)) * Real.csch u)) := by
    intro j hj
    have hj_ge : N + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    obtain ⟨hm, hd0⟩ := truncBranch_mul_deriv_meas_and_deriv N j
    have hu_d : ∃ u' > 0, HasDerivAt (truncMap N) u' (truncBranch N j 0) := by
      have hmem := glasserBranch_mem_interval (truncWeights_pos N) (truncPoles_strictMono N) j 0
      rw [← truncBranch_def] at hmem
      have hne := notMem_range_of_mem_glasserInterval (truncPoles_strictMono N) hmem
      have hd := hasDerivAt_glasserMap (2 * N + 1) (truncWeights N) (truncPoles N) hne
      have hnn : 0 ≤ ∑ k : Fin (2 * N + 1),
          truncWeights N k / (truncBranch N j 0 - truncPoles N k) ^ 2 :=
        Finset.sum_nonneg fun k _ => div_nonneg (truncWeights_pos N k).le (sq_nonneg _)
      have hfn : truncMap N = glasserMap (2 * N + 1) (truncWeights N) (truncPoles N) :=
        funext (truncMap_def N)
      refine ⟨1 + ∑ k : Fin (2 * N + 1),
          truncWeights N k / (truncBranch N j 0 - truncPoles N k) ^ 2, by linarith, ?_⟩
      rw [hfn]
      exact hd
    refine tendsto_branch_pv_uSpace (isOpen_glasserInterval _ _ j)
      (fun u => by rw [truncBranch_def]; exact glasserBranch_mem_interval _ _ j u)
      (fun u => by rw [truncMap_def, truncBranch_def, glasserMap_glasserBranch])
      (fun x hx => by rw [truncMap_def, truncBranch_def, glasserBranch_glasserMap _ _ hx])
      (by rw [truncBranch_fn]; exact strictMono_glasserBranch _ _ j)
      (fun u => by
        rw [truncBranch_fn]
        exact (hasDerivAt_glasserBranch (truncWeights_pos N)
          (truncPoles_strictMono N) j u).differentiableAt)
      hu_d hm hd0 (truncBranch_mul_deriv_bound hj_ge)
  have hp_diff_int : ∀ j ∈ S_hi,
      IntegrableOn (fun u : ℝ => (p j u - p j (-u)) * Real.csch u) (Ioi 0) := fun j hj => by
    have hj_ge : N + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    obtain ⟨hm, hd0⟩ := truncBranch_mul_deriv_meas_and_deriv N j
    obtain ⟨C, hC⟩ := truncBranch_mul_deriv_bound hj_ge
    refine integrableOn_branch_diff_of_hasDerivAt hm hd0.choose_spec (C :=
      2 * max C 0) fun u hu => ?_
    have h1 : |p j u| ≤ max C 0 * (u + 1) := by
      have h := (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      rwa [abs_of_pos hu] at h
    have h2 : |p j (-u)| ≤ max C 0 * (u + 1) := by
      have h := (hC (-u)).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      rwa [abs_neg, abs_of_pos hu] at h
    exact (abs_sub (p j u) (p j (-u))).trans (by linarith)
  have hsum_lim : Tendsto (fun ε : ℝ => ∑ j ∈ S_hi,
      ∫ x in (G j \ Ioo (r j - ε) (r j + ε)), x * Real.csch (truncMap N x))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 4)) := by
    have hsum_t := tendsto_finset_sum' S_hi fun j hj => (hpv_j j hj).2
    have hsum_val : (∑ j ∈ S_hi, ∫ u in Ioi 0, (p j u - p j (-u)) * Real.csch u) =
        Real.pi ^ 2 / 4 := by
      rw [← setIntegral_finset_sum' S_hi _ (fun j hj => hp_diff_int j hj)]
      have hfn_eq : (fun u : ℝ => ∑ j ∈ S_hi, (p j u - p j (-u)) * Real.csch u) =
          fun u : ℝ => u * Real.csch u := funext fun u => by
        rw [← Finset.sum_mul, sum_upper_truncBranch_sub_eq N u]
      rw [hfn_eq, example2_csch_integral_eq]
    rwa [hsum_val] at hsum_t
  have hae_union : (⋃ j ∈ S_hi, G j) =ᵐ[volume] Ioi (0 : ℝ) := by
    have hsub_G : ⋃ j ∈ S_hi, G j ⊆ Ioi (0 : ℝ) := by
      refine iUnion₂_subset fun j hj x hx => ?_
      have hj_ge : N + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
      by_cases hjn : j.val = 2 * N + 1
      · have hlast : j = Fin.last (2 * N + 1) := Fin.ext (by simp [Fin.val_last, hjn])
        rw [show G j = glasserInterval (2 * N + 1) (truncPoles N) j from rfl,
          hlast, glasserInterval_last_of_pos (by omega)] at hx
        have hbL : truncPoles N ⟨2 * N + 1 - 1, by omega⟩ = (N : ℝ) := by
          simp only [truncPoles_apply]
          have hcast : ((2 * N + 1 - 1 : ℕ) : ℝ) = 2 * (N : ℝ) := by
            have : 2 * N + 1 - 1 = 2 * N := by omega
            rw [this]; push_cast; ring
          rw [hcast]; ring
        rw [hbL] at hx
        exact lt_of_le_of_lt (Nat.cast_nonneg N) (mem_Ioi.mp hx)
      · have hj_lt : j.val < 2 * N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
        have hcongr : j = ⟨j.val, j.isLt⟩ := rfl
        rw [show G j = glasserInterval (2 * N + 1) (truncPoles N) j from rfl, hcongr,
          glasserInterval_inner _ (by omega) hj_lt, truncPoles_apply] at hx
        have hge : (0 : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) - N :=
          sub_nonneg.mpr (by exact_mod_cast (by omega : N ≤ j.val - 1))
        exact lt_of_le_of_lt hge hx.1
    have hdiff_sub : Ioi (0 : ℝ) \ (⋃ j ∈ S_hi, G j) ⊆ Set.range (truncPoles N) := by
      intro x ⟨hx0, hx_not⟩
      by_contra hx_nmem
      have hx_ui : x ∈ ⋃ j : Fin (2 * N + 2), G j := by
        rw [iUnion_glasserInterval (truncPoles_strictMono N)]
        exact hx_nmem
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx_ui
      have hj_ge : N + 1 ≤ j.val := by
        by_contra hlt
        push Not at hlt
        by_cases hj0 : j.val = 0
        · have hz : j = 0 := Fin.ext hj0
          rw [show G j = glasserInterval (2 * N + 1) (truncPoles N) j from rfl, hz,
            glasserInterval_zero_of_pos (by omega), truncPoles_apply] at hj
          simp only [Nat.cast_zero, zero_sub, mem_Iio] at hj
          linarith [mem_Ioi.mp hx0, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        · have hj_lt : j.val < 2 * N + 1 := by omega
          have hcongr : j = ⟨j.val, j.isLt⟩ := rfl
          rw [show G j = glasserInterval (2 * N + 1) (truncPoles N) j from rfl, hcongr,
            glasserInterval_inner _ (Nat.pos_of_ne_zero hj0) hj_lt] at hj
          simp only [truncPoles_apply, mem_Ioo] at hj
          have hle : (j.val : ℝ) - N ≤ 0 :=
            sub_nonpos.mpr (by exact_mod_cast (by omega : j.val ≤ N))
          linarith [mem_Ioi.mp hx0, hj.2]
      exact hx_not (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ge⟩) hj)
    have hzero : volume (Ioi (0 : ℝ) \ ⋃ j ∈ S_hi, G j) = 0 :=
      measure_mono_null hdiff_sub ((Set.finite_range (truncPoles N)).measure_zero volume)
    exact MeasureTheory.ae_eq_set.mpr
      ⟨by rw [sdiff_eq_empty.mpr hsub_G, measure_empty], hzero⟩
  have hsub_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ S_hi, Ioo (r j - ε) (r j + ε) ⊆ G j := by
    rw [eventually_all]
    intro j
    by_cases hj : j ∈ S_hi
    · have hopen : IsOpen (G j) := isOpen_glasserInterval _ _ j
      have hmem : r j ∈ G j := by
        dsimp [r, G]; rw [truncBranch_def]; exact glasserBranch_mem_interval _ _ j 0
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen (r j) hmem
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε _ x hx
      refine hδ_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, hε.2], by linarith [hx.2, hε.2]⟩
    · exact Eventually.of_forall fun _ h => absurd h hj
  have hint_ev_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ S_hi,
      IntegrableOn (fun x : ℝ => x * Real.csch (truncMap N x)) (G j \ Ioo (r j - ε) (r j + ε)) := by
    rw [eventually_all]
    intro j
    by_cases hj : j ∈ S_hi
    · filter_upwards [(hpv_j j hj).1] with ε hε _
      exact hε
    · exact Eventually.of_forall fun _ h => absurd h hj
  refine hsum_lim.congr' ?_
  filter_upwards [hsub_ev, hint_ev_all] with ε hsub_ε hint_ε
  have hdisj : Set.Pairwise (S_hi : Set (Fin (2 * N + 2))) fun i j =>
      Disjoint (G i \ Ioo (r i - ε) (r i + ε)) (G j \ Ioo (r j - ε) (r j + ε)) :=
    fun i _ j _ hij =>
      ((pairwise_disjoint_glasserInterval (truncPoles_strictMono N) hij).mono_left
        sdiff_subset).mono_right sdiff_subset
  have hmeas_piece : ∀ j ∈ S_hi, MeasurableSet (G j \ Ioo (r j - ε) (r j + ε)) := fun j _ =>
    (measurableSet_glasserInterval _ _ j).diff measurableSet_Ioo
  have hbi := integral_biUnion_finset S_hi hmeas_piece hdisj hint_ε
  have hset_eq : (⋃ j ∈ S_hi, (G j \ Ioo (r j - ε) (r j + ε))) =
      (⋃ j ∈ S_hi, G j) \ ⋃ j ∈ S_hi, Ioo (r j - ε) (r j + ε) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion₂, exists_prop]
    constructor
    · rintro ⟨j, hj, hxG, hx_not⟩
      refine ⟨⟨j, hj, hxG⟩, ?_⟩
      rintro ⟨k, hk, hxk⟩
      rcases eq_or_ne j k with rfl | hjk
      · exact hx_not hxk
      · exact (Set.disjoint_left.mp
          (pairwise_disjoint_glasserInterval (truncPoles_strictMono N) hjk) hxG) (hsub_ε k hk hxk)
    · rintro ⟨⟨j, hj, hxG⟩, hx_not⟩
      exact ⟨j, hj, hxG, fun hxj => hx_not ⟨j, hj, hxj⟩⟩
  have hae_diff : (⋃ j ∈ S_hi, G j) \ (⋃ j ∈ S_hi, Ioo (r j - ε) (r j + ε)) =ᵐ[volume]
      (Ioi (0 : ℝ) \ ⋃ j ∈ S_hi, Ioo (r j - ε) (r j + ε)) := hae_union.diff EventuallyEqSet.rfl
  rw [← hbi, hset_eq, setIntegral_congr_set hae_diff]

end

end Papers.arxiv_2512_11910
