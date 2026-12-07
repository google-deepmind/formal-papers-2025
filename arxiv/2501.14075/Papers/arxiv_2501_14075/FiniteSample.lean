module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Mohammed Es-Salih Benjrada,
   "A new class of tests for convex-ordered families based on expected order statistics",
   arXiv:2501.14075 (v2), https://arxiv.org/abs/2501.14075,
   DOI: https://doi.org/10.1214/25-EJS2398.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.Orderings
public import Papers.arxiv_2501_14075.Defs

import PaperLib.Statistics.Nonparametric.InterpEmpiricalCdf
import PaperLib.Statistics.Nonparametric.OrderStatLEstimator.Basic
import PaperLib.Statistics.Survival.ConvexTransformOrder
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Finite-Sample Properties of Convex-Order L-Estimator Tests

Finite-sample invariance, stochastic monotonicity, unbiasedness, and size bounds from Section 4.1
of *A new class of tests for convex-ordered families based on expected order statistics*
(`arXiv:2501.14075v2`), formalized strictly inside `namespace Papers.«arxiv-2501.14075»` on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.14075».testStatConstrainedPlus_affine`,
  `Papers.«arxiv-2501.14075».testStatConstrainedMinus_affine`,
  `Papers.«arxiv-2501.14075».testStatPlus_affine`,
  `Papers.«arxiv-2501.14075».testStatMinus_affine`,
  `Papers.«arxiv-2501.14075».sampleTestLawPlus_eq_of_nullHypothesis`,
  `Papers.«arxiv-2501.14075».sampleTestLawMinus_eq_of_nullHypothesis`: positive-affine
  invariance of the test statistics and null-distribution invariance (Proposition 4).
- `Papers.«arxiv-2501.14075».ae_mem_openSupportIoo_and_injective`,
  `Papers.«arxiv-2501.14075».strictMonoOn_quantile_comp_cdf`,
  `Papers.«arxiv-2501.14075».interpEmpiricalCdf_expectedOrderStatEst_le_comp`,
  `Papers.«arxiv-2501.14075».map_pi_comp_quantile_comp_cdf`,
  `Papers.«arxiv-2501.14075».stochOrderLe_interpEmpiricalCdf_expectedOrderStatEst`:
  a.e. tie-free interior support, deterministic convex-coupling inequality, and stochastic
  ordering of $\widetilde{\mathbb{F}}_n(\hat{\mu}_{j:m})$ (Lemma 1).
- `Papers.«arxiv-2501.14075».stochOrderLe_sampleTestLawPlus`,
  `Papers.«arxiv-2501.14075».stochOrderLe_sampleTestLawMinus`,
  `Papers.«arxiv-2501.14075».prob_testStatConstrainedPlus_ge_le`,
  `Papers.«arxiv-2501.14075».prob_testStatConstrainedPlus_critVal_ge`,
  `Papers.«arxiv-2501.14075».prob_testStatPlus_critVal_ge`,
  `Papers.«arxiv-2501.14075».prob_testStatConstrainedMinus_ge_le`,
  `Papers.«arxiv-2501.14075».prob_testStatConstrainedMinus_critVal_le`,
  `Papers.«arxiv-2501.14075».prob_testStatMinus_critVal_le`: finite-sample stochastic dominance
  and rejection-probability monotonicity for $T^+$ and the corrected direction for $T^-$
  (Theorem 2).
- `Papers.«arxiv-2501.14075».alpha_le_measureReal_Ici_quantile`,
  `Papers.«arxiv-2501.14075».measureReal_Ioi_quantile_le_alpha`,
  `Papers.«arxiv-2501.14075».measureReal_Ici_quantile_eq_alpha_of_atom_zero`, and the
  `Plus`/`Minus` Corollary 2 theorems: unconditional unbiasedness, unconditional strict-rejection
  size bounds, conditional non-strict size bounds and null equality under a no-atom assumption at
  the critical value, and unconditional null invariance.

## Source correspondence

From `manuscript.tex`, Section 4.1:

- Proposition 4: positive-affine and null invariance.
- Lemma 1: stochastic monotonicity of $\widetilde{\mathbb{F}}_n(\hat{\mu}_{j:m})$.
- Theorem 2: monotone rejection probabilities (Part 1 and amended Part 2).
- Corollary 2: finite-sample unbiasedness and size control (amended for possible atoms).

## Formalization notes

- **Theorem 2, Part 2**: the paper states
  $\mathbb{P}(T_{m,p}^{G-}(\mathbb{F}_n) \ge c_{\alpha,n}^-) \ge
  \mathbb{P}(T_{m,p}^{G-}(\mathbb{H}_n) \ge c_{\alpha,n}^-)$ under $F \le_c H$. Because
  $u \mapsto (c - u)_-$ is nondecreasing (opposite to $u \mapsto (c - u)_+$), the inequality
  reverses: $T_{m,\ell,p}^{G-}(\mathbb{F}_n) \le_{st} T_{m,\ell,p}^{G-}(\mathbb{H}_n)$ and
  $\mathbb{P}(T_{m,\ell,p}^{G-}(\mathbb{F}_n) \ge t) \le
  \mathbb{P}(T_{m,\ell,p}^{G-}(\mathbb{H}_n) \ge t)$.
- **Corollary 2 & Section 4.1 continuity claim**: small-sample constancy and truncation at $0$
  in $(c - u)_+$ and $(c - u)_-$ can create point-mass atoms at $0$ and at strictly positive
  values in the null law of $T_{m,\ell,p}^{G\pm}$, so the non-strict size bound $\le \alpha$ and
  null equality $= \alpha$ require an atomless critical value (while unbiasedness $\ge \alpha$
  and strict-rejection size bounds $> c_{\alpha,n}^\pm$ hold unconditionally).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2501_14075

/-! ### 1. Positive-Affine and Null-Distribution Invariance (Proposition 4) -/

section Invariance

private lemma interpEmpiricalCdf_expectedOrderStatEst_affine {j m n : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Fin n → ℝ) :
    interpEmpiricalCdf (fun i ↦ a * x i + b)
        (expectedOrderStatEst j m (fun i ↦ a * x i + b)) =
      interpEmpiricalCdf x (expectedOrderStatEst j m x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero : (fun i : Fin 0 ↦ a * x i + b) = x := funext fun i ↦ Fin.elim0 i
    rw [hzero]
  · have : NeZero n := ⟨hn⟩
    rw [expectedOrderStatEst_affine hj1 hjm ha b x]
    have hx_rew : (fun i : Fin n ↦ a * x i + b) = fun i ↦ b + a * x i :=
      funext fun i ↦ add_comm (a * x i) b
    rw [hx_rew, add_comm (a * expectedOrderStatEst j m x) b]
    exact interpEmpiricalCdf_affine ha b x (expectedOrderStatEst j m x)

/-- Positive-affine invariance of `testStatConstrainedPlus` (Proposition 4, constrained form):
for `0 < a`, `b : ℝ`, and `1 ≤ idx k ≤ m`,
`T_{m,ℓ,p}^{G+}(a * x + b) = T_{m,ℓ,p}^{G+}(x)`. -/
theorem testStatConstrainedPlus_affine (G : Measure ℝ) (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ)
    (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m) (p : ℝ≥0∞) {n : ℕ}
    {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Fin n → ℝ) :
    testStatConstrainedPlus G m idx p (fun i ↦ a * x i + b) =
      testStatConstrainedPlus G m idx p x := by
  simp only [testStatConstrainedPlus_def]
  congr 1
  ext k
  rw [interpEmpiricalCdf_expectedOrderStatEst_affine (hj k).1 (hj k).2 ha b x]

/-- Positive-affine invariance of `testStatConstrainedMinus` (Proposition 4, constrained form):
for `0 < a`, `b : ℝ`, and `1 ≤ idx k ≤ m`,
`T_{m,ℓ,p}^{G-}(a * x + b) = T_{m,ℓ,p}^{G-}(x)`. -/
theorem testStatConstrainedMinus_affine (G : Measure ℝ) (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ)
    (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m) (p : ℝ≥0∞) {n : ℕ}
    {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Fin n → ℝ) :
    testStatConstrainedMinus G m idx p (fun i ↦ a * x i + b) =
      testStatConstrainedMinus G m idx p x := by
  simp only [testStatConstrainedMinus_def]
  congr 1
  ext k
  rw [interpEmpiricalCdf_expectedOrderStatEst_affine (hj k).1 (hj k).2 ha b x]

/-- Positive-affine invariance of the unconstrained upper test statistic `testStatPlus`
(Proposition 4). -/
theorem testStatPlus_affine (G : Measure ℝ) (m : ℕ) (p : ℝ≥0∞) {n : ℕ}
    {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Fin n → ℝ) :
    testStatPlus G m p (fun i ↦ a * x i + b) = testStatPlus G m p x := by
  simp only [testStatPlus_def]
  exact testStatConstrainedPlus_affine G m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) p ha b x

/-- Positive-affine invariance of the unconstrained lower test statistic `testStatMinus`
(Proposition 4). -/
theorem testStatMinus_affine (G : Measure ℝ) (m : ℕ) (p : ℝ≥0∞) {n : ℕ}
    {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Fin n → ℝ) :
    testStatMinus G m p (fun i ↦ a * x i + b) = testStatMinus G m p x := by
  simp only [testStatMinus_def]
  exact testStatConstrainedMinus_affine G m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) p ha b x

/-- Under `nullHypothesis F G`, the sample law of `testStatConstrainedPlus` under `F` equals its
law under `G` (distribution-freeness under the location-scale null). -/
theorem sampleTestLawPlus_eq_of_nullHypothesis {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hnull : nullHypothesis F G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    sampleTestLawPlus F G m idx p n = sampleTestLawPlus G G m idx p n := by
  obtain ⟨a, ha, b, hGF⟩ := samePosAffineType_iff.mp (nullHypothesis_iff.mp hnull).symm
  have haff_meas : Measurable (fun t : ℝ ↦ b + a * t) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hpi_aff_meas : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ b + a * x i) :=
    Measurable.of_eval fun i ↦ measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hstat_meas : Measurable (testStatConstrainedPlus G m idx p (n := n)) :=
    measurable_testStatConstrainedPlus G m idx hp n
  have hsf : ∀ _ : Fin n, SigmaFinite (G.map (fun t : ℝ ↦ b + a * t)) := fun _ ↦ by
    rw [hGF]; infer_instance
  rw [sampleTestLawPlus_def, sampleTestLawPlus_def, ← hGF,
    ← Measure.pi_map_pi (f := fun _ : Fin n ↦ fun t : ℝ ↦ b + a * t)
      (fun _ ↦ haff_meas.aemeasurable),
    Measure.map_map hstat_meas hpi_aff_meas]
  congr 1
  ext x
  simp only [Function.comp_apply]
  simp_rw [add_comm b (a * _)]
  exact testStatConstrainedPlus_affine G m idx hj p ha b x

/-- Under `nullHypothesis F G`, the sample law of `testStatConstrainedMinus` under `F` equals its
law under `G` (distribution-freeness under the location-scale null). -/
theorem sampleTestLawMinus_eq_of_nullHypothesis {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hnull : nullHypothesis F G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    sampleTestLawMinus F G m idx p n = sampleTestLawMinus G G m idx p n := by
  obtain ⟨a, ha, b, hGF⟩ := samePosAffineType_iff.mp (nullHypothesis_iff.mp hnull).symm
  have haff_meas : Measurable (fun t : ℝ ↦ b + a * t) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hpi_aff_meas : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ b + a * x i) :=
    Measurable.of_eval fun i ↦ measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hstat_meas : Measurable (testStatConstrainedMinus G m idx p (n := n)) :=
    measurable_testStatConstrainedMinus G m idx hp n
  have hsf : ∀ _ : Fin n, SigmaFinite (G.map (fun t : ℝ ↦ b + a * t)) := fun _ ↦ by
    rw [hGF]; infer_instance
  rw [sampleTestLawMinus_def, sampleTestLawMinus_def, ← hGF,
    ← Measure.pi_map_pi (f := fun _ : Fin n ↦ fun t : ℝ ↦ b + a * t)
      (fun _ ↦ haff_meas.aemeasurable),
    Measure.map_map hstat_meas hpi_aff_meas]
  congr 1
  ext x
  simp only [Function.comp_apply]
  simp_rw [add_comm b (a * _)]
  exact testStatConstrainedMinus_affine G m idx hj p ha b x

end Invariance

/-! ### 2. Coupling Lemma and Stochastic Monotonicity (Lemma 1) -/

section Lemma1

/-- An i.i.d. sample of size `n` from a probability measure with continuous CDF almost surely lies
inside `openSupportIoo F` and has pairwise distinct coordinates. -/
theorem ae_mem_openSupportIoo_and_injective (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Continuous (cdf F)) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ F),
      (∀ i : Fin n, x i ∈ openSupportIoo F) ∧ Function.Injective x := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ F
  have hsupp : ∀ᵐ x ∂P, ∀ i : Fin n, x i ∈ openSupportIoo F := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ F) i).quasiMeasurePreserving.ae
      (ae_mem_openSupportIoo hF)
  let _ : NullSingletonClass F := ⟨fun x ↦ (Measure.continuousAt_cdf_iff F x).mp hF.continuousAt⟩
  have hinj : ∀ᵐ x ∂P, Function.Injective x := by
    have hpair : ∀ i j : Fin n, i ≠ j → ∀ᵐ x ∂P, x i ≠ x j := by
      intro i j hij
      rcases n with _ | m
      · exact Fin.elim0 i
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
        let Q : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ F
        let S : Set (ℝ × (Fin m → ℝ)) := {p | p.1 - p.2 k = 0}
        have hS_meas : MeasurableSet S :=
          (measurableSet_singleton (0 : ℝ)).preimage
            (measurable_fst.sub ((measurable_pi_apply k).comp measurable_snd))
        have hpre : e ⁻¹' S = {x : Fin (m + 1) → ℝ | x i = x j} := by
          ext x
          have h1 : (e x).1 = x i := rfl
          have h2 : (e x).2 k = x j := by
            change x (i.succAbove k) = x j
            rw [hk]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, h1, h2, sub_eq_zero]
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ F) i
        have hnull : P {x : Fin (m + 1) → ℝ | x i = x j} = 0 := by
          rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet,
            Measure.prod_apply hS_meas]
          have hsec : ∀ a : ℝ, Q (Prod.mk a ⁻¹' S) = 0 := fun a ↦ by
            have hset : Prod.mk a ⁻¹' S = {w : Fin m → ℝ | w k = a} := by
              ext w
              simp [S, sub_eq_zero, eq_comm]
            rw [hset]
            exact Measure.pi_hyperplane (fun _ : Fin m ↦ F) k a
          rw [lintegral_congr fun a ↦ hsec a, lintegral_zero]
        exact ae_iff.mpr (by simpa [not_not] using hnull)
    have hall : ∀ᵐ x ∂P, ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
      · exact (hpair i j hij).mono fun _ h _ ↦ h
    exact hall.mono fun x hx i j heq ↦ by_contra fun hij ↦ hx i j hij heq
  exact hsupp.and hinj

/-- When `F ≤_c H` for continuous CDFs, the quantile-CDF coupling map `u ↦ H.quantile (cdf F u)`
is strictly increasing on `openSupportIoo F`. -/
theorem strictMonoOn_quantile_comp_cdf {F H : Measure ℝ} (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H) :
    StrictMonoOn (fun u ↦ H.quantile (cdf F u)) (openSupportIoo F) := by
  intro u₁ hu₁ u₂ hu₂ hu
  have hcdf_lt : cdf F u₁ < cdf F u₂ :=
    strictMonoOn_cdf_of_convexTransformLe hF hH hFH hu₁ hu₂ hu
  exact Measure.strictMonoOn_quantile H hH
    (mem_openSupportIoo_iff.mp hu₁) (mem_openSupportIoo_iff.mp hu₂) hcdf_lt

/-- Deterministic coupling inequality for Lemma 1: for any injective sample `x` inside
`openSupportIoo F`, `1 ≤ j ≤ m`, and `φ := fun u ↦ H.quantile (cdf F u)` with
`ConvexTransformLe F H`,
`interpEmpiricalCdf x (expectedOrderStatEst j m x) ≤
interpEmpiricalCdf (φ ∘ x) (expectedOrderStatEst j m (φ ∘ x))`. -/
theorem interpEmpiricalCdf_expectedOrderStatEst_le_comp {F H : Measure ℝ}
    (hF : Continuous (cdf F)) (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H)
    {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : Function.Injective x)
    (hxI : ∀ i : Fin n, x i ∈ openSupportIoo F) {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    interpEmpiricalCdf x (expectedOrderStatEst j m x) ≤
      interpEmpiricalCdf ((fun u ↦ H.quantile (cdf F u)) ∘ x)
        (expectedOrderStatEst j m ((fun u ↦ H.quantile (cdf F u)) ∘ x)) := by
  let φ : ℝ → ℝ := fun u ↦ H.quantile (cdf F u)
  have hconv : ConvexOn ℝ (openSupportIoo F) φ := convexTransformLe_iff.mp hFH
  have hmono : StrictMonoOn φ (openSupportIoo F) :=
    strictMonoOn_quantile_comp_cdf hF hH hFH
  have hmain := interpEmpiricalCdf_sum_le_comp_of_convexOn hx hxI hconv hmono
    (expectedOrderStatWeight_nonneg j m n) (sum_expectedOrderStatWeight_eq_one hj1 hjm)
  simpa only [expectedOrderStatEst_def, mul_comm (TauCeti.orderStatistic _ _)] using hmain

/-- Pushing forward the `n`-fold i.i.d. law from `F` along `x ↦ (H.quantile ∘ cdf F) ∘ x` yields
the `n`-fold i.i.d. law from `H`. -/
theorem map_pi_comp_quantile_comp_cdf {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F)) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ F).map (fun x ↦ (fun u ↦ H.quantile (cdf F u)) ∘ x) =
      Measure.pi fun _ : Fin n ↦ H := by
  let φ : ℝ → ℝ := fun u ↦ H.quantile (cdf F u)
  have hφ_meas : Measurable φ := H.measurable_quantile.comp (monotone_cdf F).measurable
  have hmap : F.map φ = H := map_quantile_comp_cdf hF
  have hsf : ∀ _ : Fin n, SigmaFinite (F.map φ) := fun _ ↦ by rw [hmap]; infer_instance
  change (Measure.pi fun _ : Fin n ↦ F).map (fun x i ↦ φ (x i)) = Measure.pi fun _ : Fin n ↦ H
  rw [Measure.pi_map_pi (f := fun _ : Fin n ↦ φ) fun _ ↦ hφ_meas.aemeasurable]
  simp_rw [hmap]

private lemma measurable_pi_comp_quantile_comp_cdf (F H : Measure ℝ) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ (fun u ↦ H.quantile (cdf F u)) ∘ x) :=
  Measurable.of_eval fun i ↦
    (H.measurable_quantile.comp (monotone_cdf F).measurable).comp (measurable_pi_apply i)

private lemma stochOrderLe_map_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    StochOrderLe (P.map X) (P.map Y) := by
  rw [stochOrderLe_iff_cdf_le]
  intro t
  rw [Measure.cdf_map P Y hY.aemeasurable t, Measure.cdf_map P X hX.aemeasurable t]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hXY] with ω hω hy
  exact hω.trans hy

/-- **Lemma 1**: if `F ≤_c H` for continuous CDFs, then for all `1 ≤ j ≤ m` and `n : ℕ`,
$\widetilde{\mathbb{F}}_n(\hat{\mu}_{j:m}) \le_{st}
\widetilde{\mathbb{H}}_n(\hat{\mu}_{j:m})$. -/
theorem stochOrderLe_interpEmpiricalCdf_expectedOrderStatEst {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H)
    {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (n : ℕ) :
    StochOrderLe
      ((Measure.pi fun _ : Fin n ↦ F).map
        fun x ↦ interpEmpiricalCdf x (expectedOrderStatEst j m x))
      ((Measure.pi fun _ : Fin n ↦ H).map
        fun y ↦ interpEmpiricalCdf y (expectedOrderStatEst j m y)) := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ (fun u ↦ H.quantile (cdf F u)) ∘ x
  let T : (Fin n → ℝ) → ℝ := fun x ↦ interpEmpiricalCdf x (expectedOrderStatEst j m x)
  have hT_meas : Measurable T := measurable_interpEmpiricalCdf_expectedOrderStatEst j m n
  have hΦ_meas : Measurable Φ := measurable_pi_comp_quantile_comp_cdf F H n
  rw [← map_pi_comp_quantile_comp_cdf (F := F) (H := H) hF n, Measure.map_map hT_meas hΦ_meas]
  refine stochOrderLe_map_of_ae_le hT_meas (hT_meas.comp hΦ_meas) ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact Filter.Eventually.of_forall fun x ↦ by simp [T, Φ]
  · have : NeZero n := ⟨hn⟩
    filter_upwards [ae_mem_openSupportIoo_and_injective F hF n] with x ⟨hxI, hx_inj⟩
    exact interpEmpiricalCdf_expectedOrderStatEst_le_comp hF hH hFH hx_inj hxI hj1 hjm

end Lemma1

/-! ### 3. Finite-Sample Stochastic Monotonicity of Test Statistics (Theorem 2) -/

section Theorem2

/-- **Theorem 2, Part 1**: if `F ≤_c H` for continuous CDFs, `1 ≤ p`, and `1 ≤ idx k ≤ m`, then
$T_{m,\ell,p}^{G+}(\mathbb{H}_n) \le_{st} T_{m,\ell,p}^{G+}(\mathbb{F}_n)$. -/
theorem stochOrderLe_sampleTestLawPlus {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H) (G : Measure ℝ)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    StochOrderLe (sampleTestLawPlus H G m idx p n) (sampleTestLawPlus F G m idx p n) := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ (fun u ↦ H.quantile (cdf F u)) ∘ x
  have hT_meas : Measurable (testStatConstrainedPlus G m idx p (n := n)) :=
    measurable_testStatConstrainedPlus G m idx hp n
  have hΦ_meas : Measurable Φ := measurable_pi_comp_quantile_comp_cdf F H n
  rw [sampleTestLawPlus_def, sampleTestLawPlus_def,
    ← map_pi_comp_quantile_comp_cdf (F := F) (H := H) hF n, Measure.map_map hT_meas hΦ_meas]
  refine stochOrderLe_map_of_ae_le (hT_meas.comp hΦ_meas) hT_meas ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact Filter.Eventually.of_forall fun x ↦ by
      have hzero : Φ x = x := funext fun i ↦ Fin.elim0 i
      rw [Function.comp_apply, hzero]
  · have : NeZero n := ⟨hn⟩
    filter_upwards [ae_mem_openSupportIoo_and_injective F hF n] with x ⟨hxI, hx_inj⟩
    rw [Function.comp_apply, testStatConstrainedPlus_def, testStatConstrainedPlus_def]
    refine vecLpNorm_mono hp (fun _ ↦ posPart_nonneg _) fun k ↦ ?_
    exact posPart_antitone (expectedOrderStatProb G (idx k) m)
      (interpEmpiricalCdf_expectedOrderStatEst_le_comp hF hH hFH hx_inj hxI
        (hj k).1 (hj k).2)

/-- **Theorem 2, Part 2 (Repaired)**: if `F ≤_c H` for continuous CDFs, `1 ≤ p`, and
`1 ≤ idx k ≤ m`, then
$T_{m,\ell,p}^{G-}(\mathbb{F}_n) \le_{st} T_{m,\ell,p}^{G-}(\mathbb{H}_n)$. -/
theorem stochOrderLe_sampleTestLawMinus {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H) (G : Measure ℝ)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    StochOrderLe (sampleTestLawMinus F G m idx p n) (sampleTestLawMinus H G m idx p n) := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ (fun u ↦ H.quantile (cdf F u)) ∘ x
  have hT_meas : Measurable (testStatConstrainedMinus G m idx p (n := n)) :=
    measurable_testStatConstrainedMinus G m idx hp n
  have hΦ_meas : Measurable Φ := measurable_pi_comp_quantile_comp_cdf F H n
  rw [sampleTestLawMinus_def, sampleTestLawMinus_def,
    ← map_pi_comp_quantile_comp_cdf (F := F) (H := H) hF n, Measure.map_map hT_meas hΦ_meas]
  refine stochOrderLe_map_of_ae_le hT_meas (hT_meas.comp hΦ_meas) ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact Filter.Eventually.of_forall fun x ↦ by
      have hzero : Φ x = x := funext fun i ↦ Fin.elim0 i
      rw [Function.comp_apply, hzero]
  · have : NeZero n := ⟨hn⟩
    filter_upwards [ae_mem_openSupportIoo_and_injective F hF n] with x ⟨hxI, hx_inj⟩
    rw [Function.comp_apply, testStatConstrainedMinus_def, testStatConstrainedMinus_def]
    refine vecLpNorm_mono hp (fun _ ↦ negPart_nonneg _) fun k ↦ ?_
    exact negPart_monotone (expectedOrderStatProb G (idx k) m)
      (interpEmpiricalCdf_expectedOrderStatEst_le_comp hF hH hFH hx_inj hxI
        (hj k).1 (hj k).2)

/-- Bridge from `StochOrderLe μ ν` to closed upper-tail probabilities
`μ.real (Ici t) ≤ ν.real (Ici t)` for all `t : ℝ`. -/
theorem measureReal_Ici_le_of_stochOrderLe {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : StochOrderLe μ ν) (t : ℝ) :
    μ.real (Set.Ici t) ≤ ν.real (Set.Ici t) :=
  le_of_tendsto_of_tendsto (tendsto_survivalFun_nhdsLT μ t) (tendsto_survivalFun_nhdsLT ν t)
    (Filter.Eventually.of_forall fun s ↦ stochOrderLe_iff.mp h s)

/-- Bridge from `StochOrderLe μ ν` to open upper-tail probabilities
`μ.real (Ioi t) ≤ ν.real (Ioi t)` for all `t : ℝ`. -/
theorem measureReal_Ioi_le_of_stochOrderLe {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : StochOrderLe μ ν) (t : ℝ) :
    μ.real (Set.Ioi t) ≤ ν.real (Set.Ioi t) := by
  rw [← survivalFun_eq_measureReal_Ioi μ t, ← survivalFun_eq_measureReal_Ioi ν t]
  exact stochOrderLe_iff.mp h t

/-- Identification of the unconstrained `testStatPlus` sample law with `sampleTestLawPlus`. -/
theorem map_testStatPlus_eq_sampleTestLawPlus (F G : Measure ℝ) (m : ℕ) (p : ℝ≥0∞) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ F).map (testStatPlus G m p) =
      sampleTestLawPlus F G m (fun k : Fin m ↦ (k : ℕ) + 1) p n := by
  rw [sampleTestLawPlus_def]
  congr 1
  exact funext (testStatPlus_def G m p)

/-- Identification of the unconstrained `testStatMinus` sample law with `sampleTestLawMinus`. -/
theorem map_testStatMinus_eq_sampleTestLawMinus (F G : Measure ℝ) (m : ℕ) (p : ℝ≥0∞) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ F).map (testStatMinus G m p) =
      sampleTestLawMinus F G m (fun k : Fin m ↦ (k : ℕ) + 1) p n := by
  rw [sampleTestLawMinus_def]
  congr 1
  exact funext (testStatMinus_def G m p)

/-- Explicit `Ici t` upper-tail monotonicity for `testStatConstrainedPlus` (Theorem 2, Part 1). -/
theorem prob_testStatConstrainedPlus_ge_le {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H) (G : Measure ℝ)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (t : ℝ) :
    (sampleTestLawPlus H G m idx p n).real (Set.Ici t) ≤
      (sampleTestLawPlus F G m idx p n).real (Set.Ici t) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  exact measureReal_Ici_le_of_stochOrderLe
    (stochOrderLe_sampleTestLawPlus hF hH hFH G m idx hj hp n) t

/-- Critical-value rejection-probability monotonicity for `testStatConstrainedPlus`
(Theorem 2, Part 1). -/
theorem prob_testStatConstrainedPlus_critVal_ge {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H) (G : Measure ℝ)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (α : ℝ) :
    (sampleTestLawPlus H G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) ≤
      (sampleTestLawPlus F G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) :=
  prob_testStatConstrainedPlus_ge_le hF hH hFH G m idx hj hp n (critValPlus G m idx p n α)

/-- Unconstrained critical-value rejection-probability monotonicity for `testStatPlus`
(Theorem 2, Part 1). -/
theorem prob_testStatPlus_critVal_ge {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H) (G : Measure ℝ)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (α : ℝ) :
    ((Measure.pi fun _ : Fin n ↦ H).map (testStatPlus G m p)).real
        (Set.Ici (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) ≤
      ((Measure.pi fun _ : Fin n ↦ F).map (testStatPlus G m p)).real
        (Set.Ici (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) := by
  rw [map_testStatPlus_eq_sampleTestLawPlus, map_testStatPlus_eq_sampleTestLawPlus]
  exact prob_testStatConstrainedPlus_critVal_ge hF hH hFH G m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n α

/-- Explicit `Ici t` upper-tail monotonicity for `testStatConstrainedMinus`
(Theorem 2, Part 2 repaired: `F ≤_c H` implies `P_F(T^- ≥ t) ≤ P_H(T^- ≥ t)`). -/
theorem prob_testStatConstrainedMinus_ge_le {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H) (G : Measure ℝ)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (t : ℝ) :
    (sampleTestLawMinus F G m idx p n).real (Set.Ici t) ≤
      (sampleTestLawMinus H G m idx p n).real (Set.Ici t) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  exact measureReal_Ici_le_of_stochOrderLe
    (stochOrderLe_sampleTestLawMinus hF hH hFH G m idx hj hp n) t

/-- Critical-value rejection-probability monotonicity for `testStatConstrainedMinus`
(Theorem 2, Part 2 repaired). -/
theorem prob_testStatConstrainedMinus_critVal_le {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H) (G : Measure ℝ)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (α : ℝ) :
    (sampleTestLawMinus F G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) ≤
      (sampleTestLawMinus H G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) :=
  prob_testStatConstrainedMinus_ge_le hF hH hFH G m idx hj hp n (critValMinus G m idx p n α)

/-- Unconstrained critical-value rejection-probability monotonicity for `testStatMinus`
(Theorem 2, Part 2 repaired). -/
theorem prob_testStatMinus_critVal_le {F H : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Continuous (cdf F))
    (hH : Continuous (cdf H)) (hFH : ConvexTransformLe F H) (G : Measure ℝ)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (α : ℝ) :
    ((Measure.pi fun _ : Fin n ↦ F).map (testStatMinus G m p)).real
        (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) ≤
      ((Measure.pi fun _ : Fin n ↦ H).map (testStatMinus G m p)).real
        (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) := by
  rw [map_testStatMinus_eq_sampleTestLawMinus, map_testStatMinus_eq_sampleTestLawMinus]
  exact prob_testStatConstrainedMinus_critVal_le hF hH hFH G m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n α

end Theorem2

/-! ### 4. Unbiasedness, Size Control, and Null Invariance (Corollary 2, Repaired) -/

section Corollary2

/-- Unconditional lower bound on non-strict upper-tail mass at the `(1 - α)`-quantile:
`α ≤ μ.real (Ici (μ.quantile (1 - α)))` for `α < 1`. -/
theorem alpha_le_measureReal_Ici_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα1 : α < 1) :
    α ≤ μ.real (Set.Ici (μ.quantile (1 - α))) := by
  have hle := Measure.measureReal_Iio_quantile_le μ (sub_pos.mpr hα1)
  have hcompl :
      μ.real (Set.Ici (μ.quantile (1 - α))) = 1 - μ.real (Set.Iio (μ.quantile (1 - α))) := by
    rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  linarith

/-- Unconditional upper bound on strict upper-tail mass at the `(1 - α)`-quantile:
`μ.real (Ioi (μ.quantile (1 - α))) ≤ α` for `0 < α`. -/
theorem measureReal_Ioi_quantile_le_alpha (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) :
    μ.real (Set.Ioi (μ.quantile (1 - α))) ≤ α := by
  have hcdf := Measure.le_cdf_quantile μ (sub_lt_self (1 : ℝ) hα0)
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
  linarith

/-- Conditional upper bound on non-strict upper-tail mass at the `(1 - α)`-quantile when `μ` has
no atom there. -/
theorem measureReal_Ici_quantile_le_alpha_of_atom_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hatom : μ {μ.quantile (1 - α)} = 0) :
    μ.real (Set.Ici (μ.quantile (1 - α))) ≤ α := by
  have hdiff : Set.Ici (μ.quantile (1 - α)) \ Set.Ioi (μ.quantile (1 - α)) =
      {μ.quantile (1 - α)} := by
    ext x
    simp [le_antisymm_iff]
  have hsdiff :=
    measureReal_sdiff (Set.Ioi_subset_Ici_self (a := μ.quantile (1 - α))) measurableSet_Ioi
      (μ := μ)
  rw [hdiff, Measure.real_def, hatom, ENNReal.toReal_zero] at hsdiff
  have heq : μ.real (Set.Ici (μ.quantile (1 - α))) = μ.real (Set.Ioi (μ.quantile (1 - α))) := by
    linarith
  rw [heq]
  exact measureReal_Ioi_quantile_le_alpha μ hα0

/-- Exact `α` upper-tail mass at the `(1 - α)`-quantile when `0 < α < 1` and `μ` has no atom
there. -/
theorem measureReal_Ici_quantile_eq_alpha_of_atom_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hatom : μ {μ.quantile (1 - α)} = 0) :
    μ.real (Set.Ici (μ.quantile (1 - α))) = α :=
  le_antisymm (measureReal_Ici_quantile_le_alpha_of_atom_zero μ hα0 hatom)
    (alpha_le_measureReal_Ici_quantile μ hα1)

/-! #### Corollary 2: Upper Test (`Plus`) -/

/-- **Corollary 2 (`Plus`, unbiasedness under `convexFamily`)**: if `F ∈ convexFamily G`, then
$\alpha \le \mathbb{P}_F(T_{m,\ell,p}^{G+} \ge c_{\alpha,n}^+)$. -/
theorem prob_testStatConstrainedPlus_critVal_ge_alpha_of_convexFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hFG : F ∈ convexFamily G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα1 : α < 1) :
    α ≤ (sampleTestLawPlus F G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hq : α ≤ (sampleTestLawPlus G G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) := by
    rw [critValPlus_def]
    exact alpha_le_measureReal_Ici_quantile (sampleTestLawPlus G G m idx p n) hα1
  exact hq.trans (prob_testStatConstrainedPlus_critVal_ge hF hG
    (mem_convexFamily_iff.mp hFG) G m idx hj hp n α)

/-- **Corollary 2 (`Plus`, unbiasedness under `altPlusHypothesis`)**: if `altPlusHypothesis F G`,
then $\alpha \le \mathbb{P}_F(T_{m,\ell,p}^{G+} \ge c_{\alpha,n}^+)$. -/
theorem prob_testStatConstrainedPlus_critVal_ge_alpha_of_altPlus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altPlusHypothesis F G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα1 : α < 1) :
    α ≤ (sampleTestLawPlus F G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) :=
  prob_testStatConstrainedPlus_critVal_ge_alpha_of_convexFamily hF hG
    (mem_convexFamily_iff.mpr (altPlusHypothesis_iff.mp halt).1) m idx hj hp n hα1

/-- **Corollary 2 (`Plus`, unconditional strict-rejection size bound)**: if `F ∈ concaveFamily G`,
then $\mathbb{P}_F(T_{m,\ell,p}^{G+} > c_{\alpha,n}^+) \le \alpha$. -/
theorem prob_testStatConstrainedPlus_gt_critVal_le_alpha_of_concaveFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hGF : F ∈ concaveFamily G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α) :
    (sampleTestLawPlus F G m idx p n).real (Set.Ioi (critValPlus G m idx p n α)) ≤ α := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hq : (sampleTestLawPlus G G m idx p n).real (Set.Ioi (critValPlus G m idx p n α)) ≤ α := by
    rw [critValPlus_def]
    exact measureReal_Ioi_quantile_le_alpha (sampleTestLawPlus G G m idx p n) hα0
  exact (measureReal_Ioi_le_of_stochOrderLe
      (stochOrderLe_sampleTestLawPlus hG hF (mem_concaveFamily_iff.mp hGF) G m idx hj hp n)
      (critValPlus G m idx p n α)).trans hq

/-- **Corollary 2 (`Plus`, conditional non-strict size bound)**: if `F ∈ concaveFamily G` and the
null law has no atom at `critValPlus`, then
$\mathbb{P}_F(T_{m,\ell,p}^{G+} \ge c_{\alpha,n}^+) \le \alpha$. -/
theorem prob_testStatConstrainedPlus_critVal_le_alpha_of_concaveFamily_of_atom_zero
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) (hGF : F ∈ concaveFamily G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α)
    (hno_atom : sampleTestLawPlus G G m idx p n {critValPlus G m idx p n α} = 0) :
    (sampleTestLawPlus F G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) ≤ α := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hq : (sampleTestLawPlus G G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) ≤ α := by
    rw [critValPlus_def] at hno_atom ⊢
    exact measureReal_Ici_quantile_le_alpha_of_atom_zero
      (sampleTestLawPlus G G m idx p n) hα0 hno_atom
  exact (prob_testStatConstrainedPlus_critVal_ge hG hF (mem_concaveFamily_iff.mp hGF)
      G m idx hj hp n α).trans hq

/-- **Corollary 2 (`Plus`, conditional null equality)**: under `nullHypothesis F G`, if the null
law has no atom at `critValPlus`, then
$\mathbb{P}_F(T_{m,\ell,p}^{G+} \ge c_{\alpha,n}^+) = \alpha$. -/
theorem prob_testStatConstrainedPlus_critVal_eq_alpha_of_null_of_atom_zero
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hnull : nullHypothesis F G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hno_atom : sampleTestLawPlus G G m idx p n {critValPlus G m idx p n α} = 0) :
    (sampleTestLawPlus F G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) = α := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [sampleTestLawPlus_eq_of_nullHypothesis hnull m idx hj hp n]
  rw [critValPlus_def] at hno_atom ⊢
  exact measureReal_Ici_quantile_eq_alpha_of_atom_zero
    (sampleTestLawPlus G G m idx p n) hα0 hα1 hno_atom

/-- **Corollary 2 (`Plus`, unconditional null invariance)**: under `nullHypothesis F G`,
$\mathbb{P}_F(T_{m,\ell,p}^{G+} \ge c_{\alpha,n}^+) =
\mathbb{P}_G(T_{m,\ell,p}^{G+} \ge c_{\alpha,n}^+)$. -/
theorem prob_testStatConstrainedPlus_critVal_eq_of_null {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hnull : nullHypothesis F G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (α : ℝ) :
    (sampleTestLawPlus F G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) =
      (sampleTestLawPlus G G m idx p n).real (Set.Ici (critValPlus G m idx p n α)) := by
  rw [sampleTestLawPlus_eq_of_nullHypothesis hnull m idx hj hp n]

/-- Unconstrained Corollary 2 (`Plus`): unbiasedness under `F ∈ convexFamily G`. -/
theorem prob_testStatPlus_critVal_ge_alpha_of_convexFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hFG : F ∈ convexFamily G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα1 : α < 1) :
    α ≤ ((Measure.pi fun _ : Fin n ↦ F).map (testStatPlus G m p)).real
      (Set.Ici (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) := by
  rw [map_testStatPlus_eq_sampleTestLawPlus]
  exact prob_testStatConstrainedPlus_critVal_ge_alpha_of_convexFamily hF hG hFG m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα1

/-- Unconstrained Corollary 2 (`Plus`): unbiasedness under `altPlusHypothesis F G`. -/
theorem prob_testStatPlus_critVal_ge_alpha_of_altPlus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altPlusHypothesis F G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα1 : α < 1) :
    α ≤ ((Measure.pi fun _ : Fin n ↦ F).map (testStatPlus G m p)).real
      (Set.Ici (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) := by
  rw [map_testStatPlus_eq_sampleTestLawPlus]
  exact prob_testStatConstrainedPlus_critVal_ge_alpha_of_altPlus hF hG halt m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα1

/-- Unconstrained Corollary 2 (`Plus`): unconditional strict-rejection size bound under
`F ∈ concaveFamily G`. -/
theorem prob_testStatPlus_gt_critVal_le_alpha_of_concaveFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hGF : F ∈ concaveFamily G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α) :
    ((Measure.pi fun _ : Fin n ↦ F).map (testStatPlus G m p)).real
        (Set.Ioi (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) ≤ α := by
  rw [map_testStatPlus_eq_sampleTestLawPlus]
  exact prob_testStatConstrainedPlus_gt_critVal_le_alpha_of_concaveFamily hF hG hGF m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα0

/-- Unconstrained Corollary 2 (`Plus`): conditional non-strict size bound under
`F ∈ concaveFamily G` when the null law has no atom at the critical value. -/
theorem prob_testStatPlus_critVal_le_alpha_of_concaveFamily_of_atom_zero {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hGF : F ∈ concaveFamily G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α)
    (hno_atom : sampleTestLawPlus G G m (fun k : Fin m ↦ (k : ℕ) + 1) p n
      {critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α} = 0) :
    ((Measure.pi fun _ : Fin n ↦ F).map (testStatPlus G m p)).real
        (Set.Ici (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) ≤ α := by
  rw [map_testStatPlus_eq_sampleTestLawPlus]
  exact prob_testStatConstrainedPlus_critVal_le_alpha_of_concaveFamily_of_atom_zero hF hG hGF m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα0 hno_atom

/-- Unconstrained Corollary 2 (`Plus`): conditional null equality when the null law has no atom at
the critical value. -/
theorem prob_testStatPlus_critVal_eq_alpha_of_null_of_atom_zero {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hnull : nullHypothesis F G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hno_atom : sampleTestLawPlus G G m (fun k : Fin m ↦ (k : ℕ) + 1) p n
      {critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α} = 0) :
    ((Measure.pi fun _ : Fin n ↦ F).map (testStatPlus G m p)).real
        (Set.Ici (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) = α := by
  rw [map_testStatPlus_eq_sampleTestLawPlus]
  exact prob_testStatConstrainedPlus_critVal_eq_alpha_of_null_of_atom_zero hnull m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα0 hα1 hno_atom

/-- Unconstrained Corollary 2 (`Plus`): unconditional null invariance. -/
theorem prob_testStatPlus_critVal_eq_of_null {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hnull : nullHypothesis F G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (α : ℝ) :
    ((Measure.pi fun _ : Fin n ↦ F).map (testStatPlus G m p)).real
        (Set.Ici (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) =
      ((Measure.pi fun _ : Fin n ↦ G).map (testStatPlus G m p)).real
        (Set.Ici (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) := by
  rw [map_testStatPlus_eq_sampleTestLawPlus, map_testStatPlus_eq_sampleTestLawPlus]
  exact prob_testStatConstrainedPlus_critVal_eq_of_null hnull m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n α

/-! #### Corollary 2: Lower Test (`Minus`) -/

/-- **Corollary 2 (`Minus`, unbiasedness under `concaveFamily`)**: if `F ∈ concaveFamily G`, then
$\alpha \le \mathbb{P}_F(T_{m,\ell,p}^{G-} \ge c_{\alpha,n}^-)$. -/
theorem prob_testStatConstrainedMinus_critVal_ge_alpha_of_concaveFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hGF : F ∈ concaveFamily G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα1 : α < 1) :
    α ≤ (sampleTestLawMinus F G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hq :
      α ≤ (sampleTestLawMinus G G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) := by
    rw [critValMinus_def]
    exact alpha_le_measureReal_Ici_quantile (sampleTestLawMinus G G m idx p n) hα1
  exact hq.trans (prob_testStatConstrainedMinus_critVal_le hG hF
    (mem_concaveFamily_iff.mp hGF) G m idx hj hp n α)

/-- **Corollary 2 (`Minus`, unbiasedness under `altMinusHypothesis`)**: if
`altMinusHypothesis F G`, then $\alpha \le \mathbb{P}_F(T_{m,\ell,p}^{G-} \ge c_{\alpha,n}^-)$. -/
theorem prob_testStatConstrainedMinus_critVal_ge_alpha_of_altMinus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altMinusHypothesis F G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα1 : α < 1) :
    α ≤ (sampleTestLawMinus F G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) :=
  prob_testStatConstrainedMinus_critVal_ge_alpha_of_concaveFamily hF hG
    (mem_concaveFamily_iff.mpr (altMinusHypothesis_iff.mp halt).1) m idx hj hp n hα1

/-- **Corollary 2 (`Minus`, unconditional strict-rejection size bound)**: if `F ∈ convexFamily G`,
then $\mathbb{P}_F(T_{m,\ell,p}^{G-} > c_{\alpha,n}^-) \le \alpha$. -/
theorem prob_testStatConstrainedMinus_gt_critVal_le_alpha_of_convexFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hFG : F ∈ convexFamily G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α) :
    (sampleTestLawMinus F G m idx p n).real (Set.Ioi (critValMinus G m idx p n α)) ≤ α := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hq :
      (sampleTestLawMinus G G m idx p n).real (Set.Ioi (critValMinus G m idx p n α)) ≤ α := by
    rw [critValMinus_def]
    exact measureReal_Ioi_quantile_le_alpha (sampleTestLawMinus G G m idx p n) hα0
  exact (measureReal_Ioi_le_of_stochOrderLe
      (stochOrderLe_sampleTestLawMinus hF hG (mem_convexFamily_iff.mp hFG) G m idx hj hp n)
      (critValMinus G m idx p n α)).trans hq

/-- **Corollary 2 (`Minus`, conditional non-strict size bound)**: if `F ∈ convexFamily G` and the
null law has no atom at `critValMinus`, then
$\mathbb{P}_F(T_{m,\ell,p}^{G-} \ge c_{\alpha,n}^-) \le \alpha$. -/
theorem prob_testStatConstrainedMinus_critVal_le_alpha_of_convexFamily_of_atom_zero
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) (hFG : F ∈ convexFamily G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α)
    (hno_atom : sampleTestLawMinus G G m idx p n {critValMinus G m idx p n α} = 0) :
    (sampleTestLawMinus F G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) ≤ α := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hq :
      (sampleTestLawMinus G G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) ≤ α := by
    rw [critValMinus_def] at hno_atom ⊢
    exact measureReal_Ici_quantile_le_alpha_of_atom_zero
      (sampleTestLawMinus G G m idx p n) hα0 hno_atom
  exact (prob_testStatConstrainedMinus_critVal_le hF hG (mem_convexFamily_iff.mp hFG)
      G m idx hj hp n α).trans hq

/-- **Corollary 2 (`Minus`, conditional null equality)**: under `nullHypothesis F G`, if the null
law has no atom at `critValMinus`, then
$\mathbb{P}_F(T_{m,\ell,p}^{G-} \ge c_{\alpha,n}^-) = \alpha$. -/
theorem prob_testStatConstrainedMinus_critVal_eq_alpha_of_null_of_atom_zero
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hnull : nullHypothesis F G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hno_atom : sampleTestLawMinus G G m idx p n {critValMinus G m idx p n α} = 0) :
    (sampleTestLawMinus F G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) = α := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [sampleTestLawMinus_eq_of_nullHypothesis hnull m idx hj hp n]
  rw [critValMinus_def] at hno_atom ⊢
  exact measureReal_Ici_quantile_eq_alpha_of_atom_zero
    (sampleTestLawMinus G G m idx p n) hα0 hα1 hno_atom

/-- **Corollary 2 (`Minus`, unconditional null invariance)**: under `nullHypothesis F G`,
$\mathbb{P}_F(T_{m,\ell,p}^{G-} \ge c_{\alpha,n}^-) =
\mathbb{P}_G(T_{m,\ell,p}^{G-} \ge c_{\alpha,n}^-)$. -/
theorem prob_testStatConstrainedMinus_critVal_eq_of_null {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hnull : nullHypothesis F G)
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (α : ℝ) :
    (sampleTestLawMinus F G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) =
      (sampleTestLawMinus G G m idx p n).real (Set.Ici (critValMinus G m idx p n α)) := by
  rw [sampleTestLawMinus_eq_of_nullHypothesis hnull m idx hj hp n]

/-- Unconstrained Corollary 2 (`Minus`): unbiasedness under `F ∈ concaveFamily G`. -/
theorem prob_testStatMinus_critVal_ge_alpha_of_concaveFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hGF : F ∈ concaveFamily G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα1 : α < 1) :
    α ≤ ((Measure.pi fun _ : Fin n ↦ F).map (testStatMinus G m p)).real
      (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) := by
  rw [map_testStatMinus_eq_sampleTestLawMinus]
  exact prob_testStatConstrainedMinus_critVal_ge_alpha_of_concaveFamily hF hG hGF m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα1

/-- Unconstrained Corollary 2 (`Minus`): unbiasedness under `altMinusHypothesis F G`. -/
theorem prob_testStatMinus_critVal_ge_alpha_of_altMinus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altMinusHypothesis F G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα1 : α < 1) :
    α ≤ ((Measure.pi fun _ : Fin n ↦ F).map (testStatMinus G m p)).real
      (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) := by
  rw [map_testStatMinus_eq_sampleTestLawMinus]
  exact prob_testStatConstrainedMinus_critVal_ge_alpha_of_altMinus hF hG halt m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα1

/-- Unconstrained Corollary 2 (`Minus`): unconditional strict-rejection size bound under
`F ∈ convexFamily G`. -/
theorem prob_testStatMinus_gt_critVal_le_alpha_of_convexFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hFG : F ∈ convexFamily G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α) :
    ((Measure.pi fun _ : Fin n ↦ F).map (testStatMinus G m p)).real
        (Set.Ioi (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) ≤ α := by
  rw [map_testStatMinus_eq_sampleTestLawMinus]
  exact prob_testStatConstrainedMinus_gt_critVal_le_alpha_of_convexFamily hF hG hFG m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα0

/-- Unconstrained Corollary 2 (`Minus`): conditional non-strict size bound under
`F ∈ convexFamily G` when the null law has no atom at the critical value. -/
theorem prob_testStatMinus_critVal_le_alpha_of_convexFamily_of_atom_zero {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hFG : F ∈ convexFamily G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α)
    (hno_atom : sampleTestLawMinus G G m (fun k : Fin m ↦ (k : ℕ) + 1) p n
      {critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α} = 0) :
    ((Measure.pi fun _ : Fin n ↦ F).map (testStatMinus G m p)).real
        (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) ≤ α := by
  rw [map_testStatMinus_eq_sampleTestLawMinus]
  exact prob_testStatConstrainedMinus_critVal_le_alpha_of_convexFamily_of_atom_zero hF hG hFG m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα0 hno_atom

/-- Unconstrained Corollary 2 (`Minus`): conditional null equality when the null law has no atom
at the critical value. -/
theorem prob_testStatMinus_critVal_eq_alpha_of_null_of_atom_zero {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hnull : nullHypothesis F G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hno_atom : sampleTestLawMinus G G m (fun k : Fin m ↦ (k : ℕ) + 1) p n
      {critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α} = 0) :
    ((Measure.pi fun _ : Fin n ↦ F).map (testStatMinus G m p)).real
        (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) = α := by
  rw [map_testStatMinus_eq_sampleTestLawMinus]
  exact prob_testStatConstrainedMinus_critVal_eq_alpha_of_null_of_atom_zero hnull m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n hα0 hα1 hno_atom

/-- Unconstrained Corollary 2 (`Minus`): unconditional null invariance. -/
theorem prob_testStatMinus_critVal_eq_of_null {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hnull : nullHypothesis F G)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) (α : ℝ) :
    ((Measure.pi fun _ : Fin n ↦ F).map (testStatMinus G m p)).real
        (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) =
      ((Measure.pi fun _ : Fin n ↦ G).map (testStatMinus G m p)).real
        (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) := by
  rw [map_testStatMinus_eq_sampleTestLawMinus, map_testStatMinus_eq_sampleTestLawMinus]
  exact prob_testStatConstrainedMinus_critVal_eq_of_null hnull m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp n α

end Corollary2

end Papers.arxiv_2501_14075
