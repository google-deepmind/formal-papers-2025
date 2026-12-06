module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Dingle, Boumediene Hamzi, Marcus
   Hutter, Houman Owhadi, "Retrodicting Chaotic Systems: An Algorithmic Information Theory
   Approach", arXiv:2507.04780v2, https://arxiv.org/abs/2507.04780. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Problem Set-up: Survival-Function Prefix Codes and Density Posteriors

Formalization of the prefix-free rank code constructions (uniform, harmonic, and logarithmic
survival functions) and unnormalized density posterior coding with ceiling rounding bounds from
Section II Comments 1 and 2 of Kamal Dingle, Boumediene Hamzi, Marcus Hutter, and Houman Owhadi,
*Retrodicting Chaotic Systems: An Algorithmic Information Theory Approach*, `arXiv:2507.04780v2`
(`main_PhysD_revision.tex`).

## Main declarations

* Survival-function prefix codes (Comment 1):
  `Papers.arxiv_2507_04780.survivalProb`,
  `Papers.arxiv_2507_04780.survivalCodeLength`,
  `Papers.arxiv_2507_04780.sum_survivalProb_Icc`,
  `Papers.arxiv_2507_04780.sum_survivalProb_Icc_eq_one_iff`,
  `Papers.arxiv_2507_04780.sum_pow_ceil_survivalCodeLength_le_one`,
  `Papers.arxiv_2507_04780.exists_isPrefixFreeCode_survivalCodeLength`,
  `Papers.arxiv_2507_04780.uniformSurv`,
  `Papers.arxiv_2507_04780.survivalCodeLength_uniformSurv`,
  `Papers.arxiv_2507_04780.harmonicSurv`,
  `Papers.arxiv_2507_04780.survivalCodeLength_harmonicSurv`,
  `Papers.arxiv_2507_04780.two_mul_logb_lt_survivalCodeLength_harmonicSurv`,
  `Papers.arxiv_2507_04780.tendsto_survivalCodeLength_harmonicSurv_div_logb`,
  `Papers.arxiv_2507_04780.logSurvAux`,
  `Papers.arxiv_2507_04780.logSurv`,
  `Papers.arxiv_2507_04780.survivalCodeLength_logSurv_lt`,
  `Papers.arxiv_2507_04780.le_survivalCodeLength_logSurv`,
  `Papers.arxiv_2507_04780.tendsto_survivalCodeLength_logSurv_div_logb`.
* Unnormalized density posterior and ceiling rounding bounds (Comment 2):
  `Papers.arxiv_2507_04780.densityPosterior`,
  `Papers.arxiv_2507_04780.densityCodeLength`,
  `Papers.arxiv_2507_04780.sum_densityPosterior_eq_one`,
  `Papers.arxiv_2507_04780.densityCodeLength_lt_logb_card_iff`,
  `Papers.arxiv_2507_04780.sum_pow_ceil_logb_inv_le_sum`,
  `Papers.arxiv_2507_04780.ceil_logb_inv_lt_add_one`,
  `Papers.arxiv_2507_04780.exists_isPrefixFreeCode_densityCodeLength`,
  `Papers.arxiv_2507_04780.exists_isPrefixFreeCode_joint_ceil_bounds`.

## Source correspondence

In `main_PhysD_revision.tex` (`arXiv:2507.04780v2`, Section II):
* Comment 1 (lines 216–238): survival-function probability assignment
  $Q(r) = \bar{F}(r-1) - \bar{F}(r)$, completeness characterization, prefix-free binary code
  existence via Kraft's inequality, uniform CDF $\bar{F}(r) = 1 - r/m$, harmonic survival
  $\bar{F}(r) = 1/(r+1)$ (factor-2 overhead), and normalized logarithmic survival
  $\bar{F}(r) = h(r)/h(0)$ with non-asymptotic bounds and asymptotic factor-1 optimality.
* Comment 2 (lines 242–253): posterior $p_x = \rho(x)/\sum_{z \in \mathcal{X}_0} \rho(z)$ from a
  positive density $\rho$, comparison $\log_2 p_{x_0}^{-1} < \log_2 m \iff 1/m < p_{x_0}$,
  ceiling Kraft inequality with $< 1$ bit rounding loss, and joint block encoding overhead $< 1/N$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04780

noncomputable section

open InformationTheory
open scoped BigOperators

section SurvivalPrefixCodes

/-- Probability mass `Q(r) = \bar{F}(r - 1) - \bar{F}(r)` induced by a survival function
`surv : ℕ → ℝ` at rank `r`. -/
@[nolint defsWithUnderscore] def survivalProb (surv : ℕ → ℝ) (r : ℕ) : ℝ := surv (r - 1) - surv r

/-- Definitional unfolding of `survivalProb`. -/
lemma survivalProb_def (surv : ℕ → ℝ) (r : ℕ) :
    survivalProb surv r = surv (r - 1) - surv r := by rfl

/-- Ideal Shannon code length `log₂ (Q(r)⁻¹)` induced by a survival function `surv` at rank `r`. -/
@[nolint defsWithUnderscore] def survivalCodeLength (surv : ℕ → ℝ) (r : ℕ) : ℝ :=
  Real.logb 2 (survivalProb surv r)⁻¹

/-- Definitional unfolding of `survivalCodeLength`. -/
lemma survivalCodeLength_def (surv : ℕ → ℝ) (r : ℕ) :
    survivalCodeLength surv r = Real.logb 2 (survivalProb surv r)⁻¹ := by rfl

/-- Telescoping sum of `survivalProb surv` over `Finset.Icc 1 m`. -/
theorem sum_survivalProb_Icc (surv : ℕ → ℝ) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, survivalProb surv r = surv 0 - surv m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, survivalProb_def, Nat.add_sub_cancel]
    ring

/-- If `surv 0 ≤ 1` and `0 ≤ surv m`, the total mass over `Finset.Icc 1 m` is at most `1`. -/
theorem sum_survivalProb_Icc_le_one {surv : ℕ → ℝ} {m : ℕ} (h0 : surv 0 ≤ 1) (hm : 0 ≤ surv m) :
    ∑ r ∈ Finset.Icc 1 m, survivalProb surv r ≤ 1 := by
  rw [sum_survivalProb_Icc]; linarith

/-- Under `surv 0 ≤ 1` and `0 ≤ surv m`, the survival code is complete (`∑ Q(r) = 1`) if and
only if `surv 0 = 1` and `surv m = 0`. -/
theorem sum_survivalProb_Icc_eq_one_iff {surv : ℕ → ℝ} {m : ℕ} (h0 : surv 0 ≤ 1)
    (hm : 0 ≤ surv m) :
    ∑ r ∈ Finset.Icc 1 m, survivalProb surv r = 1 ↔ surv 0 = 1 ∧ surv m = 0 := by
  rw [sum_survivalProb_Icc]
  constructor
  · intro h; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; linarith

private lemma two_inv_pow_ceil_logb_inv_le {q : ℝ} (hq : 0 < q) :
    (2 : ℝ)⁻¹ ^ ⌈Real.logb 2 q⁻¹⌉₊ ≤ q := by
  have hceil : -Real.logb 2 q ≤ (⌈Real.logb 2 q⁻¹⌉₊ : ℝ) := by
    rw [← Real.logb_inv]
    exact Nat.le_ceil _
  have hneg : -(⌈Real.logb 2 q⁻¹⌉₊ : ℝ) ≤ Real.logb 2 q := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hneg
  rw [Real.rpow_logb (by norm_num) (by norm_num) hq,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow] at hpow
  exact hpow

/-- Ceiling codeword lengths `⌈survivalCodeLength surv r⌉₊` satisfy Kraft's inequality whenever
`surv 0 ≤ 1`, `0 ≤ surv m`, and `0 < survivalProb surv r` on `Finset.Icc 1 m`. -/
theorem sum_pow_ceil_survivalCodeLength_le_one {surv : ℕ → ℝ} {m : ℕ} (h0 : surv 0 ≤ 1)
    (hm : 0 ≤ surv m) (hpos : ∀ r ∈ Finset.Icc 1 m, 0 < survivalProb surv r) :
    ∑ r ∈ Finset.Icc 1 m, (2 : ℝ)⁻¹ ^ ⌈survivalCodeLength surv r⌉₊ ≤ 1 := by
  refine (Finset.sum_le_sum fun r hr ↦ ?_).trans (sum_survivalProb_Icc_le_one h0 hm)
  rw [survivalCodeLength_def]
  exact two_inv_pow_ceil_logb_inv_le (hpos r hr)

/-- Any survival function on `Finset.Icc 1 m` with `surv 0 ≤ 1`, `0 ≤ surv m`, and positive
probabilities `0 < survivalProb surv r` admits an injective prefix-free binary code whose codeword
lengths equal `⌈survivalCodeLength surv r⌉₊` and incur `< 1` bit of ceiling rounding overhead. -/
theorem exists_isPrefixFreeCode_survivalCodeLength {surv : ℕ → ℝ} {m : ℕ}
    (h0 : surv 0 ≤ 1) (hm : 0 ≤ surv m)
    (hpos : ∀ r ∈ Finset.Icc 1 m, 0 < survivalProb surv r) :
    ∃ c : ↥(Finset.Icc 1 m) → List Bool, IsPrefixFreeCode c ∧
      ∀ r : ↥(Finset.Icc 1 m),
        (c r).length = ⌈survivalCodeLength surv r.1⌉₊ ∧
          ((c r).length : ℝ) < survivalCodeLength surv r.1 + 1 := by
  have hsum_le : ∑ r ∈ Finset.Icc 1 m, survivalProb surv r ≤ 1 :=
    sum_survivalProb_Icc_le_one h0 hm
  have hle_one : ∀ r ∈ Finset.Icc 1 m, survivalProb surv r ≤ 1 := fun r hr ↦
    (Finset.single_le_sum (fun s hs ↦ (hpos s hs).le) hr).trans hsum_le
  have hKraft : ∑ r : ↥(Finset.Icc 1 m),
      (1 / (Fintype.card Bool : ℝ)) ^ ⌈survivalCodeLength surv r.1⌉₊ ≤ 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat, one_div,
      Finset.sum_coe_sort (Finset.Icc 1 m) (fun r ↦ (2 : ℝ)⁻¹ ^ ⌈survivalCodeLength surv r⌉₊)]
    exact sum_pow_ceil_survivalCodeLength_le_one h0 hm hpos
  obtain ⟨c, hpf, hlen⟩ :=
    exists_isPrefixFreeCode_of_sum_le_one (fun r : ↥(Finset.Icc 1 m) ↦
      ⌈survivalCodeLength surv r.1⌉₊) hKraft
  refine ⟨c, hpf, fun r ↦ ⟨hlen r, ?_⟩⟩
  rw [hlen r, survivalCodeLength_def]
  have hnn : 0 ≤ Real.logb 2 (survivalProb surv r.1)⁻¹ :=
    Real.logb_nonneg (by norm_num) ((one_le_inv₀ (hpos r.1 r.2)).mpr (hle_one r.1 r.2))
  exact Nat.ceil_lt_add_one hnn

/-- For `2 ≤ m`, the survival-function binary prefix code is also uniquely decodable and assigns
nonempty codewords to every rank `r ∈ Finset.Icc 1 m`. -/
theorem exists_isPrefixFreeCode_and_isUniquelyDecodableCode_survivalCodeLength {surv : ℕ → ℝ}
    {m : ℕ} (hm2 : 2 ≤ m) (h0 : surv 0 ≤ 1) (hm : 0 ≤ surv m)
    (hpos : ∀ r ∈ Finset.Icc 1 m, 0 < survivalProb surv r) :
    ∃ c : ↥(Finset.Icc 1 m) → List Bool, IsPrefixFreeCode c ∧ IsUniquelyDecodableCode c ∧
      (∀ r : ↥(Finset.Icc 1 m), c r ≠ []) ∧
      ∀ r : ↥(Finset.Icc 1 m),
        (c r).length = ⌈survivalCodeLength surv r.1⌉₊ ∧
          ((c r).length : ℝ) < survivalCodeLength surv r.1 + 1 := by
  have _ : Nontrivial ↥(Finset.Icc 1 m) := ⟨⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩,
    ⟨2, Finset.mem_Icc.mpr ⟨by omega, hm2⟩⟩, by simp⟩⟩
  obtain ⟨c, hpf, hlen⟩ := exists_isPrefixFreeCode_survivalCodeLength h0 hm hpos
  exact ⟨c, hpf, hpf.isUniquelyDecodableCode, hpf.ne_nil, hlen⟩

/-- Uniform survival function `1 - r / m` corresponding to the uniform CDF `F(r) = r / m`. -/
@[nolint defsWithUnderscore] def uniformSurv (m r : ℕ) : ℝ := 1 - (r : ℝ) / (m : ℝ)

/-- Definitional unfolding of `uniformSurv`. -/
lemma uniformSurv_def (m r : ℕ) : uniformSurv m r = 1 - (r : ℝ) / (m : ℝ) := by rfl

/-- `uniformSurv m 0 = 1`. -/
@[simp] lemma uniformSurv_zero (m : ℕ) : uniformSurv m 0 = 1 := by
  simp [uniformSurv_def]

/-- For `1 ≤ m`, `uniformSurv m m = 0`. -/
lemma uniformSurv_self {m : ℕ} (hm : 1 ≤ m) : uniformSurv m m = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [uniformSurv_def, div_self hm_ne]

/-- For `1 ≤ m` and `r ∈ Finset.Icc 1 m`, `survivalProb (uniformSurv m) r = 1 / m`. -/
lemma survivalProb_uniformSurv {m r : ℕ} (hm : 1 ≤ m) (hr : r ∈ Finset.Icc 1 m) :
    survivalProb (uniformSurv m) r = 1 / (m : ℝ) := by
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [survivalProb_def, uniformSurv_def, uniformSurv_def, Nat.cast_sub hr1, Nat.cast_one]
  field_simp [hm_ne]; ring

/-- For `1 ≤ m`, the uniform survival code is complete: its probabilities sum to `1`. -/
theorem sum_survivalProb_uniformSurv_Icc {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Icc 1 m, survivalProb (uniformSurv m) r = 1 := by
  rw [sum_survivalProb_Icc, uniformSurv_zero, uniformSurv_self hm, sub_zero]

/-- For `1 ≤ m` and `r ∈ Finset.Icc 1 m`, `survivalCodeLength (uniformSurv m) r = log₂ m`. -/
theorem survivalCodeLength_uniformSurv {m r : ℕ} (hm : 1 ≤ m) (hr : r ∈ Finset.Icc 1 m) :
    survivalCodeLength (uniformSurv m) r = Real.logb 2 m := by
  rw [survivalCodeLength_def, survivalProb_uniformSurv hm hr, one_div, inv_inv]

/-- Harmonic survival function `1 / (r + 1)`. -/
@[nolint defsWithUnderscore] def harmonicSurv (r : ℕ) : ℝ := 1 / ((r : ℝ) + 1)

/-- Definitional unfolding of `harmonicSurv`. -/
lemma harmonicSurv_def (r : ℕ) : harmonicSurv r = 1 / ((r : ℝ) + 1) := by rfl

/-- `harmonicSurv 0 = 1`. -/
@[simp] lemma harmonicSurv_zero : harmonicSurv 0 = 1 := by simp [harmonicSurv_def]

/-- `harmonicSurv r` is strictly positive for all `r : ℕ`. -/
lemma harmonicSurv_pos (r : ℕ) : 0 < harmonicSurv r := by
  rw [harmonicSurv_def]; positivity

/-- For `1 ≤ r`, `survivalProb harmonicSurv r = 1 / (r * (r + 1))`. -/
lemma survivalProb_harmonicSurv {r : ℕ} (hr : 1 ≤ r) :
    survivalProb harmonicSurv r = 1 / ((r : ℝ) * ((r : ℝ) + 1)) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [survivalProb_def, harmonicSurv_def, harmonicSurv_def, Nat.cast_sub hr, Nat.cast_one]
  field_simp [hr_pos.ne']; ring

/-- For `1 ≤ r`, `0 < survivalProb harmonicSurv r`. -/
lemma survivalProb_harmonicSurv_pos {r : ℕ} (hr : 1 ≤ r) : 0 < survivalProb harmonicSurv r := by
  rw [survivalProb_harmonicSurv hr]
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  positivity

/-- For `1 ≤ r`, `survivalCodeLength harmonicSurv r = log₂ (r * (r + 1))`. -/
theorem survivalCodeLength_harmonicSurv {r : ℕ} (hr : 1 ≤ r) :
    survivalCodeLength harmonicSurv r = Real.logb 2 ((r : ℝ) * ((r : ℝ) + 1)) := by
  rw [survivalCodeLength_def, survivalProb_harmonicSurv hr, one_div, inv_inv]

/-- For `1 ≤ r`, `survivalCodeLength harmonicSurv r = log₂ r + log₂ (r + 1)`. -/
theorem survivalCodeLength_harmonicSurv_eq_add {r : ℕ} (hr : 1 ≤ r) :
    survivalCodeLength harmonicSurv r = Real.logb 2 r + Real.logb 2 ((r : ℝ) + 1) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [survivalCodeLength_harmonicSurv hr, Real.logb_mul hr_ne hr1_ne]

/-- For `1 ≤ r`, the harmonic code length strictly exceeds twice the plain rank code length
`2 * log₂ r`. -/
theorem two_mul_logb_lt_survivalCodeLength_harmonicSurv {r : ℕ} (hr : 1 ≤ r) :
    2 * Real.logb 2 r < survivalCodeLength harmonicSurv r := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hlt : Real.logb 2 r < Real.logb 2 ((r : ℝ) + 1) :=
    Real.logb_lt_logb (by norm_num) hr_pos (by linarith)
  rw [survivalCodeLength_harmonicSurv_eq_add hr]; linarith

private lemma tendsto_log_nat_add_div_log_nat (c : ℝ) :
    Filter.Tendsto (fun r : ℕ ↦ Real.log ((r : ℝ) + c) / Real.log r)
      Filter.atTop (nhds 1) := by
  have hdiv_zero : Filter.Tendsto (fun r : ℕ ↦ c / (r : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have harg_one : Filter.Tendsto (fun r : ℕ ↦ 1 + c / (r : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hdiv_zero
  have hlog_arg : Filter.Tendsto (fun r : ℕ ↦ Real.log (1 + c / (r : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp harg_one
  have hlog_nat : Filter.Tendsto (fun r : ℕ ↦ Real.log (r : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrem_zero : Filter.Tendsto (fun r : ℕ ↦ Real.log (1 + c / (r : ℝ)) / Real.log r)
      Filter.atTop (nhds 0) :=
    hlog_arg.div_atTop hlog_nat
  have hev : ∀ᶠ r : ℕ in Filter.atTop,
      1 + Real.log (1 + c / (r : ℝ)) / Real.log r = Real.log ((r : ℝ) + c) / Real.log r := by
    have hgt : ∀ᶠ r : ℕ in Filter.atTop, max 1 (-c) < (r : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (max 1 (-c))
    filter_upwards [hgt] with r hr
    have hr1 : (1 : ℝ) < r := (le_max_left 1 (-c)).trans_lt hr
    have hrc : 0 < (r : ℝ) + c := by linarith [(le_max_right 1 (-c)).trans_lt hr]
    have hr_pos : (0 : ℝ) < r := by linarith
    have hmul : (r : ℝ) + c = (r : ℝ) * (1 + c / (r : ℝ)) := by field_simp [hr_pos.ne']
    have harg_pos : 0 < 1 + c / (r : ℝ) := by
      have : 0 < (r : ℝ) * (1 + c / (r : ℝ)) := hmul ▸ hrc
      exact pos_of_mul_pos_right this hr_pos.le
    have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hr1).ne'
    rw [hmul, Real.log_mul hr_pos.ne' harg_pos.ne', add_div, div_self hlogr_ne]
  simpa using (tendsto_const_nhds.add hrem_zero).congr' hev

private lemma tendsto_logb_nat_add_div_logb_nat (c : ℝ) :
    Filter.Tendsto (fun r : ℕ ↦ Real.logb 2 ((r : ℝ) + c) / Real.logb 2 r)
      Filter.atTop (nhds 1) := by
  refine (tendsto_log_nat_add_div_log_nat c).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with r _
  have h2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Real.logb]; field_simp [h2_ne]

private lemma tendsto_logb_log_nat_add_div_logb_nat (c : ℝ) :
    Filter.Tendsto (fun r : ℕ ↦ Real.logb 2 (Real.log ((r : ℝ) + c)) / Real.logb 2 r)
      Filter.atTop (nhds 0) := by
  have hlog_add : Filter.Tendsto (fun r : ℕ ↦ Real.log ((r : ℝ) + c))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Filter.Tendsto
      (fun r : ℕ ↦ Real.log (Real.log ((r : ℝ) + c)) / Real.log ((r : ℝ) + c))
      Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_add
  have hprod : Filter.Tendsto
      (fun r : ℕ ↦ (Real.log (Real.log ((r : ℝ) + c)) / Real.log ((r : ℝ) + c)) *
        (Real.log ((r : ℝ) + c) / Real.log r))
      Filter.atTop (nhds 0) := by
    simpa using h1.mul (tendsto_log_nat_add_div_log_nat c)
  refine hprod.congr' ?_
  filter_upwards [hlog_add.eventually_gt_atTop 0] with r hpos
  have h2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Real.logb]; field_simp [h2_ne, hpos.ne']

/-- Asymptotic factor-2 overhead of the harmonic survival code:
`survivalCodeLength harmonicSurv r / Real.logb 2 r → 2` as `r → ∞`. -/
theorem tendsto_survivalCodeLength_harmonicSurv_div_logb :
    Filter.Tendsto (fun r : ℕ ↦ survivalCodeLength harmonicSurv r / Real.logb 2 r)
      Filter.atTop (nhds 2) := by
  have hsum : Filter.Tendsto (fun r : ℕ ↦ (1 : ℝ) + Real.logb 2 ((r : ℝ) + 1) / Real.logb 2 r)
      Filter.atTop (nhds 2) := by
    simpa [one_add_one_eq_two] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_logb_nat_add_div_logb_nat 1)
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with r hr
  have hr1 : 1 ≤ r := by omega
  have hlogr_ne : Real.logb 2 r ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < r))).ne'
  rw [survivalCodeLength_harmonicSurv_eq_add hr1, add_div, div_self hlogr_ne]

/-- Auxiliary unnormalized logarithmic survival function
`h(r) = (log (r + a))⁻¹ - (log (m + a))⁻¹`. -/
@[nolint defsWithUnderscore] def logSurvAux (m : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  (Real.log ((r : ℝ) + a))⁻¹ - (Real.log ((m : ℝ) + a))⁻¹

/-- Definitional unfolding of `logSurvAux`. -/
lemma logSurvAux_def (m : ℕ) (a : ℝ) (r : ℕ) :
    logSurvAux m a r = (Real.log ((r : ℝ) + a))⁻¹ - (Real.log ((m : ℝ) + a))⁻¹ := by rfl

/-- Normalized logarithmic survival function `logSurv m a r = h(r) / h(0)`. -/
@[nolint defsWithUnderscore] def logSurv (m : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  logSurvAux m a r / logSurvAux m a 0

/-- Definitional unfolding of `logSurv`. -/
lemma logSurv_def (m : ℕ) (a : ℝ) (r : ℕ) :
    logSurv m a r = logSurvAux m a r / logSurvAux m a 0 := by rfl

/-- At `r = m`, `logSurvAux m a m = 0`. -/
@[simp] lemma logSurvAux_self (m : ℕ) (a : ℝ) : logSurvAux m a m = 0 := by
  simp [logSurvAux_def]

/-- At `r = m`, `logSurv m a m = 0`. -/
@[simp] lemma logSurv_self (m : ℕ) (a : ℝ) : logSurv m a m = 0 := by
  simp [logSurv_def]

/-- For `1 ≤ m` and `1 < a`, `0 < logSurvAux m a 0`. -/
lemma logSurvAux_zero_pos {m : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 1 < a) : 0 < logSurvAux m a 0 := by
  rw [logSurvAux_def, Nat.cast_zero, zero_add]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hlog_a : 0 < Real.log a := Real.log_pos ha
  have hlog_lt : Real.log a < Real.log ((m : ℝ) + a) := Real.log_lt_log ha_pos (by linarith)
  exact sub_pos.mpr ((inv_lt_inv₀ (hlog_a.trans hlog_lt) hlog_a).mpr hlog_lt)

/-- For `1 ≤ m` and `1 < a`, `logSurvAux m a 0 < (Real.log a)⁻¹`. -/
lemma logSurvAux_zero_lt_inv_log {m : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 1 < a) :
    logSurvAux m a 0 < (Real.log a)⁻¹ := by
  rw [logSurvAux_def, Nat.cast_zero, zero_add]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog_ma : 0 < Real.log ((m : ℝ) + a) := Real.log_pos (by linarith)
  linarith [inv_pos.mpr hlog_ma]

/-- Monotonicity in `m` of `logSurvAux m a 0`: for `1 ≤ m` and `1 < a`,
`logSurvAux 1 a 0 ≤ logSurvAux m a 0`. -/
lemma logSurvAux_one_le {m : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 1 < a) :
    logSurvAux 1 a 0 ≤ logSurvAux m a 0 := by
  rw [logSurvAux_def, logSurvAux_def, Nat.cast_zero, Nat.cast_one, zero_add]
  have h1a : 1 < 1 + a := by linarith
  have hlog1 : 0 < Real.log (1 + a) := Real.log_pos h1a
  have hle : (1 : ℝ) + a ≤ (m : ℝ) + a := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hlog_le : Real.log (1 + a) ≤ Real.log ((m : ℝ) + a) :=
    Real.log_le_log (by linarith) hle
  have hinv_le : (Real.log ((m : ℝ) + a))⁻¹ ≤ (Real.log (1 + a))⁻¹ :=
    (inv_le_inv₀ (hlog1.trans_le hlog_le) hlog1).mpr hlog_le
  linarith

/-- For `1 ≤ m` and `1 < a`, `logSurv m a 0 = 1`. -/
lemma logSurv_zero {m : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 1 < a) : logSurv m a 0 = 1 := by
  rw [logSurv_def, div_self (logSurvAux_zero_pos hm ha).ne']

/-- For `1 ≤ m` and `1 < a`, the normalized logarithmic survival code is complete:
`∑ r ∈ Finset.Icc 1 m, survivalProb (logSurv m a) r = 1`. -/
theorem sum_survivalProb_logSurv_Icc {m : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 1 < a) :
    ∑ r ∈ Finset.Icc 1 m, survivalProb (logSurv m a) r = 1 := by
  rw [sum_survivalProb_Icc, logSurv_zero hm ha, logSurv_self, sub_zero]

private lemma survivalProb_logSurv_eq {m r : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 1 < a) (hr : 1 ≤ r) :
    survivalProb (logSurv m a) r =
      (Real.log ((r : ℝ) + a) - Real.log ((r : ℝ) - 1 + a)) /
        (Real.log ((r : ℝ) - 1 + a) * Real.log ((r : ℝ) + a) * logSurvAux m a 0) := by
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu_gt1 : 1 < (r : ℝ) - 1 + a := by linarith
  have hv_gt1 : 1 < (r : ℝ) + a := by linarith
  have hlu_pos : 0 < Real.log ((r : ℝ) - 1 + a) := Real.log_pos hu_gt1
  have hlv_pos : 0 < Real.log ((r : ℝ) + a) := Real.log_pos hv_gt1
  have h0_pos : 0 < logSurvAux m a 0 := logSurvAux_zero_pos hm ha
  rw [survivalProb_def, logSurv_def, logSurv_def, ← sub_div, logSurvAux_def, logSurvAux_def,
    Nat.cast_sub hr, Nat.cast_one]
  field_simp [hlu_pos.ne', hlv_pos.ne', h0_pos.ne']
  ring

/-- For `1 ≤ m`, `1 < a`, and `1 ≤ r`, `0 < survivalProb (logSurv m a) r`. -/
lemma survivalProb_logSurv_pos {m r : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 1 < a) (hr : 1 ≤ r) :
    0 < survivalProb (logSurv m a) r := by
  rw [survivalProb_logSurv_eq hm ha hr]
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu_gt1 : 1 < (r : ℝ) - 1 + a := by linarith
  have hu_pos : 0 < (r : ℝ) - 1 + a := lt_trans zero_lt_one hu_gt1
  have hlu_pos : 0 < Real.log ((r : ℝ) - 1 + a) := Real.log_pos hu_gt1
  have hlv_pos : 0 < Real.log ((r : ℝ) + a) := Real.log_pos (by linarith)
  have h0_pos : 0 < logSurvAux m a 0 := logSurvAux_zero_pos hm ha
  have hlog_lt : Real.log ((r : ℝ) - 1 + a) < Real.log ((r : ℝ) + a) :=
    Real.log_lt_log hu_pos (by linarith)
  exact div_pos (sub_pos.mpr hlog_lt) (mul_pos (mul_pos hlu_pos hlv_pos) h0_pos)

/-- Non-asymptotic upper bound on the logarithmic survival code length: for `1 ≤ m`, `1 < a`, and
`1 ≤ r`, `survivalCodeLength (logSurv m a) r < log₂(r + a) + 2 log₂(log(r + a)) - log₂(log a)`. -/
theorem survivalCodeLength_logSurv_lt {m r : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 1 < a)
    (hr : 1 ≤ r) :
    survivalCodeLength (logSurv m a) r <
      Real.logb 2 ((r : ℝ) + a) + 2 * Real.logb 2 (Real.log ((r : ℝ) + a)) -
        Real.logb 2 (Real.log a) := by
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set u : ℝ := (r : ℝ) - 1 + a
  set v : ℝ := (r : ℝ) + a
  have hu_gt1 : 1 < u := by dsimp only [u]; linarith
  have hv_gt1 : 1 < v := by dsimp only [v]; linarith
  have huv : u < v := by dsimp only [u, v]; linarith
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt1
  have hv_pos : 0 < v := lt_trans zero_lt_one hv_gt1
  have hla_pos : 0 < Real.log a := Real.log_pos ha
  have hlu_pos : 0 < Real.log u := Real.log_pos hu_gt1
  have hlv_pos : 0 < Real.log v := Real.log_pos hv_gt1
  have hlu_lt : Real.log u < Real.log v := Real.log_lt_log hu_pos huv
  have h0_pos : 0 < logSurvAux m a 0 := logSurvAux_zero_pos hm ha
  have h0_lt : logSurvAux m a 0 < (Real.log a)⁻¹ := logSurvAux_zero_lt_inv_log hm ha
  have hdiff_gt : 1 / v < Real.log v - Real.log u := by
    have hne : u / v ≠ 1 := ((div_lt_one hv_pos).mpr huv).ne
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hu_pos hv_pos) hne
    rw [Real.log_div hu_pos.ne' hv_pos.ne'] at hlog
    have hid : u / v - 1 = -(1 / v) := by
      dsimp only [u, v]; field_simp [hv_pos.ne']; ring
    linarith
  have hprob_pos : 0 < survivalProb (logSurv m a) r := survivalProb_logSurv_pos hm ha hr
  have hnum_lt : Real.log u * Real.log v * logSurvAux m a 0 <
      Real.log v * Real.log v * (Real.log a)⁻¹ :=
    mul_lt_mul' (mul_lt_mul_of_pos_right hlu_lt hlv_pos).le h0_lt
      h0_pos.le (mul_pos hlv_pos hlv_pos)
  have hinv_lt : (survivalProb (logSurv m a) r)⁻¹ < v * (Real.log v) ^ 2 / Real.log a := by
    rw [survivalProb_logSurv_eq hm ha hr, inv_div]
    have hstep1 : (Real.log u * Real.log v * logSurvAux m a 0) / (Real.log v - Real.log u) <
        (Real.log v * Real.log v * (Real.log a)⁻¹) / (Real.log v - Real.log u) :=
      div_lt_div_of_pos_right hnum_lt (sub_pos.mpr hlu_lt)
    have hstep2 : (Real.log v * Real.log v * (Real.log a)⁻¹) / (Real.log v - Real.log u) <
        (Real.log v * Real.log v * (Real.log a)⁻¹) / (1 / v) :=
      div_lt_div_of_pos_left (mul_pos (mul_pos hlv_pos hlv_pos) (inv_pos.mpr hla_pos))
        (one_div_pos.mpr hv_pos) hdiff_gt
    have hrhs : (Real.log v * Real.log v * (Real.log a)⁻¹) / (1 / v) =
        v * (Real.log v) ^ 2 / Real.log a := by
      field_simp [hv_pos.ne', hla_pos.ne']
    exact (hstep1.trans hstep2).trans_eq hrhs
  have hlogb_lt : Real.logb 2 (survivalProb (logSurv m a) r)⁻¹ <
      Real.logb 2 (v * (Real.log v) ^ 2 / Real.log a) :=
    Real.logb_lt_logb (by norm_num) (inv_pos.mpr hprob_pos) hinv_lt
  rw [Real.logb_div (mul_pos hv_pos (pow_pos hlv_pos 2)).ne' hla_pos.ne',
    Real.logb_mul hv_pos.ne' (pow_pos hlv_pos 2).ne', Real.logb_pow, Nat.cast_ofNat] at hlogb_lt
  simpa [survivalCodeLength_def] using hlogb_lt

/-- Non-asymptotic lower bound on the logarithmic survival code length: for `1 ≤ m`, `1 < a`, and
`1 ≤ r`, `log₂(r - 1 + a) + 2 log₂(log(r - 1 + a)) + log₂(logSurvAux m a 0) ≤ survivalCodeLength
(logSurv m a) r`. -/
theorem le_survivalCodeLength_logSurv {m r : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 1 < a)
    (hr : 1 ≤ r) :
    Real.logb 2 ((r : ℝ) - 1 + a) + 2 * Real.logb 2 (Real.log ((r : ℝ) - 1 + a)) +
        Real.logb 2 (logSurvAux m a 0) ≤
      survivalCodeLength (logSurv m a) r := by
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set u : ℝ := (r : ℝ) - 1 + a
  set v : ℝ := (r : ℝ) + a
  have hu_gt1 : 1 < u := by dsimp only [u]; linarith
  have hv_gt1 : 1 < v := by dsimp only [v]; linarith
  have huv : u < v := by dsimp only [u, v]; linarith
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt1
  have hv_pos : 0 < v := lt_trans zero_lt_one hv_gt1
  have hlu_pos : 0 < Real.log u := Real.log_pos hu_gt1
  have hlv_pos : 0 < Real.log v := Real.log_pos hv_gt1
  have hlu_lt : Real.log u < Real.log v := Real.log_lt_log hu_pos huv
  have h0_pos : 0 < logSurvAux m a 0 := logSurvAux_zero_pos hm ha
  have hdiff_lt : Real.log v - Real.log u ≤ 1 / u := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hlog
    have hid : v / u - 1 = 1 / u := by
      dsimp only [u, v]; field_simp [hu_pos.ne']; ring
    linarith
  have hle_inv : u * (Real.log u) ^ 2 * logSurvAux m a 0 ≤ (survivalProb (logSurv m a) r)⁻¹ := by
    rw [survivalProb_logSurv_eq hm ha hr, inv_div]
    have hnum_le : Real.log u * Real.log u * logSurvAux m a 0 ≤
        Real.log u * Real.log v * logSurvAux m a 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlu_lt.le hlu_pos.le) h0_pos.le
    have hstep1 : (Real.log u * Real.log u * logSurvAux m a 0) / (1 / u) ≤
        (Real.log u * Real.log u * logSurvAux m a 0) / (Real.log v - Real.log u) :=
      div_le_div_of_nonneg_left (mul_pos (mul_pos hlu_pos hlu_pos) h0_pos).le
        (sub_pos.mpr hlu_lt) hdiff_lt
    have hstep2 : (Real.log u * Real.log u * logSurvAux m a 0) / (Real.log v - Real.log u) ≤
        (Real.log u * Real.log v * logSurvAux m a 0) / (Real.log v - Real.log u) :=
      div_le_div_of_nonneg_right hnum_le (sub_pos.mpr hlu_lt).le
    have hlhs : (Real.log u * Real.log u * logSurvAux m a 0) / (1 / u) =
        u * (Real.log u) ^ 2 * logSurvAux m a 0 := by
      field_simp [hu_pos.ne']
    exact hlhs.symm.trans_le (hstep1.trans hstep2)
  have hlogb_le := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (mul_pos (mul_pos hu_pos (pow_pos hlu_pos 2)) h0_pos) hle_inv
  rw [Real.logb_mul (mul_pos hu_pos (pow_pos hlu_pos 2)).ne' h0_pos.ne',
    Real.logb_mul hu_pos.ne' (pow_pos hlu_pos 2).ne', Real.logb_pow, Nat.cast_ofNat] at hlogb_le
  simpa [survivalCodeLength_def] using hlogb_le

/-- Asymptotic factor-1 optimality of the logarithmic survival code: for any `a > 1` and any
candidate-count sequence `m_seq` with `r ≤ m_seq r` for `r ≥ 2`,
`survivalCodeLength (logSurv (m_seq r) a) r / Real.logb 2 r → 1` as `r → ∞`. -/
theorem tendsto_survivalCodeLength_logSurv_div_logb {a : ℝ} (ha : 1 < a) {m_seq : ℕ → ℕ}
    (hm : ∀ r, 2 ≤ r → r ≤ m_seq r) :
    Filter.Tendsto (fun r : ℕ ↦ survivalCodeLength (logSurv (m_seq r) a) r / Real.logb 2 r)
      Filter.atTop (nhds 1) := by
  let lb : ℕ → ℝ := fun r ↦
    (Real.logb 2 ((r : ℝ) + (a - 1)) + 2 * Real.logb 2 (Real.log ((r : ℝ) + (a - 1))) +
      Real.logb 2 (logSurvAux 1 a 0)) / Real.logb 2 r
  let ub : ℕ → ℝ := fun r ↦
    (Real.logb 2 ((r : ℝ) + a) + 2 * Real.logb 2 (Real.log ((r : ℝ) + a)) -
      Real.logb 2 (Real.log a)) / Real.logb 2 r
  have hlog_atTop : Filter.Tendsto (fun r : ℕ ↦ Real.logb 2 r) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hlb_lim : Filter.Tendsto lb Filter.atTop (nhds 1) := by
    have h1 := tendsto_logb_nat_add_div_logb_nat (a - 1)
    have h2 := (tendsto_logb_log_nat_add_div_logb_nat (a - 1)).const_mul 2
    have h3 : Filter.Tendsto (fun r : ℕ ↦ Real.logb 2 (logSurvAux 1 a 0) / Real.logb 2 r)
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog_atTop
    simpa [lb, add_div, mul_div_assoc] using (h1.add h2).add h3
  have hub_lim : Filter.Tendsto ub Filter.atTop (nhds 1) := by
    have h1 := tendsto_logb_nat_add_div_logb_nat a
    have h2 := (tendsto_logb_log_nat_add_div_logb_nat a).const_mul 2
    have h3 : Filter.Tendsto (fun r : ℕ ↦ Real.logb 2 (Real.log a) / Real.logb 2 r)
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog_atTop
    simpa [ub, add_div, sub_div, mul_div_assoc] using (h1.add h2).sub h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hub_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    have hr1 : 1 ≤ r := by omega
    have hm_ge : 1 ≤ m_seq r := le_trans hr1 (hm r hr)
    have hlog_pos : 0 < Real.logb 2 r :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < r))
    have h0_pos : 0 < logSurvAux 1 a 0 := logSurvAux_zero_pos le_rfl ha
    have hlog0_le :
        Real.logb 2 (logSurvAux 1 a 0) ≤ Real.logb 2 (logSurvAux (m_seq r) a 0) :=
      Real.logb_le_logb_of_le (by norm_num) h0_pos (logSurvAux_one_le hm_ge ha)
    have hnum := le_survivalCodeLength_logSurv hm_ge ha hr1
    have hadd : (r : ℝ) - 1 + a = (r : ℝ) + (a - 1) := by ring
    rw [hadd] at hnum
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    have hr1 : 1 ≤ r := by omega
    have hm_ge : 1 ≤ m_seq r := le_trans hr1 (hm r hr)
    have hlog_pos : 0 < Real.logb 2 r :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < r))
    exact div_le_div_of_nonneg_right (survivalCodeLength_logSurv_lt hm_ge ha hr1).le hlog_pos.le

end SurvivalPrefixCodes

section DensityPosterior

/-- Normalized posterior probability `p_x = ρ(x) / ∑_{z ∈ C} ρ(z)` on `C` (and `0` outside `C`)
induced by an unnormalized density `ρ : α → ℝ`. -/
@[nolint defsWithUnderscore]
def densityPosterior {α : Type*} (C : Finset α) (ρ : α → ℝ) (x : α) : ℝ := by
  classical exact if x ∈ C then ρ x / ∑ z ∈ C, ρ z else 0

/-- Definitional unfolding of `densityPosterior`. -/
lemma densityPosterior_def {α : Type*} (C : Finset α) (ρ : α → ℝ) (x : α) :
    densityPosterior C ρ x =
      by classical exact if x ∈ C then ρ x / ∑ z ∈ C, ρ z else 0 := by rfl

/-- Evaluation of `densityPosterior` for `x ∈ C`. -/
@[simp, grind =] lemma densityPosterior_of_mem {α : Type*} {C : Finset α} (ρ : α → ℝ) {x : α}
    (hx : x ∈ C) : densityPosterior C ρ x = ρ x / ∑ z ∈ C, ρ z := by
  classical simp [densityPosterior_def, hx]

/-- Evaluation of `densityPosterior` for `x ∉ C`. -/
@[simp, grind =] lemma densityPosterior_of_notMem {α : Type*} {C : Finset α} (ρ : α → ℝ) {x : α}
    (hx : x ∉ C) : densityPosterior C ρ x = 0 := by
  classical simp [densityPosterior_def, hx]

/-- Ideal Shannon–Fano code length `log₂ (p_x⁻¹)` associated with `densityPosterior C ρ x`. -/
@[nolint defsWithUnderscore]
def densityCodeLength {α : Type*} (C : Finset α) (ρ : α → ℝ) (x : α) : ℝ :=
  Real.logb 2 (densityPosterior C ρ x)⁻¹

/-- Definitional unfolding of `densityCodeLength`. -/
lemma densityCodeLength_def {α : Type*} (C : Finset α) (ρ : α → ℝ) (x : α) :
    densityCodeLength C ρ x = Real.logb 2 (densityPosterior C ρ x)⁻¹ := by rfl

/-- On a candidate set `C` where `ρ` is strictly positive, `densityPosterior C ρ x > 0` for
every `x ∈ C`. -/
lemma densityPosterior_pos_of_mem {α : Type*} {C : Finset α} {ρ : α → ℝ}
    (hρ : ∀ x ∈ C, 0 < ρ x) {x : α} (hx : x ∈ C) : 0 < densityPosterior C ρ x := by
  rw [densityPosterior_of_mem ρ hx]
  exact div_pos (hρ x hx) (Finset.sum_pos hρ ⟨x, hx⟩)

/-- On a candidate set `C` where `ρ` is strictly positive, `densityPosterior C ρ x ≤ 1` for all
`x : α`. -/
lemma densityPosterior_le_one {α : Type*} {C : Finset α} {ρ : α → ℝ}
    (hρ : ∀ x ∈ C, 0 < ρ x) (x : α) : densityPosterior C ρ x ≤ 1 := by
  by_cases hx : x ∈ C
  · rw [densityPosterior_of_mem ρ hx]
    have hsum_pos : 0 < ∑ z ∈ C, ρ z := Finset.sum_pos hρ ⟨x, hx⟩
    exact (div_le_one hsum_pos).mpr
      (Finset.single_le_sum (fun z hz ↦ (hρ z hz).le) hx)
  · rw [densityPosterior_of_notMem ρ hx]; exact zero_le_one

/-- Normalization of `densityPosterior`: for nonempty `C` and positive `ρ` on `C`,
`∑ x ∈ C, densityPosterior C ρ x = 1`. -/
theorem sum_densityPosterior_eq_one {α : Type*} {C : Finset α} {ρ : α → ℝ}
    (hC : C.Nonempty) (hρ : ∀ x ∈ C, 0 < ρ x) :
    ∑ x ∈ C, densityPosterior C ρ x = 1 := by
  have hsum_ne : (∑ z ∈ C, ρ z) ≠ 0 := (Finset.sum_pos hρ hC).ne'
  rw [Finset.sum_congr rfl fun x hx ↦ densityPosterior_of_mem ρ hx, ← Finset.sum_div,
    div_self hsum_ne]

/-- For a positive density `ρ` on `C` and `x₀ ∈ C`, the density-posterior code length beats the
uniform baseline `log₂ |C|` if and only if `p_{x₀} > 1 / |C|`. -/
theorem densityCodeLength_lt_logb_card_iff {α : Type*} {C : Finset α} {ρ : α → ℝ}
    (hρ : ∀ x ∈ C, 0 < ρ x) {x₀ : α} (hx₀ : x₀ ∈ C) :
    densityCodeLength C ρ x₀ < Real.logb 2 C.card ↔
      (1 : ℝ) / (C.card : ℝ) < densityPosterior C ρ x₀ := by
  have hp_pos : 0 < densityPosterior C ρ x₀ := densityPosterior_pos_of_mem hρ hx₀
  have hcard_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, hx₀⟩)
  rw [densityCodeLength_def, Real.logb_lt_logb_iff (by norm_num) (inv_pos.mpr hp_pos) hcard_pos,
    inv_lt_comm₀ hp_pos hcard_pos, one_div]

/-- Ceiling Kraft sum inequality: for any positive weights `p` on `C`,
`∑ x ∈ C, (2 : ℝ)⁻¹ ^ ⌈Real.logb 2 (p x)⁻¹⌉₊ ≤ ∑ x ∈ C, p x`. -/
theorem sum_pow_ceil_logb_inv_le_sum {α : Type*} {C : Finset α} {p : α → ℝ}
    (hp : ∀ x ∈ C, 0 < p x) :
    ∑ x ∈ C, (2 : ℝ)⁻¹ ^ ⌈Real.logb 2 (p x)⁻¹⌉₊ ≤ ∑ x ∈ C, p x :=
  Finset.sum_le_sum fun x hx ↦ two_inv_pow_ceil_logb_inv_le (hp x hx)

/-- Single-item ceiling rounding loss bound: for `0 < p ≤ 1`,
`(⌈Real.logb 2 p⁻¹⌉₊ : ℝ) < Real.logb 2 p⁻¹ + 1`. -/
theorem ceil_logb_inv_lt_add_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (⌈Real.logb 2 p⁻¹⌉₊ : ℝ) < Real.logb 2 p⁻¹ + 1 :=
  Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hp0).mpr hp1))

/-- Ceiling Kraft inequality specialized to the normalized density posterior on nonempty `C`. -/
theorem sum_pow_ceil_densityCodeLength_le_one {α : Type*} {C : Finset α} {ρ : α → ℝ}
    (hC : C.Nonempty) (hρ : ∀ x ∈ C, 0 < ρ x) :
    ∑ x ∈ C, (2 : ℝ)⁻¹ ^ ⌈densityCodeLength C ρ x⌉₊ ≤ 1 := by
  refine (sum_pow_ceil_logb_inv_le_sum fun x hx ↦ densityPosterior_pos_of_mem hρ hx).trans_eq ?_
  exact sum_densityPosterior_eq_one hC hρ

/-- Existence of an injective prefix-free binary code on `↥C` realizing ceiling lengths
`⌈densityCodeLength C ρ x⌉₊` with `< 1` bit rounding loss at every candidate. -/
theorem exists_isPrefixFreeCode_densityCodeLength {α : Type*} {C : Finset α} {ρ : α → ℝ}
    (hC : C.Nonempty) (hρ : ∀ x ∈ C, 0 < ρ x) :
    ∃ c : ↥C → List Bool, IsPrefixFreeCode c ∧
      ∀ x : ↥C,
        (c x).length = ⌈densityCodeLength C ρ x.1⌉₊ ∧
          ((c x).length : ℝ) < densityCodeLength C ρ x.1 + 1 := by
  have hKraft : ∑ x : ↥C,
      (1 / (Fintype.card Bool : ℝ)) ^ ⌈densityCodeLength C ρ x.1⌉₊ ≤ 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat, one_div,
      Finset.sum_coe_sort C (fun x ↦ (2 : ℝ)⁻¹ ^ ⌈densityCodeLength C ρ x⌉₊)]
    exact sum_pow_ceil_densityCodeLength_le_one hC hρ
  obtain ⟨c, hpf, hlen⟩ :=
    exists_isPrefixFreeCode_of_sum_le_one (fun x : ↥C ↦ ⌈densityCodeLength C ρ x.1⌉₊) hKraft
  refine ⟨c, hpf, fun x ↦ ⟨hlen x, ?_⟩⟩
  rw [hlen x, densityCodeLength_def]
  exact ceil_logb_inv_lt_add_one (densityPosterior_pos_of_mem hρ x.2)
    (densityPosterior_le_one hρ x.1)

/-- Joint block-encoding justification for dropping `⌈·⌉`: jointly encoding `N ≥ 1` items drawn
from a positive sub-probability `p : X → ℝ` (`∑ x, p x ≤ 1`) admits an injective prefix-free
binary code losing at most `1` bit overall (`< 1 / N` bits per item). -/
theorem exists_isPrefixFreeCode_joint_ceil_bounds {X : Type*} [Fintype X] {p : X → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hp_sum : ∑ x, p x ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ c : (Fin N → X) → List Bool, IsPrefixFreeCode c ∧
      ∀ xs : Fin N → X,
        (∑ i : Fin N, Real.logb 2 (p (xs i))⁻¹) ≤ (c xs).length ∧
          ((c xs).length : ℝ) / N <
            (∑ i : Fin N, Real.logb 2 (p (xs i))⁻¹) / N + 1 / (N : ℝ) := by
  let q : (Fin N → X) → ℝ := fun xs ↦ ∏ i : Fin N, p (xs i)
  have hq_pos : ∀ xs, 0 < q xs := fun xs ↦ Finset.prod_pos fun i _ ↦ hp_pos (xs i)
  have hq_sum : ∑ xs : Fin N → X, q xs ≤ 1 := by
    rw [← Fintype.prod_sum fun (_ : Fin N) x ↦ p x]
    simpa [Finset.prod_const, Finset.card_fin] using
      pow_le_one₀ (Finset.sum_nonneg fun x _ ↦ (hp_pos x).le) hp_sum
  have hq_le1 : ∀ xs, q xs ≤ 1 := fun xs ↦
    (Finset.single_le_sum (fun ys _ ↦ (hq_pos ys).le) (Finset.mem_univ xs)).trans hq_sum
  let ℓ : (Fin N → X) → ℕ := fun xs ↦ ⌈Real.logb 2 (q xs)⁻¹⌉₊
  have hKraft : ∑ xs : Fin N → X, (1 / (Fintype.card Bool : ℝ)) ^ ℓ xs ≤ 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat, one_div]
    exact (Finset.sum_le_sum fun xs _ ↦ two_inv_pow_ceil_logb_inv_le (hq_pos xs)).trans hq_sum
  obtain ⟨c, hpf, hlen⟩ := exists_isPrefixFreeCode_of_sum_le_one ℓ hKraft
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨c, hpf, fun xs ↦ ?_⟩
  have hlog_eq : Real.logb 2 (q xs)⁻¹ = ∑ i : Fin N, Real.logb 2 (p (xs i))⁻¹ := by
    have hprod_ne : ∏ i : Fin N, (p (xs i))⁻¹ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (inv_pos.mpr (hp_pos (xs i))).ne'
    simp only [q, ← Finset.prod_inv_distrib]
    exact Real.logb_prod (Finset.univ : Finset (Fin N)) (fun i ↦ (p (xs i))⁻¹) fun i _ ↦
      (inv_pos.mpr (hp_pos (xs i))).ne'
  rw [hlen xs]
  refine ⟨?_, ?_⟩
  · simpa only [ℓ, hlog_eq] using Nat.le_ceil (∑ i : Fin N, Real.logb 2 (p (xs i))⁻¹)
  · have hlt := ceil_logb_inv_lt_add_one (hq_pos xs) (hq_le1 xs)
    simp only [ℓ, hlog_eq] at hlt ⊢
    rw [← add_div]
    exact div_lt_div_of_pos_right hlt hN_pos

end DensityPosterior

end

end Papers.arxiv_2507_04780
