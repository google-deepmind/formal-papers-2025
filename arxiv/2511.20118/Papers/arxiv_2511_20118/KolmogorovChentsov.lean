module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémy Degenne, David Ledvinka, Etienne
   Marion, Peter Pfaffelhuber, "Formalization of Brownian motion in Lean", arXiv:2511.20118v2,
   https://arxiv.org/abs/2511.20118. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import PaperLib.Probability.StochasticProcess.Modification
public import Papers.arxiv_2511_20118.CoveringChaining

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Metrizable.Basic

/-!
# General and Localized Kolmogorov–Chentsov Continuity Theorems

Dyadic shell series bounds, countable-set Hölder moment estimates, indicator-limit measurability
stability, and global and localized Hölder modification theorems from Rémy Degenne, David
Ledvinka, Etienne Marion, and Peter Pfaffelhuber, *"Formalization of Brownian motion in Lean"*
(`arXiv:2511.20118v2`), formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence
* `thm:kolmogorov_chentsov` Part 1 (`main.tex`, L700–L708, L835–L865): `kolmogorovChentsovShell`,
  `summable_kolmogorovChentsovShell`, `kolmogorovChentsovConst`, `finite_kolmogorov_chentsov`,
  `countable_kolmogorov_chentsov_isKolmogorovProcess`, `countable_kolmogorov_chentsov`.
* `sub:holder_process` & `thm:kolmogorov_chentsov` Part 2 (`main.tex`, L709–L710, L962–L1015):
  `holderOnWith_mono_exponent`, `memHolderOn_mono_exponent`, `measurable_of_edist_eq_zero`,
  `IsLimitOfIndicator`, `exists_measurable_modification_holder`, `exists_modification_holder`.
* `thm:localized_holder_modification_sup` (`main.tex`, L747–L758):
  `exists_measurable_modification_holder_iSup`, `exists_modification_holder_iSup`.
* Classical `[0, 1]` specialization (`main.tex`, L218–L224, Eq. `(eq:cs)`):
  `hasBoundedInternalCoveringNumber_univ_Icc_nnreal`, `kolmogorov_chentsov_unitInterval_nnreal`,
  and joint-hypothesis witness `exists_kolmogorov_chentsov_witness`.
-/

public section

namespace Papers.arxiv_2511_20118

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Dyadic shell constant and summability -/

/-- The `k`-th dyadic shell bound in the Kolmogorov–Chentsov moment inequality. -/
noncomputable def kolmogorovChentsovShell (D : ℝ) (c : ℝ≥0) (d p q β : ℝ) (k : ℕ) : ℝ :=
  let δ := 2 * ((2 : ℝ) ^ (-(k : ℝ)) * (max D 0 + 1)); let c' := (2 : ℝ) ^ d * (c : ℝ)
  max 0 ((2 : ℝ) ^ ((k : ℝ) * (β * p)) * ((2 : ℝ) ^ (2 * p + 4 * q + 1) * c' * δ ^ (q - d) *
    ((4 : ℝ) ^ d * (max 0 (Real.logb 2 (c' * (4 : ℝ) ^ d * δ ^ (-d)))) ^ q + kolmogorovRp p q d)))

/-- Unapplied definitional unfolding of `kolmogorovChentsovShell`. -/
theorem kolmogorovChentsovShell_def (D : ℝ) (c : ℝ≥0) (d p q β : ℝ) :
    kolmogorovChentsovShell D c d p q β = fun k : ℕ ↦
      let δ := 2 * ((2 : ℝ) ^ (-(k : ℝ)) * (max D 0 + 1)); let c' := (2 : ℝ) ^ d * (c : ℝ)
      max 0 ((2 : ℝ) ^ ((k : ℝ) * (β * p)) * ((2 : ℝ) ^ (2 * p + 4 * q + 1) * c' * δ ^ (q - d) *
        ((4 : ℝ) ^ d * (max 0 (Real.logb 2 (c' * (4 : ℝ) ^ d * δ ^ (-d)))) ^ q +
          kolmogorovRp p q d))) := by rfl

/-- Evaluation formula for `kolmogorovChentsovShell`. -/
@[simp, grind =]
theorem kolmogorovChentsovShell_apply (D : ℝ) (c : ℝ≥0) (d p q β : ℝ) (k : ℕ) :
    kolmogorovChentsovShell D c d p q β k =
      let δ := 2 * ((2 : ℝ) ^ (-(k : ℝ)) * (max D 0 + 1)); let c' := (2 : ℝ) ^ d * (c : ℝ)
      max 0 ((2 : ℝ) ^ ((k : ℝ) * (β * p)) * ((2 : ℝ) ^ (2 * p + 4 * q + 1) * c' * δ ^ (q - d) *
        ((4 : ℝ) ^ d * (max 0 (Real.logb 2 (c' * (4 : ℝ) ^ d * δ ^ (-d)))) ^ q +
          kolmogorovRp p q d))) := by rfl

/-- Nonnegativity of every dyadic shell term `kolmogorovChentsovShell`. -/
theorem kolmogorovChentsovShell_nonneg (D : ℝ) (c : ℝ≥0) (d p q β : ℝ) (k : ℕ) :
    0 ≤ kolmogorovChentsovShell D c d p q β k :=
  kolmogorovChentsovShell_apply D c d p q β k ▸ le_max_left 0 _

/-- Summability of `kolmogorovChentsovShell` when `0 < c`, `0 < d`, `0 < p`, `d < q`, and
`β < (q - d) / p`. -/
theorem summable_kolmogorovChentsovShell (D : ℝ) {c : ℝ≥0} {d p q β : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < p) (hqd : d < q) (hβ : β < (q - d) / p) :
    Summable (kolmogorovChentsovShell D c d p q β) := by
  have hq : 0 < q := hd.trans hqd; have hRp : 0 < kolmogorovRp p q d := kolmogorovRp_pos hp hqd
  have hc_r : 0 < (c : ℝ) := mod_cast hc
  let D₁ : ℝ := max D 0 + 1; have hD₁ : 0 < D₁ := by positivity
  let c' : ℝ := (2 : ℝ) ^ d * (c : ℝ); have hc' : 0 < c' := by positivity
  let r : ℝ := (2 : ℝ) ^ (β * p - (q - d)); have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (sub_neg.mpr ((lt_div_iff₀ hp).mp hβ))
  let A₀ : ℝ := c' * (4 : ℝ) ^ d * (2 * D₁) ^ (-d); have hA₀ : 0 < A₀ := by positivity
  let B₀ : ℝ := max 1 (|Real.logb 2 A₀| + d); have hB₀ : 1 ≤ B₀ := le_max_left 1 _
  let N : ℕ := ⌈q⌉₊; let K₀ : ℝ := (2 : ℝ) ^ (2 * p + 4 * q + 1) * c' * (2 * D₁) ^ (q - d)
  have hpow_sum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ N * r ^ k :=
    (((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ N * r ^ n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one N
        (by rwa [Real.norm_of_nonneg hr_pos.le]))).mul_left r⁻¹).congr
      fun k ↦ by rw [pow_succ]; field_simp [hr_pos.ne']
  refine Summable.of_nonneg_of_le (kolmogorovChentsovShell_nonneg D c d p q β) (fun k ↦ ?_)
    (((hpow_sum.mul_left ((4 : ℝ) ^ d * B₀ ^ N)).add
      ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (kolmogorovRp p q d))).mul_left K₀)
  rw [kolmogorovChentsovShell_apply]
  let δ : ℝ := 2 * ((2 : ℝ) ^ (-(k : ℝ)) * D₁); have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_eq : δ = (2 * D₁) * (2 : ℝ) ^ (-(k : ℝ)) := by dsimp [δ]; ring
  set L : ℝ := max 0 (Real.logb 2 (c' * (4 : ℝ) ^ d * δ ^ (-d))); rw [max_eq_right (by positivity)]
  have hr_pow : (2 : ℝ) ^ ((k : ℝ) * (β * p)) * δ ^ (q - d) = (2 * D₁) ^ (q - d) * r ^ k := by
    rw [hδ_eq, Real.mul_rpow (by positivity) (by positivity), mul_left_comm]; congr 1
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; dsimp [r]
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hL_le : L ≤ B₀ * ((k + 1 : ℕ) : ℝ) := by
    rw [show L = max 0 (Real.logb 2 (A₀ * (2 : ℝ) ^ ((k : ℝ) * d))) by
      dsimp [L, A₀]; rw [hδ_eq, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), show -(k : ℝ) * -d = (k : ℝ) * d by ring]; congr 2; ring,
      Real.logb_mul hA₀.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
    refine max_le (by positivity) ?_
    have h2 : |Real.logb 2 A₀| + d ≤ B₀ := le_max_right 1 _
    have hk_mul : (k : ℝ) * d ≤ (k : ℝ) * B₀ :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Real.logb 2 A₀)]) (Nat.cast_nonneg k)
    push_cast; linarith [le_abs_self (Real.logb 2 A₀), abs_nonneg (Real.logb 2 A₀)]
  have h1_le : 1 ≤ B₀ * ((k + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := mod_cast Nat.succ_pos k; nlinarith
  have hq_pow : L ^ q ≤ B₀ ^ N * ((k + 1 : ℕ) : ℝ) ^ N :=
    ((Real.rpow_le_rpow (by positivity) hL_le hq.le).trans
      (Real.rpow_le_rpow_of_exponent_le h1_le (Nat.le_ceil q))).trans_eq
      (by rw [Real.rpow_natCast, mul_pow])
  have hK₀ : 0 ≤ K₀ := by positivity
  calc (2 : ℝ) ^ ((k : ℝ) * (β * p)) * ((2 : ℝ) ^ (2 * p + 4 * q + 1) * c' * δ ^ (q - d) *
        ((4 : ℝ) ^ d * L ^ q + kolmogorovRp p q d))
    _ = K₀ * r ^ k * ((4 : ℝ) ^ d * L ^ q + kolmogorovRp p q d) := by
        dsimp [K₀]; linear_combination ((2 : ℝ) ^ (2 * p + 4 * q + 1) * c' *
          ((4 : ℝ) ^ d * L ^ q + kolmogorovRp p q d)) * hr_pow
    _ ≤ K₀ * r ^ k * ((4 : ℝ) ^ d * (B₀ ^ N * ((k + 1 : ℕ) : ℝ) ^ N) + kolmogorovRp p q d) := by
        gcongr
    _ = K₀ * ((4 : ℝ) ^ d * B₀ ^ N * (((k + 1 : ℕ) : ℝ) ^ N * r ^ k) +
        kolmogorovRp p q d * r ^ k) := by ring

/-- Explicit finite constant `L(D, c, d, p, q, β)` in the Kolmogorov–Chentsov inequality. -/
noncomputable def kolmogorovChentsovConst (D : ℝ) (c : ℝ≥0) (d p q β : ℝ) : ℝ :=
  ∑' k : ℕ, kolmogorovChentsovShell D c d p q β k

/-- Unapplied definitional unfolding of `kolmogorovChentsovConst`. -/
theorem kolmogorovChentsovConst_def (D : ℝ) (c : ℝ≥0) (d p q β : ℝ) :
    kolmogorovChentsovConst D c d p q β = ∑' k : ℕ, kolmogorovChentsovShell D c d p q β k := by rfl

/-- Nonnegativity of `kolmogorovChentsovConst`. -/
theorem kolmogorovChentsovConst_nonneg (D : ℝ) (c : ℝ≥0) (d p q β : ℝ) :
    0 ≤ kolmogorovChentsovConst D c d p q β :=
  kolmogorovChentsovConst_def D c d p q β ▸ tsum_nonneg (kolmogorovChentsovShell_nonneg D c d p q β)

/-! ### Finite and countable Kolmogorov–Chentsov moment inequalities -/

private lemma exists_dyadic_shell {D r : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r) (hrD : r ≤ D) :
    ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℝ)) * (max D 0 + 1) < r ∧
      r ≤ 2 * ((2 : ℝ) ^ (-(k : ℝ)) * (max D 0 + 1)) := by
  classical
  let D₁ : ℝ := max D 0 + 1; have hD₁ : 0 < D₁ := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hr₀ hD₁) (by norm_num : (1 / 2 : ℝ) < 1)
  have hex : ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℝ)) * D₁ < r := ⟨K, by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div, ← one_div_pow]
    exact (lt_div_iff₀ hD₁).mp hK⟩
  let k : ℕ := Nat.find hex; have hk_spec : (2 : ℝ) ^ (-(k : ℝ)) * D₁ < r := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0; rw [show k = 0 by omega] at hk_spec
    simp only [CharP.cast_eq_zero, neg_zero, Real.rpow_zero, one_mul, D₁, max_eq_left hD] at hk_spec
    linarith
  refine ⟨k, hk_spec, (not_lt.mp (Nat.find_min hex (m := k - 1) (by omega))).trans_eq ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk_pos).symm⟩
  rw [show k - 1 = m by omega, hm]; push_cast
  rw [show -(m + 1 : ℝ) = -(m : ℝ) - 1 by ring, Real.rpow_sub (by norm_num), Real.rpow_one]
  dsimp [D₁]; ring

private lemma ratio_le_dyadic_shell {x y : ℝ≥0∞} {D p β : ℝ} {k : ℕ} (hp : 0 < p) (hβ₀ : 0 < β)
    (hy_gt : ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ)) * (max D 0 + 1)) < y) :
    x ^ p / y ^ (β * p) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β * p))) * x ^ p := by
  rcases eq_or_ne y ⊤ with rfl | hy_top; · simp [ENNReal.top_rpow_of_pos (mul_pos hβ₀ hp)]
  have hβp : 0 < β * p := mul_pos hβ₀ hp; have ha_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
  have hlow : ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ))) ≤ y :=
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ha_pos.le
      (by linarith [le_max_right D 0]))).trans hy_gt.le
  have hrpow_low : ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (β * p)))) ≤ y ^ (β * p) := by
    rw [show (2 : ℝ) ^ (-((k : ℝ) * (β * p))) = ((2 : ℝ) ^ (-(k : ℝ))) ^ (β * p) by
      rw [← Real.rpow_mul (by norm_num)]; congr 1; ring, (ENNReal.ofReal_rpow_of_pos ha_pos).symm]
    exact ENNReal.rpow_le_rpow hlow hβp.le
  rw [ENNReal.div_le_iff_le_mul
    (.inl (ENNReal.rpow_pos ((ENNReal.ofReal_pos.mpr ha_pos).trans_le hlow) hy_top).ne')
    (.inl (ENNReal.rpow_ne_top_of_nonneg hβp.le hy_top))]
  have hmul1 : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β * p))) *
      ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (β * p)))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hone := hmul1 ▸ mul_le_mul_of_nonneg_left hrpow_low zero_le
  exact ((one_mul (x ^ p)).symm.trans_le (mul_le_mul_of_nonneg_right hone zero_le)).trans_eq
    (by ring)

/-- Finite-set Kolmogorov–Chentsov Hölder-quotient moment inequality for `IsKolmogorovProcess`. -/
theorem finite_kolmogorov_chentsov_isKolmogorovProcess {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E} {p q d β : ℝ}
    {M c : ℝ≥0} (hT : HasBoundedInternalCoveringNumber (Set.univ : Set T) c d)
    (hc : 0 < c) (hd : 0 < d) (hqd : d < q) (hX : IsKolmogorovProcess X P p q M)
    (hβ₀ : 0 < β) (hβ : β < (q - d) / p) (J : Finset T) :
    ∫⁻ ω, (⨆ (s ∈ J) (t ∈ J), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)) ∂P ≤
      (M : ℝ≥0∞) * ENNReal.ofReal
        (kolmogorovChentsovConst (Metric.ediam (Set.univ : Set T)).toReal c d p q β) := by
  classical
  have hp : 0 < p := hX.p_pos; have hdiam_top := hT.ediam_lt_top hd
  let D : ℝ := (Metric.ediam (Set.univ : Set T)).toReal
  let η : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ)) * (max D 0 + 1)
  let J_zero : Finset (T × T) := (J ×ˢ J).filter fun st ↦ edist st.1 st.2 = 0
  have hae_zero : ∀ᵐ ω ∂P, ∀ st ∈ J_zero, edist (X st.1 ω) (X st.2 ω) = 0 :=
    (ae_ball_iff J_zero.countable_toSet).mpr fun _ hst ↦
      hX.edist_eq_zero (Finset.mem_filter.mp hst).2
  let H : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ⨆ (s ∈ J) (t ∈ J) (_ : edist s t ≤ ENNReal.ofReal (2 * η k)), edist (X s ω) (X t ω) ^ p
  have hH_meas : ∀ k, Measurable (H k) := fun k ↦
    Measurable.biSup _ J.countable_toSet fun _ _ ↦ Measurable.biSup _ J.countable_toSet fun _ _ ↦
      Measurable.iSup_Prop _ (hX.measurable_edist.pow_const p)
  let G : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β * p))) * H k ω
  have hae_le : ∀ᵐ ω ∂P, (⨆ (s ∈ J) (t ∈ J), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)) ≤
      ∑' k : ℕ, G k ω := by
    filter_upwards [hae_zero] with ω hω; refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_
    rcases eq_or_ne (edist s t) 0 with h0 | hne
    · simp [hω (s, t) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, h0⟩), hp]
    · have hle_diam := Metric.edist_le_ediam_of_mem (mem_univ s) (mem_univ t)
      have hst_top : edist s t ≠ ⊤ := ne_top_of_le_ne_top hdiam_top.ne hle_diam
      have hr_pos : 0 < (edist s t).toReal := ENNReal.toReal_pos hne hst_top
      obtain ⟨k, hk_gt, hk_le⟩ := exists_dyadic_shell ENNReal.toReal_nonneg hr_pos
        (ENNReal.toReal_mono hdiam_top.ne hle_diam)
      have hed_gt := ENNReal.ofReal_toReal hst_top ▸ (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hk_gt
      have hed_le := ENNReal.ofReal_toReal hst_top ▸ ENNReal.ofReal_le_ofReal hk_le
      have hsup : edist (X s ω) (X t ω) ^ p ≤ H k ω :=
        le_iSup₂_of_le s hs (le_iSup₂_of_le t ht (le_iSup_of_le hed_le le_rfl))
      exact ((ratio_le_dyadic_shell hp hβ₀ hed_gt).trans
        (mul_le_mul_of_nonneg_left hsup zero_le)).trans (le_tsum (fun n ↦ G n ω) k)
  have hstep : ∀ k : ℕ, ∫⁻ ω, G k ω ∂P ≤
      (M : ℝ≥0∞) * ENNReal.ofReal (kolmogorovChentsovShell D c d p q β k) := fun k ↦ by
    dsimp only [G]; rw [lintegral_const_mul _ (hH_meas k)]
    refine (mul_le_mul_of_nonneg_left (finite_set_bound_of_edist_le_isKolmogorovProcess
      (hT.subset hd.le (subset_univ _)) (mul_pos (NNReal.rpow_pos (by norm_num)) hc) hd hqd hX
      (by dsimp [η]; positivity)) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal (p := M),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)]; refine ENNReal.ofReal_le_ofReal ?_
    rw [show (((2 : ℝ≥0) ^ d * c : ℝ≥0) : ℝ) = (2 : ℝ) ^ d * (c : ℝ) by push_cast; rfl,
      kolmogorovChentsovShell_apply]
    set B := (4 : ℝ) ^ d * (max 0 (Real.logb 2 (((2 : ℝ) ^ d * (c : ℝ)) * (4 : ℝ) ^ d *
      (2 * η k) ^ (-d)))) ^ q + kolmogorovRp p q d
    let raw := (2 : ℝ) ^ ((k : ℝ) * (β * p)) *
      ((2 : ℝ) ^ (2 * p + 4 * q + 1) * ((2 : ℝ) ^ d * (c : ℝ)) * (2 * η k) ^ (q - d) * B)
    rw [show (2 : ℝ) ^ ((k : ℝ) * (β * p)) * ((2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) *
        ((2 : ℝ) ^ d * (c : ℝ)) * (2 * η k) ^ (q - d) * B) = (M : ℝ) * raw by dsimp [raw]; ring]
    exact mul_le_mul_of_nonneg_left (le_max_right 0 raw) (NNReal.coe_nonneg M)
  refine (lintegral_mono_ae hae_le).trans ?_
  rw [lintegral_tsum fun k ↦ ((hH_meas k).const_mul _).aemeasurable]
  refine (tsum_le_tsum hstep).trans_eq ?_
  rw [ENNReal.tsum_mul_left, kolmogorovChentsovConst_def,
    ENNReal.ofReal_tsum_of_nonneg (kolmogorovChentsovShell_nonneg D c d p q β)
      (summable_kolmogorovChentsovShell D hc hd hp hqd hβ)]

/-- Countable-set Kolmogorov–Chentsov moment inequality for `IsKolmogorovProcess`. -/
theorem countable_kolmogorov_chentsov_isKolmogorovProcess {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E} {p q d β : ℝ}
    {M c : ℝ≥0} (hT : HasBoundedInternalCoveringNumber (Set.univ : Set T) c d)
    (hc : 0 < c) (hd : 0 < d) (hqd : d < q) (hX : IsKolmogorovProcess X P p q M)
    (hβ₀ : 0 < β) (hβ : β < (q - d) / p) {T' : Set T} (hT' : T'.Countable) :
    ∫⁻ ω, (⨆ (s ∈ T') (t ∈ T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)) ∂P ≤
      (M : ℝ≥0∞) * ENNReal.ofReal
        (kolmogorovChentsovConst (Metric.ediam (Set.univ : Set T)).toReal c d p q β) := by
  classical
  rcases T'.eq_empty_or_nonempty with rfl | hT'_ne; · simp
  obtain ⟨f, rfl⟩ := hT'.exists_eq_range hT'_ne
  let J : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image f
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ⨆ (s ∈ J n) (t ∈ J n), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    Measurable.biSup _ (J n).countable_toSet fun _ _ ↦ Measurable.biSup _ (J n).countable_toSet
      fun _ _ ↦ (hX.measurable_edist.pow_const p).div_const _
  have hF_mono : Monotone F := fun m n hmn _ ↦ by
    have hsub : J m ⊆ J n := Finset.image_subset_image (Finset.range_mono (by omega))
    exact iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦
      le_iSup₂_of_le s (hsub hs) (le_iSup₂_of_le t (hsub ht) le_rfl)
  have hsup_eq : ∀ ω, (⨆ (s ∈ range f) (t ∈ range f),
      edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)) = ⨆ n : ℕ, F n ω := fun _ ↦
    le_antisymm (iSup₂_le fun _ hs ↦ iSup₂_le fun _ ht ↦ by
        rcases hs with ⟨i, rfl⟩; rcases ht with ⟨j, rfl⟩
        exact le_iSup_of_le (max i j) (le_iSup₂_of_le (f i)
          (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))) (le_iSup₂_of_le (f j)
            (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))) le_rfl)))
      (iSup_le fun _ ↦ iSup₂_le fun _ hs ↦ iSup₂_le fun _ ht ↦ by
        rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
        exact le_iSup₂_of_le (f i) (mem_range_self i)
          (le_iSup₂_of_le (f j) (mem_range_self j) le_rfl))
  simp_rw [hsup_eq]; rw [lintegral_iSup hF_meas hF_mono]
  exact iSup_le fun n ↦
    finite_kolmogorov_chentsov_isKolmogorovProcess hT hc hd hqd hX hβ₀ hβ (J n)

/-- Countable-set Kolmogorov–Chentsov moment inequality for `IsAEKolmogorovProcess`. -/
theorem countable_kolmogorov_chentsov {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E} {p q d β : ℝ}
    {M c : ℝ≥0} (hT : HasBoundedInternalCoveringNumber (Set.univ : Set T) c d)
    (hc : 0 < c) (hd : 0 < d) (hqd : d < q) (hX : IsAEKolmogorovProcess X P p q M)
    (hβ₀ : 0 < β) (hβ : β < (q - d) / p) {T' : Set T} (hT' : T'.Countable) :
    ∫⁻ ω, (⨆ (s ∈ T') (t ∈ T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)) ∂P ≤
      (M : ℝ≥0∞) * ENNReal.ofReal
        (kolmogorovChentsovConst (Metric.ediam (Set.univ : Set T)).toReal c d p q β) := by
  have hcongr : (fun ω ↦ ⨆ (s ∈ T') (t ∈ T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p))
      =ᵐ[P] fun ω ↦ ⨆ (s ∈ T') (t ∈ T'),
        edist (hX.mk X s ω) (hX.mk X t ω) ^ p / edist s t ^ (β * p) := by
    filter_upwards [(ae_ball_iff hT').mpr fun s _ ↦ hX.ae_eq_mk s] with ω hω
    exact iSup_congr fun s ↦ iSup_congr fun hs ↦ iSup_congr fun t ↦ iSup_congr fun ht ↦ by
      rw [hω s hs, hω t ht]
  rw [lintegral_congr_ae hcongr]
  exact countable_kolmogorov_chentsov_isKolmogorovProcess hT hc hd hqd hX.IsKolmogorovProcess_mk
    hβ₀ hβ hT'

/-- Finite-set Kolmogorov–Chentsov moment inequality for `IsAEKolmogorovProcess`. -/
theorem finite_kolmogorov_chentsov {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E} {p q d β : ℝ}
    {M c : ℝ≥0} (hT : HasBoundedInternalCoveringNumber (Set.univ : Set T) c d)
    (hc : 0 < c) (hd : 0 < d) (hqd : d < q) (hX : IsAEKolmogorovProcess X P p q M)
    (hβ₀ : 0 < β) (hβ : β < (q - d) / p) (J : Finset T) :
    ∫⁻ ω, (⨆ (s ∈ J) (t ∈ J), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)) ∂P ≤
      (M : ℝ≥0∞) * ENNReal.ofReal
        (kolmogorovChentsovConst (Metric.ediam (Set.univ : Set T)).toReal c d p q β) := by
  simpa only [Finset.mem_coe] using countable_kolmogorov_chentsov hT hc hd hqd hX hβ₀ hβ
    J.countable_toSet

/-! ### Hölder exponent monotonicity, zero-distance measurability, and indicator limits -/

/-- Monotonicity of `HolderOnWith` with respect to the exponent on a subset of finite diameter. -/
theorem holderOnWith_mono_exponent {T E : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace E]
    {C β γ : ℝ≥0} {f : T → E} {s : Set T} (hdiam : Metric.ediam s < ⊤)
    (hf : HolderOnWith C β f s) (hγβ : γ ≤ β) :
    HolderOnWith (C * (Metric.ediam s).toNNReal ^ ((β - γ : ℝ≥0) : ℝ)) γ f s := by
  rw [NNReal.coe_sub hγβ]; exact hf.of_le
    (fun x hx y hy ↦ ENNReal.coe_toNNReal hdiam.ne ▸ Metric.edist_le_ediam_of_mem hx hy) hγβ

/-- Monotonicity of `MemHolderOn` with respect to the exponent on a subset of finite diameter. -/
theorem memHolderOn_mono_exponent {T E : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace E]
    {β γ : ℝ≥0} {f : T → E} {s : Set T} (hdiam : Metric.ediam s < ⊤)
    (hf : MemHolderOn β f s) (hγβ : γ ≤ β) : MemHolderOn γ f s :=
  let ⟨_, hC⟩ := memHolderOn_iff.mp hf
  memHolderOn_iff.mpr ⟨_, holderOnWith_mono_exponent hdiam hC hγβ⟩

/-- Any function at extended distance zero everywhere from a Borel-measurable map is
measurable. -/
theorem measurable_of_edist_eq_zero {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {U V : Ω → E} (hU : Measurable U)
    (hUV : ∀ ω, edist (U ω) (V ω) = 0) : Measurable V :=
  measurable_of_tendsto_metrizable (f := fun _ : ℕ ↦ U) (fun _ ↦ hU) (tendsto_pi_nhds.mpr fun ω ↦
    EMetric.tendsto_atTop.mpr fun _ hε ↦ ⟨0, fun _ _ ↦ (hUV ω).trans_lt hε⟩)

/-- A process `Y` is an indicator limit of `X` under `P` if on a measurable full-measure event
`A`, `X (u t k) ω → Y t ω` along `u t k → t`, and `edist (Y t ω) x₀ = 0` off `A`. -/
def IsLimitOfIndicator {T Ω E : Type*} [PseudoEMetricSpace T] [MeasurableSpace Ω]
    [PseudoEMetricSpace E] (P : Measure Ω) (X Y : T → Ω → E) : Prop :=
  Nonempty T → ∃ A : Set Ω, MeasurableSet A ∧ P Aᶜ = 0 ∧ ∃ (x₀ : E) (u : T → ℕ → T),
    (∀ t, Tendsto (fun k ↦ edist (u t k) t) atTop (𝓝 0)) ∧
    (∀ ω ∈ A, ∀ t, Tendsto (fun k ↦ X (u t k) ω) atTop (𝓝 (Y t ω))) ∧
    ∀ ω ∉ A, ∀ t, edist (Y t ω) x₀ = 0

/-- Unapplied definitional unfolding of `IsLimitOfIndicator`. -/
theorem isLimitOfIndicator_def {T Ω E : Type*} [PseudoEMetricSpace T] [MeasurableSpace Ω]
    [PseudoEMetricSpace E] (P : Measure Ω) (X Y : T → Ω → E) :
    IsLimitOfIndicator P X Y = (Nonempty T → ∃ A : Set Ω, MeasurableSet A ∧ P Aᶜ = 0 ∧
      ∃ (x₀ : E) (u : T → ℕ → T), (∀ t, Tendsto (fun k ↦ edist (u t k) t) atTop (𝓝 0)) ∧
        (∀ ω ∈ A, ∀ t, Tendsto (fun k ↦ X (u t k) ω) atTop (𝓝 (Y t ω))) ∧
        ∀ ω ∉ A, ∀ t, edist (Y t ω) x₀ = 0) := by rfl

/-- Characterization of `IsLimitOfIndicator`. -/
@[simp, grind =]
theorem isLimitOfIndicator_iff {T Ω E : Type*} [PseudoEMetricSpace T] [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {X Y : T → Ω → E} :
    IsLimitOfIndicator P X Y ↔ (Nonempty T → ∃ A : Set Ω, MeasurableSet A ∧ P Aᶜ = 0 ∧
      ∃ (x₀ : E) (u : T → ℕ → T), (∀ t, Tendsto (fun k ↦ edist (u t k) t) atTop (𝓝 0)) ∧
        (∀ ω ∈ A, ∀ t, Tendsto (fun k ↦ X (u t k) ω) atTop (𝓝 (Y t ω))) ∧
        ∀ ω ∉ A, ∀ t, edist (Y t ω) x₀ = 0) := by rfl

private lemma edist_eq_of_edist_eq_zero {E : Type*} [PseudoEMetricSpace E] {a₁ a₂ b₁ b₂ : E}
    (ha : edist a₁ a₂ = 0) (hb : edist b₁ b₂ = 0) : edist a₁ b₁ = edist a₂ b₂ :=
  le_antisymm ((edist_triangle4 a₁ a₂ b₂ b₁).trans_eq (by rw [edist_comm b₂ b₁, ha, hb]; simp))
    ((edist_triangle4 a₂ a₁ b₁ b₂).trans_eq (by rw [edist_comm a₂ a₁, ha, hb]; simp))

private lemma tendsto_of_edist_eq_zero {E : Type*} [PseudoEMetricSpace E] {v : ℕ → E} {a b : E}
    (hv : Tendsto v atTop (𝓝 a)) (hab : edist a b = 0) : Tendsto v atTop (𝓝 b) :=
  EMetric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := EMetric.tendsto_atTop.mp hv ε hε
    ⟨N, fun n hn ↦ ((edist_triangle (v n) a b).trans_eq (by rw [hab, add_zero])).trans_lt (hN n hn)⟩

private lemma edist_eq_zero_of_tendsto {E : Type*} [PseudoEMetricSpace E] {v : ℕ → E} {a b : E}
    (ha : Tendsto v atTop (𝓝 a)) (hb : Tendsto v atTop (𝓝 b)) : edist a b = 0 :=
  le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    rw [zero_add]; obtain ⟨N₁, hN₁⟩ := EMetric.tendsto_atTop.mp ha (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨N₂, hN₂⟩ := EMetric.tendsto_atTop.mp hb (ε / 2) (ENNReal.half_pos hε.ne')
    exact ((edist_comm (v (max N₁ N₂)) a ▸ edist_triangle a (v (max N₁ N₂)) b).trans
      (add_le_add (hN₁ _ (le_max_left _ _)).le (hN₂ _ (le_max_right _ _)).le)).trans_eq
      (ENNReal.add_halves ε)) zero_le

private lemma holderOnWith_of_edist_eq_zero {T E : Type*} [PseudoEMetricSpace T]
    [PseudoEMetricSpace E] {C β : ℝ≥0} {f g : T → E} {s : Set T} (hf : HolderOnWith C β f s)
    (hfg : ∀ t ∈ s, edist (f t) (g t) = 0) : HolderOnWith C β g s :=
  fun x hx y hy ↦ edist_eq_of_edist_eq_zero (hfg x hx) (hfg y hy) ▸ hf x hx y hy

private lemma isLimitOfIndicator_of_edist_eq_zero {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X Y₁ Y₂ : T → Ω → E}
    (hY₁ : IsLimitOfIndicator P X Y₁) (h : ∀ t ω, edist (Y₁ t ω) (Y₂ t ω) = 0) :
    IsLimitOfIndicator P X Y₂ :=
  isLimitOfIndicator_iff.mpr fun hT ↦
    let ⟨A, hAm, hAn, x₀, u, hu, hlim, hconst⟩ := isLimitOfIndicator_iff.mp hY₁ hT
    ⟨A, hAm, hAn, x₀, u, hu, fun ω hω t ↦ tendsto_of_edist_eq_zero (hlim ω hω t) (h t ω),
      fun ω hω t ↦ (edist_eq_of_edist_eq_zero (h t ω) (edist_self x₀)).symm.trans (hconst ω hω t)⟩

private lemma exists_modification_of_edist_ae_zero {T Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {X Y₀ : T → Ω → E}
    (hmod : ∀ t, ∀ᵐ ω ∂P, edist (X t ω) (Y₀ t ω) = 0) :
    ∃ Z : T → Ω → E, IsModification P X Z ∧ ∀ t ω, edist (Y₀ t ω) (Z t ω) = 0 := by
  classical
  refine ⟨fun t ω ↦ if edist (X t ω) (Y₀ t ω) = 0 then X t ω else Y₀ t ω,
    ProbabilityTheory.isModification_iff.mpr fun t ↦ by
      filter_upwards [hmod t] with ω hω; simp [hω], fun t ω ↦ ?_⟩
  dsimp only; split_ifs with h; · rw [edist_comm]; exact h
  · exact edist_self _

private lemma measurable_edist_of_isLimitOfIndicator_pullback {S₁ S₂ T Ω E : Type*}
    [PseudoEMetricSpace S₁] [PseudoEMetricSpace S₂] [PseudoEMetricSpace T] [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {W : T → Ω → E} {φ₁ : S₁ → T} {φ₂ : S₂ → T}
    {Y₁ : S₁ → Ω → E} {Y₂ : S₂ → Ω → E} {p q : ℝ} {M : ℝ≥0} (hW : IsKolmogorovProcess W P p q M)
    (hY₁ : IsLimitOfIndicator P (fun s ↦ W (φ₁ s)) Y₁)
    (hY₂ : IsLimitOfIndicator P (fun s ↦ W (φ₂ s)) Y₂) (s₁ : S₁) (s₂ : S₂) :
    Measurable fun ω ↦ edist (Y₁ s₁ ω) (Y₂ s₂ ω) := by
  classical
  let _ : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  obtain ⟨A₁, hA₁_meas, _, x₁, u₁, _, hlim₁, hconst₁⟩ := isLimitOfIndicator_iff.mp hY₁ ⟨s₁⟩
  obtain ⟨A₂, hA₂_meas, _, x₂, u₂, _, hlim₂, hconst₂⟩ := isLimitOfIndicator_iff.mp hY₂ ⟨s₂⟩
  let V₁ : ℕ → Ω → E := fun k ω ↦ if ω ∈ A₁ then W (φ₁ (u₁ s₁ k)) ω else x₁
  let V₂ : ℕ → Ω → E := fun k ω ↦ if ω ∈ A₂ then W (φ₂ (u₂ s₂ k)) ω else x₂
  have hd_meas : ∀ k, Measurable (fun ω ↦ edist (V₁ k ω) (V₂ k ω)) := fun k ↦ by
    have heq : (fun ω ↦ edist (V₁ k ω) (V₂ k ω)) = A₁.piecewise
        (A₂.piecewise (fun ω ↦ edist (W (φ₁ (u₁ s₁ k)) ω) (W (φ₂ (u₂ s₂ k)) ω))
          (fun ω ↦ edist (W (φ₁ (u₁ s₁ k)) ω) x₂))
        (A₂.piecewise (fun ω ↦ edist x₁ (W (φ₂ (u₂ s₂ k)) ω)) (fun _ ↦ edist x₁ x₂)) := by
      ext ω; by_cases h₁ : ω ∈ A₁ <;> by_cases h₂ : ω ∈ A₂ <;> simp [V₁, V₂, h₁, h₂]
    rw [heq]; exact Measurable.piecewise hA₁_meas (Measurable.piecewise hA₂_meas hW.measurable_edist
      ((continuous_id.edist continuous_const).measurable.comp (hW.measurable _)))
      (Measurable.piecewise hA₂_meas
        ((continuous_const.edist continuous_id).measurable.comp (hW.measurable _)) measurable_const)
  refine ENNReal.measurable_of_tendsto hd_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hV₁ : Tendsto (fun k ↦ V₁ k ω) atTop (𝓝 (Y₁ s₁ ω)) := by
    by_cases h₁ : ω ∈ A₁; · simpa only [V₁, h₁, ↓reduceIte] using hlim₁ ω h₁ s₁
    · simpa only [V₁, h₁, ↓reduceIte] using
        tendsto_of_edist_eq_zero tendsto_const_nhds (edist_comm x₁ _ ▸ hconst₁ ω h₁ s₁)
  have hV₂ : Tendsto (fun k ↦ V₂ k ω) atTop (𝓝 (Y₂ s₂ ω)) := by
    by_cases h₂ : ω ∈ A₂; · simpa only [V₂, h₂, ↓reduceIte] using hlim₂ ω h₂ s₂
    · simpa only [V₂, h₂, ↓reduceIte] using
        tendsto_of_edist_eq_zero tendsto_const_nhds (edist_comm x₂ _ ▸ hconst₂ ω h₂ s₂)
  exact (continuous_edist.tendsto _).comp (hV₁.prodMk_nhds hV₂)

private lemma measurableSet_forall_edist_eq_zero_of_continuous_pullback {S S₂ T Ω E : Type*}
    [PseudoEMetricSpace S] [SeparableSpace S] [PseudoEMetricSpace S₂] [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {W : T → Ω → E}
    {φ₁ : S → T} {φ₂ : S₂ → T} {ι : S → S₂} {Y₁ : S → Ω → E} {Y₂ : S₂ → Ω → E}
    {p q : ℝ} {M : ℝ≥0} (hW : IsKolmogorovProcess W P p q M) (hcomm : ∀ s, φ₂ (ι s) = φ₁ s)
    (hY₁_lim : IsLimitOfIndicator P (fun s ↦ W (φ₁ s)) Y₁)
    (hY₂_lim : IsLimitOfIndicator P (fun s ↦ W (φ₂ s)) Y₂)
    (hY₁_cont : ∀ ω, Continuous (Y₁ · ω)) (hY₂_cont : ∀ ω, Continuous (fun s ↦ Y₂ (ι s) ω))
    (hY₁_mod : ∀ s, ∀ᵐ ω ∂P, edist (W (φ₁ s) ω) (Y₁ s ω) = 0)
    (hY₂_mod : ∀ s, ∀ᵐ ω ∂P, edist (W (φ₂ s) ω) (Y₂ s ω) = 0) :
    MeasurableSet {ω | ∀ s, edist (Y₁ s ω) (Y₂ (ι s) ω) = 0} ∧
      P {ω | ∀ s, edist (Y₁ s ω) (Y₂ (ι s) ω) = 0}ᶜ = 0 := by
  rcases isEmpty_or_nonempty S with hEmpty | _
  · rw [show {ω : Ω | ∀ s : S, edist (Y₁ s ω) (Y₂ (ι s) ω) = 0} = Set.univ from
      Set.eq_univ_of_forall fun _ s ↦ hEmpty.elim s]; simp
  let dSeq := denseSeq S; have hd_dense : Dense (range dSeq) := denseRange_denseSeq S
  have heq_set : {ω | ∀ s, edist (Y₁ s ω) (Y₂ (ι s) ω) = 0} =
      ⋂ n : ℕ, {ω | edist (Y₁ (dSeq n) ω) (Y₂ (ι (dSeq n)) ω) = 0} := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]; refine ⟨fun h n ↦ h (dSeq n), fun h s ↦ ?_⟩
    exact (hd_dense.closure_eq ▸ (isClosed_singleton.preimage (continuous_edist.comp
      ((hY₁_cont ω).prodMk (hY₂_cont ω)))).closure_subset_iff.mpr
      (by rintro _ ⟨n, rfl⟩; exact h n)) (mem_univ s)
  rw [heq_set]; refine ⟨MeasurableSet.iInter fun n ↦
    (measurable_edist_of_isLimitOfIndicator_pullback hW hY₁_lim hY₂_lim
      (dSeq n) (ι (dSeq n))) (measurableSet_singleton 0), ?_⟩
  rw [compl_iInter]; refine measure_iUnion_null fun n ↦ ?_
  have hae : ∀ᵐ ω ∂P, edist (Y₁ (dSeq n) ω) (Y₂ (ι (dSeq n)) ω) = 0 := by
    filter_upwards [hY₁_mod (dSeq n), hY₂_mod (ι (dSeq n))] with ω h1 h2
    rw [hcomm (dSeq n)] at h2; rw [← edist_eq_of_edist_eq_zero h1 h2, edist_self]
  exact compl_ofPred (fun ω ↦ edist (Y₁ (dSeq n) ω) (Y₂ (ι (dSeq n)) ω) = 0) ▸ ae_iff.mp hae

/-! ### Fixed-exponent and global Hölder modifications -/

private lemma holderOnWith_of_iSup_lt_top {T E : Type*} [PseudoEMetricSpace T]
    [PseudoEMetricSpace E] {D : Set T} (hdiam : Metric.ediam D < ⊤) {f : T → E} {p : ℝ} {β : ℝ≥0}
    (hp : 0 < p) (hβ : 0 < (β : ℝ))
    (hfin : (⨆ (s ∈ D) (t ∈ D), edist (f s) (f t) ^ p / edist s t ^ ((β : ℝ) * p)) < ⊤) :
    HolderOnWith
      (((⨆ (s ∈ D) (t ∈ D), edist (f s) (f t) ^ p / edist s t ^ ((β : ℝ) * p)) ^ (1 / p)).toNNReal)
      β f D := by
  let S := ⨆ (s ∈ D) (t ∈ D), edist (f s) (f t) ^ p / edist s t ^ ((β : ℝ) * p)
  intro s hs t ht; rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin.ne)]
  have hle_S : edist (f s) (f t) ^ p / edist s t ^ ((β : ℝ) * p) ≤ S :=
    le_iSup₂_of_le s hs (le_iSup₂_of_le t ht le_rfl)
  rcases eq_or_ne (edist s t) 0 with h0 | hne
  · have hfg0 : edist (f s) (f t) = 0 := by
      by_contra hfg_ne
      have hpos : 0 < edist (f s) (f t) ^ p := by
        rcases eq_or_ne (edist (f s) (f t)) ⊤ with htop | hntop
        · rw [htop, ENNReal.top_rpow_of_pos hp]; exact ENNReal.coe_lt_top
        · exact ENNReal.rpow_pos (pos_iff_ne_zero.mpr hfg_ne) hntop
      rw [h0, ENNReal.zero_rpow_of_pos (mul_pos hβ hp), div_eq_mul_inv, ENNReal.inv_zero,
        ENNReal.mul_top hpos.ne'] at hle_S
      exact hfin.ne (top_unique hle_S)
    simp [hfg0]
  · have hst_top := ne_top_of_le_ne_top hdiam.ne (Metric.edist_le_ediam_of_mem hs ht)
    have hmul := (ENNReal.div_le_iff_le_mul
      (.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) hst_top).ne')
      (.inl (ENNReal.rpow_ne_top_of_nonneg (mul_pos hβ hp).le hst_top))).mp hle_S
    calc edist (f s) (f t) = (edist (f s) (f t) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ (S * edist s t ^ ((β : ℝ) * p)) ^ (1 / p) := ENNReal.rpow_le_rpow hmul (by positivity)
      _ = S ^ (1 / p) * edist s t ^ (β : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_assoc, mul_one_div_cancel hp.ne', mul_one]

private lemma exists_dist_zero_holder_fixed {T Ω E : Type*} [PseudoEMetricSpace T]
    [SecondCountableTopology T] [Nonempty T] [MeasurableSpace Ω] [PseudoEMetricSpace E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    {X : T → Ω → E} {p q d : ℝ} {M c β : ℝ≥0}
    (hT : HasBoundedInternalCoveringNumber (Set.univ : Set T) c d)
    (hc : 0 < c) (hd : 0 < d) (hqd : d < q) (hX : IsAEKolmogorovProcess X P p q M)
    (hβ₀ : 0 < (β : ℝ)) (hβ : (β : ℝ) < (q - d) / p) (x₀ : E) :
    ∃ Y : T → Ω → E, (∀ t, ∀ᵐ ω ∂P, edist (hX.mk X t ω) (Y t ω) = 0) ∧ (∀ t, Measurable (Y t)) ∧
      IsLimitOfIndicator P X Y ∧ IsLimitOfIndicator P (hX.mk X) Y ∧
      (∀ ω, ∃ C : ℝ≥0, HolderWith C β (Y · ω)) := by
  classical
  let W : T → Ω → E := hX.mk X; have hW : IsKolmogorovProcess W P p q M := hX.IsKolmogorovProcess_mk
  have hp : 0 < p := hW.p_pos; let D : Set T := range (denseSeq T)
  have hD_count : D.Countable := countable_range _; have hD_dense : Dense D := denseRange_denseSeq T
  have hex_u : ∀ (t : T) (k : ℕ), ∃ s : D, edist (s : T) t < ((1 / 2 : ℝ≥0∞) ^ k) := fun t k ↦
    let ⟨y, hyB, hyD⟩ := hD_dense.inter_open_nonempty (Metric.eball t ((1 / 2 : ℝ≥0∞) ^ k))
      Metric.isOpen_eball ⟨t, Metric.mem_eball_self (ENNReal.pow_pos (by norm_num) _)⟩
    ⟨⟨y, hyD⟩, hyB⟩
  let u : T → ℕ → T := fun t k ↦ ((hex_u t k).choose : T)
  have hu_mem : ∀ t k, u t k ∈ D := fun t k ↦ ((hex_u t k).choose).2
  have hu_lim : ∀ t, Tendsto (fun k ↦ edist (u t k) t) atTop (𝓝 0) := fun t ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (fun _ ↦ zero_le)
      fun k ↦ (hex_u t k).choose_spec.le
  let S : Ω → ℝ≥0∞ := fun ω ↦
    ⨆ (s ∈ D) (t ∈ D), edist (W s ω) (W t ω) ^ p / edist s t ^ ((β : ℝ) * p)
  have hS_meas : Measurable S := Measurable.biSup _ hD_count fun _ _ ↦
    Measurable.biSup _ hD_count fun _ _ ↦ (hW.measurable_edist.pow_const p).div_const _
  have hS_int := (countable_kolmogorov_chentsov_isKolmogorovProcess hT hc hd hqd hW hβ₀ hβ
    hD_count).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  obtain ⟨N_null, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
    (ae_iff.mp ((ae_ball_iff hD_count).mpr fun s _ ↦ hX.ae_eq_mk s))
  let A : Set Ω := {ω | S ω < ⊤} \ N_null
  have hA_meas : MeasurableSet A := (measurableSet_lt hS_meas measurable_const).diff hN_meas
  have hA_null : P Aᶜ = 0 := by
    dsimp only [A]; rw [Set.sdiff_eq, compl_inter, compl_compl, compl_ofPred (fun ω ↦ S ω < ⊤)]
    exact measure_union_null (ae_iff.mp (ae_lt_top hS_meas hS_int.ne)) hN_zero
  have hdiam_D := (Metric.ediam_mono (subset_univ D)).trans_lt (hT.ediam_lt_top hd)
  have hβ_pos_nn : 0 < β := mod_cast hβ₀
  have hhold_D : ∀ ω ∈ A, ∃ C : ℝ≥0, HolderOnWith C β (W · ω) D := fun _ hω ↦
    ⟨_, holderOnWith_of_iSup_lt_top hdiam_D hp hβ₀ hω.1⟩
  let Y : T → Ω → E := fun t ω ↦ if ω ∈ A then hD_dense.extend (fun s : D ↦ W s.1 ω) t else x₀
  have hut_tendsto : ∀ t, Tendsto (u t) atTop (𝓝 t) := fun t ↦
    EMetric.tendsto_atTop.mpr fun ε hε ↦ eventually_atTop.mp ((tendsto_order.mp (hu_lim t)).2 ε hε)
  have hY_lim : ∀ ω ∈ A, ∀ t, Tendsto (fun k ↦ W (u t k) ω) atTop (𝓝 (Y t ω)) := fun ω hω t ↦ by
    simp only [Y, hω, ↓reduceIte]; obtain ⟨C, hC⟩ := hhold_D ω hω
    exact (hD_dense.extend_spec (uniformContinuousOn_iff_restrict.mp
      (hC.uniformContinuousOn hβ_pos_nn)) t).comp
      (tendsto_comap_iff.mpr (hut_tendsto t) : Tendsto (fun k ↦ (⟨u t k, hu_mem t k⟩ : D)) _ _)
  refine ⟨Y, fun t ↦ ?_, fun t ↦ measurable_of_tendsto_metrizable
      (f := fun k ↦ A.piecewise (W (u t k)) (fun _ ↦ x₀))
      (fun k ↦ Measurable.piecewise hA_meas (hW.measurable (u t k)) measurable_const)
      (tendsto_pi_nhds.mpr fun ω ↦ by
        by_cases hω : ω ∈ A; · simpa [Set.piecewise_eq_of_mem _ _ _ hω] using hY_lim ω hω t
        · simpa [Y, hω] using tendsto_const_nhds),
    isLimitOfIndicator_iff.mpr fun _ ↦ ⟨A, hA_meas, hA_null, x₀, u, hu_lim, fun ω hω t ↦ by
      have hXW_D : ∀ s ∈ D, X s ω = W s ω := fun s hs ↦ by
        by_contra hne; exact hω.2 (hN_sub fun h ↦ hne (h s hs))
      simpa [funext fun k ↦ hXW_D (u t k) (hu_mem t k)] using hY_lim ω hω t,
      fun ω hω _ ↦ by simp [Y, hω]⟩,
    isLimitOfIndicator_iff.mpr fun _ ↦
      ⟨A, hA_meas, hA_null, x₀, u, hu_lim, hY_lim, fun ω hω _ ↦ by simp [Y, hω]⟩, fun ω ↦ ?_⟩
  · obtain ⟨ns, hns_mono, hns_ae⟩ := ((hW.IsAEKolmogorovProcess.isContinuousInMeasureAt t).comp
      (hut_tendsto t)).exists_seq_tendsto_ae
    filter_upwards [hns_ae, mem_ae_iff.mpr hA_null] with ω hω_W hω_A
    exact edist_eq_zero_of_tendsto hω_W ((hY_lim ω hω_A t).comp hns_mono.tendsto_atTop)
  · by_cases hω : ω ∈ A
    · obtain ⟨C, hC⟩ := hhold_D ω hω; exact ⟨C, fun s t ↦ le_of_tendsto_of_tendsto'
        ((continuous_edist.tendsto _).comp ((hY_lim ω hω s).prodMk_nhds (hY_lim ω hω t)))
        (ENNReal.Tendsto.const_mul (((continuous_edist.tendsto _).comp
          ((hut_tendsto s).prodMk_nhds (hut_tendsto t))).ennrpow_const (β : ℝ))
          (.inr ENNReal.coe_ne_top)) fun k ↦ hC (u s k) (hu_mem s k) (u t k) (hu_mem t k)⟩
    · exact ⟨0, fun _ _ ↦ by simp [Y, hω]⟩

private lemma glue_dist_zero_seq {S T Ω E : Type*} [PseudoEMetricSpace S] [SeparableSpace S]
    [Nonempty S] [PseudoEMetricSpace T] [MeasurableSpace Ω] [PseudoEMetricSpace E]
    [MeasurableSpace E] {P : Measure Ω} {W : T → Ω → E} {X₀ : S → Ω → E}
    {φ : S → T} {p q : ℝ} {M : ℝ≥0} (hW : IsKolmogorovProcess W P p q M) (Y : ℕ → S → Ω → E)
    (hmod : ∀ n s, ∀ᵐ ω ∂P, edist (W (φ s) ω) (Y n s ω) = 0)
    (hmeas : ∀ n s, Measurable (Y n s)) (hlim_X₀ : IsLimitOfIndicator P X₀ (Y 0))
    (hlim : ∀ n, IsLimitOfIndicator P (fun s ↦ W (φ s)) (Y n))
    (hcont : ∀ n ω, Continuous (Y n · ω)) :
    ∃ (Z : S → Ω → E) (x₁ : E) (E_all : Set Ω),
      (∀ s, ∀ᵐ ω ∂P, edist (W (φ s) ω) (Z s ω) = 0) ∧ (∀ s, Measurable (Z s)) ∧
      IsLimitOfIndicator P X₀ Z ∧ (∀ ω, Continuous (Z · ω)) ∧
      (∀ ω ∈ E_all, ∀ n s, edist (Z s ω) (Y n s ω) = 0) ∧ (∀ ω ∉ E_all, ∀ s, Z s ω = x₁) := by
  classical
  obtain ⟨A₀, hA₀_meas, hA₀_null, x₁, u₀, hu₀, hlim₀, hconst₀⟩ :=
    isLimitOfIndicator_iff.mp hlim_X₀ inferInstance
  have hpair := fun n ↦ measurableSet_forall_edist_eq_zero_of_continuous_pullback hW (ι := id)
    (fun _ ↦ rfl) (hlim 0) (hlim n) (hcont 0) (hcont n) (hmod 0) (hmod n)
  let E_all : Set Ω := ⋂ n : ℕ, {ω | ∀ s, edist (Y 0 s ω) (Y n s ω) = 0}
  have hE_meas : MeasurableSet E_all := MeasurableSet.iInter fun n ↦ (hpair n).1
  have hE_null : P E_allᶜ = 0 := by rw [compl_iInter]; exact measure_iUnion_null fun n ↦ (hpair n).2
  let Z : S → Ω → E := fun s ↦ E_all.piecewise (Y 0 s) (fun _ ↦ x₁)
  refine ⟨Z, x₁, E_all, fun s ↦ ?_,
    fun s ↦ Measurable.piecewise hE_meas (hmeas 0 s) measurable_const,
    isLimitOfIndicator_iff.mpr fun _ ↦ ⟨A₀ ∩ E_all, hA₀_meas.inter hE_meas,
      compl_inter A₀ E_all ▸ measure_union_null hA₀_null hE_null, x₁, u₀, hu₀,
      fun ω hω s ↦ by simpa [Z, Set.piecewise_eq_of_mem _ _ _ hω.2] using hlim₀ ω hω.1 s,
      fun ω hω s ↦ by
        by_cases hE : ω ∈ E_all
        · simpa [Z, Set.piecewise_eq_of_mem _ _ _ hE] using hconst₀ ω (fun hA ↦ hω ⟨hA, hE⟩) s
        · simp [Z, Set.piecewise_eq_of_notMem _ _ _ hE]⟩,
    fun ω ↦ by
      by_cases hω : ω ∈ E_all; · simpa [Z, Set.piecewise_eq_of_mem _ _ _ hω] using hcont 0 ω
      · simpa [Z, Set.piecewise_eq_of_notMem _ _ _ hω] using continuous_const,
    fun ω hω n s ↦ by simpa [Z, Set.piecewise_eq_of_mem _ _ _ hω] using (mem_iInter.mp hω n) s,
    fun ω hω _ ↦ Set.piecewise_eq_of_notMem _ _ _ hω⟩
  filter_upwards [hmod 0 s, mem_ae_iff.mpr hE_null] with ω h0 hω
  simpa [Z, Set.piecewise_eq_of_mem _ _ _ hω] using h0

/-- Measurable version of the second part of the Kolmogorov–Chentsov theorem. -/
theorem exists_measurable_modification_holder {T Ω E : Type*} [PseudoEMetricSpace T]
    [SecondCountableTopology T] [MeasurableSpace Ω] [PseudoEMetricSpace E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → E}
    {p q d : ℝ} {M c : ℝ≥0} (hT : HasBoundedInternalCoveringNumber (Set.univ : Set T) c d)
    (hc : 0 < c) (hd : 0 < d) (hqd : d < q) (hX : IsAEKolmogorovProcess X P p q M) :
    ∃ Z : T → Ω → E, IsModification P X Z ∧ (∀ t, Measurable (Z t)) ∧
      IsLimitOfIndicator P X Z ∧ (∀ ω, Continuous (Z · ω)) ∧
      ∀ (ω : Ω) (β : ℝ≥0), 0 < (β : ℝ) → (β : ℝ) < (q - d) / p →
        ∃ C : ℝ≥0, HolderWith C β (Z · ω) := by
  classical
  rcases isEmpty_or_nonempty T with hEmpty | hTne
  · exact ⟨X, .rfl, fun t ↦ hEmpty.elim t,
      isLimitOfIndicator_iff.mpr fun hne ↦ (hEmpty.false hne.some).elim,
      fun _ ↦ continuous_iff_continuousAt.mpr fun t ↦ hEmpty.elim t,
      fun _ _ _ _ ↦ ⟨0, fun s ↦ hEmpty.elim s⟩⟩
  let x₀ : E := X hTne.some (nonempty_of_isProbabilityMeasure P).some
  let r_max : ℝ := (q - d) / p; have hr_pos : 0 < r_max := div_pos (sub_pos.mpr hqd) hX.p_pos
  let β_seq : ℕ → ℝ≥0 := fun n ↦ (((n + 1 : ℝ) / (n + 2 : ℝ)) * r_max).toNNReal
  have hβ_coe : ∀ n, (β_seq n : ℝ) = ((n + 1 : ℝ) / (n + 2 : ℝ)) * r_max :=
    fun _ ↦ Real.coe_toNNReal _ (by positivity)
  have hβ_pos : ∀ n, 0 < (β_seq n : ℝ) := fun n ↦ by rw [hβ_coe]; positivity
  have hβ_pos_nn : ∀ n, 0 < β_seq n := fun n ↦ mod_cast hβ_pos n
  have hβ_lt : ∀ n, (β_seq n : ℝ) < r_max := fun n ↦ by
    have : ((n + 1 : ℝ) / (n + 2 : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [hβ_coe]; nlinarith
  have hex_n := fun n ↦ exists_dist_zero_holder_fixed hT hc hd hqd hX (hβ_pos n) (hβ_lt n) x₀
  let Y_seq : ℕ → T → Ω → E := fun n ↦ (hex_n n).choose
  have hY_spec := fun n ↦ (hex_n n).choose_spec
  obtain ⟨Y₀, x₁, E_all, hY₀_mod_W, hY₀_meas, hY₀_lim_X, _, hY₀_eq, hY₀_off⟩ :=
    glue_dist_zero_seq (φ := id) hX.IsKolmogorovProcess_mk Y_seq (fun n ↦ (hY_spec n).1)
      (fun n ↦ (hY_spec n).2.1) (hY_spec 0).2.2.1 (fun n ↦ (hY_spec n).2.2.2.1)
      (fun n ω ↦ ((hY_spec n).2.2.2.2 ω).choose_spec.continuous (hβ_pos_nn n))
  obtain ⟨Z, hZ_mod, hYZ⟩ := exists_modification_of_edist_ae_zero (X := X) (Y₀ := Y₀) fun t ↦ by
    filter_upwards [hX.ae_eq_mk t, hY₀_mod_W t] with _ hXW hWY; rwa [hXW]
  have hdiam_univ := hT.ediam_lt_top hd
  have hZ_hold : ∀ (ω : Ω) (β : ℝ≥0), 0 < (β : ℝ) → (β : ℝ) < r_max →
      ∃ C : ℝ≥0, HolderWith C β (Z · ω) := fun ω β _ hβ_lt_r ↦ by
    by_cases hω : ω ∈ E_all
    · obtain ⟨n, hn⟩ := exists_nat_gt (r_max / (r_max - (β : ℝ)))
      have hβ_le_n : β ≤ β_seq n := by
        rw [← NNReal.coe_le_coe, hβ_coe, show ((n + 1 : ℝ) / (n + 2 : ℝ)) * r_max =
          r_max - r_max / ((n : ℝ) + 2) by field_simp; ring]
        have h1 : r_max < ((n : ℝ) + 2) * (r_max - (β : ℝ)) :=
          (div_lt_iff₀ (sub_pos.mpr hβ_lt_r)).mp (by linarith)
        have h2 : r_max / ((n : ℝ) + 2) < r_max - (β : ℝ) :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith)
        linarith
      obtain ⟨C, hC⟩ := (hY_spec n).2.2.2.2 ω
      exact ⟨_, holderOnWith_univ.mp (holderOnWith_mono_exponent hdiam_univ
        (holderOnWith_of_edist_eq_zero (hC.holderOnWith Set.univ) fun t _ ↦
          (edist_eq_of_edist_eq_zero (edist_comm (Y₀ t ω) _ ▸ hY₀_eq ω hω n t)
            (edist_comm (Y₀ t ω) _ ▸ hYZ t ω)).trans (edist_self _)) hβ_le_n)⟩
    · refine ⟨0, holderOnWith_univ.mp (holderOnWith_of_edist_eq_zero (f := fun _ ↦ x₁)
        ((HolderWith.const (y := x₁)).holderOnWith Set.univ) fun t _ ↦ ?_)⟩
      simpa [hY₀_off ω hω t] using hYZ t ω
  exact ⟨Z, hZ_mod, fun t ↦ measurable_of_edist_eq_zero (hY₀_meas t) (hYZ t),
    isLimitOfIndicator_of_edist_eq_zero hY₀_lim_X hYZ,
    fun ω ↦ (hZ_hold ω (β_seq 0) (hβ_pos 0) (hβ_lt 0)).choose_spec.continuous (hβ_pos_nn 0),
    hZ_hold⟩

/-- Second part of the Kolmogorov–Chentsov theorem (without a measurable structure on `E`). -/
theorem exists_modification_holder {T Ω E : Type*} [PseudoEMetricSpace T]
    [SecondCountableTopology T] [MeasurableSpace Ω] [PseudoEMetricSpace E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → E} {p q d : ℝ} {M c : ℝ≥0}
    (hT : HasBoundedInternalCoveringNumber (Set.univ : Set T) c d)
    (hc : 0 < c) (hd : 0 < d) (hqd : d < q) (hX : IsAEKolmogorovProcess X P p q M) :
    ∃ Z : T → Ω → E, IsModification P X Z ∧ (∀ ω, Continuous (Z · ω)) ∧
      ∀ (ω : Ω) (β : ℝ≥0), 0 < (β : ℝ) → (β : ℝ) < (q - d) / p →
        ∃ C : ℝ≥0, HolderWith C β (Z · ω) := by
  let _ : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  exact let ⟨Z, hmod, _, _, hcont, hhold⟩ :=
    exists_measurable_modification_holder hT hc hd hqd hX; ⟨Z, hmod, hcont, hhold⟩

/-! ### Localized Kolmogorov–Chentsov modification theorem across exponent families -/

private lemma hasBoundedInternalCoveringNumber_univ_subtype {T : Type*} [PseudoEMetricSpace T]
    {A : Set T} {c : ℝ≥0} {d : ℝ} (hA : HasBoundedInternalCoveringNumber A c d) :
    HasBoundedInternalCoveringNumber (Set.univ : Set A) c d := by
  rw [hasBoundedInternalCoveringNumber_iff] at hA ⊢; intro ε hε hdiam
  have himg : ((↑) '' (Set.univ : Set A) : Set T) = A := by simp
  rw [(isometry_subtype_coe.coveringNumber_image' Subtype.val_injective.injOn).symm.trans
    (congrArg (Metric.coveringNumber ε) himg)]
  exact hA ε hε (((isometry_subtype_coe.ediam_image (Set.univ : Set A)).symm.trans
    (congrArg Metric.ediam himg)) ▸ hdiam)

/-- Measurable localized Kolmogorov–Chentsov theorem across an increasing open cover `U` of `T`
and a countable family of Kolmogorov moment exponents `(p m, q m)`. -/
theorem exists_measurable_modification_holder_iSup {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → E}
    {U : ℕ → Set T} (hU_mono : Monotone U) (hU_open : ∀ n, IsOpen (U n))
    (hU_cov : (⋃ n, U n) = Set.univ) {c : ℕ → ℝ≥0} {d : ℝ} (hc : ∀ n, 0 < c n) (hd : 0 < d)
    (hcov : ∀ n, HasBoundedInternalCoveringNumber (U n) (c n) d)
    {p q : ℕ → ℝ} (hp : ∀ m, 0 < p m) (hq : ∀ m, d < q m)
    (hX : ∀ m, ∃ M : ℝ≥0, IsAEKolmogorovProcess X P (p m) (q m) M) :
    ∃ Y : T → Ω → E, IsModification P X Y ∧
      (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) →
        ((γ : ℝ) : EReal) < (⨆ m : ℕ, (((q m - d) / p m : ℝ) : EReal)) →
        MemHolderLocally γ (Y · ω)) := by
  classical
  rcases isEmpty_or_nonempty T with hEmpty | hTne
  · exact ⟨X, .rfl, fun t ↦ hEmpty.elim t, fun _ ↦ continuous_iff_continuousAt.mpr fun t ↦
      hEmpty.elim t, fun _ _ _ _ t ↦ hEmpty.elim t⟩
  let x₀ : E := X hTne.some (nonempty_of_isProbabilityMeasure P).some
  let W : T → Ω → E := (hX 0).choose_spec.mk X
  have hXW : ∀ t, X t =ᵐ[P] W t := (hX 0).choose_spec.ae_eq_mk
  have hW : ∀ m, IsKolmogorovProcess W P (p m) (q m) (hX m).choose := fun m ↦
    ⟨(hX 0).choose_spec.IsKolmogorovProcess_mk.measurablePair, fun s t ↦ by
      rw [lintegral_congr_ae (by filter_upwards [hXW s, hXW t] with _ hs ht; rw [← hs, ← ht])]
      exact (hX m).choose_spec.kolmogorovCondition s t, hp m, hd.trans (hq m)⟩
  have hex_nm (n m : ℕ) :=
    let _ : SecondCountableTopology (U n) := ((hcov n).isSeparable hd.le).secondCountableTopology
    exists_measurable_modification_holder
      (hasBoundedInternalCoveringNumber_univ_subtype (hcov n)) (hc n) hd (hq m)
      ((hW m).restrict (U n)).IsAEKolmogorovProcess
  have hex_n : ∀ n : ℕ, ∃ Y_n : U n → Ω → E,
      (∀ s : U n, ∀ᵐ ω ∂P, edist (W s.1 ω) (Y_n s ω) = 0) ∧ (∀ s : U n, Measurable (Y_n s)) ∧
      IsLimitOfIndicator P (fun s : U n ↦ W s.1) Y_n ∧ (∀ ω, Continuous (Y_n · ω)) ∧
      ∀ (ω : Ω) (m : ℕ) (β : ℝ≥0), 0 < (β : ℝ) → (β : ℝ) < (q m - d) / p m →
        ∃ C : ℝ≥0, HolderWith C β (Y_n · ω) := fun n ↦ by
    have : SeparableSpace (U n) := ((hcov n).isSeparable hd.le).separableSpace
    rcases isEmpty_or_nonempty (U n) with hEmp | _
    · exact ⟨fun s ↦ hEmp.elim s, fun s ↦ hEmp.elim s, fun s ↦ hEmp.elim s,
        isLimitOfIndicator_iff.mpr fun hne ↦ (hEmp.false hne.some).elim,
        fun _ ↦ continuous_iff_continuousAt.mpr fun s ↦ hEmp.elim s,
        fun _ _ _ _ _ ↦ ⟨0, fun s ↦ hEmp.elim s⟩⟩
    let Z_m : ℕ → U n → Ω → E := fun m ↦ (hex_nm n m).choose
    have hZ_spec := fun m ↦ (hex_nm n m).choose_spec
    obtain ⟨Y_n, _, E_n, hYn_mod, hYn_meas, hYn_lim, hYn_cont, hYn_eq, hYn_off⟩ :=
      glue_dist_zero_seq (hW 0) Z_m (fun m s ↦ by
        filter_upwards [ProbabilityTheory.isModification_iff.mp (hZ_spec m).1 s] with _ hω
        dsimp only [Z_m]; rw [hω, edist_self]) (fun m ↦ (hZ_spec m).2.1)
        (hZ_spec 0).2.2.1 (fun m ↦ (hZ_spec m).2.2.1) (fun m ↦ (hZ_spec m).2.2.2.1)
    refine ⟨Y_n, hYn_mod, hYn_meas, hYn_lim, hYn_cont, fun ω m β hβ0 hβ ↦ ?_⟩
    by_cases hω : ω ∈ E_n
    · obtain ⟨C, hC⟩ := (hZ_spec m).2.2.2.2 ω β hβ0 hβ
      exact ⟨C, holderOnWith_univ.mp (holderOnWith_of_edist_eq_zero (hC.holderOnWith Set.univ)
        fun s _ ↦ edist_comm (Z_m m s ω) (Y_n s ω) ▸ hYn_eq ω hω m s)⟩
    · exact ⟨0, fun _ _ ↦ by simp [hYn_off ω hω]⟩
  let Y_n : ∀ n, U n → Ω → E := fun n ↦ (hex_n n).choose
  have hYn_spec := fun n ↦ (hex_n n).choose_spec
  have hpair_le {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :=
    let _ : SeparableSpace (U n₁) := ((hcov n₁).isSeparable hd.le).separableSpace
    measurableSet_forall_edist_eq_zero_of_continuous_pullback (hW 0)
      (φ₁ := Subtype.val) (φ₂ := Subtype.val) (ι := Set.inclusion (hU_mono hle))
      (fun _ ↦ rfl) (hYn_spec n₁).2.2.1 (hYn_spec n₂).2.2.1 (hYn_spec n₁).2.2.2.1
      (fun ω ↦ ((hYn_spec n₂).2.2.2.1 ω).comp (continuous_inclusion (hU_mono hle)))
      (hYn_spec n₁).1 (hYn_spec n₂).1
  let E_all : Set Ω := ⋂ (n₁ : ℕ) (n₂ : ℕ) (hle : n₁ ≤ n₂),
    {ω | ∀ s : U n₁, edist (Y_n n₁ s ω) (Y_n n₂ (Set.inclusion (hU_mono hle) s) ω) = 0}
  have hE_meas : MeasurableSet E_all := MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun hle ↦ (hpair_le hle).1
  have hE_null : P E_allᶜ = 0 := by
    simp only [E_all, compl_iInter]; exact measure_iUnion_null fun _ ↦
      measure_iUnion_null fun _ ↦ measure_iUnion_null fun hle ↦ (hpair_le hle).2
  have hex_idx : ∀ t : T, ∃ n, t ∈ U n := fun t ↦ mem_iUnion.mp (hU_cov.symm ▸ mem_univ t)
  let n₀ : T → ℕ := fun t ↦ Nat.find (hex_idx t)
  have hn₀_mem : ∀ t : T, t ∈ U (n₀ t) := fun t ↦ Nat.find_spec (hex_idx t)
  let Y_tilde : T → Ω → E := fun t ↦ E_all.piecewise (Y_n (n₀ t) ⟨t, hn₀_mem t⟩) (fun _ ↦ x₀)
  have hYt_agree : ∀ ω ∈ E_all, ∀ (N : ℕ) (s : U N), edist (Y_tilde s.1 ω) (Y_n N s ω) = 0 := by
    intro ω hω N s; let n₁ := n₀ s.1; let n₂ := max n₁ N
    have he₁ := (((mem_iInter.mp hω n₁ |> mem_iInter.mp) n₂ |> mem_iInter.mp) (le_max_left n₁ N))
      ⟨s.1, hn₀_mem s.1⟩
    have he₂ := (((mem_iInter.mp hω N |> mem_iInter.mp) n₂ |> mem_iInter.mp) (le_max_right n₁ N)) s
    simpa only [Y_tilde, Set.piecewise_eq_of_mem _ _ _ hω] using
      (edist_eq_of_edist_eq_zero he₁ he₂).trans (edist_self _)
  obtain ⟨Y, hY_mod, hYYt⟩ := exists_modification_of_edist_ae_zero (X := X) (Y₀ := Y_tilde)
    fun t ↦ by
      filter_upwards [hXW t, (hYn_spec (n₀ t)).1 ⟨t, hn₀_mem t⟩, mem_ae_iff.mpr hE_null]
        with ω h1 h2 hE; simpa [Y_tilde, Set.piecewise_eq_of_mem _ _ _ hE, h1] using h2
  have hY_loc : ∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) →
      ((γ : ℝ) : EReal) < (⨆ m : ℕ, (((q m - d) / p m : ℝ) : EReal)) →
      MemHolderLocally γ (Y · ω) := fun ω γ hγ0 hγ_lt ↦ by
    obtain ⟨m, hm⟩ := lt_iSup_iff.mp hγ_lt; rw [memHolderLocally_iff]; intro t
    refine ⟨U (n₀ t), (hU_open (n₀ t)).mem_nhds (hn₀_mem t), memHolderOn_iff.mpr ?_⟩
    by_cases hω : ω ∈ E_all
    · obtain ⟨C, hC⟩ := (hYn_spec (n₀ t)).2.2.2.2 ω m γ hγ0 (EReal.coe_lt_coe_iff.mp hm)
      refine ⟨C, fun x hx y hy ↦ ?_⟩
      have hx0 := (edist_eq_of_edist_eq_zero (edist_comm (Y_tilde x ω) (Y x ω) ▸ hYYt x ω)
        (edist_self _)).trans (hYt_agree ω hω (n₀ t) ⟨x, hx⟩)
      have hy0 := (edist_eq_of_edist_eq_zero (edist_comm (Y_tilde y ω) (Y y ω) ▸ hYYt y ω)
        (edist_self _)).trans (hYt_agree ω hω (n₀ t) ⟨y, hy⟩)
      rw [edist_eq_of_edist_eq_zero hx0 hy0]; exact hC ⟨x, hx⟩ ⟨y, hy⟩
    · refine ⟨0, holderOnWith_of_edist_eq_zero (f := fun _ ↦ x₀)
        ((HolderWith.const (y := x₀)).holderOnWith (U (n₀ t))) fun x _ ↦ ?_⟩
      simpa [Y_tilde, Set.piecewise_eq_of_notMem _ _ _ hω] using hYYt x ω
  refine ⟨Y, hY_mod, fun t ↦ measurable_of_edist_eq_zero
    (Measurable.piecewise hE_meas ((hYn_spec (n₀ t)).2.1 _) measurable_const) (hYYt t),
    fun ω ↦ ?_, hY_loc⟩
  let γ₀ : ℝ≥0 := (((q 0 - d) / p 0) / 2).toNNReal
  have hq0 : 0 < (q 0 - d) / p 0 := div_pos (sub_pos.mpr (hq 0)) (hp 0)
  have hγ₀_coe : (γ₀ : ℝ) = ((q 0 - d) / p 0) / 2 := Real.coe_toNNReal _ (by positivity)
  have hγ₀_pos : 0 < (γ₀ : ℝ) := by rw [hγ₀_coe]; positivity
  exact (hY_loc ω γ₀ hγ₀_pos (lt_iSup_iff.mpr ⟨0, EReal.coe_lt_coe_iff.mpr
    (by rw [hγ₀_coe]; linarith)⟩)).continuous (mod_cast hγ₀_pos)

/-- Localized Kolmogorov–Chentsov theorem (without a measurable structure on `E`). -/
theorem exists_modification_holder_iSup {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : T → Ω → E} {U : ℕ → Set T} (hU_mono : Monotone U)
    (hU_open : ∀ n, IsOpen (U n)) (hU_cov : (⋃ n, U n) = Set.univ) {c : ℕ → ℝ≥0} {d : ℝ}
    (hc : ∀ n, 0 < c n) (hd : 0 < d) (hcov : ∀ n, HasBoundedInternalCoveringNumber (U n) (c n) d)
    {p q : ℕ → ℝ} (hp : ∀ m, 0 < p m) (hq : ∀ m, d < q m)
    (hX : ∀ m, ∃ M : ℝ≥0, IsAEKolmogorovProcess X P (p m) (q m) M) :
    ∃ Y : T → Ω → E, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) →
        ((γ : ℝ) : EReal) < (⨆ m : ℕ, (((q m - d) / p m : ℝ) : EReal)) →
        MemHolderLocally γ (Y · ω)) := by
  let _ : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  obtain ⟨Y, hmod, _, hcont, hloc⟩ := exists_measurable_modification_holder_iSup hU_mono hU_open
    hU_cov hc hd hcov hp hq hX; exact ⟨Y, hmod, hcont, hloc⟩

/-! ### Classical `[0, 1]` specialization and non-degenerate witness -/

/-- The compact interval `[0, R]` in `ℝ≥0` (as a subtype) has bounded internal covering number
`(R, 1)`. -/
theorem hasBoundedInternalCoveringNumber_univ_Icc_nnreal (R : ℝ≥0) :
    HasBoundedInternalCoveringNumber (Set.univ : Set (Set.Icc (0 : ℝ≥0) R)) R 1 :=
  hasBoundedInternalCoveringNumber_univ_subtype (hasBoundedInternalCoveringNumber_Icc_nnreal R)

/-- Classical Kolmogorov–Chentsov theorem on the unit interval `[0, 1] ⊆ ℝ≥0`, yielding both the
countable-set Hölder moment inequality and a continuous Hölder modification for every exponent
`0 < γ < (q - 1) / p`. -/
theorem kolmogorov_chentsov_unitInterval_nnreal {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set.Icc (0 : ℝ≥0) 1 → Ω → E} {p q : ℝ} {M : ℝ≥0} (hq : 1 < q)
    (hX : IsAEKolmogorovProcess X P p q M) :
    (∀ (β : ℝ), 0 < β → β < (q - 1) / p → ∀ {T' : Set (Set.Icc (0 : ℝ≥0) 1)}, T'.Countable →
      ∫⁻ ω, (⨆ (s ∈ T') (t ∈ T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)) ∂P ≤
        (M : ℝ≥0∞) * ENNReal.ofReal
          (kolmogorovChentsovConst (Metric.ediam (Set.univ : Set (Set.Icc (0 : ℝ≥0) 1))).toReal
            1 1 p q β)) ∧
    (∃ Y : Set.Icc (0 : ℝ≥0) 1 → Ω → E, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      ∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p →
        ∃ C : ℝ≥0, HolderWith C γ (Y · ω)) := by
  have hT := hasBoundedInternalCoveringNumber_univ_Icc_nnreal 1
  exact ⟨fun _ hβ₀ hβ _ hT' ↦
      countable_kolmogorov_chentsov hT zero_lt_one zero_lt_one hq hX hβ₀ hβ hT',
    exists_modification_holder hT zero_lt_one zero_lt_one hq hX⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `HasBoundedInternalCoveringNumber`,
`IsKolmogorovProcess`, and `exists_modification_holder` on `[0, 1] ⊆ ℝ≥0` via a Rademacher-scaled
linear process. -/
theorem exists_kolmogorov_chentsov_witness :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : Set.Icc (0 : ℝ≥0) 1 → ℝ → ℝ),
      HasBoundedInternalCoveringNumber (Set.univ : Set (Set.Icc (0 : ℝ≥0) 1)) 1 1 ∧
      IsKolmogorovProcess X P 2 2 1 ∧
      (∀ ω : ℝ, ω ≠ 0 → X ⟨0, by simp⟩ ω ≠ X ⟨1, by simp⟩ ω) ∧
      (∃ Z : Set.Icc (0 : ℝ≥0) 1 → ℝ → ℝ, IsModification P X Z ∧
        (∀ ω, Continuous (Z · ω)) ∧
        ∀ (ω : ℝ) (β : ℝ≥0), 0 < (β : ℝ) → (β : ℝ) < (2 - 1) / 2 →
          ∃ C : ℝ≥0, HolderWith C β (Z · ω)) := by
  let P : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one, ENNReal.add_halves]⟩
  let X : Set.Icc (0 : ℝ≥0) 1 → ℝ → ℝ := fun t ω ↦ (t.1 : ℝ) * ω
  have hX : IsKolmogorovProcess X P 2 2 1 := by
    refine IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun s ↦ measurable_const.mul measurable_id) (fun s t ↦ ?_) (by norm_num) (by norm_num)
    have hneg : edist ((s.1 : ℝ) * (-1)) ((t.1 : ℝ) * (-1)) = edist s t := by
      rw [mul_neg_one, mul_neg_one, edist_neg_neg]; rfl
    have hpos : edist ((s.1 : ℝ) * 1) ((t.1 : ℝ) * 1) = edist s t := by
      rw [mul_one, mul_one]; rfl
    simp only [P, X, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac,
      hneg, hpos, ENNReal.coe_one, one_mul]
    rw [← add_mul, ENNReal.add_halves, one_mul]
  exact ⟨P, hP, X, hasBoundedInternalCoveringNumber_univ_Icc_nnreal 1, hX,
    fun ω hω h ↦ hω (by simpa [X] using h.symm),
    (kolmogorov_chentsov_unitInterval_nnreal (by norm_num : (1 : ℝ) < 2)
      hX.IsAEKolmogorovProcess).2⟩

end Papers.arxiv_2511_20118
