module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, "Solving a Research Problem
   in Mathematical Statistics with AI Assistance", arXiv:2511.18828v3,
   https://arxiv.org/abs/2511.18828v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import Papers.arxiv_2511_18828.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2511_18828.DynamicWasserstein
import Papers.arxiv_2511_18828.UpperBound
import Papers.arxiv_2511_18828.SmoothPerturbations

/-!
# 1D Dynamic `W_2` Prefactor and `s' > s` Hölder Minimax Counterexamples (`arXiv:2511.18828`)

Provides compiling Lean disproofs under standard Lean axioms for:
1. The printed prefactor `2 c_I` in the boxed one-dimensional transcript extract
   (`GPT.tex:472, 474, 493`), together with a direct verification that the same counterexample
   densities satisfy the sharp repaired prefactor `2 / c_I`
   (`Papers.arxiv_2511_18828.local_wassersteinTwo_sq_le_oneDim`, matching Lemma 3.2
   at `GPT.tex:519`).
2. The unrestricted `s' > s` minimax rate lower bound for `holderMinimaxRisk` (`GPT.tex:211`,
   Footnote 4, and `GPT.tex:234-247`), proving that omitting `hs' : s' ≤ s` from
   `holderMinimaxRisk_lower_bound` yields a strictly faster `O(n ^ (-4 / 5))` minimax risk for
   `(p, s, s', q, r) = (1, 1, 2, 2, 2)` when `0 ≤ ε ≤ n⁻¹ ^ 3`.

See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_18828

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

private noncomputable def ceQ : ℝ → ℝ :=
  (Icc (-2 : ℝ) 2).indicator fun _ ↦ (1 / 4 : ℝ)

private noncomputable def ceG₁ : ℝ → ℝ :=
  (Ico (-1 : ℝ) 0).indicator fun _ ↦ (1 / 8 : ℝ)

private noncomputable def ceG₂ : ℝ → ℝ :=
  (Icc (0 : ℝ) 1).indicator fun _ ↦ -(1 / 8 : ℝ)

private noncomputable def ceG (x : ℝ) : ℝ := ceG₁ x + ceG₂ x

private noncomputable def cePrim (x : ℝ) : ℝ := ∫ t in (-2 : ℝ)..x, ceG t

private noncomputable def cePhi (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma ceQ_nonneg (x : ℝ) : 0 ≤ ceQ x :=
  indicator_nonneg (fun _ _ ↦ by norm_num) x

private lemma integrable_ceQ : Integrable ceQ volume :=
  (integrableOn_const (C := (1 / 4 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
    measurableSet_Icc

private lemma integral_ceQ : ∫ x, ceQ x = 1 := by
  simp [ceQ, integral_indicator measurableSet_Icc]
  norm_num

private lemma ceQ_ge_on_I {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) : (1 / 4 : ℝ) ≤ ceQ x := by
  simp [ceQ, hx]

private lemma integrable_ceG₁ : Integrable ceG₁ volume :=
  (integrableOn_const (C := (1 / 8 : ℝ)) (hs := measure_Ico_lt_top.ne)).integrable_indicator
    measurableSet_Ico

private lemma integrable_ceG₂ : Integrable ceG₂ volume :=
  (integrableOn_const (C := -(1 / 8 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
    measurableSet_Icc

private lemma integrable_ceG : Integrable ceG volume :=
  integrable_ceG₁.add integrable_ceG₂

private lemma ceG_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Icc (-2 : ℝ) 2) : ceG x = 0 := by
  have h1 : ceG₁ x = 0 := indicator_of_notMem (fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩) _
  have h2 : ceG₂ x = 0 := indicator_of_notMem (fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩) _
  simp [ceG, h1, h2]

private lemma integral_ceG : ∫ x, ceG x = 0 := by
  change ∫ x, (ceG₁ x + ceG₂ x) = 0
  rw [integral_add integrable_ceG₁ integrable_ceG₂]
  simp [ceG₁, ceG₂, integral_indicator measurableSet_Ico, integral_indicator measurableSet_Icc]

private lemma abs_ceG_le (x : ℝ) : |ceG x| ≤ (1 / 4 : ℝ) / 2 := by
  have h1 : |ceG₁ x| ≤ 1 / 8 := by by_cases hx : x ∈ Ico (-1 : ℝ) 0 <;> simp [ceG₁, hx]
  have h2 : |ceG₂ x| ≤ 1 / 8 := by by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [ceG₂, hx]
  by_cases hx1 : x ∈ Ico (-1 : ℝ) 0
  · have hx2 : x ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt.mpr h.1 hx1.2
    simp [ceG, ceG₁, ceG₂, hx1, hx2]; norm_num
  · have h10 : ceG₁ x = 0 := indicator_of_notMem hx1 _
    calc |ceG x| = |ceG₂ x| := by simp [ceG, h10]
      _ ≤ (1 / 4 : ℝ) / 2 := by linarith

private lemma ceG_eq_zero_of_lt {t : ℝ} (ht : t < -1) : ceG t = 0 := by
  have h1 : ceG₁ t = 0 := indicator_of_notMem (s := Ico (-1 : ℝ) 0) (fun h ↦ not_lt.mpr h.1 ht) _
  have h2 : ceG₂ t = 0 := indicator_of_notMem (s := Icc (0 : ℝ) 1) (fun h ↦ by linarith [h.1]) _
  simp [ceG, h1, h2]

private lemma ceG_eq_zero_of_gt {t : ℝ} (ht : 1 < t) : ceG t = 0 := by
  have h1 : ceG₁ t = 0 := indicator_of_notMem (s := Ico (-1 : ℝ) 0) (fun h ↦ by linarith [h.2]) _
  have h2 : ceG₂ t = 0 := indicator_of_notMem (s := Icc (0 : ℝ) 1) (fun h ↦ not_lt.mpr h.2 ht) _
  simp [ceG, h1, h2]

private lemma cePrim_left {x : ℝ} (hx : x ≤ -1) : cePrim x = 0 := by
  have hcongr : ∀ᵐ t ∂volume, t ∈ uIoc (-2 : ℝ) x → ceG t = 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (-1 : ℝ))] with t htm1 ht
    rcases mem_uIoc.mp ht with ⟨_, htx⟩ | ⟨ht2, _⟩
    · exact ceG_eq_zero_of_lt (lt_of_le_of_ne (le_trans htx hx) htm1)
    · exact ceG_eq_zero_of_lt (by linarith)
  rw [cePrim, intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]

private lemma cePrim_mid1 {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) : cePrim x = (x + 1) / 8 := by
  have hab := fun u v ↦ integrable_ceG.intervalIntegrable (a := u) (b := v)
  have hsplit : cePrim x = cePrim (-1) + ∫ t in (-1 : ℝ)..x, ceG t :=
    (intervalIntegral.integral_add_adjacent_intervals (hab _ _) (hab _ _)).symm
  rw [hsplit, cePrim_left le_rfl, zero_add]
  have hcongr : ∀ᵐ t ∂volume, t ∈ uIoc (-1 : ℝ) x → ceG t = 1 / 8 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht0 ht
    rw [uIoc_of_le hx.1, mem_Ioc] at ht
    have ht_lt : t < 0 := lt_of_le_of_ne (le_trans ht.2 hx.2) ht0
    have h1 : ceG₁ t = 1 / 8 := indicator_of_mem (s := Ico (-1 : ℝ) 0) ⟨ht.1.le, ht_lt⟩ _
    have h2 : ceG₂ t = 0 :=
      indicator_of_notMem (s := Icc (0 : ℝ) 1) (fun h ↦ not_lt.mpr h.1 ht_lt) _
    simp [ceG, h1, h2]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma cePrim_one : cePrim 1 = 0 := by
  have hab := fun u v ↦ integrable_ceG.intervalIntegrable (a := u) (b := v)
  have hsplit : cePrim 1 = cePrim 0 + ∫ t in (0 : ℝ)..1, ceG t :=
    (intervalIntegral.integral_add_adjacent_intervals (hab _ _) (hab _ _)).symm
  rw [hsplit, cePrim_mid1 ⟨by norm_num, le_rfl⟩]
  have hcongr : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ceG t = -(1 / 8) :=
    ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le zero_le_one, mem_Ioc] at ht
      have h1 : ceG₁ t = 0 :=
        indicator_of_notMem (s := Ico (-1 : ℝ) 0) (fun h ↦ by linarith [ht.1, h.2]) _
      have h2 : ceG₂ t = -(1 / 8) := indicator_of_mem (s := Icc (0 : ℝ) 1) ⟨ht.1.le, ht.2⟩ _
      simp [ceG, h1, h2]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

private lemma cePrim_right {x : ℝ} (hx : 1 ≤ x) : cePrim x = 0 := by
  have hab := fun u v ↦ integrable_ceG.intervalIntegrable (a := u) (b := v)
  have hsplit : cePrim x = cePrim 1 + ∫ t in (1 : ℝ)..x, ceG t :=
    (intervalIntegral.integral_add_adjacent_intervals (hab _ _) (hab _ _)).symm
  rw [hsplit, cePrim_one, zero_add]
  have hcongr : ∀ᵐ t ∂volume, t ∈ uIoc (1 : ℝ) x → ceG t = 0 :=
    ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hx, mem_Ioc] at ht
      exact ceG_eq_zero_of_gt ht.1
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]

private lemma cePrim_mid2 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cePrim x = (1 - x) / 8 := by
  have hab := fun u v ↦ integrable_ceG.intervalIntegrable (a := u) (b := v)
  have hsplit : cePrim 1 = cePrim x + ∫ t in x..1, ceG t :=
    (intervalIntegral.integral_add_adjacent_intervals (hab _ _) (hab _ _)).symm
  have hcongr : ∀ᵐ t ∂volume, t ∈ uIoc x (1 : ℝ) → ceG t = -(1 / 8) :=
    ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hx.2, mem_Ioc] at ht
      have h1 : ceG₁ t = 0 :=
        indicator_of_notMem (s := Ico (-1 : ℝ) 0) (fun h ↦ by linarith [hx.1, ht.1, h.2]) _
      have h2 : ceG₂ t = -(1 / 8) :=
        indicator_of_mem (s := Icc (0 : ℝ) 1) ⟨hx.1.trans ht.1.le, ht.2⟩ _
      simp [ceG, h1, h2]
  rw [cePrim_one, intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
    smul_eq_mul] at hsplit
  linarith

private lemma integral_cePrim_sq_le : ∫ x, cePrim x ^ 2 ≤ 5 / 256 := by
  have hG2_int : Integrable (fun x ↦ cePrim x ^ 2) volume :=
    ((intervalIntegral.continuous_primitive (fun _ _ ↦ integrable_ceG.intervalIntegrable)
      (-2)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (f := fun x ↦ cePrim x ^ 2)
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ by
          by_contra hnot; simp only [mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with hlt | hgt
          · exact Function.mem_support.mp hx (by simp [cePrim_left hlt.le])
          · exact Function.mem_support.mp hx (by simp [cePrim_right hgt.le]))
  have hsupp_eq : ∫ x, cePrim x ^ 2 = ∫ x in Ioc (-1 : ℝ) 1, cePrim x ^ 2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hle | hgt
    · rw [cePrim_left hle]; norm_num
    · rw [cePrim_right hgt.le]; norm_num
  rw [hsupp_eq, ← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ -1 / 2) (by norm_num),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hG2_int.integrableOn hG2_int.integrableOn,
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) (by norm_num),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hG2_int.integrableOn hG2_int.integrableOn]
  have hb1 : ∫ x in Ioc (-1 : ℝ) (-1 / 2), cePrim x ^ 2 ≤ (1 / 2 : ℝ) * (1 / 256) :=
    (setIntegral_mono_on hG2_int.integrableOn
      (integrableOn_const (C := (1 / 256 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun x hx ↦ by
        rw [cePrim_mid1 ⟨hx.1.le, by linarith [hx.2]⟩]
        have h1 : 0 ≤ (x + 1) / 8 := by linarith [hx.1]
        have h2 : (x + 1) / 8 ≤ 1 / 16 := by linarith [hx.2]
        nlinarith).trans_eq
      (by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
        norm_num)
  have hb2 : ∫ x in Ioc (-1 / 2 : ℝ) (1 / 2), cePrim x ^ 2 ≤ (1 : ℝ) * (1 / 64) :=
    (setIntegral_mono_on hG2_int.integrableOn
      (integrableOn_const (C := (1 / 64 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun x hx ↦ by
        by_cases hx0 : x ≤ 0
        · rw [cePrim_mid1 ⟨by linarith [hx.1], hx0⟩]
          have h1 : 0 ≤ (x + 1) / 8 := by linarith [hx.1]
          have h2 : (x + 1) / 8 ≤ 1 / 8 := by linarith
          nlinarith
        · rw [cePrim_mid2 ⟨by linarith, by linarith [hx.2]⟩]
          have h1 : 0 ≤ (1 - x) / 8 := by linarith [hx.2]
          have h2 : (1 - x) / 8 ≤ 1 / 8 := by linarith
          nlinarith).trans_eq
      (by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
        norm_num)
  have hb3 : ∫ x in Ioc (1 / 2 : ℝ) 1, cePrim x ^ 2 ≤ (1 / 2 : ℝ) * (1 / 256) :=
    (setIntegral_mono_on hG2_int.integrableOn
      (integrableOn_const (C := (1 / 256 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun x hx ↦ by
        rw [cePrim_mid2 ⟨by linarith [hx.1], hx.2⟩]
        have h1 : 0 ≤ (1 - x) / 8 := by linarith [hx.2]
        have h2 : (1 - x) / 8 ≤ 1 / 16 := by linarith [hx.1]
        nlinarith).trans_eq
      (by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
        norm_num)
  linarith

private lemma cePhi_eq_clamp (x : ℝ) :
    cePhi x = if x ≤ -1 then -1 else if x ≤ 1 then x else 1 := by
  dsimp only [cePhi]
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left h1]
  · rw [min_eq_right h2, max_eq_right (not_le.mp h1).le]
  · rw [min_eq_left (not_le.mp h2).le, max_eq_right (by norm_num)]

private lemma cePhi_lip (x y : ℝ) : |cePhi x - cePhi y| ≤ |x - y| := by
  rw [cePhi_eq_clamp x, cePhi_eq_clamp y]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma cePhi_bdd (x : ℝ) : |cePhi x| ≤ 1 := by
  rw [cePhi_eq_clamp x]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma integral_cePhi_mul_ceG : ∫ x, cePhi x * ceG x = -(1 / 8) := by
  have hcont : Continuous cePhi := continuous_const.max (continuous_const.min continuous_id)
  have h1 : Integrable (fun x ↦ cePhi x * ceG₁ x) volume :=
    integrable_ceG₁.bdd_mul hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd x)
  have h2 : Integrable (fun x ↦ cePhi x * ceG₂ x) volume :=
    integrable_ceG₂.bdd_mul hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd x)
  have hftc : ∀ a b : ℝ, ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := fun _ _ ↦ integral_id
  rw [show (fun x ↦ cePhi x * ceG x) = fun x ↦ cePhi x * ceG₁ x + cePhi x * ceG₂ x from
      funext fun x ↦ by dsimp only [ceG]; ring,
    integral_add h1 h2]
  have hi1 : ∫ x, cePhi x * ceG₁ x = -(1 / 16) := by
    have hind : (fun x ↦ cePhi x * ceG₁ x) = (Ico (-1 : ℝ) 0).indicator fun x ↦ x * (1 / 8) := by
      ext x; simp only [ceG₁, indicator_apply, mem_Ico]; split_ifs with hx
      · have hφ : cePhi x = x := by rw [cePhi_eq_clamp]; split_ifs <;> linarith [hx.1, hx.2]
        rw [hφ]
      · ring
    rw [hind, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_mul_const, hftc]
    norm_num
  have hi2 : ∫ x, cePhi x * ceG₂ x = -(1 / 16) := by
    have hind : (fun x ↦ cePhi x * ceG₂ x) = (Icc (0 : ℝ) 1).indicator fun x ↦ x * (-(1 / 8)) := by
      ext x; simp only [ceG₂, indicator_apply, mem_Icc]; split_ifs with hx
      · have hφ : cePhi x = x := by rw [cePhi_eq_clamp]; split_ifs <;> linarith [hx.1, hx.2]
        rw [hφ]
      · ring
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const, hftc]
    norm_num
  linarith

private lemma ceWasserstein_ge :
    ENNReal.ofReal (1 / 64) ≤
      (TauCeti.wassersteinEDist 2
        (volume.withDensity fun x ↦ ENNReal.ofReal (ceQ x + ceG x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (ceQ x))) ^ (2 : ℕ) := by
  set μ₁ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ceQ x + ceG x)
  set μ₀ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ceQ x)
  have hq_meas : Measurable ceQ := measurable_const.indicator measurableSet_Icc
  have hg_meas : Measurable ceG :=
    (measurable_const.indicator measurableSet_Ico).add
      (measurable_const.indicator measurableSet_Icc)
  have hqg_int : Integrable (fun x ↦ ceQ x + ceG x) volume := integrable_ceQ.add integrable_ceG
  have hqg_nonneg : ∀ x, 0 ≤ ceQ x + ceG x := fun x ↦ by
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · linarith [ceQ_ge_on_I hx, (abs_le.mp (abs_ceG_le x)).1]
    · have hq0 : ceQ x = 0 := indicator_of_notMem hx _; linarith [hq0, ceG_eq_zero_of_notMem hx]
  have hcont : Continuous cePhi := continuous_const.max (continuous_const.min continuous_id)
  have hφg_int : Integrable (fun x ↦ cePhi x * ceG x) volume :=
    integrable_ceG.bdd_mul hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd x)
  have hφq_int : Integrable (fun x ↦ cePhi x * ceQ x) volume :=
    integrable_ceQ.bdd_mul hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd x)
  have hw := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top μ₁ μ₀
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hw
  rw [hw, TauCeti.transportCost_def]
  refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    have hfst := congrArg (fun m : Measure ℝ ↦ m univ) hπ.1
    rw [Measure.fst_apply MeasurableSet.univ, preimage_univ] at hfst
    rw [hfst, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqg_int (ae_of_all _ hqg_nonneg),
      integral_add integrable_ceQ integrable_ceG, integral_ceQ, integral_ceG, add_zero,
      ENNReal.ofReal_one]⟩
  have hφ1_int : Integrable (fun z : ℝ × ℝ ↦ cePhi z.1) π :=
    Integrable.of_bound (hcont.comp continuous_fst).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd z.1)
  have hφ2_int : Integrable (fun z : ℝ × ℝ ↦ cePhi z.2) π :=
    Integrable.of_bound (hcont.comp continuous_snd).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd z.2)
  have h1_eq : ∫ z : ℝ × ℝ, cePhi z.1 ∂π = ∫ x, cePhi x * (ceQ x + ceG x) := by
    rw [← integral_map measurable_fst.aemeasurable hcont.aestronglyMeasurable]
    change ∫ x, cePhi x ∂π.fst = _
    rw [hπ.1]
    change ∫ x, cePhi x ∂volume.withDensity (fun x ↦ (Real.toNNReal ((ceQ + ceG) x) : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul (hq_meas.add hg_meas).real_toNNReal]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal ((ceQ + ceG) x) (hqg_nonneg x)]
      exact mul_comm _ _)
  have h2_eq : ∫ z : ℝ × ℝ, cePhi z.2 ∂π = ∫ x, cePhi x * ceQ x := by
    rw [← integral_map measurable_snd.aemeasurable hcont.aestronglyMeasurable]
    change ∫ x, cePhi x ∂π.snd = _
    rw [hπ.2]
    change ∫ x, cePhi x ∂volume.withDensity (fun x ↦ (Real.toNNReal (ceQ x) : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul hq_meas.real_toNNReal]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (ceQ_nonneg x), mul_comm])
  have hdiff_eq : ∫ z : ℝ × ℝ, (cePhi z.1 - cePhi z.2) ∂π = -(1 / 8) := by
    rw [integral_sub hφ1_int hφ2_int, h1_eq, h2_eq,
      show (fun x ↦ cePhi x * (ceQ x + ceG x)) = fun x ↦ cePhi x * ceQ x + cePhi x * ceG x from
        funext fun x ↦ by ring,
      integral_add hφq_int hφg_int, add_sub_cancel_left, integral_cePhi_mul_ceG]
  by_cases hdist_int : Integrable (fun z : ℝ × ℝ ↦ dist z.1 z.2 ^ 2) π
  · have hdist1_int : Integrable (fun z : ℝ × ℝ ↦ dist z.1 z.2) π :=
      Integrable.mono' (hdist_int.add (integrable_const 1))
        (continuous_fst.dist continuous_snd).aestronglyMeasurable (ae_of_all _ fun z ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
          nlinarith [sq_nonneg (dist z.1 z.2 - 1)])
    have hmean_ge : 1 / 8 ≤ ∫ z : ℝ × ℝ, dist z.1 z.2 ∂π := by
      rw [show (1 / 8 : ℝ) = |∫ z : ℝ × ℝ, (cePhi z.1 - cePhi z.2) ∂π| by
        rw [hdiff_eq]; norm_num]
      exact abs_integral_le_integral_abs.trans (integral_mono (hφ1_int.sub hφ2_int).abs hdist1_int
        fun z ↦ by rw [Real.dist_eq]; exact cePhi_lip z.1 z.2)
    have hcs : (∫ z : ℝ × ℝ, dist z.1 z.2 ∂π) ^ 2 ≤ ∫ z : ℝ × ℝ, dist z.1 z.2 ^ 2 ∂π := by
      set m : ℝ := ∫ z : ℝ × ℝ, dist z.1 z.2 ∂π
      have hsq : 0 ≤ ∫ z : ℝ × ℝ, (dist z.1 z.2 - m) ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
      have hint_lin : Integrable (fun z : ℝ × ℝ ↦ 2 * m * dist z.1 z.2 - m ^ 2) π :=
        (hdist1_int.const_mul (2 * m)).sub (integrable_const (m ^ 2))
      rw [show (fun z : ℝ × ℝ ↦ (dist z.1 z.2 - m) ^ 2) =
            fun z ↦ dist z.1 z.2 ^ 2 - (2 * m * dist z.1 z.2 - m ^ 2) from funext fun z ↦ by ring,
        integral_sub hdist_int hint_lin,
        integral_sub (hdist1_int.const_mul (2 * m)) (integrable_const (m ^ 2)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hsq
      linarith
    have hvar : (1 / 64 : ℝ) ≤ ∫ z : ℝ × ℝ, dist z.1 z.2 ^ 2 ∂π := by
      nlinarith [sq_nonneg (∫ (z : ℝ × ℝ), dist z.1 z.2 ∂π - 1 / 8)]
    refine (ENNReal.ofReal_le_ofReal hvar).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hdist_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg 2]
  · by_contra hlt
    have hne_top : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (not_le.mp hlt).le ENNReal.ofReal_lt_top)
    exact hdist_int ⟨((continuous_fst.dist continuous_snd).pow 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun z : ℝ × ℝ ↦ ‖dist z.1 z.2 ^ 2‖ₑ) =
        fun z ↦ edist z.1 z.2 ^ (2 : ℝ) from funext fun z ↦ by
          rw [Real.eNorm_eq_ofReal (sq_nonneg _), edist_dist, ENNReal.rpow_two,
            ENNReal.ofReal_pow dist_nonneg 2]]
      exact lt_top_iff_ne_top.mpr hne_top⟩

private lemma tsupport_ceG_subset : tsupport ceG ⊆ Icc (-2 : ℝ) 2 :=
  closure_minimal (fun _ hx ↦ by_contra fun hnot ↦ hx (ceG_eq_zero_of_notMem hnot)) isClosed_Icc

private lemma setIntegral_Iic_ceG (x : ℝ) : ∫ t in Iic x, ceG t = cePrim x := by
  by_cases hx : x ≤ -2
  · rw [cePrim_left (by linarith)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      ceG_eq_zero_of_lt (by linarith [mem_Iic.mp ht])
  · push Not at hx
    have hsplit : Iic x = Iic (-2 : ℝ) ∪ Ioc (-2 : ℝ) x := (Iic_union_Ioc_eq_Iic hx.le).symm
    have hdisj : Disjoint (Iic (-2 : ℝ)) (Ioc (-2 : ℝ) x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1 ht2.1
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc integrable_ceG.integrableOn
      integrable_ceG.integrableOn]
    have hleft : ∫ t in Iic (-2 : ℝ), ceG t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        ceG_eq_zero_of_lt (by linarith [mem_Iic.mp ht])
    rw [hleft, zero_add, ← intervalIntegral.integral_of_le hx.le, cePrim]

/-- **Compiling counterexample for the `2 c_I` prefactor in `GPT.tex:472, 474, 493`.**
On `I = [-2, 2]` with `c_I = 1/4`, `q = (1/4) 𝟏_{[-2, 2]}` is a probability density bounded below
by `c_I` on `I`, and `g = (1/8) 𝟏_{[-1, 0)} - (1/8) 𝟏_{[0, 1]}` is a zero-mean perturbation
supported in `I` with `|g| ≤ c_I / 2`. Yet `W_2^2(q + g, q) ≥ 1/64 > 5/512 ≥ 2 c_I ∫ G^2`,
confirming that the sharp prefactor is `2 / c_I` (`local_wassersteinTwo_sq_le_oneDim`). -/
theorem not_oneDim_two_mul_cI_bound :
    ∃ (a b c_I : ℝ) (q g : ℝ → ℝ),
      a ≤ b ∧ 0 < c_I ∧
      (∀ x, 0 ≤ q x) ∧ Integrable q volume ∧ ∫ x, q x = 1 ∧
      (∀ x ∈ Icc a b, c_I ≤ q x) ∧
      Integrable g volume ∧ (∀ x ∉ Icc a b, g x = 0) ∧ ∫ x, g x = 0 ∧
      (∀ x, |g x| ≤ c_I / 2) ∧
      ENNReal.ofReal (2 * c_I * ∫ x, (∫ t in a..x, g t) ^ 2) <
        (TauCeti.wassersteinEDist 2
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x + g x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℕ) := by
  refine ⟨-2, 2, 1 / 4, ceQ, ceG, by norm_num, by norm_num,
    ceQ_nonneg, integrable_ceQ, integral_ceQ, fun _ hx ↦ ceQ_ge_on_I hx,
    integrable_ceG, fun _ hx ↦ ceG_eq_zero_of_notMem hx, integral_ceG, abs_ceG_le, ?_⟩
  change ENNReal.ofReal (2 * (1 / 4 : ℝ) * ∫ x, cePrim x ^ 2) < _
  exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 64)).mpr
    (by linarith [integral_cePrim_sq_le])).trans_le ceWasserstein_ge

/-- **Strengthened counterexample with topological support `tsupport g ⊆ [a, b]` and improper
primitive `G(x) = ∫_{-∞}^x g(t) dt` (`GPT.tex:470-474`).** -/
theorem not_oneDim_two_mul_cI_bound_Iic :
    ∃ (a b c_I : ℝ) (q g : ℝ → ℝ),
      a ≤ b ∧ 0 < c_I ∧
      (∀ x, 0 ≤ q x) ∧ Integrable q volume ∧ ∫ x, q x = 1 ∧
      (∀ x ∈ Icc a b, c_I ≤ q x) ∧
      Integrable g volume ∧ tsupport g ⊆ Icc a b ∧ (∀ x ∉ Icc a b, g x = 0) ∧ ∫ x, g x = 0 ∧
      (∀ x, |g x| ≤ c_I / 2) ∧
      ENNReal.ofReal (2 * c_I * ∫ x, (∫ t in Iic x, g t) ^ 2) <
        (TauCeti.wassersteinEDist 2
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x + g x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℕ) := by
  refine ⟨-2, 2, 1 / 4, ceQ, ceG, by norm_num, by norm_num,
    ceQ_nonneg, integrable_ceQ, integral_ceQ, fun _ hx ↦ ceQ_ge_on_I hx,
    integrable_ceG, tsupport_ceG_subset, fun _ hx ↦ ceG_eq_zero_of_notMem hx,
    integral_ceG, abs_ceG_le, ?_⟩
  have hint_eq : (∫ x, (∫ t in Iic x, ceG t) ^ 2) = ∫ x, cePrim x ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [setIntegral_Iic_ceG x])
  rw [hint_eq]
  change ENNReal.ofReal (2 * (1 / 4 : ℝ) * ∫ x, cePrim x ^ 2) < _
  have hlt : 2 * (1 / 4 : ℝ) * ∫ x, cePrim x ^ 2 < 1 / 64 := by linarith [integral_cePrim_sq_le]
  exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt).trans_le ceWasserstein_ge

private lemma ceG_neg_half : ceG (-1 / 2) = 1 / 8 := by
  have h1 : ceG₁ (-1 / 2) = 1 / 8 :=
    indicator_of_mem (s := Ico (-1 : ℝ) 0) ⟨by norm_num, by norm_num⟩ _
  have h2 : ceG₂ (-1 / 2) = 0 :=
    indicator_of_notMem (s := Icc (0 : ℝ) 1) (fun h ↦ by linarith [h.1]) _
  simp [ceG, h1, h2]

/-- **Universal-negation disproof of the printed `2 c_I` 1D dynamic `W_2` bound
(`GPT.tex:472, 474, 493`, `arXiv:2511.18828`).** -/
theorem not_forall_oneDim_two_mul_cI_bound_Iic :
    ¬ (∀ (a b c_I : ℝ) (q g : ℝ → ℝ),
      a ≤ b → 0 < c_I →
      (∀ x, 0 ≤ q x) → Integrable q volume → ∫ x, q x = 1 →
      (∀ x ∈ Icc a b, c_I ≤ q x) →
      Integrable g volume → tsupport g ⊆ Icc a b → (∀ x ∉ Icc a b, g x = 0) →
      ∫ x, g x = 0 → (∀ x, |g x| ≤ c_I / 2) →
      (TauCeti.wassersteinEDist 2
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x + g x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℕ) ≤
        ENNReal.ofReal (2 * c_I * ∫ x, (∫ t in Iic x, g t) ^ 2)) := by
  intro h
  obtain ⟨a, b, c_I, q, g, hab, hc, hqn, hqi, hqo, hqI, hgi, hgs, hgs0, hgz, hgb, hlt⟩ :=
    not_oneDim_two_mul_cI_bound_Iic
  exact hlt.not_ge (h a b c_I q g hab hc hqn hqi hqo hqI hgi hgs hgs0 hgz hgb)

/-- **Verification of the repaired `2 / c_I` bound on the counterexample densities.**
The densities `q = (1 / 4) 𝟏_{[-2, 2]}` and `g = (1 / 8) 𝟏_{[-1, 0)} - (1 / 8) 𝟏_{[0, 1]}` on
`[-2, 2]` with `c_I = 1 / 4` satisfy all standing hypotheses of
`local_wassersteinTwo_sq_le_oneDim`, are non-trivial (`g (-1 / 2) ≠ 0`), violate the printed
`2 c_I` bound at `s = 1`, and satisfy the repaired `2 / c_I` bound for both `s ∈ {1, -1}`. -/
theorem counterexample_satisfies_repaired_bound :
    ∃ (q g : ℝ → ℝ),
      q = (Icc (-2 : ℝ) 2).indicator (fun _ ↦ (1 / 4 : ℝ)) ∧
      g = (Ico (-1 : ℝ) 0).indicator (fun _ ↦ (1 / 8 : ℝ)) +
          (Icc (0 : ℝ) 1).indicator (fun _ ↦ -(1 / 8 : ℝ)) ∧
      (∀ x, 0 ≤ q x) ∧ Integrable q volume ∧ ∫ x, q x = 1 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, (1 / 4 : ℝ) ≤ q x) ∧
      Integrable g volume ∧ tsupport g ⊆ Icc (-2 : ℝ) 2 ∧ (∀ x ∉ Icc (-2 : ℝ) 2, g x = 0) ∧
      ∫ x, g x = 0 ∧ (∀ x, |g x| ≤ (1 / 4 : ℝ) / 2) ∧
      g (-1 / 2) ≠ 0 ∧
      ENNReal.ofReal (2 * (1 / 4 : ℝ) * ∫ x, (∫ t in Iic x, g t) ^ 2) <
        (TauCeti.wassersteinEDist 2
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x + g x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℕ) ∧
      (∀ s ∈ ({1, -1} : Set ℝ),
        ((∀ x, 0 ≤ (q + s • g) x) ∧ Integrable (q + s • g) volume ∧ ∫ x, (q + s • g) x = 1) ∧
        (TauCeti.wassersteinEDist 2
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x + s * g x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℕ) ≤
          ENNReal.ofReal ((2 / (1 / 4 : ℝ)) * ∫ x, (∫ t in (-2 : ℝ)..x, g t) ^ 2) ∧
        (TauCeti.wassersteinEDist 2
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x + s * g x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℕ) ≤
          ENNReal.ofReal ((2 / (1 / 4 : ℝ)) * ∫ x, (∫ t in Iic x, g t) ^ 2)) := by
  refine ⟨ceQ, ceG, rfl, rfl,
    ceQ_nonneg, integrable_ceQ, integral_ceQ, fun _ hx ↦ ceQ_ge_on_I hx,
    integrable_ceG, tsupport_ceG_subset, fun _ hx ↦ ceG_eq_zero_of_notMem hx,
    integral_ceG, abs_ceG_le, by rw [ceG_neg_half]; norm_num, ?_, fun s hs ↦ ?_⟩
  · have hint_eq : (∫ x, (∫ t in Iic x, ceG t) ^ 2) = ∫ x, cePrim x ^ 2 :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [setIntegral_Iic_ceG x])
    rw [hint_eq]
    change ENNReal.ofReal (2 * (1 / 4 : ℝ) * ∫ x, cePrim x ^ 2) < _
    have hlt : 2 * (1 / 4 : ℝ) * ∫ x, cePrim x ^ 2 < 1 / 64 := by linarith [integral_cePrim_sq_le]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt).trans_le ceWasserstein_ge
  · have hrep := local_wassersteinTwo_sq_le_oneDim (by norm_num : (-2 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 4) ceQ_nonneg integrable_ceQ integral_ceQ
      (fun _ hx ↦ ceQ_ge_on_I hx) integrable_ceG (fun _ hx ↦ ceG_eq_zero_of_notMem hx)
      integral_ceG abs_ceG_le hs
    have hint_eq :
        (∫ x, (∫ t in Iic x, ceG t) ^ 2) = ∫ x, (∫ t in (-2 : ℝ)..x, ceG t) ^ 2 :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [setIntegral_Iic_ceG x, cePrim])
    refine ⟨hrep.1, hrep.2, ?_⟩
    rw [hint_eq]
    exact hrep.2

/-! ### `C^∞` Smooth Counterexample (`tsupport g ⊆ (a, b)`) -/

private noncomputable def ceBumpQ : ContDiffBump (0 : ℝ) where
  rIn := 5
  rOut := 6
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def ceSmoothQ : ℝ → ℝ := ceBumpQ.normed volume

private noncomputable def ceBumpG : ContDiffBump (0 : ℝ) where
  rIn := 2⁻¹
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def ceSmoothG₀ : ℝ → ℝ := deriv ceBumpG

private lemma ceBumpG_contDiff : ContDiff ℝ ∞ (ceBumpG : ℝ → ℝ) :=
  ceBumpG.contDiff (n := ⊤)

private lemma ceSmoothG₀_contDiff : ContDiff ℝ ∞ ceSmoothG₀ :=
  ceBumpG_contDiff.deriv'

private noncomputable def ceSmoothGBound : ℝ :=
  Classical.choose
    (ceSmoothG₀_contDiff.continuous.bounded_above_of_compact_support
      ceBumpG.hasCompactSupport.deriv)

private lemma abs_ceSmoothG₀_le (x : ℝ) : |ceSmoothG₀ x| ≤ ceSmoothGBound := by
  simpa only [Real.norm_eq_abs, ceSmoothG₀, ceSmoothGBound] using
    Classical.choose_spec
      (ceSmoothG₀_contDiff.continuous.bounded_above_of_compact_support
        ceBumpG.hasCompactSupport.deriv) x

private lemma ceSmoothGBound_nonneg : 0 ≤ ceSmoothGBound :=
  (abs_nonneg _).trans (abs_ceSmoothG₀_le 0)

private noncomputable def ceSmoothTau : ℝ := min 1 ((1 / 24 : ℝ) / (ceSmoothGBound + 1))

private noncomputable def ceSmoothG : ℝ → ℝ := ceSmoothTau • ceSmoothG₀

private lemma ceSmoothTau_pos : 0 < ceSmoothTau := by
  have hden : 0 < ceSmoothGBound + 1 := by linarith [ceSmoothGBound_nonneg]
  exact lt_min zero_lt_one (div_pos (by norm_num) hden)

private lemma ceSmoothQ_contDiff : ContDiff ℝ ∞ ceSmoothQ :=
  ceBumpQ.contDiff_normed (μ := volume)

private lemma ceSmoothG_contDiff : ContDiff ℝ ∞ ceSmoothG :=
  ceSmoothG₀_contDiff.const_smul ceSmoothTau

private lemma ceSmoothQ_nonneg (x : ℝ) : 0 ≤ ceSmoothQ x :=
  ceBumpQ.nonneg_normed x

private lemma integrable_ceSmoothQ : Integrable ceSmoothQ volume :=
  ceBumpQ.integrable_normed

private lemma integral_ceSmoothQ : ∫ x, ceSmoothQ x = 1 :=
  ceBumpQ.integral_normed

private lemma ceSmoothQ_ge_on_I {x : ℝ} (hx : x ∈ Icc (-5 : ℝ) 5) :
    (1 / 12 : ℝ) ≤ ceSmoothQ x := by
  have hint_pos : 0 < ∫ t : ℝ, ceBumpQ t := ceBumpQ.integral_pos
  have hint_le : ∫ t : ℝ, ceBumpQ t ≤ 12 := by
    have h1 := ceBumpQ.integral_le_measure_closedBall volume
    have hvol : volume.real (Metric.closedBall (0 : ℝ) ceBumpQ.rOut) = 12 := by
      rw [Real.volume_real_closedBall ceBumpQ.rOut_pos.le]
      change (2 : ℝ) * 6 = 12
      norm_num
    linarith
  have hmem : x ∈ Metric.closedBall (0 : ℝ) ceBumpQ.rIn := by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact hx
  rw [ceSmoothQ, ContDiffBump.normed_def, ceBumpQ.one_of_mem_closedBall hmem]
  exact one_div_le_one_div_of_le hint_pos hint_le

private lemma tsupport_ceSmoothG_subset_Icc1 : tsupport ceSmoothG ⊆ Icc (-1 : ℝ) 1 := by
  have h1 : tsupport ceSmoothG ⊆ tsupport ceSmoothG₀ :=
    tsupport_smul_subset_right (fun _ ↦ ceSmoothTau) ceSmoothG₀
  have h2 : tsupport ceSmoothG₀ ⊆ tsupport (ceBumpG : ℝ → ℝ) := tsupport_deriv_subset
  have h3 : tsupport (ceBumpG : ℝ → ℝ) = Icc (-1 : ℝ) 1 := by
    rw [ceBumpG.tsupport_eq, Real.closedBall_eq_Icc, zero_sub, zero_add]
    rfl
  exact h3 ▸ (h1.trans h2)

private lemma tsupport_ceSmoothG_subset : tsupport ceSmoothG ⊆ Ioo (-5 : ℝ) 5 := fun x hx ↦ by
  have hx1 : x ∈ Icc (-1 : ℝ) 1 := tsupport_ceSmoothG_subset_Icc1 hx
  exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩

private lemma ceSmoothG_eq_zero_of_notMem_Icc1 {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    ceSmoothG x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (tsupport_ceSmoothG_subset_Icc1 hmem)

private lemma ceSmoothG_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Icc (-5 : ℝ) 5) :
    ceSmoothG x = 0 :=
  ceSmoothG_eq_zero_of_notMem_Icc1 fun hx1 ↦ hx ⟨by linarith [hx1.1], by linarith [hx1.2]⟩

private lemma hasCompactSupport_ceSmoothG : HasCompactSupport ceSmoothG :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun _ hx ↦ by_contra fun hnot ↦ hx (ceSmoothG_eq_zero_of_notMem_Icc1 hnot)

private lemma integrable_ceSmoothG : Integrable ceSmoothG volume :=
  ceSmoothG_contDiff.continuous.integrable_of_hasCompactSupport hasCompactSupport_ceSmoothG

private lemma abs_ceSmoothG_le (x : ℝ) : |ceSmoothG x| ≤ (1 / 12 : ℝ) / 2 := by
  have htau : ceSmoothTau ≤ (1 / 24 : ℝ) / (ceSmoothGBound + 1) := min_le_right _ _
  have hden : 0 < ceSmoothGBound + 1 := by linarith [ceSmoothGBound_nonneg]
  rw [ceSmoothG, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ceSmoothTau_pos]
  calc ceSmoothTau * |ceSmoothG₀ x|
      ≤ ((1 / 24 : ℝ) / (ceSmoothGBound + 1)) * ceSmoothGBound :=
        mul_le_mul htau (abs_ceSmoothG₀_le x) (abs_nonneg _) (by positivity)
    _ ≤ (1 / 24 : ℝ) * 1 := by
        rw [div_mul_eq_mul_div, mul_one]
        exact div_le_of_le_mul₀ hden.le (by norm_num) (by linarith [ceSmoothGBound_nonneg])
    _ = (1 / 12 : ℝ) / 2 := by norm_num

private lemma ceBumpG_eq_zero_of_le_abs {x : ℝ} (hx : 1 ≤ |x|) : (ceBumpG : ℝ → ℝ) x = 0 :=
  ceBumpG.zero_of_le_dist (by simpa [ceBumpG, dist_zero_right, Real.norm_eq_abs] using hx)

private lemma ceBumpG_differentiableAt (x : ℝ) : DifferentiableAt ℝ (ceBumpG : ℝ → ℝ) x :=
  (ceBumpG.contDiff (n := 1)).differentiable one_ne_zero x

private lemma ceSmoothG_eq_zero_of_lt {t : ℝ} (ht : t < -1) : ceSmoothG t = 0 :=
  ceSmoothG_eq_zero_of_notMem_Icc1 fun hcc ↦ not_lt.mpr hcc.1 ht

private lemma setIntegral_Iic_ceSmoothG (x : ℝ) :
    ∫ t in Iic x, ceSmoothG t = ceSmoothTau * ceBumpG x := by
  have hderiv_eq : (deriv fun u : ℝ ↦ ceSmoothTau * ceBumpG u) = ceSmoothG :=
    funext fun t ↦ ((ceBumpG_differentiableAt t).hasDerivAt.const_mul ceSmoothTau).deriv
  by_cases hx : x ≤ -1
  · have hzero : ∫ t in Iic x, ceSmoothG t = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        ceSmoothG_eq_zero_of_lt (lt_of_lt_of_le (mem_Iio.mp ht) hx)
    have hbx : (ceBumpG : ℝ → ℝ) x = 0 := by
      rcases hx.eq_or_lt with rfl | hlt
      · exact ceBumpG_eq_zero_of_le_abs (by norm_num)
      · exact ceBumpG_eq_zero_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith)
    rw [hzero, hbx, mul_zero]
  · push Not at hx
    have hsplit : Iic x = Iic (-1 : ℝ) ∪ Ioc (-1 : ℝ) x := (Iic_union_Ioc_eq_Iic hx.le).symm
    have hdisj : Disjoint (Iic (-1 : ℝ)) (Ioc (-1 : ℝ) x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1 ht2.1
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc integrable_ceSmoothG.integrableOn
      integrable_ceSmoothG.integrableOn]
    have hleft : ∫ t in Iic (-1 : ℝ), ceSmoothG t = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        ceSmoothG_eq_zero_of_lt (mem_Iio.mp ht)
    rw [hleft, zero_add, ← intervalIntegral.integral_of_le hx.le, ← hderiv_eq]
    have hint_d :
        IntervalIntegrable (deriv fun u : ℝ ↦ ceSmoothTau * ceBumpG u) volume (-1) x := by
      rw [hderiv_eq]
      exact integrable_ceSmoothG.intervalIntegrable
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ (ceBumpG_differentiableAt t).const_mul ceSmoothTau) hint_d
    have hbm1 : (ceBumpG : ℝ → ℝ) (-1) = 0 := ceBumpG_eq_zero_of_le_abs (by norm_num)
    rw [hftc, hbm1, mul_zero, sub_zero]

private lemma integral_ceSmoothG : ∫ x, ceSmoothG x = 0 := by
  have hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, ceSmoothG x = 0 := fun _ hx ↦
    ceSmoothG_eq_zero_of_notMem_Icc1 hx
  have hderiv_eq : (deriv fun u : ℝ ↦ ceSmoothTau * ceBumpG u) = ceSmoothG :=
    funext fun t ↦ ((ceBumpG_differentiableAt t).hasDerivAt.const_mul ceSmoothTau).deriv
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), ← hderiv_eq]
  have hint_d :
      IntervalIntegrable (deriv fun u : ℝ ↦ ceSmoothTau * ceBumpG u) volume (-1) 1 := by
    rw [hderiv_eq]
    exact integrable_ceSmoothG.intervalIntegrable
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun t _ ↦ (ceBumpG_differentiableAt t).const_mul ceSmoothTau) hint_d
  have hbm1 : (ceBumpG : ℝ → ℝ) (-1) = 0 := ceBumpG_eq_zero_of_le_abs (by norm_num)
  have hb1 : (ceBumpG : ℝ → ℝ) 1 = 0 := ceBumpG_eq_zero_of_le_abs (by norm_num)
  rw [hftc, hbm1, hb1, mul_zero, sub_self]

private lemma integral_ceSmoothPrim_sq_le :
    ∫ x, (∫ t in Iic x, ceSmoothG t) ^ 2 ≤ 2 * ceSmoothTau ^ 2 := by
  have heq : (fun x ↦ (∫ t in Iic x, ceSmoothG t) ^ 2) =
      fun x ↦ ceSmoothTau ^ 2 * (ceBumpG x) ^ 2 :=
    funext fun x ↦ by rw [setIntegral_Iic_ceSmoothG x, mul_pow]
  rw [heq, integral_const_mul]
  have hsupp_sq : HasCompactSupport (fun x : ℝ ↦ (ceBumpG x) ^ 2) :=
    ceBumpG.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hint : Integrable (fun x : ℝ ↦ (ceBumpG x) ^ 2) volume :=
    (ceBumpG.continuous.pow 2).integrable_of_hasCompactSupport hsupp_sq
  have hle : ∫ x : ℝ, (ceBumpG x) ^ 2 ≤ 2 := by
    have hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, (ceBumpG x) ^ 2 = 0 := fun x hx ↦ by
      have hx1 : 1 ≤ |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [ceBumpG_eq_zero_of_le_abs hx1]; norm_num
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hmono : ∫ x in Icc (-1 : ℝ) 1, (ceBumpG x) ^ 2 ≤ ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) :=
      setIntegral_mono_on hint.integrableOn
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
        fun x _ ↦ by
          have h1 : (0 : ℝ) ≤ ceBumpG x := ceBumpG.nonneg
          have h2 : ceBumpG x ≤ 1 := ceBumpG.le_one
          nlinarith
    have hconst : ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) = 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    exact hmono.trans_eq hconst
  nlinarith [sq_nonneg ceSmoothTau]

private lemma integral_cePhi_mul_ceSmoothG :
    ∫ x, cePhi x * ceSmoothG x ≤ -ceSmoothTau := by
  have hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, cePhi x * ceSmoothG x = 0 := fun x hx ↦ by
    rw [ceSmoothG_eq_zero_of_notMem_Icc1 hx, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hcongr : EqOn (fun x ↦ cePhi x * ceSmoothG x)
      (fun x ↦ ceSmoothTau * (x * deriv ceBumpG x)) (uIcc (-1 : ℝ) 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hφ : cePhi x = x := by rw [cePhi_eq_clamp]; split_ifs <;> linarith [hx.1, hx.2]
    dsimp only
    rw [hφ, ceSmoothG, Pi.smul_apply, smul_eq_mul, ceSmoothG₀]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hu : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t) 1 x := fun x _ ↦ hasDerivAt_id x
  have hv : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt (ceBumpG : ℝ → ℝ) (deriv ceBumpG x) x := fun x _ ↦
    (ceBumpG_differentiableAt x).hasDerivAt
  have hu' : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have hv' : IntervalIntegrable (deriv ceBumpG) volume (-1) 1 :=
    ceSmoothG₀_contDiff.continuous.intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [one_mul] at hibp
  have hbm1 : (ceBumpG : ℝ → ℝ) (-1) = 0 := ceBumpG_eq_zero_of_le_abs (by norm_num)
  have hb1 : (ceBumpG : ℝ → ℝ) 1 = 0 := ceBumpG_eq_zero_of_le_abs (by norm_num)
  rw [hbm1, hb1, mul_zero, sub_self, zero_sub] at hibp
  rw [hibp, mul_neg]
  have hbump_ge : (1 : ℝ) ≤ ∫ x in (-1 : ℝ)..1, ceBumpG x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hsub : Ioc (-1 / 2 : ℝ) (1 / 2) ⊆ Ioc (-1 : ℝ) 1 :=
      Ioc_subset_Ioc (by norm_num) (by norm_num)
    have hmono1 : ∫ x in Ioc (-1 / 2 : ℝ) (1 / 2), (ceBumpG x) ≤
        ∫ x in Ioc (-1 : ℝ) 1, ceBumpG x :=
      setIntegral_mono_set ceBumpG.integrable.integrableOn
        (ae_of_all _ fun _ ↦ ceBumpG.nonneg) (Filter.Eventually.of_forall hsub)
    have hmono2 : (1 : ℝ) ≤ ∫ x in Ioc (-1 / 2 : ℝ) (1 / 2), ceBumpG x := by
      have hcongr2 : EqOn (ceBumpG : ℝ → ℝ) (fun _ ↦ 1) (Ioc (-1 / 2 : ℝ) (1 / 2)) :=
        fun x hx ↦ ceBumpG.one_of_mem_closedBall (by
          rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
          change x ∈ Icc (-(2⁻¹ : ℝ)) (2⁻¹ : ℝ)
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr2, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    exact hmono2.trans hmono1
  nlinarith [ceSmoothTau_pos]

private lemma ceSmoothWasserstein_ge :
    ENNReal.ofReal (ceSmoothTau ^ 2) ≤
      (TauCeti.wassersteinEDist 2
        (volume.withDensity fun x ↦ ENNReal.ofReal (ceSmoothQ x + ceSmoothG x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (ceSmoothQ x))) ^ (2 : ℕ) := by
  set μ₁ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ceSmoothQ x + ceSmoothG x)
  set μ₀ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ceSmoothQ x)
  have hq_meas : Measurable ceSmoothQ := ceSmoothQ_contDiff.continuous.measurable
  have hg_meas : Measurable ceSmoothG := ceSmoothG_contDiff.continuous.measurable
  have hqg_int : Integrable (fun x ↦ ceSmoothQ x + ceSmoothG x) volume :=
    integrable_ceSmoothQ.add integrable_ceSmoothG
  have hqg_nonneg : ∀ x, 0 ≤ ceSmoothQ x + ceSmoothG x := fun x ↦ by
    by_cases hx : x ∈ Icc (-5 : ℝ) 5
    · linarith [ceSmoothQ_ge_on_I hx, (abs_le.mp (abs_ceSmoothG_le x)).1]
    · rw [ceSmoothG_eq_zero_of_notMem hx, add_zero]; exact ceSmoothQ_nonneg x
  have hcont : Continuous cePhi := continuous_const.max (continuous_const.min continuous_id)
  have hφg_int : Integrable (fun x ↦ cePhi x * ceSmoothG x) volume :=
    integrable_ceSmoothG.bdd_mul hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd x)
  have hφq_int : Integrable (fun x ↦ cePhi x * ceSmoothQ x) volume :=
    integrable_ceSmoothQ.bdd_mul hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd x)
  have hw := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top μ₁ μ₀
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hw
  rw [hw, TauCeti.transportCost_def]
  refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    have hfst := congrArg (fun m : Measure ℝ ↦ m univ) hπ.1
    rw [Measure.fst_apply MeasurableSet.univ, preimage_univ] at hfst
    rw [hfst, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqg_int (ae_of_all _ hqg_nonneg),
      integral_add integrable_ceSmoothQ integrable_ceSmoothG, integral_ceSmoothQ,
      integral_ceSmoothG, add_zero, ENNReal.ofReal_one]⟩
  have hφ1_int : Integrable (fun z : ℝ × ℝ ↦ cePhi z.1) π :=
    Integrable.of_bound (hcont.comp continuous_fst).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd z.1)
  have hφ2_int : Integrable (fun z : ℝ × ℝ ↦ cePhi z.2) π :=
    Integrable.of_bound (hcont.comp continuous_snd).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact cePhi_bdd z.2)
  have h1_eq : ∫ z : ℝ × ℝ, cePhi z.1 ∂π = ∫ x, cePhi x * (ceSmoothQ x + ceSmoothG x) := by
    rw [← integral_map measurable_fst.aemeasurable hcont.aestronglyMeasurable]
    change ∫ x, cePhi x ∂π.fst = _
    rw [hπ.1]
    change ∫ x, cePhi x ∂volume.withDensity
      (fun x ↦ (Real.toNNReal ((ceSmoothQ + ceSmoothG) x) : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul (hq_meas.add hg_meas).real_toNNReal]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal ((ceSmoothQ + ceSmoothG) x) (hqg_nonneg x)]
      exact mul_comm _ _)
  have h2_eq : ∫ z : ℝ × ℝ, cePhi z.2 ∂π = ∫ x, cePhi x * ceSmoothQ x := by
    rw [← integral_map measurable_snd.aemeasurable hcont.aestronglyMeasurable]
    change ∫ x, cePhi x ∂π.snd = _
    rw [hπ.2]
    change ∫ x, cePhi x ∂volume.withDensity (fun x ↦ (Real.toNNReal (ceSmoothQ x) : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul hq_meas.real_toNNReal]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (ceSmoothQ_nonneg x), mul_comm])
  have hdiff_eq : ∫ z : ℝ × ℝ, (cePhi z.1 - cePhi z.2) ∂π = ∫ x, cePhi x * ceSmoothG x := by
    rw [integral_sub hφ1_int hφ2_int, h1_eq, h2_eq,
      show (fun x ↦ cePhi x * (ceSmoothQ x + ceSmoothG x)) =
        fun x ↦ cePhi x * ceSmoothQ x + cePhi x * ceSmoothG x from funext fun x ↦ by ring,
      integral_add hφq_int hφg_int, add_sub_cancel_left]
  by_cases hdist_int : Integrable (fun z : ℝ × ℝ ↦ dist z.1 z.2 ^ 2) π
  · have hdist1_int : Integrable (fun z : ℝ × ℝ ↦ dist z.1 z.2) π :=
      Integrable.mono' (hdist_int.add (integrable_const 1))
        (continuous_fst.dist continuous_snd).aestronglyMeasurable (ae_of_all _ fun z ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
          nlinarith [sq_nonneg (dist z.1 z.2 - 1)])
    have hmean_ge : ceSmoothTau ≤ ∫ z : ℝ × ℝ, dist z.1 z.2 ∂π := by
      have habs : ceSmoothTau ≤ |∫ z : ℝ × ℝ, (cePhi z.1 - cePhi z.2) ∂π| := by
        rw [hdiff_eq]
        exact le_trans (by linarith [integral_cePhi_mul_ceSmoothG]) (neg_le_abs _)
      exact habs.trans (abs_integral_le_integral_abs.trans
        (integral_mono (hφ1_int.sub hφ2_int).abs hdist1_int
          fun z ↦ by rw [Real.dist_eq]; exact cePhi_lip z.1 z.2))
    have hcs : (∫ z : ℝ × ℝ, dist z.1 z.2 ∂π) ^ 2 ≤ ∫ z : ℝ × ℝ, dist z.1 z.2 ^ 2 ∂π := by
      set m : ℝ := ∫ z : ℝ × ℝ, dist z.1 z.2 ∂π
      have hsq : 0 ≤ ∫ z : ℝ × ℝ, (dist z.1 z.2 - m) ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
      have hint_lin : Integrable (fun z : ℝ × ℝ ↦ 2 * m * dist z.1 z.2 - m ^ 2) π :=
        (hdist1_int.const_mul (2 * m)).sub (integrable_const (m ^ 2))
      rw [show (fun z : ℝ × ℝ ↦ (dist z.1 z.2 - m) ^ 2) =
            fun z ↦ dist z.1 z.2 ^ 2 - (2 * m * dist z.1 z.2 - m ^ 2) from funext fun z ↦ by ring,
        integral_sub hdist_int hint_lin,
        integral_sub (hdist1_int.const_mul (2 * m)) (integrable_const (m ^ 2)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hsq
      linarith
    have hvar : ceSmoothTau ^ 2 ≤ ∫ z : ℝ × ℝ, dist z.1 z.2 ^ 2 ∂π := by
      have hsq1 : ceSmoothTau ^ 2 ≤ (∫ z : ℝ × ℝ, dist z.1 z.2 ∂π) ^ 2 :=
        pow_le_pow_left₀ ceSmoothTau_pos.le hmean_ge 2
      exact hsq1.trans hcs
    refine (ENNReal.ofReal_le_ofReal hvar).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hdist_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg 2]
  · by_contra hlt
    have hne_top : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (not_le.mp hlt).le ENNReal.ofReal_lt_top)
    exact hdist_int ⟨((continuous_fst.dist continuous_snd).pow 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun z : ℝ × ℝ ↦ ‖dist z.1 z.2 ^ 2‖ₑ) =
        fun z ↦ edist z.1 z.2 ^ (2 : ℝ) from funext fun z ↦ by
          rw [Real.eNorm_eq_ofReal (sq_nonneg _), edist_dist, ENNReal.rpow_two,
            ENNReal.ofReal_pow dist_nonneg 2]]
      exact lt_top_iff_ne_top.mpr hne_top⟩

/-- **Smooth (`C^∞`) compactly supported counterexample for the `2 c_I` prefactor in
`GPT.tex:472, 474, 493`.**
On `I = [-5, 5]` (`a < b`) with `c_I = 1 / 12`, `q` is a `C^∞` normalized bump probability density
bounded below by `c_I` on `[-5, 5]`, and `g = τ • deriv bG` is a `C^∞` zero-mean perturbation with
`tsupport g ⊆ Ioo (-5) 5` and `|g| ≤ c_I / 2`. Yet
`W_2^2(q + g, q) ≥ τ^2 > (1 / 3) τ^2 ≥ 2 c_I ∫ G^2`. -/
theorem not_oneDim_two_mul_cI_bound_smooth :
    ∃ (a b c_I : ℝ) (q g : ℝ → ℝ),
      a < b ∧ 0 < c_I ∧
      ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ g ∧
      tsupport g ⊆ Ioo a b ∧
      (∀ x, 0 ≤ q x) ∧ Integrable q volume ∧ ∫ x, q x = 1 ∧
      (∀ x ∈ Icc a b, c_I ≤ q x) ∧
      Integrable g volume ∧ (∀ x ∉ Icc a b, g x = 0) ∧ ∫ x, g x = 0 ∧
      (∀ x, |g x| ≤ c_I / 2) ∧
      ENNReal.ofReal (2 * c_I * ∫ x, (∫ t in Iic x, g t) ^ 2) <
        (TauCeti.wassersteinEDist 2
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x + g x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℕ) := by
  refine ⟨-5, 5, 1 / 12, ceSmoothQ, ceSmoothG, by norm_num, by norm_num,
    ceSmoothQ_contDiff, ceSmoothG_contDiff, tsupport_ceSmoothG_subset,
    ceSmoothQ_nonneg, integrable_ceSmoothQ, integral_ceSmoothQ,
    fun _ hx ↦ ceSmoothQ_ge_on_I hx, integrable_ceSmoothG,
    fun _ hx ↦ ceSmoothG_eq_zero_of_notMem hx, integral_ceSmoothG, abs_ceSmoothG_le, ?_⟩
  have htau_sq_pos : 0 < ceSmoothTau ^ 2 := sq_pos_of_pos ceSmoothTau_pos
  have hlt : 2 * (1 / 12 : ℝ) * ∫ x, (∫ t in Iic x, ceSmoothG t) ^ 2 < ceSmoothTau ^ 2 := by
    have hint_le := integral_ceSmoothPrim_sq_le
    linarith
  exact ((ENNReal.ofReal_lt_ofReal_iff htau_sq_pos).mpr hlt).trans_le ceSmoothWasserstein_ge

/-- **Universal-negation disproof of the printed `2 c_I` 1D dynamic `W_2` bound for `C^∞`
smooth densities and interior-supported perturbations (`GPT.tex:472, 474, 493`,
`arXiv:2511.18828`).** -/
theorem not_forall_oneDim_two_mul_cI_bound_smooth :
    ¬ (∀ (a b c_I : ℝ) (q g : ℝ → ℝ),
      a < b → 0 < c_I →
      ContDiff ℝ ∞ q → ContDiff ℝ ∞ g →
      tsupport g ⊆ Ioo a b →
      (∀ x, 0 ≤ q x) → Integrable q volume → ∫ x, q x = 1 →
      (∀ x ∈ Icc a b, c_I ≤ q x) →
      Integrable g volume → (∀ x ∉ Icc a b, g x = 0) →
      ∫ x, g x = 0 → (∀ x, |g x| ≤ c_I / 2) →
      (TauCeti.wassersteinEDist 2
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x + g x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℕ) ≤
        ENNReal.ofReal (2 * c_I * ∫ x, (∫ t in Iic x, g t) ^ 2)) := by
  intro h
  obtain ⟨a, b, c_I, q, g, hab, hc, hqs, hgs_cd, hgs, hqn, hqi, hqo, hqI, hgi, hgs0, hgz, hgb,
    hlt⟩ :=
    not_oneDim_two_mul_cI_bound_smooth
  exact hlt.not_ge (h a b c_I q g hab hc hqs hgs_cd hgs hqn hqi hqo hqI hgi hgs0 hgz hgb)

/-! ### Counterexample to Unrestricted `s' > s` Lower Bound (`GPT.tex:211`, fn. 4) -/

private lemma holderOrder_one_eq : holderOrder 1 = 0 := by
  rw [holderOrder_def, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

private lemma holderOrder_two_eq : holderOrder 2 = 1 := by
  rw [holderOrder_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

private lemma isOrderKernel_holderOrder_one {K : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hK : IsOrderKernel 1 K) : IsOrderKernel (holderOrder 1) K := by
  rw [holderOrder_one_eq]
  exact ⟨hK.1, hK.2.1, hK.2.2.1, fun m hm1 hm0 ↦ absurd (hm1.trans hm0) (by decide)⟩

private lemma isOrderKernel_holderOrder_two {K : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hK : IsOrderKernel 1 K) : IsOrderKernel (holderOrder 2) K := by
  rwa [holderOrder_two_eq]

/-- **Non-emptiness witness for the `s' > s` Hölder contamination class (`(p, s, L, s', L', q, r)
= (1, 1, 1, 2, 1, 2, 2)`).** -/
theorem exists_isHolderWassersteinContaminated_one_two
    {ε : ℝ} (hε : 0 ≤ ε) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsHolderWassersteinContaminated 1 1 2 1 2 2 ε f f := by
  let h₀ : ℝ := max (lowerBaseScale 1 1 1) (lowerBaseScale 1 2 1)
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le (lowerBaseScale_pos 1 1 1) (le_max_left _ _)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := dilatedBaseDensity 1 h₀ x₀
  have hf_dens : IsProbDensity f := isProbDensity_dilatedBaseDensity 1 hh₀_pos x₀
  have hf_hol1 : IsHolderSmooth 1 1 f := by
    obtain ⟨hs, _, hcd, hlip⟩ :=
      isHolderSmooth_dilatedBaseDensity 1 zero_lt_one zero_lt_one (le_max_left _ _) x₀
    exact ⟨hs, zero_lt_one, hcd, fun x y ↦ (hlip x y).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have hf_hol2 : IsHolderSmooth 2 1 f := by
    obtain ⟨hs, _, hcd, hlip⟩ :=
      isHolderSmooth_dilatedBaseDensity 1 zero_lt_two zero_lt_one (le_max_right _ _) x₀
    exact ⟨hs, zero_lt_one, hcd, fun x y ↦ (hlip x y).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  exact ⟨f, isHolderWassersteinContaminated_self one_le_two hε hf_dens hf_hol1 hf_hol2⟩

private lemma kde_risk_one_two_self_le {n : ℕ} (hn : 1 ≤ n)
    {K : EuclideanSpace ℝ (Fin 1) → ℝ} (hK : IsOrderKernel 1 K)
    {fTilde : EuclideanSpace ℝ (Fin 1) → ℝ} (hfTilde : IsProbDensity fTilde)
    (hfTilde_hol : IsHolderSmooth 2 1 fTilde) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    let h : ℝ := (n : ℝ) ^ (-(1 / 5 : ℝ))
    pointwiseSquaredRisk (fun X ↦ kdeEstimator 1 n K h X x₀) fTilde fTilde x₀ ≤
      (holderDensityBound 1 2 1 * (∫ u, K u ^ 2) +
        2 * (∫ u, |K u| * ‖u‖ ^ (2 : ℝ)) ^ 2) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
  intro h
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hn_pos _
  have hdecomp := pointwiseSquaredRisk_kdeEstimator_le hn (h := h) (f := fTilde)
    hfTilde hK.1 hK.2.1 x₀
  have hmid :
      |(∫ y, h ^ (-((1 : ℕ) : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) -
        ∫ y, h ^ (-((1 : ℕ) : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y| ^ 2 = 0 := by
    simp
  have hvar := kde_variance_le hn hh_pos hfTilde
    (fun x ↦ isHolderSmooth_density_le_holderDensityBound hfTilde hfTilde_hol x)
    hK.1 hK.2.1 x₀
  have hvar_rate :
      holderDensityBound 1 2 1 * (∫ u, K u ^ 2) / ((n : ℝ) * h ^ ((1 : ℕ) : ℝ)) =
        holderDensityBound 1 2 1 * (∫ u, K u ^ 2) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
    rw [div_eq_mul_inv]
    congr 1
    calc ((n : ℝ) * h ^ ((1 : ℕ) : ℝ))⁻¹
        = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ := by
            simp only [Nat.cast_one, Real.rpow_one, h]
      _ = ((n : ℝ) ^ (1 + -(1 / 5 : ℝ)))⁻¹ := by rw [← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (-(1 + -(1 / 5 : ℝ))) := (Real.rpow_neg hn_pos.le _).symm
      _ = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by congr 1; norm_num
  have hbias := kde_smoothness_bias_le hh_pos hfTilde_hol (isOrderKernel_holderOrder_two hK) x₀
  have hbias_rate :
      |(∫ y, h ^ (-((1 : ℕ) : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) - fTilde x₀| ^ 2 ≤
        (∫ u, |K u| * ‖u‖ ^ (2 : ℝ)) ^ 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
    have hpow : (∫ u, |K u| * ‖u‖ ^ (2 : ℝ)) * h ^ (2 : ℝ) =
        |(∫ y, h ^ (-((1 : ℕ) : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) - fTilde x₀| ∨
        |(∫ y, h ^ (-((1 : ℕ) : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) - fTilde x₀| ≤
          (∫ u, |K u| * ‖u‖ ^ (2 : ℝ)) * h ^ (2 : ℝ) :=
      Or.inr (by simpa only [one_mul] using hbias)
    have hle :
        |(∫ y, h ^ (-((1 : ℕ) : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) - fTilde x₀| ≤
          (∫ u, |K u| * ‖u‖ ^ (2 : ℝ)) * h ^ (2 : ℝ) := by
      rcases hpow with heq | hle
      · exact heq.ge
      · exact hle
    calc |(∫ y, h ^ (-((1 : ℕ) : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) - fTilde x₀| ^ 2
        ≤ ((∫ u, |K u| * ‖u‖ ^ (2 : ℝ)) * h ^ (2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = (∫ u, |K u| * ‖u‖ ^ (2 : ℝ)) ^ 2 * ((h ^ (2 : ℝ)) ^ (2 : ℕ)) := by rw [mul_pow]
      _ = (∫ u, |K u| * ‖u‖ ^ (2 : ℝ)) ^ 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
          congr 1
          dsimp only [h]
          rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
          congr 1; norm_num
  rw [hmid, mul_zero, add_zero] at hdecomp
  rw [hvar_rate] at hvar
  linarith

private lemma sq_density_sub_one_two_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_le : ε ≤ (n : ℝ)⁻¹ ^ 3)
    {K : EuclideanSpace ℝ (Fin 1) → ℝ} (hK : IsOrderKernel 1 K)
    {f fTilde : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hcontam : IsHolderWassersteinContaminated 1 1 2 1 2 2 ε f fTilde)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    (fTilde x₀ - f x₀) ^ 2 ≤
      ((∫ u, |K u| * ‖u‖ ^ (2 : ℝ)) + kernelGradLipschitzConst 2 K +
        ∫ u, |K u| * ‖u‖ ^ (1 : ℝ)) ^ 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
  let B₁ : ℝ := ∫ u, |K u| * ‖u‖ ^ (1 : ℝ)
  let B₂ : ℝ := ∫ u, |K u| * ‖u‖ ^ (2 : ℝ)
  change (fTilde x₀ - f x₀) ^ 2 ≤
    (B₂ + kernelGradLipschitzConst 2 K + B₁) ^ 2 * (n : ℝ) ^ (-(4 / 5 : ℝ))
  obtain ⟨_, _, hf, hfTilde, hf_hol, hfTilde_hol, hW2⟩ := hcontam
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let δ : ℝ := (n : ℝ)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hn_pos
  have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hB₂_nn : 0 ≤ B₂ :=
    integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hLK_nn : 0 ≤ kernelGradLipschitzConst 2 K :=
    kernelGradLipschitzConst_nonneg 2 hK.1 hK.2.1
  let μ_f : ℝ := ∫ y, δ ^ (-((1 : ℕ) : ℝ)) * K (δ⁻¹ • (x₀ - y)) * f y
  let μ_fTilde : ℝ := ∫ y, δ ^ (-((1 : ℕ) : ℝ)) * K (δ⁻¹ • (x₀ - y)) * fTilde y
  have hbias_fTilde : |fTilde x₀ - μ_fTilde| ≤ B₂ * δ := by
    rw [abs_sub_comm]
    have h1 := kde_smoothness_bias_le hδ_pos hfTilde_hol (isOrderKernel_holderOrder_two hK) x₀
    rw [one_mul] at h1
    have hδ_sq : δ ^ (2 : ℝ) ≤ δ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by norm_num : (1 : ℝ) ≤ 2)
    exact h1.trans (mul_le_mul_of_nonneg_left hδ_sq hB₂_nn)
  have hbias_f : |μ_f - f x₀| ≤ B₁ * δ := by
    have h1 := kde_smoothness_bias_le hδ_pos hf_hol (isOrderKernel_holderOrder_one hK) x₀
    rw [one_mul, show δ ^ (1 : ℝ) = δ from Real.rpow_one δ] at h1
    exact h1
  have : IsProbabilityMeasure (lpDensityMeasure 2 f) := isProbabilityMeasure_lpDensityMeasure 2 hf
  have hW1 : TauCeti.wassersteinEDist 1 (lpDensityMeasure 2 f) (lpDensityMeasure 2 fTilde) ≤
      ENNReal.ofReal ε :=
    (TauCeti.wassersteinEDist_mono_exponent (one_le_two : (1 : ℝ≥0∞) ≤ 2)
      (lpDensityMeasure 2 f) (lpDensityMeasure 2 fTilde)).trans
      (by simpa only [ENNReal.ofReal_ofNat] using hW2)
  have hbias_contam : |μ_fTilde - μ_f| ≤ kernelGradLipschitzConst 2 K * δ := by
    have h1 :=
      abs_kernel_contamination_bias_le_wassersteinOne hδ_pos hε0 hf hfTilde hW1 hK.1 hK.2.1 x₀
    have hε_pow : ε * δ ^ (-(1 + ((1 : ℕ) : ℝ))) ≤ δ := by
      calc ε * δ ^ (-(1 + ((1 : ℕ) : ℝ)))
          ≤ δ ^ 3 * δ ^ (-(1 + ((1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hε_le (Real.rpow_nonneg hδ_pos.le _)
        _ = δ ^ ((3 : ℕ) : ℝ) * δ ^ (-(1 + ((1 : ℕ) : ℝ))) := by rw [← Real.rpow_natCast δ 3]
        _ = δ ^ (((3 : ℕ) : ℝ) + -(1 + ((1 : ℕ) : ℝ))) := by rw [← Real.rpow_add hδ_pos]
        _ = δ ^ (1 : ℝ) := by congr 1; norm_num
        _ = δ := Real.rpow_one δ
    exact h1.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hε_pow hLK_nn)
  have htri : |fTilde x₀ - f x₀| ≤ (B₂ + kernelGradLipschitzConst 2 K + B₁) * δ := by
    have hsplit : fTilde x₀ - f x₀ = (fTilde x₀ - μ_fTilde) + (μ_fTilde - μ_f) + (μ_f - f x₀) := by
      ring
    have habs : |fTilde x₀ - f x₀| ≤ |fTilde x₀ - μ_fTilde| + |μ_fTilde - μ_f| + |μ_f - f x₀| := by
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  have hδ_sq : δ ^ 2 ≤ (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
    calc δ ^ 2
        = ((n : ℝ) ^ (-1 : ℝ)) ^ (2 : ℕ) := by rw [Real.rpow_neg_one]
      _ = (n : ℝ) ^ ((-1 : ℝ) * ((2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
      _ = (n : ℝ) ^ (-2 : ℝ) := by congr 1; norm_num
      _ ≤ (n : ℝ) ^ (-(4 / 5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc (fTilde x₀ - f x₀) ^ 2
      = |fTilde x₀ - f x₀| ^ 2 := (sq_abs _).symm
    _ ≤ ((B₂ + kernelGradLipschitzConst 2 K + B₁) * δ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) htri 2
    _ = (B₂ + kernelGradLipschitzConst 2 K + B₁) ^ 2 * δ ^ 2 := by rw [mul_pow]
    _ ≤ (B₂ + kernelGradLipschitzConst 2 K + B₁) ^ 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hδ_sq (sq_nonneg _)

/-- **Upper bound `O(n ^ (-4 / 5))` on `holderMinimaxRisk` when `s' = 2 > 1 = s` and
`0 ≤ ε ≤ n⁻¹ ^ 3` (`GPT.tex:211`, fn. 4).** Proved strictly under standard Lean axioms. -/
theorem holderMinimaxRisk_one_two_le (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε → ε ≤ (n : ℝ)⁻¹ ^ 3 →
      holderMinimaxRisk 1 n 1 1 2 1 2 2 ε x₀ ≤ C * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
  obtain ⟨K, hK⟩ := exists_isOrderKernel 1 1
  let B₁ : ℝ := ∫ u, |K u| * ‖u‖ ^ (1 : ℝ)
  let B₂ : ℝ := ∫ u, |K u| * ‖u‖ ^ (2 : ℝ)
  let C_kde : ℝ := holderDensityBound 1 2 1 * (∫ u, K u ^ 2) + 2 * B₂ ^ 2
  let C_diff : ℝ := (B₂ + kernelGradLipschitzConst 2 K + B₁) ^ 2
  let C₀ : ℝ := 2 * C_kde + 2 * C_diff
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, fun n hn ε hε0 hε_le ↦ ?_⟩
  let h : ℝ := (n : ℝ) ^ (-(1 / 5 : ℝ))
  let fHat : (Fin n → EuclideanSpace ℝ (Fin 1)) → ℝ := fun X ↦ kdeEstimator 1 n K h X x₀
  have hfHat_meas : Measurable fHat :=
    measurable_kdeEstimator 1 n hK.1.continuous.measurable h x₀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hrate_nn : 0 ≤ C * (n : ℝ) ^ (-(4 / 5 : ℝ)) :=
    mul_nonneg hC_pos.le (Real.rpow_nonneg hn_pos.le _)
  have he_le : holderEminimaxRisk 1 n 1 1 2 1 2 2 ε x₀ ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (-(4 / 5 : ℝ))) := by
    rw [holderEminimaxRisk_def]
    refine (iInf_le _ ⟨fHat, hfHat_meas⟩).trans (iSup_le fun ⟨⟨f, fTilde⟩, hcontam⟩ ↦ ?_)
    have hfTilde := hcontam.2.2.2.1
    have hfTilde_hol := hcontam.2.2.2.2.2.1
    have : IsProbabilityMeasure (densityMeasure fTilde) :=
      isProbabilityMeasure_densityMeasure hfTilde
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) :=
      Measure.pi.instIsProbabilityMeasure _
    let μ_pi := Measure.pi fun _ : Fin n ↦ densityMeasure fTilde
    have hint_f : Integrable (fun X ↦ (fHat X - f x₀) ^ 2) μ_pi :=
      integrable_sq_kdeEstimator_sub hfTilde hK.1 hK.2.1 x₀
    have hint_fTilde : Integrable (fun X ↦ (fHat X - fTilde x₀) ^ 2) μ_pi :=
      integrable_sq_kdeEstimator_sub hfTilde hK.1 hK.2.1 x₀
    have hkde := kde_risk_one_two_self_le hn hK hfTilde hfTilde_hol x₀
    have hdiff := sq_density_sub_one_two_le hn hε0 hε_le hK hcontam x₀
    have hpt : pointwiseSquaredRisk fHat f fTilde x₀ ≤ C * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
      have hquad : ∀ X : Fin n → EuclideanSpace ℝ (Fin 1),
          (fHat X - f x₀) ^ 2 ≤ 2 * (fHat X - fTilde x₀) ^ 2 + 2 * (fTilde x₀ - f x₀) ^ 2 :=
        fun X ↦ by nlinarith [sq_nonneg ((fHat X - fTilde x₀) - (fTilde x₀ - f x₀))]
      calc pointwiseSquaredRisk fHat f fTilde x₀
          = ∫ X, (fHat X - f x₀) ^ 2 ∂μ_pi := pointwiseSquaredRisk_def _ _ _ _
        _ ≤ ∫ X, (2 * (fHat X - fTilde x₀) ^ 2 + 2 * (fTilde x₀ - f x₀) ^ 2) ∂μ_pi :=
            integral_mono hint_f ((hint_fTilde.const_mul 2).add (integrable_const _)) hquad
        _ = 2 * pointwiseSquaredRisk fHat fTilde fTilde x₀ + 2 * (fTilde x₀ - f x₀) ^ 2 := by
            rw [integral_add (hint_fTilde.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul,
              pointwiseSquaredRisk_def]
        _ ≤ 2 * (C_kde * (n : ℝ) ^ (-(4 / 5 : ℝ))) +
              2 * (C_diff * (n : ℝ) ^ (-(4 / 5 : ℝ))) := by gcongr
        _ = C₀ * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by dsimp only [C₀]; ring
        _ ≤ C * (n : ℝ) ^ (-(4 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)
    exact epointwiseSquaredRisk_le_of_pointwiseSquaredRisk hint_f hpt
  rw [holderMinimaxRisk_def, ← ENNReal.toReal_ofReal hrate_nn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le

private lemma not_rate_two_thirds_le_four_fifths {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ C * (n : ℝ) ^ (-(4 / 5 : ℝ))) :
    False := by
  let m : ℕ := Nat.ceil (C / c) + 1
  let n : ℕ := m ^ 15
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hn1 : 1 ≤ n := one_le_pow₀ hm1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hm1_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hm_gt : C / c < (m : ℝ) := by
    have hceil : C / c ≤ (Nat.ceil (C / c) : ℝ) := Nat.le_ceil _
    have hm_eq : (m : ℝ) = (Nat.ceil (C / c) : ℝ) + 1 := by simp [m]
    linarith
  have hCm_inv : C * (m : ℝ)⁻¹ < c := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hm_pos]
    linarith [(div_lt_iff₀ hc).mp hm_gt]
  have hn_split : (n : ℝ) ^ (-(4 / 5 : ℝ)) =
    (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(2 / 15 : ℝ)) := by
    rw [show (-(4 / 5 : ℝ)) = -(2 / 3 : ℝ) + -(2 / 15 : ℝ) by norm_num, Real.rpow_add hn_pos]
  have hn_tail : (n : ℝ) ^ (-(2 / 15 : ℝ)) = (m : ℝ) ^ (-2 : ℝ) := by
    rw [show (n : ℝ) = (m : ℝ) ^ (15 : ℝ) by
        dsimp only [n]; push_cast; rw [← Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul hm_pos.le]
    congr 1; norm_num
  have hm_rpow : (m : ℝ) ^ (-2 : ℝ) ≤ (m : ℝ)⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le hm1_real (by norm_num : (-2 : ℝ) ≤ -1)
  have hr_pos : 0 < (n : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hle := h n hn1
  rw [hn_split, hn_tail] at hle
  have hlt : C * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (m : ℝ) ^ (-2 : ℝ)) <
      c * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    calc C * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (m : ℝ) ^ (-2 : ℝ))
        = (n : ℝ) ^ (-(2 / 3 : ℝ)) * (C * (m : ℝ) ^ (-2 : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (C * (m : ℝ)⁻¹) := by gcongr
      _ < (n : ℝ) ^ (-(2 / 3 : ℝ)) * c := mul_lt_mul_of_pos_left hCm_inv hr_pos
      _ = c * (n : ℝ) ^ (-(2 / 3 : ℝ)) := mul_comm _ _
  linarith

/-- **Disproof of the `s = 1` classical lower bound when `s' = 2 > s` (`GPT.tex:211`, fn. 4).**
In the uncontaminated (`ε = 0`) case with `s' = 2 > 1 = s`, `holderMinimaxRisk` is `O(n ^ (-4 / 5))`
and cannot satisfy a `c * n ^ (-2 / 3)` lower bound for any `c > 0`. -/
theorem not_holderMinimaxRisk_lower_bound_of_lt_zero (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ¬ ∃ c > 0, ∀ (n : ℕ), 1 ≤ n →
      c * (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ holderMinimaxRisk 1 n 1 1 2 1 2 2 0 x₀ := by
  rintro ⟨c, hc, hlow⟩
  obtain ⟨C, hC, hup⟩ := holderMinimaxRisk_one_two_le x₀
  exact not_rate_two_thirds_le_four_fifths hc hC fun n hn ↦
    (hlow n hn).trans (hup n hn 0 le_rfl (by positivity))

/-- **Disproof of the unrestricted `s' > s` lower bound for `holderMinimaxRisk` (`GPT.tex:211`,
fn. 4, and `GPT.tex:234-247`).** Omitting `hs' : s' ≤ s` from `holderMinimaxRisk_lower_bound` is
false: for `(p, s, L, s', L', q, r) = (1, 1, 1, 2, 1, 2, 2)` and `ε = n⁻¹ ^ 3 ∈ (0, 1]`,
`minimaxRate 1 n 1 2 ε ≥ n ^ (-2 / 3)` while `holderMinimaxRisk ≤ C * n ^ (-4 / 5)`. -/
theorem not_holderMinimaxRisk_lower_bound_of_lt (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ¬ ∃ c > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      c * minimaxRate 1 n 1 2 ε ≤ holderMinimaxRisk 1 n 1 1 2 1 2 2 ε x₀ := by
  rintro ⟨c, hc, hlow⟩
  obtain ⟨C, hC, hup⟩ := holderMinimaxRisk_one_two_le x₀
  refine not_rate_two_thirds_le_four_fifths hc hC fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let ε : ℝ := (n : ℝ)⁻¹ ^ 3
  have hε0 : 0 < ε := pow_pos (inv_pos.mpr hn_pos) 3
  have hε1 : ε ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hn_pos.le) (inv_le_one_of_one_le₀ hn1)
  have hrate : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ minimaxRate 1 n 1 2 ε := by
    rw [minimaxRate_def]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    congr 1; norm_num
  exact (mul_le_mul_of_nonneg_left hrate hc.le).trans
    ((hlow n hn ε hε0 hε1).trans (hup n hn ε hε0.le le_rfl))

end Papers.arxiv_2511_18828
