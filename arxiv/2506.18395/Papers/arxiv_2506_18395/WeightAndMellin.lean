module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ziwei, Zheng Zhiyong, "The second
   moment of Ramanujan sums", arXiv:2506.18395, https://arxiv.org/abs/2506.18395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.MellinInversion

import PaperLib.Analysis.MellinTransform.Differential
import PaperLib.Analysis.MellinTransform.Plancherel
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smooth Compactly Supported Weights and Mellin Transform Properties

This module develops the weight function `W : ℝ → ℝ` and its Mellin transform `mellinW W`,
establishing entire holomorphicity, Mellin inversion, vertical polynomial decay, existence of
smooth cutoff families approximating `1_{(0, 1)}`, and refutation results showing that `W` cannot
literally equal `1` on `(0, 1)` while tending to `0` or decaying rapidly as `t → 0⁺` (nor can
`1_{(0, 1)}` replace `W` under rapid vertical decay).

Note on smoothness parameter: in Mathlib's `ℕ∞ω` order hierarchy (`open scoped ContDiff`),
`∞ = ((⊤ : ℕ∞) : ℕ∞ω)` denotes $C^\infty$ smoothness, whereas `⊤ : ℕ∞ω` (`ω`) denotes real
analyticity (which is incompatible with nonzero compact support on `ℝ`). All smooth compactly
supported weight hypotheses therefore use `ContDiff ℝ ∞ W`.

## Main declarations

- `Papers.arxiv_2506_18395.mellinW`, `Papers.arxiv_2506_18395.mellinW_apply`:
  Mellin transform of a real-valued weight `W`.
- `Papers.arxiv_2506_18395.exists_Icc_subset_Ioi_of_tsupport`,
  `Papers.arxiv_2506_18395.mellinW_eq_intervalIntegral`,
  `Papers.arxiv_2506_18395.differentiable_mellinW`,
  `Papers.arxiv_2506_18395.mellinW_eq_mellinInv`,
  `Papers.arxiv_2506_18395.mellinW_eq_mellinInv_integral`,
  `Papers.arxiv_2506_18395.mellinW_vertical_decay`,
  `Papers.arxiv_2506_18395.verticalIntegrable_mellinW`,
  `Papers.arxiv_2506_18395.integrable_one_add_abs_rpow_mul_norm_mellinW`: compact support,
  entireness, Mellin inversion, and rapid vertical decay for smooth compactly supported weights.
- `Papers.arxiv_2506_18395.exists_smoothCompactPositiveWeight`,
  `Papers.arxiv_2506_18395.exists_smoothCutoffFamily`: non-vacuity and smooth cutoff family
  approximating `1_{(0, 1)}` with explicit `O(1 / U)` Mellin and Parseval bounds.
- `Papers.arxiv_2506_18395.no_eq_one_Ioo_tendsto_zero_right`,
  `Papers.arxiv_2506_18395.no_eq_one_Ioo_rapid_decay_zero_right`: refutation of the literal
  `W = 1` on `(0, 1)` specification together with `W(t) → 0` or rapid decay as `t → 0⁺`.
- `Papers.arxiv_2506_18395.mellinW_indicator_Ioo_eq`,
  `Papers.arxiv_2506_18395.not_rapid_decay_indicator_Ioo`: Mellin transform `1 / s` of
  `1_{(0, 1)}` and failure of rapid vertical decay `\eqref{estimateW}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.18395v3`):
- Section 1.1 (`Main result`, `main.tex:125`): specification of `W` (`W(t) = 1` on `(0, 1)` and
  rapid decay as `t → 0⁺` and `t → +∞`) and comparison with smooth cutoff families.
- Section 2.1 (`\label{Mellin}`, `\label{Mi}`, `\label{estimateW}`): Mellin transform `Ŵ(s)`,
  Mellin inversion, and rapid vertical decay.
- Section 3.2: approximation `Ŵ(1) = 1 + O(1 / U)` and
  `(2πi)⁻¹ ∫_{(c₂)} Ŵ(2 - s₂) Ŵ(s₂) ds₂ = 1 / 2 + O(1 / U)`.

## Formalization notes

In Section 1.1 of `arXiv:2506.18395v3` (`main.tex:125`), `W : ℝ_{>0} → ℝ` is specified as a
smooth function such that `W(t) = 1` for `t ∈ (0, 1)` and `W(t)` decays rapidly for `t ∉ (0, 1)`
(i.e. as `t → 0⁺` and as `t → +∞`), with `W^(j)(t) ≪_j U^j` outside `(0, 1)` (`U ≥ 2`). No
function `W : ℝ → ℝ` can satisfy `W(t) = 1` on `(0, 1)` while tending to `0` as `t → 0⁺`
(`no_eq_one_Ioo_tendsto_zero_right`), nor satisfy `W(t) = 1` on `(0, 1)` together with rapid
polynomial decay `|W(t)| ≤ C * t^N` on `(0, 1)` (`no_eq_one_Ioo_rapid_decay_zero_right`).
Likewise, the discontinuous indicator `1_{(0, 1)}` has Mellin transform `1 / s`, which lacks the
rapid vertical decay `\eqref{estimateW}` (`O(|s|⁻²)` on `σ = 3 / 2`) required in the paper
(`not_rapid_decay_indicator_Ioo`). Replacing literal `W = 1` on `(0, 1)` with a smooth compactly
supported cutoff family `W_U` (`tsupport W_U ⊆ (0, 1)`, `W_U = 1` on `[1 / U, 1 - 1 / U]`) restores
smooth rapid vertical decay and recovers the Section 3.2 approximations `Ŵ(1) = 1 + O(1 / U)` and
`(2πi)⁻¹ ∫_{(c₂)} Ŵ(2 - s₂) Ŵ(s₂) ds₂ = 1 / 2 + O(1 / U)` (`exists_smoothCutoffFamily`).
-/

public section

open Filter MeasureTheory Set Real Complex
open scoped Topology ContDiff

namespace Papers.arxiv_2506_18395

/-! ### Definition of the weight Mellin transform -/

/-- The Mellin transform `Ŵ(s) = ∫_{0}^{∞} t^{s - 1} W(t) dt` of a real-valued weight `W`. -/
@[expose] noncomputable def mellinW (W : ℝ → ℝ) (s : ℂ) : ℂ :=
  mellin (fun t : ℝ ↦ (W t : ℂ)) s

/-- Pointwise evaluation of `mellinW`. -/
@[grind =]
theorem mellinW_apply (W : ℝ → ℝ) (s : ℂ) :
    mellinW W s = mellin (fun t : ℝ ↦ (W t : ℂ)) s :=
  rfl

/-! ### Support localization, interval integral, and entireness -/

/-- If `W : ℝ → ℝ` has compact support with `tsupport W ⊆ Set.Ioi 0`, then `tsupport W` is
contained in a compact interval `[a, b]` with `0 < a ≤ b`, and `W` vanishes outside `[a, b]`. -/
theorem exists_Icc_subset_Ioi_of_tsupport {W : ℝ → ℝ} (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ tsupport W ⊆ Set.Icc a b ∧ ∀ t ∉ Set.Icc a b, W t = 0 := by
  rcases Set.eq_empty_or_nonempty (tsupport W) with h_empty | h_ne
  · refine ⟨1, 1, zero_lt_one, le_rfl, ?_, fun t _ ↦ ?_⟩
    · rw [h_empty]
      exact Set.empty_subset _
    · by_contra ht
      have hmem : t ∈ tsupport W := subset_tsupport W (Function.mem_support.mpr ht)
      rw [h_empty] at hmem
      exact hmem
  · have h_comp : IsCompact (tsupport W) := hW_supp
    obtain ⟨a, ha_mem, ha_min⟩ := h_comp.exists_isMinOn h_ne continuousOn_id
    obtain ⟨b, hb_mem, hb_max⟩ := h_comp.exists_isMaxOn h_ne continuousOn_id
    have ha_pos : 0 < a := hW_pos ha_mem
    have hab : a ≤ b := ha_min hb_mem
    have hsub : tsupport W ⊆ Set.Icc a b := fun t ht ↦ ⟨ha_min ht, hb_max ht⟩
    refine ⟨a, b, ha_pos, hab, hsub, fun t ht ↦ ?_⟩
    by_contra hwt
    exact ht (hsub (subset_tsupport W (Function.mem_support.mpr hwt)))

private lemma mellinW_eq_setIntegral_Icc {W : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hsupp : tsupport W ⊆ Set.Icc a b) (s : ℂ) :
    mellinW W s = ∫ t : ℝ in Set.Icc a b, (t : ℂ) ^ (s - 1) * (W t : ℂ) := by
  rw [mellinW_apply, mellin]
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun t ht ↦ ha.trans_le ht.1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub ?_
  intro t ⟨_, hnot⟩
  have hwt : W t = 0 := by
    by_contra hne
    exact hnot (hsupp (subset_tsupport W (Function.mem_support.mpr hne)))
  simp [hwt]

/-- When `tsupport W ⊆ Set.Icc a b` with `0 < a ≤ b`, `mellinW W s` equals the interval integral
`∫ t in a..b, (t : ℂ) ^ (s - 1) * (W t : ℂ)`. -/
theorem mellinW_eq_intervalIntegral {W : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsupp : tsupport W ⊆ Set.Icc a b) (s : ℂ) :
    mellinW W s = ∫ t in a..b, (t : ℂ) ^ (s - 1) * (W t : ℂ) := by
  rw [mellinW_eq_setIntegral_Icc ha hsupp s,
    intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]

private lemma exists_Icc_subset_Ioi_of_tsupport_complex {g : ℝ → ℂ}
    (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Set.Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ tsupport g ⊆ Set.Icc a b ∧ ∀ t ∉ Set.Icc a b, g t = 0 := by
  rcases Set.eq_empty_or_nonempty (tsupport g) with he | hne
  · refine ⟨1, 1, zero_lt_one, le_rfl, he ▸ Set.empty_subset _, fun t _ ↦ ?_⟩
    by_contra hne
    have hmem : t ∈ tsupport g := subset_tsupport g (Function.mem_support.mpr hne)
    rw [he] at hmem
    exact hmem
  · obtain ⟨a, ha_mem, ha_min⟩ := hg_supp.exists_isMinOn hne continuousOn_id
    obtain ⟨b, hb_mem, hb_max⟩ := hg_supp.exists_isMaxOn hne continuousOn_id
    have hsub : tsupport g ⊆ Set.Icc a b := fun t ht ↦ ⟨ha_min ht, hb_max ht⟩
    refine ⟨a, b, hg_pos ha_mem, ha_min hb_mem, hsub, fun t ht ↦ ?_⟩
    by_contra hne
    exact ht (hsub (subset_tsupport g (Function.mem_support.mpr hne)))

private lemma mellinConvergent_of_compact_Ioi {g : ℝ → ℂ} (hg : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Set.Ioi 0) (s : ℂ) :
    MellinConvergent g s := by
  have hg_loc : LocallyIntegrableOn g (Set.Ioi 0) :=
    hg.continuousOn.locallyIntegrableOn measurableSet_Ioi
  obtain ⟨a, b, ha, _, _, hzero⟩ := exists_Icc_subset_Ioi_of_tsupport_complex hg_supp hg_pos
  have htop : g =O[atTop] (· ^ (-(s.re + 1))) :=
    Asymptotics.IsBigO.of_bound 0 ((eventually_gt_atTop b).mono fun t ht ↦ by
      have hgt : g t = 0 := hzero t fun hmem ↦ not_lt_of_ge hmem.2 ht
      simp [hgt])
  have hbot : g =O[𝓝[>] 0] (· ^ (-(s.re - 1))) :=
    Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.mono (Ioo_mem_nhdsGT ha) fun t ht ↦ by
      have hgt : g t = 0 := hzero t fun hmem ↦ not_lt_of_ge hmem.1 ht.2
      simp [hgt])
  exact mellinConvergent_of_isBigO_rpow hg_loc htop (lt_add_one s.re) hbot (sub_one_lt s.re)

/-- For a smooth compactly supported weight `W : ℝ → ℝ` with `tsupport W ⊆ Set.Ioi 0`, the Mellin
transform `mellinW W` is entire on `ℂ`. -/
theorem differentiable_mellinW {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) :
    Differentiable ℂ (mellinW W) := by
  intro s
  have hW_cont : Continuous W := hW_diff.continuous
  let g : ℝ → ℂ := fun t ↦ (W t : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp hW_cont
  have hg_loc : LocallyIntegrableOn g (Set.Ioi 0) :=
    hg_cont.continuousOn.locallyIntegrableOn measurableSet_Ioi
  obtain ⟨a, b, ha, _, _, hzero⟩ := exists_Icc_subset_Ioi_of_tsupport hW_supp hW_pos
  have htop : g =O[atTop] (· ^ (-(s.re + 1))) :=
    Asymptotics.IsBigO.of_bound 0 ((eventually_gt_atTop b).mono fun t ht ↦ by
      have hgt : W t = 0 := hzero t fun hmem ↦ not_lt_of_ge hmem.2 ht
      simp [g, hgt])
  have hbot : g =O[𝓝[>] 0] (· ^ (-(s.re - 1))) :=
    Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.mono (Ioo_mem_nhdsGT ha) fun t ht ↦ by
      have hgt : W t = 0 := hzero t fun hmem ↦ not_lt_of_ge hmem.1 ht.2
      simp [g, hgt])
  exact mellin_differentiableAt_of_isBigO_rpow hg_loc htop (lt_add_one s.re) hbot (sub_one_lt s.re)

/-! ### Vertical polynomial decay, vertical integrability, and Mellin inversion -/

private lemma tsupport_ofReal_comp_subset {f : ℝ → ℝ} :
    tsupport (fun t : ℝ ↦ (f t : ℂ)) ⊆ tsupport f := by
  refine closure_mono fun t ht ↦ ?_
  simpa only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using ht

private lemma hasCompactSupport_ofReal_comp {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun t : ℝ ↦ (f t : ℂ)) :=
  hf.of_isClosed_subset isClosed_closure tsupport_ofReal_comp_subset

private lemma tsupport_eulerHomogOp_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} :
    tsupport (eulerHomogOp f) ⊆ tsupport f := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_closure
  by_contra hnt
  rw [notMem_tsupport_iff_eventuallyEq] at hnt
  have hzero : eulerHomogOp f t = 0 := by
    simp [eulerHomogOp_apply, hnt.deriv_eq]
  exact ht hzero

private lemma tsupport_eulerHomogOp_iterate_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (n : ℕ) :
    tsupport (eulerHomogOp^[n] f) ⊆ tsupport f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact tsupport_eulerHomogOp_subset.trans ih

private lemma contDiff_eulerHomogOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (eulerHomogOp f) := by
  rw [eulerHomogOp_def]
  refine contDiff_id.smul ?_
  have hf' : ContDiff ℝ (∞ + 1) f := by simpa using hf
  have hderiv : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_succ_iff_fderiv.1 hf').2.2
  change ContDiff ℝ ∞ (fun t : ℝ ↦ (fderiv ℝ f t : ℝ → E) 1)
  exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.comp hderiv

private lemma contDiff_eulerHomogOp_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (eulerHomogOp^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_eulerHomogOp ih

private lemma tsupport_eulerHomogOp_iterate_ofReal_subset {W : ℝ → ℝ} (n : ℕ) :
    tsupport (eulerHomogOp^[n] (fun t : ℝ ↦ (W t : ℂ))) ⊆ tsupport W :=
  (tsupport_eulerHomogOp_iterate_subset n).trans tsupport_ofReal_comp_subset

private lemma hasCompactSupport_eulerHomogOp_iterate_ofReal {W : ℝ → ℝ}
    (hW_supp : HasCompactSupport W) (n : ℕ) :
    HasCompactSupport (eulerHomogOp^[n] (fun t : ℝ ↦ (W t : ℂ))) :=
  hW_supp.of_isClosed_subset isClosed_closure (tsupport_eulerHomogOp_iterate_ofReal_subset n)

/-- **Vertical polynomial decay**: for any `W : ℝ → ℝ` that is smooth (`C^∞`) and compactly
supported inside `(0, ∞)`, any closed abscissa interval `[a, b]`, and any `E : ℕ`, there exists
`C > 0` such that `(1 + |y|) ^ E * ‖mellinW W (σ + y * I)‖ ≤ C` for all `σ ∈ [a, b]` and `y : ℝ`.
-/
theorem mellinW_vertical_decay {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {a b : ℝ} (hab : a ≤ b) (E : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc a b, ∀ y : ℝ,
      (1 + |y|) ^ E * ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C := by
  let f : ℝ → ℂ := fun t ↦ (W t : ℂ)
  have hf_diff : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hW_diff
  have hf_iter_diff : ∀ k : ℕ, DifferentiableOn ℝ (eulerHomogOp^[k] f) (Set.Ioi 0) :=
    fun k ↦ ((contDiff_eulerHomogOp_iterate hf_diff k).differentiable (by simp)).differentiableOn
  have hf_iter_conv : ∀ k : ℕ, ∀ σ : ℝ, MellinConvergent (eulerHomogOp^[k] f) σ := by
    intro k σ
    refine mellinConvergent_of_compact_Ioi (contDiff_eulerHomogOp_iterate hf_diff k).continuous
      (hasCompactSupport_eulerHomogOp_iterate_ofReal hW_supp k)
      ((tsupport_eulerHomogOp_iterate_ofReal_subset k).trans hW_pos) σ
  have hm_norm_bound : ∀ k : ℕ, ∀ σ ∈ Set.Icc a b, ∀ y : ℝ,
      |y| ^ k * ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        mellinL1Norm (eulerHomogOp^[k] f) a + mellinL1Norm (eulerHomogOp^[k] f) b := by
    intro k σ hσ y
    have hpow_le : |y| ^ k ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ k := by
      refine pow_le_pow_left₀ (abs_nonneg y) ?_ k
      have him : ((σ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      simpa [him] using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
    have h1 := mul_le_mul_of_nonneg_right hpow_le
      (norm_nonneg (mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)))
    have h2 := norm_pow_mul_norm_mellin_vertical_le (f := f) (σ := σ) (n := k)
      (fun j _ ↦ hf_iter_diff j) (fun j _ ↦ hf_iter_conv j σ) y
    have hL1_le : mellinL1Norm (eulerHomogOp^[k] f) σ ≤
        mellinL1Norm (eulerHomogOp^[k] f) a + mellinL1Norm (eulerHomogOp^[k] f) b := by
      rcases hab.eq_or_lt with rfl | hab_lt
      · have hσa : σ = a := le_antisymm hσ.2 hσ.1
        subst hσa
        exact le_add_of_le_of_nonneg le_rfl (mellinL1Norm_nonneg _ _)
      · have ha_c := hf_iter_conv k a
        have hb_c := hf_iter_conv k b
        have hθ₀ : 0 ≤ (σ - a) / (b - a) := div_nonneg (sub_nonneg.2 hσ.1) (sub_pos.2 hab_lt).le
        have hθ₁ : (σ - a) / (b - a) ≤ 1 :=
          (div_le_one (sub_pos.2 hab_lt)).2 (sub_le_sub_right hσ.2 a)
        have hcomb : (1 - (σ - a) / (b - a)) * a + ((σ - a) / (b - a)) * b = σ := by
          have hba : b - a ≠ 0 := (sub_pos.2 hab_lt).ne'
          field_simp [hba]
          ring
        have hhold := mellinL1Norm_le_rpow_mul_rpow ha_c hb_c hθ₀ hθ₁
        rw [hcomb] at hhold
        set u := mellinL1Norm (eulerHomogOp^[k] f) a
        set v := mellinL1Norm (eulerHomogOp^[k] f) b
        have hu_nn : 0 ≤ u := mellinL1Norm_nonneg _ _
        have hv_nn : 0 ≤ v := mellinL1Norm_nonneg _ _
        set m := max u v
        have hm_nn : 0 ≤ m := le_max_of_le_left hu_nn
        have h1θ : 0 ≤ 1 - (σ - a) / (b - a) := sub_nonneg.2 hθ₁
        have hpow_le : u ^ (1 - (σ - a) / (b - a)) * v ^ ((σ - a) / (b - a)) ≤
            m ^ (1 - (σ - a) / (b - a)) * m ^ ((σ - a) / (b - a)) :=
          mul_le_mul (Real.rpow_le_rpow hu_nn (le_max_left u v) h1θ)
            (Real.rpow_le_rpow hv_nn (le_max_right u v) hθ₀)
            (Real.rpow_nonneg hv_nn _) (Real.rpow_nonneg hm_nn _)
        have hm_pow : m ^ (1 - (σ - a) / (b - a)) * m ^ ((σ - a) / (b - a)) = m := by
          rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
          · rw [← hm0]
            by_cases h1 : 1 - (σ - a) / (b - a) = 0
            · have h2 : (σ - a) / (b - a) = 1 := by linarith
              rw [h2, Real.zero_rpow one_ne_zero, mul_zero]
            · rw [Real.zero_rpow h1, zero_mul]
          · rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
        exact hhold.trans (hpow_le.trans (hm_pow.le.trans (max_le
          (le_add_of_le_of_nonneg le_rfl hv_nn) (le_add_of_nonneg_of_le hu_nn le_rfl))))
    exact h1.trans (h2.trans hL1_le)
  let M : ℕ → ℝ := fun k ↦
    mellinL1Norm (eulerHomogOp^[k] f) a + mellinL1Norm (eulerHomogOp^[k] f) b
  let C : ℝ := 1 + ∑ k ∈ Finset.range (E + 1), (E.choose k : ℝ) * M k
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦
    add_nonneg (mellinL1Norm_nonneg _ _) (mellinL1Norm_nonneg _ _)
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (E + 1), (E.choose k : ℝ) * M k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_nn k)
    linarith
  refine ⟨C, hC_pos, fun σ hσ y ↦ ?_⟩
  have hbinom : (1 + |y|) ^ E = ∑ k ∈ Finset.range (E + 1), (E.choose k : ℝ) * |y| ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  rw [hbinom, Finset.sum_mul]
  have hsum_le :
      ∑ k ∈ Finset.range (E + 1), (E.choose k : ℝ) * |y| ^ k *
        ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ∑ k ∈ Finset.range (E + 1), (E.choose k : ℝ) * M k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm_norm_bound k σ hσ y) (Nat.cast_nonneg _)
  exact hsum_le.trans (by dsimp only [C]; linarith)

/-- Along any vertical line `Re s = σ`, `(1 + |y|) ^ A * ‖mellinW W (σ + y * I)‖` is integrable
for every real power `A : ℝ`. -/
theorem integrable_one_add_abs_rpow_mul_norm_mellinW {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) (σ A : ℝ) :
    Integrable (fun y : ℝ ↦
      (1 + |y|) ^ A * ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖) volume := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max A 0 + 2)
  obtain ⟨C, _, hC⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos (le_refl σ) N
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ (1 + |y|) ^ A * ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖) volume := by
    have hcont1 : Continuous (fun y : ℝ ↦ (1 + |y|) ^ A) := by
      refine (continuous_const.add continuous_abs).rpow_const fun y ↦ Or.inl ?_
      change 1 + |y| ≠ 0
      linarith [abs_nonneg y]
    have hcont2 : Continuous (fun y : ℝ ↦ ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖) :=
      ((differentiable_mellinW hW_diff hW_supp hW_pos).continuous.comp
        (by fun_prop : Continuous fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I)).norm
    exact (hcont1.mul hcont2).aestronglyMeasurable
  refine (integrable_inv_one_add_sq.const_mul C).mono' hmeas (.of_forall fun y ↦ ?_)
  have hy1 : 1 ≤ 1 + |y| := le_add_of_nonneg_right (abs_nonneg y)
  have hy_pos : 0 < 1 + |y| := by positivity
  have hsq_le : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by
    rw [← sq_abs y, add_sq, one_pow, mul_one]
    nlinarith [abs_nonneg y]
  have hN_sub : A + 2 ≤ (N : ℝ) := by linarith [le_max_left A 0, hN]
  have hrpow_le : (1 + |y|) ^ A * (1 + |y|) ^ 2 ≤ (1 + |y|) ^ N := by
    rw [← Real.rpow_natCast (1 + |y|) 2, ← Real.rpow_add hy_pos, ← Real.rpow_natCast (1 + |y|) N]
    exact Real.rpow_le_rpow_of_exponent_le hy1 hN_sub
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (norm_nonneg _))]
  have h1 : (1 + |y|) ^ A * (1 + |y|) ^ 2 * ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C := by
    calc (1 + |y|) ^ A * (1 + |y|) ^ 2 * ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (1 + |y|) ^ N * ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_right hrpow_le (norm_nonneg _)
      _ ≤ C := hC σ ⟨le_rfl, le_rfl⟩ y
  have h2 : 0 < (1 + |y|) ^ 2 := by positivity
  have h3 : (1 + |y|) ^ A * ‖mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C * ((1 + |y|) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h2]
    linarith [h1]
  have h4 : C * ((1 + |y|) ^ 2)⁻¹ ≤ C * (1 + y ^ 2)⁻¹ := by
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq_le) ?_
    have h0 := hC σ ⟨le_rfl, le_rfl⟩ 0
    have hnn : 0 ≤ (1 + |(0 : ℝ)|) ^ N * ‖mellinW W ((σ : ℂ) + (0 : ℝ) * Complex.I)‖ :=
      by positivity
    exact hnn.trans h0
  exact h3.trans h4

/-- For any smooth compactly supported weight `W` in `(0, ∞)`, `mellinW W` is vertically
integrable along every vertical line `Re s = σ`. -/
theorem verticalIntegrable_mellinW {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) (σ : ℝ) :
    Complex.VerticalIntegrable (mellinW W) σ := by
  have hint := integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos σ 0
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ mellinW W ((σ : ℂ) + (y : ℂ) * Complex.I))
      volume :=
    ((differentiable_mellinW hW_diff hW_supp hW_pos).continuous.comp
      (by fun_prop : Continuous fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I)).aestronglyMeasurable
  refine hint.mono' hmeas (.of_forall fun y ↦ ?_)
  simp [Real.rpow_zero]

/-- **Mellin inversion for smooth compactly supported weights**: for every `c : ℝ` and `x > 0`,
`mellinInv c (mellinW W) x = (W x : ℂ)`. -/
theorem mellinW_eq_mellinInv {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    (c : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinInv c (mellinW W) x = (W x : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (W t : ℂ)
  have hf_diff : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hW_diff
  have hf_d0 : DifferentiableOn ℝ f (Set.Ioi 0) :=
    (hf_diff.differentiable (by simp)).differentiableOn
  have hf_d1 : DifferentiableOn ℝ (eulerHomogOp f) (Set.Ioi 0) :=
    ((contDiff_eulerHomogOp hf_diff).differentiable (by simp)).differentiableOn
  have hc0 : MellinConvergent f c :=
    mellinConvergent_of_compact_Ioi hf_diff.continuous (hasCompactSupport_ofReal_comp hW_supp)
      (tsupport_ofReal_comp_subset.trans hW_pos) c
  have hc1 : MellinConvergent (eulerHomogOp f) c :=
    mellinConvergent_of_compact_Ioi (contDiff_eulerHomogOp hf_diff).continuous
      (hasCompactSupport_eulerHomogOp_iterate_ofReal hW_supp 1)
      ((tsupport_eulerHomogOp_iterate_ofReal_subset 1).trans hW_pos) c
  have hc2 : MellinConvergent (eulerHomogOp^[2] f) c :=
    mellinConvergent_of_compact_Ioi (contDiff_eulerHomogOp_iterate hf_diff 2).continuous
      (hasCompactSupport_eulerHomogOp_iterate_ofReal hW_supp 2)
      ((tsupport_eulerHomogOp_iterate_ofReal_subset 2).trans hW_pos) c
  exact mellinInv_mellin_eq_of_eulerHomogOp_two hf_d0 hf_d1 hc0 hc1 hc2 hx

/-- Explicit vertical-integral form of `mellinW_eq_mellinInv`. -/
theorem mellinW_eq_mellinInv_integral {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
        mellinW W ((c : ℂ) + (y : ℂ) * Complex.I) = (W x : ℂ) := by
  have h := mellinW_eq_mellinInv hW_diff hW_supp hW_pos c hx
  rw [mellinInv, one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat] at h
  simpa only [smul_eq_mul] using h

/-! ### Non-vacuity and smooth cutoff family approximating `1_{(0, 1)}` -/

/-- Non-vacuity witness: there exists a smooth, non-negative, compactly supported weight
`W₀ : ℝ → ℝ` with `tsupport W₀ ⊆ Set.Ioo 0 1` and `W₀ (1 / 2) = 1`. -/
theorem exists_smoothCompactPositiveWeight :
    ∃ W₀ : ℝ → ℝ, ContDiff ℝ ∞ W₀ ∧ HasCompactSupport W₀ ∧ tsupport W₀ ⊆ Set.Ioo 0 1 ∧
      (∀ t, 0 ≤ W₀ t) ∧ W₀ (1 / 2) = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 8
      rOut := 1 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, fun _ ↦ b.nonneg, ?_⟩
  · rw [b.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)

private lemma memLp_two_mellinMeasure_of_compact_Ioi {g : ℝ → ℂ} (hg : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Set.Ioi 0) (σ : ℝ) :
    MemLp g 2 (mellinMeasure σ) := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  obtain ⟨a, b, ha, _, hsub, _⟩ := exists_Icc_subset_Ioi_of_tsupport_complex hg_supp hg_pos
  let h : ℝ → ℂ := fun t ↦ t ^ (σ - 1 / 2) • g t
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_or_ge t a with hta | hat
    · have hnt : t ∉ tsupport g := fun hm ↦ not_le_of_gt hta (hsub hm).1
      rw [notMem_tsupport_iff_eventuallyEq] at hnt
      have hev : h =ᶠ[𝓝 t] 0 := hnt.mono fun x hx ↦ by simp [h, hx]
      exact (continuousAt_const (y := (0 : ℂ))).congr hev.symm
    · have ht_pos : 0 < t := ha.trans_le hat
      have hr : ContinuousAt (fun x : ℝ ↦ x ^ (σ - 1 / 2)) t :=
        Real.continuousAt_rpow_const t (σ - 1 / 2) (Or.inl ht_pos.ne')
      exact hr.smul hg.continuousAt
  have hh_supp : HasCompactSupport h := by
    refine hg_supp.of_isClosed_subset isClosed_closure
      (closure_minimal (fun t ht ↦ ?_) isClosed_closure)
    apply subset_tsupport
    rw [Function.mem_support] at ht ⊢
    intro hgt
    exact ht (by simp [h, hgt])
  exact hh_cont.memLp_of_hasCompactSupport hh_supp

private lemma intervalIntegral_one_sub_bump_le {W : ℝ → ℝ} {U : ℝ} (hU : 4 ≤ U)
    (hW_cont : Continuous W) (hW_range : ∀ t, 0 ≤ W t ∧ W t ≤ 1)
    (hW_one : ∀ t ∈ Set.Icc (1 / U) (1 - 1 / U), W t = 1) (n : ℕ) :
    ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ n * ((W t : ℂ) - 1)‖ ≤ 2 / U := by
  have hU_pos : 0 < U := by linarith
  have h1U_4 : 1 / U ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hU
  have h1U_le : 1 / U ≤ 1 - 1 / U := by linarith
  have h1U_nn : 0 ≤ 1 / U := by positivity
  have h1m_le : 1 - 1 / U ≤ 1 := by linarith
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ n * ((W t : ℂ) - 1)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.pow n).mul
      ((Complex.continuous_ofReal.comp hW_cont).sub continuous_const)
  have _hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable 0 1
  have hg_01 : IntervalIntegrable g volume 0 (1 / U) := hg_cont.intervalIntegrable 0 (1 / U)
  have hg_12 : IntervalIntegrable g volume (1 / U) (1 - 1 / U) :=
    hg_cont.intervalIntegrable (1 / U) (1 - 1 / U)
  have hg_23 : IntervalIntegrable g volume (1 - 1 / U) 1 :=
    hg_cont.intervalIntegrable (1 - 1 / U) 1
  have hmid : ∫ t in (1 / U)..(1 - 1 / U), g t = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le h1U_le] at ht
    simp [g, hW_one t ⟨ht.1.le, ht.2⟩]
  have hsplit : ∫ t in (0 : ℝ)..1, g t =
      (∫ t in (0 : ℝ)..(1 / U), g t) + ∫ t in (1 - 1 / U)..1, g t := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals hg_01 hg_12).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (hg_01.trans hg_12) hg_23).symm
    rw [h2, h1, hmid, add_zero]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g t‖ ≤ 1 := fun t ht ↦ by
    dsimp only [g]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have h1 : t ^ n ≤ 1 := pow_le_one₀ ht.1 ht.2
    have h2 : ‖(W t : ℂ) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      exact ⟨by linarith [(hW_range t).1], by linarith [(hW_range t).2]⟩
    nlinarith [pow_nonneg ht.1 n, norm_nonneg ((W t : ℂ) - 1)]
  have hleft : ‖∫ t in (0 : ℝ)..(1 / U), g t‖ ≤ 1 / U := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1 / U)
      (C := 1) fun t ht ↦ by
        rw [Set.uIoc_of_le h1U_nn] at ht
        exact hbd t ⟨ht.1.le, ht.2.trans (by linarith)⟩
    simpa [abs_of_pos hU_pos] using hb
  have hright : ‖∫ t in (1 - 1 / U)..1, g t‖ ≤ 1 / U := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - 1 / U) (b := (1 : ℝ))
      (C := 1) fun t ht ↦ by
        rw [Set.uIoc_of_le h1m_le] at ht
        exact hbd t ⟨by linarith [ht.1], ht.2⟩
    simpa [show (1 : ℝ) - (1 - 1 / U) = 1 / U by ring, abs_of_pos hU_pos] using hb
  rw [hsplit]
  calc ‖(∫ t in (0 : ℝ)..(1 / U), g t) + ∫ t in (1 - 1 / U)..1, g t‖
      ≤ ‖∫ t in (0 : ℝ)..(1 / U), g t‖ + ‖∫ t in (1 - 1 / U)..1, g t‖ := norm_add_le _ _
    _ ≤ 1 / U + 1 / U := add_le_add hleft hright
    _ = 2 / U := by ring

/-- **Smooth cutoff family approximating `1_{(0, 1)}`**: for every `U ≥ 4`, there exists a smooth
compactly supported weight `W_U : ℝ → ℝ` with `tsupport W_U ⊆ Set.Ioo 0 1`, `0 ≤ W_U ≤ 1`,
`W_U = 1` on `[1 / U, 1 - 1 / U]`, `‖mellinW W_U 1 - 1‖ ≤ 2 / U`, and
`‖(2π)⁻¹ ∫_ℝ mellinW W_U (2 - (c₂ + iy)) mellinW W_U (c₂ + iy) dy - 1 / 2‖ ≤ 2 / U`
for every `c₂ : ℝ`. -/
theorem exists_smoothCutoffFamily {U : ℝ} (hU : 4 ≤ U) :
    ∃ W_U : ℝ → ℝ, ContDiff ℝ ∞ W_U ∧ HasCompactSupport W_U ∧ tsupport W_U ⊆ Set.Ioo 0 1 ∧
      (∀ t, 0 ≤ W_U t ∧ W_U t ≤ 1) ∧
      (∀ t ∈ Set.Icc (1 / U) (1 - 1 / U), W_U t = 1) ∧
      ‖mellinW W_U 1 - 1‖ ≤ 2 / U ∧
      ∀ c₂ : ℝ, ‖(2 * Real.pi : ℂ)⁻¹ *
        (∫ y : ℝ, mellinW W_U (2 - ((c₂ : ℂ) + (y : ℂ) * Complex.I)) *
          mellinW W_U ((c₂ : ℂ) + (y : ℂ) * Complex.I)) - 1 / 2‖ ≤ 2 / U := by
  have hU_pos : 0 < U := by linarith
  let b : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 2 - 1 / U
      rOut := 1 / 2 - 1 / (2 * U)
      rIn_pos := by
        have : 1 / U ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hU
        linarith
      rIn_lt_rOut := by
        have : 1 / (2 * U) < 1 / U := one_div_lt_one_div_of_lt hU_pos (by linarith)
        linarith }
  have hb_cont : Continuous (b : ℝ → ℝ) := b.continuous
  have hb_supp : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  have hb_tsupp : tsupport (b : ℝ → ℝ) ⊆ Set.Ioo 0 1 := by
    rw [b.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    dsimp only [b] at ht
    have h1 : 0 < 1 / (2 * U) := by positivity
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb_range : ∀ t, 0 ≤ b t ∧ b t ≤ 1 := fun t ↦ ⟨b.nonneg, b.le_one⟩
  have hb_one : ∀ t ∈ Set.Icc (1 / U) (1 - 1 / U), b t = 1 := by
    intro t ht
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp only [b]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb_pos : tsupport (b : ℝ → ℝ) ⊆ Set.Ioi 0 := hb_tsupp.trans Set.Ioo_subset_Ioi_self
  let f : ℝ → ℂ := fun t ↦ (b t : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp hb_cont
  have hf_supp : HasCompactSupport f := hasCompactSupport_ofReal_comp hb_supp
  have hf_pos : tsupport f ⊆ Set.Ioi 0 := tsupport_ofReal_comp_subset.trans hb_pos
  have hf_out : ∀ t ∉ Set.Ioc (0 : ℝ) 1, b t = 0 := by
    intro t ht
    by_contra hne
    exact ht (Set.Ioo_subset_Ioc_self (hb_tsupp (subset_tsupport (b : ℝ → ℝ)
      (Function.mem_support.mpr hne))))
  refine ⟨b, b.contDiff, hb_supp, hb_tsupp, hb_range, hb_one, ?_, ?_⟩
  · have hm1 : mellinW b 1 = ∫ t in (0 : ℝ)..1, (b t : ℂ) := by
      rw [mellinW_apply, mellin]
      have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
        (fun t ht ↦ by simp [hf_out t ht.2])]
      rw [← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr fun t _ ↦ by simp
    have hone : (1 : ℂ) = ∫ _ in (0 : ℝ)..1, (1 : ℂ) := by simp
    rw [hm1, hone, ← intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)]
    simpa only [pow_zero, one_mul] using
      intervalIntegral_one_sub_bump_le hU hb_cont hb_range hb_one 0
  · intro c₂
    have hm_comm : (∫ y : ℝ, mellinW b (2 - ((c₂ : ℂ) + (y : ℂ) * Complex.I)) *
          mellinW b ((c₂ : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ, mellin f ((c₂ : ℂ) + (y : ℂ) * Complex.I) *
          mellin f (2 - ((c₂ : ℂ) + (y : ℂ) * Complex.I)) :=
      integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp_rw [mellinW_apply]; rw [mul_comm])
    have hp := (integral_cpow_mul_eq_mellin_parseval (f := f) (g := f) (w := 2) (σ := c₂)
      (mellinConvergent_of_compact_Ioi hf_cont hf_supp hf_pos c₂)
      (memLp_two_mellinMeasure_of_compact_Ioi hf_cont hf_supp hf_pos c₂)
      (mellinConvergent_of_compact_Ioi hf_cont hf_supp hf_pos ((2 : ℂ).re - c₂))
      (memLp_two_mellinMeasure_of_compact_Ioi hf_cont hf_supp hf_pos ((2 : ℂ).re - c₂))).symm
    rw [hm_comm, hp]
    have hIoc : (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((2 : ℂ) - 1) * f t * f t) =
        ∫ t in (0 : ℝ)..1, (t : ℂ) * (b t : ℂ) ^ 2 := by
      have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
        (fun t ht ↦ by simp [f, hf_out t ht.2])]
      rw [← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      norm_num
      simp [f, sq, mul_assoc]
    have hhalf : (1 / 2 : ℂ) = ∫ t in (0 : ℝ)..1, (t : ℂ) := by
      rw [intervalIntegral.integral_ofReal, integral_id]
      norm_num
    rw [hIoc, hhalf, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * (b t : ℂ) ^ 2).intervalIntegrable 0 1)
      (Complex.continuous_ofReal.intervalIntegrable 0 1)]
    let b2 : ℝ → ℝ := fun t ↦ b t ^ 2
    have hb2_cont : Continuous b2 := hb_cont.pow 2
    have hb2_range : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun t ↦ by
      refine ⟨sq_nonneg _, ?_⟩
      have h0 := (hb_range t).1
      have h1 := (hb_range t).2
      nlinarith
    have hb2_one : ∀ t ∈ Set.Icc (1 / U) (1 - 1 / U), b2 t = 1 := fun t ht ↦ by
      simp [b2, hb_one t ht]
    have heq_sub : (∫ t in (0 : ℝ)..1, (t : ℂ) * (b t : ℂ) ^ 2 - (t : ℂ)) =
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (1 : ℕ) * ((b2 t : ℂ) - 1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [b2, pow_one, Complex.ofReal_pow]
      ring
    rw [heq_sub]
    exact intervalIntegral_one_sub_bump_le hU hb2_cont hb2_range hb2_one 1

/-! ### Literal `W = 1` on `(0, 1)` refutations and `\eqref{estimateW}`

The first two theorems refute the literal `W = 1` on `(0, 1)` specification together with
`W(t) → 0` or rapid decay as `t → 0⁺`; the remaining two show why the discontinuous indicator
`1_{(0, 1)}` also fails rapid vertical decay `\eqref{estimateW}`. -/

/-- No function `W : ℝ → ℝ` can both tend to `0` as `t → 0⁺` and equal `1` on all of `(0, 1)`.
-/
theorem no_eq_one_Ioo_tendsto_zero_right :
    ¬ ∃ W : ℝ → ℝ, Tendsto W (𝓝[>] 0) (𝓝 0) ∧ (∀ t ∈ Set.Ioo 0 1, W t = 1) := by
  rintro ⟨W, hW_lim, hW_in⟩
  have h1 : Tendsto W (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (hW_in t ht).symm
  exact one_ne_zero (tendsto_nhds_unique h1 hW_lim)

/-- No function `W : ℝ → ℝ` can both satisfy rapid polynomial decay `|W t| ≤ C * t ^ N` on
`(0, 1)` for all `N : ℕ` and equal `1` on all of `(0, 1)`. -/
theorem no_eq_one_Ioo_rapid_decay_zero_right :
    ¬ ∃ W : ℝ → ℝ, (∀ N : ℕ, ∃ C : ℝ, ∀ t ∈ Set.Ioo 0 1, |W t| ≤ C * t ^ N) ∧
      (∀ t ∈ Set.Ioo 0 1, W t = 1) := by
  rintro ⟨W, hW_decay, hW_in⟩
  obtain ⟨C, hC⟩ := hW_decay 1
  let t : ℝ := min (1 / 2) (1 / (2 * (|C| + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_bd := hC t ⟨ht_pos, ht_lt⟩
  rw [hW_in t ⟨ht_pos, ht_lt⟩, abs_one, pow_one] at ht_bd
  have ht_le : t ≤ 1 / (2 * (|C| + 1)) := min_le_right _ _
  have hC_le : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
  have hmul : C * t ≤ (|C| + 1) * (1 / (2 * (|C| + 1))) :=
    mul_le_mul hC_le ht_le ht_pos.le (by positivity)
  have hhalf : (|C| + 1) * (1 / (2 * (|C| + 1))) = 1 / 2 := by
    have hpos : (|C| + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  linarith

/-- The Mellin transform of `1_{(0, 1)}` equals `1 / s` for `0 < s.re`. -/
theorem mellinW_indicator_Ioo_eq {s : ℂ} (hs : 0 < s.re) :
    mellinW (Set.indicator (Set.Ioo 0 1) (fun _ ↦ (1 : ℝ))) s = 1 / s := by
  have hm := (hasMellin_one_Ioc hs).2
  rw [mellinW_apply, mellin]
  rw [mellin] at hm
  rw [← hm]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := ae_iff.2 (by simp)
  filter_upwards [hne1] with t ht1 ht
  by_cases hlt : t < 1
  · have h1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht, hlt⟩
    have h2 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, hlt.le⟩
    simp [h1, h2]
  · have hgt : 1 < t := lt_of_le_of_ne (not_lt.mp hlt) ht1.symm
    have h1 : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ not_le_of_gt hgt h.2.le
    have h2 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_le_of_gt hgt h.2
    simp [h1, h2]

/-- The Mellin transform of `1_{(0, 1)}` along `σ = 3 / 2` fails `O(|y|⁻²)` decay. -/
theorem not_rapid_decay_indicator_Ioo :
    ¬ ∃ C : ℝ, ∀ y : ℝ, (1 + |y|) ^ 2 *
      ‖mellinW (Set.indicator (Set.Ioo 0 1) (fun _ ↦ (1 : ℝ)))
        ((3 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C := by
  rintro ⟨C, hC⟩
  let y : ℝ := 2 * |C| + 2
  have hy_pos : 0 < y := by positivity
  let s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * Complex.I
  have hs_re : 0 < s.re := by simp [s]
  have hval : mellinW (Set.indicator (Set.Ioo 0 1) (fun _ ↦ (1 : ℝ))) s = 1 / s :=
    mellinW_indicator_Ioo_eq hs_re
  have hbd := hC y
  change (1 + |y|) ^ 2 *
    ‖mellinW (Set.indicator (Set.Ioo 0 1) (fun _ ↦ (1 : ℝ))) s‖ ≤ C at hbd
  rw [hval, one_div, norm_inv] at hbd
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs_re
    exact lt_irrefl 0 hs_re
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  have hs_norm_le : ‖s‖ ≤ 2 * (1 + |y|) := by
    have hadd : ‖s‖ ≤ ‖(3 / 2 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
    have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have hyi : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
    linarith [abs_nonneg y]
  have hinv_le : (2 * (1 + |y|))⁻¹ ≤ ‖s‖⁻¹ := inv_anti₀ hs_norm_pos hs_norm_le
  have hy1_pos : 0 < 1 + |y| := by positivity
  have hlow : (1 + |y|) / 2 ≤ (1 + |y|) ^ 2 * ‖s‖⁻¹ := by
    have heq : (1 + |y|) / 2 = (1 + |y|) ^ 2 * (2 * (1 + |y|))⁻¹ := by
      field_simp [hy1_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
  have hbig : C < (1 + |y|) / 2 := by
    rw [abs_of_pos hy_pos]
    dsimp only [y]
    linarith [le_abs_self C]
  linarith

end Papers.arxiv_2506_18395
