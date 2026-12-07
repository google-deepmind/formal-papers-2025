module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Himmel, "Homogeneity",
   arXiv:2509.25227 (v2), https://arxiv.org/abs/2509.25227. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2509_25227.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Equality Problem of Homogeneity Functions, Cauchy Equations, and Cauchy Quotients

This module formalizes Sections 6, 7, and 8 of Martin Himmel, *Homogeneity* (`arXiv:2509.25227v2`).

Specifically, we establish:
1. Solutions to the equality problem for the four canonical homogeneity operators on intervals
   (`mulHom`, `addHom`, `logHom`, and `expHom`), characterizing when two generators determine the
   same homogeneity function up to a positive multiplicative factor or an additive constant,
   together with continuity-at-zero repairs and open-interval counterexamples when `0 ∈ I` and
   `0 ∉ T`.
2. Equivalent formulations of the four classical Cauchy functional equations (`IsAdditiveOn`,
   `IsExponentialOn`, `IsLogarithmicOn`, and `IsMultiplicativeOn`) in terms of the four homogeneity
   functions.
3. Shift and scale transport formulas for the $k$-variable additive, multiplicative, exponential
   (beta-type), and logarithmic Cauchy quotients (`addCauchyQuotient`, `mulCauchyQuotient`,
   `expCauchyQuotient`, and `logCauchyQuotient`), both for general multiplicative homogeneity
   functions `IsMulHomogeneousWith` and for the four canonical homogeneity operators.

## Main declarations

* `Papers.arxiv_2509_25227.eq_mul_of_mulHom_eq`, `mulHom_eq_iff_eq_mul`,
  `eq_mul_of_mulHom_eq_of_continuousWithinAt_zero`,
  `mulHom_eq_not_proportional_counterexample`: equality problem for `mulHom`.
* `Papers.arxiv_2509_25227.eq_add_const_of_addHom_eq`, `addHom_eq_iff_eq_add_const`: equality
  problem for `addHom`.
* `Papers.arxiv_2509_25227.eq_add_const_of_logHom_eq`, `logHom_eq_iff_eq_add_const`,
  `eq_add_const_of_logHom_eq_of_continuousWithinAt_zero`,
  `logHom_eq_not_add_const_counterexample`: equality problem for `logHom`.
* `Papers.arxiv_2509_25227.eq_mul_of_expHom_eq`, `expHom_eq_iff_eq_mul`: equality problem for
  `expHom`.
* `Papers.arxiv_2509_25227.isAdditiveOn_iff_addHom_eq`, `isAdditiveOn_iff_expHom_eq`,
  `isExponentialOn_iff_addHom_eq`, `isExponentialOn_iff_expHom_eq`,
  `isLogarithmicOn_iff_mulHom_eq`, `isLogarithmicOn_iff_logHom_eq`,
  `isMultiplicativeOn_iff_mulHom_eq`, `isMultiplicativeOn_iff_logHom_eq`: characterizations of
  the four Cauchy equations via homogeneity functions.
* `Papers.arxiv_2509_25227.mulCauchyQuotient_scale_of_isMulHomogeneousWith`,
  `expCauchyQuotient_scale_of_isMulHomogeneousWith`, `addCauchyQuotient_shift`,
  `mulCauchyQuotient_scale`, `mulCauchyQuotient_scale_of_pos`, `expCauchyQuotient_shift`,
  `expCauchyQuotient_shift_of_pos`, `logCauchyQuotient_scale`, `expCauchyQuotient_scale_mulHom`,
  `expCauchyQuotient_scale_eq_mul_expCauchyQuotient`: transport of homogeneity across Cauchy
  quotients.

## Source correspondence

* Section 6 (`Homogeneity.tex`, lines 1760–1882): equality problem
  for multiplicative (Remark 14, lines 1768–1792), additive (Remark 15, lines 1795–1821),
  logarithmic (Remark 16, lines 1823–1849), and exponential (Remark 17, lines 1852–1881)
  homogeneity functions.
* Section 7 (`Homogeneity.tex`, lines 1885–2170): characterizations of additive (Remark 18, lines
  1891–1955), exponential (Remark 19, lines 1959–2026), logarithmic (Remark 20, lines 2031–2099),
  and multiplicative (Remark 21, lines 2101–2169) Cauchy functional equations; divisions by `f x`
  carry explicit `f x ≠ 0` hypotheses.
* Section 8 (`Homogeneity.tex`, lines 2172–2251): homogeneity transport identities for the four
  $k$-variable Cauchy quotients.

## Formalization Notes

* Section 6, Remarks 14 and 16 (`Homogeneity.tex`, lines 1768–1792 and 1823–1849): the statements
  assert that on any non-empty intervals `I, T ⊆ ℝ` with `T · I ⊆ I`, equality of multiplicative
  (respectively logarithmic) homogeneity functions on `I × T` forces `f / g` (respectively `f - g`)
  to be constant on `I` via zero-degree homogeneity `h(t * x) = h(x)`. When `0 ∈ I` and `0 ∉ T`,
  positive scalings `t ∈ T` preserve the sign subsets `I ∩ (0, +∞)`, `{0}`, and `I ∩ (-∞, 0)`
  separately; for example, on the open intervals `I = (-1, 1)` and `T = (0, 1)`, step functions
  jumping at `0` have identical multiplicative or logarithmic homogeneity functions on `I × T`
  without being globally proportional or differing by a single constant on `I`
  (`mulHom_eq_not_proportional_counterexample`, `logHom_eq_not_add_const_counterexample`). Global
  constancy holds sharply under `0 ∉ I ∨ 0 ∈ T` (`eq_mul_of_mulHom_eq`, `eq_add_const_of_logHom_eq`)
  or under continuity of `f / g` (respectively `f - g`) within `I` at `0`
  (`eq_mul_of_mulHom_eq_of_continuousWithinAt_zero`,
  `eq_add_const_of_logHom_eq_of_continuousWithinAt_zero`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_25227

/-! ### Internal Scale-Invariance and Interval Helpers -/

private lemma eq_at_zero_of_pos_scale_invariant {I S : Set ℝ} {h : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hS : S.OrdConnected) (hS_nontriv : S.Nontrivial)
    (hS_pos : ∀ s ∈ S, 0 < s) (hSI : ∀ x ∈ I, ∀ s ∈ S, s * x ∈ I)
    (hcont : ContinuousWithinAt h I 0) (hinv : ∀ x ∈ I, ∀ s ∈ S, h (s * x) = h x) :
    ∀ x ∈ I, h x = h 0 := by
  have hpos_const : ∀ x ∈ I ∩ Set.Ioi 0, ∀ y ∈ I ∩ Set.Ioi 0, h x = h y :=
    isConstOn_of_mul_invariant (hI.inter Set.ordConnected_Ioi) hS hS_nontriv
      (fun x hx s hs ↦ ⟨hSI x hx.1 s hs, mul_pos (hS_pos s hs) hx.2⟩)
      (Or.inl fun h0mem ↦ lt_irrefl (0 : ℝ) h0mem.2)
      (fun x hx s hs ↦ hinv x hx.1 s hs)
  have hneg_const : ∀ x ∈ I ∩ Set.Iio 0, ∀ y ∈ I ∩ Set.Iio 0, h x = h y :=
    isConstOn_of_mul_invariant (hI.inter Set.ordConnected_Iio) hS hS_nontriv
      (fun x hx s hs ↦ ⟨hSI x hx.1 s hs, mul_neg_of_pos_of_neg (hS_pos s hs) hx.2⟩)
      (Or.inl fun h0mem ↦ lt_irrefl (0 : ℝ) h0mem.2)
      (fun x hx s hs ↦ hinv x hx.1 s hs)
  intro x hx
  let u : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) * x
  have hu_mem : ∀ n : ℕ, u n ∈ I := by
    intro n
    have ht_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have ht_le : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rcases le_total 0 x with hx_nn | hx_np
    · refine hI.out h0 hx ⟨mul_nonneg ht_pos.le hx_nn, ?_⟩
      calc
        (1 / ((n : ℝ) + 1)) * x ≤ 1 * x := mul_le_mul_of_nonneg_right ht_le hx_nn
        _ = x := one_mul x
    · refine hI.out hx h0 ⟨?_, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hx_np⟩
      calc
        x = 1 * x := (one_mul x).symm
        _ ≤ (1 / ((n : ℝ) + 1)) * x := mul_le_mul_of_nonpos_right ht_le hx_np
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
  have hu_nhds : Filter.Tendsto u Filter.atTop (nhdsWithin 0 I) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Filter.Eventually.of_forall hu_mem⟩
  have hlim0 : Filter.Tendsto (h ∘ u) Filter.atTop (nhds (h 0)) :=
    hcont.tendsto.comp hu_nhds
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hhu : ∀ n : ℕ, h (u n) = h x := fun n ↦
      hneg_const (u n) ⟨hu_mem n, mul_neg_of_pos_of_neg (by positivity) hx_neg⟩ x ⟨hx, hx_neg⟩
    have hlimx : Filter.Tendsto (h ∘ u) Filter.atTop (nhds (h x)) := by
      have heq_fn : h ∘ u = fun _ : ℕ ↦ h x := funext hhu
      rw [heq_fn]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlimx hlim0
  · rfl
  · have hhu : ∀ n : ℕ, h (u n) = h x := fun n ↦
      hpos_const (u n) ⟨hu_mem n, mul_pos (by positivity) hx_pos⟩ x ⟨hx, hx_pos⟩
    have hlimx : Filter.Tendsto (h ∘ u) Filter.atTop (nhds (h x)) := by
      have heq_fn : h ∘ u = fun _ : ℕ ↦ h x := funext hhu
      rw [heq_fn]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlimx hlim0

private lemma isConstOn_of_mul_invariant_of_continuousWithinAt_zero {I T : Set ℝ} {h : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (hcont : ContinuousWithinAt h I 0)
    (hinv : ∀ x ∈ I, ∀ t ∈ T, h (t * x) = h x) :
    ∀ x ∈ I, h x = h 0 := by
  by_cases h0T : 0 ∈ T
  · intro x hx
    simpa only [zero_mul] using (hinv x hx 0 h0T).symm
  · obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hT_nontriv
    have ht₁_ne : t₁ ≠ 0 := fun hzero ↦ h0T (hzero ▸ ht₁)
    rcases lt_or_gt_of_ne ht₁_ne with ht₁_neg | ht₁_pos
    · have hT_neg : ∀ t ∈ T, t < 0 := by
        intro t ht
        by_contra ht_nn
        push Not at ht_nn
        exact h0T (hT.out ht₁ ht ⟨ht₁_neg.le, ht_nn⟩)
      let S : Set ℝ := (fun t ↦ t₁ * t) '' T
      have hS_pos : ∀ s ∈ S, 0 < s := by
        rintro _ ⟨t, ht, rfl⟩
        exact mul_pos_of_neg_of_neg ht₁_neg (hT_neg t ht)
      have hS_ord : S.OrdConnected := by
        refine ⟨?_⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s ⟨hsa, hsb⟩
        have hmul : t₁ * (s / t₁) = s := mul_div_cancel₀ s ht₁_neg.ne
        refine ⟨s / t₁, hT.out hb ha ⟨by nlinarith, by nlinarith⟩, hmul⟩
      have hS_nontriv : S.Nontrivial :=
        ⟨t₁ * t₁, ⟨t₁, ht₁, rfl⟩, t₁ * t₂, ⟨t₂, ht₂, rfl⟩,
          fun heq ↦ hne (mul_left_cancel₀ ht₁_neg.ne heq)⟩
      have hSI : ∀ x ∈ I, ∀ s ∈ S, s * x ∈ I := by
        rintro x hx _ ⟨t, ht, rfl⟩
        rw [mul_assoc]
        exact hTI (t * x) (hTI x hx t ht) t₁ ht₁
      have hS_inv : ∀ x ∈ I, ∀ s ∈ S, h (s * x) = h x := by
        rintro x hx _ ⟨t, ht, rfl⟩
        rw [mul_assoc, hinv (t * x) (hTI x hx t ht) t₁ ht₁, hinv x hx t ht]
      exact eq_at_zero_of_pos_scale_invariant hI h0 hS_ord hS_nontriv hS_pos hSI hcont hS_inv
    · have hT_pos : ∀ t ∈ T, 0 < t := by
        intro t ht
        by_contra ht_np
        push Not at ht_np
        exact h0T (hT.out ht ht₁ ⟨ht_np, ht₁_pos.le⟩)
      exact eq_at_zero_of_pos_scale_invariant hI h0 hT ⟨t₁, ht₁, t₂, ht₂, hne⟩ hT_pos hTI hcont
        hinv

private lemma Ioo_unit_interval_props :
    (Set.Ioo (-1 : ℝ) 1).Nonempty ∧
      (Set.Ioo (-1 : ℝ) 1).OrdConnected ∧
      (Set.Ioo (0 : ℝ) 1).OrdConnected ∧
      (Set.Ioo (0 : ℝ) 1).Nontrivial ∧
      (∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, t₁ * t₂ ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * x ∈ Set.Ioo (-1 : ℝ) 1) := by
  refine ⟨⟨0, by norm_num⟩, Set.ordConnected_Ioo, Set.ordConnected_Ioo,
    ⟨1 / 3, by norm_num, 2 / 3, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩
    exact ⟨mul_pos ht₁0 ht₂0, by nlinarith⟩
  · rintro x ⟨hx_lo, hx_hi⟩ t ⟨ht0, ht1⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### Equality Problem of Homogeneity Functions -/

/-- On a non-empty interval `I` and a non-degenerate interval `T` with `T · I ⊆ I` and
`0 ∉ I ∨ 0 ∈ T`, if positive functions `f` and `g` on `I` have the same multiplicative homogeneity
function on `I × T`, then `f` and `g` are proportional by a positive constant `c > 0` on `I`. -/
theorem eq_mul_of_mulHom_eq {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (h0 : 0 ∉ I ∨ 0 ∈ T)
    (hf_pos : ∀ x ∈ I, 0 < f x) (hg_pos : ∀ x ∈ I, 0 < g x)
    (heq : ∀ x ∈ I, ∀ t ∈ T, mulHom f x t = mulHom g x t) :
    ∃ c > 0, ∀ x ∈ I, f x = c * g x := by
  have hinv : ∀ x ∈ I, ∀ t ∈ T, f (t * x) / g (t * x) = f x / g x := by
    intro x hx t ht
    have hfx_ne : f x ≠ 0 := (hf_pos x hx).ne'
    have hgx_ne : g x ≠ 0 := (hg_pos x hx).ne'
    have hgtx_ne : g (t * x) ≠ 0 := (hg_pos (t * x) (hTI x hx t ht)).ne'
    have h := heq x hx t ht
    rw [mulHom_apply, mulHom_apply] at h
    have hmul : f (t * x) * g x = g (t * x) * f x := (div_eq_div_iff hfx_ne hgx_ne).mp h
    exact (div_eq_div_iff hgtx_ne hgx_ne).mpr (by linarith)
  have hconst :=
    isConstOn_of_mul_invariant (h := fun x ↦ f x / g x) hI hT hT_nontriv hTI h0 hinv
  obtain ⟨x₀, hx₀⟩ := hI_ne
  refine ⟨f x₀ / g x₀, div_pos (hf_pos x₀ hx₀) (hg_pos x₀ hx₀), fun x hx ↦ ?_⟩
  exact (div_eq_iff (hg_pos x hx).ne').mp (hconst x hx x₀ hx₀)

/-- Under the hypotheses `I.Nonempty`, `T · I ⊆ I`, and `0 ∉ I ∨ 0 ∈ T` on intervals `I` and `T`
with `T` non-degenerate, two positive functions `f` and `g` on `I` have identical multiplicative
homogeneity functions on `I × T` if and only if they are positively proportional on `I`. -/
theorem mulHom_eq_iff_eq_mul {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (h0 : 0 ∉ I ∨ 0 ∈ T)
    (hf_pos : ∀ x ∈ I, 0 < f x) (hg_pos : ∀ x ∈ I, 0 < g x) :
    (∀ x ∈ I, ∀ t ∈ T, mulHom f x t = mulHom g x t) ↔ ∃ c > 0, ∀ x ∈ I, f x = c * g x := by
  constructor
  · exact eq_mul_of_mulHom_eq hI_ne hI hT hT_nontriv hTI h0 hf_pos hg_pos
  · rintro ⟨c, hc, hfg⟩ x hx t ht
    rw [mulHom_apply, mulHom_apply, hfg (t * x) (hTI x hx t ht), hfg x hx,
      mul_div_mul_left _ _ hc.ne']

/-- When `0 ∈ I` and `f / g` is continuous within `I` at `0`, equality of `mulHom f` and `mulHom g`
on `I × T` for positive functions `f` and `g` on `I` (with `T · I ⊆ I` and `T` a non-degenerate
interval) implies positive proportionality `f x = c * g x` across all of `I`. -/
theorem eq_mul_of_mulHom_eq_of_continuousWithinAt_zero {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I)
    (hf_pos : ∀ x ∈ I, 0 < f x) (hg_pos : ∀ x ∈ I, 0 < g x)
    (hcont : ContinuousWithinAt (fun x ↦ f x / g x) I 0)
    (heq : ∀ x ∈ I, ∀ t ∈ T, mulHom f x t = mulHom g x t) :
    ∃ c > 0, ∀ x ∈ I, f x = c * g x := by
  have hinv : ∀ x ∈ I, ∀ t ∈ T, f (t * x) / g (t * x) = f x / g x := by
    intro x hx t ht
    have hfx_ne : f x ≠ 0 := (hf_pos x hx).ne'
    have hgx_ne : g x ≠ 0 := (hg_pos x hx).ne'
    have hgtx_ne : g (t * x) ≠ 0 := (hg_pos (t * x) (hTI x hx t ht)).ne'
    have h := heq x hx t ht
    rw [mulHom_apply, mulHom_apply] at h
    have hmul : f (t * x) * g x = g (t * x) * f x := (div_eq_div_iff hfx_ne hgx_ne).mp h
    exact (div_eq_div_iff hgtx_ne hgx_ne).mpr (by linarith)
  have hconst :=
    isConstOn_of_mul_invariant_of_continuousWithinAt_zero hI h0 hT hT_nontriv hTI hcont hinv
  refine ⟨f 0 / g 0, div_pos (hf_pos 0 h0) (hg_pos 0 h0), fun x hx ↦ ?_⟩
  exact (div_eq_iff (hg_pos x hx).ne').mp (hconst x hx)

/-- Counterexample on the open intervals `I = (-1, 1)` and `T = (0, 1)` showing that when
`0 ∈ I` and `0 ∉ T`, positive functions `f x = if 0 < x then 2 else 1` and `g x = 1` have identical
multiplicative homogeneity functions on `I × T` (with `T` a multiplicative semigroup satisfying
`T · I ⊆ I`), yet are not proportional by a single constant on `I`. -/
theorem mulHom_eq_not_proportional_counterexample :
    (Set.Ioo (-1 : ℝ) 1).Nonempty ∧
      (Set.Ioo (-1 : ℝ) 1).OrdConnected ∧
      (Set.Ioo (0 : ℝ) 1).OrdConnected ∧
      (Set.Ioo (0 : ℝ) 1).Nontrivial ∧
      (∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, t₁ * t₂ ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * x ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < (if 0 < x then (2 : ℝ) else 1)) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, (0 : ℝ) < (fun _ ↦ (1 : ℝ)) x) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        mulHom (fun y ↦ if 0 < y then (2 : ℝ) else 1) x t = mulHom (fun _ ↦ 1) x t) ∧
      ¬ ∃ c > 0, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
          (if 0 < x then (2 : ℝ) else 1) = c * (fun _ ↦ (1 : ℝ)) x := by
  obtain ⟨hI_ne, hI_ord, hT_ord, hT_nt, hTT, hTI⟩ := Ioo_unit_interval_props
  refine ⟨hI_ne, hI_ord, hT_ord, hT_nt, hTT, hTI, ?_, ?_, ?_, ?_⟩
  · intro x _; split_ifs <;> norm_num
  · intro _ _; norm_num
  · rintro x _ t ⟨ht0, _⟩
    rw [mulHom_apply, mulHom_apply]
    by_cases hx0 : 0 < x
    · have htx_pos : 0 < t * x := mul_pos ht0 hx0
      simp only [hx0, htx_pos, ↓reduceIte]
      norm_num
    · have htx_np : ¬ 0 < t * x :=
        not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ht0.le (not_lt.mp hx0))
      simp only [hx0, htx_np, ↓reduceIte]
  · rintro ⟨c, _, hc_eq⟩
    have hpos := hc_eq (1 / 2) (by norm_num)
    have hzero := hc_eq 0 (by norm_num)
    norm_num at hpos hzero
    linarith

/-- On a non-empty interval `I` and a non-degenerate interval `T`, if `addHom f` and `addHom g`
coincide on `I × T`, then `f` and `g` differ by an additive constant `c` on `I`. -/
theorem eq_add_const_of_addHom_eq {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (heq : ∀ x ∈ I, ∀ t ∈ T, addHom f x t = addHom g x t) :
    ∃ c : ℝ, ∀ x ∈ I, f x = c + g x := by
  have hinv : ∀ x ∈ I, ∀ t ∈ T, f (x + t) - g (x + t) = f x - g x := by
    intro x hx t ht
    have h := heq x hx t ht
    rw [addHom_apply, addHom_apply] at h
    linarith
  have hconst := isConstOn_of_add_invariant (h := fun x ↦ f x - g x) hI hT hT_nontriv hinv
  obtain ⟨x₀, hx₀⟩ := hI_ne
  refine ⟨f x₀ - g x₀, fun x hx ↦ ?_⟩
  have hx_eq := hconst x hx x₀ hx₀
  linarith

/-- On a non-empty interval `I` and a non-degenerate interval `T` satisfying `I + T ⊆ I`,
`addHom f` and `addHom g` coincide on `I × T` if and only if `f` and `g` differ by an additive
constant on `I`. -/
theorem addHom_eq_iff_eq_add_const {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hIT : ∀ x ∈ I, ∀ t ∈ T, x + t ∈ I) :
    (∀ x ∈ I, ∀ t ∈ T, addHom f x t = addHom g x t) ↔ ∃ c : ℝ, ∀ x ∈ I, f x = c + g x := by
  constructor
  · exact eq_add_const_of_addHom_eq hI_ne hI hT hT_nontriv
  · rintro ⟨c, hfg⟩ x hx t ht
    rw [addHom_apply, addHom_apply, hfg (x + t) (hIT x hx t ht), hfg x hx]
    ring

/-- On a non-empty interval `I` and a non-degenerate interval `T` with `T · I ⊆ I` and
`0 ∉ I ∨ 0 ∈ T`, if `logHom f` and `logHom g` coincide on `I × T`, then `f` and `g` differ by an
additive constant `c` on `I`. -/
theorem eq_add_const_of_logHom_eq {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (h0 : 0 ∉ I ∨ 0 ∈ T)
    (heq : ∀ x ∈ I, ∀ t ∈ T, logHom f x t = logHom g x t) :
    ∃ c : ℝ, ∀ x ∈ I, f x = c + g x := by
  have hinv : ∀ x ∈ I, ∀ t ∈ T, f (t * x) - g (t * x) = f x - g x := by
    intro x hx t ht
    have h := heq x hx t ht
    rw [logHom_apply, logHom_apply] at h
    linarith
  have hconst :=
    isConstOn_of_mul_invariant (h := fun x ↦ f x - g x) hI hT hT_nontriv hTI h0 hinv
  obtain ⟨x₀, hx₀⟩ := hI_ne
  refine ⟨f x₀ - g x₀, fun x hx ↦ ?_⟩
  have hx_eq := hconst x hx x₀ hx₀
  linarith

/-- Under `I.Nonempty`, `T · I ⊆ I`, and `0 ∉ I ∨ 0 ∈ T` on intervals `I` and `T` with `T`
non-degenerate, `logHom f` and `logHom g` coincide on `I × T` if and only if `f` and `g` differ by
an additive constant on `I`. -/
theorem logHom_eq_iff_eq_add_const {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (h0 : 0 ∉ I ∨ 0 ∈ T) :
    (∀ x ∈ I, ∀ t ∈ T, logHom f x t = logHom g x t) ↔ ∃ c : ℝ, ∀ x ∈ I, f x = c + g x := by
  constructor
  · exact eq_add_const_of_logHom_eq hI_ne hI hT hT_nontriv hTI h0
  · rintro ⟨c, hfg⟩ x hx t ht
    rw [logHom_apply, logHom_apply, hfg (t * x) (hTI x hx t ht), hfg x hx]
    ring

/-- When `0 ∈ I` and `f - g` is continuous within `I` at `0`, equality of `logHom f` and `logHom g`
on `I × T` (with `T · I ⊆ I` and `T` a non-degenerate interval) implies `f x = c + g x` across all
of `I`. -/
theorem eq_add_const_of_logHom_eq_of_continuousWithinAt_zero {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I)
    (hcont : ContinuousWithinAt (fun x ↦ f x - g x) I 0)
    (heq : ∀ x ∈ I, ∀ t ∈ T, logHom f x t = logHom g x t) :
    ∃ c : ℝ, ∀ x ∈ I, f x = c + g x := by
  have hinv : ∀ x ∈ I, ∀ t ∈ T, f (t * x) - g (t * x) = f x - g x := by
    intro x hx t ht
    have h := heq x hx t ht
    rw [logHom_apply, logHom_apply] at h
    linarith
  have hconst :=
    isConstOn_of_mul_invariant_of_continuousWithinAt_zero hI h0 hT hT_nontriv hTI hcont hinv
  refine ⟨f 0 - g 0, fun x hx ↦ ?_⟩
  have hx_eq := hconst x hx
  linarith

/-- Counterexample on the open intervals `I = (-1, 1)` and `T = (0, 1)` showing that when
`0 ∈ I` and `0 ∉ T`, the functions `f x = if 0 < x then 1 else 0` and `g x = 0` have identical
logarithmic homogeneity functions on `I × T` (with `T` a multiplicative semigroup satisfying
`T · I ⊆ I`), yet do not differ by a single additive constant on `I`. -/
theorem logHom_eq_not_add_const_counterexample :
    (Set.Ioo (-1 : ℝ) 1).Nonempty ∧
      (Set.Ioo (-1 : ℝ) 1).OrdConnected ∧
      (Set.Ioo (0 : ℝ) 1).OrdConnected ∧
      (Set.Ioo (0 : ℝ) 1).Nontrivial ∧
      (∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, t₁ * t₂ ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * x ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        logHom (fun y ↦ if 0 < y then (1 : ℝ) else 0) x t = logHom (fun _ ↦ 0) x t) ∧
      ¬ ∃ c : ℝ, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
          (if 0 < x then (1 : ℝ) else 0) = c + (fun _ ↦ (0 : ℝ)) x := by
  obtain ⟨hI_ne, hI_ord, hT_ord, hT_nt, hTT, hTI⟩ := Ioo_unit_interval_props
  refine ⟨hI_ne, hI_ord, hT_ord, hT_nt, hTT, hTI, ?_, ?_⟩
  · rintro x _ t ⟨ht0, _⟩
    rw [logHom_apply, logHom_apply]
    by_cases hx0 : 0 < x
    · have htx_pos : 0 < t * x := mul_pos ht0 hx0
      simp only [hx0, htx_pos, ↓reduceIte]
      ring
    · have htx_np : ¬ 0 < t * x :=
        not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ht0.le (not_lt.mp hx0))
      simp only [hx0, htx_np, ↓reduceIte]
  · rintro ⟨c, hc_eq⟩
    have hpos := hc_eq (1 / 2) (by norm_num)
    have hzero := hc_eq 0 (by norm_num)
    norm_num at hpos hzero
    linarith

/-- On a non-empty interval `I` and a non-degenerate interval `T` with `I + T ⊆ I`, if positive
functions `f` and `g` on `I` have the same exponential homogeneity function on `I × T`, then `f`
and `g` are proportional by a positive constant `c > 0` on `I`. -/
theorem eq_mul_of_expHom_eq {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hIT : ∀ x ∈ I, ∀ t ∈ T, x + t ∈ I)
    (hf_pos : ∀ x ∈ I, 0 < f x) (hg_pos : ∀ x ∈ I, 0 < g x)
    (heq : ∀ x ∈ I, ∀ t ∈ T, expHom f x t = expHom g x t) :
    ∃ c > 0, ∀ x ∈ I, f x = c * g x := by
  have hinv : ∀ x ∈ I, ∀ t ∈ T, f (x + t) / g (x + t) = f x / g x := by
    intro x hx t ht
    have hfx_ne : f x ≠ 0 := (hf_pos x hx).ne'
    have hgx_ne : g x ≠ 0 := (hg_pos x hx).ne'
    have hgxt_ne : g (x + t) ≠ 0 := (hg_pos (x + t) (hIT x hx t ht)).ne'
    have h := heq x hx t ht
    rw [expHom_apply, expHom_apply] at h
    have hmul : f (x + t) * g x = g (x + t) * f x := (div_eq_div_iff hfx_ne hgx_ne).mp h
    exact (div_eq_div_iff hgxt_ne hgx_ne).mpr (by linarith)
  have hconst := isConstOn_of_add_invariant (h := fun x ↦ f x / g x) hI hT hT_nontriv hinv
  obtain ⟨x₀, hx₀⟩ := hI_ne
  refine ⟨f x₀ / g x₀, div_pos (hf_pos x₀ hx₀) (hg_pos x₀ hx₀), fun x hx ↦ ?_⟩
  exact (div_eq_iff (hg_pos x hx).ne').mp (hconst x hx x₀ hx₀)

/-- On a non-empty interval `I` and a non-degenerate interval `T` with `I + T ⊆ I`, two positive
functions `f` and `g` on `I` have identical exponential homogeneity functions on `I × T` if and only
if they are positively proportional on `I`. -/
theorem expHom_eq_iff_eq_mul {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hIT : ∀ x ∈ I, ∀ t ∈ T, x + t ∈ I)
    (hf_pos : ∀ x ∈ I, 0 < f x) (hg_pos : ∀ x ∈ I, 0 < g x) :
    (∀ x ∈ I, ∀ t ∈ T, expHom f x t = expHom g x t) ↔ ∃ c > 0, ∀ x ∈ I, f x = c * g x := by
  constructor
  · exact eq_mul_of_expHom_eq hI_ne hI hT hT_nontriv hIT hf_pos hg_pos
  · rintro ⟨c, hc, hfg⟩ x hx t ht
    rw [expHom_apply, expHom_apply, hfg (x + t) (hIT x hx t ht), hfg x hx,
      mul_div_mul_left _ _ hc.ne']

/-! ### The Cauchy Equations and Homogeneity Functions -/

/-- A function `f` satisfies the additive Cauchy equation on `I` if and only if
`addHom f x t = f t` for all `x, t ∈ I`. -/
theorem isAdditiveOn_iff_addHom_eq (I : Set ℝ) (f : ℝ → ℝ) :
    IsAdditiveOn I f ↔ ∀ x ∈ I, ∀ t ∈ I, addHom f x t = f t := by
  simp only [isAdditiveOn_iff, addHom_apply]
  constructor
  · intro h x hx t ht
    linarith [h x hx t ht]
  · intro h x hx t ht
    linarith [h x hx t ht]

/-- A non-vanishing function `f` on `I` satisfies the additive Cauchy equation on `I` if and only if
`expHom f x t = 1 + f t / f x` for all `x, t ∈ I`. -/
theorem isAdditiveOn_iff_expHom_eq {I : Set ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ I, f x ≠ 0) :
    IsAdditiveOn I f ↔ ∀ x ∈ I, ∀ t ∈ I, expHom f x t = 1 + f t / f x := by
  simp only [isAdditiveOn_iff, expHom_apply]
  constructor
  · intro h x hx t ht
    rw [h x hx t ht, add_div, div_self (hf x hx)]
  · intro h x hx t ht
    have hxt := (div_eq_iff (hf x hx)).mp (h x hx t ht)
    have hmul : (1 + f t / f x) * f x = f x + f t := by
      rw [add_mul, one_mul, div_mul_cancel₀ (f t) (hf x hx)]
    exact hxt.trans hmul

/-- A function `f` satisfies the exponential Cauchy equation on `I` if and only if
`addHom f x t = f x * (f t - 1)` for all `x, t ∈ I`. -/
theorem isExponentialOn_iff_addHom_eq (I : Set ℝ) (f : ℝ → ℝ) :
    IsExponentialOn I f ↔ ∀ x ∈ I, ∀ t ∈ I, addHom f x t = f x * (f t - 1) := by
  simp only [isExponentialOn_iff, addHom_apply]
  constructor
  · intro h x hx t ht
    linarith [h x hx t ht]
  · intro h x hx t ht
    linarith [h x hx t ht]

/-- A non-vanishing function `f` on `I` satisfies the exponential Cauchy equation on `I` if and only
if `expHom f x t = f t` for all `x, t ∈ I`. -/
theorem isExponentialOn_iff_expHom_eq {I : Set ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ I, f x ≠ 0) :
    IsExponentialOn I f ↔ ∀ x ∈ I, ∀ t ∈ I, expHom f x t = f t := by
  simp only [isExponentialOn_iff, expHom_apply]
  constructor
  · intro h x hx t ht
    rw [h x hx t ht, mul_div_cancel_left₀ (f t) (hf x hx)]
  · intro h x hx t ht
    have hxt := (div_eq_iff (hf x hx)).mp (h x hx t ht)
    rw [mul_comm] at hxt
    exact hxt

/-- A non-vanishing function `f` on `I` satisfies the logarithmic Cauchy equation on `I` if and only
if `mulHom f x t = 1 + f t / f x` for all `x, t ∈ I`. -/
theorem isLogarithmicOn_iff_mulHom_eq {I : Set ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ I, f x ≠ 0) :
    IsLogarithmicOn I f ↔ ∀ x ∈ I, ∀ t ∈ I, mulHom f x t = 1 + f t / f x := by
  simp only [isLogarithmicOn_iff, mulHom_apply]
  constructor
  · intro h x hx t ht
    rw [h t ht x hx, add_div, div_self (hf x hx), add_comm]
  · intro h x hx y hy
    have hyx := (div_eq_iff (hf y hy)).mp (h y hy x hx)
    have hmul : (1 + f x / f y) * f y = f x + f y := by
      rw [add_mul, one_mul, div_mul_cancel₀ (f x) (hf y hy), add_comm]
    exact hyx.trans hmul

/-- A function `f` satisfies the logarithmic Cauchy equation on `I` if and only if
`logHom f x t = f t` for all `x, t ∈ I`. -/
theorem isLogarithmicOn_iff_logHom_eq (I : Set ℝ) (f : ℝ → ℝ) :
    IsLogarithmicOn I f ↔ ∀ x ∈ I, ∀ t ∈ I, logHom f x t = f t := by
  simp only [isLogarithmicOn_iff, logHom_apply]
  constructor
  · intro h x hx t ht
    linarith [h t ht x hx]
  · intro h x hx y hy
    linarith [h y hy x hx]

/-- A non-vanishing function `f` on `I` satisfies the multiplicative Cauchy equation on `I` if and
only if `mulHom f x t = f t` for all `x, t ∈ I`. -/
theorem isMultiplicativeOn_iff_mulHom_eq {I : Set ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ I, f x ≠ 0) :
    IsMultiplicativeOn I f ↔ ∀ x ∈ I, ∀ t ∈ I, mulHom f x t = f t := by
  simp only [isMultiplicativeOn_iff, mulHom_apply]
  constructor
  · intro h x hx t ht
    rw [h t ht x hx, mul_div_cancel_right₀ (f t) (hf x hx)]
  · intro h x hx y hy
    exact (div_eq_iff (hf y hy)).mp (h y hy x hx)

/-- A function `f` satisfies the multiplicative Cauchy equation on `I` if and only if
`logHom f x t = f x * (f t - 1)` for all `x, t ∈ I`. -/
theorem isMultiplicativeOn_iff_logHom_eq (I : Set ℝ) (f : ℝ → ℝ) :
    IsMultiplicativeOn I f ↔ ∀ x ∈ I, ∀ t ∈ I, logHom f x t = f x * (f t - 1) := by
  simp only [isMultiplicativeOn_iff, logHom_apply]
  constructor
  · intro h x hx t ht
    rw [h t ht x hx]
    ring
  · intro h x hx y hy
    linarith [h y hy x hx]

/-! ### Homogeneity Functions of Cauchy Quotients -/

/-- If `f` is multiplicatively homogeneous on `I × T` with respect to `m`, scaling all `k` arguments
of the multiplicative Cauchy quotient `mulCauchyQuotient f` by `t` multiplies the quotient by
`(∏ i, m (x i) t) / m (∏ i, x i) (t ^ k)`. -/
theorem mulCauchyQuotient_scale_of_isMulHomogeneousWith {I T : Set ℝ} {f : ℝ → ℝ}
    {m : ℝ → ℝ → ℝ} {k : ℕ} {x : Fin k → ℝ} {t : ℝ}
    (hM : IsMulHomogeneousWith I T f m) (hx : ∀ i, x i ∈ I) (hprod : (∏ i, x i) ∈ I)
    (ht : t ∈ T) (htk : t ^ k ∈ T)
    (hm_ne : m (∏ i, x i) (t ^ k) ≠ 0) (hf_ne : f (∏ i, x i) ≠ 0) :
    mulCauchyQuotient f (fun i ↦ t * x i) =
      ((∏ i, m (x i) t) / m (∏ i, x i) (t ^ k)) * mulCauchyQuotient f x := by
  have hM' := (isMulHomogeneousWith_iff I T f m).mp hM
  rw [mulCauchyQuotient_apply, mulCauchyQuotient_apply]
  have hnum : (∏ i, f (t * x i)) = (∏ i, m (x i) t) * ∏ i, f (x i) := by
    calc
      (∏ i, f (t * x i)) = ∏ i, (m (x i) t * f (x i)) :=
        Finset.prod_congr rfl fun i _ ↦ hM' (x i) (hx i) t ht
      _ = (∏ i, m (x i) t) * ∏ i, f (x i) := Finset.prod_mul_distrib
  have harg : (∏ i : Fin k, (t * x i)) = t ^ k * ∏ i, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hden : f (∏ i, (t * x i)) = m (∏ i, x i) (t ^ k) * f (∏ i, x i) := by
    rw [harg, hM' (∏ i, x i) hprod (t ^ k) htk]
  rw [hnum, hden]
  exact (div_eq_iff (mul_ne_zero hm_ne hf_ne)).mpr (by field_simp [hm_ne, hf_ne])

/-- If `f` is multiplicatively homogeneous on `I × T` with respect to `m`, scaling all `k` arguments
of the exponential Cauchy quotient `expCauchyQuotient f` by `t` multiplies the quotient by
`(∏ i, m (x i) t) / m (∑ i, x i) t`. -/
theorem expCauchyQuotient_scale_of_isMulHomogeneousWith {I T : Set ℝ} {f : ℝ → ℝ}
    {m : ℝ → ℝ → ℝ} {k : ℕ} {x : Fin k → ℝ} {t : ℝ}
    (hM : IsMulHomogeneousWith I T f m) (hx : ∀ i, x i ∈ I) (hsum : (∑ i, x i) ∈ I) (ht : t ∈ T)
    (hm_ne : m (∑ i, x i) t ≠ 0) (hf_ne : f (∑ i, x i) ≠ 0) :
    expCauchyQuotient f (fun i ↦ t * x i) =
      ((∏ i, m (x i) t) / m (∑ i, x i) t) * expCauchyQuotient f x := by
  have hM' := (isMulHomogeneousWith_iff I T f m).mp hM
  rw [expCauchyQuotient_apply, expCauchyQuotient_apply]
  have hnum : (∏ i, f (t * x i)) = (∏ i, m (x i) t) * ∏ i, f (x i) := by
    calc
      (∏ i, f (t * x i)) = ∏ i, (m (x i) t * f (x i)) :=
        Finset.prod_congr rfl fun i _ ↦ hM' (x i) (hx i) t ht
      _ = (∏ i, m (x i) t) * ∏ i, f (x i) := Finset.prod_mul_distrib
  have hden : f (∑ i, (t * x i)) = m (∑ i, x i) t * f (∑ i, x i) := by
    rw [← Finset.mul_sum, hM' (∑ i, x i) hsum t ht]
  rw [hnum, hden]
  exact (div_eq_iff (mul_ne_zero hm_ne hf_ne)).mpr (by field_simp [hm_ne, hf_ne])

/-- Shift transport identity for the additive Cauchy quotient `addCauchyQuotient f` in terms of the
additive homogeneity function `addHom f`. -/
theorem addCauchyQuotient_shift (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) (t : ℝ) :
    addCauchyQuotient f (fun i ↦ x i + t) =
      (∑ i, (f (x i) + addHom f (x i) t)) / (f (∑ i, x i) + addHom f (∑ i, x i) (k * t)) := by
  simp only [addCauchyQuotient_apply, addHom_apply]
  have hnum : (∑ i, f (x i + t)) = ∑ i, (f (x i) + (f (x i + t) - f (x i))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : (∑ i : Fin k, (x i + t)) = (∑ i, x i) + k * t := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hden : f ((∑ i, x i) + k * t) =
      f (∑ i, x i) + (f ((∑ i, x i) + k * t) - f (∑ i, x i)) := by ring
  rw [hnum, hsum, ← hden]

/-- Scale transport identity for the multiplicative Cauchy quotient `mulCauchyQuotient f` in terms
of the multiplicative homogeneity function `mulHom f`. -/
theorem mulCauchyQuotient_scale (f : ℝ → ℝ) {k : ℕ} {x : Fin k → ℝ} {t : ℝ}
    (hx : ∀ i, f (x i) ≠ 0) (hprod : f (∏ i, x i) ≠ 0) (htprod : f (t ^ k * ∏ i, x i) ≠ 0) :
    mulCauchyQuotient f (fun i ↦ t * x i) =
      ((∏ i, mulHom f (x i) t) / mulHom f (∏ i, x i) (t ^ k)) * mulCauchyQuotient f x := by
  have hm_ne : mulHom f (∏ i, x i) (t ^ k) ≠ 0 := by
    rw [mulHom_apply]
    exact div_ne_zero htprod hprod
  rw [mulCauchyQuotient_apply, mulCauchyQuotient_apply]
  have hnum : (∏ i, f (t * x i)) = (∏ i, mulHom f (x i) t) * ∏ i, f (x i) := by
    calc
      (∏ i, f (t * x i)) = ∏ i, (mulHom f (x i) t * f (x i)) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [mulHom_apply, div_mul_cancel₀ _ (hx i)]
      _ = (∏ i, mulHom f (x i) t) * ∏ i, f (x i) := Finset.prod_mul_distrib
  have hden : f (∏ i, (t * x i)) = mulHom f (∏ i, x i) (t ^ k) * f (∏ i, x i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mulHom_apply,
      div_mul_cancel₀ _ hprod]
  rw [hnum, hden]
  exact (div_eq_iff (mul_ne_zero hm_ne hprod)).mpr (by field_simp [hm_ne, hprod])

/-- Specialization of `mulCauchyQuotient_scale` to a generator `f` that is strictly positive on
`(0, +∞)`, evaluated at positive coordinates `x i > 0` and scale factor `t > 0`. -/
theorem mulCauchyQuotient_scale_of_pos {f : ℝ → ℝ} (hf_pos : ∀ u > 0, 0 < f u)
    {k : ℕ} {x : Fin k → ℝ} {t : ℝ} (hx : ∀ i, 0 < x i) (ht : 0 < t) :
    mulCauchyQuotient f (fun i ↦ t * x i) =
      ((∏ i, mulHom f (x i) t) / mulHom f (∏ i, x i) (t ^ k)) * mulCauchyQuotient f x := by
  have hprod_pos : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ hx i
  exact mulCauchyQuotient_scale f (fun i ↦ (hf_pos (x i) (hx i)).ne')
    (hf_pos _ hprod_pos).ne' (hf_pos _ (mul_pos (pow_pos ht k) hprod_pos)).ne'

/-- Shift transport identity for the exponential (beta-type) Cauchy quotient `expCauchyQuotient f`
in terms of the exponential homogeneity function `expHom f`. -/
theorem expCauchyQuotient_shift (f : ℝ → ℝ) {k : ℕ} {x : Fin k → ℝ} {t : ℝ}
    (hx : ∀ i, f (x i) ≠ 0) (hsum : f (∑ i, x i) ≠ 0)
    (htsum : f ((∑ i, x i) + k * t) ≠ 0) :
    expCauchyQuotient f (fun i ↦ x i + t) =
      ((∏ i, expHom f (x i) t) / expHom f (∑ i, x i) (k * t)) * expCauchyQuotient f x := by
  have he_ne : expHom f (∑ i, x i) (k * t) ≠ 0 := by
    rw [expHom_apply]
    exact div_ne_zero htsum hsum
  rw [expCauchyQuotient_apply, expCauchyQuotient_apply]
  have hnum : (∏ i, f (x i + t)) = (∏ i, expHom f (x i) t) * ∏ i, f (x i) := by
    calc
      (∏ i, f (x i + t)) = ∏ i, (expHom f (x i) t * f (x i)) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [expHom_apply, div_mul_cancel₀ _ (hx i)]
      _ = (∏ i, expHom f (x i) t) * ∏ i, f (x i) := Finset.prod_mul_distrib
  have hden : f (∑ i, (x i + t)) = expHom f (∑ i, x i) (k * t) * f (∑ i, x i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, expHom_apply,
      div_mul_cancel₀ _ hsum]
  rw [hnum, hden]
  exact (div_eq_iff (mul_ne_zero he_ne hsum)).mpr (by field_simp [he_ne, hsum])

/-- Specialization of `expCauchyQuotient_shift` to a generator `f` that is strictly positive on
`(0, +∞)`, for `1 ≤ k`, positive coordinates `x i > 0`, and non-negative shift `0 ≤ t`. -/
theorem expCauchyQuotient_shift_of_pos {f : ℝ → ℝ} (hf_pos : ∀ u > 0, 0 < f u)
    {k : ℕ} (hk : 1 ≤ k) {x : Fin k → ℝ} {t : ℝ} (hx : ∀ i, 0 < x i) (ht : 0 ≤ t) :
    expCauchyQuotient f (fun i ↦ x i + t) =
      ((∏ i, expHom f (x i) t) / expHom f (∑ i, x i) (k * t)) * expCauchyQuotient f x := by
  have hfin_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) hfin_ne
  have hshift_pos : 0 < (∑ i, x i) + k * t :=
    add_pos_of_pos_of_nonneg hsum_pos (mul_nonneg (Nat.cast_nonneg k) ht)
  exact expCauchyQuotient_shift f (fun i ↦ (hf_pos (x i) (hx i)).ne')
    (hf_pos _ hsum_pos).ne' (hf_pos _ hshift_pos).ne'

/-- Scale transport identity for the logarithmic Cauchy quotient `logCauchyQuotient f` in terms of
the logarithmic homogeneity function `logHom f`. -/
theorem logCauchyQuotient_scale (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) (t : ℝ) :
    logCauchyQuotient f (fun i ↦ t * x i) =
      (∑ i, (f (x i) + logHom f (x i) t)) / (f (∏ i, x i) + logHom f (∏ i, x i) (t ^ k)) := by
  simp only [logCauchyQuotient_apply, logHom_apply]
  have hnum : (∑ i, f (t * x i)) = ∑ i, (f (x i) + (f (t * x i) - f (x i))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod : (∏ i : Fin k, (t * x i)) = t ^ k * ∏ i, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hden : f (t ^ k * ∏ i, x i) =
      f (∏ i, x i) + (f (t ^ k * ∏ i, x i) - f (∏ i, x i)) := by ring
  rw [hnum, hprod, ← hden]

/-- Multiplicative scaling of the exponential Cauchy quotient `expCauchyQuotient f` in terms of the
canonical multiplicative homogeneity function `mulHom f`. -/
theorem expCauchyQuotient_scale_mulHom (f : ℝ → ℝ) {k : ℕ} {x : Fin k → ℝ} {t : ℝ}
    (hx : ∀ i, f (x i) ≠ 0) (hsum : f (∑ i, x i) ≠ 0) (htsum : f (t * ∑ i, x i) ≠ 0) :
    expCauchyQuotient f (fun i ↦ t * x i) =
      ((∏ i, mulHom f (x i) t) / mulHom f (∑ i, x i) t) * expCauchyQuotient f x := by
  have hm_ne : mulHom f (∑ i, x i) t ≠ 0 := by
    rw [mulHom_apply]
    exact div_ne_zero htsum hsum
  rw [expCauchyQuotient_apply, expCauchyQuotient_apply]
  have hnum : (∏ i, f (t * x i)) = (∏ i, mulHom f (x i) t) * ∏ i, f (x i) := by
    calc
      (∏ i, f (t * x i)) = ∏ i, (mulHom f (x i) t * f (x i)) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [mulHom_apply, div_mul_cancel₀ _ (hx i)]
      _ = (∏ i, mulHom f (x i) t) * ∏ i, f (x i) := Finset.prod_mul_distrib
  have hden : f (∑ i, (t * x i)) = mulHom f (∑ i, x i) t * f (∑ i, x i) := by
    rw [← Finset.mul_sum, mulHom_apply, div_mul_cancel₀ _ hsum]
  rw [hnum, hden]
  exact (div_eq_iff (mul_ne_zero hm_ne hsum)).mpr (by field_simp [hm_ne, hsum])

/-- Under multiplicative scaling, the multiplier on `expCauchyQuotient f` is itself the exponential
Cauchy quotient of the single-variable slice `u ↦ mulHom f u t`. -/
theorem expCauchyQuotient_scale_eq_mul_expCauchyQuotient (f : ℝ → ℝ) {k : ℕ} {x : Fin k → ℝ}
    {t : ℝ} (hx : ∀ i, f (x i) ≠ 0) (hsum : f (∑ i, x i) ≠ 0)
    (htsum : f (t * ∑ i, x i) ≠ 0) :
    expCauchyQuotient f (fun i ↦ t * x i) =
      expCauchyQuotient (fun u ↦ mulHom f u t) x * expCauchyQuotient f x := by
  rw [expCauchyQuotient_scale_mulHom f hx hsum htsum,
    expCauchyQuotient_apply (fun u ↦ mulHom f u t) x]

end Papers.arxiv_2509_25227
