module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Nwe Aye and Linus Carlsson,
   "Analyzing Smoothness and Dynamics in an SEIR^{T}R^{P}D Endemic Model with Distributed Delays",
   arXiv:2511.11246, https://arxiv.org/abs/2511.11246v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Integral Regularity for Distributed Delays

Continuity and $C^k$ / $C^\infty$ differentiation under the integral sign for delay convolutions
$$F(t) = \int_{\mathbb{R}} H(t - \rho)\,\Phi(\rho)\,\mathrm{d}\rho, \qquad
  \int_{\mathbb{R}_+} H(t - \rho)\,\Phi(\rho)\,\mathrm{d}\rho,$$
as well as continuity of moving-endpoint interval integrals
$$t \mapsto \int_a^t H(t - \rho)\,\Phi(\rho)\,\mathrm{d}\rho, \qquad
  t \mapsto \int_t^b H(t - \rho)\,\Phi(\rho)\,\mathrm{d}\rho.$$

All results are proved without assuming $H \in L^1(\mathbb{R})$ or nonnegativity of $\Phi$.
The compact-support regularity results hold for arbitrary integrable kernels $\Phi$ vanishing
outside $[a, b]$ (without requiring $a \le b$ or openness of the parameter domain $V$), and the
moving-endpoint interval-integral continuity results hold for any locally integrable $\Phi$.

## Main declarations

* Compact-support interval localization and half-line reduction:
  `Papers.arxiv_2511_11246.exists_Icc_eq_zero_of_hasCompactSupport`,
  `Papers.arxiv_2511_11246.integral_Ioi_mul_eq_integral_mul`.
* Localized and global continuity under the integral sign:
  `Papers.arxiv_2511_11246.continuousOn_integral_mul_of_continuousOn`,
  `Papers.arxiv_2511_11246.continuous_integral_mul_of_hasCompactSupport`,
  `Papers.arxiv_2511_11246.continuousOn_integral_Ioi_mul_of_continuousOn`,
  `Papers.arxiv_2511_11246.continuous_integral_Ioi_mul_of_Icc`.
* Localized and global $C^k$ / $C^\infty$ differentiation under the integral sign:
  `Papers.arxiv_2511_11246.contDiffOn_integral_mul_of_contDiffOn`,
  `Papers.arxiv_2511_11246.contDiffOn_top_integral_mul_of_contDiffOn`,
  `Papers.arxiv_2511_11246.hasDerivAt_integral_mul_of_contDiffOn`,
  `Papers.arxiv_2511_11246.iteratedDeriv_integral_mul_of_contDiffOn`,
  `Papers.arxiv_2511_11246.contDiff_integral_mul_of_hasCompactSupport`,
  `Papers.arxiv_2511_11246.iteratedDeriv_integral_mul_of_hasCompactSupport`,
  `Papers.arxiv_2511_11246.contDiff_top_integral_mul_of_hasCompactSupport`,
  `Papers.arxiv_2511_11246.contDiffOn_integral_Ioi_mul_of_contDiffOn`,
  `Papers.arxiv_2511_11246.contDiffOn_top_integral_Ioi_mul_of_contDiffOn`,
  `Papers.arxiv_2511_11246.contDiff_integral_Ioi_mul_of_Icc`,
  `Papers.arxiv_2511_11246.contDiff_top_integral_Ioi_mul_of_Icc`.
* Moving-endpoint interval-integral continuity:
  `Papers.arxiv_2511_11246.continuous_intervalIntegral_mul_right`,
  `Papers.arxiv_2511_11246.continuousOn_intervalIntegral_mul_right`,
  `Papers.arxiv_2511_11246.continuous_intervalIntegral_mul_left`,
  `Papers.arxiv_2511_11246.continuousOn_intervalIntegral_mul_of_continuousOn_Iio`.

## Source correspondence

Formalizes Section 3.2 and Appendix A.2 of `paper.tex`
(`arXiv:2511.11246`):

* `\label{the:conAnddiff}` (Parts 1 and 2): generalized to open-set local domains, half-line
  `Ioi 0` integrals, arbitrary finite $k$ and $C^\infty$, and without $H \in L^1(\mathbb{R})$ or
  $\Phi \ge 0$.
* `\label{cor:continuous}` and Appendix `\label{app:proofCor}`: generalized to moving upper and
  lower endpoints, localized half-line continuity on `Iio c`, and locally integrable kernels
  $\Phi$ without compact support or nonnegativity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_11246

open MeasureTheory Set Filter Topology
open scoped Interval ContDiff

section CompactSupport

/-- A compactly supported function on `ℝ` vanishes outside some nonempty closed bounded interval
`[a, b]` with `a ≤ b`. -/
theorem exists_Icc_eq_zero_of_hasCompactSupport {α : Type*} [Zero α] {Φ : ℝ → α}
    (hΦ : HasCompactSupport Φ) :
    ∃ a b : ℝ, a ≤ b ∧ ∀ ρ ∉ Icc a b, Φ ρ = 0 := by
  rcases (tsupport Φ).eq_empty_or_nonempty with h_empty | h_ne
  · refine ⟨0, 0, le_rfl, fun ρ _ ↦ image_eq_zero_of_notMem_tsupport ?_⟩
    simp [h_empty]
  · obtain ⟨x, hx⟩ := h_ne
    refine ⟨sInf (tsupport Φ), sSup (tsupport Φ),
      (csInf_le hΦ.bddBelow hx).trans (le_csSup hΦ.bddAbove hx), fun ρ hρ ↦ ?_⟩
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦
      hρ (subset_Icc_csInf_csSup hΦ.bddBelow hΦ.bddAbove hmem)

/-- If `0 ≤ a` and `Φ` vanishes outside `[a, b]`, then the half-line integral over `(0, ∞)` of
`H (t - ρ) * Φ ρ` agrees with the full-line integral over `ℝ`. -/
theorem integral_Ioi_mul_eq_integral_mul {H Φ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0) (t : ℝ) :
    ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ = ∫ ρ, H (t - ρ) * Φ ρ := by
  rw [← integral_Ici_eq_integral_Ioi]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ ↦ ?_
  have hnot : ρ ∉ Icc a b := fun hmem ↦ hρ (ha.trans hmem.1)
  simp [hsupp ρ hnot]

private lemma integral_mul_eq_integral_subtype (G : ℝ → ℝ) {Φ : ℝ → ℝ} {a b : ℝ}
    (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0) :
    ∫ ρ, G ρ * Φ ρ = ∫ y : Icc a b, Φ y • G y ∂(volume.comap Subtype.val) := by
  have hsub : ∫ ρ, G ρ * Φ ρ = ∫ ρ in Icc a b, G ρ * Φ ρ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ ↦ by simp [hsupp ρ hρ]).symm
  rw [hsub, ← integral_subtype_comap measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

private lemma integrable_comap_Icc {Φ : ℝ → ℝ} {a b : ℝ} (hΦ : Integrable Φ volume) :
    Integrable (fun y : Icc a b ↦ Φ y) (volume.comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hΦ.integrableOn

end CompactSupport

section IntegralContinuityAndSmoothness

private lemma contDiffOn_sub_comp {U : Set ℝ} {H : ℝ → ℝ} {n : ℕ∞ω} (hH : ContDiffOn ℝ n H U) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ H (p.1 - p.2)) ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' U) :=
  hH.comp (contDiff_fst.sub contDiff_snd).contDiffOn fun _ hp ↦ hp

private lemma isOpen_shift_mem {U : Set ℝ} (hU : IsOpen U) (a b : ℝ) :
    IsOpen {s : ℝ | ∀ ρ ∈ Icc a b, s - ρ ∈ U} := by
  set W : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' U
  have hW : IsOpen W := hU.preimage (continuous_fst.sub continuous_snd)
  refine isOpen_iff_eventually.2 fun t ht ↦ ?_
  have hmem : ∀ ρ ∈ Icc a b, ∀ᶠ p : ℝ × ℝ in 𝓝 (t, ρ), p.1 - p.2 ∈ U :=
    fun ρ hρ ↦ hW.mem_nhds (ht ρ hρ)
  exact (isCompact_Icc.eventually_forall_of_forall_eventually hmem).mono fun s hs ρ hρ ↦ hs ρ hρ

/-- **Localized continuity under the integral sign.** If `H` is continuous on an open set `U`, `Φ`
is integrable and vanishes outside `[a, b]`, and `t - ρ ∈ U` whenever `t ∈ V` and `ρ ∈ [a, b]`,
then `t ↦ ∫ ρ, H (t - ρ) * Φ ρ` is continuous on `V`. Holds without requiring `H ∈ L¹(ℝ)`,
nonnegativity of `Φ`, or `a ≤ b`. -/
theorem continuousOn_integral_mul_of_continuousOn {U V : Set ℝ} {H Φ : ℝ → ℝ} {a b : ℝ}
    (hU : IsOpen U) (hH : ContinuousOn H U) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0)
    (hΦ : Integrable Φ volume) (hmap : ∀ t ∈ V, ∀ ρ ∈ Icc a b, t - ρ ∈ U) :
    ContinuousOn (fun t ↦ ∫ ρ, H (t - ρ) * Φ ρ) V := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hW : IsOpen ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' U) :=
    hU.preimage (continuous_fst.sub continuous_snd)
  have hF : ContinuousOn (fun p : ℝ × ℝ ↦ H (p.1 - p.2))
      ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' U) :=
    hH.comp (continuous_fst.sub continuous_snd).continuousOn fun _ hp ↦ hp
  have heq : (fun t ↦ ∫ ρ, H (t - ρ) * Φ ρ) =
      fun t ↦ ∫ y : Icc a b, Φ y • H (t - y) ∂(volume.comap Subtype.val) :=
    funext fun t ↦ integral_mul_eq_integral_subtype (fun ρ ↦ H (t - ρ)) hsupp
  rw [heq]
  intro t ht
  exact (TauCeti.continuousAt_integral_smul_of_continuousOn
    (integrable_comap_Icc hΦ) continuous_subtype_val hW hF
    fun y ↦ hmap t ht y.1 y.2).continuousWithinAt

/-- **Global continuity under the integral sign.** If `H` is continuous and `Φ` is integrable with
compact support, then `t ↦ ∫ ρ, H (t - ρ) * Φ ρ` is continuous on `ℝ`. Holds without requiring
`H ∈ L¹(ℝ)` or nonnegativity of `Φ`. -/
theorem continuous_integral_mul_of_hasCompactSupport {H Φ : ℝ → ℝ}
    (hH : Continuous H) (hΦ_supp : HasCompactSupport Φ) (hΦ_int : Integrable Φ volume) :
    Continuous fun t ↦ ∫ ρ, H (t - ρ) * Φ ρ := by
  obtain ⟨a, b, _, hsupp⟩ := exists_Icc_eq_zero_of_hasCompactSupport hΦ_supp
  rw [← continuousOn_univ]
  exact continuousOn_integral_mul_of_continuousOn isOpen_univ hH.continuousOn hsupp hΦ_int
    fun _ _ _ _ ↦ mem_univ _

private theorem contDiffOn_integral_mul_of_contDiffOn_enat {U V : Set ℝ} {H Φ : ℝ → ℝ}
    {a b : ℝ} {k : ℕ∞} (hU : IsOpen U) (hH : ContDiffOn ℝ k H U)
    (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0) (hΦ : Integrable Φ volume)
    (hmap : ∀ t ∈ V, ∀ ρ ∈ Icc a b, t - ρ ∈ U) :
    ContDiffOn ℝ k (fun t ↦ ∫ ρ, H (t - ρ) * Φ ρ) V := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hW : IsOpen ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' U) :=
    hU.preimage (continuous_fst.sub continuous_snd)
  have heq : (fun t ↦ ∫ ρ, H (t - ρ) * Φ ρ) =
      fun t ↦ ∫ y : Icc a b, Φ y • H (t - y) ∂(volume.comap Subtype.val) :=
    funext fun t ↦ integral_mul_eq_integral_subtype (fun ρ ↦ H (t - ρ)) hsupp
  rw [heq]
  exact TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (integrable_comap_Icc hΦ) continuous_subtype_val hW (contDiffOn_sub_comp hH)
    fun t ht y ↦ hmap t ht y.1 y.2

/-- **Localized `C^k` regularity under the integral sign.** For `k : ℕ`, if `H` is `C^k` on an open
set `U`, `Φ` is integrable and vanishes outside `[a, b]`, and `t - ρ ∈ U` whenever `t ∈ V` and
`ρ ∈ [a, b]`, then `t ↦ ∫ ρ, H (t - ρ) * Φ ρ` is `C^k` on `V`. Holds without requiring
`H ∈ L¹(ℝ)`, nonnegativity of `Φ`, openness of `V`, or `a ≤ b`. -/
theorem contDiffOn_integral_mul_of_contDiffOn {U V : Set ℝ} {H Φ : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ k H U) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0)
    (hΦ : Integrable Φ volume) (hmap : ∀ t ∈ V, ∀ ρ ∈ Icc a b, t - ρ ∈ U) :
    ContDiffOn ℝ k (fun t ↦ ∫ ρ, H (t - ρ) * Φ ρ) V :=
  contDiffOn_integral_mul_of_contDiffOn_enat (k := k) hU hH hsupp hΦ hmap

/-- **Localized `C^∞` regularity under the integral sign.** If `H` is smooth (`C^∞`) on an open
set `U`, `Φ` is integrable and vanishes outside `[a, b]`, and `t - ρ ∈ U` whenever `t ∈ V` and
`ρ ∈ [a, b]`, then `t ↦ ∫ ρ, H (t - ρ) * Φ ρ` is smooth (`C^∞`) on `V`. Holds without requiring
`H ∈ L¹(ℝ)`, nonnegativity of `Φ`, openness of `V`, or `a ≤ b`. -/
theorem contDiffOn_top_integral_mul_of_contDiffOn {U V : Set ℝ} {H Φ : ℝ → ℝ} {a b : ℝ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0)
    (hΦ : Integrable Φ volume) (hmap : ∀ t ∈ V, ∀ ρ ∈ Icc a b, t - ρ ∈ U) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ ρ, H (t - ρ) * Φ ρ) V :=
  contDiffOn_integral_mul_of_contDiffOn_enat (k := ⊤) hU hH hsupp hΦ hmap

private lemma hasDerivAt_integral_mul_at {U : Set ℝ} {H Φ : ℝ → ℝ} {a b t : ℝ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ 1 H U) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0)
    (hΦ : Integrable Φ volume) (ht : ∀ ρ ∈ Icc a b, t - ρ ∈ U) :
    HasDerivAt (fun s ↦ ∫ ρ, H (s - ρ) * Φ ρ) (∫ ρ, deriv H (t - ρ) * Φ ρ) t := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  set μK : Measure (Icc a b) := volume.comap Subtype.val
  set W : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' U
  set F : ℝ × ℝ → ℝ := fun p ↦ H (p.1 - p.2)
  have hW : IsOpen W := hU.preimage (continuous_fst.sub continuous_snd)
  have hF : ContDiffOn ℝ 1 F W := contDiffOn_sub_comp hH
  have hD : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ F (s, p.2)) p.1) W :=
    (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF) hW).continuousOn
  have hg : Integrable (fun y : Icc a b ↦ Φ y) μK := integrable_comap_Icc hΦ
  have htW : ∀ y : Icc a b, (t, (y : ℝ)) ∈ W := fun y ↦ ht y.1 y.2
  have hfderiv := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
    hg continuous_subtype_val hW hF htW
  have hint : Integrable (fun y : Icc a b ↦ Φ y • fderiv ℝ (fun s ↦ F (s, y.1)) t) μK :=
    TauCeti.integrable_smul_of_continuousOn hg continuous_subtype_val hD htW
  have heq : (fun s ↦ ∫ ρ, H (s - ρ) * Φ ρ) =
      fun s ↦ ∫ y : Icc a b, Φ y • F (s, y.1) ∂μK :=
    funext fun s ↦ integral_mul_eq_integral_subtype (fun ρ ↦ H (s - ρ)) hsupp
  have hval : (∫ y : Icc a b, Φ y • fderiv ℝ (fun s ↦ F (s, y.1)) t ∂μK) 1 =
      ∫ ρ, deriv H (t - ρ) * Φ ρ := by
    rw [ContinuousLinearMap.integral_apply hint, integral_mul_eq_integral_subtype _ hsupp]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hHy : DifferentiableAt ℝ H (t - y.1) :=
      (hH.differentiableOn one_ne_zero _ (ht y.1 y.2)).differentiableAt
        (hU.mem_nhds (ht y.1 y.2))
    have hsub : HasDerivAt (fun s ↦ H (s - y.1)) (deriv H (t - y.1)) t :=
      hHy.hasDerivAt.comp_sub_const t y.1
    simp [F, hsub.hasFDerivAt.fderiv]
  rw [heq, ← hval]
  exact hfderiv.hasDerivAt

/-- **Localized differentiation under the integral sign.** For `1 ≤ k`, if `H` is `C^k` on an open
set `U`, `Φ` is integrable and vanishes outside `[a, b]`, and `s - ρ ∈ U` whenever `s ∈ V` and
`ρ ∈ [a, b]`, then at any `t ∈ V`, `s ↦ ∫ ρ, H (s - ρ) * Φ ρ` has derivative
`∫ ρ, deriv H (t - ρ) * Φ ρ`. Holds without requiring `H ∈ L¹(ℝ)`, nonnegativity of `Φ`, openness
of `V`, or `a ≤ b`. -/
theorem hasDerivAt_integral_mul_of_contDiffOn {U V : Set ℝ} {H Φ : ℝ → ℝ} {a b t : ℝ} {k : ℕ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ k H U) (hk : 1 ≤ k)
    (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0) (hΦ : Integrable Φ volume)
    (hmap : ∀ s ∈ V, ∀ ρ ∈ Icc a b, s - ρ ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun s ↦ ∫ ρ, H (s - ρ) * Φ ρ) (∫ ρ, deriv H (t - ρ) * Φ ρ) t :=
  hasDerivAt_integral_mul_at hU (hH.of_le (by exact_mod_cast hk)) hsupp hΦ (hmap t ht)

private lemma iteratedDeriv_integral_mul_at (k : ℕ) {U : Set ℝ} {H Φ : ℝ → ℝ} {a b t : ℝ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ k H U) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0)
    (hΦ : Integrable Φ volume) (ht : ∀ ρ ∈ Icc a b, t - ρ ∈ U) :
    iteratedDeriv k (fun s ↦ ∫ ρ, H (s - ρ) * Φ ρ) t =
      ∫ ρ, iteratedDeriv k H (t - ρ) * Φ ρ := by
  induction k generalizing H t with
  | zero => simp
  | succ k ih =>
    set V' : Set ℝ := {s : ℝ | ∀ ρ ∈ Icc a b, s - ρ ∈ U}
    have hV' : V' ∈ 𝓝 t := (isOpen_shift_mem hU a b).mem_nhds ht
    have hev : (iteratedDeriv k (fun s ↦ ∫ ρ, H (s - ρ) * Φ ρ)) =ᶠ[𝓝 t]
        fun s ↦ ∫ ρ, iteratedDeriv k H (s - ρ) * Φ ρ :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨V', hV', fun s hs ↦ ih (hH.of_le (Nat.cast_le.mpr k.le_succ)) hs⟩
    have hH' : ContDiffOn ℝ (k + 1 : ℕ) H U := by simpa using hH
    have hHk : ContDiffOn ℝ 1 (iteratedDeriv k H) U := by
      have h1 : ContDiffOn ℝ 1 (iteratedDerivWithin k H U) U :=
        ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hU.uniqueDiffOn).mp hH').2
      exact h1.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen hU hx).symm
    have hderiv := hasDerivAt_integral_mul_at hU hHk hsupp hΦ ht
    rw [iteratedDeriv_succ, hev.deriv_eq, hderiv.deriv]
    simp_rw [← iteratedDeriv_succ]

/-- **Localized iterated differentiation under the integral sign.** For `k : ℕ`, if `H` is `C^k` on
an open set `U`, `Φ` is integrable and vanishes outside `[a, b]`, and `s - ρ ∈ U` whenever `s ∈ V`
and `ρ ∈ [a, b]`, then at any `t ∈ V`, the `k`-th derivative of `s ↦ ∫ ρ, H (s - ρ) * Φ ρ` equals
`∫ ρ, iteratedDeriv k H (t - ρ) * Φ ρ`. Holds without requiring `H ∈ L¹(ℝ)`, nonnegativity of `Φ`,
openness of `V`, or `a ≤ b`. -/
theorem iteratedDeriv_integral_mul_of_contDiffOn {U V : Set ℝ} {H Φ : ℝ → ℝ} {a b t : ℝ} {k : ℕ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ k H U) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0)
    (hΦ : Integrable Φ volume) (hmap : ∀ s ∈ V, ∀ ρ ∈ Icc a b, s - ρ ∈ U) (ht : t ∈ V) :
    iteratedDeriv k (fun s ↦ ∫ ρ, H (s - ρ) * Φ ρ) t =
      ∫ ρ, iteratedDeriv k H (t - ρ) * Φ ρ :=
  iteratedDeriv_integral_mul_at k hU hH hsupp hΦ (hmap t ht)

/-- **Global `C^k` regularity under the integral sign.** For `k : ℕ`, if `H` is `C^k` on `ℝ` and
`Φ` is integrable with compact support, then `t ↦ ∫ ρ, H (t - ρ) * Φ ρ` is `C^k` on `ℝ`. Holds
without requiring `H ∈ L¹(ℝ)` or nonnegativity of `Φ`. -/
theorem contDiff_integral_mul_of_hasCompactSupport {H Φ : ℝ → ℝ} {k : ℕ}
    (hH : ContDiff ℝ k H) (hΦ_supp : HasCompactSupport Φ) (hΦ_int : Integrable Φ volume) :
    ContDiff ℝ k fun t ↦ ∫ ρ, H (t - ρ) * Φ ρ := by
  obtain ⟨a, b, _, hsupp⟩ := exists_Icc_eq_zero_of_hasCompactSupport hΦ_supp
  rw [← contDiffOn_univ]
  exact contDiffOn_integral_mul_of_contDiffOn isOpen_univ hH.contDiffOn hsupp hΦ_int
    fun _ _ _ _ ↦ mem_univ _

/-- **Global iterated differentiation under the integral sign.** For `k : ℕ`, if `H` is `C^k` on
`ℝ` and `Φ` is integrable with compact support, then at every `t : ℝ`, the `k`-th derivative of
`s ↦ ∫ ρ, H (s - ρ) * Φ ρ` equals `∫ ρ, iteratedDeriv k H (t - ρ) * Φ ρ`. Holds without requiring
`H ∈ L¹(ℝ)` or nonnegativity of `Φ`. -/
theorem iteratedDeriv_integral_mul_of_hasCompactSupport {H Φ : ℝ → ℝ} {k : ℕ}
    (hH : ContDiff ℝ k H) (hΦ_supp : HasCompactSupport Φ) (hΦ_int : Integrable Φ volume)
    (t : ℝ) :
    iteratedDeriv k (fun s ↦ ∫ ρ, H (s - ρ) * Φ ρ) t =
      ∫ ρ, iteratedDeriv k H (t - ρ) * Φ ρ := by
  obtain ⟨a, b, _, hsupp⟩ := exists_Icc_eq_zero_of_hasCompactSupport hΦ_supp
  exact iteratedDeriv_integral_mul_of_contDiffOn isOpen_univ hH.contDiffOn hsupp hΦ_int
    (fun _ _ _ _ ↦ mem_univ _) (mem_univ t)

/-- **Global `C^∞` regularity under the integral sign.** If `H` is smooth (`C^∞`) on `ℝ` and `Φ`
is integrable with compact support, then `t ↦ ∫ ρ, H (t - ρ) * Φ ρ` is smooth (`C^∞`) on `ℝ`.
Holds without requiring `H ∈ L¹(ℝ)` or nonnegativity of `Φ`. -/
theorem contDiff_top_integral_mul_of_hasCompactSupport {H Φ : ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) (hΦ_supp : HasCompactSupport Φ) (hΦ_int : Integrable Φ volume) :
    ContDiff ℝ ∞ fun t ↦ ∫ ρ, H (t - ρ) * Φ ρ := by
  obtain ⟨a, b, _, hsupp⟩ := exists_Icc_eq_zero_of_hasCompactSupport hΦ_supp
  rw [← contDiffOn_univ]
  exact contDiffOn_top_integral_mul_of_contDiffOn isOpen_univ hH.contDiffOn hsupp hΦ_int
    fun _ _ _ _ ↦ mem_univ _

/-- **Localized half-line continuity under the integral sign.** If `0 ≤ a`, `Φ` is integrable and
vanishes outside `[a, b]`, `H` is continuous on an open set `U`, and `t - ρ ∈ U` whenever `t ∈ V`
and `ρ ∈ [a, b]`, then `t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ` is continuous on `V`. -/
theorem continuousOn_integral_Ioi_mul_of_continuousOn {U V : Set ℝ} {H Φ : ℝ → ℝ} {a b : ℝ}
    (hU : IsOpen U) (hH : ContinuousOn H U) (ha : 0 ≤ a)
    (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0) (hΦ : Integrable Φ volume)
    (hmap : ∀ t ∈ V, ∀ ρ ∈ Icc a b, t - ρ ∈ U) :
    ContinuousOn (fun t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ) V := by
  simp_rw [integral_Ioi_mul_eq_integral_mul ha hsupp]
  exact continuousOn_integral_mul_of_continuousOn hU hH hsupp hΦ hmap

/-- **Localized half-line `C^k` regularity under the integral sign.** For `k : ℕ`, if `0 ≤ a`, `Φ`
is integrable and vanishes outside `[a, b]`, `H` is `C^k` on an open set `U`, and `t - ρ ∈ U`
whenever `t ∈ V` and `ρ ∈ [a, b]`, then `t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ` is `C^k` on `V`. -/
theorem contDiffOn_integral_Ioi_mul_of_contDiffOn {U V : Set ℝ} {H Φ : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ k H U) (ha : 0 ≤ a)
    (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0) (hΦ : Integrable Φ volume)
    (hmap : ∀ t ∈ V, ∀ ρ ∈ Icc a b, t - ρ ∈ U) :
    ContDiffOn ℝ k (fun t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ) V := by
  simp_rw [integral_Ioi_mul_eq_integral_mul ha hsupp]
  exact contDiffOn_integral_mul_of_contDiffOn hU hH hsupp hΦ hmap

/-- **Localized half-line `C^∞` regularity under the integral sign.** If `0 ≤ a`, `Φ` is
integrable and vanishes outside `[a, b]`, `H` is smooth (`C^∞`) on an open set `U`, and
`t - ρ ∈ U` whenever `t ∈ V` and `ρ ∈ [a, b]`, then `t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ` is smooth
(`C^∞`) on `V`. -/
theorem contDiffOn_top_integral_Ioi_mul_of_contDiffOn {U V : Set ℝ} {H Φ : ℝ → ℝ} {a b : ℝ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) (ha : 0 ≤ a)
    (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0) (hΦ : Integrable Φ volume)
    (hmap : ∀ t ∈ V, ∀ ρ ∈ Icc a b, t - ρ ∈ U) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ) V := by
  simp_rw [integral_Ioi_mul_eq_integral_mul ha hsupp]
  exact contDiffOn_top_integral_mul_of_contDiffOn hU hH hsupp hΦ hmap

/-- **Global half-line continuity under the integral sign.** If `H` is continuous on `ℝ`, `0 ≤ a`,
and `Φ` is integrable and vanishes outside `[a, b]`, then `t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ` is
continuous on `ℝ`. -/
theorem continuous_integral_Ioi_mul_of_Icc {H Φ : ℝ → ℝ} {a b : ℝ}
    (hH : Continuous H) (ha : 0 ≤ a) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0)
    (hΦ : Integrable Φ volume) :
    Continuous fun t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_Ioi_mul_of_continuousOn isOpen_univ hH.continuousOn ha hsupp hΦ
    fun _ _ _ _ ↦ mem_univ _

/-- **Global half-line `C^k` regularity under the integral sign.** For `k : ℕ`, if `H` is `C^k` on
`ℝ`, `0 ≤ a`, and `Φ` is integrable and vanishes outside `[a, b]`, then
`t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ` is `C^k` on `ℝ`. -/
theorem contDiff_integral_Ioi_mul_of_Icc {H Φ : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hH : ContDiff ℝ k H) (ha : 0 ≤ a) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0)
    (hΦ : Integrable Φ volume) :
    ContDiff ℝ k fun t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ := by
  rw [← contDiffOn_univ]
  exact contDiffOn_integral_Ioi_mul_of_contDiffOn isOpen_univ hH.contDiffOn ha hsupp hΦ
    fun _ _ _ _ ↦ mem_univ _

/-- **Global half-line `C^∞` regularity under the integral sign.** If `H` is smooth (`C^∞`) on
`ℝ`, `0 ≤ a`, and `Φ` is integrable and vanishes outside `[a, b]`, then
`t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_top_integral_Ioi_mul_of_Icc {H Φ : ℝ → ℝ} {a b : ℝ}
    (hH : ContDiff ℝ ∞ H) (ha : 0 ≤ a) (hsupp : ∀ ρ ∉ Icc a b, Φ ρ = 0)
    (hΦ : Integrable Φ volume) :
    ContDiff ℝ ∞ fun t ↦ ∫ ρ in Ioi 0, H (t - ρ) * Φ ρ := by
  rw [← contDiffOn_univ]
  exact contDiffOn_top_integral_Ioi_mul_of_contDiffOn isOpen_univ hH.contDiffOn ha hsupp hΦ
    fun _ _ _ _ ↦ mem_univ _

end IntegralContinuityAndSmoothness

section IntervalIntegralContinuity

private lemma continuousWithinAt_intervalIntegral_mul_Icc {U : Set ℝ} {H Φ : ℝ → ℝ}
    {a b₁ b₂ t₀ : ℝ} (hH : ContinuousOn H U) (hΦ : LocallyIntegrable Φ volume)
    (ha : a ∈ Icc b₁ b₂) (ht₀ : t₀ ∈ Icc b₁ b₂)
    (hmap : ∀ t ∈ Icc b₁ b₂, ∀ ρ ∈ Icc b₁ b₂, t - ρ ∈ U) :
    ContinuousWithinAt (fun t ↦ ∫ ρ in a..t, H (t - ρ) * Φ ρ) (Icc b₁ b₂) t₀ := by
  set K : Set ℝ := Icc b₁ b₂
  have hK : IsCompact K := isCompact_Icc
  have hΦ_Icc : IntegrableOn Φ K volume := hΦ.integrableOn_isCompact hK
  have hH_prod : ContinuousOn (fun p : ℝ × ℝ ↦ H (p.1 - p.2)) (K ×ˢ K) :=
    hH.comp (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦ hmap p.1 hp.1 p.2 hp.2
  have hint : ∀ t ∈ K, ∀ s ∈ K, IntervalIntegrable (fun ρ ↦ H (t - ρ) * Φ ρ) volume a s := by
    intro t ht s hs
    have hΦ_int : IntervalIntegrable Φ volume a s :=
      (hΦ_Icc.mono_set (uIcc_subset_Icc ha hs)).intervalIntegrable
    have hHt : ContinuousOn (fun ρ ↦ H (t - ρ)) [[a, s]] :=
      hH_prod.comp (continuous_const.prodMk continuous_id).continuousOn
        fun ρ hρ ↦ ⟨ht, uIcc_subset_Icc ha hs hρ⟩
    exact hΦ_int.continuousOn_mul hHt
  have hprim_int : IntervalIntegrable (fun ρ ↦ H (t₀ - ρ) * Φ ρ) volume b₁ b₂ := by
    have hb₁₂ : b₁ ≤ b₂ := ha.1.trans ha.2
    have hK_eq : [[b₁, b₂]] = K := uIcc_of_le hb₁₂
    have hHt₀ : ContinuousOn (fun ρ ↦ H (t₀ - ρ)) [[b₁, b₂]] :=
      hH_prod.comp (continuous_const.prodMk continuous_id).continuousOn
        fun ρ hρ ↦ ⟨ht₀, hK_eq ▸ hρ⟩
    have hΦ_b : IntervalIntegrable Φ volume b₁ b₂ := by
      rw [intervalIntegrable_iff', hK_eq]
      exact hΦ_Icc
    exact hΦ_b.continuousOn_mul hHt₀
  have hprim : Tendsto (fun t ↦ (∫ ρ in a..t, H (t₀ - ρ) * Φ ρ) -
      ∫ ρ in a..t₀, H (t₀ - ρ) * Φ ρ) (𝓝[K] t₀) (𝓝 0) := by
    rw [tendsto_sub_nhds_zero_iff]
    refine intervalIntegral.continuousWithinAt_primitive (measure_singleton t₀) ?_
    rwa [min_eq_right ha.1, max_eq_right ha.2]
  obtain ⟨M, hM⟩ := (hK.prod hK).exists_bound_of_continuousOn hH_prod
  have hbound_le : ∀ {t : ℝ}, t ∈ K → ∀ᵐ ρ ∂volume.restrict K,
      ‖‖H (t - ρ) - H (t₀ - ρ)‖ * ‖Φ ρ‖‖ ≤ (2 * M) * ‖Φ ρ‖ := by
    intro t ht
    refine (ae_restrict_mem measurableSet_Icc).mono fun ρ hρ ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖H (t - ρ) - H (t₀ - ρ)‖
        ≤ ‖H (t - ρ)‖ + ‖H (t₀ - ρ)‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM (t, ρ) ⟨ht, hρ⟩) (hM (t₀, ρ) ⟨ht₀, hρ⟩)
      _ = 2 * M := by ring
  have hmeas_diff : ∀ {t : ℝ}, t ∈ K →
      AEStronglyMeasurable (fun ρ ↦ ‖H (t - ρ) - H (t₀ - ρ)‖ * ‖Φ ρ‖) (volume.restrict K) := by
    intro t ht
    have hHt : ContinuousOn (fun ρ ↦ ‖H (t - ρ) - H (t₀ - ρ)‖) K :=
      ((hH_prod.comp (continuous_const.prodMk continuous_id).continuousOn
        fun ρ hρ ↦ ⟨ht, hρ⟩).sub
        (hH_prod.comp (continuous_const.prodMk continuous_id).continuousOn
          fun ρ hρ ↦ ⟨ht₀, hρ⟩)).norm
    exact (hHt.aestronglyMeasurable measurableSet_Icc).mul hΦ_Icc.norm.aestronglyMeasurable
  have hdiff_bound : Tendsto (fun t ↦ ∫ ρ in K, ‖H (t - ρ) - H (t₀ - ρ)‖ * ‖Φ ρ‖)
      (𝓝[K] t₀) (𝓝 0) := by
    have hzero : (∫ ρ in K, (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun ρ ↦ (2 * M) * ‖Φ ρ‖)
      ?_ ?_ (hΦ_Icc.norm.const_mul (2 * M)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using hmeas_diff ht
    · filter_upwards [self_mem_nhdsWithin] with t ht using hbound_le ht
    · refine (ae_restrict_mem measurableSet_Icc).mono fun ρ hρ ↦ ?_
      have hc : ContinuousWithinAt (fun t ↦ H (t - ρ)) K t₀ :=
        (hH_prod.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hρ⟩).continuousWithinAt ht₀
      have hlim : Tendsto (fun t ↦ ‖H (t - ρ) - H (t₀ - ρ)‖ * ‖Φ ρ‖) (𝓝[K] t₀)
          (𝓝 (‖H (t₀ - ρ) - H (t₀ - ρ)‖ * ‖Φ ρ‖)) :=
        ((hc.tendsto.sub tendsto_const_nhds).norm).mul tendsto_const_nhds
      simpa only [sub_self, norm_zero, zero_mul] using hlim
  have hdiff : Tendsto (fun t ↦ ∫ ρ in a..t, (H (t - ρ) - H (t₀ - ρ)) * Φ ρ)
      (𝓝[K] t₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdiff_bound
    filter_upwards [self_mem_nhdsWithin] with t ht
    calc ‖∫ ρ in a..t, (H (t - ρ) - H (t₀ - ρ)) * Φ ρ‖
        ≤ ∫ ρ in Ι a t, ‖(H (t - ρ) - H (t₀ - ρ)) * Φ ρ‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ = ∫ ρ in Ι a t, ‖H (t - ρ) - H (t₀ - ρ)‖ * ‖Φ ρ‖ := by
          simp_rw [norm_mul]
      _ ≤ ∫ ρ in K, ‖H (t - ρ) - H (t₀ - ρ)‖ * ‖Φ ρ‖ := by
          refine setIntegral_mono_set
            ((hΦ_Icc.norm.const_mul (2 * M)).mono' (hmeas_diff ht) (hbound_le ht))
            (ae_of_all _ fun ρ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha ht)))
  have hsum : Tendsto (fun t ↦ (∫ ρ in a..t, (H (t - ρ) - H (t₀ - ρ)) * Φ ρ) +
      ((∫ ρ in a..t, H (t₀ - ρ) * Φ ρ) - ∫ ρ in a..t₀, H (t₀ - ρ) * Φ ρ))
      (𝓝[K] t₀) (𝓝 0) := by
    simpa only [add_zero] using hdiff.add hprim
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hsub_int : ∫ ρ in a..t, (H (t - ρ) - H (t₀ - ρ)) * Φ ρ =
      (∫ ρ in a..t, H (t - ρ) * Φ ρ) - ∫ ρ in a..t, H (t₀ - ρ) * Φ ρ := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub (hint t ht t ht) (hint t₀ ht₀ t ht)
  rw [hsub_int, sub_add_sub_cancel]

/-- **Global continuity of moving-upper-limit delay interval integrals.** If `H` is continuous on
`ℝ` and `Φ` is locally integrable, then `t ↦ ∫ ρ in a..t, H (t - ρ) * Φ ρ` is continuous on `ℝ`.
Holds without requiring compact support or nonnegativity of `Φ`. -/
theorem continuous_intervalIntegral_mul_right {H Φ : ℝ → ℝ} (a : ℝ)
    (hH : Continuous H) (hΦ : LocallyIntegrable Φ volume) :
    Continuous fun t ↦ ∫ ρ in a..t, H (t - ρ) * Φ ρ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set b₁ : ℝ := min a t₀ - 1
  set b₂ : ℝ := max a t₀ + 1
  have ha : a ∈ Icc b₁ b₂ := ⟨by linarith [min_le_left a t₀], by linarith [le_max_left a t₀]⟩
  have ht₀ : t₀ ∈ Icc b₁ b₂ := ⟨by linarith [min_le_right a t₀], by linarith [le_max_right a t₀]⟩
  have hnhds : Icc b₁ b₂ ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by linarith [min_le_right a t₀]) (by linarith [le_max_right a t₀])
  exact (continuousWithinAt_intervalIntegral_mul_Icc hH.continuousOn hΦ ha ht₀
    fun _ _ _ _ ↦ mem_univ _).continuousAt hnhds

/-- **Half-line continuity of moving-upper-limit delay interval integrals.** If `H` is continuous on
`ℝ` and `Φ` is locally integrable, then `t ↦ ∫ ρ in a..t, H (t - ρ) * Φ ρ` is continuous on
`Ici a`. Holds without requiring compact support or nonnegativity of `Φ`. -/
theorem continuousOn_intervalIntegral_mul_right {H Φ : ℝ → ℝ} (a : ℝ)
    (hH : Continuous H) (hΦ : LocallyIntegrable Φ volume) :
    ContinuousOn (fun t ↦ ∫ ρ in a..t, H (t - ρ) * Φ ρ) (Ici a) :=
  (continuous_intervalIntegral_mul_right a hH hΦ).continuousOn

/-- **Global continuity of moving-lower-limit delay interval integrals.** If `H` is continuous on
`ℝ` and `Φ` is locally integrable, then `t ↦ ∫ ρ in t..b, H (t - ρ) * Φ ρ` is continuous on `ℝ`.
Holds without requiring compact support or nonnegativity of `Φ`. -/
theorem continuous_intervalIntegral_mul_left {H Φ : ℝ → ℝ} (b : ℝ)
    (hH : Continuous H) (hΦ : LocallyIntegrable Φ volume) :
    Continuous fun t ↦ ∫ ρ in t..b, H (t - ρ) * Φ ρ := by
  simp_rw [intervalIntegral.integral_symm b]
  exact (continuous_intervalIntegral_mul_right b hH hΦ).neg

/-- **Localized half-line continuity of moving-upper-limit delay interval integrals.** If `H` is
continuous on `Iio c` and `Φ` is locally integrable, then `t ↦ ∫ ρ in a..t, H (t - ρ) * Φ ρ` is
continuous on `{t | a ≤ t ∧ t - a < c}`. Holds without requiring compact support or nonnegativity
of `Φ`. -/
theorem continuousOn_intervalIntegral_mul_of_continuousOn_Iio {H Φ : ℝ → ℝ} {a c : ℝ}
    (hH : ContinuousOn H (Iio c)) (hΦ : LocallyIntegrable Φ volume) :
    ContinuousOn (fun t ↦ ∫ ρ in a..t, H (t - ρ) * Φ ρ) {t | a ≤ t ∧ t - a < c} := by
  rintro t₀ ⟨ha₀, hlt⟩
  let b₂ : ℝ := (t₀ + (a + c)) / 2
  have hb₂_lt : t₀ < b₂ := by dsimp only [b₂]; linarith
  have hb₂_c : b₂ - a < c := by dsimp only [b₂]; linarith
  have ha : a ∈ Icc a b₂ := ⟨le_rfl, by dsimp only [b₂]; linarith⟩
  have ht₀_mem : t₀ ∈ Icc a b₂ := ⟨ha₀, hb₂_lt.le⟩
  have hwithin : ContinuousWithinAt (fun t ↦ ∫ ρ in a..t, H (t - ρ) * Φ ρ) (Icc a b₂) t₀ :=
    continuousWithinAt_intervalIntegral_mul_Icc hH hΦ ha ht₀_mem fun t ht ρ hρ ↦ by
      change t - ρ < c
      linarith [ht.2, hρ.1, hb₂_c]
  have hmem : Icc a b₂ ∈ 𝓝[{t | a ≤ t ∧ t - a < c}] t₀ := by
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hb₂_lt)) ?_
    rintro t ⟨htS, htb⟩
    exact ⟨htS.1, htb.le⟩
  exact hwithin.mono_of_mem_nhdsWithin hmem

end IntervalIntegralContinuity

end Papers.arxiv_2511_11246
