module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Jové, Mateo Mencía, "On the
   convergence of boundary points for hyperbolic inner functions", arXiv:2511.20502,
   https://arxiv.org/abs/2511.20502. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import PaperLib.Analysis.Complex.WolffDenjoy.ErgodicRates

import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Hyperbolic Self-Maps of the Unit Disk and Orbit Rate Bounds

Formalizes Section 3 and Section 4.1 of Anna Jové and Mateo Mencía, *"On the convergence of
boundary points for hyperbolic inner functions"* (`arXiv:2511.20502v2`), built directly on
`Complex.stolzRegion`, `Complex.HasNontangentialLimit`, `Complex.HasAngularDerivAt`,
`Complex.horocycleRegion`, `Complex.denjoy_wolff`, `Complex.julia_lemma_of_hasAngularDerivAt`,
`Complex.horocycleRatio_iterate_le_of_hasAngularDerivAt`, and
`Complex.summable_one_sub_norm_iterate_of_hasAngularDerivAt_lt_one`.

## Main declarations

- `stolzAngle`: angular Stolz sector `{z ∈ 𝔻 | |arg(1 - conj(a) z)| < α ∧ |z - a| < ρ}` at
  `a ∈ ∂𝔻` (Definition 3.1).
- `HasAngularLimit`, `HasAngularDerivAtPaper`, `hasAngularLimit_iff_hasNontangentialLimit`,
  `hasAngularDerivAtPaper_iff_hasAngularDerivAt`: angular limit and angular derivative in
  `OnePoint ℂ` (`ℂ ∪ {∞}`) via Stolz sectors (Definition 3.2, with standard radius bound
  `0 < ρ < 2 cos α`) and equivalence with `Complex.HasNontangentialLimit` and
  `Complex.HasAngularDerivAt` in the finite case.
- `IsDenjoyWolffPoint`, `IsHyperbolic`, `boundaryDeriv`, `boundaryDeriv_spec`,
  `boundaryDeriv_eq`, `hasAngularDerivAt_of_isDenjoyWolffPoint`,
  `isHyperbolic_iff_boundaryDeriv_lt_one`: Denjoy–Wolff point, Julia–Wolff angular derivative
  `0 < f'(p) ≤ 1` at `p ∈ ∂𝔻`, hyperbolic holomorphic self-maps of `𝔻` (`f'(p) ∈ (0, 1)`,
  Definition 3.3), and characterization via `boundaryDeriv f p < 1`.
- `mapsTo_horocycleRegion_of_hasAngularDerivAt`, `mapsTo_horocycleRegion_of_isDenjoyWolffPoint`:
  Wolff's lemma (Lemma 3.4) on `Complex.horocycleRegion p η`.
- `IsHyperbolic.summable_one_sub_norm_iterate`,
  `IsHyperbolic.summable_one_sub_norm_iterate_zero`: radial summability
  `Summable (fun n ↦ 1 - ‖f^[n] z‖)` for hyperbolic self-maps (`main.tex:189`).
- `iterate_mem_stolzRegion_of_isHyperbolic`, `eventually_iterate_mem_stolzAngle`,
  `iterate_zero_mem_stolzRegion_of_isHyperbolic`, `eventually_iterate_zero_mem_stolzAngle`:
  non-tangential convergence of interior orbits `f^[n] z` to the Denjoy–Wolff point `p` in the
  hyperbolic case (`main.tex:187`).
- `norm_iterate_zero_sub_denjoyWolff_bounds`: Lemma 4.1 (`0 < δ < α`), giving
  `(1 / C) (α - δ)^n ≤ |f^[n] 0 - p| ≤ C α^n` for `n` large enough.

## Source correspondence

- `main.tex` (`arXiv:2511.20502v2`), Section 3 and Section 4.1:
  - Definition 3.1 (`149–155`): `stolzAngle`.
  - Definition 3.2 (`159–167`): `HasAngularLimit`, `HasAngularDerivAtPaper`.
  - Julia–Wolff remark (`171`): `hasAngularDerivAt_of_isDenjoyWolffPoint`.
  - Definition 3.3 (`173–175`): `IsHyperbolic`, `isHyperbolic_iff_boundaryDeriv_lt_one`.
  - Lemma 3.4 (`179–185`): `mapsTo_horocycleRegion_of_isDenjoyWolffPoint`,
    `mapsTo_horocycleRegion_of_hasAngularDerivAt`.
  - Non-tangential convergence remark (`187`): `iterate_mem_stolzRegion_of_isHyperbolic`,
    `eventually_iterate_mem_stolzAngle`.
  - Radial summability remark (`189`): `IsHyperbolic.summable_one_sub_norm_iterate`,
    `IsHyperbolic.summable_one_sub_norm_iterate_zero`.
  - Lemma 4.1 (`212–234`): `norm_iterate_zero_sub_denjoyWolff_bounds`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2511_20502/Errata.lean` for the
formal counterexamples to minor discrepancies in `arXiv:2511.20502v2`, and note the Section 3
source typos handled here:
1. Definition 3.1 (`main.tex:152, 154`): prints `|z - a| < p` (for `ρ`) and `ρ < cos(2α)` rather
   than the standard Stolz bound `0 < ρ < 2 cos α` (and `main.tex:171` prints `p ∈ 𝔻` for
   `p ∈ ∂𝔻`).
2. Lemma 3.4 (`main.tex:182`): horocycle exponent prints `|p - z|^2 < η (1 - |z|)^2` instead
   of `|p - z|^2 < η (1 - |z|^2)` (cf. `main.tex:219`; formalized on
   `Complex.horocycleRegion p η`).
3. Lemma 4.1 (`main.tex:212–214`): stated for all `δ > 0` rather than `0 < δ < α` in
   `(1 / C) (α - δ)^n ≤ |f^n(0) - p|` (repaired in `norm_iterate_zero_sub_denjoyWolff_bounds`).
4. Lemma 4.3 (`main.tex:309`): `|\gamma_n| = o(r_n)` vs `r_n = o(|\gamma_n|)`.
5. Section 4.4 (`main.tex:438, 458`): reuse of lower-bound constant `C` in the upper bound.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real UpperHalfPlane

namespace Papers.arxiv_2511_20502

/-! ### Stolz Sectors, Angular Limits, and Angular Derivatives -/

section StolzSectors

/-- The angular Stolz sector at `a ∈ ∂𝔻` of half-opening `α` and radius `ρ`:
`{z ∈ ball 0 1 | |Complex.arg (1 - conj a * z)| < α ∧ ‖z - a‖ < ρ}` (`main.tex:152`). -/
@[expose] def stolzAngle (a : ℂ) (α ρ : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | |Complex.arg (1 - starRingEnd ℂ a * z)| < α ∧ ‖z - a‖ < ρ}

theorem stolzAngle_def (a : ℂ) (α ρ : ℝ) :
    stolzAngle a α ρ =
      {z ∈ ball (0 : ℂ) 1 | |Complex.arg (1 - starRingEnd ℂ a * z)| < α ∧ ‖z - a‖ < ρ} := rfl

@[simp, grind =]
theorem mem_stolzAngle_iff {a z : ℂ} {α ρ : ℝ} :
    z ∈ stolzAngle a α ρ ↔
      z ∈ ball (0 : ℂ) 1 ∧ |Complex.arg (1 - starRingEnd ℂ a * z)| < α ∧ ‖z - a‖ < ρ :=
  Iff.rfl

/-- Angular limit `b ∈ ℂ ∪ {∞}` (`OnePoint ℂ`) at `a ∈ ∂𝔻` along Stolz sectors
`stolzAngle a α ρ` (`0 < α < π / 2`, `0 < ρ < 2 cos α`, Definition 3.2, `main.tex:159–161`). -/
@[expose] def HasAngularLimit (f : ℂ → ℂ) (a : ℂ) (b : OnePoint ℂ) : Prop :=
  ∀ α ρ : ℝ, 0 < α → α < π / 2 → 0 < ρ → ρ < 2 * Real.cos α →
    Tendsto (fun z : ℂ ↦ (f z : OnePoint ℂ)) (𝓝[stolzAngle a α ρ] a) (𝓝 b)

/-- Angular derivative `b ∈ ℂ ∪ {∞}` (`OnePoint ℂ`) at `a ∈ ∂𝔻` with finite angular limit
`L ∈ ℂ` (`f(a) ≠ ∞`) along Stolz sectors `stolzAngle a α ρ` (`0 < α < π / 2`,
`0 < ρ < 2 cos α`, Definition 3.2, `main.tex:162–166`). -/
@[expose] def HasAngularDerivAtPaper (f : ℂ → ℂ) (a L : ℂ) (b : OnePoint ℂ) : Prop :=
  HasAngularLimit f a (L : OnePoint ℂ) ∧
    ∀ α ρ : ℝ, 0 < α → α < π / 2 → 0 < ρ → ρ < 2 * Real.cos α →
      Tendsto (fun z : ℂ ↦ (((f z - L) / (z - a) : ℂ) : OnePoint ℂ))
        (𝓝[stolzAngle a α ρ] a) (𝓝 b)

private lemma norm_one_sub_conj_mul_eq {a z : ℂ} (ha : ‖a‖ = 1) :
    ‖1 - starRingEnd ℂ a * z‖ = ‖a - z‖ := by
  have hac : a * starRingEnd ℂ a = 1 := by rw [mul_comm, Complex.conj_mul', ha]; norm_num
  rw [← show a * (1 - starRingEnd ℂ a * z) = a - z by linear_combination -z * hac,
    norm_mul, ha, one_mul]

private lemma one_sub_norm_sq_eq_stolz_identity {a z : ℂ} (ha : ‖a‖ = 1) :
    1 - ‖z‖ ^ 2 =
      ‖a - z‖ * (2 * Real.cos (Complex.arg (1 - starRingEnd ℂ a * z)) - ‖a - z‖) := by
  set w : ℂ := 1 - starRingEnd ℂ a * z
  have hw_norm : ‖w‖ = ‖a - z‖ := norm_one_sub_conj_mul_eq ha
  have hw_re : w.re = ‖w‖ * Real.cos (Complex.arg w) := Complex.norm_mul_cos_arg w |>.symm
  have hz_eq : ‖z‖ ^ 2 = ‖1 - w‖ ^ 2 := by
    have h1 : 1 - w = starRingEnd ℂ a * z := by dsimp [w]; ring
    rw [h1, norm_mul, Complex.norm_conj, ha, one_mul]
  have hnorm1w : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply (1 - w), Complex.normSq_apply w]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  rw [hz_eq, hnorm1w, hw_re, hw_norm]
  ring

theorem stolzAngle_subset_stolzRegion {a : ℂ} (ha : ‖a‖ = 1) {α ρ : ℝ}
    (hα0 : 0 < α) (hαpi : α < π / 2) (hρ : ρ < 2 * Real.cos α) :
    stolzAngle a α ρ ⊆ Complex.stolzRegion a (2 / (2 * Real.cos α - ρ)) := by
  intro z hz
  rcases mem_stolzAngle_iff.mp hz with ⟨hz_ball, harg, hdist⟩
  refine Complex.mem_stolzRegion_iff.mpr ⟨hz_ball, ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  have haz_pos : 0 < ‖a - z‖ := norm_pos_iff.mpr fun h0 ↦
    hz1.ne (by rw [← sub_eq_zero.mp h0, ha])
  have hcos : Real.cos α < Real.cos (Complex.arg (1 - starRingEnd ℂ a * z)) := by
    rw [← Real.cos_abs (Complex.arg (1 - starRingEnd ℂ a * z))]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
  have hza : ‖a - z‖ < ρ := by simpa [norm_sub_rev] using hdist
  have hgap_pos : 0 < 2 * Real.cos α - ρ := by linarith
  have h1z2 : ‖a - z‖ * (2 * Real.cos α - ρ) < 1 - ‖z‖ ^ 2 := by
    rw [one_sub_norm_sq_eq_stolz_identity ha]
    exact mul_lt_mul_of_pos_left (by linarith) haz_pos
  have h1z_le : 1 - ‖z‖ ^ 2 < 2 * (1 - ‖z‖) := by
    nlinarith [sub_pos.mpr hz1, norm_nonneg z]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hgap_pos]
  linarith

theorem stolzRegion_inter_ball_subset_stolzAngle {a : ℂ} (ha : ‖a‖ = 1) {M : ℝ} (hM : 1 < M) :
    ∃ α ρ : ℝ, 0 < α ∧ α < π / 2 ∧ 0 < ρ ∧ ρ < 2 * Real.cos α ∧
      Complex.stolzRegion a M ∩ ball a ρ ⊆ stolzAngle a α ρ := by
  set s : ℝ := 1 / (2 * M)
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [div_lt_one (by linarith)]; linarith
  set α : ℝ := π / 2 - Real.arcsin s
  have hasin0 : 0 < Real.arcsin s := Real.arcsin_pos.mpr hs0
  have hasin_pi : Real.arcsin s < π / 2 := Real.arcsin_lt_pi_div_two.mpr hs1
  have hα0 : 0 < α := sub_pos.mpr hasin_pi
  have hαpi : α < π / 2 := sub_lt_self _ hasin0
  have hcos_eq : Real.cos α = s := by
    dsimp [α]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith) hs1.le]
  refine ⟨α, s, hα0, hαpi, hs0, by linarith, ?_⟩
  rintro z ⟨hz_stolz, hz_ball⟩
  rcases Complex.mem_stolzRegion_iff.mp hz_stolz with ⟨hz_disc, hcone⟩
  refine ⟨hz_disc, ?_, mem_ball_iff_norm.mp hz_ball⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_disc
  have haz_pos : 0 < ‖a - z‖ := norm_pos_iff.mpr fun h0 ↦
    hz1.ne (by rw [← sub_eq_zero.mp h0, ha])
  have hza : ‖a - z‖ < s := by simpa [norm_sub_rev] using mem_ball_iff_norm.mp hz_ball
  have h1z_le : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [sub_pos.mpr hz1, norm_nonneg z]
  have hcone2 : ‖a - z‖ < M * (1 - ‖z‖ ^ 2) := hcone.trans_le
    (mul_le_mul_of_nonneg_left h1z_le (by linarith))
  rw [one_sub_norm_sq_eq_stolz_identity ha] at hcone2
  have hcos_gt : s < Real.cos (Complex.arg (1 - starRingEnd ℂ a * z)) := by
    have hmul : ‖a - z‖ * 1 <
        ‖a - z‖ * (M * (2 * Real.cos (Complex.arg (1 - starRingEnd ℂ a * z)) - ‖a - z‖)) := by
      simpa [mul_assoc, mul_left_comm] using hcone2
    have h1lt := lt_of_mul_lt_mul_left hmul haz_pos.le
    have hsM : s * (2 * M) = 1 := by dsimp [s]; field_simp
    nlinarith [hza, hsM]
  rw [← hcos_eq] at hcos_gt
  by_contra harg_ge
  push Not at harg_ge
  have hcos_le : Real.cos (Complex.arg (1 - starRingEnd ℂ a * z)) ≤ Real.cos α := by
    rw [← Real.cos_abs (Complex.arg (1 - starRingEnd ℂ a * z))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (Complex.abs_arg_le_pi _) harg_ge
  linarith

theorem hasAngularLimit_coe_iff {f : ℂ → ℂ} {a b : ℂ} :
    HasAngularLimit f a (b : OnePoint ℂ) ↔
      ∀ α ρ : ℝ, 0 < α → α < π / 2 → 0 < ρ → ρ < 2 * Real.cos α →
        Tendsto f (𝓝[stolzAngle a α ρ] a) (𝓝 b) := by
  simp only [HasAngularLimit]
  refine forall₄_congr fun α ρ _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff (f := f)).symm

theorem hasAngularLimit_infty_iff {f : ℂ → ℂ} {a : ℂ} :
    HasAngularLimit f a OnePoint.infty ↔
      ∀ α ρ : ℝ, 0 < α → α < π / 2 → 0 < ρ → ρ < 2 * Real.cos α →
        Tendsto f (𝓝[stolzAngle a α ρ] a) (cobounded ℂ) := by
  have hiff : ∀ l : Filter ℂ,
      Tendsto (fun z : ℂ ↦ (f z : OnePoint ℂ)) l (𝓝 OnePoint.infty) ↔
        Tendsto f l (cobounded ℂ) := fun l ↦ by
    have hcomp : Tendsto (fun z : ℂ ↦ (f z : OnePoint ℂ)) l (𝓝 OnePoint.infty) ↔
        Tendsto f l (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 OnePoint.infty)) :=
      tendsto_comap_iff.symm
    rw [hcomp, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
  simp only [HasAngularLimit, hiff]

theorem hasAngularLimit_iff_hasNontangentialLimit {f : ℂ → ℂ} {a b : ℂ} (ha : ‖a‖ = 1) :
    HasAngularLimit f a (b : OnePoint ℂ) ↔ Complex.HasNontangentialLimit f a b := by
  rw [hasAngularLimit_coe_iff, Complex.hasNontangentialLimit_iff]
  constructor
  · intro hlim M hM
    obtain ⟨α, ρ, hα0, hαpi, hρ0, hρcos, hsub⟩ := stolzRegion_inter_ball_subset_stolzAngle ha hM
    have hnhds : 𝓝[Complex.stolzRegion a M] a = 𝓝[Complex.stolzRegion a M ∩ ball a ρ] a := by
      rw [Set.inter_comm]
      exact (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (ball_mem_nhds a hρ0))).symm
    rw [hnhds]
    exact (hlim α ρ hα0 hαpi hρ0 hρcos).mono_left (nhdsWithin_mono a hsub)
  · intro hnt α ρ hα0 hαpi hρ0 hρcos
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
    have h2cos : 2 * Real.cos α - ρ < 2 := by linarith [Real.cos_le_one α]
    have hM : 1 < 2 / (2 * Real.cos α - ρ) := by
      rw [one_lt_div (by linarith)]; linarith
    exact (hnt _ hM).mono_left
      (nhdsWithin_mono a (stolzAngle_subset_stolzRegion ha hα0 hαpi hρcos))

theorem hasAngularDerivAtPaper_iff_hasAngularDerivAt {f : ℂ → ℂ} {a L b : ℂ}
    (ha : ‖a‖ = 1) (hL : ‖L‖ = 1) :
    HasAngularDerivAtPaper f a L (b : OnePoint ℂ) ↔ Complex.HasAngularDerivAt f a L b := by
  have hder_iff :
      (∀ α ρ : ℝ, 0 < α → α < π / 2 → 0 < ρ → ρ < 2 * Real.cos α →
        Tendsto (fun z : ℂ ↦ (((f z - L) / (z - a) : ℂ) : OnePoint ℂ))
          (𝓝[stolzAngle a α ρ] a) (𝓝 (b : OnePoint ℂ))) ↔
      (∀ α ρ : ℝ, 0 < α → α < π / 2 → 0 < ρ → ρ < 2 * Real.cos α →
        Tendsto (fun z : ℂ ↦ (f z - L) / (z - a)) (𝓝[stolzAngle a α ρ] a) (𝓝 b)) := by
    refine forall₄_congr fun α ρ _ _ ↦ forall₂_congr fun _ _ ↦ ?_
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff
      (f := fun z : ℂ ↦ (f z - L) / (z - a))).symm
  rw [HasAngularDerivAtPaper, hder_iff, hasAngularLimit_iff_hasNontangentialLimit ha,
    Complex.hasAngularDerivAt_iff]
  simp_rw [Complex.hasNontangentialLimit_iff]
  refine ⟨fun ⟨_, hder⟩ ↦ ⟨ha, hL, fun M hM ↦ ?_⟩, fun ⟨_, _, hnt⟩ ↦ ?_⟩
  · obtain ⟨α, ρ, hα0, hαpi, hρ0, hρcos, hsub⟩ := stolzRegion_inter_ball_subset_stolzAngle ha hM
    have hnhds : 𝓝[Complex.stolzRegion a M] a = 𝓝[Complex.stolzRegion a M ∩ ball a ρ] a := by
      rw [Set.inter_comm]
      exact (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (ball_mem_nhds a hρ0))).symm
    rw [hnhds]
    refine ((hder α ρ hα0 hαpi hρ0 hρcos).mono_left (nhdsWithin_mono a hsub)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  · refine ⟨Complex.hasNontangentialLimit_iff.mp
        (Complex.HasAngularDerivAt.hasNontangentialLimit
          (Complex.hasAngularDerivAt_iff.mpr
            ⟨ha, hL, Complex.hasNontangentialLimit_iff.mpr hnt⟩)),
      fun α ρ hα0 hαpi hρ0 hρcos ↦ ?_⟩
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
    have h2cos : 2 * Real.cos α - ρ < 2 := by linarith [Real.cos_le_one α]
    have hM : 1 < 2 / (2 * Real.cos α - ρ) := by
      rw [one_lt_div (by linarith)]; linarith
    refine ((hnt _ hM).mono_left
      (nhdsWithin_mono a (stolzAngle_subset_stolzRegion ha hα0 hαpi hρcos))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- Witness that `HasAngularLimit` covers `OnePoint.infty` (`∞ ∈ ℂ ∪ {∞}`):
`z ↦ 1 / (1 - z)` is holomorphic on `𝔻` with angular limit `∞` at `1`. -/
theorem hasAngularLimit_one_div_one_sub_infty :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 / (1 - z)) (ball (0 : ℂ) 1) ∧
      HasAngularLimit (fun z : ℂ ↦ 1 / (1 - z)) 1 OnePoint.infty := by
  refine ⟨(differentiableOn_const 1).div ((differentiableOn_const 1).sub differentiableOn_id)
      fun z hz h0 ↦ (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h0, norm_one]), ?_⟩
  rw [hasAngularLimit_infty_iff]
  intro α ρ _ _ _ _
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hsub : Tendsto (fun z : ℂ ↦ ‖1 - z‖) (𝓝[stolzAngle 1 α ρ] 1) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun z : ℂ ↦ ‖(1 : ℂ) - z‖) (𝓝 1) (𝓝 ‖(1 : ℂ) - 1‖) :=
        ((continuous_const.sub continuous_id).norm).continuousAt
      rw [sub_self, norm_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.mpr fun h0 ↦
        (mem_ball_zero_iff.mp hz.1).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  have hinv : Tendsto (fun z : ℂ ↦ (‖(1 : ℂ) - z‖)⁻¹) (𝓝[stolzAngle 1 α ρ] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  simpa only [norm_div, norm_one, one_div, norm_inv] using hinv

/-- Witness that `HasAngularDerivAtPaper` covers infinite angular derivatives (`∞ ∈ ℂ ∪ {∞}`):
`z ↦ (1 - z) ^ (1 / 2 : ℂ)` is holomorphic on `𝔻` with finite angular limit `0` and angular
derivative `∞` at `1`. -/
theorem hasAngularDerivAtPaper_cpow_half_infty :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) (ball (0 : ℂ) 1) ∧
      HasAngularDerivAtPaper (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) 1 0 OnePoint.infty := by
  have hslit : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := fun z hz ↦ by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  refine ⟨((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const hslit, ?_⟩
  have hnorm_eq : ∀ z : ℂ, ‖(1 - z) ^ (1 / 2 : ℂ)‖ = ‖1 - z‖ ^ (1 / 2 : ℝ) := fun z ↦ by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
  refine ⟨?_, ?_⟩
  · rw [hasAngularLimit_coe_iff]
    intro α ρ _ _ _ _
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim0 : Tendsto (fun z : ℂ ↦ ‖1 - z‖) (𝓝[stolzAngle 1 α ρ] 1) (𝓝 0) := by
      have h0 : Tendsto (fun z : ℂ ↦ ‖(1 : ℂ) - z‖) (𝓝 1) (𝓝 ‖(1 : ℂ) - 1‖) :=
        ((continuous_const.sub continuous_id).norm).continuousAt
      rw [sub_self, norm_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hrpow : Tendsto (fun z : ℂ ↦ ‖1 - z‖ ^ (1 / 2 : ℝ))
        (𝓝[stolzAngle 1 α ρ] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))
      have hcomp := hc.tendsto.comp hlim0
      rw [Real.zero_rpow (by norm_num)] at hcomp
      exact hcomp
    refine hrpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    exact (hnorm_eq z).symm
  · intro α ρ _ _ _ _
    have hcomp : Tendsto (fun z : ℂ ↦ (((1 - z) ^ (1 / 2 : ℂ) - 0) / (z - 1)))
        (𝓝[stolzAngle 1 α ρ] 1) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have hsub : Tendsto (fun z : ℂ ↦ ‖1 - z‖) (𝓝[stolzAngle 1 α ρ] 1) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun z : ℂ ↦ ‖(1 : ℂ) - z‖) (𝓝 1) (𝓝 ‖(1 : ℂ) - 1‖) :=
            ((continuous_const.sub continuous_id).norm).continuousAt
          rw [sub_self, norm_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact norm_pos_iff.mpr fun h0 ↦
            (mem_ball_zero_iff.mp hz.1).ne (by rw [← sub_eq_zero.mp h0, norm_one])
      have hsqrt_lim : Tendsto (fun z : ℂ ↦ Real.sqrt ‖1 - z‖)
          (𝓝[stolzAngle 1 α ρ] 1) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have hlim := (tendsto_nhdsWithin_iff.mp hsub).1
        refine ⟨?_, ?_⟩
        · have hs0 : Tendsto (fun z : ℂ ↦ Real.sqrt ‖1 - z‖)
              (𝓝[stolzAngle 1 α ρ] 1) (𝓝 (Real.sqrt 0)) :=
            Real.continuous_sqrt.continuousAt.tendsto.comp hlim
          rwa [Real.sqrt_zero] at hs0
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact Real.sqrt_pos.mpr (norm_pos_iff.mpr fun h0 ↦
            (mem_ball_zero_iff.mp hz.1).ne (by rw [← sub_eq_zero.mp h0, norm_one]))
      have hinv : Tendsto (fun z : ℂ ↦ (Real.sqrt ‖1 - z‖)⁻¹)
          (𝓝[stolzAngle 1 α ρ] 1) atTop :=
        tendsto_inv_nhdsGT_zero.comp hsqrt_lim
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr fun h0 ↦
        (mem_ball_zero_iff.mp hz.1).ne (by rw [← sub_eq_zero.mp h0, norm_one])
      rw [sub_zero, norm_div, hnorm_eq z, norm_sub_rev z 1, Real.sqrt_eq_rpow]
      have hsq : ‖1 - z‖ ^ (1 / 2 : ℝ) * ‖1 - z‖ ^ (1 / 2 : ℝ) = ‖1 - z‖ := by
        rw [← Real.rpow_add hpos]
        norm_num
      field_simp [(Real.rpow_pos_of_pos hpos _).ne', hpos.ne']
      linarith
    have hiff : Tendsto (fun z : ℂ ↦ ((((1 - z) ^ (1 / 2 : ℂ) - 0) / (z - 1) : ℂ) : OnePoint ℂ))
        (𝓝[stolzAngle 1 α ρ] 1) (𝓝 OnePoint.infty) ↔
        Tendsto (fun z ↦ ((1 - z) ^ (1 / 2 : ℂ) - 0) / (z - 1))
          (𝓝[stolzAngle 1 α ρ] 1) (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 OnePoint.infty)) :=
      tendsto_comap_iff.symm
    rw [hiff, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    exact hcomp

end StolzSectors

/-! ### Denjoy–Wolff Points, Hyperbolic Self-Maps, and Wolff's Lemma -/

section HyperbolicMaps

/-- `p ∈ closedBall 0 1` is the Denjoy–Wolff point of `f` if `f^[n] z → p` for all `z ∈ ball 0 1`
(`main.tex:70`). -/
@[expose] def IsDenjoyWolffPoint (f : ℂ → ℂ) (p : ℂ) : Prop :=
  p ∈ closedBall (0 : ℂ) 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ f^[n] z) atTop (𝓝 p)

/-- A holomorphic self-map `f : 𝔻 → 𝔻` with boundary Denjoy–Wolff point `p ∈ ∂𝔻` is hyperbolic
if it has real angular derivative `f'(p) ∈ (0, 1)` (`main.tex:173–175`). -/
@[expose] def IsHyperbolic (f : ℂ → ℂ) (p : ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
    p ∈ Complex.unitCircleSet ∧
    IsDenjoyWolffPoint f p ∧
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ Complex.HasAngularDerivAt f p p (α : ℂ)

/-- The real angular derivative `f'(p)` of `f` at `p`, when it exists. -/
@[expose] noncomputable def boundaryDeriv (f : ℂ → ℂ) (p : ℂ) : ℝ :=
  by
    classical
    exact if h : ∃ α : ℝ, Complex.HasAngularDerivAt f p p (α : ℂ) then h.choose else 0

theorem boundaryDeriv_spec {f : ℂ → ℂ} {p : ℂ}
    (h : ∃ α : ℝ, Complex.HasAngularDerivAt f p p (α : ℂ)) :
    Complex.HasAngularDerivAt f p p (boundaryDeriv f p : ℂ) := by
  classical
  by_cases h' : ∃ α : ℝ, Complex.HasAngularDerivAt f p p (α : ℂ)
  · simp only [boundaryDeriv, h', ↓reduceDIte]
    exact h'.choose_spec
  · exact (h' h).elim

theorem boundaryDeriv_eq {f : ℂ → ℂ} {p : ℂ} {α : ℝ}
    (h : Complex.HasAngularDerivAt f p p (α : ℂ)) :
    boundaryDeriv f p = α := by
  have h1 := boundaryDeriv_spec ⟨α, h⟩
  exact Complex.ofReal_inj.mp (h1.unique_deriv h)

theorem IsHyperbolic.differentiableOn {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf.1

theorem IsHyperbolic.mapsTo {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hf.2.1

theorem IsHyperbolic.denjoyWolff_mem_unitCircleSet {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p) :
    p ∈ Complex.unitCircleSet := hf.2.2.1

theorem IsHyperbolic.isDenjoyWolffPoint {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p) :
    IsDenjoyWolffPoint f p := hf.2.2.2.1

theorem IsHyperbolic.boundaryDeriv_pos {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p) :
    0 < boundaryDeriv f p := by
  rcases hf.2.2.2.2 with ⟨α, hα0, _, hang⟩
  rwa [boundaryDeriv_eq hang]

theorem IsHyperbolic.boundaryDeriv_lt_one {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p) :
    boundaryDeriv f p < 1 := by
  rcases hf.2.2.2.2 with ⟨α, _, hα1, hang⟩
  rwa [boundaryDeriv_eq hang]

theorem IsHyperbolic.hasAngularDerivAt {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p) :
    Complex.HasAngularDerivAt f p p (boundaryDeriv f p : ℂ) := by
  rcases hf.2.2.2.2 with ⟨α, _, _, hang⟩
  exact boundaryDeriv_spec ⟨α, hang⟩

/-- **Julia–Wolff angular derivative at a boundary Denjoy–Wolff point** (`main.tex:171`):
if `f : 𝔻 → 𝔻` is holomorphic with Denjoy–Wolff point `p ∈ ∂𝔻`, then `f` has real angular
derivative `0 < f'(p) ≤ 1` at `p`. -/
theorem hasAngularDerivAt_of_isDenjoyWolffPoint {f : ℂ → ℂ} {p : ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_maps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hp : p ∈ Complex.unitCircleSet) (hdw : IsDenjoyWolffPoint f p) :
    0 < boundaryDeriv f p ∧ boundaryDeriv f p ≤ 1 ∧
      Complex.HasAngularDerivAt f p p (boundaryDeriv f p : ℂ) := by
  have hp1 : ‖p‖ = 1 := Complex.mem_unitCircleSet_iff.mp hp
  have hp_sph : p ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hp1
  have hnot : ¬ Complex.IsEllipticAut f := by
    intro hell
    obtain ⟨_, _, z₀, hz₀, hfz₀⟩ := Complex.isEllipticAut_iff.mp hell
    have hfix : ∀ n : ℕ, f^[n] z₀ = z₀ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hfz₀]
    have hconv_z₀ : Tendsto (fun n : ℕ ↦ f^[n] z₀) atTop (𝓝 z₀) :=
      tendsto_const_nhds.congr fun n ↦ (hfix n).symm
    have hz₀_eq : z₀ = p := tendsto_nhds_unique hconv_z₀ (hdw.2 z₀ hz₀)
    exact (mem_ball_zero_iff.mp hz₀).ne (hz₀_eq ▸ hp1)
  obtain ⟨w, ⟨_, hconv_w, _, hsphere⟩, _⟩ := Complex.denjoy_wolff hf_diff hf_maps hnot
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hwp : w = p := tendsto_nhds_unique (hconv_w.tendsto_at h0_mem) (hdw.2 0 h0_mem)
  rw [hwp] at hsphere
  obtain ⟨_, δ, hδ0, hδ1, hang⟩ := hsphere hp_sph
  rw [boundaryDeriv_eq hang]
  exact ⟨hδ0, hδ1, hang⟩

/-- Characterization of hyperbolic self-maps of `𝔻` (Definition 3.3, `main.tex:173–175`): a
holomorphic self-map `f : 𝔻 → 𝔻` with Denjoy–Wolff point `p ∈ ∂𝔻` is hyperbolic if and only if
`boundaryDeriv f p < 1`. -/
theorem isHyperbolic_iff_boundaryDeriv_lt_one {f : ℂ → ℂ} {p : ℂ} :
    IsHyperbolic f p ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
        MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
        p ∈ Complex.unitCircleSet ∧
        IsDenjoyWolffPoint f p ∧
        boundaryDeriv f p < 1 := by
  constructor
  · intro hf
    exact ⟨hf.differentiableOn, hf.mapsTo, hf.denjoyWolff_mem_unitCircleSet,
      hf.isDenjoyWolffPoint, hf.boundaryDeriv_lt_one⟩
  · rintro ⟨hf_diff, hf_maps, hp, hdw, hlt⟩
    obtain ⟨hpos, _, hang⟩ := hasAngularDerivAt_of_isDenjoyWolffPoint hf_diff hf_maps hp hdw
    exact ⟨hf_diff, hf_maps, hp, hdw, boundaryDeriv f p, hpos, hlt, hang⟩

/-- **Wolff's Lemma** (Lemma 3.4, `main.tex:179–185`, on `Complex.horocycleRegion p η`):
if `f : 𝔻 → 𝔻` is holomorphic with angular derivative `α > 0` at `p`, then
`f (horocycleRegion p η) ⊆ horocycleRegion p (α * η)`. -/
theorem mapsTo_horocycleRegion_of_hasAngularDerivAt {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_maps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {p : ℂ} {α η : ℝ} (hα : 0 < α)
    (hang : Complex.HasAngularDerivAt f p p (α : ℂ)) :
    MapsTo f (Complex.horocycleRegion p η) (Complex.horocycleRegion p (α * η)) := by
  intro z hz
  rcases Complex.mem_horocycleRegion_iff.mp hz with ⟨hz_ball, hhoro⟩
  refine Complex.mem_horocycleRegion_iff.mpr ⟨hf_maps hz_ball, ?_⟩
  have hj := Complex.julia_lemma_of_hasAngularDerivAt hf_diff hf_maps hang z hz_ball
  rw [Complex.norm_real, Real.norm_of_nonneg hα.le] at hj
  exact hj.trans_lt (mul_lt_mul_of_pos_left hhoro hα)

/-- **Wolff's Lemma** (Lemma 3.4, `main.tex:179–185`, on `Complex.horocycleRegion p η`): if
`f : 𝔻 → 𝔻` is holomorphic with Denjoy–Wolff point `p ∈ ∂𝔻`, then
`f (horocycleRegion p η) ⊆ horocycleRegion p (f'(p) * η)`. -/
theorem mapsTo_horocycleRegion_of_isDenjoyWolffPoint {f : ℂ → ℂ} {p : ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_maps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hp : p ∈ Complex.unitCircleSet) (hdw : IsDenjoyWolffPoint f p) (η : ℝ) :
    MapsTo f (Complex.horocycleRegion p η)
      (Complex.horocycleRegion p (boundaryDeriv f p * η)) := by
  obtain ⟨hpos, _, hang⟩ := hasAngularDerivAt_of_isDenjoyWolffPoint hf_diff hf_maps hp hdw
  exact mapsTo_horocycleRegion_of_hasAngularDerivAt hf_diff hf_maps hpos hang

/-- Radial summability for hyperbolic self-maps of `𝔻` (`main.tex:189`): if `f` is hyperbolic
with Denjoy–Wolff point `p ∈ ∂𝔻` and `z ∈ 𝔻`, then `∑' n, (1 - ‖f^[n] z‖)` converges. -/
theorem IsHyperbolic.summable_one_sub_norm_iterate {f : ℂ → ℂ} {p : ℂ}
    (hf : IsHyperbolic f p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ 1 - ‖f^[n] z‖) :=
  Complex.summable_one_sub_norm_iterate_of_hasAngularDerivAt_lt_one
    hf.differentiableOn hf.mapsTo
    (Complex.mem_unitCircleSet_iff.mp hf.denjoyWolff_mem_unitCircleSet)
    hf.boundaryDeriv_pos.le hf.boundaryDeriv_lt_one hf.hasAngularDerivAt hz

/-- Radial summability of the orbit of `0` for hyperbolic self-maps of `𝔻` (`main.tex:189`):
if `f` is hyperbolic with Denjoy–Wolff point `p ∈ ∂𝔻`, then `∑' n, (1 - ‖f^[n] 0‖)` converges. -/
theorem IsHyperbolic.summable_one_sub_norm_iterate_zero {f : ℂ → ℂ} {p : ℂ}
    (hf : IsHyperbolic f p) :
    Summable (fun n : ℕ ↦ 1 - ‖f^[n] 0‖) :=
  hf.summable_one_sub_norm_iterate (mem_ball_self one_pos)

end HyperbolicMaps

/-! ### Non-Tangential Orbit Convergence and Lemma 4.1 -/

section OrbitRates

private lemma cayleyRot_rot_eq {p u : ℂ} (hp0 : p ≠ 0) (hpc : p * starRingEnd ℂ p = 1) :
    Complex.I * (1 + starRingEnd ℂ p * u) / (1 - starRingEnd ℂ p * u) =
      Complex.I * (p + u) / (p - u) := by
  rw [← show p * (1 + starRingEnd ℂ p * u) = p + u by linear_combination u * hpc,
    ← show p * (1 - starRingEnd ℂ p * u) = p - u by linear_combination -u * hpc]
  field_simp [hp0]

/-- Non-tangential orbit convergence (`main.tex:187, 223`): for a hyperbolic holomorphic self-map
`f` of `𝔻` with Denjoy–Wolff point `p ∈ ∂𝔻` and any interior starting point `z ∈ 𝔻`, the orbit
`f^[n] z` stays inside a single Stolz region `Complex.stolzRegion p M` for all `n : ℕ`. -/
theorem iterate_mem_stolzRegion_of_isHyperbolic {f : ℂ → ℂ} {p : ℂ}
    (hf : IsHyperbolic f p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ M : ℝ, 1 < M ∧ ∀ n : ℕ, f^[n] z ∈ Complex.stolzRegion p M := by
  have hp1 : ‖p‖ = 1 := Complex.mem_unitCircleSet_iff.mp hf.denjoyWolff_mem_unitCircleSet
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp1]; exact one_ne_zero)
  have hpc : p * starRingEnd ℂ p = 1 := by rw [mul_comm, Complex.conj_mul', hp1]; norm_num
  set α : ℝ := boundaryDeriv f p
  have hα0 : 0 < α := hf.boundaryDeriv_pos
  have hα1 : α < 1 := hf.boundaryDeriv_lt_one
  have hang : Complex.HasAngularDerivAt f p p (α : ℂ) := hf.hasAngularDerivAt
  let φ : ℂ → ℂ := fun u ↦ Complex.I * (p + u) / (p - u)
  have hrot : ∀ u ∈ ball (0 : ℂ) 1, starRingEnd ℂ p * u ∈ ball (0 : ℂ) 1 := fun u hu ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hp1, one_mul]; exact mem_ball_zero_iff.mp hu
  have hφ_im : ∀ u ∈ ball (0 : ℂ) 1, 0 < (φ u).im := fun u hu ↦ by
    have hm := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (hrot u hu)
    rwa [cayleyRot_rot_eq hp0 hpc] at hm
  have hφ_im_eq : ∀ u ∈ ball (0 : ℂ) 1, (φ u).im = (1 - ‖u‖ ^ 2) / ‖p - u‖ ^ 2 := fun u _ ↦ by
    rw [show φ u = Complex.I * ((p + u) / (p - u)) by dsimp [φ]; ring]
    simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
    congr 1
    have hp2 := Complex.normSq_apply p; rw [Complex.normSq_eq_norm_sq, hp1] at hp2
    have hu2 := Complex.normSq_apply u; rw [Complex.normSq_eq_norm_sq] at hu2
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; nlinarith
  have hφ_dist : ∀ (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1) (v : ℂ) (hv : v ∈ ball (0 : ℂ) 1),
      2 * TauCeti.hyperbolicDist u v =
        dist (⟨φ u, hφ_im u hu⟩ : ℍ) ⟨φ v, hφ_im v hv⟩ := fun u hu v hv ↦ by
    have hconj_eq : TauCeti.hyperbolicDist u v =
        TauCeti.hyperbolicDist (starRingEnd ℂ p * u) (starRingEnd ℂ p * v) := by
      rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def,
        TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def]; congr 1
      have hm : starRingEnd ℂ (starRingEnd ℂ p * v) * (starRingEnd ℂ p * u) =
          starRingEnd ℂ v * u := by
        rw [map_mul, Complex.conj_conj]; linear_combination u * starRingEnd ℂ v * hpc
      rw [hm, norm_div, norm_div, ← mul_sub, norm_mul, Complex.norm_conj, hp1, one_mul]
    have h_uhp : ∀ (w : ℂ) (hw : w ∈ ball 0 1),
        (⟨φ w, hφ_im w hw⟩ : ℍ) = ⟨Complex.I * (1 + starRingEnd ℂ p * w) /
          (1 - starRingEnd ℂ p * w),
          TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (hrot w hw)⟩ := fun w _ ↦
      UpperHalfPlane.ext (cayleyRot_rot_eq hp0 hpc).symm
    have hcayley_inv : ∀ w ∈ ball (0 : ℂ) 1,
        (Complex.I * (1 + w) / (1 - w) - Complex.I) /
          (Complex.I * (1 + w) / (1 - w) + Complex.I) = w := fun w hw ↦ by
      have h1w : (1 : ℂ) - w ≠ 0 := fun h0 ↦
        (mem_ball_zero_iff.mp hw).ne (by rw [← sub_eq_zero.mp h0]; norm_num)
      have hden : Complex.I * (1 + w) / (1 - w) + Complex.I ≠ 0 := fun h0 ↦ by
        have him := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
        change 0 < (Complex.I * (1 + w) / (1 - w)).im at him
        have := congrArg Complex.im h0; simp at this; linarith
      rw [div_eq_iff hden]; field_simp [h1w]; ring
    rw [hconj_eq, Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley,
      h_uhp u hu, h_uhp v hv]
    dsimp only [UpperHalfPlane.coe_mk]
    rw [hcayley_inv _ (hrot u hu), hcayley_inv _ (hrot v hv)]
  have hz_mem : ∀ n : ℕ, f^[n] z ∈ ball (0 : ℂ) 1 := fun n ↦ hf.mapsTo.iterate n hz
  let w : ℕ → ℍ := fun n ↦ ⟨φ (f^[n] z), hφ_im _ (hz_mem n)⟩
  have hy_step : ∀ k : ℕ, (w k).im ≤ α * (w (k + 1)).im := by
    intro k
    change (φ (f^[k] z)).im ≤ α * (φ (f^[k + 1] z)).im
    rw [hφ_im_eq _ (hz_mem k), hφ_im_eq _ (hz_mem (k + 1)), Function.iterate_succ_apply']
    have hj := Complex.julia_lemma_of_hasAngularDerivAt hf.differentiableOn hf.mapsTo hang
      (f^[k] z) (hz_mem k)
    rw [Complex.norm_real, Real.norm_of_nonneg hα0.le] at hj
    have h1k := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hz_mem k))
    have h1k1 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
      (mem_ball_zero_iff.mp (hf.mapsTo (hz_mem k)))
    have hpk : 0 < ‖p - f^[k] z‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦
      (mem_ball_zero_iff.mp (hz_mem k)).ne (by rw [← sub_eq_zero.mp h0, hp1])) 2
    have hpk1 : 0 < ‖p - f (f^[k] z)‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦
      (mem_ball_zero_iff.mp (hf.mapsTo (hz_mem k))).ne (by rw [← sub_eq_zero.mp h0, hp1])) 2
    rw [mul_div_assoc', div_le_div_iff₀ hpk hpk1]
    rw [div_le_iff₀ h1k1] at hj
    have hmul := mul_le_mul_of_nonneg_right hj h1k.le
    have hrhs : α * (‖p - f^[k] z‖ ^ 2 / (1 - ‖f^[k] z‖ ^ 2)) * (1 - ‖f (f^[k] z)‖ ^ 2) *
        (1 - ‖f^[k] z‖ ^ 2) = α * (1 - ‖f (f^[k] z)‖ ^ 2) * ‖p - f^[k] z‖ ^ 2 := by
      field_simp [h1k.ne']
    linarith [hmul, hrhs]
  have hy_le : ∀ k n : ℕ, k ≤ n → (w k).im ≤ α ^ (n - k) * (w n).im := by
    intro k n hkn
    induction n, hkn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Nat.succ_sub hn, pow_succ]
      calc (w k).im
          ≤ α ^ (n - k) * (w n).im := ih
        _ ≤ α ^ (n - k) * (α * (w (n + 1)).im) :=
            mul_le_mul_of_nonneg_left (hy_step n) (pow_nonneg hα0.le _)
        _ = α ^ (n - k) * α * (w (n + 1)).im := by ring
  have hy0_pos : 0 < (w 0).im := (w 0).im_pos
  have hy_ge_w0 : ∀ n : ℕ, (w 0).im ≤ (w n).im := fun n ↦ by
    have h0n := hy_le 0 n (Nat.zero_le n)
    rw [Nat.sub_zero] at h0n
    have hαn : α ^ n ≤ 1 := pow_le_one₀ hα0.le hα1.le
    nlinarith [(w n).im_pos]
  have hone_le_inv_w0 : ∀ n : ℕ, 1 ≤ (1 / (w 0).im) * (w n).im := fun n ↦ by
    rw [one_div, inv_mul_eq_div, one_le_div hy0_pos]
    exact hy_ge_w0 n
  set d₀ : ℝ := dist (w 1) (w 0)
  have hd_le : ∀ k : ℕ, dist (w (k + 1)) (w k) ≤ d₀ := by
    intro k
    have hant := Complex.hyperbolicDist_iterate_antitone hf.differentiableOn hf.mapsTo hz
      (Nat.zero_le k)
    have h0 := hφ_dist (f^[k + 1] z) (hz_mem (k + 1)) (f^[k] z) (hz_mem k)
    have h1 := hφ_dist (f^[1] z) (hz_mem 1) (f^[0] z) (hz_mem 0)
    change dist (w (k + 1)) (w k) ≤ dist (w 1) (w 0)
    linarith
  set K : ℝ := 2 * Real.sinh (d₀ / 2) * Real.exp (d₀ / 2)
  have hK_nn : 0 ≤ K := by
    have hd0_nn : 0 ≤ d₀ := dist_nonneg
    exact mul_nonneg (mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr (by linarith)))
      (Real.exp_pos _).le
  have hre_step : ∀ k : ℕ, |((w (k + 1) : ℂ).re - (w k : ℂ).re)| ≤ K * (w k).im := by
    intro k
    have hre_le : |((w (k + 1) : ℂ).re - (w k : ℂ).re)| ≤ dist (w (k + 1) : ℂ) (w k : ℂ) := by
      rw [Complex.dist_eq, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hsinh := UpperHalfPlane.sinh_half_dist (w (k + 1)) (w k)
    have hdist_eq : dist (w (k + 1) : ℂ) (w k : ℂ) =
        2 * Real.sinh (dist (w (k + 1)) (w k) / 2) * Real.sqrt ((w (k + 1)).im * (w k).im) := by
      rw [hsinh]; field_simp [(Real.sqrt_pos.mpr (mul_pos (w (k + 1)).im_pos (w k).im_pos)).ne']
    have hsinh_le : Real.sinh (dist (w (k + 1)) (w k) / 2) ≤ Real.sinh (d₀ / 2) :=
      Real.sinh_le_sinh.mpr (by linarith [hd_le k])
    have him_log := UpperHalfPlane.dist_log_im_le (w (k + 1)) (w k)
    rw [Real.dist_eq, ← Real.log_div (w (k + 1)).im_pos.ne' (w k).im_pos.ne'] at him_log
    have him_le : (w (k + 1)).im ≤ Real.exp d₀ * (w k).im := by
      have h1 : Real.log ((w (k + 1)).im / (w k).im) ≤ d₀ :=
        (le_abs_self _).trans (him_log.trans (hd_le k))
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos (w (k + 1)).im_pos (w k).im_pos), div_le_iff₀ (w k).im_pos] at h2
      exact h2
    have hsqrt_le : Real.sqrt ((w (k + 1)).im * (w k).im) ≤ Real.exp (d₀ / 2) * (w k).im := by
      calc Real.sqrt ((w (k + 1)).im * (w k).im)
          ≤ Real.sqrt (Real.exp d₀ * (w k).im * (w k).im) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right him_le (w k).im_pos.le)
        _ = Real.sqrt ((Real.exp (d₀ / 2) * (w k).im) ^ 2) := by
            congr 1; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        _ = Real.exp (d₀ / 2) * (w k).im :=
            Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (w k).im_pos.le)
    calc |((w (k + 1) : ℂ).re - (w k : ℂ).re)|
        ≤ 2 * Real.sinh (dist (w (k + 1)) (w k) / 2) * Real.sqrt ((w (k + 1)).im * (w k).im) :=
          hre_le.trans_eq hdist_eq
      _ ≤ 2 * Real.sinh (d₀ / 2) * (Real.exp (d₀ / 2) * (w k).im) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsinh_le zero_le_two) hsqrt_le
            (Real.sqrt_nonneg _) (mul_nonneg zero_le_two
              (Real.sinh_nonneg_iff.mpr (by linarith [dist_nonneg (x := w 1) (y := w 0)])))
      _ = K * (w k).im := by dsimp [K]; ring
  have hre_bound : ∀ n : ℕ, |((w n : ℂ).re)| ≤
      (|((w 0 : ℂ).re)| / (w 0).im + K * α / (1 - α)) * (w n).im := by
    intro n
    have htele : (w n : ℂ).re =
        (w 0 : ℂ).re + ∑ k ∈ Finset.range n, ((w (k + 1) : ℂ).re - (w k : ℂ).re) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele]
    have hsum_le : |∑ k ∈ Finset.range n, ((w (k + 1) : ℂ).re - (w k : ℂ).re)| ≤
        (K * α / (1 - α)) * (w n).im := by
      calc |∑ k ∈ Finset.range n, ((w (k + 1) : ℂ).re - (w k : ℂ).re)|
          ≤ ∑ k ∈ Finset.range n, |((w (k + 1) : ℂ).re - (w k : ℂ).re)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, K * (w k).im :=
            Finset.sum_le_sum fun k _ ↦ hre_step k
        _ ≤ ∑ k ∈ Finset.range n, K * (α ^ (n - k) * (w n).im) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (hy_le k n (Finset.mem_range.mp hk).le) hK_nn
        _ = K * (w n).im * ∑ k ∈ Finset.range n, α ^ (n - k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ K * (w n).im * (α / (1 - α)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK_nn (w n).im_pos.le)
            have hsum_eq : ∑ k ∈ Finset.range n, α ^ (n - k) =
                α * ∑ j ∈ Finset.range n, α ^ j := by
              rw [← Finset.sum_range_reflect (fun k ↦ α ^ (n - k)) n, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hlt := Finset.mem_range.mp hj
              rw [show n - (n - 1 - j) = j + 1 by omega, pow_succ']
            rw [hsum_eq, geom_sum_eq hα1.ne]
            have h1α : 0 < 1 - α := sub_pos.mpr hα1
            have hdiv : (α ^ n - 1) / (α - 1) ≤ 1 / (1 - α) := by
              rw [← neg_div_neg_eq, neg_sub, neg_sub]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hα0.le n]) h1α.le
            calc α * ((α ^ n - 1) / (α - 1))
                ≤ α * (1 / (1 - α)) := mul_le_mul_of_nonneg_left hdiv hα0.le
              _ = α / (1 - α) := by ring
        _ = (K * α / (1 - α)) * (w n).im := by ring
    have hw0_le : |((w 0 : ℂ).re)| ≤ (|((w 0 : ℂ).re)| / (w 0).im) * (w n).im := by
      calc |((w 0 : ℂ).re)|
          = (|((w 0 : ℂ).re)| / (w 0).im) * (w 0).im := by field_simp [hy0_pos.ne']
        _ ≤ (|((w 0 : ℂ).re)| / (w 0).im) * (w n).im :=
            mul_le_mul_of_nonneg_left (hy_ge_w0 n) (div_nonneg (abs_nonneg _) hy0_pos.le)
    calc |(w 0 : ℂ).re + ∑ k ∈ Finset.range n, ((w (k + 1) : ℂ).re - (w k : ℂ).re)|
        ≤ |(w 0 : ℂ).re| + |∑ k ∈ Finset.range n, ((w (k + 1) : ℂ).re - (w k : ℂ).re)| :=
          abs_add_le _ _
      _ ≤ (|((w 0 : ℂ).re)| / (w 0).im) * (w n).im + (K * α / (1 - α)) * (w n).im :=
          add_le_add hw0_le hsum_le
      _ = (|((w 0 : ℂ).re)| / (w 0).im + K * α / (1 - α)) * (w n).im := by ring
  set C₀ : ℝ := (|((w 0 : ℂ).re)| + 1) / (w 0).im + K * α / (1 - α)
  have hC₀_nn : 0 ≤ C₀ := add_nonneg
    (div_nonneg (by positivity) hy0_pos.le)
    (div_nonneg (mul_nonneg hK_nn hα0.le) (sub_pos.mpr hα1).le)
  set M : ℝ := C₀ + 3
  have hM1 : 1 < M := by dsimp [M]; linarith [hC₀_nn]
  refine ⟨M, hM1, fun n ↦ ?_⟩
  refine Complex.mem_stolzRegion_iff.mpr ⟨hz_mem n, ?_⟩
  set u : ℂ := f^[n] z
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp (hz_mem n)
  have h1u : 0 < 1 - ‖u‖ := sub_pos.mpr hu1
  have hpu_ne : p - u ≠ 0 := fun h0 ↦ hu1.ne (by rw [← sub_eq_zero.mp h0, hp1])
  have hwi_eq : (w n : ℂ) + Complex.I = Complex.I * (2 * p) / (p - u) := by
    change φ u + Complex.I = Complex.I * (2 * p) / (p - u)
    dsimp [φ]; field_simp [hpu_ne]; ring
  have hwi_norm : ‖(w n : ℂ) + Complex.I‖ = 2 / ‖p - u‖ := by
    rw [hwi_eq, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_ofNat, hp1, mul_one]
  have hwi_le : ‖(w n : ℂ) + Complex.I‖ ≤ (M - 1) * (w n).im := by
    have htri : ‖(w n : ℂ) + Complex.I‖ ≤ |((w n : ℂ).re)| + |(w n).im| + 1 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im ((w n : ℂ) + Complex.I)
      simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im] at h1
      change ‖(w n : ℂ) + Complex.I‖ ≤ |((w n : ℂ).re)| + |(w n).im + 1| at h1
      have habs : |(w n).im + 1| ≤ |(w n).im| + 1 :=
        (abs_add_le _ _).trans_eq (by rw [abs_one])
      linarith
    have him_abs : |(w n).im| = (w n).im := abs_of_pos (w n).im_pos
    rw [him_abs] at htri
    have h1_le : 1 ≤ (1 / (w 0).im) * (w n).im := hone_le_inv_w0 n
    have hre := hre_bound n
    have hc0_eq : (|((w 0 : ℂ).re)| / (w 0).im + K * α / (1 - α)) * (w n).im +
        (1 / (w 0).im) * (w n).im = C₀ * (w n).im := by
      dsimp [C₀]; ring
    have hwn_pos : 0 < (w n).im := (w n).im_pos
    dsimp [M]; nlinarith
  have him_val : (w n).im = (1 - ‖u‖ ^ 2) / ‖p - u‖ ^ 2 := hφ_im_eq u (hz_mem n)
  rw [hwi_norm, him_val] at hwi_le
  have hmul := (div_le_iff₀ (norm_pos_iff.mpr hpu_ne)).mp hwi_le
  have h1u2_lt : 1 - ‖u‖ ^ 2 < 2 * (1 - ‖u‖) := by nlinarith [norm_nonneg u]
  have hMpos : 0 < M - 1 := by linarith
  have hprod : 2 ≤ (M - 1) * ((2 * (1 - ‖u‖)) / ‖p - u‖ ^ 2) * ‖p - u‖ := by
    refine hmul.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h1u2_lt.le (sq_nonneg _)) hMpos.le
  have hsimp : (M - 1) * ((2 * (1 - ‖u‖)) / ‖p - u‖ ^ 2) * ‖p - u‖ =
      2 * ((M - 1) * (1 - ‖u‖) / ‖p - u‖) := by
    field_simp [norm_pos_iff.mpr hpu_ne]
  rw [hsimp] at hprod
  have hdiv1 : 1 ≤ (M - 1) * (1 - ‖u‖) / ‖p - u‖ := by linarith
  have hle_stolz := (le_div_iff₀ (norm_pos_iff.mpr hpu_ne)).mp hdiv1
  nlinarith

/-- Non-tangential convergence of the orbit of `0` (`main.tex:187, 223`). -/
theorem iterate_zero_mem_stolzRegion_of_isHyperbolic {f : ℂ → ℂ} {p : ℂ}
    (hf : IsHyperbolic f p) :
    ∃ M : ℝ, 1 < M ∧ ∀ n : ℕ, f^[n] 0 ∈ Complex.stolzRegion p M :=
  iterate_mem_stolzRegion_of_isHyperbolic hf (mem_ball_self one_pos)

/-- Non-tangential orbit convergence inside a Stolz sector (`main.tex:187`): for a hyperbolic
holomorphic self-map `f` of `𝔻` with Denjoy–Wolff point `p ∈ ∂𝔻` and any interior point
`z ∈ 𝔻`, the orbit `f^[n] z` eventually lies in a Stolz angle `stolzAngle p α ρ`. -/
theorem eventually_iterate_mem_stolzAngle {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ α ρ : ℝ, 0 < α ∧ α < π / 2 ∧ 0 < ρ ∧ ρ < 2 * Real.cos α ∧
      ∀ᶠ n : ℕ in atTop, f^[n] z ∈ stolzAngle p α ρ := by
  have hp1 : ‖p‖ = 1 := Complex.mem_unitCircleSet_iff.mp hf.denjoyWolff_mem_unitCircleSet
  obtain ⟨M, hM, hstolz⟩ := iterate_mem_stolzRegion_of_isHyperbolic hf hz
  obtain ⟨α, ρ, hα0, hαpi, hρ0, hρcos, hsub⟩ := stolzRegion_inter_ball_subset_stolzAngle hp1 hM
  refine ⟨α, ρ, hα0, hαpi, hρ0, hρcos, ?_⟩
  have hconv : Tendsto (fun n : ℕ ↦ f^[n] z) atTop (𝓝 p) :=
    hf.isDenjoyWolffPoint.2 z hz
  filter_upwards [Metric.tendsto_nhds.mp hconv ρ hρ0] with n hn
  exact hsub ⟨hstolz n, mem_ball.mpr hn⟩

/-- Non-tangential convergence of the orbit of `0` inside a Stolz sector (`main.tex:187, 223`). -/
theorem eventually_iterate_zero_mem_stolzAngle {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p) :
    ∃ α ρ : ℝ, 0 < α ∧ α < π / 2 ∧ 0 < ρ ∧ ρ < 2 * Real.cos α ∧
      ∀ᶠ n : ℕ in atTop, f^[n] 0 ∈ stolzAngle p α ρ :=
  eventually_iterate_mem_stolzAngle hf (mem_ball_self one_pos)

/-- **Lemma 4.1** (`arXiv:2511.20502v2`, Section 4.1, `main.tex:212–234`, with the sharp
range `0 < δ < α`): for a hyperbolic holomorphic self-map `f` of `𝔻` with Denjoy–Wolff point
`p ∈ ∂𝔻`, `α = f'(p) ∈ (0, 1)`, and `0 < δ < α`, there exists `C ≥ 1` such that
`(1 / C) (α - δ)^n ≤ |f^[n] 0 - p| ≤ C α^n` for all sufficiently large `n`. -/
theorem norm_iterate_zero_sub_denjoyWolff_bounds {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδα : δ < boundaryDeriv f p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (1 / C) * (boundaryDeriv f p - δ) ^ n ≤ ‖f^[n] 0 - p‖ ∧
        ‖f^[n] 0 - p‖ ≤ C * (boundaryDeriv f p) ^ n := by
  have hp1 : ‖p‖ = 1 := Complex.mem_unitCircleSet_iff.mp hf.denjoyWolff_mem_unitCircleSet
  set α : ℝ := boundaryDeriv f p
  have hα0 : 0 < α := hf.boundaryDeriv_pos
  have hang : Complex.HasAngularDerivAt f p p (α : ℂ) := hf.hasAngularDerivAt
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hupper : ∀ n : ℕ, ‖f^[n] 0 - p‖ ≤ 2 * α ^ n := by
    intro n
    have hz_mem : f^[n] 0 ∈ ball (0 : ℂ) 1 := hf.mapsTo.iterate n h0_mem
    have hz1 : ‖f^[n] 0‖ < 1 := mem_ball_zero_iff.mp hz_mem
    have h1z : 0 < 1 - ‖f^[n] 0‖ := sub_pos.mpr hz1
    have h1z2 : 0 < 1 - ‖f^[n] 0‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
    have hhoro := Complex.horocycleRatio_iterate_le_of_hasAngularDerivAt
      hf.differentiableOn hf.mapsTo hα0.le hang h0_mem n
    simp only [sub_zero, hp1, one_pow, norm_zero, zero_pow two_ne_zero, div_one, mul_one] at hhoro
    rw [div_le_iff₀ h1z2] at hhoro
    have htri : 1 - ‖f^[n] 0‖ ≤ ‖p - f^[n] 0‖ := by
      have := norm_sub_norm_le p (f^[n] 0); rwa [hp1] at this
    have hpz_pos : 0 < ‖p - f^[n] 0‖ := h1z.trans_le htri
    have hsq : ‖p - f^[n] 0‖ * ‖p - f^[n] 0‖ ≤ ‖p - f^[n] 0‖ * (2 * α ^ n) := by
      have hfac : 1 - ‖f^[n] 0‖ ^ 2 = (1 + ‖f^[n] 0‖) * (1 - ‖f^[n] 0‖) := by ring
      have h1 : ‖p - f^[n] 0‖ ^ 2 ≤ α ^ n * ((1 + ‖f^[n] 0‖) * (1 - ‖f^[n] 0‖)) := by
        linarith [hhoro, hfac]
      have hprod_le : (1 + ‖f^[n] 0‖) * (1 - ‖f^[n] 0‖) ≤ 2 * ‖p - f^[n] 0‖ :=
        mul_le_mul (by linarith) htri h1z.le zero_le_two
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hα0.le n))
      linarith [sq ‖p - f^[n] 0‖]
    have hle := le_of_mul_le_mul_left hsq hpz_pos
    rwa [norm_sub_rev]
  obtain ⟨M, hM, hstolz⟩ := iterate_zero_mem_stolzRegion_of_isHyperbolic hf
  rw [Complex.hasAngularDerivAt_iff, Complex.hasNontangentialLimit_iff] at hang
  have hlim_der : Tendsto (fun z : ℂ ↦ (p - f z) / (p - z))
      (𝓝[Complex.stolzRegion p M] p) (𝓝 (α : ℂ)) := hang.2.2 M hM
  obtain ⟨r, hr0, hr_spec⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim_der δ hδ0))
  have hconv : Tendsto (fun n : ℕ ↦ f^[n] 0) atTop (𝓝 p) :=
    hf.isDenjoyWolffPoint.2 0 h0_mem
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hconv r hr0)
  have hαδ_pos : 0 < α - δ := sub_pos.mpr hδα
  have hstep_low : ∀ n : ℕ, n₀ ≤ n →
      (α - δ) ^ (n - n₀) * ‖f^[n₀] 0 - p‖ ≤ ‖f^[n] 0 - p‖ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Nat.succ_sub hn, pow_succ', mul_assoc, Function.iterate_succ_apply']
      have hdist_r : dist (f^[n] 0) p < r := hn₀ n hn
      have hq := hr_spec hdist_r (hstolz n)
      rw [dist_eq_norm] at hq
      have hnorm_ge : α - δ ≤ ‖(p - f (f^[n] 0)) / (p - f^[n] 0)‖ := by
        have htri : ‖(α : ℂ)‖ - ‖(p - f (f^[n] 0)) / (p - f^[n] 0)‖ ≤
            ‖(p - f (f^[n] 0)) / (p - f^[n] 0) - (α : ℂ)‖ := by
          rw [norm_sub_rev]
          exact norm_sub_norm_le (α : ℂ) ((p - f (f^[n] 0)) / (p - f^[n] 0))
        rw [Complex.norm_real, Real.norm_of_nonneg hα0.le] at htri
        linarith [htri, hq]
      have hpz_ne : p - f^[n] 0 ≠ 0 := fun h0 ↦
        (mem_ball_zero_iff.mp (hf.mapsTo.iterate n h0_mem)).ne (by rw [← sub_eq_zero.mp h0, hp1])
      rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hpz_ne), norm_sub_rev p (f (f^[n] 0)),
        norm_sub_rev p (f^[n] 0)] at hnorm_ge
      exact (mul_le_mul_of_nonneg_left ih hαδ_pos.le).trans hnorm_ge
  have hfn0_pos : 0 < ‖f^[n₀] 0 - p‖ := norm_pos_iff.mpr fun h0 ↦
    (mem_ball_zero_iff.mp (hf.mapsTo.iterate n₀ h0_mem)).ne
      (by rw [sub_eq_zero.mp h0, hp1])
  set C₂ : ℝ := ‖f^[n₀] 0 - p‖ / (α - δ) ^ n₀
  have hC₂_pos : 0 < C₂ := div_pos hfn0_pos (pow_pos hαδ_pos n₀)
  set C : ℝ := max 2 (max (1 / C₂) 1)
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC_inv : 1 / C ≤ C₂ := by
    have hle : 1 / C₂ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hC₂_pos).mp hle
    linarith
  refine ⟨C, hC1, eventually_atTop.mpr ⟨n₀, fun n hn ↦ ⟨?_, ?_⟩⟩⟩
  · have hlow := hstep_low n hn
    have hpow_eq : (α - δ) ^ n = (α - δ) ^ n₀ * (α - δ) ^ (n - n₀) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    calc (1 / C) * (α - δ) ^ n
        ≤ C₂ * (α - δ) ^ n := mul_le_mul_of_nonneg_right hC_inv (pow_nonneg hαδ_pos.le n)
      _ = (α - δ) ^ (n - n₀) * ‖f^[n₀] 0 - p‖ := by
          dsimp [C₂]; rw [hpow_eq]; field_simp [(pow_pos hαδ_pos n₀).ne']
      _ ≤ ‖f^[n] 0 - p‖ := hlow
  · exact (hupper n).trans (mul_le_mul_of_nonneg_right hC2 (pow_nonneg hα0.le n))

end OrbitRates

end Papers.arxiv_2511_20502
