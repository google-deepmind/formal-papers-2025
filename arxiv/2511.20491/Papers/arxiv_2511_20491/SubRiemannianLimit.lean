module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2511_20491.SubRiemannianExp

/-!
# Sub-Riemannian Limit of Exponential Map, Cut Locus, and Spheres (`ε → 0⁺`)

Formalization of Subsections 10.1–10.3 (Propositions 4–7, eqs. (18)–(21),
lines 422–558) of Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg group"*
(`arXiv:2511.20491v1`):

- Both formulations of Proposition 4 (`tendsto_expEpsCircle_riemannianAngle` and
  `tendsto_expEpsCircle_sub_expZeroCircle`) and genuine-carrier counterexample
  `tendsto_expEps_pi_div_four_eq_zero_and_ne_expZero` to a fixed-`ε` reading of the right-hand side
  of Proposition 4 (built on the exact coordinate comparisons and uniform `O(ε²)` error bound
  exported by `SubRiemannianExp`).
- Cut-set family `cutSetFamily` (eqs. (18), (19)), antitonicity
  `cutSetFamily_anti`, strict nesting `cutSetFamily_ssubset`, and pointwise indicator convergence
  `tendsto_indicator_cutSetFamily` (Proposition 5).
- Parameterized spheres `sphereParamEps` and `sphereParamZero` (eqs. (20), (21)),
  compactness `isCompact_sphereParamZero`, pointwise and uniform parameter convergence
  (Proposition 6), Kuratowski set limits as `ε → 0⁺` (`kuratowskiLiminfAtZero`,
  `kuratowskiLimsupAtZero`), Kuratowski lower semicontinuity (Proposition 7), `z`-axis rotational
  invariance `symmRot_image_sphereFamilyParam` (line 528), and full Kuratowski continuity
  `isKuratowskiContinuousAtZero_sphereFamilyParam` resolving the conjecture on line 541.

## Main declarations

- `Papers.«arxiv-2511.20491».tendsto_expEpsCircle_riemannianAngle`,
  `Papers.«arxiv-2511.20491».tendsto_expEpsCircle_sub_expZeroCircle`,
  `Papers.«arxiv-2511.20491».tendsto_expEps_pi_div_four_eq_zero_and_ne_expZero`.
- `Papers.«arxiv-2511.20491».cutSetFamily`, `Papers.«arxiv-2511.20491».cutSetFamily_anti`,
  `Papers.«arxiv-2511.20491».cutSetFamily_ssubset`,
  `Papers.«arxiv-2511.20491».tendsto_indicator_cutSetFamily`.
- `Papers.«arxiv-2511.20491».sphereParamEps`, `Papers.«arxiv-2511.20491».sphereParamZero`,
  `Papers.«arxiv-2511.20491».tendsto_sphereParam_pointwise`,
  `Papers.«arxiv-2511.20491».tendsto_sphereParam_uniform`,
  `Papers.«arxiv-2511.20491».kuratowskiLiminfAtZero`,
  `Papers.«arxiv-2511.20491».kuratowskiLimsupAtZero`,
  `Papers.«arxiv-2511.20491».sphereFamilyParam`,
  `Papers.«arxiv-2511.20491».symmRot_image_sphereFamilyParam`,
  `Papers.«arxiv-2511.20491».isKuratowskiLowerSemicontinuousAtZero_sphereFamilyParam`,
  `Papers.«arxiv-2511.20491».isKuratowskiContinuousAtZero_sphereFamilyParam`.

## Source correspondence

- `riem_heis.tex`, Subsections 10.1–10.3
  (Proposition 4 and eqs. (18)–(21), lines 422–558).

## Formalization notes

- Subsection 10.1, Proposition 4 (line 426): in
  `lim_{ε → 0} Exp_ε(θ, φ, t) = Exp_0(c, ψ, t)|_{c = sin θ / ε, ψ = φ}`, `c = sin θ / ε` depends
  on `ε`. For fixed `θ ∈ (-π/2, π/2)`, `Exp_ε(θ, φ, t) - Exp_0(sin θ / ε, φ, t) → 0`
  (`tendsto_expEpsCircle_sub_expZeroCircle`), whereas for fixed `(c, ψ)` under `θ = arcsin(ε c)`,
  `Exp_ε(arcsin(ε c), ψ, t) → Exp_0(c, ψ, t)` (`tendsto_expEpsCircle_riemannianAngle`). Evaluating
  the right-hand side at fixed `ε = 1 / √2` with `θ = π/4, φ = 0, t = π` gives `(0, 2, π/2) ≠ 0`
  while the left-hand limit is `0` (`tendsto_expEps_pi_div_four_eq_zero_and_ne_expZero`).
-/

public section

open Filter Function Metric Set
open scoped ENNReal Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### 1. Subsection 10.1: Convergence of the Exponential Map (Proposition 4) -/

section ExponentialConvergence

private lemma tendsto_expZero_subRiemannianFreq_of_sin_ne_zero {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (φ t : ℝ) :
    Tendsto (fun ε ↦ expZero (subRiemannianFreq ε θ) φ t) (𝓝[>] 0) (𝓝 0) := by
  have hspos : 0 < |Real.sin θ| := abs_pos.mpr hsin
  have hev_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : ∀ K : ℝ, Tendsto (fun ε : ℝ ↦ K * ε) (𝓝[>] 0) (𝓝 0) := fun K ↦ by
    have h := hid.const_mul K; rwa [mul_zero] at h
  have hx : Tendsto (fun ε ↦ (expZero (subRiemannianFreq ε θ) φ t).1) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hev_pos.mono fun ε hε ↦ ?_) (hlin (2 / |Real.sin θ|)))
    have hc : subRiemannianFreq ε θ ≠ 0 := by
      rw [subRiemannianFreq_def]; exact div_ne_zero hsin hε.ne'
    rw [expZero_of_ne_zero hc φ t, subRiemannianFreq_def]; dsimp only
    rw [Real.norm_eq_abs, div_div_eq_mul_div, abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ hspos]
    have hnum : |Real.sin (φ + Real.sin θ / ε * t) - Real.sin φ| ≤ 2 := by
      linarith [abs_sub (Real.sin (φ + Real.sin θ / ε * t)) (Real.sin φ),
        Real.abs_sin_le_one (φ + Real.sin θ / ε * t), Real.abs_sin_le_one φ]
    calc |Real.sin (φ + Real.sin θ / ε * t) - Real.sin φ| * ε
        ≤ 2 * ε := mul_le_mul_of_nonneg_right hnum hε.le
      _ = 2 / |Real.sin θ| * ε * |Real.sin θ| := by field_simp [hspos.ne']
  have hy : Tendsto (fun ε ↦ (expZero (subRiemannianFreq ε θ) φ t).2.1) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hev_pos.mono fun ε hε ↦ ?_) (hlin (2 / |Real.sin θ|)))
    have hc : subRiemannianFreq ε θ ≠ 0 := by
      rw [subRiemannianFreq_def]; exact div_ne_zero hsin hε.ne'
    rw [expZero_of_ne_zero hc φ t, subRiemannianFreq_def]; dsimp only
    rw [Real.norm_eq_abs, div_div_eq_mul_div, abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ hspos]
    have hnum : |Real.cos φ - Real.cos (φ + Real.sin θ / ε * t)| ≤ 2 := by
      linarith [abs_sub (Real.cos φ) (Real.cos (φ + Real.sin θ / ε * t)),
        Real.abs_cos_le_one φ, Real.abs_cos_le_one (φ + Real.sin θ / ε * t)]
    calc |Real.cos φ - Real.cos (φ + Real.sin θ / ε * t)| * ε
        ≤ 2 * ε := mul_le_mul_of_nonneg_right hnum hε.le
      _ = 2 / |Real.sin θ| * ε * |Real.sin θ| := by field_simp [hspos.ne']
  have hz : Tendsto (fun ε ↦ (expZero (subRiemannianFreq ε θ) φ t).2.2) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun ε : ℝ ↦ (|t| / (2 * |Real.sin θ|)) * ε +
        (1 / (2 * |Real.sin θ| ^ 2)) * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (hid.pow 2).const_mul (1 / (2 * |Real.sin θ| ^ 2))
      rw [zero_pow two_ne_zero, mul_zero] at h2
      have hsum := (hlin (|t| / (2 * |Real.sin θ|))).add h2; rwa [add_zero] at hsum
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hev_pos.mono fun ε hε ↦ ?_) hup)
    have hc : subRiemannianFreq ε θ ≠ 0 := by
      rw [subRiemannianFreq_def]; exact div_ne_zero hsin hε.ne'
    rw [expZero_of_ne_zero hc φ t, subRiemannianFreq_def]; dsimp only
    set τ := Real.sin θ / ε * t
    have hden : 0 < 2 * (Real.sin θ / ε) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have htri : |τ - Real.sin τ| ≤ |Real.sin θ| / ε * |t| + 1 := by
      have hτ_abs : |τ| = |Real.sin θ| / ε * |t| := by
        dsimp [τ]; rw [abs_mul, abs_div, abs_of_pos hε]
      linarith [abs_sub τ (Real.sin τ), hτ_abs, Real.abs_sin_le_one τ]
    have hrhs : ((|t| / (2 * |Real.sin θ|)) * ε + (1 / (2 * |Real.sin θ| ^ 2)) * ε ^ 2) *
        (2 * (Real.sin θ / ε) ^ 2) = |Real.sin θ| / ε * |t| + 1 := by
      rw [div_pow, ← sq_abs (Real.sin θ)]; field_simp [hspos.ne', hε.ne']
    linarith
  exact hx.prodMk_nhds (hy.prodMk_nhds hz)

/-- **Proposition 4 (fixed-frequency `(c, ψ, t)` formulation)** (Proposition 4 as used in
Proposition 7): for fixed `(c, ψ, t) ∈ ℝ³`, `expEps ε (riemannianAngle ε c) ψ t → expZero c ψ t`
as `ε → 0⁺`. -/
theorem tendsto_expEps_riemannianAngle (c ψ t : ℝ) :
    Tendsto (fun ε ↦ expEps ε (riemannianAngle ε c) ψ t) (𝓝[>] 0) (𝓝 (expZero c ψ t)) := by
  have hcos : Tendsto (fun ε : ℝ ↦ Real.cos (riemannianAngle ε c)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.cos (riemannianAngle ε c)) := by
      have hf : (fun ε : ℝ ↦ Real.cos (riemannianAngle ε c)) =
          fun ε : ℝ ↦ Real.cos (Real.arcsin (ε * c)) := funext fun ε ↦ by rw [riemannianAngle_def]
      rw [hf]
      exact Real.continuous_cos.comp
        (Real.continuous_arcsin.comp (continuous_id.mul continuous_const))
    have h0 : Real.cos (riemannianAngle 0 c) = 1 := by simp [riemannianAngle_def]
    exact h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_abs : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε > 0 ∧ |ε * c| ≤ 1 := by
    have hm : 0 < max |c| 1 := lt_max_of_lt_right zero_lt_one
    refine eventually_of_mem (Ioo_mem_nhdsGT (div_pos zero_lt_one hm)) fun ε hε ↦ ⟨hε.1, ?_⟩
    rw [abs_mul, abs_of_pos hε.1]
    linarith [mul_le_mul_of_nonneg_left (le_max_left |c| 1) hε.1.le, (lt_div_iff₀ hm).mp hε.2]
  have hx : Tendsto (fun ε ↦ (expEps ε (riemannianAngle ε c) ψ t).1) (𝓝[>] 0)
      (𝓝 (expZero c ψ t).1) := by
    have hlim : Tendsto (fun ε ↦ Real.cos (riemannianAngle ε c) * (expZero c ψ t).1) (𝓝[>] 0)
        (𝓝 (1 * (expZero c ψ t).1)) := hcos.mul tendsto_const_nhds
    rw [one_mul] at hlim
    refine hlim.congr' (hev_abs.mono fun ε ⟨hε, hc⟩ ↦ ?_); dsimp only
    rw [expEps_fst_eq_cos_mul_expZero hε.ne', subRiemannianFreq_riemannianAngle hε.ne' hc]
  have hy : Tendsto (fun ε ↦ (expEps ε (riemannianAngle ε c) ψ t).2.1) (𝓝[>] 0)
      (𝓝 (expZero c ψ t).2.1) := by
    have hlim : Tendsto (fun ε ↦ Real.cos (riemannianAngle ε c) * (expZero c ψ t).2.1) (𝓝[>] 0)
        (𝓝 (1 * (expZero c ψ t).2.1)) := hcos.mul tendsto_const_nhds
    rw [one_mul] at hlim
    refine hlim.congr' (hev_abs.mono fun ε ⟨hε, hc⟩ ↦ ?_); dsimp only
    rw [expEps_snd_fst_eq_cos_mul_expZero hε.ne', subRiemannianFreq_riemannianAngle hε.ne' hc]
  have hz : Tendsto (fun ε ↦ (expEps ε (riemannianAngle ε c) ψ t).2.2) (𝓝[>] 0)
      (𝓝 (expZero c ψ t).2.2) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hrem : Tendsto (fun ε : ℝ ↦
        (expZero c ψ t).2.2 + (ε / 2) * (t * (ε * c) + ε * Real.sin (t * c))) (𝓝[>] 0)
        (𝓝 ((expZero c ψ t).2.2 + (0 / 2) * (t * (0 * c) + 0 * Real.sin (t * c)))) :=
      tendsto_const_nhds.add ((hid.div_const 2).mul
        ((tendsto_const_nhds.mul (hid.mul tendsto_const_nhds)).add (hid.mul tendsto_const_nhds)))
    simp only [zero_div, zero_mul, mul_zero, add_zero] at hrem
    refine hrem.congr' (hev_abs.mono fun ε ⟨hε, hc⟩ ↦ ?_); dsimp only
    have hmem := abs_le.mp hc
    have hsin : Real.sin (riemannianAngle ε c) = ε * c := by
      rw [riemannianAngle_def, Real.sin_arcsin hmem.1 hmem.2]
    have hdiff := expEps_snd_snd_sub_expZero hε.ne' (riemannianAngle ε c) ψ t
    rw [subRiemannianFreq_riemannianAngle hε.ne' hc, hsin,
      show t * (ε * c) / ε = t * c by field_simp [hε.ne']] at hdiff
    linarith
  exact hx.prodMk_nhds (hy.prodMk_nhds hz)

/-- **Proposition 4 (`AddCircle` fixed-frequency formulation)** (lines 422–428):
for fixed `c ∈ ℝ`, `ψ ∈ ℝ/(2πℤ)`, and `t ∈ ℝ`,
`expEpsCircle ε (riemannianAngle ε c) ψ t → expZeroCircle c ψ t` as `ε → 0⁺`. -/
theorem tendsto_expEpsCircle_riemannianAngle (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (t : ℝ) :
    Tendsto (fun ε ↦ expEpsCircle ε (riemannianAngle ε c) ψ t) (𝓝[>] 0)
      (𝓝 (expZeroCircle c ψ t)) := by
  induction ψ using QuotientAddGroup.induction_on with
  | H x => simpa using tendsto_expEps_riemannianAngle c x t

/-- **Proposition 4 (fixed-angle difference formulation)** (lines 422–447):
for fixed `θ ∈ (-π/2, π/2)`, `φ ∈ ℝ`, and `t ∈ ℝ`,
`expEps ε θ φ t - expZero (subRiemannianFreq ε θ) φ t → 0` as `ε → 0⁺`. -/
theorem tendsto_expEps_sub_expZero {θ : ℝ} (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (φ t : ℝ) :
    Tendsto (fun ε ↦ expEps ε θ φ t - expZero (subRiemannianFreq ε θ) φ t) (𝓝[>] 0) (𝓝 0) := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have hev_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin
  · have hcos1 : Real.cos θ = 1 := by
      nlinarith [show Real.cos θ ^ 2 = 1 by
        linear_combination Real.cos_sq_add_sin_sq θ - hsin0 * Real.sin θ]
    refine tendsto_const_nhds.congr' (hev_pos.mono fun ε hε ↦ ?_)
    symm; ext
    · simp [expEps_fst_eq_cos_mul_expZero hε.ne', hcos1]
    · simp [expEps_snd_fst_eq_cos_mul_expZero hε.ne', hcos1]
    · simpa [hsin0] using expEps_snd_snd_sub_expZero hε.ne' θ φ t
  · have hexp0 := tendsto_expZero_subRiemannianFreq_of_sin_ne_zero hsin φ t
    have hx : Tendsto (fun ε ↦ (expEps ε θ φ t - expZero (subRiemannianFreq ε θ) φ t).1)
        (𝓝[>] 0) (𝓝 0) := by
      have hlim : Tendsto (fun ε ↦ (Real.cos θ - 1) * (expZero (subRiemannianFreq ε θ) φ t).1)
          (𝓝[>] 0) (𝓝 ((Real.cos θ - 1) * 0)) :=
        ((continuous_fst.tendsto (0 : ℝ × ℝ × ℝ)).comp hexp0).const_mul (Real.cos θ - 1)
      rw [mul_zero] at hlim
      refine hlim.congr' (hev_pos.mono fun ε hε ↦ ?_); dsimp only
      rw [Prod.fst_sub, expEps_fst_eq_cos_mul_expZero hε.ne']; ring
    have hy : Tendsto (fun ε ↦ (expEps ε θ φ t - expZero (subRiemannianFreq ε θ) φ t).2.1)
        (𝓝[>] 0) (𝓝 0) := by
      have hlim : Tendsto (fun ε ↦ (Real.cos θ - 1) * (expZero (subRiemannianFreq ε θ) φ t).2.1)
          (𝓝[>] 0) (𝓝 ((Real.cos θ - 1) * 0)) :=
        (((continuous_fst.comp continuous_snd).tendsto (0 : ℝ × ℝ × ℝ)).comp hexp0).const_mul _
      rw [mul_zero] at hlim
      refine hlim.congr' (hev_pos.mono fun ε hε ↦ ?_); dsimp only
      rw [Prod.snd_sub, Prod.fst_sub, expEps_snd_fst_eq_cos_mul_expZero hε.ne']; ring
    have hz : Tendsto (fun ε ↦ (expEps ε θ φ t - expZero (subRiemannianFreq ε θ) φ t).2.2)
        (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hup : Tendsto (fun ε : ℝ ↦ (ε / 2) * (|t| * |Real.sin θ| + ε)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hid.div_const 2).mul ((tendsto_const_nhds (x := |t| * |Real.sin θ|)).add hid)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hev_pos.mono fun ε hε ↦ ?_) hup)
      rw [Prod.snd_sub, Prod.snd_sub, expEps_snd_snd_sub_expZero hε.ne', Real.norm_eq_abs,
        abs_mul, abs_div, abs_of_pos hε, abs_of_pos (zero_lt_two' ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri := abs_add_le (t * Real.sin θ) (ε * Real.sin (t * Real.sin θ / ε))
      rw [abs_mul, abs_mul, abs_of_pos hε] at htri
      linarith [mul_le_of_le_one_right hε.le (Real.abs_sin_le_one (t * Real.sin θ / ε))]
    exact hx.prodMk_nhds (hy.prodMk_nhds hz)

/-- **Proposition 4 (`AddCircle` fixed-angle difference formulation)** (lines 422–428):
for fixed `θ ∈ (-π/2, π/2)`, `φ ∈ ℝ/(2πℤ)`, and `t ∈ ℝ`,
`expEpsCircle ε θ φ t - expZeroCircle (subRiemannianFreq ε θ) φ t → 0` as `ε → 0⁺`. -/
theorem tendsto_expEpsCircle_sub_expZeroCircle {θ : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (φ : AddCircle (2 * Real.pi)) (t : ℝ) :
    Tendsto (fun ε ↦ expEpsCircle ε θ φ t - expZeroCircle (subRiemannianFreq ε θ) φ t)
      (𝓝[>] 0) (𝓝 0) := by
  induction φ using QuotientAddGroup.induction_on with
  | H x => simpa using tendsto_expEps_sub_expZero hθ x t

/-- Counterexample to reading the right-hand side of Proposition 4 (line 426) at a fixed `ε > 0`:
at `θ = π/4 ∈ (-π/2, π/2)`, `φ = 0`, `t = π`, `expEps ε (π/4) 0 π → 0` as `ε → 0⁺`, whereas at
`ε₀ = 1 / √2`, `expZero (subRiemannianFreq (1 / √2) (π/4)) 0 π = (0, 2, π/2) ≠ 0`. -/
theorem tendsto_expEps_pi_div_four_eq_zero_and_ne_expZero :
    Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      Tendsto (fun ε ↦ expEps ε (Real.pi / 4) 0 Real.pi) (𝓝[>] 0) (𝓝 0) ∧
      expZero (subRiemannianFreq (1 / √2) (Real.pi / 4)) 0 Real.pi = (0, 2, Real.pi / 2) ∧
      ((0, 2, Real.pi / 2) : ℝ × ℝ × ℝ) ≠ 0 := by
  have hθ : Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hexp0 := tendsto_expZero_subRiemannianFreq_of_sin_ne_zero hsin_pos.ne' 0 Real.pi
  have hexp_lim : Tendsto (fun ε ↦ expEps ε (Real.pi / 4) 0 Real.pi) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_expEps_sub_expZero hθ 0 Real.pi).add hexp0
  have hfreq1 : subRiemannianFreq (1 / √2) (Real.pi / 4) = 1 := by
    rw [subRiemannianFreq_def, Real.sin_pi_div_four]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    field_simp [h2]; linarith
  have hval : expZero (subRiemannianFreq (1 / √2) (Real.pi / 4)) 0 Real.pi =
      (0, 2, Real.pi / 2) := by
    rw [hfreq1, expZero_of_ne_zero one_ne_zero 0 Real.pi]
    refine Prod.ext (by simp) (Prod.ext (by simp; norm_num) (by simp))
  have hne : ((0, 2, Real.pi / 2) : ℝ × ℝ × ℝ) ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h0; norm_num at h2
  exact ⟨hθ, hexp_lim, hval, hne⟩

end ExponentialConvergence

/-! ### 2. Subsection 10.2: Convergence of the First Caustic and Cut Locus (Proposition 5) -/

section CutSetConvergence

/-- Family of first caustics / cut loci `Cut_ε` for `ε ≥ 0` (eqs. (18), (19)):
`{(0, 0, z) | z ≠ 0}` at `ε = 0` and `{(0, 0, z) | |z| ≥ 2π ε²}` for `ε ≠ 0`. -/
@[nolint defsWithUnderscore]
def cutSetFamily (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  if ε = 0 then {q | q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 ≠ 0}
  else {q | q.1 = 0 ∧ q.2.1 = 0 ∧ 2 * Real.pi * ε ^ 2 ≤ |q.2.2|}

lemma cutSetFamily_def (ε : ℝ) :
    cutSetFamily ε =
      if ε = 0 then {q | q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 ≠ 0}
      else {q | q.1 = 0 ∧ q.2.1 = 0 ∧ 2 * Real.pi * ε ^ 2 ≤ |q.2.2|} := by rfl

@[simp] theorem cutSetFamily_zero : cutSetFamily 0 = {q | q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 ≠ 0} := by
  simp [cutSetFamily_def]

/-- Evaluation of `cutSetFamily ε` for `ε ≠ 0`. -/
theorem cutSetFamily_of_ne_zero {ε : ℝ} (hε : ε ≠ 0) :
    cutSetFamily ε = {q | q.1 = 0 ∧ q.2.1 = 0 ∧ 2 * Real.pi * ε ^ 2 ≤ |q.2.2|} := by
  simp [cutSetFamily_def, hε]

/-- Membership characterization for `cutSetFamily 0`. -/
theorem mem_cutSetFamily_zero_iff {q : ℝ × ℝ × ℝ} :
    q ∈ cutSetFamily 0 ↔ q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 ≠ 0 := by simp [cutSetFamily_zero]

/-- Membership characterization for `cutSetFamily ε` when `ε ≠ 0`. -/
theorem mem_cutSetFamily_of_ne_zero {ε : ℝ} (hε : ε ≠ 0) {q : ℝ × ℝ × ℝ} :
    q ∈ cutSetFamily ε ↔ q.1 = 0 ∧ q.2.1 = 0 ∧ 2 * Real.pi * ε ^ 2 ≤ |q.2.2| := by
  simp [cutSetFamily_of_ne_zero hε]

/-- **Proposition 5(1) (antitonicity)**: if `0 ≤ ε₁ ≤ ε₂`, then
`cutSetFamily ε₂ ⊆ cutSetFamily ε₁`. -/
theorem cutSetFamily_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    cutSetFamily ε₂ ⊆ cutSetFamily ε₁ := by
  rcases h₁₂.eq_or_lt with rfl | hlt
  · exact Subset.rfl
  · have hε₂_pos : 0 < ε₂ := hε₁.trans_lt hlt
    intro q hq
    obtain ⟨hq1, hq2, hqz⟩ := (mem_cutSetFamily_of_ne_zero hε₂_pos.ne').mp hq
    rcases hε₁.eq_or_lt with rfl | hε₁_pos
    · exact mem_cutSetFamily_zero_iff.mpr
        ⟨hq1, hq2, abs_pos.mp (lt_of_lt_of_le (by positivity) hqz)⟩
    · exact (mem_cutSetFamily_of_ne_zero hε₁_pos.ne').mpr ⟨hq1, hq2,
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε₁ h₁₂ 2) (by positivity)).trans hqz⟩

/-- **Proposition 5(1) (strict inclusion)**: if `0 ≤ ε₁ < ε₂`, then
`cutSetFamily ε₂ ⊂ cutSetFamily ε₁`. -/
theorem cutSetFamily_ssubset {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ < ε₂) :
    cutSetFamily ε₂ ⊂ cutSetFamily ε₁ := by
  refine ssubset_iff_subset_ne.mpr ⟨cutSetFamily_anti hε₁ h₁₂.le, fun heq ↦ ?_⟩
  have hε₂_pos : 0 < ε₂ := hε₁.trans_lt h₁₂
  have hsq_lt : ε₁ ^ 2 < ε₂ ^ 2 := pow_lt_pow_left₀ h₁₂ hε₁ two_ne_zero
  let q : ℝ × ℝ × ℝ := (0, 0, Real.pi * (ε₁ ^ 2 + ε₂ ^ 2))
  have hq_pos : 0 < Real.pi * (ε₁ ^ 2 + ε₂ ^ 2) := by positivity
  have hmem₁ : q ∈ cutSetFamily ε₁ := by
    rcases hε₁.eq_or_lt with rfl | hε₁_pos
    · exact mem_cutSetFamily_zero_iff.mpr ⟨rfl, rfl, hq_pos.ne'⟩
    · refine (mem_cutSetFamily_of_ne_zero hε₁_pos.ne').mpr ⟨rfl, rfl, ?_⟩
      dsimp [q]; rw [abs_of_pos hq_pos]; nlinarith [Real.pi_pos]
  have hnmem₂ : q ∉ cutSetFamily ε₂ := by
    rw [mem_cutSetFamily_of_ne_zero hε₂_pos.ne']
    rintro ⟨-, -, hle⟩
    dsimp [q] at hle; rw [abs_of_pos hq_pos] at hle; nlinarith [Real.pi_pos]
  exact hnmem₂ (heq.symm ▸ hmem₁)

/-- **Proposition 5(2)** (lines 472–482 of `riem_heis.tex`): for every `q ∈ ℝ³`, the indicator
function `χ_{Cut_ε}(q)` converges to `χ_{Cut_0}(q)` as `ε → 0⁺`. -/
theorem tendsto_indicator_cutSetFamily (q : ℝ × ℝ × ℝ) :
    Tendsto (fun ε ↦ (cutSetFamily ε).indicator (1 : (ℝ × ℝ × ℝ) → ℝ) q) (𝓝[>] 0)
      (𝓝 ((cutSetFamily 0).indicator (1 : (ℝ × ℝ × ℝ) → ℝ) q)) := by
  by_cases hq0 : q ∈ cutSetFamily 0
  · rw [indicator_of_mem hq0]
    obtain ⟨hq1, hq2, hqz⟩ := mem_cutSetFamily_zero_iff.mp hq0
    have hδ : 0 < √(|q.2.2| / (2 * Real.pi)) :=
      Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hqz) (by positivity))
    refine tendsto_const_nhds.congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_)
    have hsq : ε ^ 2 ≤ |q.2.2| / (2 * Real.pi) := by
      have h1 := pow_le_pow_left₀ hε_pos.le hε_lt.le 2
      rwa [Real.sq_sqrt (div_nonneg (abs_nonneg _) (by positivity))] at h1
    exact (indicator_of_mem ((mem_cutSetFamily_of_ne_zero hε_pos.ne').mpr
      ⟨hq1, hq2, (le_div_iff₀' (by positivity)).mp hsq⟩) _).symm
  · rw [indicator_of_notMem hq0]
    exact tendsto_const_nhds.congr'
      (eventually_of_mem self_mem_nhdsWithin fun ε (hε_pos : 0 < ε) ↦
        (indicator_of_notMem (fun hm ↦ hq0 (cutSetFamily_anti le_rfl hε_pos.le hm)) _).symm)

end CutSetConvergence

/-! ### 3. Subsection 10.3: Sphere Parameterizations, Kuratowski Limits & Propositions 6–7 -/

section SphereConvergenceAndKuratowski

/-- Parameterized Riemannian sphere `S_ε(r)` (eq. (20), line 487 of `riem_heis.tex`). -/
@[nolint defsWithUnderscore]
def sphereParamEps (ε r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : AddCircle (2 * Real.pi),
    r * |Real.sin θ| ≤ 2 * Real.pi * ε ∧ expEpsCircle ε θ φ r = q}

lemma sphereParamEps_def (ε r : ℝ) :
    sphereParamEps ε r =
      {q | ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : AddCircle (2 * Real.pi),
        r * |Real.sin θ| ≤ 2 * Real.pi * ε ∧ expEpsCircle ε θ φ r = q} := by rfl

@[simp] theorem mem_sphereParamEps_iff {ε r : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ sphereParamEps ε r ↔
      ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : AddCircle (2 * Real.pi),
        r * |Real.sin θ| ≤ 2 * Real.pi * ε ∧ expEpsCircle ε θ φ r = q := by rfl

/-- Parameterized sub-Riemannian sphere `S_0(r)` (line 491 of `riem_heis.tex`). -/
@[nolint defsWithUnderscore]
def sphereParamZero (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ c : ℝ, ∃ ψ : AddCircle (2 * Real.pi),
    r * |c| ≤ 2 * Real.pi ∧ expZeroCircle c ψ r = q}

lemma sphereParamZero_def (r : ℝ) :
    sphereParamZero r =
      {q | ∃ c : ℝ, ∃ ψ : AddCircle (2 * Real.pi),
        r * |c| ≤ 2 * Real.pi ∧ expZeroCircle c ψ r = q} := by rfl

@[simp] theorem mem_sphereParamZero_iff {r : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ sphereParamZero r ↔
      ∃ c : ℝ, ∃ ψ : AddCircle (2 * Real.pi),
        r * |c| ≤ 2 * Real.pi ∧ expZeroCircle c ψ r = q := by rfl

/-- Nonemptiness of `sphereParamEps ε r` for `0 ≤ ε`. -/
theorem sphereParamEps_nonempty {ε : ℝ} (hε : 0 ≤ ε) (r : ℝ) :
    (sphereParamEps ε r).Nonempty :=
  ⟨expEpsCircle ε 0 0 r, 0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, 0,
    by simp only [Real.sin_zero, abs_zero, mul_zero]; positivity, rfl⟩

/-- Nonemptiness of `sphereParamZero r` for every `r : ℝ`. -/
theorem sphereParamZero_nonempty (r : ℝ) : (sphereParamZero r).Nonempty :=
  ⟨expZeroCircle 0 0 r, 0, 0, by simp [Real.pi_pos.le], rfl⟩

/-- Change-of-variables identity (eq. (21), line 495 of `riem_heis.tex`): when `0 < r`,
`0 < ε`, and `2π ε ≤ r`, `sphereParamZero r` is parameterized over the same `(θ, φ)` domain as
`sphereParamEps ε r` via `c = subRiemannianFreq ε θ`. -/
theorem sphereParamZero_eq_changeOfVars {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hεr : 2 * Real.pi * ε ≤ r) :
    sphereParamZero r =
      {q | ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : AddCircle (2 * Real.pi),
        r * |Real.sin θ| ≤ 2 * Real.pi * ε ∧
          expZeroCircle (subRiemannianFreq ε θ) φ r = q} := by
  ext q
  constructor
  · rintro ⟨c, ψ, hrc, rfl⟩
    have habs_ec : |ε * c| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε]
      have h1 : r * (ε * |c|) ≤ r * 1 := by
        calc r * (ε * |c|)
            = ε * (r * |c|) := by ring
          _ ≤ ε * (2 * Real.pi) := mul_le_mul_of_nonneg_left hrc hε.le
          _ ≤ r * 1 := by linarith
      exact le_of_mul_le_mul_left h1 hr
    have hmem := abs_le.mp habs_ec
    refine ⟨riemannianAngle ε c, riemannianAngle_mem_Icc ε c, ψ, ?_,
      by rw [subRiemannianFreq_riemannianAngle hε.ne' habs_ec]⟩
    rw [riemannianAngle_def, Real.sin_arcsin hmem.1 hmem.2, abs_mul, abs_of_pos hε]
    linarith [mul_le_mul_of_nonneg_left hrc hε.le]
  · rintro ⟨θ, -, φ, hdom, rfl⟩
    refine ⟨subRiemannianFreq ε θ, φ, ?_, rfl⟩
    rw [subRiemannianFreq_def, abs_div, abs_of_pos hε, mul_div_assoc', div_le_iff₀ hε]
    exact hdom

/-- Compactness of `sphereParamZero r` for `0 ≤ r`. -/
theorem isCompact_sphereParamZero {r : ℝ} (hr : 0 ≤ r) : IsCompact (sphereParamZero r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have h0 : sphereParamZero 0 = {0} := by
      ext q; constructor
      · rintro ⟨c, ψ, -, rfl⟩; simp
      · rintro rfl; exact ⟨0, 0, by simp [Real.pi_pos.le], by simp⟩
    rw [h0]; exact isCompact_singleton
  · let K : Set (ℝ × ℝ) := Icc (-(2 * Real.pi / r)) (2 * Real.pi / r) ×ˢ Icc 0 (2 * Real.pi)
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hcont : Continuous (fun p : ℝ × ℝ ↦ expZero p.1 p.2 r) :=
      contDiff_expZero.continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have heq : sphereParamZero r = (fun p : ℝ × ℝ ↦ expZero p.1 p.2 r) '' K := by
      ext q; constructor
      · rintro ⟨c, ψ, hrc, rfl⟩
        induction ψ using QuotientAddGroup.induction_on with
        | H x =>
          let P := 2 * Real.pi
          have hP : 0 < P := by dsimp [P]; positivity
          let k : ℤ := ⌊x / P⌋
          let φ₀ : ℝ := x - k * P
          have hφ₀_nn : 0 ≤ φ₀ := sub_nonneg.mpr ((le_div_iff₀ hP).mp (Int.floor_le (x / P)))
          have hφ₀_le : φ₀ ≤ P := by
            have hmul := (div_le_iff₀ hP).mp (Int.lt_floor_add_one (x / P)).le
            dsimp [φ₀, k]; linarith
          have hc_mem : c ∈ Icc (-(2 * Real.pi / r)) (2 * Real.pi / r) :=
            abs_le.mp ((le_div_iff₀' hr_pos).mpr hrc)
          refine ⟨(c, φ₀), ⟨hc_mem, ⟨hφ₀_nn, hφ₀_le⟩⟩, ?_⟩
          simp only [expZeroCircle_coe]
          have hper := (periodic_expZero c r).int_mul k φ₀
          have hsum : φ₀ + k * P = x := sub_add_cancel x (k * P)
          dsimp [P] at hsum; rw [hsum] at hper; exact hper.symm
      · rintro ⟨⟨c, φ₀⟩, ⟨hc_mem, _⟩, rfl⟩
        exact ⟨c, (φ₀ : AddCircle (2 * Real.pi)), (le_div_iff₀' hr_pos).mp (abs_le.mpr hc_mem),
          by simp⟩
    rw [heq]; exact hK.image hcont

/-- Deterministic membership of `expEpsCircle ε (riemannianAngle ε c) ψ r` in `sphereParamEps ε r`
whenever `0 ≤ ε`, `r * |c| ≤ 2π`, and `|ε * c| ≤ 1`. -/
theorem expEpsCircle_riemannianAngle_mem_sphereParamEps {ε r c : ℝ} (hε : 0 ≤ ε)
    (hrc : r * |c| ≤ 2 * Real.pi) (hec : |ε * c| ≤ 1) (ψ : AddCircle (2 * Real.pi)) :
    expEpsCircle ε (riemannianAngle ε c) ψ r ∈ sphereParamEps ε r := by
  have hmem := abs_le.mp hec
  refine ⟨riemannianAngle ε c, riemannianAngle_mem_Icc ε c, ψ, ?_, rfl⟩
  rw [riemannianAngle_def, Real.sin_arcsin hmem.1 hmem.2, abs_mul, abs_of_nonneg hε]
  linarith [mul_le_mul_of_nonneg_left hrc hε]

/-- **Proposition 6 (pointwise parameter convergence)** (lines 498–506 of `riem_heis.tex`):
for any `(c, ψ)` with `r * |c| ≤ 2π`, `expEpsCircle ε (riemannianAngle ε c) ψ r` belongs to
`sphereParamEps ε r` for all sufficiently small `ε > 0` and converges to `expZeroCircle c ψ r`
as `ε → 0⁺`. -/
theorem tendsto_sphereParam_pointwise {r c : ℝ} (hrc : r * |c| ≤ 2 * Real.pi)
    (ψ : AddCircle (2 * Real.pi)) :
    (∀ᶠ ε in 𝓝[>] 0, expEpsCircle ε (riemannianAngle ε c) ψ r ∈ sphereParamEps ε r) ∧
      Tendsto (fun ε ↦ expEpsCircle ε (riemannianAngle ε c) ψ r) (𝓝[>] 0)
        (𝓝 (expZeroCircle c ψ r)) := by
  refine ⟨?_, tendsto_expEpsCircle_riemannianAngle c ψ r⟩
  have hm : 0 < max |c| 1 := lt_max_of_lt_right zero_lt_one
  refine eventually_of_mem (Ioo_mem_nhdsGT (div_pos zero_lt_one hm)) fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_
  have hec : |ε * c| ≤ 1 := by
    rw [abs_mul, abs_of_pos hε_pos]
    have hle1 : ε * |c| ≤ ε * max |c| 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) hε_pos.le
    linarith [(lt_div_iff₀ hm).mp hε_lt]
  exact expEpsCircle_riemannianAngle_mem_sphereParamEps hε_pos.le hrc hec ψ

/-- **Proposition 6 (uniform parameter convergence)** (lines 498–506 of `riem_heis.tex`):
for `r > 0`, the parameterization (eq. (20)) of `S_ε(r)` converges uniformly to eq. (21)
of `S_0(r)` over `{(θ, φ) | θ ∈ [-π/2, π/2], r * |sin θ| ≤ 2π ε}` as `ε → 0⁺`. -/
theorem tendsto_sphereParam_uniform {r : ℝ} (hr : 0 < r) :
    ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      r * |Real.sin θ| ≤ 2 * Real.pi * ε → ∀ φ : AddCircle (2 * Real.pi),
        ‖expEpsCircle ε θ φ r - expZeroCircle (subRiemannianFreq ε θ) φ r‖ < δ := by
  intro δ hδ
  let M : ℝ := max ((2 * Real.pi) ^ 2 / r) ((2 * Real.pi + 1) / 2)
  have hM : 0 < M := lt_max_of_lt_right (by positivity)
  have hη : 0 < √(δ / M) := Real.sqrt_pos.mpr (div_pos hδ hM)
  refine eventually_of_mem (Ioo_mem_nhdsGT hη) fun ε ⟨hε_pos, hε_lt⟩ θ hθ hdom φ ↦ ?_
  have hsq : ε ^ 2 < δ / M := by
    have h1 := pow_lt_pow_left₀ hε_lt hε_pos.le two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg hδ.le hM.le)] at h1
  calc ‖expEpsCircle ε θ φ r - expZeroCircle (subRiemannianFreq ε θ) φ r‖
      ≤ M * ε ^ 2 := norm_expEpsCircle_sub_expZeroCircle_le hr hε_pos hθ hdom φ
    _ < M * (δ / M) := mul_lt_mul_of_pos_left hsq hM
    _ = δ := mul_div_cancel₀ δ hM.ne'

section KuratowskiGeneral

variable {X : Type*} [MetricSpace X]

/-- Kuratowski lower limit `liminf_{ε → 0⁺} A_ε` (line 511 of `riem_heis.tex`), guarded with
eventual nonemptiness so that `Metric.infDist q ∅ = 0` cannot introduce spurious points. -/
@[nolint defsWithUnderscore]
def kuratowskiLiminfAtZero (A : ℝ → Set X) : Set X :=
  {q | (∀ᶠ ε in 𝓝[>] 0, (A ε).Nonempty) ∧
    Tendsto (fun ε ↦ Metric.infDist q (A ε)) (𝓝[>] 0) (𝓝 0)}

lemma kuratowskiLiminfAtZero_def (A : ℝ → Set X) :
    kuratowskiLiminfAtZero A =
      {q | (∀ᶠ ε in 𝓝[>] 0, (A ε).Nonempty) ∧
        Tendsto (fun ε ↦ Metric.infDist q (A ε)) (𝓝[>] 0) (𝓝 0)} := by rfl

@[simp] theorem mem_kuratowskiLiminfAtZero_iff {A : ℝ → Set X} {q : X} :
    q ∈ kuratowskiLiminfAtZero A ↔
      (∀ᶠ ε in 𝓝[>] 0, (A ε).Nonempty) ∧
        Tendsto (fun ε ↦ Metric.infDist q (A ε)) (𝓝[>] 0) (𝓝 0) := by rfl

/-- Neighborhood characterization of `kuratowskiLiminfAtZero`: `q ∈ liminf_{ε → 0⁺} A_ε` iff
every open ball around `q` eventually meets `A_ε`. -/
theorem mem_kuratowskiLiminfAtZero_iff_forall_pos {A : ℝ → Set X} {q : X} :
    q ∈ kuratowskiLiminfAtZero A ↔
      ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, ∃ p ∈ A ε, dist q p < δ := by
  rw [mem_kuratowskiLiminfAtZero_iff]
  constructor
  · rintro ⟨hne, htend⟩ δ hδ
    exact (hne.and (htend.eventually (Iio_mem_nhds hδ))).mono fun ε ⟨hAε, hd⟩ ↦
      (Metric.infDist_lt_iff hAε).mp hd
  · intro H
    refine ⟨(H 1 zero_lt_one).mono fun ε ⟨p, hp, _⟩ ↦ ⟨p, hp⟩,
      Metric.tendsto_nhds.mpr fun δ hδ ↦ (H δ hδ).mono fun ε ⟨p, hp, hdist⟩ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_le_dist_of_mem hp).trans_lt hdist

/-- Kuratowski upper limit `limsup_{ε → 0⁺} A_ε` (line 515 of `riem_heis.tex`). -/
@[nolint defsWithUnderscore]
def kuratowskiLimsupAtZero (A : ℝ → Set X) : Set X :=
  {q | ∀ δ > 0, ∃ᶠ ε in 𝓝[>] 0, ∃ p ∈ A ε, dist q p < δ}

lemma kuratowskiLimsupAtZero_def (A : ℝ → Set X) :
    kuratowskiLimsupAtZero A = {q | ∀ δ > 0, ∃ᶠ ε in 𝓝[>] 0, ∃ p ∈ A ε, dist q p < δ} := by rfl

@[simp] theorem mem_kuratowskiLimsupAtZero_iff {A : ℝ → Set X} {q : X} :
    q ∈ kuratowskiLimsupAtZero A ↔
      ∀ δ > 0, ∃ᶠ ε in 𝓝[>] 0, ∃ p ∈ A ε, dist q p < δ := by rfl

/-- Inclusion `kuratowskiLiminfAtZero A ⊆ kuratowskiLimsupAtZero A`. -/
theorem kuratowskiLiminfAtZero_subset_limsup (A : ℝ → Set X) :
    kuratowskiLiminfAtZero A ⊆ kuratowskiLimsupAtZero A := fun _ hq ↦
  mem_kuratowskiLimsupAtZero_iff.mpr fun δ hδ ↦
    (mem_kuratowskiLiminfAtZero_iff_forall_pos.mp hq δ hδ).frequently

/-- Characterization of `kuratowskiLimsupAtZero` via `liminf_{ε → 0⁺} ρ(q, A_ε) = 0` (line 515 of
`riem_heis.tex`) under eventual nonemptiness of `A_ε`. -/
theorem mem_kuratowskiLimsupAtZero_iff_liminf_infDist {A : ℝ → Set X}
    (hne : ∀ᶠ ε in 𝓝[>] 0, (A ε).Nonempty) {q : X} :
    q ∈ kuratowskiLimsupAtZero A ↔
      Filter.liminf (fun ε ↦ ENNReal.ofReal (Metric.infDist q (A ε))) (𝓝[>] 0) = 0 := by
  let f : ℝ → ℝ≥0∞ := fun ε ↦ ENNReal.ofReal (Metric.infDist q (A ε))
  rw [mem_kuratowskiLimsupAtZero_iff]
  constructor
  · intro hfreq
    rw [← nonpos_iff_eq_zero]
    by_contra! hpos
    obtain ⟨δ, -, hδ0, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
    have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp hδ0
    have hev_ge : ∀ᶠ ε in 𝓝[>] 0, ∀ p ∈ A ε, δ ≤ dist q p :=
      (hne.and (eventually_lt_of_lt_liminf hδ_lt)).mono fun ε ⟨_, hlt⟩ p hp ↦
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ_pos.le).mp hlt).le.trans
          (Metric.infDist_le_dist_of_mem hp)
    exact (hfreq δ hδ_pos) (hev_ge.mono fun ε hε ⟨p, hp, hlt⟩ ↦ not_lt_of_ge (hε p hp) hlt)
  · intro hlim δ hδ
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev_le : ∀ᶠ ε in 𝓝[>] 0, ENNReal.ofReal δ ≤ f ε :=
      (hne.and hnot).mono fun ε ⟨hAε, hfar⟩ ↦ ENNReal.ofReal_le_ofReal
        ((Metric.le_infDist hAε).mpr fun p hp ↦ le_of_not_gt fun hlt ↦ hfar ⟨p, hp, hlt⟩)
    have hle : ENNReal.ofReal δ ≤ Filter.liminf f (𝓝[>] 0) :=
      Filter.le_liminf_of_le (by isBoundedDefault) hev_le
    rw [hlim, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle; linarith

/-- Kuratowski lower semicontinuity of a set family `A_ε` at `ε = 0⁺`: `A_0 ⊆ liminf_{ε → 0⁺} A_ε`.
-/
@[nolint defsWithUnderscore]
def IsKuratowskiLowerSemicontinuousAtZero (A : ℝ → Set X) : Prop :=
  A 0 ⊆ kuratowskiLiminfAtZero A

lemma isKuratowskiLowerSemicontinuousAtZero_def (A : ℝ → Set X) :
    IsKuratowskiLowerSemicontinuousAtZero A ↔ A 0 ⊆ kuratowskiLiminfAtZero A := by rfl

/-- Kuratowski upper semicontinuity of a set family `A_ε` at `ε = 0⁺`: `limsup_{ε → 0⁺} A_ε ⊆ A_0`.
-/
@[nolint defsWithUnderscore]
def IsKuratowskiUpperSemicontinuousAtZero (A : ℝ → Set X) : Prop :=
  kuratowskiLimsupAtZero A ⊆ A 0

lemma isKuratowskiUpperSemicontinuousAtZero_def (A : ℝ → Set X) :
    IsKuratowskiUpperSemicontinuousAtZero A ↔ kuratowskiLimsupAtZero A ⊆ A 0 := by rfl

/-- Kuratowski continuity of a set family `A_ε` at `ε = 0⁺` (line 517 of `riem_heis.tex`). -/
@[nolint defsWithUnderscore]
def IsKuratowskiContinuousAtZero (A : ℝ → Set X) : Prop :=
  IsKuratowskiLowerSemicontinuousAtZero A ∧ IsKuratowskiUpperSemicontinuousAtZero A

lemma isKuratowskiContinuousAtZero_def (A : ℝ → Set X) :
    IsKuratowskiContinuousAtZero A ↔
      IsKuratowskiLowerSemicontinuousAtZero A ∧ IsKuratowskiUpperSemicontinuousAtZero A := by rfl

/-- Under Kuratowski continuity at `0⁺`, both Kuratowski limits coincide with `A 0`. -/
theorem IsKuratowskiContinuousAtZero.liminf_eq_and_limsup_eq {A : ℝ → Set X}
    (h : IsKuratowskiContinuousAtZero A) :
    kuratowskiLiminfAtZero A = A 0 ∧ kuratowskiLimsupAtZero A = A 0 := by
  obtain ⟨hlow, hup⟩ := h
  have hsub := kuratowskiLiminfAtZero_subset_limsup A
  exact ⟨Subset.antisymm (hsub.trans hup) hlow, Subset.antisymm hup (hlow.trans hsub)⟩

end KuratowskiGeneral

/-- Unified family of parameterized spheres `S_ε(r)` (`ε ≥ 0`) at radius `r`. -/
@[nolint defsWithUnderscore]
def sphereFamilyParam (r ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  if ε = 0 then sphereParamZero r else sphereParamEps ε r

lemma sphereFamilyParam_def (r ε : ℝ) :
    sphereFamilyParam r ε = if ε = 0 then sphereParamZero r else sphereParamEps ε r := by rfl

@[simp] theorem sphereFamilyParam_zero (r : ℝ) :
    sphereFamilyParam r 0 = sphereParamZero r := by simp [sphereFamilyParam_def]

/-- Evaluation of `sphereFamilyParam r ε` for `ε ≠ 0`. -/
theorem sphereFamilyParam_of_ne_zero (r : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    sphereFamilyParam r ε = sphereParamEps ε r := by simp [sphereFamilyParam_def, hε]

private lemma symmRot_mem_sphereFamilyParam (r ε α : ℝ) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ sphereFamilyParam r ε) : Heisenberg.symmRot α q ∈ sphereFamilyParam r ε := by
  rcases eq_or_ne ε 0 with rfl | hε
  · obtain ⟨c, ψ, hrc, rfl⟩ := (sphereFamilyParam_zero r ▸ hq : q ∈ sphereParamZero r)
    exact sphereFamilyParam_zero r ▸
      ⟨c, ψ + (α : AddCircle (2 * Real.pi)), hrc, expZeroCircle_add_angle c ψ α r⟩
  · obtain ⟨θ, hθ, φ, hdom, rfl⟩ :=
      (sphereFamilyParam_of_ne_zero r hε ▸ hq : q ∈ sphereParamEps ε r)
    exact sphereFamilyParam_of_ne_zero r hε ▸
      ⟨θ, hθ, φ + (α : AddCircle (2 * Real.pi)), hdom, expEpsCircle_add_angle ε θ φ α r⟩

/-- Spheres `S_ε(r)` (`ε ≥ 0`) are surfaces of revolution around the `z`-axis (line 528 of
`riem_heis.tex`): `Heisenberg.symmRot α '' sphereFamilyParam r ε = sphereFamilyParam r ε`. -/
theorem symmRot_image_sphereFamilyParam (r ε α : ℝ) :
    Heisenberg.symmRot α '' sphereFamilyParam r ε = sphereFamilyParam r ε :=
  Subset.antisymm (image_subset_iff.mpr fun _ hq ↦ symmRot_mem_sphereFamilyParam r ε α hq)
    fun q hq ↦ ⟨Heisenberg.symmRot (-α) q, symmRot_mem_sphereFamilyParam r ε (-α) hq,
      Heisenberg.symmRot_symmRot_neg α q⟩

/-- **Proposition 7** (lines 519–524 of `riem_heis.tex`): for every `r > 0`, the sphere family
`sphereFamilyParam r` is Kuratowski lower semicontinuous as `ε → 0⁺`. -/
theorem isKuratowskiLowerSemicontinuousAtZero_sphereFamilyParam {r : ℝ} (hr : 0 < r) :
    IsKuratowskiLowerSemicontinuousAtZero (sphereFamilyParam r) := by
  rw [isKuratowskiLowerSemicontinuousAtZero_def, sphereFamilyParam_zero]
  intro q hq
  rw [mem_kuratowskiLiminfAtZero_iff_forall_pos]
  intro δ hδ
  have hunif := tendsto_sphereParam_uniform hr δ hδ
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ 2 * Real.pi * ε ≤ r :=
    eventually_of_mem (Ioo_mem_nhdsGT (div_pos hr (by positivity))) fun ε ⟨h1, h2⟩ ↦
      ⟨h1, (le_div_iff₀' (by positivity)).mp h2.le⟩
  refine (hsmall.and hunif).mono fun ε ⟨⟨hε_pos, hεr⟩, hbound⟩ ↦ ?_
  have hq' : q ∈ {p | ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : AddCircle (2 * Real.pi),
      r * |Real.sin θ| ≤ 2 * Real.pi * ε ∧ expZeroCircle (subRiemannianFreq ε θ) φ r = p} := by
    rwa [← sphereParamZero_eq_changeOfVars hr hε_pos hεr]
  obtain ⟨θ, hθ, φ, hdom, rfl⟩ := hq'
  rw [sphereFamilyParam_of_ne_zero r hε_pos.ne']
  refine ⟨expEpsCircle ε θ φ r, ⟨θ, hθ, φ, hdom, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hbound θ hθ hdom φ

/-- Kuratowski upper semicontinuity of `sphereFamilyParam r` as `ε → 0⁺` for every `r > 0`. -/
theorem isKuratowskiUpperSemicontinuousAtZero_sphereFamilyParam {r : ℝ} (hr : 0 < r) :
    IsKuratowskiUpperSemicontinuousAtZero (sphereFamilyParam r) := by
  rw [isKuratowskiUpperSemicontinuousAtZero_def, sphereFamilyParam_zero]
  have hclosed : IsClosed (sphereParamZero r) := (isCompact_sphereParamZero hr.le).isClosed
  intro q hq
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  have hfreq := mem_kuratowskiLimsupAtZero_iff.mp hq (δ / 2) (half_pos hδ)
  have hunif := tendsto_sphereParam_uniform hr (δ / 2) (half_pos hδ)
  have hpos_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨p, hp_mem, hqp⟩, hε_pos, hbound⟩ := (hfreq.and_eventually (hpos_ev.and hunif)).exists
  rw [sphereFamilyParam_of_ne_zero r hε_pos.ne', mem_sphereParamEps_iff] at hp_mem
  obtain ⟨θ, hθ, φ, hdom, rfl⟩ := hp_mem
  let p₀ := expZeroCircle (subRiemannianFreq ε θ) φ r
  have hp₀_mem : p₀ ∈ sphereParamZero r := by
    refine ⟨subRiemannianFreq ε θ, φ, ?_, rfl⟩
    rw [subRiemannianFreq_def, abs_div, abs_of_pos hε_pos, mul_div_assoc', div_le_iff₀ hε_pos]
    exact hdom
  have hpp₀ : dist (expEpsCircle ε θ φ r) p₀ < δ / 2 := by
    rw [dist_eq_norm]; exact hbound θ hθ hdom φ
  exact ⟨p₀, hp₀_mem, (dist_triangle q _ p₀).trans_lt (by linarith)⟩

/-- **Full Kuratowski continuity of the sphere family** (resolving the conjecture on line 541 of
`riem_heis.tex`): for every `r > 0`, `sphereFamilyParam r` is Kuratowski continuous at `ε = 0⁺`. -/
theorem isKuratowskiContinuousAtZero_sphereFamilyParam {r : ℝ} (hr : 0 < r) :
    IsKuratowskiContinuousAtZero (sphereFamilyParam r) :=
  ⟨isKuratowskiLowerSemicontinuousAtZero_sphereFamilyParam hr,
    isKuratowskiUpperSemicontinuousAtZero_sphereFamilyParam hr⟩

end SphereConvergenceAndKuratowski

end Papers.arxiv_2511_20491
