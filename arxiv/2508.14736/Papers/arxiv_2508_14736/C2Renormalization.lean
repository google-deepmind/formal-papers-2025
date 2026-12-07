module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14736.C1Renormalization

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nonlinear Modulus Renormalization for $C^2$ Free Boundary Regularity

This module formalizes the uniform-in-normalization $\mathrm{o}(t)$ slope modulus, dyadic initial
zoom scale, nonlinear $C^2$ renormalization sequence, and dyadic-to-pointwise quadratic decay
bridge for the Section 5 $C^2$ proposition of *Borderline regularity in singular free boundary
problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.14736».c2SlopeModulus`,
  `Papers.«arxiv-2508.14736».isModulusOfContinuity_c2SlopeModulus`,
  `Papers.«arxiv-2508.14736».div_sq_mul_le_c2SlopeModulus`,
  `Papers.«arxiv-2508.14736».exists_pow_half_c2SlopeModulus_le`: uniform-in-normalization
  $\mathrm{o}(t)$ slope modulus dominating $(2^{-1} / K)^2 \sigma(K t)$ across all
  $K \ge \sqrt{M / \delta}$, together with existence of a dyadic zoom scale $r_0 = 2^{-k_0}$ where
  the slope modulus falls below $\delta$.
* `Papers.«arxiv-2508.14736».c2RenormProd`, `Papers.«arxiv-2508.14736».c2RenormFactors`,
  `Papers.«arxiv-2508.14736».c2RenormProd_smallness`,
  `Papers.«arxiv-2508.14736».tendsto_c2RenormProd_zero`: zoomed $C^2$ renormalization product and
  factor sequences at scale $r_0 = 2^{-k_0}$, preserving step-$k$ smallness and converging to `0`.
* `Papers.«arxiv-2508.14736».c2Modulus`,
  `Papers.«arxiv-2508.14736».isModulusOfContinuity_c2Modulus`,
  `Papers.«arxiv-2508.14736».norm_le_sq_mul_c2Modulus_of_dyadic`: continuous $C^2$ modulus of
  continuity associated to `c2RenormProd` and the dyadic-to-ball quadratic decay bridge.

## Source correspondence

Corresponds to Section 5 of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
* Section 5 $C^2$ proposition for $\sigma(t) = \mathrm{o}(t)$ (lines 755--769):
  `c2SlopeModulus`, `isModulusOfContinuity_c2SlopeModulus`, `div_sq_mul_le_c2SlopeModulus`,
  `exists_pow_half_c2SlopeModulus_le`, `c2RenormFactors`, `c2RenormProd`, `c2Modulus`,
  `c2RenormProd_smallness`, `tendsto_c2RenormProd_zero`, `norm_le_sq_mul_c2Modulus_of_dyadic`.

## Formalization notes

* **Section 5 $C^2$ proposition (`ASTU4-FINAL.tex`, `arXiv:2508.14736v1`, lines 755--769)**:
  Setting $f(t) = t^{-2} 2^2 \sigma(2^{-2} t)$ directly from $\sigma(t) = \mathrm{o}(t)$ neither
  makes $\sigma(t) / t$ nondecreasing nor guarantees $f(1) \le \delta$ uniformly at unit scale
  after solution normalization. Passing to the monotone-ratio supremum majorant in
  `c2SlopeModulus` (taking the supremum over $0 < \tau \le K t$ and $K \ge \sqrt{M / \delta}$) and
  zooming in to an initial dyadic scale $r_0 = 2^{-k_0}$ satisfying
  `c2SlopeModulus δ M σ (2⁻¹ ^ k₀) ≤ δ` (`exists_pow_half_c2SlopeModulus_le`) ensures that the
  step-$k$ smallness bound $\le \delta$ persists across the entire renormalization iteration
  (`c2RenormProd_smallness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter Metric Set Topology

/-! ### Nonlinear Renormalization for $C^2$ Regularity ($\mathrm{o}(t)$ Potentials) -/

section C2Renormalization

private def monotoneRatio (σ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then sSup ((fun τ ↦ if τ ≤ 0 then 0 else σ τ / τ) '' Icc 0 s) else 0

private lemma monotoneRatio_of_nonneg {σ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    monotoneRatio σ s = sSup ((fun τ ↦ if τ ≤ 0 then 0 else σ τ / τ) '' Icc 0 s) := by
  dsimp only [monotoneRatio]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

private lemma monotoneRatio_props {M : ℝ} (hM : 0 < M) {σ : ℝ → ℝ}
    (hσ : IsModulusOfContinuity σ) (hσ_bd : ∀ t ≥ 0, σ t ≤ M)
    (hσ_lo : Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0)) :
    IsModulusOfContinuity (monotoneRatio σ) ∧
      ∃ Q : ℝ, 0 ≤ Q ∧ (∀ s ≥ 0, monotoneRatio σ s ≤ Q) ∧
        ∀ t > 0, σ t / t ≤ monotoneRatio σ t := by
  let q : ℝ → ℝ := fun τ ↦ if τ ≤ 0 then 0 else σ τ / τ
  have hq0 : q 0 = 0 := by simp [q]
  have hq_cont : ContinuousOn q (Ici 0) := fun τ hτ ↦ by
    rcases eq_or_lt_of_le (mem_Ici.1 hτ) with rfl | hpos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hev := hσ_lo.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun x hx hx_dist ↦ ?_⟩
      change 0 ≤ x at hx
      rw [hq0, Real.dist_eq, sub_zero]
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [q, hε]
      · have hball' : dist (σ x / x) 0 < ε := hball hx_dist hx_pos
        rw [Real.dist_eq, sub_zero] at hball'
        simpa [q, not_le.2 hx_pos] using hball'
    · have hcont_div := (hσ.continuousOn τ (mem_Ici.2 hpos.le)).div continuousWithinAt_id hpos.ne'
      have hev : (fun x : ℝ ↦ σ x / x) =ᶠ[𝓝[Ici 0] τ] q :=
        nhdsWithin_le_nhds ((eventually_gt_nhds hpos).mono fun x hx ↦ by simp [q, not_le.2 hx])
      exact hcont_div.congr_of_eventuallyEq hev.symm (by simp [q, not_le.2 hpos])
  obtain ⟨s₀, hs₀, hs₀_bd⟩ : ∃ s₀ > 0, ∀ x ∈ Ioo (0 : ℝ) s₀, σ x / x ≤ 1 := by
    have hev := hσ_lo.eventually (gt_mem_nhds zero_lt_one)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨s₀, hs₀, hball⟩ := hev
    refine ⟨s₀, hs₀, fun x hx ↦ (hball ?_ hx.1).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2
  let Q : ℝ := max 1 (M / s₀)
  have hQ0 : 0 ≤ Q := le_trans zero_le_one (le_max_left 1 (M / s₀))
  have hq_bdd : ∀ τ ≥ 0, q τ ≤ Q := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ with rfl | hpos
    · simp [q, hQ0]
    · simp only [q, not_le.2 hpos, ite_false]
      rcases lt_or_ge τ s₀ with hlt | hge
      · exact (hs₀_bd τ ⟨hpos, hlt⟩).trans (le_max_left _ _)
      · exact (div_le_div₀ hM.le (hσ_bd τ hpos.le) hs₀ hge).trans (le_max_right _ _)
  have hS_ne : ∀ s ≥ 0, (q '' Icc 0 s).Nonempty := fun s hs ↦ ⟨q 0, 0, ⟨le_rfl, hs⟩, rfl⟩
  have hS_bdd : ∀ s ≥ 0, BddAbove (q '' Icc 0 s) :=
    fun s _ ↦ ⟨Q, by rintro _ ⟨τ, hτ, rfl⟩; exact hq_bdd τ hτ.1⟩
  have hmod : IsModulusOfContinuity (monotoneRatio σ) := by
    rw [isModulusOfContinuity_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
      rintro ⟨s₀', hs₀'⟩ ε hε
      change s₀' ∈ Ici 0 at hs₀'
      obtain ⟨δ', hδ', huc'⟩ := Metric.uniformContinuousOn_iff.1
        (isCompact_Icc.uniformContinuousOn_of_continuous
          (hq_cont.mono fun x (hx : x ∈ Icc 0 (s₀' + 1)) ↦ mem_Ici.2 hx.1))
        (ε / 2) (half_pos hε)
      refine ⟨min 1 δ', lt_min one_pos hδ', fun ⟨s, hs⟩ hdist ↦ ?_⟩
      change s ∈ Ici 0 at hs
      have hds : dist s s₀' < min 1 δ' := by simpa [Subtype.dist_eq] using hdist
      have hs_le_add : s ≤ s₀' + 1 :=
        by linarith [(abs_lt.1 ((Real.dist_eq s s₀') ▸ hds.trans_le (min_le_left _ _))).2]
      have h_close : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s₀' + 1 → dist a b < δ' →
          monotoneRatio σ b - monotoneRatio σ a ≤ ε / 2 := by
        intro a b ha hab hb_top hab_dist
        rw [monotoneRatio_of_nonneg (ha.trans hab), monotoneRatio_of_nonneg ha]
        change sSup (q '' Icc 0 b) - sSup (q '' Icc 0 a) ≤ ε / 2
        refine sub_le_iff_le_add.2 (csSup_le (hS_ne b (ha.trans hab)) ?_)
        rintro _ ⟨τ, hτ, rfl⟩
        let τ' : ℝ := min τ a
        have hτ'_mem : τ' ∈ Icc 0 a := ⟨le_min hτ.1 ha, min_le_right _ _⟩
        have hτ_dist : dist τ τ' < δ' := by
          rcases le_or_gt τ a with hle | hgt
          · rw [show τ' = τ from min_eq_left hle, dist_self]; exact hδ'
          · rw [show τ' = a from min_eq_right hgt.le, Real.dist_eq,
              abs_of_nonneg (sub_nonneg.2 hgt.le)]
            have habs : b - a < δ' := by
              rw [dist_comm] at hab_dist
              simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)] using hab_dist
            linarith [hτ.2]
        have hq_diff := huc' τ ⟨hτ.1, hτ.2.trans hb_top⟩ τ'
          ⟨hτ'_mem.1, hτ'_mem.2.trans (hab.trans hb_top)⟩ hτ_dist
        rw [Real.dist_eq] at hq_diff
        have hq_le : q τ < q τ' + ε / 2 := by linarith [(abs_lt.1 hq_diff).2]
        linarith [le_csSup (hS_bdd a ha) ⟨τ', hτ'_mem, rfl⟩]
      change dist (monotoneRatio σ s) (monotoneRatio σ s₀') < ε
      rw [Real.dist_eq]
      rcases le_or_gt s₀' s with hle | hgt
      · have h0 : monotoneRatio σ s₀' ≤ monotoneRatio σ s := by
          rw [monotoneRatio_of_nonneg hs₀', monotoneRatio_of_nonneg hs]
          exact csSup_le_csSup (hS_bdd s hs) (hS_ne s₀' hs₀')
            (Set.image_mono (Icc_subset_Icc_right hle))
        have h1 := h_close s₀' s hs₀' hle hs_le_add
          (by simpa [dist_comm] using hds.trans_le (min_le_right _ _))
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      · have h0 : monotoneRatio σ s ≤ monotoneRatio σ s₀' := by
          rw [monotoneRatio_of_nonneg hs, monotoneRatio_of_nonneg hs₀']
          exact csSup_le_csSup (hS_bdd s₀' hs₀') (hS_ne s hs)
            (Set.image_mono (Icc_subset_Icc_right hgt.le))
        have h1 := h_close s s₀' hs hgt.le (by linarith) (hds.trans_le (min_le_right _ _))
        exact abs_lt.2 ⟨by linarith, by linarith⟩
    · intro s₁ hs₁ s₂ hs₂ hle
      change monotoneRatio σ s₁ ≤ monotoneRatio σ s₂
      rw [monotoneRatio_of_nonneg hs₁, monotoneRatio_of_nonneg hs₂]
      exact csSup_le_csSup (hS_bdd s₂ hs₂) (hS_ne s₁ hs₁)
        (Set.image_mono (Icc_subset_Icc_right hle))
    · rw [monotoneRatio_of_nonneg le_rfl, Icc_self, Set.image_singleton, csSup_singleton]
      simp
  refine ⟨hmod, Q, hQ0, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · rw [monotoneRatio_of_nonneg hs]
    exact csSup_le (hS_ne s hs) (by rintro _ ⟨τ, hτ, rfl⟩; exact hq_bdd τ hτ.1)
  · rw [monotoneRatio_of_nonneg ht.le]
    have hqt : q t = σ t / t := by simp [q, not_le.2 ht]
    exact hqt ▸ le_csSup (hS_bdd t ht.le) ⟨t, ⟨ht.le, le_rfl⟩, rfl⟩

/-- Uniform-in-normalization $\mathrm{o}(t)$ slope modulus for $C^2$ free-boundary
renormalization:
`c2SlopeModulus δ M σ t = sup_{K ≥ √(M / δ)} (4 * K)⁻¹ * sup_{0 < τ ≤ K t} σ τ / τ` for `t ≥ 0`
(and `0` for `t < 0`). -/
def c2SlopeModulus (δ M : ℝ) (σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then
    sSup ((fun K : ℝ ↦ (4 * K)⁻¹ *
      sSup ((fun τ : ℝ ↦ if τ ≤ 0 then 0 else σ τ / τ) '' Icc 0 (K * t))) '' Ici √(M / δ))
  else 0

/-- Definitional unfolding of `c2SlopeModulus`. -/
theorem c2SlopeModulus_def (δ M : ℝ) (σ : ℝ → ℝ) (t : ℝ) :
    c2SlopeModulus δ M σ t =
      if 0 ≤ t then
        sSup ((fun K : ℝ ↦ (4 * K)⁻¹ *
          sSup ((fun τ : ℝ ↦ if τ ≤ 0 then 0 else σ τ / τ) '' Icc 0 (K * t))) '' Ici √(M / δ))
      else 0 := by rfl

private lemma c2SlopeModulus_eq_monotoneRatio (δ M : ℝ) (hδ : 0 < δ) (hM : 0 < M)
    (σ : ℝ → ℝ) :
    c2SlopeModulus δ M σ = fun t : ℝ ↦ if 0 ≤ t then
      sSup ((fun K : ℝ ↦ (4 * K)⁻¹ * monotoneRatio σ (K * t)) '' Ici √(M / δ)) else 0 := by
  ext t; rw [c2SlopeModulus_def]
  split_ifs with ht
  · have hK₀ : 0 < √(M / δ) := Real.sqrt_pos.2 (div_pos hM hδ)
    refine congrArg sSup (Set.image_congr fun K hK ↦ ?_)
    rw [monotoneRatio_of_nonneg (mul_nonneg (hK₀.trans_le hK).le ht)]
  · rfl

/-- `c2SlopeModulus δ M σ` is a modulus of continuity whenever `0 < δ`, `0 < M`, `σ` is a
modulus of continuity bounded by `M` on `[0, ∞)`, and `σ(t) / t → 0` as `t → 0⁺`. -/
theorem isModulusOfContinuity_c2SlopeModulus {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ) (hσ_bd : ∀ t ≥ 0, σ t ≤ M)
    (hσ_lo : Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0)) :
    IsModulusOfContinuity (c2SlopeModulus δ M σ) := by
  rw [c2SlopeModulus_eq_monotoneRatio δ M hδ hM σ]
  obtain ⟨hmr, Q, _, hmr_bd, _⟩ := monotoneRatio_props hM hσ hσ_bd hσ_lo
  have hK₀ : 0 < √(M / δ) := Real.sqrt_pos.2 (div_pos hM hδ)
  refine isModulusOfContinuity_uniformWeightSup hK₀ (w := fun K ↦ (4 * K)⁻¹)
    ((continuousOn_const.mul continuousOn_id).inv₀ fun K hK ↦
      (mul_pos zero_lt_four (hK₀.trans_le hK)).ne')
    (fun K hK ↦ by have hKp : 0 < K := hK₀.trans_le hK; positivity) ?_ hmr hmr_bd
  intro ε hε
  refine ⟨max √(M / δ) ((Q + 1) / (4 * ε) + 1), le_max_left _ _, fun K hK ↦ ?_⟩
  have hK_gt : (Q + 1) / (4 * ε) < K := by
    linarith [le_max_right √(M / δ) ((Q + 1) / (4 * ε) + 1)]
  have hK_pos : 0 < K := lt_of_le_of_lt (by positivity) hK_gt
  rw [inv_mul_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ (by positivity)).1 hK_gt]

/-- Pointwise domination for `c2SlopeModulus`: for every `K ≥ √(M / δ)` and `t ≥ 0`,
`(2⁻¹ / K) ^ 2 * σ (K * t) ≤ min (δ / 4) (t * c2SlopeModulus δ M σ t)`. -/
theorem div_sq_mul_le_c2SlopeModulus {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ) (hσ_bd : ∀ t ≥ 0, σ t ≤ M)
    (hσ_lo : Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0))
    {K t : ℝ} (hK : √(M / δ) ≤ K) (ht : 0 ≤ t) :
    (2⁻¹ / K) ^ 2 * σ (K * t) ≤ min (δ / 4) (t * c2SlopeModulus δ M σ t) := by
  have hK₀ : 0 < √(M / δ) := Real.sqrt_pos.2 (div_pos hM hδ)
  have hK_pos : 0 < K := hK₀.trans_le hK
  refine le_min ((div_sq_mul_le_c1UniformPotential hδ hM hσ_bd hK ht).trans
    (c1UniformPotential_le hδ hM hσ_bd t)) ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hσ.map_zero]
  · obtain ⟨hmr, Q, _, hmr_bd, hmr_ge⟩ := monotoneRatio_props hM hσ hσ_bd hσ_lo
    have hBdd :
        BddAbove ((fun K' : ℝ ↦ (4 * K')⁻¹ * monotoneRatio σ (K' * t)) '' Ici √(M / δ)) :=
      ⟨(4 * √(M / δ))⁻¹ * Q, by
        rintro _ ⟨K', hK', rfl⟩
        have hK'_pos : 0 < K' := hK₀.trans_le hK'
        exact mul_le_mul (inv_anti₀ (by positivity) (by gcongr; exact hK'))
          (hmr_bd (K' * t) (mul_nonneg hK'_pos.le ht_pos.le))
          (hmr.nonneg (mul_nonneg hK'_pos.le ht_pos.le)) (by positivity)⟩
    have hsup_ge : (4 * K)⁻¹ * monotoneRatio σ (K * t) ≤ c2SlopeModulus δ M σ t := by
      rw [c2SlopeModulus_eq_monotoneRatio δ M hδ hM σ]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact le_csSup hBdd ⟨K, hK, rfl⟩
    calc (2⁻¹ / K) ^ 2 * σ (K * t)
        = t * ((4 * K)⁻¹ * (σ (K * t) / (K * t))) := by field_simp; ring
      _ ≤ t * ((4 * K)⁻¹ * monotoneRatio σ (K * t)) := by
          gcongr; exact hmr_ge _ (mul_pos hK_pos ht_pos)
      _ ≤ t * c2SlopeModulus δ M σ t := by gcongr

/-- Existence of a dyadic zoom scale `r₀ = (2⁻¹) ^ k₀` (depending only on `δ`, `M`, `σ`) at
which `c2SlopeModulus δ M σ ((2⁻¹) ^ k₀) ≤ δ`. -/
theorem exists_pow_half_c2SlopeModulus_le {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {σ : ℝ → ℝ} (hσ : IsModulusOfContinuity σ) (hσ_bd : ∀ t ≥ 0, σ t ≤ M)
    (hσ_lo : Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0)) :
    ∃ k₀ : ℕ, c2SlopeModulus δ M σ ((2⁻¹ : ℝ) ^ k₀) ≤ δ := by
  have hm := isModulusOfContinuity_c2SlopeModulus hδ hM hσ hσ_bd hσ_lo
  have hlim : Tendsto (fun k : ℕ ↦ c2SlopeModulus δ M σ ((2⁻¹ : ℝ) ^ k)) atTop (𝓝 0) :=
    hm.tendsto_zero_nhdsGT.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
        (Filter.Eventually.of_forall fun k ↦ mem_Ioi.2 (by positivity)))
  obtain ⟨k₀, hk₀⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  exact ⟨k₀, hk₀.le⟩

/-- Zoomed $C^2$ renormalization product `a_k` at scale `r₀ = (2⁻¹) ^ k₀`. -/
def c2RenormProd (δ : ℝ) (m : ℝ → ℝ) (k₀ : ℕ) : ℕ → ℝ :=
  renormProd 1 2 δ (fun s ↦ (2⁻¹ : ℝ) ^ k₀ * m ((2⁻¹ : ℝ) ^ k₀ * s))

/-- Definitional unfolding of `c2RenormProd`. -/
theorem c2RenormProd_def (δ : ℝ) (m : ℝ → ℝ) (k₀ : ℕ) :
    c2RenormProd δ m k₀ =
      renormProd 1 2 δ (fun s ↦ (2⁻¹ : ℝ) ^ k₀ * m ((2⁻¹ : ℝ) ^ k₀ * s)) := by rfl

/-- Zoomed $C^2$ step-`k` renormalization factor `μ_k ∈ [1 / 2, 1]` at scale `r₀ = (2⁻¹) ^ k₀`. -/
def c2RenormFactors (δ : ℝ) (m : ℝ → ℝ) (k₀ : ℕ) (k : ℕ) : ℝ :=
  renormFactors 1 2 δ (fun s ↦ (2⁻¹ : ℝ) ^ k₀ * m ((2⁻¹ : ℝ) ^ k₀ * s)) k

/-- Definitional unfolding of `c2RenormFactors`. -/
theorem c2RenormFactors_def (δ : ℝ) (m : ℝ → ℝ) (k₀ k : ℕ) :
    c2RenormFactors δ m k₀ k =
      renormFactors 1 2 δ (fun s ↦ (2⁻¹ : ℝ) ^ k₀ * m ((2⁻¹ : ℝ) ^ k₀ * s)) k := by rfl

private lemma zoomedSlope_isModulusOfContinuity {δ : ℝ} {m : ℝ → ℝ} (hm : IsModulusOfContinuity m)
    (k₀ : ℕ) (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ) :
    IsModulusOfContinuity (fun s ↦ (2⁻¹ : ℝ) ^ k₀ * m ((2⁻¹ : ℝ) ^ k₀ * s)) ∧
      (2⁻¹ : ℝ) ^ k₀ * m ((2⁻¹ : ℝ) ^ k₀ * 1) ≤ δ :=
  ⟨(hm.comp (isModulusOfContinuity_id.const_mul (by positivity))).const_mul (by positivity), by
    rw [mul_one]
    exact (mul_le_of_le_one_left (hm.nonneg (by positivity))
      (pow_le_one₀ (by positivity) (by norm_num))).trans hm_le⟩

/-- Initial value `c2RenormProd δ m k₀ 0 = 1`. -/
@[simp]
theorem c2RenormProd_zero (δ : ℝ) (m : ℝ → ℝ) (k₀ : ℕ) :
    c2RenormProd δ m k₀ 0 = 1 := by
  rw [c2RenormProd_def, renormProd_zero]

/-- Step recursion
`c2RenormProd δ m k₀ (k + 1) = c2RenormProd δ m k₀ k * c2RenormFactors δ m k₀ k`. -/
theorem c2RenormProd_succ (δ : ℝ) (m : ℝ → ℝ) (k₀ k : ℕ) :
    c2RenormProd δ m k₀ (k + 1) = c2RenormProd δ m k₀ k * c2RenormFactors δ m k₀ k := by
  rw [c2RenormProd_def, renormProd_succ, ← renormFactors_def, ← c2RenormFactors_def]

/-- Finite-product representation `c2RenormProd δ m k₀ k = ∏ i < k, c2RenormFactors δ m k₀ i`. -/
theorem c2RenormProd_eq_prod (δ : ℝ) (m : ℝ → ℝ) (k₀ k : ℕ) :
    c2RenormProd δ m k₀ k = ∏ i ∈ Finset.range k, c2RenormFactors δ m k₀ i := by
  induction k with
  | zero => simp
  | succ k ih => rw [c2RenormProd_succ, Finset.prod_range_succ, ih]

/-- Each zoomed $C^2$ renormalization factor lies in `[1 / 2, 1]`. -/
theorem c2RenormFactors_mem_Icc {δ : ℝ} {m : ℝ → ℝ} (hm : IsModulusOfContinuity m)
    {k₀ : ℕ} (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ) (k : ℕ) :
    1 / 2 ≤ c2RenormFactors δ m k₀ k ∧ c2RenormFactors δ m k₀ k ≤ 1 := by
  obtain ⟨hM, hM1⟩ := zoomedSlope_isModulusOfContinuity hm k₀ hm_le
  rw [c2RenormFactors_def, renormFactors_def]
  exact (renorm_step_props 1 2 hM k (renormProd_ind 1 2 hM hM1 k).1
    (renormProd_ind 1 2 hM hM1 k).2.2).1

/-- Each cumulative product `c2RenormProd δ m k₀ k` is strictly positive. -/
theorem c2RenormProd_pos {δ : ℝ} {m : ℝ → ℝ} (hm : IsModulusOfContinuity m)
    {k₀ : ℕ} (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ) (k : ℕ) : 0 < c2RenormProd δ m k₀ k := by
  obtain ⟨hM, hM1⟩ := zoomedSlope_isModulusOfContinuity hm k₀ hm_le
  rw [c2RenormProd_def]
  exact (renormProd_ind 1 2 hM hM1 k).1

/-- Each cumulative product `c2RenormProd δ m k₀ k` is nonnegative. -/
theorem c2RenormProd_nonneg {δ : ℝ} {m : ℝ → ℝ} (hm : IsModulusOfContinuity m)
    {k₀ : ℕ} (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ) (k : ℕ) : 0 ≤ c2RenormProd δ m k₀ k :=
  (c2RenormProd_pos hm hm_le k).le

/-- Each cumulative product `c2RenormProd δ m k₀ k` is at most `1`. -/
theorem c2RenormProd_le_one {δ : ℝ} {m : ℝ → ℝ} (hm : IsModulusOfContinuity m)
    {k₀ : ℕ} (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ) (k : ℕ) : c2RenormProd δ m k₀ k ≤ 1 := by
  obtain ⟨hM, hM1⟩ := zoomedSlope_isModulusOfContinuity hm k₀ hm_le
  rw [c2RenormProd_def]
  exact (renormProd_ind 1 2 hM hM1 k).2.1

/-- The cumulative product sequence `c2RenormProd δ m k₀` is antitone. -/
theorem antitone_c2RenormProd {δ : ℝ} {m : ℝ → ℝ} (hm : IsModulusOfContinuity m)
    {k₀ : ℕ} (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ) : Antitone (c2RenormProd δ m k₀) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [c2RenormProd_succ]
    exact mul_le_of_le_one_right (c2RenormProd_nonneg hm hm_le k)
      (c2RenormFactors_mem_Icc hm hm_le k).2

/-- At every step `k`, the $C^2$-rescaled $\mathrm{o}(t)$ potential bound at `1` stays below `δ`:
`((2 : ℝ) ^ k / a_k) ^ 2 * (r₀ * (a_k * 2⁻¹ ^ (2 * k)) * m (r₀ * a_k * 2⁻¹ ^ (2 * k))) ≤ δ`. -/
theorem c2RenormProd_smallness {δ : ℝ} {m : ℝ → ℝ} (hm : IsModulusOfContinuity m)
    {k₀ : ℕ} (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ) (k : ℕ) :
    ((2 : ℝ) ^ k / c2RenormProd δ m k₀ k) ^ 2 *
        ((2⁻¹ : ℝ) ^ k₀ * (c2RenormProd δ m k₀ k * (2⁻¹ : ℝ) ^ (2 * k)) *
          m ((2⁻¹ : ℝ) ^ k₀ * c2RenormProd δ m k₀ k * (2⁻¹ : ℝ) ^ (2 * k))) ≤ δ := by
  obtain ⟨hM, hM1⟩ := zoomedSlope_isModulusOfContinuity hm k₀ hm_le
  have hsmall := (renormProd_ind 1 2 hM hM1 k).2.2
  rw [← c2RenormProd_def] at hsmall
  have ha_ne : c2RenormProd δ m k₀ k ≠ 0 := (c2RenormProd_pos hm hm_le k).ne'
  have h2pow : ((2 : ℝ) ^ k) ^ 2 * (2⁻¹ : ℝ) ^ (2 * k) = 1 := by
    rw [← pow_mul, mul_comm k 2, ← mul_pow]; norm_num
  have hrew : ((2 : ℝ) ^ k / c2RenormProd δ m k₀ k) ^ 2 *
      ((2⁻¹ : ℝ) ^ k₀ * (c2RenormProd δ m k₀ k * (2⁻¹ : ℝ) ^ (2 * k)) *
        m ((2⁻¹ : ℝ) ^ k₀ * c2RenormProd δ m k₀ k * (2⁻¹ : ℝ) ^ (2 * k))) =
      (c2RenormProd δ m k₀ k)⁻¹ ^ 1 *
        ((2⁻¹ : ℝ) ^ k₀ *
          m ((2⁻¹ : ℝ) ^ k₀ * (c2RenormProd δ m k₀ k * (2⁻¹ : ℝ) ^ (2 * k)))) := by
    calc ((2 : ℝ) ^ k / c2RenormProd δ m k₀ k) ^ 2 *
          ((2⁻¹ : ℝ) ^ k₀ * (c2RenormProd δ m k₀ k * (2⁻¹ : ℝ) ^ (2 * k)) *
            m ((2⁻¹ : ℝ) ^ k₀ * c2RenormProd δ m k₀ k * (2⁻¹ : ℝ) ^ (2 * k)))
        = (((2 : ℝ) ^ k) ^ 2 * (2⁻¹ : ℝ) ^ (2 * k)) * (c2RenormProd δ m k₀ k)⁻¹ *
            ((2⁻¹ : ℝ) ^ k₀ *
              m ((2⁻¹ : ℝ) ^ k₀ * (c2RenormProd δ m k₀ k * (2⁻¹ : ℝ) ^ (2 * k)))) := by
          rw [div_pow, mul_assoc ((2⁻¹ : ℝ) ^ k₀)]; field_simp
      _ = _ := by rw [h2pow, one_mul, pow_one]
  rw [hrew]; exact hsmall

/-- Convergence to zero of the $C^2$ renormalization product sequence `c2RenormProd δ m k₀`. -/
theorem tendsto_c2RenormProd_zero {δ : ℝ} (hδ : 0 < δ) {m : ℝ → ℝ} (hm : IsModulusOfContinuity m)
    {k₀ : ℕ} (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ) :
    Tendsto (c2RenormProd δ m k₀) atTop (𝓝 0) := by
  obtain ⟨hM, hM1⟩ := zoomedSlope_isModulusOfContinuity hm k₀ hm_le
  rw [c2RenormProd_def]
  exact tendsto_renormProd_zero 1 2 (by norm_num) hδ hM hM1

/-- Continuous $C^2$ modulus of continuity associated to `c2RenormProd δ m k₀`. -/
def c2Modulus (δ : ℝ) (m : ℝ → ℝ) (k₀ : ℕ) (ρ : ℝ) : ℝ :=
  4 * (2 : ℝ) ^ (2 * k₀) * dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ρ)

/-- Definitional unfolding of `c2Modulus`. -/
theorem c2Modulus_def (δ : ℝ) (m : ℝ → ℝ) (k₀ : ℕ) (ρ : ℝ) :
    c2Modulus δ m k₀ ρ =
      4 * (2 : ℝ) ^ (2 * k₀) * dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ρ) := by rfl

/-- `c2Modulus δ m k₀` is a modulus of continuity whenever `0 < δ`, `IsModulusOfContinuity m`,
and `m (2⁻¹ ^ k₀) ≤ δ`. -/
theorem isModulusOfContinuity_c2Modulus {δ : ℝ} (hδ : 0 < δ) {m : ℝ → ℝ}
    (hm : IsModulusOfContinuity m) {k₀ : ℕ} (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ) :
    IsModulusOfContinuity (c2Modulus δ m k₀) := by
  rw [show c2Modulus δ m k₀ = fun ρ ↦
      4 * (2 : ℝ) ^ (2 * k₀) * dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ρ)
    from funext (c2Modulus_def δ m k₀)]
  have hdy := isModulusOfContinuity_dyadicModulus (antitone_c2RenormProd hm hm_le)
    (c2RenormProd_nonneg hm hm_le) (tendsto_c2RenormProd_zero hδ hm hm_le)
  exact (hdy.comp (isModulusOfContinuity_id.const_mul (by positivity))).const_mul (by positivity)

/-- Dyadic-to-pointwise $C^2$ bridge: if `|v x| ≤ 1` on `‖x‖ ≤ 1 / 2` and
`|v x| ≤ 2⁻¹ ^ k₀ * 2⁻¹ ^ (2 * k) * c2RenormProd δ m k₀ k` on `‖x‖ ≤ 2⁻¹ ^ (k₀ + k)`, then for
every `x` with `‖x‖ ≤ 1 / 2`, `|v x| ≤ ‖x‖ ^ 2 * c2Modulus δ m k₀ ‖x‖`. -/
theorem norm_le_sq_mul_c2Modulus_of_dyadic {E : Type*} [NormedAddCommGroup E]
    {v : E → ℝ} {δ : ℝ} {m : ℝ → ℝ} (hm : IsModulusOfContinuity m) {k₀ : ℕ}
    (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ)
    (hv_bd : ∀ x : E, ‖x‖ ≤ 1 / 2 → |v x| ≤ 1)
    (hv : ∀ k : ℕ, ∀ x : E, ‖x‖ ≤ (2⁻¹ : ℝ) ^ (k₀ + k) →
      |v x| ≤ (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * k) * c2RenormProd δ m k₀ k)
    {x : E} (hx : ‖x‖ ≤ 1 / 2) : |v x| ≤ ‖x‖ ^ 2 * c2Modulus δ m k₀ ‖x‖ := by
  have h_anti := antitone_c2RenormProd hm hm_le
  have h0 := c2RenormProd_nonneg hm hm_le
  rcases eq_or_ne x 0 with rfl | hx0
  · have hv0_bound : ∀ k : ℕ, |v 0| ≤ (2⁻¹ : ℝ) ^ (2 * k) := fun k ↦ by
      have h1 : (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * k) * c2RenormProd δ m k₀ k ≤
          1 * (2⁻¹ : ℝ) ^ (2 * k) * 1 :=
        mul_le_mul (mul_le_mul (pow_le_one₀ (by positivity) (by norm_num)) le_rfl (by positivity)
          zero_le_one) (c2RenormProd_le_one hm hm_le k) (h0 k) (by positivity)
      linarith [hv k 0 (by simp)]
    have hv0 : v 0 = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (abs_pos.2 hne) (show (2⁻¹ : ℝ) < 1 by norm_num)
      linarith [hv0_bound k, pow_le_pow_of_le_one (by positivity) (by norm_num : (2⁻¹ : ℝ) ≤ 1)
        (show k ≤ 2 * k by omega)]
    simp [hv0]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [c2Modulus_def]
    have h1_cancel : (2 : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ k₀ = 1 := by rw [← mul_pow]; norm_num
    rcases lt_or_ge ((2⁻¹ : ℝ) ^ (k₀ + 1)) ‖x‖ with hlarge | hsmall
    · have hhalf_lt : (2⁻¹ : ℝ) ^ (0 + 1) < (2 : ℝ) ^ k₀ * ‖x‖ := by
        have hpow : (2⁻¹ : ℝ) ^ (0 + 1) = (2 : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (k₀ + 1) := by
          calc (2⁻¹ : ℝ) ^ (0 + 1) = 2⁻¹ := by norm_num
            _ = (2 : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ k₀ * 2⁻¹ := by rw [h1_cancel, one_mul]
            _ = (2 : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (k₀ + 1) := by rw [pow_succ]; ring
        rw [hpow]; exact mul_lt_mul_of_pos_left hlarge (by positivity)
      have hmod_ge : 1 ≤ dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ‖x‖) := by
        simpa [c2RenormProd_zero] using le_dyadicModulus_of_pow_lt h_anti h0 0 hhalf_lt
      have h1_lt : 1 < 2 ^ (k₀ + 1) * ‖x‖ := by
        calc (1 : ℝ) = (2 : ℝ) ^ (k₀ + 1) * (2⁻¹ : ℝ) ^ (k₀ + 1) := by rw [← mul_pow]; norm_num
          _ < (2 : ℝ) ^ (k₀ + 1) * ‖x‖ := mul_lt_mul_of_pos_left hlarge (by positivity)
      have hsq_le : 1 ≤ 4 * (2 : ℝ) ^ (2 * k₀) * ‖x‖ ^ 2 := by
        calc (1 : ℝ) = (1 : ℝ) ^ 2 := (one_pow 2).symm
          _ ≤ ((2 : ℝ) ^ (k₀ + 1) * ‖x‖) ^ 2 := pow_le_pow_left₀ zero_le_one h1_lt.le 2
          _ = 4 * (2 : ℝ) ^ (2 * k₀) * ‖x‖ ^ 2 := by
            rw [mul_pow, pow_succ (2 : ℝ) k₀, mul_pow, ← pow_mul, mul_comm k₀ 2]; ring
      calc |v x| ≤ 1 := hv_bd x hx
        _ ≤ 4 * (2 : ℝ) ^ (2 * k₀) * ‖x‖ ^ 2 * 1 := by linarith
        _ ≤ 4 * (2 : ℝ) ^ (2 * k₀) * ‖x‖ ^ 2 *
              dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ‖x‖) := by gcongr
        _ = ‖x‖ ^ 2 * (4 * (2 : ℝ) ^ (2 * k₀) *
              dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ‖x‖)) := by ring
    · let y : ℝ := (2 : ℝ) ^ k₀ * ‖x‖
      have hy_le : y ≤ 1 / 2 := by
        calc y ≤ (2 : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (k₀ + 1) :=
              mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = (2 : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ k₀ * 2⁻¹ := by rw [pow_succ]; ring
          _ = 1 / 2 := by rw [h1_cancel, one_mul, one_div]
      obtain ⟨k, hk_lt, hk_le⟩ := exists_dyadic_lt_le (r := (2⁻¹ : ℝ)) (by norm_num)
        (mul_pos (by positivity) hxpos) (hy_le.trans (by norm_num))
      have hx_le : ‖x‖ ≤ (2⁻¹ : ℝ) ^ (k₀ + k) := by
        calc ‖x‖ = (2⁻¹ : ℝ) ^ k₀ * y := by dsimp [y]; rw [← mul_assoc, ← mul_pow]; norm_num
          _ ≤ (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ k := mul_le_mul_of_nonneg_left hk_le (by positivity)
          _ = (2⁻¹ : ℝ) ^ (k₀ + k) := (pow_add _ _ _).symm
      have hpow_le : (2⁻¹ : ℝ) ^ k ≤ 2 * ((2 : ℝ) ^ k₀ * ‖x‖) := by
        have h2 : (2⁻¹ : ℝ) ^ k = 2 * (2⁻¹ : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        linarith [hk_lt]
      have hpow2_le : (2⁻¹ : ℝ) ^ (2 * k) ≤ 4 * (2 : ℝ) ^ (2 * k₀) * ‖x‖ ^ 2 := by
        calc (2⁻¹ : ℝ) ^ (2 * k) = ((2⁻¹ : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2]
          _ ≤ (2 * ((2 : ℝ) ^ k₀ * ‖x‖)) ^ 2 := pow_le_pow_left₀ (by positivity) hpow_le 2
          _ = 4 * (2 : ℝ) ^ (2 * k₀) * ‖x‖ ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm k₀ 2]; ring
      calc |v x| ≤ (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * k) * c2RenormProd δ m k₀ k := hv k x hx_le
        _ ≤ 1 * (4 * (2 : ℝ) ^ (2 * k₀) * ‖x‖ ^ 2) *
              dyadicModulus (c2RenormProd δ m k₀) y :=
          mul_le_mul (mul_le_mul (pow_le_one₀ (by positivity) (by norm_num)) hpow2_le
            (by positivity) zero_le_one) (le_dyadicModulus_of_pow_lt h_anti h0 k hk_lt)
            (h0 k) (by positivity)
        _ = ‖x‖ ^ 2 * (4 * (2 : ℝ) ^ (2 * k₀) *
              dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ‖x‖)) := by ring

end C2Renormalization

end Papers.arxiv_2508_14736
